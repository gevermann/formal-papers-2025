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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Gate Control Theory of Pain: Dynamical Model, Structural Assumptions, and Vector Field

This module formalizes the mathematical model of the Gate Control Theory of Pain from Sections 1–3
of Gregorio Díaz and Jesús Ildefonso Díaz, *"A bang-bang optimal control for a nonlinear system
modeling the Gate Control Theory of Pain"* (`arXiv:2501.14821`), in Lean under standard Lean axioms.

## Main declarations

* `GateControlSystem`: parameter and response-function bundle for the three-potential Gate Control
  Theory ODE system (`V_E`, `V_I`, `V_T`).
* `IsAdmissibleFiringRate`, `IsAdmissibleSynapticGain`, `IsAdmissibleControlResponse`,
  `IsAdmissibleGateSystem`: structural admissibility assumptions `(F)`, `(G)`, and `(H)`.
* `responseT`, `responseE`, `responseI`, `constCI`, `constCT`: composite nonlinear responses
  `G_T`, `G_E`, `G_I` and constant terms `C_I`, `C_T`, with monotonicity, nonnegativity,
  boundedness, and global Lipschitz criteria.
* `gateField`, `gateLipschitzConst`, `lipschitzWith_gateField`: three-dimensional vector field on
  `EuclideanSpace ℝ (Fin 3)` and its global Lipschitz property.

## Source correspondence

* Section 1 (`eq:CDS`, `eq:filed1`) & Section 2 (`eq:frecuencies`–`eq:ecuacionVt3`):
  `GateControlSystem`, `responseT`, `responseE`, `responseI`, `gateField`.
* Section 3 (`eq:sistemadinamico`–`eq:constantsterms`, assumptions `(F)`–`(H)`):
  `IsAdmissibleFiringRate`, `IsAdmissibleSynapticGain`, `IsAdmissibleControlResponse`,
  `IsAdmissibleGateSystem`, `constCI`, `constCT`, `lipschitzWith_gateField`.

## Formalization Notes

None in this module (see `Papers/arxiv_2501_14821/README.md` for Sections 3–4).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace Papers.arxiv_2501_14821

/-! ### 1. System parameters and structural assumptions (F), (G), (H) -/

section StructuralAssumptions

/-- Parameter and response-function bundle for the three-potential Gate Control Theory of Pain
dynamical system (`V_E`, `V_I`, `V_T`). -/
@[ext]
structure GateControlSystem where
  /-- Excitatory SG cell membrane time constant `\tau_E > 0`. -/
  tauE : ℝ
  /-- Inhibitory SG cell membrane time constant `\tau_I > 0`. -/
  tauI : ℝ
  /-- T-cell membrane time constant `\tau_T > 0`. -/
  tauT : ℝ
  /-- Firing threshold potential `V_{uE}` of the excitatory SG cell. -/
  vuE : ℝ
  /-- Firing threshold potential `V_{uI}` of the inhibitory SG cell. -/
  vuI : ℝ
  /-- Firing threshold potential `V_{uT}` of the T-cell. -/
  vuT : ℝ
  /-- Resting potential `V_{E0}` of the excitatory SG cell. -/
  vE0 : ℝ
  /-- Resting potential `V_{I0}` of the inhibitory SG cell. -/
  vI0 : ℝ
  /-- Resting potential `V_{T0}` of the T-cell. -/
  vT0 : ℝ
  /-- Cognitive control weight `\alpha_{cI} \in [-1, 1]`. -/
  alphaCI : ℝ
  /-- Constant large-fiber firing frequency `x_l \ge 0`. -/
  xl : ℝ
  /-- Firing-rate response `f_E` of the excitatory SG cell. -/
  fE : ℝ → ℝ
  /-- Firing-rate response `f_I` of the inhibitory SG cell. -/
  fI : ℝ → ℝ
  /-- Firing-rate response `f_T` of the T-cell. -/
  fT : ℝ → ℝ
  /-- Synaptic gain `g_{sE}` from small fibers to the excitatory SG cell. -/
  gSE : ℝ → ℝ
  /-- Synaptic gain `g_{sT}` from small fibers to the T-cell. -/
  gST : ℝ → ℝ
  /-- Synaptic gain `g_{lI}` from large fibers to the inhibitory SG cell. -/
  gLI : ℝ → ℝ
  /-- Synaptic gain `g_{lT}` from large fibers to the T-cell. -/
  gLT : ℝ → ℝ
  /-- Synaptic gain `g_{dI}` from descending inhibitory control to the inhibitory SG cell. -/
  gDI : ℝ → ℝ
  /-- Synaptic gain `g_{cI}` from cognitive control to the inhibitory SG cell. -/
  gCI : ℝ → ℝ
  /-- Synaptic gain `g_{ET}` from the excitatory SG cell to the T-cell. -/
  gET : ℝ → ℝ
  /-- Synaptic gain `g_{IT}` from the inhibitory SG cell to the T-cell. -/
  gIT : ℝ → ℝ
  /-- Descending inhibitory control response `\varphi`. -/
  varphi : ℝ → ℝ
  /-- Cognitive control response `\psi`. -/
  psi : ℝ → ℝ

/-- Structural assumption `(F)` for a firing-rate function `f : ℝ → ℝ` with threshold `vu`:
continuous and nonnegative on `ℝ`, vanishing below `vu`, and `C^1` and strictly increasing above
`vu`. -/
class IsAdmissibleFiringRate (f : ℝ → ℝ) (vu : ℝ) : Prop where
  /-- Continuity of `f` on `ℝ`. -/
  continuous : Continuous f
  /-- Vanishing below the firing threshold `vu`. -/
  zero_of_lt : ∀ s < vu, f s = 0
  /-- Nonnegativity of firing frequencies on `ℝ`. -/
  nonneg : ∀ s, 0 ≤ f s
  /-- Continuous differentiability above the firing threshold `vu`. -/
  contDiffOn : ContDiffOn ℝ 1 f (Set.Ioi vu)
  /-- Strict monotonicity above the firing threshold `vu`. -/
  strictMonoOn : StrictMonoOn f (Set.Ioi vu)

namespace IsAdmissibleFiringRate

/-- By continuity and vanishing below `vu`, an admissible firing rate vanishes at `vu`. -/
theorem zero_at_threshold {f : ℝ → ℝ} {vu : ℝ} [hf : IsAdmissibleFiringRate f vu] :
    f vu = 0 := by
  have htend_arg : Tendsto (fun n : ℕ ↦ vu - 1 / ((n : ℝ) + 1)) atTop (𝓝 vu) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_val : Tendsto (fun n : ℕ ↦ f (vu - 1 / ((n : ℝ) + 1))) atTop (𝓝 (f vu)) :=
    hf.continuous.continuousAt.tendsto.comp htend_arg
  have hzero : (fun n : ℕ ↦ f (vu - 1 / ((n : ℝ) + 1))) = fun _ ↦ (0 : ℝ) :=
    funext fun n ↦ hf.zero_of_lt _ (sub_lt_self vu (by positivity))
  exact tendsto_nhds_unique (hzero ▸ htend_val) tendsto_const_nhds

/-- An admissible firing-rate function vanishes on `(-∞, vu]`. -/
theorem zero_of_le {f : ℝ → ℝ} {vu : ℝ} [hf : IsAdmissibleFiringRate f vu] {s : ℝ}
    (hs : s ≤ vu) : f s = 0 :=
  hs.eq_or_lt.elim (· ▸ hf.zero_at_threshold) (hf.zero_of_lt s)

/-- An admissible firing-rate function is strictly positive on `(vu, ∞)`. -/
theorem pos_of_gt {f : ℝ → ℝ} {vu : ℝ} [hf : IsAdmissibleFiringRate f vu] {s : ℝ}
    (hs : vu < s) : 0 < f s :=
  lt_of_le_of_lt (hf.nonneg ((vu + s) / 2))
    (hf.strictMonoOn (left_lt_add_div_two.mpr hs) hs (add_div_two_lt_right.mpr hs))

/-- An admissible firing-rate function is globally monotone on `ℝ`. -/
theorem monotone {f : ℝ → ℝ} {vu : ℝ} [hf : IsAdmissibleFiringRate f vu] : Monotone f := by
  intro x y hxy
  rcases le_or_gt y vu with hy | hy
  · rw [hf.zero_of_le (hxy.trans hy), hf.zero_of_le hy]
  · rcases le_or_gt x vu with hx | hx
    · rw [hf.zero_of_le hx]; exact hf.nonneg y
    · exact hxy.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hf.strictMonoOn hx hy h).le

end IsAdmissibleFiringRate

/-- Structural assumption `(G)` for a synaptic gain function `g : ℝ → ℝ`: `C^1`, nonnegative,
strictly increasing, bounded on `[0, ∞)`, and vanishing at `0`. -/
class IsAdmissibleSynapticGain (g : ℝ → ℝ) : Prop where
  /-- Continuous differentiability of `g` on `[0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 1 g (Set.Ici 0)
  /-- Vanishing at zero input frequency. -/
  zero_at_zero : g 0 = 0
  /-- Strict monotonicity on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn g (Set.Ici 0)
  /-- Nonnegativity on `[0, ∞)`. -/
  nonneg : ∀ x ≥ 0, 0 ≤ g x
  /-- Global upper bound on `[0, ∞)`. -/
  bounded : ∃ M : ℝ, ∀ x ≥ 0, g x ≤ M

namespace IsAdmissibleSynapticGain

/-- An admissible synaptic gain admits a nonnegative global upper bound on `[0, ∞)`. -/
theorem exists_nonneg_bound {g : ℝ → ℝ} [hg : IsAdmissibleSynapticGain g] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ≥ 0, g x ≤ M := by
  obtain ⟨M, hM⟩ := hg.bounded
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩

/-- An admissible synaptic gain is monotone on `[0, ∞)`. -/
theorem monotoneOn {g : ℝ → ℝ} [hg : IsAdmissibleSynapticGain g] : MonotoneOn g (Set.Ici 0) :=
  hg.strictMonoOn.monotoneOn

/-- An admissible synaptic gain is strictly positive on `(0, ∞)`. -/
theorem pos_of_pos {g : ℝ → ℝ} [hg : IsAdmissibleSynapticGain g] {x : ℝ} (hx : 0 < x) :
    0 < g x := by
  rw [← hg.zero_at_zero]; exact hg.strictMonoOn le_rfl hx.le hx

end IsAdmissibleSynapticGain

/-- Structural assumption `(H)` for a control response function `φ : ℝ → ℝ`: `C^1` and strictly
increasing on `ℝ` with `φ 0 = 0`. -/
class IsAdmissibleControlResponse (φ : ℝ → ℝ) : Prop where
  /-- Continuous differentiability of `φ` on `ℝ`. -/
  contDiff : ContDiff ℝ 1 φ
  /-- Vanishing at zero input frequency. -/
  zero_at_zero : φ 0 = 0
  /-- Strict monotonicity on `ℝ`. -/
  strictMono : StrictMono φ

namespace IsAdmissibleControlResponse

/-- An admissible control response maps nonnegative inputs to nonnegative outputs. -/
theorem nonneg_of_nonneg {φ : ℝ → ℝ} [hφ : IsAdmissibleControlResponse φ] {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ φ x := by
  rw [← hφ.zero_at_zero]; exact hφ.strictMono.monotone hx

/-- An admissible control response maps positive inputs to positive outputs. -/
theorem pos_of_pos {φ : ℝ → ℝ} [hφ : IsAdmissibleControlResponse φ] {x : ℝ} (hx : 0 < x) :
    0 < φ x := by
  rw [← hφ.zero_at_zero]; exact hφ.strictMono hx

end IsAdmissibleControlResponse

/-- Full structural admissibility predicate bundling parameter signs and assumptions `(F)`, `(G)`,
and `(H)` for a `GateControlSystem`. -/
class IsAdmissibleGateSystem (p : GateControlSystem) : Prop where
  /-- Positivity of `\tau_E`. -/
  tauE_pos : 0 < p.tauE
  /-- Positivity of `\tau_I`. -/
  tauI_pos : 0 < p.tauI
  /-- Positivity of `\tau_T`. -/
  tauT_pos : 0 < p.tauT
  /-- Cognitive control intensity belongs to `[-1, 1]`. -/
  alphaCI_mem : p.alphaCI ∈ Set.Icc (-1 : ℝ) 1
  /-- Nonnegativity of `x_l`. -/
  xl_nonneg : 0 ≤ p.xl
  /-- Admissibility of `f_E`. -/
  fE_adm : IsAdmissibleFiringRate p.fE p.vuE
  /-- Admissibility of `f_I`. -/
  fI_adm : IsAdmissibleFiringRate p.fI p.vuI
  /-- Admissibility of `f_T`. -/
  fT_adm : IsAdmissibleFiringRate p.fT p.vuT
  /-- Admissibility of `g_{sE}`. -/
  gSE_adm : IsAdmissibleSynapticGain p.gSE
  /-- Admissibility of `g_{sT}`. -/
  gST_adm : IsAdmissibleSynapticGain p.gST
  /-- Admissibility of `g_{lI}`. -/
  gLI_adm : IsAdmissibleSynapticGain p.gLI
  /-- Admissibility of `g_{lT}`. -/
  gLT_adm : IsAdmissibleSynapticGain p.gLT
  /-- Admissibility of `g_{dI}`. -/
  gDI_adm : IsAdmissibleSynapticGain p.gDI
  /-- Admissibility of `g_{cI}`. -/
  gCI_adm : IsAdmissibleSynapticGain p.gCI
  /-- Admissibility of `g_{ET}`. -/
  gET_adm : IsAdmissibleSynapticGain p.gET
  /-- Admissibility of `g_{IT}`. -/
  gIT_adm : IsAdmissibleSynapticGain p.gIT
  /-- Admissibility of `\varphi`. -/
  varphi_adm : IsAdmissibleControlResponse p.varphi
  /-- Admissibility of `\psi`. -/
  psi_adm : IsAdmissibleControlResponse p.psi

attribute [scoped instance] IsAdmissibleGateSystem.fE_adm IsAdmissibleGateSystem.fI_adm
  IsAdmissibleGateSystem.fT_adm IsAdmissibleGateSystem.gSE_adm IsAdmissibleGateSystem.gST_adm
  IsAdmissibleGateSystem.gLI_adm IsAdmissibleGateSystem.gLT_adm IsAdmissibleGateSystem.gDI_adm
  IsAdmissibleGateSystem.gCI_adm IsAdmissibleGateSystem.gET_adm IsAdmissibleGateSystem.gIT_adm
  IsAdmissibleGateSystem.varphi_adm IsAdmissibleGateSystem.psi_adm

end StructuralAssumptions

/-! ### 2. Composite responses (eq:Gfunctions), constant terms, and Lipschitz criteria -/

section CompositeResponses

/-- Composite T-to-inhibitory response `G_T(v) = g_{dI}(\varphi(f_T(v)))`. -/
@[expose] def responseT (p : GateControlSystem) (v : ℝ) : ℝ := p.gDI (p.varphi (p.fT v))

/-- Definitional unfolding of `responseT`. -/
theorem responseT_def (p : GateControlSystem) (v : ℝ) :
    responseT p v = p.gDI (p.varphi (p.fT v)) := rfl

/-- Evaluation lemma for `responseT`. -/
@[simp, grind =]
theorem responseT_apply (p : GateControlSystem) (v : ℝ) :
    responseT p v = p.gDI (p.varphi (p.fT v)) := rfl

/-- Composite excitatory-to-T response `G_E(v) = g_{ET}(f_E(v))`. -/
@[expose] def responseE (p : GateControlSystem) (v : ℝ) : ℝ := p.gET (p.fE v)

/-- Definitional unfolding of `responseE`. -/
theorem responseE_def (p : GateControlSystem) (v : ℝ) :
    responseE p v = p.gET (p.fE v) := rfl

/-- Evaluation lemma for `responseE`. -/
@[simp, grind =]
theorem responseE_apply (p : GateControlSystem) (v : ℝ) :
    responseE p v = p.gET (p.fE v) := rfl

/-- Composite inhibitory-to-T response `G_I(v) = g_{IT}(f_I(v))`. -/
@[expose] def responseI (p : GateControlSystem) (v : ℝ) : ℝ := p.gIT (p.fI v)

/-- Definitional unfolding of `responseI`. -/
theorem responseI_def (p : GateControlSystem) (v : ℝ) :
    responseI p v = p.gIT (p.fI v) := rfl

/-- Evaluation lemma for `responseI`. -/
@[simp, grind =]
theorem responseI_apply (p : GateControlSystem) (v : ℝ) :
    responseI p v = p.gIT (p.fI v) := rfl

/-- Monotonicity of `responseT p` on `ℝ`. -/
theorem monotone_responseT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Monotone (responseT p) := fun v₁ v₂ hv ↦
  hp.gDI_adm.monotoneOn (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v₁))
    (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v₂))
    (hp.varphi_adm.strictMono.monotone (hp.fT_adm.monotone hv))

/-- Monotonicity of `responseE p` on `ℝ`. -/
theorem monotone_responseE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Monotone (responseE p) := fun v₁ v₂ hv ↦
  hp.gET_adm.monotoneOn (hp.fE_adm.nonneg v₁) (hp.fE_adm.nonneg v₂) (hp.fE_adm.monotone hv)

/-- Monotonicity of `responseI p` on `ℝ`. -/
theorem monotone_responseI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    Monotone (responseI p) := fun v₁ v₂ hv ↦
  hp.gIT_adm.monotoneOn (hp.fI_adm.nonneg v₁) (hp.fI_adm.nonneg v₂) (hp.fI_adm.monotone hv)

/-- Nonnegativity of `responseT p` on `ℝ`. -/
theorem responseT_nonneg (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (v : ℝ) :
    0 ≤ responseT p v :=
  hp.gDI_adm.nonneg _ (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v))

/-- Nonnegativity of `responseE p` on `ℝ`. -/
theorem responseE_nonneg (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (v : ℝ) :
    0 ≤ responseE p v := hp.gET_adm.nonneg _ (hp.fE_adm.nonneg v)

/-- Nonnegativity of `responseI p` on `ℝ`. -/
theorem responseI_nonneg (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] (v : ℝ) :
    0 ≤ responseI p v := hp.gIT_adm.nonneg _ (hp.fI_adm.nonneg v)

/-- Vanishing of `responseE p v` for `v ≤ p.vuE`. -/
theorem responseE_eq_zero_of_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : v ≤ p.vuE) : responseE p v = 0 := by
  rw [responseE_def, hp.fE_adm.zero_of_le hv, hp.gET_adm.zero_at_zero]

/-- Vanishing of `responseI p v` for `v ≤ p.vuI`. -/
theorem responseI_eq_zero_of_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : v ≤ p.vuI) : responseI p v = 0 := by
  rw [responseI_def, hp.fI_adm.zero_of_le hv, hp.gIT_adm.zero_at_zero]

/-- Vanishing of `responseT p v` for `v ≤ p.vuT`. -/
theorem responseT_eq_zero_of_le (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : v ≤ p.vuT) : responseT p v = 0 := by
  rw [responseT_def, hp.fT_adm.zero_of_le hv, hp.varphi_adm.zero_at_zero, hp.gDI_adm.zero_at_zero]

/-- Strict positivity of `responseE p v` for `v > p.vuE`. -/
theorem responseE_pos_of_gt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : p.vuE < v) : 0 < responseE p v :=
  hp.gET_adm.pos_of_pos (hp.fE_adm.pos_of_gt hv)

/-- Strict positivity of `responseI p v` for `v > p.vuI`. -/
theorem responseI_pos_of_gt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : p.vuI < v) : 0 < responseI p v :=
  hp.gIT_adm.pos_of_pos (hp.fI_adm.pos_of_gt hv)

/-- Strict positivity of `responseT p v` for `v > p.vuT`. -/
theorem responseT_pos_of_gt (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] {v : ℝ}
    (hv : p.vuT < v) : 0 < responseT p v :=
  hp.gDI_adm.pos_of_pos (hp.varphi_adm.pos_of_pos (hp.fT_adm.pos_of_gt hv))

/-- Global upper bound for `responseT p` on `ℝ`. -/
theorem exists_bound_responseT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, ∀ v : ℝ, responseT p v ≤ M := by
  obtain ⟨M, hM⟩ := hp.gDI_adm.bounded
  exact ⟨M, fun v ↦ hM _ (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v))⟩

/-- Global upper bound for `responseE p` on `ℝ`. -/
theorem exists_bound_responseE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, ∀ v : ℝ, responseE p v ≤ M := by
  obtain ⟨M, hM⟩ := hp.gET_adm.bounded; exact ⟨M, fun v ↦ hM _ (hp.fE_adm.nonneg v)⟩

/-- Global upper bound for `responseI p` on `ℝ`. -/
theorem exists_bound_responseI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, ∀ v : ℝ, responseI p v ≤ M := by
  obtain ⟨M, hM⟩ := hp.gIT_adm.bounded; exact ⟨M, fun v ↦ hM _ (hp.fI_adm.nonneg v)⟩

/-- Nonnegative global upper bound for `responseT p` on `ℝ`. -/
theorem exists_nonneg_bound_responseT (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, responseT p v ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_responseT p; exact ⟨M, (responseT_nonneg p 0).trans (hM 0), hM⟩

/-- Nonnegative global upper bound for `responseE p` on `ℝ`. -/
theorem exists_nonneg_bound_responseE (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, responseE p v ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_responseE p; exact ⟨M, (responseE_nonneg p 0).trans (hM 0), hM⟩

/-- Nonnegative global upper bound for `responseI p` on `ℝ`. -/
theorem exists_nonneg_bound_responseI (p : GateControlSystem) [hp : IsAdmissibleGateSystem p] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℝ, responseI p v ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_responseI p; exact ⟨M, (responseI_nonneg p 0).trans (hM 0), hM⟩

private lemma lipschitzOnWith_Ici_of_deriv_le {g : ℝ → ℝ} {a : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici a)) (hg_diff : DifferentiableOn ℝ g (Set.Ioi a))
    {L : ℝ≥0} (hderiv : ∀ x ∈ Set.Ioi a, ‖deriv g x‖ ≤ L) : LipschitzOnWith L g (Set.Ici a) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hoo : Set.Ioo x y ⊆ Set.Ioi a := fun z hz ↦ lt_of_le_of_lt hx hz.1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (hg_cont.mono fun z hz ↦ hx.trans hz.1)
      (fun z hz ↦ (hg_diff.differentiableAt (isOpen_Ioi.mem_nhds (hoo hz))).hasDerivAt)
    have hyx : 0 < y - x := sub_pos.mpr hlt
    rw [Real.dist_eq, abs_sub_comm,
      show g y - g x = deriv g c * (y - x) by rw [hslope, div_mul_cancel₀ _ hyx.ne'],
      abs_mul, abs_of_pos hyx, Real.dist_eq, abs_sub_comm, abs_of_pos hyx]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hderiv c (hoo hc))
      hyx.le

/-- Global Lipschitz continuity of an admissible firing-rate function `f` from a uniform
derivative bound on `(vu, ∞)`. -/
theorem lipschitzWith_firingRate_of_deriv_le {f : ℝ → ℝ} {vu : ℝ}
    [hf : IsAdmissibleFiringRate f vu] {L : ℝ≥0}
    (hderiv : ∀ s ∈ Set.Ioi vu, ‖deriv f s‖ ≤ L) : LipschitzWith L f := by
  have hIci := lipschitzOnWith_Ici_of_deriv_le hf.continuous.continuousOn
    (hf.contDiffOn.differentiableOn one_ne_zero) hderiv
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge hxy)
  rcases le_or_gt y vu with hy | hy
  · rw [hf.zero_of_le (hxy.trans hy), hf.zero_of_le hy, dist_self]
    exact mul_nonneg (NNReal.coe_nonneg L) dist_nonneg
  · rcases le_or_gt x vu with hx | hx
    · have hvu_y := (lipschitzOnWith_iff_dist_le_mul.mp hIci) vu (le_rfl : vu ∈ Set.Ici vu) y hy.le
      rw [hf.zero_at_threshold] at hvu_y
      rw [hf.zero_of_le hx]
      refine hvu_y.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L))
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hy),
        abs_of_neg (sub_neg.mpr (hx.trans_lt hy))]; linarith
    · exact (lipschitzOnWith_iff_dist_le_mul.mp hIci) x hx.le y hy.le

private lemma lipschitzWith_comp_gain_firingRate (g f : ℝ → ℝ) (vu : ℝ)
    [hg : IsAdmissibleSynapticGain g] [hf : IsAdmissibleFiringRate f vu] {Lg Lf : ℝ≥0}
    (hf_deriv : ∀ s ∈ Set.Ioi vu, ‖deriv f s‖ ≤ Lf)
    (hg_deriv : ∀ x ∈ Set.Ioi 0, ‖deriv g x‖ ≤ Lg) :
    LipschitzWith (Lg * Lf) (fun v ↦ g (f v)) := by
  have hf_lip := lipschitzWith_firingRate_of_deriv_le hf_deriv
  have hg_lip := lipschitzOnWith_Ici_of_deriv_le hg.contDiffOn.continuousOn
    ((hg.contDiffOn.mono Ioi_subset_Ici_self).differentiableOn one_ne_zero) hg_deriv
  refine lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ ?_
  calc dist (g (f v₁)) (g (f v₂))
    _ ≤ (Lg : ℝ) * dist (f v₁) (f v₂) :=
        (lipschitzOnWith_iff_dist_le_mul.mp hg_lip) _ (hf.nonneg v₁) _ (hf.nonneg v₂)
    _ ≤ (Lg : ℝ) * ((Lf : ℝ) * dist v₁ v₂) :=
        mul_le_mul_of_nonneg_left (hf_lip.dist_le_mul v₁ v₂) (NNReal.coe_nonneg Lg)
    _ = ((Lg * Lf : ℝ≥0) : ℝ) * dist v₁ v₂ := by push_cast; ring

/-- Global Lipschitz continuity of `responseE p` from derivative bounds on `p.fE` and `p.gET`. -/
theorem lipschitzWith_responseE_of_bounds (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {LE Lg : ℝ≥0}
    (hfE : ∀ s ∈ Set.Ioi p.vuE, ‖deriv p.fE s‖ ≤ LE)
    (hgET : ∀ x ∈ Set.Ioi 0, ‖deriv p.gET x‖ ≤ Lg) :
    LipschitzWith (Lg * LE) (responseE p) :=
  lipschitzWith_comp_gain_firingRate p.gET p.fE p.vuE hfE hgET

/-- Global Lipschitz continuity of `responseI p` from derivative bounds on `p.fI` and `p.gIT`. -/
theorem lipschitzWith_responseI_of_bounds (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {LI Lg : ℝ≥0}
    (hfI : ∀ s ∈ Set.Ioi p.vuI, ‖deriv p.fI s‖ ≤ LI)
    (hgIT : ∀ x ∈ Set.Ioi 0, ‖deriv p.gIT x‖ ≤ Lg) :
    LipschitzWith (Lg * LI) (responseI p) :=
  lipschitzWith_comp_gain_firingRate p.gIT p.fI p.vuI hfI hgIT

/-- Global Lipschitz continuity of `responseT p` from derivative bounds on `p.fT`, `p.varphi`,
and `p.gDI`. -/
theorem lipschitzWith_responseT_of_bounds (p : GateControlSystem)
    [hp : IsAdmissibleGateSystem p] {LT Lφ Lg : ℝ≥0}
    (hfT : ∀ s ∈ Set.Ioi p.vuT, ‖deriv p.fT s‖ ≤ LT)
    (hφ : ∀ x ∈ Set.Ioi 0, ‖deriv p.varphi x‖ ≤ Lφ)
    (hgDI : ∀ x ∈ Set.Ioi 0, ‖deriv p.gDI x‖ ≤ Lg) :
    LipschitzWith (Lg * Lφ * LT) (responseT p) := by
  have hf_lip := lipschitzWith_firingRate_of_deriv_le hfT
  have hφ_lip := lipschitzOnWith_Ici_of_deriv_le hp.varphi_adm.contDiff.continuous.continuousOn
    (hp.varphi_adm.contDiff.differentiable one_ne_zero).differentiableOn hφ
  have hg_lip := lipschitzOnWith_Ici_of_deriv_le hp.gDI_adm.contDiffOn.continuousOn
    ((hp.gDI_adm.contDiffOn.mono Ioi_subset_Ici_self).differentiableOn one_ne_zero) hgDI
  refine lipschitzWith_iff_dist_le_mul.mpr fun v₁ v₂ ↦ ?_
  calc dist (responseT p v₁) (responseT p v₂)
    _ ≤ (Lg : ℝ) * dist (p.varphi (p.fT v₁)) (p.varphi (p.fT v₂)) :=
        (lipschitzOnWith_iff_dist_le_mul.mp hg_lip) _
          (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v₁)) _
          (hp.varphi_adm.nonneg_of_nonneg (hp.fT_adm.nonneg v₂))
    _ ≤ (Lg : ℝ) * ((Lφ : ℝ) * dist (p.fT v₁) (p.fT v₂)) :=
        mul_le_mul_of_nonneg_left ((lipschitzOnWith_iff_dist_le_mul.mp hφ_lip) _
          (hp.fT_adm.nonneg v₁) _ (hp.fT_adm.nonneg v₂)) (NNReal.coe_nonneg Lg)
    _ ≤ (Lg : ℝ) * ((Lφ : ℝ) * ((LT : ℝ) * dist v₁ v₂)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf_lip.dist_le_mul v₁ v₂) (NNReal.coe_nonneg Lφ))
          (NNReal.coe_nonneg Lg)
    _ = ((Lg * Lφ * LT : ℝ≥0) : ℝ) * dist v₁ v₂ := by push_cast; ring

/-- Constant input term `C_I` in the inhibitory SG cell equation (`eq:constantsterms`). -/
@[expose] def constCI (p : GateControlSystem) : ℝ :=
  p.vI0 + p.gLI p.xl + p.alphaCI * p.gCI (p.psi p.xl)

/-- Definitional unfolding of `constCI`. -/
theorem constCI_def (p : GateControlSystem) :
    constCI p = p.vI0 + p.gLI p.xl + p.alphaCI * p.gCI (p.psi p.xl) := rfl

/-- Evaluation lemma for `constCI`. -/
@[simp, grind =]
theorem constCI_apply (p : GateControlSystem) :
    constCI p = p.vI0 + p.gLI p.xl + p.alphaCI * p.gCI (p.psi p.xl) := rfl

/-- Constant-in-potential input term `C_T(x_s)` in the T-cell equation (`eq:constantsterms`). -/
@[expose] def constCT (p : GateControlSystem) (xs : ℝ) : ℝ :=
  p.vT0 + p.gST xs + p.gLT p.xl

/-- Definitional unfolding of `constCT`. -/
theorem constCT_def (p : GateControlSystem) (xs : ℝ) :
    constCT p xs = p.vT0 + p.gST xs + p.gLT p.xl := rfl

/-- Evaluation lemma for `constCT`. -/
@[simp, grind =]
theorem constCT_apply (p : GateControlSystem) (xs : ℝ) :
    constCT p xs = p.vT0 + p.gST xs + p.gLT p.xl := rfl

end CompositeResponses

/-! ### 3. Three-potential vector field (eq:field) and global Lipschitz bound -/

section VectorField

/-- Right-hand-side vector field `f(V, x_s)` of the three-potential Gate Control Theory system
(`eq:field`) on `EuclideanSpace ℝ (Fin 3)`, where `v 0 = V_E`, `v 1 = V_I`, and `v 2 = V_T`. -/
@[expose] noncomputable def gateField (p : GateControlSystem) (xs : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ (-(v 0 - p.vE0) + p.gSE xs) / p.tauE,
       (-(v 1 - p.vI0) + p.gLI p.xl + responseT p (v 2) + p.alphaCI * p.gCI (p.psi p.xl)) /
         p.tauI,
       (-(v 2 - p.vT0) + p.gST xs + p.gLT p.xl + responseE p (v 0) - responseI p (v 1)) /
         p.tauT ]

/-- Definitional unfolding of `gateField`. -/
theorem gateField_def (p : GateControlSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v = WithLp.toLp 2
      ![ (-(v 0 - p.vE0) + p.gSE xs) / p.tauE,
         (-(v 1 - p.vI0) + p.gLI p.xl + responseT p (v 2) + p.alphaCI * p.gCI (p.psi p.xl)) /
           p.tauI,
         (-(v 2 - p.vT0) + p.gST xs + p.gLT p.xl + responseE p (v 0) - responseI p (v 1)) /
           p.tauT ] := rfl

/-- Evaluation formula for `gateField` on explicit coordinate triples. -/
@[simp, grind =]
theorem gateField_apply (p : GateControlSystem) (xs vE vI vT : ℝ) :
    gateField p xs (WithLp.toLp 2 ![vE, vI, vT]) = WithLp.toLp 2
      ![ (-(vE - p.vE0) + p.gSE xs) / p.tauE,
         (-(vI - p.vI0) + p.gLI p.xl + responseT p vT + p.alphaCI * p.gCI (p.psi p.xl)) /
           p.tauI,
         (-(vT - p.vT0) + p.gST xs + p.gLT p.xl + responseE p vE - responseI p vI) /
           p.tauT ] := rfl

/-- Coordinate 0 (`V_E`) of `gateField p xs v`. -/
@[simp]
theorem gateField_zero (p : GateControlSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v 0 = (-(v 0 - p.vE0) + p.gSE xs) / p.tauE := rfl

/-- Coordinate 1 (`V_I`) of `gateField p xs v`. -/
@[simp]
theorem gateField_one (p : GateControlSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v 1 = (-(v 1 - p.vI0) + p.gLI p.xl + responseT p (v 2) +
      p.alphaCI * p.gCI (p.psi p.xl)) / p.tauI := rfl

/-- Coordinate 2 (`V_T`) of `gateField p xs v`. -/
@[simp]
theorem gateField_two (p : GateControlSystem) (xs : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v 2 = (-(v 2 - p.vT0) + p.gST xs + p.gLT p.xl +
      responseE p (v 0) - responseI p (v 1)) / p.tauT := rfl

/-- Coordinate 1 (`V_I`) of `gateField p xs v` expressed using `constCI p`. -/
theorem gateField_one_eq_constCI (p : GateControlSystem) (xs : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v 1 = (constCI p - v 1 + responseT p (v 2)) / p.tauI := by
  simp only [gateField_one, constCI_apply]; ring

/-- Coordinate 2 (`V_T`) of `gateField p xs v` expressed using `constCT p xs`. -/
theorem gateField_two_eq_constCT (p : GateControlSystem) (xs : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    gateField p xs v 2 =
      (constCT p xs - v 2 + responseE p (v 0) - responseI p (v 1)) / p.tauT := by
  simp only [gateField_two, constCT_apply]; ring

/-- State-variable global Lipschitz constant for `gateField p xs`. -/
@[expose] noncomputable def gateLipschitzConst (p : GateControlSystem) (KE KI KT : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (1 / p.tauE + (1 + (KT : ℝ)) / p.tauI + (1 + (KE : ℝ) + (KI : ℝ)) / p.tauT)

/-- Definitional unfolding of `gateLipschitzConst`. -/
theorem gateLipschitzConst_def (p : GateControlSystem) (KE KI KT : ℝ≥0) :
    gateLipschitzConst p KE KI KT = Real.toNNReal
      (1 / p.tauE + (1 + (KT : ℝ)) / p.tauI + (1 + (KE : ℝ) + (KI : ℝ)) / p.tauT) := rfl

/-- Real coercion of `gateLipschitzConst p KE KI KT` for an admissible system. -/
@[simp]
theorem coe_gateLipschitzConst (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    (KE KI KT : ℝ≥0) :
    (gateLipschitzConst p KE KI KT : ℝ) =
      1 / p.tauE + (1 + (KT : ℝ)) / p.tauI + (1 + (KE : ℝ) + (KI : ℝ)) / p.tauT :=
  Real.coe_toNNReal _ (by
    have hE0 := div_nonneg zero_le_one hp.tauE_pos.le
    have hI0 := div_nonneg (add_nonneg zero_le_one (NNReal.coe_nonneg KT)) hp.tauI_pos.le
    have hT0 := div_nonneg (add_nonneg (add_nonneg zero_le_one (NNReal.coe_nonneg KE))
      (NNReal.coe_nonneg KI)) hp.tauT_pos.le
    linarith)

private lemma abs_coord_sub_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |u i - v i| ≤ ‖u - v‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i

private lemma lip_coord_sub_le {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |f (u i) - f (v i)| ≤ (K : ℝ) * ‖u - v‖ := by
  simpa only [Real.dist_eq] using
    (hf.dist_le_mul (u i) (v i)).trans
      (mul_le_mul_of_nonneg_left (abs_coord_sub_le u v i) (NNReal.coe_nonneg K))

private lemma abs_div_le_div {a τ C : ℝ} (hτ : 0 < τ) (h : |a| ≤ C) : |a / τ| ≤ C / τ := by
  rw [abs_div, abs_of_pos hτ]; exact div_le_div_of_nonneg_right h hτ.le

private lemma euclideanSpace_three_norm_le_sum_abs (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hsq : ‖w‖ ^ 2 ≤ (|w 0| + |w 1| + |w 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (w 0), ← sq_abs (w 1),
      ← sq_abs (w 2)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq

/-- Global Lipschitz continuity of `gateField p xs` in the state vector `v`, uniformly in `xs`. -/
theorem lipschitzWith_gateField (p : GateControlSystem) [hp : IsAdmissibleGateSystem p]
    {KE KI KT : ℝ≥0} (hE : LipschitzWith KE (responseE p))
    (hI : LipschitzWith KI (responseI p)) (hT : LipschitzWith KT (responseT p)) (xs : ℝ) :
    LipschitzWith (gateLipschitzConst p KE KI KT) (gateField p xs) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [dist_eq_norm, dist_eq_norm, coe_gateLipschitzConst]
  set w := gateField p xs u - gateField p xs v
  have hw0 : |w 0| ≤ (1 / p.tauE) * ‖u - v‖ := by
    rw [show w 0 = -(u 0 - v 0) / p.tauE by simp only [w, PiLp.sub_apply, gateField_zero]; ring,
      one_div_mul_eq_div]
    exact abs_div_le_div hp.tauE_pos (by rw [abs_neg]; exact abs_coord_sub_le u v 0)
  have hw1 : |w 1| ≤ ((1 + (KT : ℝ)) / p.tauI) * ‖u - v‖ := by
    rw [show w 1 = (-(u 1 - v 1) + (responseT p (u 2) - responseT p (v 2))) / p.tauI by
      simp only [w, PiLp.sub_apply, gateField_one]; ring, div_mul_eq_mul_div]
    refine abs_div_le_div hp.tauI_pos ((abs_add_le _ _).trans ?_)
    rw [abs_neg]; linarith [abs_coord_sub_le u v 1, lip_coord_sub_le hT u v 2]
  have hw2 : |w 2| ≤ ((1 + (KE : ℝ) + (KI : ℝ)) / p.tauT) * ‖u - v‖ := by
    rw [show w 2 = (-(u 2 - v 2) + (responseE p (u 0) - responseE p (v 0)) -
      (responseI p (u 1) - responseI p (v 1))) / p.tauT by
      simp only [w, PiLp.sub_apply, gateField_two]; ring, div_mul_eq_mul_div]
    have ha := abs_sub (-(u 2 - v 2) + (responseE p (u 0) - responseE p (v 0)))
      (responseI p (u 1) - responseI p (v 1))
    have hb := abs_add_le (-(u 2 - v 2)) (responseE p (u 0) - responseE p (v 0))
    rw [abs_neg] at hb
    exact abs_div_le_div hp.tauT_pos
      (by linarith [abs_coord_sub_le u v 2, lip_coord_sub_le hE u v 0, lip_coord_sub_le hI u v 1])
  calc ‖w‖ ≤ |w 0| + |w 1| + |w 2| := euclideanSpace_three_norm_le_sum_abs w
    _ ≤ (1 / p.tauE + (1 + (KT : ℝ)) / p.tauI + (1 + (KE : ℝ) + (KI : ℝ)) / p.tauT) *
          ‖u - v‖ := by linarith

end VectorField

end Papers.arxiv_2501_14821
