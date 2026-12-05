module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Thibault, Joseph Lenormand, Catalin
   Hritcu, "Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation
   Proofs", arXiv:2503.19609, https://arxiv.org/abs/2503.19609. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Papers.arxiv_2503_19609.EventsAndTrees
import Cslib.Foundations.Semantics.LTS.TraceEq

/-!
# CompCert-Style Forward Simulation Bridge on `Cslib.LTS`

Connects the forward simulation proof structure of Section 5.1 of `arXiv:2503.19609` (Lemmas 2,
3, and 4: `lemma:correct-step`, `lemma:fwd-sim-ini`, and `lemma:fwd-sim`) directly to upstream
`Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.saturate`, `Cslib.LTS.mapLabel`, and
`Cslib.LTS.IsSimulation`.

## Main definitions

- `StepLabel`: small-step label type combining silent internal steps `tau` and observable
  cross-compartment events `event e`, equipped with `Cslib.HasTau`.
- `ProducesTrace`: finite trace production in an `LTS` (`m ∈ lts.traces init`).
- `ProducesVisibleTrace`: observable finite trace production modulo silent `τ` steps via
  `Cslib.LTS.SMTr`.

## Main results

- `producesVisibleTrace_iff_exists_mTr_filter`: equivalence between `ProducesVisibleTrace` and
  an explicit `LTS.MTr` execution whose non-`τ` labels equal `m`.
- `correct_step_of_fwd_sim`: Lemma 3 (`rel init₁ init₂`) + Lemma 4 (`IsSimulation`) imply
  Lemma 2 (`ProducesTrace` preservation) for lockstep passes.
- `correct_step_of_weak_fwd_sim`: Lemma 3 + weak forward simulation into
  `lts₂.saturate.mapLabel StepLabel.event` imply `ProducesVisibleTrace` preservation.
-/

public section

namespace Papers.arxiv_2503_19609

universe u v w

/-- Transition label for operational semantics with both silent internal transitions (`tau`)
and observable cross-compartment events (`event e`). -/
inductive StepLabel (CompId : Type u) (ProcId : Type v) where
  /-- Silent internal step (memory operations, control-flow tests, internal calls/returns). -/
  | tau
  /-- Observable cross-compartment call or return event. -/
  | event (e : Event CompId ProcId)
  deriving DecidableEq, Repr

/-- `Cslib.HasTau` instance designating `StepLabel.tau` as the silent transition label. -/
instance instHasTauStepLabel {CompId : Type u} {ProcId : Type v} :
    Cslib.HasTau (StepLabel CompId ProcId) where
  τ := .tau

/-- Decidability of equality with `τ` on `StepLabel`, enabling
`Cslib.LTS.sMTr_iff_exists_mTr_filter`. -/
instance instDecidableEqTauStepLabel {CompId : Type u} {ProcId : Type v} :
    Cslib.DecidableEqTau (StepLabel CompId ProcId)
  | .tau => isTrue rfl
  | .event _ => isFalse (by intro h; cases h)

/-- An LTS starting at `init` produces the finite trace `m` when `m ∈ lts.traces init`
(i.e. `∃ s', lts.MTr init m s'`). -/
def ProducesTrace {State : Type u} {Label : Type v} (lts : Cslib.LTS State Label)
    (init : State) (m : List Label) : Prop :=
  m ∈ lts.traces init

/-- Characterization of `ProducesTrace` in terms of `Cslib.LTS.MTr`. -/
theorem producesTrace_iff {State : Type u} {Label : Type v} (lts : Cslib.LTS State Label)
    (init : State) (m : List Label) :
    ProducesTrace lts init m ↔ ∃ s', lts.MTr init m s' :=
  Iff.rfl

/-- A silent-step LTS starting at `init` produces the observable cross-compartment trace `m`
when there exists a saturated multistep transition (`Cslib.LTS.SMTr`) emitting `m.map .event`. -/
def ProducesVisibleTrace {State : Type w} {CompId : Type u} {ProcId : Type v}
    (lts : Cslib.LTS State (StepLabel CompId ProcId))
    (init : State) (m : Trace CompId ProcId) : Prop :=
  ∃ s', lts.SMTr init (m.map StepLabel.event) s'

/-- `ProducesVisibleTrace lts init m` holds iff there is a concrete `lts.MTr` execution from
`init` whose labels, after filtering out internal `τ` steps, equal `m.map StepLabel.event`. -/
theorem producesVisibleTrace_iff_exists_mTr_filter {State : Type w} {CompId : Type u}
    {ProcId : Type v} (lts : Cslib.LTS State (StepLabel CompId ProcId))
    (init : State) (m : Trace CompId ProcId) :
    ProducesVisibleTrace lts init m ↔
      ∃ (νs : List (StepLabel CompId ProcId)) (s' : State),
        νs.filter (· ≠ Cslib.HasTau.τ) = m.map StepLabel.event ∧
        lts.MTr init νs s' := by
  have hvis : ∀ μ ∈ m.map StepLabel.event, μ ≠ Cslib.HasTau.τ := by
    intro μ hmem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hmem
    intro h
    cases h
  constructor
  · rintro ⟨s', hsm⟩
    obtain ⟨νs, hfilt, hmtr⟩ := (Cslib.LTS.sMTr_iff_exists_mTr_filter hvis).mp hsm
    exact ⟨νs, s', hfilt, hmtr⟩
  · rintro ⟨νs, s', hfilt, hmtr⟩
    exact ⟨s', (Cslib.LTS.sMTr_iff_exists_mTr_filter hvis).mpr ⟨νs, hfilt, hmtr⟩⟩

/-- **Generic Lemma 2 (`lemma:correct-step`) from Lemma 3 (`lemma:fwd-sim-ini`) and Lemma 4
(`lemma:fwd-sim`)**: For any lockstep forward simulation `r` relating initial states
`init₁` and `init₂`, every trace produced by `(lts₁, init₁)` is produced by `(lts₂, init₂)`. -/
theorem correct_step_of_fwd_sim {State₁ : Type u} {State₂ : Type v} {Label : Type w}
    {lts₁ : Cslib.LTS State₁ Label} {lts₂ : Cslib.LTS State₂ Label}
    {r : State₁ → State₂ → Prop} {init₁ : State₁} {init₂ : State₂} {m : List Label}
    (hInit : r init₁ init₂)
    (hSim : Cslib.LTS.IsSimulation lts₁ lts₂ r)
    (hTrace : ProducesTrace lts₁ init₁ m) :
    ProducesTrace lts₂ init₂ m :=
  hSim.traces_subset hInit hTrace

/-- **Generic Lemma 2 (`lemma:correct-step`) for stuttering forward simulations**:
If `r` relates `init₁` to `init₂` and is a forward simulation from `lts₁` into the saturated
observable view `lts₂.saturate.mapLabel StepLabel.event`, then every trace produced by
`(lts₁, init₁)` is a visible trace produced by `(lts₂, init₂)`. -/
theorem correct_step_of_weak_fwd_sim {State₁ State₂ : Type*} {CompId : Type u} {ProcId : Type v}
    {lts₁ : Cslib.LTS State₁ (Event CompId ProcId)}
    {lts₂ : Cslib.LTS State₂ (StepLabel CompId ProcId)}
    {r : State₁ → State₂ → Prop} {init₁ : State₁} {init₂ : State₂} {m : Trace CompId ProcId}
    (hInit : r init₁ init₂)
    (hSim : Cslib.LTS.IsSimulation lts₁ (lts₂.saturate.mapLabel StepLabel.event) r)
    (hTrace : ProducesTrace lts₁ init₁ m) :
    ProducesVisibleTrace lts₂ init₂ m := by
  obtain ⟨s₂', hmtr⟩ := hSim.traces_subset hInit hTrace
  rw [Cslib.LTS.mapLabel_mTr] at hmtr
  cases m with
  | nil =>
    exact ⟨init₂, Cslib.LTS.SMTr.refl lts₂ init₂⟩
  | cons e es =>
    have hne : (e :: es).map StepLabel.event ≠ [] := by simp
    exact ⟨s₂', (Cslib.LTS.saturate_mTr_sMTr_not_nil_iff hne).mp hmtr⟩

end Papers.arxiv_2503_19609
