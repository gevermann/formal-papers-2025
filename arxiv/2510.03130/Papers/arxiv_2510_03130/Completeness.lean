module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.Initiality
public import Papers.arxiv_2510_03130.PulseSignalModel
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Soundness and Completeness of PSTT Semantics (Corollary 14, `main.tex:569-576`)

This module establishes Corollary 14 (`main.tex:569-576`), proving the three-way equivalence
between:
1. judgemental equality `Γ ⊢ s = t : A` (`DefEq chip Γ s t A`),
2. semantic equality `[[s]] = [[t]]` in the syntactic model `syntaxModel chip`, and
3. semantic equality `[[s]] = [[t]]` in every quantum-chip model `M : ChipModel chip`.

It also provides concrete, non-degenerate joint-hypothesis witnesses on a two-qubit quantum chip
with single-qubit Hadamard (duration `20`) and two-qubit CNOT (duration `50`) gates, realizing a
well-typed Bell-state pulse schedule, a concrete pulse-signal model via
`pulseSignalChipModelOfChannels`, and non-degeneracy of morphisms in `pulseSignalModel`.

## Main definitions

- `exampleTwoQubitChip`: concrete two-qubit quantum chip with 1-qubit `H` (duration `20`) and
  2-qubit `CNOT` (duration `50`).
- `bellScheduleTerm`, `bellScheduleCtx`: concrete Bell-state pulse schedule `CNOT(H(q₀), q₁)`.
- `examplePulseChipModel`: concrete `ChipModel exampleTwoQubitChip` built from real-valued channel
  pulse waveforms via `pulseSignalChipModelOfChannels`.

## Main results

- `completeness_tfae`: Corollary 14 (`main.tex:569-576`) as a `List.TFAE` equivalence.
- `defEq_iff_interp_all_models`, `defEq_iff_interp_syntaxModel`: direct biconditional forms of
  soundness and completeness.
- `interp_all_models_of_interp_syntaxModel`: universe-polymorphic transfer from equality in
  `syntaxModel chip` to equality in any `ChipModel.{u, w₁, w₂} chip`.
- `hasType_bellSchedule`, `defEq_bellSchedule_eta`, `pulseSignalModel_nondegenerate`,
  `bellSchedule_interp_eq_examplePulseChipModel`: joint non-vacuity and non-degeneracy witnesses.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Corollary 14: Completeness (`main.tex:569-576`) -/

/-- **Corollary 14 (Completeness, `main.tex:569-576`)**: for any two derivations `Γ ⊢ s : A` and
`Γ ⊢ t : A`, the following three conditions are equivalent:
1. `Γ ⊢ s = t : A` (`DefEq chip Γ s t A`),
2. `[[s]] = [[t]]` in `syntaxModel chip`,
3. `[[s]] = [[t]]` in every model `M : ChipModel.{u, u, u} chip`. -/
theorem completeness_tfae {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Γ t A) :
    List.TFAE
      [ DefEq chip Γ s t A,
        interp (syntaxModel chip) hs = interp (syntaxModel chip) ht,
        ∀ (M : ChipModel.{u, u, u} chip), interp M hs = interp M ht ] := by
  tfae_have 1 → 3 := fun h M ↦ interp_eq_of_defEq M h hs ht
  tfae_have 3 → 2 := fun h ↦ h (syntaxModel chip)
  tfae_have 2 → 1 := defEq_of_interp_syntaxModel_eq hs ht
  tfae_finish

/-- Soundness and completeness biconditional (`main.tex:569-576`): `Γ ⊢ s = t : A` holds if and
only if `[[s]] = [[t]]` in every quantum-chip model `M`. -/
theorem defEq_iff_interp_all_models {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Γ t A) :
    DefEq chip Γ s t A ↔ ∀ (M : ChipModel.{u, u, u} chip), interp M hs = interp M ht :=
  (completeness_tfae hs ht).out 1 3

/-- Syntactic completeness biconditional (`main.tex:569-576`): `Γ ⊢ s = t : A` holds if and only
if `[[s]] = [[t]]` in the syntactic model `syntaxModel chip`. -/
theorem defEq_iff_interp_syntaxModel {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Γ t A) :
    DefEq chip Γ s t A ↔ interp (syntaxModel chip) hs = interp (syntaxModel chip) ht :=
  (completeness_tfae hs ht).out 1 2

/-- Universe-polymorphic transfer of semantic equality: equality in `syntaxModel chip` implies
equality in every model `M : ChipModel.{u, w₁, w₂} chip` across arbitrary universes `w₁, w₂`. -/
theorem interp_all_models_of_interp_syntaxModel {Γ : Ctx chip} {s t : Term chip} {A : Ty chip}
    (hs : HasType chip Γ s A) (ht : HasType chip Γ t A)
    (heq : interp (syntaxModel chip) hs = interp (syntaxModel chip) ht)
    (M : ChipModel.{u, w₁, w₂} chip) :
    interp M hs = interp M ht :=
  interp_eq_of_defEq M (defEq_of_interp_syntaxModel_eq hs ht heq) hs ht

/-! ### Non-degenerate joint-hypothesis witnesses on a two-qubit quantum chip -/

/-- Concrete two-qubit quantum chip with two qubits `Fin 2` and two native gates:
- `false`: single-qubit Hadamard `H` on qubit `0` of duration `20`,
- `true`: two-qubit `CNOT` on qubits `(0, 1)` of duration `50`. -/
@[reducible, expose] def exampleTwoQubitChip : QuantumChip.{0} where
  Q := Fin 2
  G := Bool
  arity := fun b ↦
    match b with
    | false => 1
    | true => 2
  arity_pos := fun b ↦ by cases b <;> decide
  qubits := fun b ↦
    match b with
    | false => fun _ ↦ (0 : Fin 2)
    | true => fun i ↦ i
  qubits_injective := fun b ↦
    match b with
    | false => fun i j _ ↦ Subsingleton.elim i j
    | true => fun _ _ h ↦ h
  duration := fun b ↦
    match b with
    | false => 20
    | true => 50

/-- Input context `0 :^(-70) q₀, 1 :^(-50) q₁` for the two-qubit Bell-state pulse schedule. -/
def bellScheduleCtx : Ctx exampleTwoQubitChip :=
  [(0, -70, .qubit 0), (1, -50, .qubit 1)]

/-- Bell-state pulse schedule `CNOT(H(0), 1)` on `exampleTwoQubitChip`. -/
def bellScheduleTerm : Term exampleTwoQubitChip :=
  .gate true (fun i ↦
    match i with
    | ⟨0, _⟩ => .gate false (fun _ ↦ .fvar 0)
    | ⟨1, _⟩ => .fvar 1)

/-- The Bell-state pulse schedule `CNOT(H(0), 1)` is well-typed with input timestamps `-70` on
qubit `0` and `-50` on qubit `1`, outputting `q₀ ⊗ q₁` at time `0`. -/
theorem hasType_bellSchedule :
    HasType exampleTwoQubitChip bellScheduleCtx bellScheduleTerm
      (.tensor (.qubit 0) (.qubit 1)) := by
  have hH : HasType exampleTwoQubitChip [(0, -20, .qubit 0)]
      (.gate false (fun _ ↦ .fvar 0)) (.qubit 0) := by
    have h0 := HasType.gate (chip := exampleTwoQubitChip) false
      (fun _ ↦ [(0, 0, .qubit (0 : Fin 2))]) (fun _ ↦ .fvar 0)
      (fun _ ↦ HasType.var (chip := exampleTwoQubitChip) 0 (.qubit (0 : Fin 2)))
      (by simp [ctxValid_cons_iff])
    simpa [exampleTwoQubitChip, concatCtx_eq_flatten, gateOutTy_eq_tensorTyList] using h0
  let Γs : Fin (exampleTwoQubitChip.arity true) → Ctx exampleTwoQubitChip := fun i ↦
    match i with
    | ⟨0, _⟩ => [(0, -20, .qubit 0)]
    | ⟨1, _⟩ => [(1, 0, .qubit 1)]
  let ts : Fin (exampleTwoQubitChip.arity true) → Term exampleTwoQubitChip := fun i ↦
    match i with
    | ⟨0, _⟩ => .gate false (fun _ ↦ .fvar 0)
    | ⟨1, _⟩ => .fvar 1
  have hsub : ∀ i : Fin (exampleTwoQubitChip.arity true),
      HasType exampleTwoQubitChip (Γs i) (ts i) (.qubit (exampleTwoQubitChip.qubits true i)) := by
    intro i
    fin_cases i
    · exact hH
    · exact HasType.var (chip := exampleTwoQubitChip) 1 (.qubit (1 : Fin 2))
  have hctx : concatCtx (fun i ↦ shiftCtx (-(exampleTwoQubitChip.duration true : ℤ)) (Γs i)) =
      bellScheduleCtx := by
    simp [exampleTwoQubitChip, bellScheduleCtx, Γs, concatCtx_eq_flatten, List.ofFn_succ]
  have hval : CtxValid (concatCtx fun i ↦
      shiftCtx (-(exampleTwoQubitChip.duration true : ℤ)) (Γs i)) := by
    rw [hctx]
    simp [bellScheduleCtx, ctxValid_cons_iff]
  have hCNOT := HasType.gate (chip := exampleTwoQubitChip) true Γs ts hsub hval
  have hout : gateOutTy (chip := exampleTwoQubitChip) true = .tensor (.qubit 0) (.qubit 1) := by
    simp [exampleTwoQubitChip, gateOutTy_eq_tensorTyList, List.ofFn_succ]
  rw [hctx, hout] at hCNOT
  exact hCNOT

/-- Concrete judgemental equality witness on `bellScheduleTerm`: η-expanding its output pair
recovers `bellScheduleTerm`, hence both sides have equal interpretations in every model by
Corollary 14 (`completeness_tfae`). -/
theorem defEq_bellSchedule_eta :
    DefEq exampleTwoQubitChip bellScheduleCtx
      (Term.mkLetPair 2 3 bellScheduleTerm (.pair (.fvar 2) (.fvar 3)))
      bellScheduleTerm (.tensor (.qubit 0) (.qubit 1)) :=
  DefEq.eta_pair_mk (by decide : (2 : Var) ≠ 3) hasType_bellSchedule

/-- Concrete non-degenerate pulse-signal model of `exampleTwoQubitChip` constructed from real-valued
channel pulse waveforms (amplitude `1` on `H`, amplitude `2` on `CNOT`). -/
noncomputable def examplePulseChipModel : ChipModel.{0, 0, 0} exampleTwoQubitChip :=
  pulseSignalChipModelOfChannels exampleTwoQubitChip fun g _ _ ↦ if g then (2 : ℝ) else (1 : ℝ)

/-- Witness that `pulseSignalModel (Fin 2)` is non-degenerate: its hom-set `[(-20, 0)] ⟶ [(0, 0)]`
contains at least two distinct pulse morphisms (amplitude `0` vs amplitude `1`). -/
theorem pulseSignalModel_nondegenerate :
    ∃ (f g : PulseSignalHom (Q := Fin 2) [(-20, 0)] [(0, 0)]), f ≠ g := by
  let xs : PulseSignalObj (Fin 2) := [(-20, 0)]
  let ys : PulseSignalObj (Fin 2) := [(0, 0)]
  let f : PulseSignalHom xs ys :=
    { perm := Equiv.refl _
      qubit_eq := fun i ↦ by fin_cases i; rfl
      time_le := fun i ↦ by fin_cases i; decide
      signal := fun _ _ ↦ (0 : ℝ) }
  let g : PulseSignalHom xs ys :=
    { perm := Equiv.refl _
      qubit_eq := fun i ↦ by fin_cases i; rfl
      time_le := fun i ↦ by fin_cases i; decide
      signal := fun _ _ ↦ (1 : ℝ) }
  refine ⟨f, g, fun h ↦ ?_⟩
  have hsig := congrArg (fun m : PulseSignalHom xs ys ↦
    m.signal ⟨0, by decide⟩ ⟨(-1 : ℝ), by simp [xs], by simp [ys]⟩) h
  dsimp only [f, g] at hsig
  norm_num at hsig

/-- Concrete joint instantiation of Theorem 13 (`syntax_isInitial`) and Corollary 14
(`defEq_iff_interp_all_models`) on `exampleTwoQubitChip`, `bellScheduleTerm`, and
`examplePulseChipModel`. -/
theorem bellSchedule_interp_eq_examplePulseChipModel :
    interp examplePulseChipModel (defEq_bellSchedule_eta.hasType_left) =
      interp examplePulseChipModel hasType_bellSchedule :=
  (defEq_iff_interp_all_models defEq_bellSchedule_eta.hasType_left hasType_bellSchedule).mp
    defEq_bellSchedule_eta examplePulseChipModel

end Papers.arxiv_2510_03130
