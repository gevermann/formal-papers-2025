/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04168.DualSDP
public import Cslib.Probability.StatisticalDistance

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Adaptive Quantum Oracle Adversaries and the Dynamic OTM Simulator

This module formalizes the adaptive `q`-query quantum oracle adversary model (`Hyb₁`,
`main.tex:758-763`), its Schrödinger- and Heisenberg-picture trajectory semantics (`subState`,
`dualSubState`, `trajPMF`, `realExec`), the dynamic at-most-one-query simulator `otmSimulator`,
and the coupling bound reducing statistical distance to the probability of accepting queries to
both hardware oracles (`O₀` and `O₁`).

## Main definitions

* `Papers.arxiv_2501_04168.QuantumOracleAdversary`: Adaptive `q`-query quantum adversary with
  arbitrary finite-dimensional workspace register and classical access to `(O₀, O₁)`.
* `Papers.arxiv_2501_04168.realExec`: Real execution distribution of an adversary against
  Protocol 1 (`OTMPrep(n, m₀, m₁)`).
* `Papers.arxiv_2501_04168.otmSimulator`: Dynamic at-most-one-query simulator
  (`OneQuerySimulator`) that simulates `none` until the adversary's first accepting query
  `(α*, x*)`, makes a single ideal query `g(α*)`, and locks out oracle `1 - α*` thereafter.

## Main results

* `Papers.arxiv_2501_04168.dist_realExec_otmSimulator_le_bothAccepted`: The statistical distance
  between real execution and `otmSimulator` is bounded by the real-execution probability that the
  adversary makes accepting queries to both `O₀` and `O₁`.

## References

* L. Stambler, *Quantum One-Time Memories from Stateless Hardware, Random Access Codes, and Simple
  Nonconvex Optimization*, arXiv:2501.04168, Section 4.
-/

public section

namespace Papers.arxiv_2501_04168

open Cslib.Quantum Cslib.Probability.PMF
open scoped Matrix ComplexOrder NNReal Cslib.Probability.PMF

/-! ### Adaptive `q`-Query Quantum Oracle Adversary -/

/-- An adaptive `q`-query quantum adversary with classical access to two stateless hardware oracles
`(O₀, O₁)` (`Hyb₁`, `main.tex:758-763`). After an initial CPTP channel `init` mapping the `n`-qubit
QRAC state into an arbitrary finite-dimensional workspace `Work`, the adversary performs `q`
adaptive rounds, each applying a quantum instrument `step j hist` conditioned on the prior
query-response transcript to emit query `(α_j, x_j) ∈ Bool × (Fin n → Bool)`, followed by a final
transcript-dependent POVM `finalMeas` producing an output in `Out`. -/
@[ext]
structure QuantumOracleAdversary (Msg Out Work KrausInit Kraus : Type*)
    [Fintype Out] [Fintype Work] [DecidableEq Work] [Fintype KrausInit] [Fintype Kraus]
    (n q : ℕ) where
  /-- Initial CPTP channel embedding the `n`-qubit QRAC state into workspace `Work`. -/
  init : QuantumInstrument Unit (Fin n → Bool) Work KrausInit
  /-- Adaptive round-`j` quantum instrument conditioned on the prior classical transcript. -/
  step : (j : Fin q) →
    (Fin j.1 → Bool × (Fin n → Bool) × Option Msg) →
    QuantumInstrument (Bool × (Fin n → Bool)) Work Work Kraus
  /-- Final POVM conditioned on the full classical query-response transcript. -/
  finalMeas : (Fin q → Bool × (Fin n → Bool) × Option Msg) → POVM Out Work

section AdversaryExecution

variable {Msg Out Work KrausInit Kraus : Type*}
  [Fintype Out] [Fintype Work] [DecidableEq Work] [Fintype KrausInit] [Fintype Kraus]
  {n q : ℕ}

/-- Every `QuantumOracleAdversary` has a nonempty output type `Out` (since `Fin n → Bool` is
nonempty and the initial channel and final POVM are trace-preserving). -/
theorem QuantumOracleAdversary.nonempty_out
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) : Nonempty Out := by
  have hWork : Nonempty Work := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦
      M (fun _ ↦ false) (fun _ ↦ false)) adv.init.sum_kraus
    simp only [Matrix.one_apply_eq, Matrix.sum_apply, Matrix.mul_apply,
      Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨w⟩ := hWork
  by_contra hOut
  rw [not_nonempty_iff] at hOut
  let dummyHist : Fin q → Bool × (Fin n → Bool) × Option Msg :=
    fun _ ↦ (false, fun _ ↦ false, none)
  have h2 := congrArg (fun M : Matrix Work Work ℂ ↦ M w w) (adv.finalMeas dummyHist).sum_effect
  simp only [Matrix.one_apply_eq, Matrix.sum_apply, Finset.univ_eq_empty,
    Finset.sum_empty] at h2
  exact zero_ne_one h2

/-- Null oracle returning `none` on every query. -/
def nullOracle (Msg : Type*) (n : ℕ) : Bool → (Fin n → Bool) → Option Msg :=
  fun _ _ ↦ none

/-- Evaluation of `nullOracle`. -/
@[simp] theorem nullOracle_apply (Msg : Type*) (n : ℕ) (β : Bool) (x : Fin n → Bool) :
    nullOracle Msg n β x = none := by
  unfold nullOracle
  rfl

/-- Real Protocol 1 oracle pair `(FuzzyLock_{r₀, m₀}, FuzzyLock_{r₁, m₁})`. -/
def realOracle {Msg : Type*} {n : ℕ} (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg) :
    Bool → (Fin n → Bool) → Option Msg :=
  fun β x ↦ if β then fuzzyLock r₁ m₁ x else fuzzyLock r₀ m₀ x

/-- Evaluation of `realOracle`. -/
theorem realOracle_apply {Msg : Type*} {n : ℕ} (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg)
    (β : Bool) (x : Fin n → Bool) :
    realOracle r₀ r₁ m₀ m₁ β x = if β then fuzzyLock r₁ m₁ x else fuzzyLock r₀ m₀ x := by
  unfold realOracle
  rfl

/-- Single-oracle lockout oracle that answers `FuzzyLock_{r_α, m}` on oracle `α` and always returns
`none` on oracle `!α`. -/
def lockOracle {Msg : Type*} {n : ℕ} (r₀ r₁ : Fin n → Bool) (α : Bool) (m : Msg) :
    Bool → (Fin n → Bool) → Option Msg :=
  fun β x ↦ if β = α then fuzzyLock (if α then r₁ else r₀) m x else none

/-- Classical query-response transcript induced by oracle `O` on query sequence `qs`. -/
def transcript {Msg : Type*} {n k : ℕ} (O : Bool → (Fin n → Bool) → Option Msg)
    (qs : Fin k → Bool × (Fin n → Bool)) : Fin k → Bool × (Fin n → Bool) × Option Msg :=
  fun i ↦ ((qs i).1, (qs i).2, O (qs i).1 (qs i).2)

/-- Evaluation of `transcript` at round `i`. -/
theorem transcript_apply {Msg : Type*} {n k : ℕ} (O : Bool → (Fin n → Bool) → Option Msg)
    (qs : Fin k → Bool × (Fin n → Bool)) (i : Fin k) :
    transcript O qs i = ((qs i).1, (qs i).2, O (qs i).1 (qs i).2) := by
  unfold transcript
  rfl

/-- Prefix restriction `Fin q → α` to `Fin k → α` for `k ≤ q`. -/
def takePrefix {α : Type*} {k m : ℕ} (hk : k ≤ m) (qs : Fin m → α) : Fin k → α :=
  fun i ↦ qs (Fin.castLE hk i)

/-- Evaluation of `takePrefix` at index `i`. -/
theorem takePrefix_apply {α : Type*} {k m : ℕ} (hk : k ≤ m) (qs : Fin m → α) (i : Fin k) :
    takePrefix hk qs i = qs (Fin.castLE hk i) := by
  unfold takePrefix
  rfl

/-- Composing two prefix restrictions collapses to a single prefix restriction. -/
theorem takePrefix_takePrefix {α : Type*} {k₁ k₂ m : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂ : k₂ ≤ m)
    (qs : Fin m → α) :
    takePrefix h₁₂ (takePrefix h₂ qs) = takePrefix (Nat.le_trans h₁₂ h₂) qs := by
  funext i
  rfl

/-- Non-dependent `Fin.snoc` helper avoiding dependent-motive elaboration friction. -/
private def snocFn {m : ℕ} {α : Type*} (f : Fin m → α) (a : α) : Fin (m + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) f a

private theorem snocFn_castSucc {m : ℕ} {α : Type*} (f : Fin m → α) (a : α) (i : Fin m) :
    snocFn f a i.castSucc = f i := by
  simp [snocFn]

private theorem snocFn_last {m : ℕ} {α : Type*} (f : Fin m → α) (a : α) :
    snocFn f a (Fin.last m) = a := by
  simp [snocFn]

private theorem init_snocFn {m : ℕ} {α : Type*} (f : Fin m → α) (a : α) :
    Fin.init (snocFn f a) = f := by
  funext i
  simp [Fin.init, snocFn]

/-- Splitting equivalence `(Fin (m + 1) → α) ≃ (Fin m → α) × α` via `Fin.init` / `snocFn`. -/
private def splitSnocEquiv (m : ℕ) (α : Type*) : (Fin (m + 1) → α) ≃ (Fin m → α) × α where
  toFun f := (Fin.init f, f (Fin.last m))
  invFun p := snocFn p.1 p.2
  left_inv f := Fin.snoc_init_self f
  right_inv p := Prod.ext (init_snocFn p.1 p.2) (snocFn_last p.1 p.2)

/-- Helper: construct a `PMF` on a finite type from nonnegative real weights summing to `1`. -/
private noncomputable def pmfOfReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hnn : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a), hsum, ENNReal.ofReal_one])

private theorem pmfOfReal_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hnn : ∀ a, 0 ≤ w a) (hsum : ∑ a : α, w a = 1) (a : α) :
    ((pmfOfReal w hnn hsum) a).toReal = w a := by
  simp only [pmfOfReal, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn a)]

/-- Unnormalized quantum sub-state of `adv` after `k` queries `qs : Fin k → Bool × (Fin n → Bool)`
under classical oracle `O`, starting from `n`-qubit state `ρ`. -/
noncomputable def subState (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    (k : ℕ) → (hk : k ≤ q) → (Fin k → Bool × (Fin n → Bool)) →
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ → Matrix Work Work ℂ
  | 0, _, _, ρ => adv.init.apply () ρ
  | k + 1, hk, qs, ρ =>
      let prev := subState adv O k (Nat.le_of_succ_le hk) (Fin.init qs) ρ
      (adv.step ⟨k, hk⟩ (transcript O (Fin.init qs))).apply (qs (Fin.last k)) prev

/-- Heisenberg-picture dual pullback of `subState`: maps an observable `B` on `Work` after `k`
queries back to an observable on the initial `n`-qubit QRAC register `ℂ^{Fin n → Bool}`. -/
noncomputable def dualSubState (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    (k : ℕ) → (hk : k ≤ q) → (Fin k → Bool × (Fin n → Bool)) →
    Matrix Work Work ℂ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _, _, B => adv.init.dualApply () B
  | k + 1, hk, qs, B =>
      dualSubState adv O k (Nat.le_of_succ_le hk) (Fin.init qs)
        ((adv.step ⟨k, hk⟩ (transcript O (Fin.init qs))).dualApply (qs (Fin.last k)) B)

/-- Continuation of `adv` for `d` additional queries starting from step `k₀` with intermediate
workspace sub-state `ρ₀`. -/
noncomputable def subStateFrom (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k₀ : ℕ) :
    (d : ℕ) → (hd : k₀ + d ≤ q) → (Fin (k₀ + d) → Bool × (Fin n → Bool)) →
    Matrix Work Work ℂ → Matrix Work Work ℂ
  | 0, _, _, ρ₀ => ρ₀
  | d + 1, hd, qs, ρ₀ =>
      let prev := subStateFrom adv O k₀ d (Nat.le_of_succ_le hd) (Fin.init qs) ρ₀
      (adv.step ⟨k₀ + d, hd⟩ (transcript O (Fin.init qs))).apply (qs (Fin.last (k₀ + d))) prev

/-- Base case of `subState` at `k = 0`. -/
theorem subState_zero (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (qs : Fin 0 → Bool × (Fin n → Bool))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    subState adv O 0 (Nat.zero_le q) qs ρ = adv.init.apply () ρ := by
  unfold subState
  rfl

/-- Recursive step of `subState` at `k + 1`. -/
theorem subState_succ (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k : ℕ) (hk : k + 1 ≤ q)
    (qs : Fin (k + 1) → Bool × (Fin n → Bool)) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    subState adv O (k + 1) hk qs ρ =
      (adv.step ⟨k, hk⟩ (transcript O (Fin.init qs))).apply (qs (Fin.last k))
        (subState adv O k (Nat.le_of_succ_le hk) (Fin.init qs) ρ) := by
  rw [subState]

/-- `subState` preserves positive semidefiniteness. -/
theorem subState_posSemidef
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
      ρ.PosSemidef → (subState adv O k hk qs ρ).PosSemidef
  | 0, _, _, _, hρ => adv.init.apply_posSemidef () hρ
  | k + 1, hk, qs, _, hρ =>
      (adv.step ⟨k, hk⟩ _).apply_posSemidef (qs (Fin.last k))
        (subState_posSemidef adv O k (Nat.le_of_succ_le hk) (Fin.init qs) hρ)

private theorem subStateFrom_posSemidef
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k₀ : ℕ) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ q) (qs : Fin (k₀ + d) → Bool × (Fin n → Bool))
      {ρ₀ : Matrix Work Work ℂ},
      ρ₀.PosSemidef → (subStateFrom adv O k₀ d hd qs ρ₀).PosSemidef
  | 0, _, _, _, hρ₀ => hρ₀
  | d + 1, hd, qs, _, hρ₀ =>
      (adv.step ⟨k₀ + d, hd⟩ _).apply_posSemidef (qs (Fin.last (k₀ + d)))
        (subStateFrom_posSemidef adv O k₀ d (Nat.le_of_succ_le hd) (Fin.init qs) hρ₀)

/-- `dualSubState` preserves positive semidefiniteness. -/
theorem dualSubState_posSemidef
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      {B : Matrix Work Work ℂ},
      B.PosSemidef → (dualSubState adv O k hk qs B).PosSemidef
  | 0, _, _, _, hB => adv.init.dualApply_posSemidef () hB
  | k + 1, hk, qs, _, hB =>
      dualSubState_posSemidef adv O k (Nat.le_of_succ_le hk) (Fin.init qs)
        ((adv.step ⟨k, hk⟩ _).dualApply_posSemidef (qs (Fin.last k)) hB)

private theorem dualSubState_add
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      (B₁ B₂ : Matrix Work Work ℂ),
      dualSubState adv O k hk qs (B₁ + B₂) =
        dualSubState adv O k hk qs B₁ + dualSubState adv O k hk qs B₂
  | 0, _, _, B₁, B₂ => adv.init.dualApply_add () B₁ B₂
  | k + 1, hk, qs, B₁, B₂ => by
      simp only [dualSubState, QuantumInstrument.dualApply_add]
      exact dualSubState_add adv O k (Nat.le_of_succ_le hk) (Fin.init qs) _ _

private theorem dualSubState_zero
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool)),
      dualSubState adv O k hk qs 0 = 0
  | 0, _, _ => adv.init.dualApply_zero ()
  | k + 1, hk, qs => by
      simp only [dualSubState, QuantumInstrument.dualApply_zero]
      exact dualSubState_zero adv O k (Nat.le_of_succ_le hk) (Fin.init qs)

private theorem dualSubState_sum {ι : Type*}
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg)
    (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
    (s : Finset ι) (B : ι → Matrix Work Work ℂ) :
    dualSubState adv O k hk qs (∑ i ∈ s, B i) = ∑ i ∈ s, dualSubState adv O k hk qs (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualSubState_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, dualSubState_add, ih]

private theorem trace_mul_subState
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      (B : Matrix Work Work ℂ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (B * subState adv O k hk qs ρ).trace = (dualSubState adv O k hk qs B * ρ).trace
  | 0, _, _, B, ρ => adv.init.trace_mul_apply () B ρ
  | k + 1, hk, qs, B, ρ => by
      simp only [subState, dualSubState]
      rw [QuantumInstrument.trace_mul_apply]
      exact trace_mul_subState adv O k (Nat.le_of_succ_le hk) (Fin.init qs) _ ρ

/-- Trace of `subState` equals the Hilbert-Schmidt pairing of `dualSubState ... 1` with `ρ`. -/
theorem trace_subState_eq_dual
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg)
    (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (subState adv O k hk qs ρ).trace = (dualSubState adv O k hk qs 1 * ρ).trace := by
  simpa only [Matrix.one_mul] using trace_mul_subState adv O k hk qs 1 ρ

/-- `subState` at step `k` depends on `O` only at queries strictly before round `k - 1`. -/
theorem subState_congr_oracle
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O₁ O₂ : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (∀ i : Fin k, i.1 + 1 < k → O₁ (qs i).1 (qs i).2 = O₂ (qs i).1 (qs i).2) →
      subState adv O₁ k hk qs ρ = subState adv O₂ k hk qs ρ
  | 0, _, _, _, _ => rfl
  | k + 1, hk, qs, ρ, h => by
      simp only [subState]
      have htr : transcript O₁ (Fin.init qs) = transcript O₂ (Fin.init qs) := by
        funext i
        simp only [transcript, Fin.init]
        congr 2
        exact h i.castSucc (Nat.succ_lt_succ i.2)
      have hprev : subState adv O₁ k (Nat.le_of_succ_le hk) (Fin.init qs) ρ =
          subState adv O₂ k (Nat.le_of_succ_le hk) (Fin.init qs) ρ := by
        refine subState_congr_oracle adv O₁ O₂ k (Nat.le_of_succ_le hk) (Fin.init qs) ρ ?_
        intro i hi
        exact h i.castSucc (Nat.lt_trans hi (Nat.lt_succ_self k))
      rw [htr, hprev]

/-- `dualSubState` at step `k` depends on `O` only at queries strictly before round `k - 1`. -/
theorem dualSubState_congr_oracle
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O₁ O₂ : Bool → (Fin n → Bool) → Option Msg) :
    ∀ (k : ℕ) (hk : k ≤ q) (qs : Fin k → Bool × (Fin n → Bool))
      (B : Matrix Work Work ℂ),
      (∀ i : Fin k, i.1 + 1 < k → O₁ (qs i).1 (qs i).2 = O₂ (qs i).1 (qs i).2) →
      dualSubState adv O₁ k hk qs B = dualSubState adv O₂ k hk qs B
  | 0, _, _, _, _ => rfl
  | k + 1, hk, qs, B, h => by
      simp only [dualSubState]
      have htr : transcript O₁ (Fin.init qs) = transcript O₂ (Fin.init qs) := by
        funext i
        simp only [transcript, Fin.init]
        congr 2
        exact h i.castSucc (Nat.succ_lt_succ i.2)
      rw [htr]
      refine dualSubState_congr_oracle adv O₁ O₂ k (Nat.le_of_succ_le hk) (Fin.init qs) _ ?_
      intro i hi
      exact h i.castSucc (Nat.lt_trans hi (Nat.lt_succ_self k))

private theorem subStateFrom_comp
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k₀ : ℕ) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ q) (qs : Fin (k₀ + d) → Bool × (Fin n → Bool))
      (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      subStateFrom adv O k₀ d hd qs
        (subState adv O k₀ (Nat.le_trans (Nat.le_add_right k₀ d) hd)
          (takePrefix (Nat.le_add_right k₀ d) qs) ρ) =
      subState adv O (k₀ + d) hd qs ρ
  | 0, _, qs, ρ => by
      simp only [subStateFrom]
      congr 1
  | d + 1, hd, qs, ρ => by
      simp only [subStateFrom, subState]
      have hinit : takePrefix (Nat.le_add_right k₀ d) (Fin.init qs) =
          takePrefix (Nat.le_add_right k₀ (d + 1)) qs := by
        funext i
        rfl
      rw [← hinit, subStateFrom_comp adv O k₀ d (Nat.le_of_succ_le hd) (Fin.init qs) ρ]
      rfl

private theorem sum_subStateFrom_ext_trace
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k₀ : ℕ) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ q) (p : Fin k₀ → Bool × (Fin n → Bool))
      (ρ₀ : Matrix Work Work ℂ),
      ∑ qs : Fin (k₀ + d) → Bool × (Fin n → Bool),
        (if takePrefix (Nat.le_add_right k₀ d) qs = p then
          (subStateFrom adv O k₀ d hd qs ρ₀).trace else 0) = ρ₀.trace
  | 0, _, p, ρ₀ => by
      have htake : ∀ qs : Fin (k₀ + 0) → Bool × (Fin n → Bool),
          takePrefix (Nat.le_add_right k₀ 0) qs = qs := fun _ ↦ rfl
      simp only [subStateFrom, htake, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | d + 1, hd, p, ρ₀ => by
      have hreidx :
          ∑ qs : Fin (k₀ + (d + 1)) → Bool × (Fin n → Bool),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) qs = p then
              (subStateFrom adv O k₀ (d + 1) hd qs ρ₀).trace else 0) =
          ∑ z : (Fin (k₀ + d) → Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn z.1 z.2) = p then
              (subStateFrom adv O k₀ (d + 1) hd (snocFn z.1 z.2) ρ₀).trace else 0) :=
        Fintype.sum_equiv (splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) _ _ fun qs ↦ by
          have hq : snocFn ((splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) qs).1
              ((splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) qs).2 = qs :=
            Fin.snoc_init_self qs
          simp only [hq]
      rw [hreidx, Fintype.sum_prod_type]
      have hstep (qs' : Fin (k₀ + d) → Bool × (Fin n → Bool)) :
          ∑ a : Bool × (Fin n → Bool),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn qs' a) = p then
              (subStateFrom adv O k₀ (d + 1) hd (snocFn qs' a) ρ₀).trace else 0) =
          if takePrefix (Nat.le_add_right k₀ d) qs' = p then
            (subStateFrom adv O k₀ d (Nat.le_of_succ_le hd) qs' ρ₀).trace else 0 := by
        have hpref (a : Bool × (Fin n → Bool)) :
            takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn qs' a) =
              takePrefix (Nat.le_add_right k₀ d) qs' := by
          funext i
          exact snocFn_castSucc qs' a (Fin.castLE (Nat.le_add_right k₀ d) i)
        simp_rw [hpref]
        split_ifs
        · simp only [subStateFrom, init_snocFn]
          have hlast (x : Bool × (Fin n → Bool)) : snocFn qs' x (Fin.last (k₀ + d)) = x :=
            snocFn_last qs' x
          simp_rw [hlast]
          exact (adv.step ⟨k₀ + d, hd⟩ (transcript O qs')).sum_trace_apply _
        · simp
      simp_rw [hstep]
      exact sum_subStateFrom_ext_trace adv O k₀ d (Nat.le_of_succ_le hd) p ρ₀

/-- Summing `dualSubState ... 1` over all extensions of a fixed prefix `p` collapses back to `p`. -/
theorem sum_dualSubState_ext
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k₀ : ℕ) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ q) (p : Fin k₀ → Bool × (Fin n → Bool)),
      ∑ qs : Fin (k₀ + d) → Bool × (Fin n → Bool),
        (if takePrefix (Nat.le_add_right k₀ d) qs = p then
          dualSubState adv O (k₀ + d) hd qs 1 else 0) =
      dualSubState adv O k₀ (Nat.le_trans (Nat.le_add_right k₀ d) hd) p 1
  | 0, _, p => by
      have htake : ∀ qs : Fin (k₀ + 0) → Bool × (Fin n → Bool),
          takePrefix (Nat.le_add_right k₀ 0) qs = qs := fun _ ↦ rfl
      simp only [htake, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
  | d + 1, hd, p => by
      have hreidx :
          ∑ qs : Fin (k₀ + (d + 1)) → Bool × (Fin n → Bool),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) qs = p then
              dualSubState adv O (k₀ + (d + 1)) hd qs 1 else 0) =
          ∑ z : (Fin (k₀ + d) → Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn z.1 z.2) = p then
              dualSubState adv O (k₀ + (d + 1)) hd (snocFn z.1 z.2) 1 else 0) :=
        Fintype.sum_equiv (splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) _ _ fun qs ↦ by
          have hq : snocFn ((splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) qs).1
              ((splitSnocEquiv (k₀ + d) (Bool × (Fin n → Bool))) qs).2 = qs :=
            Fin.snoc_init_self qs
          simp only [hq]
      rw [hreidx, Fintype.sum_prod_type]
      have hstep (qs' : Fin (k₀ + d) → Bool × (Fin n → Bool)) :
          ∑ a : Bool × (Fin n → Bool),
            (if takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn qs' a) = p then
              dualSubState adv O (k₀ + (d + 1)) hd (snocFn qs' a) 1 else 0) =
          if takePrefix (Nat.le_add_right k₀ d) qs' = p then
            dualSubState adv O (k₀ + d) (Nat.le_of_succ_le hd) qs' 1 else 0 := by
        have hpref (a : Bool × (Fin n → Bool)) :
            takePrefix (Nat.le_add_right k₀ (d + 1)) (snocFn qs' a) =
              takePrefix (Nat.le_add_right k₀ d) qs' := by
          funext i
          exact snocFn_castSucc qs' a (Fin.castLE (Nat.le_add_right k₀ d) i)
        simp_rw [hpref]
        split_ifs
        · simp only [dualSubState, init_snocFn, snocFn_last]
          rw [← dualSubState_sum, QuantumInstrument.sum_dualApply_one]
          rfl
        · simp
      simp_rw [hstep]
      exact sum_dualSubState_ext adv O k₀ d (Nat.le_of_succ_le hd) p

/-- Summing `(subState ...).trace` over all extensions of a fixed prefix `p` equals the trace at
prefix `p`. -/
theorem sum_subState_ext_trace
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ q)
    (p : Fin k₁ → Bool × (Fin n → Bool)) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ qs : Fin k₂ → Bool × (Fin n → Bool),
      (if takePrefix hk₁₂ qs = p then (subState adv O k₂ hk₂ qs ρ).trace else 0) =
    (subState adv O k₁ (Nat.le_trans hk₁₂ hk₂) p ρ).trace := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  have hterm (qs : Fin (k₁ + d) → Bool × (Fin n → Bool)) :
      (if takePrefix (Nat.le_add_right k₁ d) qs = p then
        (subState adv O (k₁ + d) hk₂ qs ρ).trace else 0) =
      if takePrefix (Nat.le_add_right k₁ d) qs = p then
        (subStateFrom adv O k₁ d hk₂ qs
          (subState adv O k₁ (Nat.le_trans (Nat.le_add_right k₁ d) hk₂) p ρ)).trace else 0 := by
    split_ifs with h
    · rw [← h, subStateFrom_comp]
    · rfl
  simp_rw [hterm]
  exact sum_subStateFrom_ext_trace adv O k₁ d hk₂ p _

private theorem sum_subState_trace
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k : ℕ) (hk : k ≤ q)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ qs : Fin k → Bool × (Fin n → Bool), (subState adv O k hk qs ρ).trace = ρ.trace := by
  have h0 := sum_subState_ext_trace adv O (Nat.zero_le k) hk Fin.elim0 ρ
  have heq : ∀ qs : Fin k → Bool × (Fin n → Bool),
      takePrefix (Nat.zero_le k) qs = Fin.elim0 := fun _ ↦ funext fun i ↦ Fin.elim0 i
  simp only [heq, ↓reduceIte] at h0
  rw [h0, subState]
  have hsum := adv.init.sum_trace_apply ρ
  simpa only [Fintype.sum_unique] using hsum

/-- Summing `dualSubState ... 1` over all length-`k` query sequences yields the identity. -/
theorem sum_dualSubState_all
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (k : ℕ) (hk : k ≤ q) :
    ∑ qs : Fin k → Bool × (Fin n → Bool), dualSubState adv O k hk qs 1 = 1 := by
  have h0 := sum_dualSubState_ext adv O 0 k (by simpa using hk) Fin.elim0
  have heq : ∀ qs : Fin (0 + k) → Bool × (Fin n → Bool),
      takePrefix (Nat.le_add_right 0 k) qs = Fin.elim0 := fun _ ↦ funext fun i ↦ Fin.elim0 i
  simp only [heq, ↓reduceIte] at h0
  have hcast : ∀ (m : ℕ) (hm : m = k) (hmq : m ≤ q),
      ∑ qs : Fin m → Bool × (Fin n → Bool), dualSubState adv O m hmq qs 1 =
      ∑ qs : Fin k → Bool × (Fin n → Bool), dualSubState adv O k hk qs 1 := by
    intro m hm hmq
    subst hm
    rfl
  rw [← hcast (0 + k) (Nat.zero_add k) (by simpa using hk), h0, dualSubState]
  have hsum := adv.init.sum_dualApply_one
  simpa only [Fintype.sum_unique] using hsum

/-- Joint trajectory probability `Pr[queries = qs, output = out]` when executing `adv` with
classical oracle `O` on initial state `ρ`. -/
noncomputable def trajProb (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (z : (Fin q → Bool × (Fin n → Bool)) × Out) : ℝ :=
  (adv.finalMeas (transcript O z.1)).densityProb (subState adv O q le_rfl z.1 ρ) z.2

private theorem trajProb_nonneg
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ρ.PosSemidef) (z : (Fin q → Bool × (Fin n → Bool)) × Out) :
    0 ≤ trajProb adv O ρ z :=
  POVM.densityProb_nonneg _ (subState_posSemidef adv O q le_rfl z.1 hρ) z.2

private theorem sum_trajProb_out
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (qs : Fin q → Bool × (Fin n → Bool)) :
    ∑ out : Out, trajProb adv O ρ (qs, out) = (subState adv O q le_rfl qs ρ).trace.re :=
  (adv.finalMeas (transcript O qs)).sum_densityProb (subState adv O q le_rfl qs ρ)

private theorem sum_trajProb
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∑ z : (Fin q → Bool × (Fin n → Bool)) × Out, trajProb adv O ρ z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_trajProb_out, ← Complex.re_sum, sum_subState_trace, hρ.trace_eq_one,
    Complex.one_re]

/-- Full trajectory distribution `(queries, out)` of `adv` with oracle `O` on density matrix `ρ`. -/
noncomputable def trajPMF (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) : PMF ((Fin q → Bool × (Fin n → Bool)) × Out) :=
  pmfOfReal (trajProb adv O ρ) (trajProb_nonneg adv O hρ.posSemidef) (sum_trajProb adv O hρ)

/-- Pointwise evaluation of `trajPMF` as a real probability. -/
theorem trajPMF_apply_toReal (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (z : (Fin q → Bool × (Fin n → Bool)) × Out) :
    (trajPMF adv O ρ hρ z).toReal =
      (adv.finalMeas (transcript O z.1)).densityProb (subState adv O q le_rfl z.1 ρ) z.2 := by
  unfold trajPMF trajProb
  exact pmfOfReal_apply_toReal _ _ _ z

/-- Output distribution of `adv` interacting with classical oracle `O` on density matrix `ρ`. -/
noncomputable def execDist (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (O : Bool → (Fin n → Bool) → Option Msg) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) : PMF Out :=
  (trajPMF adv O ρ hρ).map Prod.snd

/-- Real execution distribution of `adv` against Protocol 1 (`OTMPrep(n, m₀, m₁)`): samples
`(r₀, r₁)` uniformly, prepares `qracState r₀ r₁`, and runs `adv` with `(O₀, O₁)`. -/
noncomputable def realExec (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (m₀ m₁ : Msg) : PMF Out :=
  (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).bind fun rs ↦
    execDist adv (realOracle rs.1 rs.2 m₀ m₁) (qracState rs.1 rs.2)
      (isDensityMatrix_qracState rs.1 rs.2)

/-- Bind-and-map characterization of `realExec`. -/
theorem realExec_eq (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (m₀ m₁ : Msg) :
    realExec adv m₀ m₁ =
      (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).bind fun rs ↦
        (trajPMF adv (realOracle rs.1 rs.2 m₀ m₁) (qracState rs.1 rs.2)
          (isDensityMatrix_qracState rs.1 rs.2)).map Prod.snd := by
  unfold realExec execDist
  rfl

/-! ### Accepting Queries, First Accepting Query, and the Dynamic Simulator -/

/-- Whether query `qry = (β, x)` is accepted by `FuzzyLock_{r_β}`. -/
def isAcc {n : ℕ} (r₀ r₁ : Fin n → Bool) (qry : Bool × (Fin n → Bool)) : Prop :=
  fuzzyAccept (if qry.1 then r₁ else r₀) qry.2

/-- Characterization of `isAcc`. -/
theorem isAcc_iff {n : ℕ} (r₀ r₁ : Fin n → Bool) (qry : Bool × (Fin n → Bool)) :
    isAcc r₀ r₁ qry ↔ fuzzyAccept (if qry.1 then r₁ else r₀) qry.2 := by
  unfold isAcc
  rfl

instance instDecidableIsAcc {n : ℕ} (r₀ r₁ : Fin n → Bool) (qry : Bool × (Fin n → Bool)) :
    Decidable (isAcc r₀ r₁ qry) :=
  inferInstanceAs (Decidable (fuzzyAccept (if qry.1 then r₁ else r₀) qry.2))

/-- Index of the first accepting query in `qs`, or `none` if no query accepts. -/
def firstAcc {n q : ℕ} (r₀ r₁ : Fin n → Bool) (qs : Fin q → Bool × (Fin n → Bool)) :
    Option (Fin q) :=
  if h : ∃ j : Fin q, isAcc r₀ r₁ (qs j) then
    some (Finset.min' (Finset.univ.filter fun j : Fin q ↦ isAcc r₀ r₁ (qs j))
      (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩))
  else none

/-- `firstAcc r₀ r₁ qs = none` iff no query in `qs` is accepted. -/
theorem firstAcc_eq_none_iff {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (qs : Fin q → Bool × (Fin n → Bool)) :
    firstAcc r₀ r₁ qs = none ↔ ∀ j : Fin q, ¬ isAcc r₀ r₁ (qs j) := by
  unfold firstAcc
  split_ifs with h
  · simp [h]
  · push Not at h
    simp [h]

/-- `firstAcc r₀ r₁ qs = some j` iff `j` accepts and no earlier index accepts. -/
theorem firstAcc_eq_some_iff {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (qs : Fin q → Bool × (Fin n → Bool)) (j : Fin q) :
    firstAcc r₀ r₁ qs = some j ↔
      isAcc r₀ r₁ (qs j) ∧ ∀ i : Fin q, i < j → ¬ isAcc r₀ r₁ (qs i) := by
  unfold firstAcc
  let S : Finset (Fin q) := Finset.univ.filter fun k : Fin q ↦ isAcc r₀ r₁ (qs k)
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro hmin
      subst hmin
      have hmem : S.min' (let ⟨k, hk⟩ := h; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩) ∈
          S := Finset.min'_mem S _
      refine ⟨(Finset.mem_filter.mp hmem).2, fun i hi hacc ↦ ?_⟩
      have hle := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hacc⟩)
      exact not_lt.mpr hle hi
    · rintro ⟨hj, hprev⟩
      apply le_antisymm
      · exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      · exact Finset.le_min' S _ _ fun i hi ↦ by
          by_contra hlt
          exact hprev i (not_le.mp hlt) (Finset.mem_filter.mp hi).2
  · simp only [false_iff]
    rintro ⟨hj, _⟩
    exact h ⟨j, hj⟩

/-- Predicate stating that prefix `p : Fin (j.1 + 1) → ...` accepts at `j` and nowhere earlier. -/
def isFirstAccPrefix {n q : ℕ} (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) : Prop :=
  isAcc r₀ r₁ (p (Fin.last j.1)) ∧ ∀ i : Fin j.1, ¬ isAcc r₀ r₁ (p i.castSucc)

/-- Characterization of `isFirstAccPrefix`. -/
theorem isFirstAccPrefix_iff {n q : ℕ} (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) :
    isFirstAccPrefix r₀ r₁ j p ↔
      isAcc r₀ r₁ (p (Fin.last j.1)) ∧ ∀ i : Fin j.1, ¬ isAcc r₀ r₁ (p i.castSucc) := by
  unfold isFirstAccPrefix
  rfl

instance instDecidableIsFirstAccPrefix {n q : ℕ} (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) :
    Decidable (isFirstAccPrefix r₀ r₁ j p) :=
  inferInstanceAs (Decidable (isAcc r₀ r₁ (p (Fin.last j.1)) ∧
    ∀ i : Fin j.1, ¬ isAcc r₀ r₁ (p i.castSucc)))

/-- Prefix characterization of `firstAcc r₀ r₁ qs = some j`. -/
theorem firstAcc_eq_some_iff_prefix {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (qs : Fin q → Bool × (Fin n → Bool)) (j : Fin q) :
    firstAcc r₀ r₁ qs = some j ↔
      isFirstAccPrefix r₀ r₁ j (takePrefix (Nat.succ_le_of_lt j.2) qs) := by
  rw [firstAcc_eq_some_iff]
  unfold isFirstAccPrefix takePrefix
  constructor
  · rintro ⟨hj, hprev⟩
    refine ⟨?_, fun i ↦ hprev (Fin.castLE (Nat.succ_le_of_lt j.2) i.castSucc) i.2⟩
    simpa [Fin.castLE, Fin.last] using hj
  · rintro ⟨hj, hprev⟩
    refine ⟨by simpa [Fin.castLE, Fin.last] using hj, fun i hi ↦ ?_⟩
    exact hprev ⟨i.1, hi⟩

/-- Bad event: the adversary's query sequence contains an accepting query to `O₀` AND an
accepting query to `O₁`. -/
def bothAccepted {n q : ℕ} (r₀ r₁ : Fin n → Bool) (qs : Fin q → Bool × (Fin n → Bool)) : Prop :=
  (∃ i₀ : Fin q, (qs i₀).1 = false ∧ fuzzyAccept r₀ (qs i₀).2) ∧
  (∃ i₁ : Fin q, (qs i₁).1 = true ∧ fuzzyAccept r₁ (qs i₁).2)

/-- Characterization of `bothAccepted`. -/
theorem bothAccepted_iff {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (qs : Fin q → Bool × (Fin n → Bool)) :
    bothAccepted r₀ r₁ qs ↔
      (∃ i₀ : Fin q, (qs i₀).1 = false ∧ fuzzyAccept r₀ (qs i₀).2) ∧
      (∃ i₁ : Fin q, (qs i₁).1 = true ∧ fuzzyAccept r₁ (qs i₁).2) := by
  unfold bothAccepted
  rfl

instance instDecidableBothAccepted {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (qs : Fin q → Bool × (Fin n → Bool)) : Decidable (bothAccepted r₀ r₁ qs) :=
  inferInstanceAs (Decidable ((∃ i₀ : Fin q, (qs i₀).1 = false ∧ fuzzyAccept r₀ (qs i₀).2) ∧
    (∃ i₁ : Fin q, (qs i₁).1 = true ∧ fuzzyAccept r₁ (qs i₁).2)))

/-- Saved classical state passed from Phase 1 to Phase 2 of `otmSimulator`: the sampled pair
`(r₀, r₁)`, the index `j` of the first accepting query, and the query prefix through step `j`. -/
abbrev SimState (n q : ℕ) : Type :=
  ((Fin n → Bool) × (Fin n → Bool)) × Σ j : Fin q, (Fin (j.1 + 1) → Bool × (Fin n → Bool))

/-- Conditional Phase 1 mass function for fixed `(r₀, r₁)`. -/
private noncomputable def phase1CondWeight
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) :
    Out ⊕ (Bool × Σ j : Fin q, (Fin (j.1 + 1) → Bool × (Fin n → Bool))) → ℝ
  | Sum.inl out =>
      ∑ qs : Fin q → Bool × (Fin n → Bool),
        if firstAcc r₀ r₁ qs = none then
          trajProb adv (nullOracle Msg n) (qracState r₀ r₁) (qs, out)
        else 0
  | Sum.inr (α, ⟨j, p⟩) =>
      if isFirstAccPrefix r₀ r₁ j p ∧ (p (Fin.last j.1)).1 = α then
        (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
          (qracState r₀ r₁)).trace.re
      else 0

private theorem phase1CondWeight_nonneg
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (x) : 0 ≤ phase1CondWeight adv r₀ r₁ x := by
  cases x with
  | inl out =>
      refine Finset.sum_nonneg fun qs _ ↦ ?_
      split_ifs
      · exact trajProb_nonneg adv (nullOracle Msg n) (isDensityMatrix_qracState r₀ r₁).posSemidef _
      · exact le_rfl
  | inr y =>
      rcases y with ⟨α, ⟨j, p⟩⟩
      dsimp only [phase1CondWeight]
      split_ifs
      · have hpsd := subState_posSemidef adv (nullOracle Msg n) (j.1 + 1)
          (Nat.succ_le_of_lt j.2) p (isDensityMatrix_qracState r₀ r₁).posSemidef
        exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
      · exact le_rfl

/-- Grouping a sum over first-accepting prefixes `p` and extensions `qs` by `firstAcc r₀ r₁ qs`. -/
private theorem sum_firstAcc_prefix_eq {n q : ℕ} (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (f : (Fin q → Bool × (Fin n → Bool)) → ℝ) :
    ∑ p : Fin (j.1 + 1) → Bool × (Fin n → Bool),
      (if isFirstAccPrefix r₀ r₁ j p then
        ∑ qs : Fin q → Bool × (Fin n → Bool),
          if takePrefix (Nat.succ_le_of_lt j.2) qs = p then f qs else 0
      else 0) =
    ∑ qs : Fin q → Bool × (Fin n → Bool),
      if firstAcc r₀ r₁ qs = some j then f qs else 0 := by
  trans ∑ p : Fin (j.1 + 1) → Bool × (Fin n → Bool),
    ∑ qs : Fin q → Bool × (Fin n → Bool),
      if takePrefix (Nat.succ_le_of_lt j.2) qs = p ∧ isFirstAccPrefix r₀ r₁ j p then f qs else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : isFirstAccPrefix r₀ r₁ j p <;> simp [hp]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    have heq (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) :
        (if takePrefix (Nat.succ_le_of_lt j.2) qs = p ∧ isFirstAccPrefix r₀ r₁ j p then
          f qs else 0) =
        if p = takePrefix (Nat.succ_le_of_lt j.2) qs then
          (if firstAcc r₀ r₁ qs = some j then f qs else 0)
        else 0 := by
      by_cases hpeq : p = takePrefix (Nat.succ_le_of_lt j.2) qs
      · subst hpeq; simp [firstAcc_eq_some_iff_prefix]
      · have hne : takePrefix (Nat.succ_le_of_lt j.2) qs ≠ p := Ne.symm hpeq
        simp [hpeq, hne]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Partitioning a sum over `qs : Fin q → ...` by `firstAcc r₀ r₁ qs : Option (Fin q)`. -/
private theorem sum_partition_firstAcc {n q : ℕ} (r₀ r₁ : Fin n → Bool)
    (f : (Fin q → Bool × (Fin n → Bool)) → ℝ) :
    (∑ qs : Fin q → Bool × (Fin n → Bool), if firstAcc r₀ r₁ qs = none then f qs else 0) +
      ∑ j : Fin q, ∑ qs : Fin q → Bool × (Fin n → Bool),
        (if firstAcc r₀ r₁ qs = some j then f qs else 0) =
    ∑ qs : Fin q → Bool × (Fin n → Bool), f qs := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun qs _ ↦ ?_
  cases h : firstAcc r₀ r₁ qs with
  | none => simp
  | some j₀ =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.some.injEq]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h

private theorem sum_phase1CondWeight
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) :
    ∑ x, phase1CondWeight adv r₀ r₁ x = 1 := by
  rw [Fintype.sum_sum_type]
  have hleft :
      ∑ out : Out, phase1CondWeight adv r₀ r₁ (Sum.inl out) =
      ∑ qs : Fin q → Bool × (Fin n → Bool),
        if firstAcc r₀ r₁ qs = none then
          (subState adv (nullOracle Msg n) q le_rfl qs (qracState r₀ r₁)).trace.re
        else 0 := by
    simp only [phase1CondWeight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    split_ifs
    · exact sum_trajProb_out adv (nullOracle Msg n) (qracState r₀ r₁) qs
    · simp
  have hright :
      ∑ y : Bool × Σ j : Fin q, (Fin (j.1 + 1) → Bool × (Fin n → Bool)),
        phase1CondWeight adv r₀ r₁ (Sum.inr y) =
      ∑ j : Fin q, ∑ qs : Fin q → Bool × (Fin n → Bool),
        if firstAcc r₀ r₁ qs = some j then
          (subState adv (nullOracle Msg n) q le_rfl qs (qracState r₀ r₁)).trace.re
        else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) :
        ∑ α : Bool, phase1CondWeight adv r₀ r₁ (Sum.inr (α, ⟨j, p⟩)) =
        if isFirstAccPrefix r₀ r₁ j p then
          ∑ qs : Fin q → Bool × (Fin n → Bool),
            if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
              (subState adv (nullOracle Msg n) q le_rfl qs (qracState r₀ r₁)).trace.re
            else 0
        else 0 := by
      simp only [phase1CondWeight]
      by_cases hp : isFirstAccPrefix r₀ r₁ j p
      · simp only [hp, true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
        have hsum := congrArg Complex.re
          (sum_subState_ext_trace adv (nullOracle Msg n) (Nat.succ_le_of_lt j.2) le_rfl p
            (qracState r₀ r₁))
        rw [Complex.re_sum] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun qs _ ↦ ?_
        split_ifs <;> simp
      · simp [hp]
    simp_rw [hinner]
    exact sum_firstAcc_prefix_eq r₀ r₁ j _
  rw [hleft, hright, sum_partition_firstAcc, ← Complex.re_sum, sum_subState_trace,
    (isDensityMatrix_qracState r₀ r₁).trace_eq_one, Complex.one_re]

/-- Conditional Phase 1 distribution for fixed `(r₀, r₁)`. -/
private noncomputable def phase1Cond
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) :
    PMF (Out ⊕ (Bool × Σ j : Fin q, (Fin (j.1 + 1) → Bool × (Fin n → Bool)))) :=
  pmfOfReal (phase1CondWeight adv r₀ r₁) (phase1CondWeight_nonneg adv r₀ r₁)
    (sum_phase1CondWeight adv r₀ r₁)

/-- Continuation mass at output `out` in Phase 2 of `otmSimulator`. -/
private noncomputable def phase2Weight
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (α : Bool) (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) (m : Msg) (out : Out) : ℝ :=
  let O := lockOracle r₀ r₁ α m
  let ρSub := subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁)
  let hEq : j.1 + 1 + (q - (j.1 + 1)) = q := Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)
  ρSub.trace.re⁻¹ * ∑ qs : Fin q → Bool × (Fin n → Bool),
    if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
      (adv.finalMeas (transcript O qs)).densityProb
        (subStateFrom adv O (j.1 + 1) (q - (j.1 + 1)) (le_of_eq hEq)
          (qs ∘ Fin.cast hEq) ρSub) out
    else 0

private theorem phase2Weight_nonneg
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (α : Bool) (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) (m : Msg) (out : Out) :
    0 ≤ phase2Weight adv α r₀ r₁ j p m out := by
  dsimp only [phase2Weight]
  have hρSub := subState_posSemidef adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
    (isDensityMatrix_qracState r₀ r₁).posSemidef
  have htr_nn : 0 ≤ (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
      (qracState r₀ r₁)).trace.re :=
    (Complex.nonneg_iff.mp hρSub.trace_nonneg).1
  refine mul_nonneg (inv_nonneg.mpr htr_nn) (Finset.sum_nonneg fun qs _ ↦ ?_)
  split_ifs
  · exact POVM.densityProb_nonneg _ (subStateFrom_posSemidef adv _ _ _ _ _ hρSub) out
  · exact le_rfl

private theorem sum_phase2Weight
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (α : Bool) (r₀ r₁ : Fin n → Bool) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) (m : Msg)
    (hpos : 0 < (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
      (qracState r₀ r₁)).trace.re) :
    ∑ out : Out, phase2Weight adv α r₀ r₁ j p m out = 1 := by
  dsimp only [phase2Weight]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner (qs : Fin q → Bool × (Fin n → Bool)) :
      ∑ out : Out,
        (if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
          (adv.finalMeas (transcript (lockOracle r₀ r₁ α m) qs)).densityProb
            (subStateFrom adv (lockOracle r₀ r₁ α m) (j.1 + 1) (q - (j.1 + 1))
              (le_of_eq (Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)))
              (qs ∘ Fin.cast (Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)))
              (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
                (qracState r₀ r₁))) out
        else 0) =
      if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
        (subStateFrom adv (lockOracle r₀ r₁ α m) (j.1 + 1) (q - (j.1 + 1))
          (le_of_eq (Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)))
          (qs ∘ Fin.cast (Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)))
          (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
            (qracState r₀ r₁))).trace.re
      else 0 := by
    split_ifs
    · exact (adv.finalMeas _).sum_densityProb _
    · simp
  simp_rw [hinner]
  let hEq : j.1 + 1 + (q - (j.1 + 1)) = q := Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)
  let e : (Fin q → Bool × (Fin n → Bool)) ≃
      (Fin (j.1 + 1 + (q - (j.1 + 1))) → Bool × (Fin n → Bool)) :=
    Equiv.arrowCongr (finCongr hEq.symm) (Equiv.refl _)
  have hsum_eq :
      ∑ qs : Fin q → Bool × (Fin n → Bool),
        (if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
          (subStateFrom adv (lockOracle r₀ r₁ α m) (j.1 + 1) (q - (j.1 + 1)) (le_of_eq hEq)
            (qs ∘ Fin.cast hEq)
            (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
              (qracState r₀ r₁))).trace.re
        else 0) =
      (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
        (qracState r₀ r₁)).trace.re := by
    have hre := congrArg Complex.re
      (sum_subStateFrom_ext_trace adv (lockOracle r₀ r₁ α m) (j.1 + 1) (q - (j.1 + 1))
        (le_of_eq hEq) p
        (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁)))
    rw [Complex.re_sum] at hre
    rw [← hre, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    have heqs : e qs = qs ∘ Fin.cast hEq := by
      funext i; rfl
    have hpref : takePrefix (Nat.le_add_right (j.1 + 1) (q - (j.1 + 1))) (e qs) =
        takePrefix (Nat.succ_le_of_lt j.2) qs := by
      funext i; rfl
    rw [hpref, heqs]
    split_ifs <;> simp
  rw [hsum_eq, inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Phase 2 continuation PMF of `otmSimulator`. -/
private noncomputable def phase2PMF
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (α : Bool) (st : SimState n q) (m : Msg) : PMF Out := by
  classical
  rcases st with ⟨⟨r₀, r₁⟩, ⟨j, p⟩⟩
  exact if hpos : 0 < (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
      (qracState r₀ r₁)).trace.re then
    pmfOfReal (phase2Weight adv α r₀ r₁ j p m) (phase2Weight_nonneg adv α r₀ r₁ j p m)
      (sum_phase2Weight adv α r₀ r₁ j p m hpos)
  else PMF.pure (Classical.choice adv.nonempty_out)

/-- Dynamic at-most-one-query simulator `S` for Theorem 4.3 (`thm:otmSound`). In Phase 1, it
samples `(r₀, r₁)`, prepares `qracState r₀ r₁`, and executes `adv` with the null oracle until
either all `q` queries finish without acceptance (`Sum.inl out`) or the first accepting query
`(α*, x*)` occurs at round `j*` (`Sum.inr (α*, st)`). In Phase 2, given `m = g(α*)`, it continues
executing `adv` from round `j* + 1` using `FuzzyLock_{r_{α*}, m}` on oracle `α*` and `none` on
oracle `!α*`. -/
noncomputable def otmSimulator
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) :
    OneQuerySimulator Msg Out (SimState n q) where
  phase1 :=
    (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).bind fun rs ↦
      (phase1Cond adv rs.1 rs.2).map (Sum.map id fun y ↦ (y.1, (rs, y.2)))
  phase2 := phase2PMF adv

/-! ### Coupling `realExec` and `otmSimulator.run` via Trajectory PMFs -/

/-- Hybrid trajectory mass function corresponding to `otmSimulator` for fixed `(r₀, r₁, m₀, m₁)`:
uses `nullOracle` if no query accepts, and `lockOracle r₀ r₁ α m_α` where `α` is the bit of the
first accepting query otherwise. -/
private noncomputable def simTrajProb
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg)
    (z : (Fin q → Bool × (Fin n → Bool)) × Out) : ℝ :=
  match firstAcc r₀ r₁ z.1 with
  | none => trajProb adv (nullOracle Msg n) (qracState r₀ r₁) z
  | some j =>
      let α := (z.1 j).1
      trajProb adv (lockOracle r₀ r₁ α (idealOTMOracle m₀ m₁ α)) (qracState r₀ r₁) z

private theorem simTrajProb_nonneg
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg)
    (z : (Fin q → Bool × (Fin n → Bool)) × Out) :
    0 ≤ simTrajProb adv r₀ r₁ m₀ m₁ z := by
  unfold simTrajProb
  cases firstAcc r₀ r₁ z.1 <;>
    exact trajProb_nonneg adv _ (isDensityMatrix_qracState r₀ r₁).posSemidef z

/-- Helper: `subState adv (lockOracle ...)` agrees with `subState adv nullOracle` up to the first
accepting query `j` (inclusive). -/
private theorem subState_lock_eq_null_of_prefix
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (α : Bool) (m : Msg) (j : Fin q)
    (p : Fin (j.1 + 1) → Bool × (Fin n → Bool))
    (hp : isFirstAccPrefix r₀ r₁ j p) :
    subState adv (lockOracle r₀ r₁ α m) (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁) =
    subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁) := by
  refine subState_congr_oracle adv _ _ (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁) ?_
  intro i hi
  have hi' : i.1 < j.1 := Nat.lt_of_succ_lt_succ hi
  have hno := hp.2 ⟨i.1, hi'⟩
  have hpeq : p (Fin.castSucc ⟨i.1, hi'⟩) = p i := by congr 1
  rw [hpeq] at hno
  unfold lockOracle nullOracle
  by_cases hβ : (p i).1 = α
  · simp only [hβ, ↓reduceIte]
    rw [fuzzyLock_eq_none_iff]
    rw [isAcc, hβ] at hno
    exact hno
  · simp only [hβ, ↓reduceIte]

/-- Helper: when `p` is a valid first-accepting prefix, `subStateFrom` on `subState nullOracle`
reconstructs `subState lockOracle` at step `q`. -/
private theorem subStateFrom_lock_eq_full
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (α : Bool) (m : Msg) (j : Fin q)
    (qs : Fin q → Bool × (Fin n → Bool))
    (hfirst : firstAcc r₀ r₁ qs = some j) :
    let hEq : j.1 + 1 + (q - (j.1 + 1)) = q := Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)
    let p := takePrefix (Nat.succ_le_of_lt j.2) qs
    subStateFrom adv (lockOracle r₀ r₁ α m) (j.1 + 1) (q - (j.1 + 1)) (le_of_eq hEq)
      (qs ∘ Fin.cast hEq)
      (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p (qracState r₀ r₁)) =
    subState adv (lockOracle r₀ r₁ α m) q le_rfl qs (qracState r₀ r₁) := by
  intro hEq p
  have hp : isFirstAccPrefix r₀ r₁ j p := (firstAcc_eq_some_iff_prefix r₀ r₁ qs j).mp hfirst
  rw [← subState_lock_eq_null_of_prefix adv r₀ r₁ α m j p hp]
  have hpref : p = takePrefix (Nat.le_add_right (j.1 + 1) (q - (j.1 + 1))) (qs ∘ Fin.cast hEq) := by
    funext i; rfl
  rw [hpref, subStateFrom_comp]
  have hcast : ∀ (m' : ℕ) (hm : m' = q) (f : Fin m' → Bool × (Fin n → Bool)),
      subState adv (lockOracle r₀ r₁ α m) m' (le_of_eq hm) f (qracState r₀ r₁) =
      subState adv (lockOracle r₀ r₁ α m) q le_rfl (f ∘ Fin.cast hm.symm) (qracState r₀ r₁) := by
    intro m' hm f
    cases hm
    rfl
  rw [hcast _ hEq (qs ∘ Fin.cast hEq)]
  congr 1

/-- Core simulator characterization: conditional on `(r₀, r₁)`, running Phase 1 followed by Phase 2
with `idealOTMOracle m₀ m₁` matches the `Prod.snd` marginal of `simTrajProb`. -/
private theorem simulator_cond_apply_toReal
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg) (out : Out) :
    (((phase1Cond adv r₀ r₁).map (Sum.map id fun y ↦ (y.1, ((r₀, r₁), y.2)))).bind (fun
      | Sum.inl o => PMF.pure o
      | Sum.inr (α, st) => phase2PMF adv α st (idealOTMOracle m₀ m₁ α)) out).toReal =
    ∑ qs : Fin q → Bool × (Fin n → Bool), simTrajProb adv r₀ r₁ m₀ m₁ (qs, out) := by
  classical
  rw [PMF.bind_map, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, Function.comp_apply]
  rw [Fintype.sum_sum_type]
  have hleft :
      ∑ o : Out, ((phase1Cond adv r₀ r₁) (Sum.inl o)).toReal *
        (PMF.pure o out).toReal =
      ∑ qs : Fin q → Bool × (Fin n → Bool),
        if firstAcc r₀ r₁ qs = none then simTrajProb adv r₀ r₁ m₀ m₁ (qs, out) else 0 := by
    have hterm (o : Out) :
        ((phase1Cond adv r₀ r₁) (Sum.inl o)).toReal * (PMF.pure o out).toReal =
        if o = out then phase1CondWeight adv r₀ r₁ (Sum.inl o) else 0 := by
      rw [phase1Cond, pmfOfReal_apply_toReal, PMF.pure_apply]
      by_cases h : out = o
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, phase1CondWeight]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    split_ifs with h
    · simp [simTrajProb, h]
    · rfl
  have hright :
      ∑ y : Bool × Σ j : Fin q, (Fin (j.1 + 1) → Bool × (Fin n → Bool)),
        ((phase1Cond adv r₀ r₁) (Sum.inr y)).toReal *
          (phase2PMF adv y.1 ((r₀, r₁), y.2) (idealOTMOracle m₀ m₁ y.1) out).toReal =
      ∑ j : Fin q, ∑ qs : Fin q → Bool × (Fin n → Bool),
        if firstAcc r₀ r₁ qs = some j then simTrajProb adv r₀ r₁ m₀ m₁ (qs, out) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner (p : Fin (j.1 + 1) → Bool × (Fin n → Bool)) :
        ∑ α : Bool,
          ((phase1Cond adv r₀ r₁) (Sum.inr (α, ⟨j, p⟩))).toReal *
            (phase2PMF adv α ((r₀, r₁), ⟨j, p⟩) (idealOTMOracle m₀ m₁ α) out).toReal =
        if isFirstAccPrefix r₀ r₁ j p then
          ∑ qs : Fin q → Bool × (Fin n → Bool),
            if takePrefix (Nat.succ_le_of_lt j.2) qs = p then
              simTrajProb adv r₀ r₁ m₀ m₁ (qs, out)
            else 0
        else 0 := by
      simp_rw [phase1Cond, pmfOfReal_apply_toReal]
      by_cases hp : isFirstAccPrefix r₀ r₁ j p
      · set α₀ := (p (Fin.last j.1)).1
        rw [Finset.sum_eq_single α₀]
        · simp only [hp, true_and, α₀, ↓reduceIte, phase1CondWeight]
          set ρSub := subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
            (qracState r₀ r₁)
          have hρSub_psd : ρSub.PosSemidef :=
            subState_posSemidef adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
              (isDensityMatrix_qracState r₀ r₁).posSemidef
          have htr_nn : 0 ≤ ρSub.trace.re := (Complex.nonneg_iff.mp hρSub_psd.trace_nonneg).1
          by_cases hpos : 0 < ρSub.trace.re
          · have hp2 : (phase2PMF adv α₀ ((r₀, r₁), ⟨j, p⟩)
                (idealOTMOracle m₀ m₁ α₀) out).toReal =
                phase2Weight adv α₀ r₀ r₁ j p (idealOTMOracle m₀ m₁ α₀) out := by
              unfold phase2PMF
              have hpos' : 0 < (subState adv (nullOracle Msg n) (j.1 + 1) (Nat.succ_le_of_lt j.2) p
                  (qracState r₀ r₁)).trace.re := hpos
              simp only [hpos', ↓reduceDIte, pmfOfReal_apply_toReal]
            rw [hp2]
            dsimp only [phase2Weight]
            change ρSub.trace.re * (ρSub.trace.re⁻¹ * _) = _
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
            refine Finset.sum_congr rfl fun qs _ ↦ ?_
            split_ifs with hpref
            · have hfirst : firstAcc r₀ r₁ qs = some j := by
                rw [firstAcc_eq_some_iff_prefix, hpref]
                exact hp
              have hbit : (qs j).1 = α₀ := by
                have hlast := congrFun hpref (Fin.last j.1)
                simpa only [takePrefix, Fin.castLE, Fin.last, α₀] using congrArg Prod.fst hlast
              simp only [simTrajProb, hfirst, hbit, trajProb]
              have hfull := subStateFrom_lock_eq_full adv r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)
                j qs hfirst
              rw [hpref] at hfull
              rw [hfull]
            · rfl
          · have htr0 : ρSub.trace.re = 0 := le_antisymm (not_lt.mp hpos) htr_nn
            change ρSub.trace.re * _ = _
            rw [htr0, zero_mul]
            symm
            refine Finset.sum_eq_zero fun qs _ ↦ ?_
            split_ifs with hpref
            · have hfirst : firstAcc r₀ r₁ qs = some j := by
                rw [firstAcc_eq_some_iff_prefix, hpref]
                exact hp
              have hbit : (qs j).1 = α₀ := by
                have hlast := congrFun hpref (Fin.last j.1)
                simpa only [takePrefix, Fin.castLE, Fin.last, α₀] using congrArg Prod.fst hlast
              have hsum0 : ∑ qs' : Fin q → Bool × (Fin n → Bool),
                  (if takePrefix (Nat.succ_le_of_lt j.2) qs' = p then
                    (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs'
                      (qracState r₀ r₁)).trace.re
                  else 0) = 0 := by
                have hre := congrArg Complex.re
                  (sum_subState_ext_trace adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀))
                    (Nat.succ_le_of_lt j.2) le_rfl p (qracState r₀ r₁))
                rw [Complex.re_sum, subState_lock_eq_null_of_prefix adv r₀ r₁ α₀ _ j p hp] at hre
                change _ = ρSub.trace.re at hre
                rw [htr0] at hre
                calc ∑ qs' : Fin q → Bool × (Fin n → Bool),
                      (if takePrefix (Nat.succ_le_of_lt j.2) qs' = p then
                        (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs'
                          (qracState r₀ r₁)).trace.re
                      else 0)
                    = ∑ qs' : Fin q → Bool × (Fin n → Bool),
                        (if takePrefix (Nat.succ_le_of_lt j.2) qs' = p then
                          (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs'
                            (qracState r₀ r₁)).trace
                        else 0).re :=
                      Finset.sum_congr rfl fun qs' _ ↦ by split_ifs <;> simp
                  _ = 0 := hre
              have hqs_tr0 :
                  (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs
                    (qracState r₀ r₁)).trace.re = 0 := by
                have hle := Finset.single_le_sum (f := fun qs' : Fin q → Bool × (Fin n → Bool) ↦
                  if takePrefix (Nat.succ_le_of_lt j.2) qs' = p then
                    (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs'
                      (qracState r₀ r₁)).trace.re
                  else 0) (fun qs' _ ↦ by
                    split_ifs
                    · exact (Complex.nonneg_iff.mp (subState_posSemidef adv _ q le_rfl qs'
                        (isDensityMatrix_qracState r₀ r₁).posSemidef).trace_nonneg).1
                    · exact le_rfl) (Finset.mem_univ qs)
                simp only [hpref, ↓reduceIte, hsum0] at hle
                have hnn := (Complex.nonneg_iff.mp (subState_posSemidef adv
                  (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs
                  (isDensityMatrix_qracState r₀ r₁).posSemidef).trace_nonneg).1
                exact le_antisymm hle hnn
              have hle_out :
                  simTrajProb adv r₀ r₁ m₀ m₁ (qs, out) ≤
                    (subState adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀)) q le_rfl qs
                      (qracState r₀ r₁)).trace.re := by
                simp only [simTrajProb, hfirst, hbit]
                rw [← sum_trajProb_out adv (lockOracle r₀ r₁ α₀ (idealOTMOracle m₀ m₁ α₀))
                  (qracState r₀ r₁) qs]
                exact Finset.single_le_sum
                  (fun o _ ↦ trajProb_nonneg adv _ (isDensityMatrix_qracState r₀ r₁).posSemidef _)
                  (Finset.mem_univ out)
              exact le_antisymm (hqs_tr0 ▸ hle_out) (simTrajProb_nonneg adv r₀ r₁ m₀ m₁ (qs, out))
            · rfl
        · intro α _ hα
          have hne : (p (Fin.last j.1)).1 ≠ α := Ne.symm hα
          simp [phase1CondWeight, hne]
        · intro h; exact absurd (Finset.mem_univ α₀) h
      · simp [phase1CondWeight, hp]
    simp_rw [hinner]
    exact sum_firstAcc_prefix_eq r₀ r₁ j (fun qs ↦ simTrajProb adv r₀ r₁ m₀ m₁ (qs, out))
  simp only [Sum.map_inl, Sum.map_inr, id_eq]
  rw [hleft, hright]
  exact sum_partition_firstAcc r₀ r₁ (fun qs ↦ simTrajProb adv r₀ r₁ m₀ m₁ (qs, out))

private theorem sum_simTrajProb
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg) :
    ∑ z : (Fin q → Bool × (Fin n → Bool)) × Out, simTrajProb adv r₀ r₁ m₀ m₁ z = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← simulator_cond_apply_toReal adv r₀ r₁ m₀ m₁]
  let P : PMF Out := ((phase1Cond adv r₀ r₁).map (Sum.map id fun y ↦ (y.1, ((r₀, r₁), y.2)))).bind
    fun
      | Sum.inl o => PMF.pure o
      | Sum.inr (α, st) => phase2PMF adv α st (idealOTMOracle m₀ m₁ α)
  have hts := P.tsum_coe
  rw [tsum_fintype] at hts
  rw [← ENNReal.toReal_sum fun o _ ↦ P.apply_ne_top o, hts, ENNReal.toReal_one]

/-- Hybrid trajectory PMF matching `otmSimulator` for fixed `(r₀, r₁, m₀, m₁)`. -/
private noncomputable def simTrajPMF
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg) :
    PMF ((Fin q → Bool × (Fin n → Bool)) × Out) :=
  pmfOfReal (simTrajProb adv r₀ r₁ m₀ m₁) (simTrajProb_nonneg adv r₀ r₁ m₀ m₁)
    (sum_simTrajProb adv r₀ r₁ m₀ m₁)

/-- `otmSimulator.run` equals averaging `(simTrajPMF r₀ r₁ m₀ m₁).map Prod.snd` over uniform
`(r₀, r₁)`. -/
private theorem otmSimulator_run_eq_simTraj
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) (m₀ m₁ : Msg) :
    (otmSimulator adv).run (idealOTMOracle m₀ m₁) =
      (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).bind fun rs ↦
        (simTrajPMF adv rs.1 rs.2 m₀ m₁).map Prod.snd := by
  rw [OneQuerySimulator.run_eq]
  dsimp only [otmSimulator]
  rw [PMF.bind_bind]
  congr 1; funext rs
  rcases rs with ⟨r₀, r₁⟩
  ext out
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  trans ∑ qs : Fin q → Bool × (Fin n → Bool), simTrajProb adv r₀ r₁ m₀ m₁ (qs, out)
  · rw [← simulator_cond_apply_toReal adv r₀ r₁ m₀ m₁ out]
    congr 3
    funext x
    rcases x with o | ⟨α, st⟩ <;> rfl
  · symm
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    rw [Finset.sum_eq_single out]
    · simp [simTrajPMF, pmfOfReal_apply_toReal]
    · intro o _ ho; simp [Ne.symm ho]
    · intro h; exact absurd (Finset.mem_univ out) h

/-! ### Elementary Statistical Distance Lemmas and Bad-Event Bound -/

/-- Fundamental coupling inequality: if two finite PMFs agree on every point outside a bad event
`Bad`, then their statistical distance is at most the probability of `Bad` under the first PMF. -/
private theorem dist_le_bad_of_eq_on_good {α : Type*} [Fintype α]
    (p q : PMF α) (Bad : α → Prop) [DecidablePred Bad]
    (hgood : ∀ a, ¬ Bad a → p a = q a) :
    dist p q ≤ ∑ a : α, if Bad a then (p a).toReal else 0 := by
  have hsum_p : ∑ a : α, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a]
  have hsum_q : ∑ a : α, (q a).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← q.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  have hbad_eq : (∑ a : α, if Bad a then (p a).toReal else 0) =
      ∑ a : α, if Bad a then (q a).toReal else 0 := by
    have hp_split : ∑ a : α, (p a).toReal =
        (∑ a : α, if Bad a then (p a).toReal else 0) +
        (∑ a : α, if ¬ Bad a then (p a).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : Bad a <;> simp [h]
    have hq_split : ∑ a : α, (q a).toReal =
        (∑ a : α, if Bad a then (q a).toReal else 0) +
        (∑ a : α, if ¬ Bad a then (q a).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : Bad a <;> simp [h]
    have hgood_sum : (∑ a : α, if ¬ Bad a then (p a).toReal else 0) =
        ∑ a : α, if ¬ Bad a then (q a).toReal else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : Bad a
      · simp [h]
      · simp [h, hgood a h]
    linarith
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm (a : α) :
      |(p a).toReal - (q a).toReal| ≤
        (if Bad a then (p a).toReal else 0) + (if Bad a then (q a).toReal else 0) := by
    by_cases h : Bad a
    · simp only [h, ↓reduceIte]
      have h1 := abs_sub_le (p a).toReal 0 (q a).toReal
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg] using h1
    · simp only [h, ↓reduceIte, add_zero, hgood a h, sub_self, abs_zero, le_rfl]
  have hsum_le : ∑ a : α, |(p a).toReal - (q a).toReal| ≤
      2 * ∑ a : α, if Bad a then (p a).toReal else 0 := by
    calc ∑ a : α, |(p a).toReal - (q a).toReal|
        ≤ ∑ a : α, ((if Bad a then (p a).toReal else 0) +
            (if Bad a then (q a).toReal else 0)) := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (∑ a : α, if Bad a then (p a).toReal else 0) +
            (∑ a : α, if Bad a then (q a).toReal else 0) := Finset.sum_add_distrib
      _ = 2 * ∑ a : α, if Bad a then (p a).toReal else 0 := by rw [← hbad_eq]; ring
  linarith

/-- Convexity of statistical distance under `PMF.bind`. -/
private theorem dist_bind_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f g : α → PMF β) :
    dist (μ.bind f) (μ.bind g) ≤ ∑ a : α, (μ a).toReal * dist (f a) (g a) := by
  simp only [Cslib.Probability.PMF.dist_eq]
  have hbind (h : α → PMF β) (b : β) :
      ((μ.bind h) b).toReal = ∑ a : α, (μ a).toReal * (h a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top a) ((h a).apply_ne_top b)]
    simp_rw [ENNReal.toReal_mul]
  simp_rw [hbind]
  have hsum :
      ∑ b : β, |(∑ a : α, (μ a).toReal * (f a b).toReal) -
        ∑ a : α, (μ a).toReal * (g a b).toReal| ≤
      ∑ a : α, (μ a).toReal * ∑ b : β, |(f a b).toReal - (g a b).toReal| := by
    calc ∑ b : β, |(∑ a : α, (μ a).toReal * (f a b).toReal) -
            ∑ a : α, (μ a).toReal * (g a b).toReal|
        ≤ ∑ b : β, ∑ a : α, |(μ a).toReal * (f a b).toReal -
            (μ a).toReal * (g a b).toReal| := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, ∑ b : β, (μ a).toReal * |(f a b).toReal - (g a b).toReal| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ a : α, (μ a).toReal * ∑ b : β, |(f a b).toReal - (g a b).toReal| := by
          simp_rw [← Finset.mul_sum]
  calc (∑ b : β, |(∑ a : α, (μ a).toReal * (f a b).toReal) -
          ∑ a : α, (μ a).toReal * (g a b).toReal|) / 2
      ≤ (∑ a : α, (μ a).toReal * ∑ b : β, |(f a b).toReal - (g a b).toReal|) / 2 := by linarith
    _ = ∑ a : α, (μ a).toReal * ((∑ b : β, |(f a b).toReal - (g a b).toReal|) / 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- If `¬ bothAccepted r₀ r₁ qs`, then `realTrajPMF` and `simTrajPMF` assign identical
probabilities to `(qs, out)`. -/
private theorem real_eq_sim_of_not_bothAccepted
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q)
    (r₀ r₁ : Fin n → Bool) (m₀ m₁ : Msg)
    (z : (Fin q → Bool × (Fin n → Bool)) × Out)
    (hgood : ¬ bothAccepted r₀ r₁ z.1) :
    trajPMF adv (realOracle r₀ r₁ m₀ m₁) (qracState r₀ r₁) (isDensityMatrix_qracState r₀ r₁) z =
    simTrajPMF adv r₀ r₁ m₀ m₁ z := by
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  simp only [trajPMF, simTrajPMF, pmfOfReal_apply_toReal, simTrajProb]
  cases hfirst : firstAcc r₀ r₁ z.1 with
  | none =>
      have hno := (firstAcc_eq_none_iff r₀ r₁ z.1).mp hfirst
      have horac : ∀ i : Fin q,
          realOracle r₀ r₁ m₀ m₁ (z.1 i).1 (z.1 i).2 = nullOracle Msg n (z.1 i).1 (z.1 i).2 := by
        intro i
        have hi := hno i
        unfold realOracle nullOracle
        unfold isAcc at hi
        cases hβ : (z.1 i).1
        · simp only [hβ, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          exact (fuzzyLock_eq_none_iff r₀ m₀ (z.1 i).2).mpr hi
        · simp only [hβ, ↓reduceIte] at hi ⊢
          exact (fuzzyLock_eq_none_iff r₁ m₁ (z.1 i).2).mpr hi
      have htr : transcript (realOracle r₀ r₁ m₀ m₁) z.1 = transcript (nullOracle Msg n) z.1 := by
        funext i; simp only [transcript, horac i]
      have hst : subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl z.1 (qracState r₀ r₁) =
          subState adv (nullOracle Msg n) q le_rfl z.1 (qracState r₀ r₁) :=
        subState_congr_oracle adv _ _ q le_rfl z.1 _ fun i _ ↦ horac i
      simp only [trajProb, htr, hst]
  | some j =>
      set α := (z.1 j).1
      have hj := ((firstAcc_eq_some_iff r₀ r₁ z.1 j).mp hfirst).1
      have hnoOther : ∀ i : Fin q, (z.1 i).1 = !α →
          ¬ fuzzyAccept (if !α then r₁ else r₀) (z.1 i).2 := by
        intro i hbi hacc
        apply hgood
        cases hα : α
        · refine ⟨⟨j, hα, by simpa [isAcc, α, hα] using hj⟩, ⟨i, ?_, ?_⟩⟩
          · simpa [hα] using hbi
          · simpa [hα] using hacc
        · refine ⟨⟨i, ?_, ?_⟩, ⟨j, hα, by simpa [isAcc, α, hα] using hj⟩⟩
          · simpa [hα] using hbi
          · simpa [hα] using hacc
      have horac : ∀ i : Fin q,
          realOracle r₀ r₁ m₀ m₁ (z.1 i).1 (z.1 i).2 =
          lockOracle r₀ r₁ α (idealOTMOracle m₀ m₁ α) (z.1 i).1 (z.1 i).2 := by
        intro i
        unfold realOracle lockOracle
        by_cases hbi : (z.1 i).1 = α
        · simp only [hbi, ↓reduceIte]
          cases α <;> simp
        · have hnot : (z.1 i).1 = !α := by
            cases h1 : (z.1 i).1 <;> cases h2 : α <;> simp_all
          simp only [hbi, ↓reduceIte]
          have hna := hnoOther i hnot
          cases hα : α
          · simp only [hα, Bool.not_false, ↓reduceIte] at hnot hna
            simp only [hnot, ↓reduceIte]
            exact (fuzzyLock_eq_none_iff r₁ m₁ (z.1 i).2).mpr hna
          · simp only [hα, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot hna
            simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            exact (fuzzyLock_eq_none_iff r₀ m₀ (z.1 i).2).mpr hna
      have htr : transcript (realOracle r₀ r₁ m₀ m₁) z.1 =
          transcript (lockOracle r₀ r₁ α (idealOTMOracle m₀ m₁ α)) z.1 := by
        funext i; simp only [transcript, horac i]
      have hst : subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl z.1 (qracState r₀ r₁) =
          subState adv (lockOracle r₀ r₁ α (idealOTMOracle m₀ m₁ α)) q le_rfl z.1
            (qracState r₀ r₁) :=
        subState_congr_oracle adv _ _ q le_rfl z.1 _ fun i _ ↦ horac i
      simp only [trajProb, htr, hst, α]

/-- The statistical distance between real execution and `otmSimulator` is bounded by the
real-execution probability that `adv` makes an accepting query to both `O₀` and `O₁`. -/
theorem dist_realExec_otmSimulator_le_bothAccepted
    (adv : QuantumOracleAdversary Msg Out Work KrausInit Kraus n q) (m₀ m₁ : Msg) :
    dist (realExec adv m₀ m₁) ((otmSimulator adv).run (idealOTMOracle m₀ m₁)) ≤
      ((4 : ℝ) ^ n)⁻¹ *
        ∑ r₀ : Fin n → Bool, ∑ r₁ : Fin n → Bool,
          ∑ qs : Fin q → Bool × (Fin n → Bool),
            if bothAccepted r₀ r₁ qs then
              (subState adv (realOracle r₀ r₁ m₀ m₁) q le_rfl qs (qracState r₀ r₁)).trace.re
            else 0 := by
  rw [otmSimulator_run_eq_simTraj]
  unfold realExec execDist
  refine (dist_bind_le_sum _ _ _).trans ?_
  have hunif (rs : (Fin n → Bool) × (Fin n → Bool)) :
      ((uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))) rs).toReal = ((4 : ℝ) ^ n)⁻¹ := by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h : ((2 ^ n * 2 ^ n : ℕ) : ℝ) = (4 : ℝ) ^ n := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [h]
  simp_rw [hunif, ← Finset.mul_sum, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ ↦ Finset.sum_le_sum fun r₁ _ ↦ ?_)
    (by positivity)
  refine (dist_map_le _ _ Prod.snd).trans ?_
  refine (dist_le_bad_of_eq_on_good _ _ (fun z ↦ bothAccepted r₀ r₁ z.1)
    (fun z hgood ↦ real_eq_sim_of_not_bothAccepted adv r₀ r₁ m₀ m₁ z hgood)).trans ?_
  rw [Fintype.sum_prod_type]
  refine le_of_eq (Finset.sum_congr rfl fun qs _ ↦ ?_)
  by_cases hbad : bothAccepted r₀ r₁ qs
  · simp only [hbad, ↓reduceIte, trajPMF, pmfOfReal_apply_toReal, sum_trajProb_out]
  · simp [hbad]


end AdversaryExecution

end Papers.arxiv_2501_04168
