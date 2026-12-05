module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticMachine
public import Papers.arxiv_2512_09374.OracleCatalyticDefs
public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Core Definitions for Polynomial-Time Flat Simulation of Catalytic (Oracle) TMs

This module provides:

* Counting and work-window helpers (`list_getD_of_lt`, `list_getD_of_ge`, `markov_fin_bool`,
  `CatalyticTM.storage_fitsIn`, `CatalyticOracleTM.storage_fitsIn`, `oc_two_pow_mul_log2_le`).
* Flat bounded-window configuration and transition types (`FlatCatCfg`, `FlatOracleAct`,
  `FlatSimPar`) with framed polynomial-time encodings (`encFlatCatCfg`, `encFlatOracleAct`,
  `encFlatSimPar`).
* Elementary bit-update, clamped-head, transition-table, and one-step definitions
  (`bitsSet`, `moveClamped`, `readClamped`, `trTableOf`, `flatLookupAct`, `applyFlatStepAct`,
  `flatInitCfg`, `flatOracleStepProg`, `flatDetStep`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Counting and Work-Space Window Helpers -/

section CountingHelpers

/-- Indexing helper for `List.getD` in bounds. -/
theorem list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Indexing helper for `List.getD` out of bounds. -/
theorem list_getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

/-- Elementary integer Markov inequality on `Fin m → Bool`: if `∑ τ, T τ ≤ B * 2 ^ m`, then at
least half of all `τ : Fin m → Bool` satisfy `T τ ≤ 2 * B`. -/
theorem markov_fin_bool {m B : ℕ} (T : (Fin m → Bool) → ℕ)
    (hsum : ∑ τ : Fin m → Bool, T τ ≤ B * 2 ^ m) :
    2 ^ m ≤ 2 * (Finset.univ.filter fun τ : Fin m → Bool => T τ ≤ 2 * B).card := by
  let G := Finset.univ.filter fun τ : Fin m → Bool => T τ ≤ 2 * B
  let Bad := Finset.univ.filter fun τ : Fin m → Bool => ¬ (T τ ≤ 2 * B)
  have hpart : G.card + Bad.card = 2 ^ m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Bool))) (p := fun τ => T τ ≤ 2 * B)
    simpa [G, Bad] using h
  have hbad_sum : (2 * B + 1) * Bad.card ≤ ∑ τ ∈ Bad, T τ := by
    calc (2 * B + 1) * Bad.card = ∑ _τ ∈ Bad, (2 * B + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ τ ∈ Bad, T τ := Finset.sum_le_sum fun τ hτ => by
          have := (Finset.mem_filter.mp hτ).2; omega
  have hsub : ∑ τ ∈ Bad, T τ ≤ ∑ τ : Fin m → Bool, T τ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hkey : (2 * B + 1) * Bad.card ≤ B * (G.card + Bad.card) := by
    rw [hpart]; exact hbad_sum.trans (hsub.trans hsum)
  change 2 ^ m ≤ 2 * G.card
  nlinarith

/-- Discrete intermediate-value property on `ℤ`: if `f 0 = 0` and `|f (j + 1) - f j| ≤ 1`, then
every integer between `0` and `f t` is visited by `f` during `0 .. t`. -/
private theorem int_mem_image_of_step_le_one {f : ℕ → ℤ} (h0 : f 0 = 0)
    (hstep : ∀ j, f (j + 1) = f j ∨ f (j + 1) = f j + 1 ∨ f (j + 1) = f j - 1)
    {t : ℕ} {z : ℤ} :
    (0 ≤ z ∧ z ≤ f t ∨ f t ≤ z ∧ z ≤ 0) → z ∈ (Finset.range (t + 1)).image f := by
  induction t with
  | zero =>
    intro hz
    have hzeq : z = 0 := by rw [h0] at hz; omega
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by rw [h0, hzeq]⟩
  | succ t ih =>
    intro hz
    by_cases heq : z = f (t + 1)
    · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), heq.symm⟩
    · have hz' : 0 ≤ z ∧ z ≤ f t ∨ f t ≤ z ∧ z ≤ 0 := by
        rcases hstep t with h | h | h <;> omega
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ih hz')
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), rfl⟩

/-- Any walk starting at `0` with unit steps satisfies
`(f t).natAbs + 1 ≤ ((Finset.range (t + 1)).image f).card`. -/
private theorem natAbs_add_one_le_card_image {f : ℕ → ℤ} (h0 : f 0 = 0)
    (hstep : ∀ j, f (j + 1) = f j ∨ f (j + 1) = f j + 1 ∨ f (j + 1) = f j - 1) (t : ℕ) :
    (f t).natAbs + 1 ≤ ((Finset.range (t + 1)).image f).card := by
  by_cases hnonneg : 0 ≤ f t
  · have hsub : Finset.Icc 0 (f t) ⊆ (Finset.range (t + 1)).image f := fun z hz =>
      int_mem_image_of_step_le_one h0 hstep (Or.inl (Finset.mem_Icc.mp hz))
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have heq : (f t + 1 - 0).toNat = (f t).natAbs + 1 := by omega
    rwa [heq] at hcard
  · have hsub : Finset.Icc (f t) 0 ⊆ (Finset.range (t + 1)).image f := fun z hz =>
      int_mem_image_of_step_le_one h0 hstep (Or.inr (Finset.mem_Icc.mp hz))
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have heq : (0 + 1 - f t).toNat = (f t).natAbs + 1 := by omega
    rwa [heq] at hcard

private theorem signType_step_cases (z : ℤ) (d : SignType) :
    z + (d.cast : ℤ) = z ∨ z + (d.cast : ℤ) = z + 1 ∨ z + (d.cast : ℤ) = z - 1 := by
  cases d with
  | zero => exact Or.inl (by simp)
  | pos => exact Or.inr (Or.inl rfl)
  | neg => exact Or.inr (Or.inr rfl)

/-- Every configuration at step `j ≤ t` of a `CatalyticTM` run using work space `≤ s` fits inside
the per-tape window `[-s, s]`. -/
theorem CatalyticTM.storage_fitsIn {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (M : CatalyticTM k State) (τ : Fin catLen → Bool) {t s j : ℕ}
    (hws : M.workSpace (M.initCfg inp τ) t ≤ s) (hj : j ≤ t) :
    (M.run inp τ j).tapes.storage.FitsIn (fun _ => s) := by
  have hstep : ∀ (i : Fin k) (u : ℕ),
      (M.run inp τ (u + 1)).tapes.workTapePos i = (M.run inp τ u).tapes.workTapePos i ∨
      (M.run inp τ (u + 1)).tapes.workTapePos i = (M.run inp τ u).tapes.workTapePos i + 1 ∨
      (M.run inp τ (u + 1)).tapes.workTapePos i = (M.run inp τ u).tapes.workTapePos i - 1 := by
    intro i u
    dsimp only [CatalyticTM.run_eq]
    rw [CatalyticTM.runFrom_succ]
    dsimp only [CatalyticTM.step_eq]
    cases hq : (M.runFrom (M.initCfg inp τ) u).tapes.state with
    | none => exact Or.inl rfl
    | some q => exact signType_step_cases _ _
  have hpos_le : ∀ (i : Fin k) (u : ℕ), u ≤ t →
      ((M.run inp τ u).tapes.workTapePos i).natAbs ≤ s := by
    intro i u hu
    have h1 := natAbs_add_one_le_card_image (f := fun r => (M.run inp τ r).tapes.workTapePos i)
      (by simp [CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq, Cfg.init])
      (hstep i) u
    have h2 : (M.visitedByTape (M.initCfg inp τ) u i).card ≤
        (M.visitedByTape (M.initCfg inp τ) t i).card :=
      Finset.card_le_card (M.visitedByTape_mono _ hu i)
    have h3 : (M.visitedByTape (M.initCfg inp τ) t i).card ≤ M.workSpace (M.initCfg inp τ) t := by
      dsimp only [CatalyticTM.workSpace_eq]
      exact Finset.single_le_sum (f := fun r => (M.visitedByTape (M.initCfg inp τ) t r).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change ((M.run inp τ u).tapes.workTapePos i).natAbs + 1 ≤
      (M.visitedByTape (M.initCfg inp τ) u i).card at h1
    omega
  refine ⟨fun i => hpos_le i j hj, fun i z hz => ?_⟩
  have hex : ∀ u, (M.run inp τ u).tapes.workTapes i z ≠ none →
      ∃ r < u, (M.run inp τ r).tapes.workTapePos i = z := by
    intro u
    induction u with
    | zero =>
      intro h; simp [CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq,
        Cfg.init] at h
    | succ u ih =>
      intro h
      dsimp only [CatalyticTM.run_eq] at h
      rw [CatalyticTM.runFrom_succ] at h
      dsimp only [CatalyticTM.step_eq] at h
      cases hq : (M.runFrom (M.initCfg inp τ) u).tapes.state with
      | none =>
        simp only [hq] at h
        obtain ⟨r, hr, hrz⟩ := ih h
        exact ⟨r, by omega, hrz⟩
      | some q =>
        simp only [hq, CatalyticAction.apply_eq, Action.apply] at h
        set act := M.tr q (M.runFrom (M.initCfg inp τ) u).tapes.inputSymbol
          (M.runFrom (M.initCfg inp τ) u).tapes.workTapeSymbols
          (M.runFrom (M.initCfg inp τ) u).catSymbol
        cases hw : (act.base.workTapes i).1 with
        | none =>
          simp only [hw] at h
          obtain ⟨r, hr, hrz⟩ := ih h
          exact ⟨r, by omega, hrz⟩
        | some sym =>
          simp only [hw] at h
          by_cases hze : z = (M.runFrom (M.initCfg inp τ) u).tapes.workTapePos i
          · exact ⟨u, Nat.lt_succ_self u, hze.symm⟩
          · rw [Function.update_of_ne hze] at h
            obtain ⟨r, hr, hrz⟩ := ih h
            exact ⟨r, by omega, hrz⟩
  obtain ⟨r, hr, hrz⟩ := hex j hz
  rw [← hrz]
  exact hpos_le i r (by omega)

/-- Every configuration at step `j ≤ t` of a `CatalyticOracleTM` run using work space `≤ s` fits
inside the per-tape window `[-s, s]`. -/
theorem CatalyticOracleTM.storage_fitsIn {k catLen : ℕ} {State : Type*} {inp : List Bool}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State) (τ : Fin catLen → Bool) {t s j : ℕ}
    (hws : M.workSpace A (M.initCfg inp τ) t ≤ s) (hj : j ≤ t) :
    (M.run A inp τ j).base.tapes.storage.FitsIn (fun _ => s) := by
  have hstep : ∀ (i : Fin k) (u : ℕ),
      (M.run A inp τ (u + 1)).base.tapes.workTapePos i =
        (M.run A inp τ u).base.tapes.workTapePos i ∨
      (M.run A inp τ (u + 1)).base.tapes.workTapePos i =
        (M.run A inp τ u).base.tapes.workTapePos i + 1 ∨
      (M.run A inp τ (u + 1)).base.tapes.workTapePos i =
        (M.run A inp τ u).base.tapes.workTapePos i - 1 := by
    intro i u
    dsimp only [CatalyticOracleTM.run_eq]
    rw [CatalyticOracleTM.runFrom_succ]
    dsimp only [CatalyticOracleTM.step_eq]
    cases hq : (M.runFrom A (M.initCfg inp τ) u).base.tapes.state with
    | none => simp
    | some q =>
      cases htr : M.tr q (M.runFrom A (M.initCfg inp τ) u).base.tapes.inputSymbol
          (M.runFrom A (M.initCfg inp τ) u).base.tapes.workTapeSymbols
          (M.runFrom A (M.initCfg inp τ) u).base.catSymbol with
      | step act qb =>
        simp only [htr]
        exact signType_step_cases _ _
      | query nextNo nextYes => simp [htr]
  have hpos_le : ∀ (i : Fin k) (u : ℕ), u ≤ t →
      ((M.run A inp τ u).base.tapes.workTapePos i).natAbs ≤ s := by
    intro i u hu
    have h1 := natAbs_add_one_le_card_image
      (f := fun r => (M.run A inp τ r).base.tapes.workTapePos i)
      (by
        simp [CatalyticOracleTM.run_eq, CatalyticOracleTM.initCfg_eq, CatalyticOracleCfg.init_eq,
          CatalyticCfg.init_eq, Cfg.init])
      (hstep i) u
    have h2 : (M.visitedByTape A (M.initCfg inp τ) u i).card ≤
        (M.visitedByTape A (M.initCfg inp τ) t i).card :=
      Finset.card_le_card (M.visitedByTape_mono A _ hu i)
    have h3 : (M.visitedByTape A (M.initCfg inp τ) t i).card ≤
        M.workSpace A (M.initCfg inp τ) t := by
      dsimp only [CatalyticOracleTM.workSpace_eq]
      exact Finset.single_le_sum (f := fun r => (M.visitedByTape A (M.initCfg inp τ) t r).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change ((M.run A inp τ u).base.tapes.workTapePos i).natAbs + 1 ≤
      (M.visitedByTape A (M.initCfg inp τ) u i).card at h1
    omega
  refine ⟨fun i => hpos_le i j hj, fun i z hz => ?_⟩
  have hex : ∀ u, (M.run A inp τ u).base.tapes.workTapes i z ≠ none →
      ∃ r < u, (M.run A inp τ r).base.tapes.workTapePos i = z := by
    intro u
    induction u with
    | zero =>
      intro h
      simp [CatalyticOracleTM.run_eq, CatalyticOracleTM.initCfg_eq, CatalyticOracleCfg.init_eq,
        CatalyticCfg.init_eq, Cfg.init] at h
    | succ u ih =>
      intro h
      dsimp only [CatalyticOracleTM.run_eq] at h
      rw [CatalyticOracleTM.runFrom_succ] at h
      dsimp only [CatalyticOracleTM.step_eq] at h
      cases hq : (M.runFrom A (M.initCfg inp τ) u).base.tapes.state with
      | none =>
        simp only [hq] at h
        obtain ⟨r, hr, hrz⟩ := ih h
        exact ⟨r, by omega, hrz⟩
      | some q =>
        cases htr : M.tr q (M.runFrom A (M.initCfg inp τ) u).base.tapes.inputSymbol
            (M.runFrom A (M.initCfg inp τ) u).base.tapes.workTapeSymbols
            (M.runFrom A (M.initCfg inp τ) u).base.catSymbol with
        | query nextNo nextYes =>
          simp only [hq, htr] at h
          obtain ⟨r, hr, hrz⟩ := ih h
          exact ⟨r, by omega, hrz⟩
        | step act qb =>
          simp only [hq, htr, CatalyticAction.apply_eq, Action.apply] at h
          cases hw : (act.base.workTapes i).1 with
          | none =>
            simp only [hw] at h
            obtain ⟨r, hr, hrz⟩ := ih h
            exact ⟨r, by omega, hrz⟩
          | some sym =>
            simp only [hw] at h
            by_cases hze : z = (M.runFrom A (M.initCfg inp τ) u).base.tapes.workTapePos i
            · exact ⟨u, Nat.lt_succ_self u, hze.symm⟩
            · rw [Function.update_of_ne hze] at h
              obtain ⟨r, hr, hrz⟩ := ih h
              exact ⟨r, by omega, hrz⟩
  obtain ⟨r, hr, hrz⟩ := hex j hz
  rw [← hrz]
  exact hpos_le i r (by omega)

/-- `2 ^ (c * Nat.log2 n) ≤ (n + 1) ^ c`. -/
theorem oc_two_pow_mul_log2_le (c n : ℕ) : 2 ^ (c * Nat.log2 n) ≤ (n + 1) ^ c := by
  rw [mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.log2_eq_log_two]
    exact (Nat.pow_log_le_self 2 hn).trans (Nat.le_succ n)

end CountingHelpers

/-! ### 2. Flat Bounded-Window Simulator Definitions -/

section FlatSimulatorDefs

/-- Flat bounded-window configuration for polynomial-time simulation of a `k`-work-tape catalytic
(oracle) Turing machine. -/
structure FlatCatCfg where
  /-- Remains `true` while all work heads stay within `[-s, s]` and `out.length ≤ outCap`. -/
  ok : Bool
  /-- Control state (`some q` with `q < nQ`, or `none` when halted). -/
  st : Option ℕ
  /-- Input head position (`0 .. inp.length + 1`). -/
  inPos : ℕ
  /-- Catalytic head position (`0 .. catTape.length + 1`). -/
  catPos : ℕ
  /-- Catalytic tape bits. -/
  catTape : List Bool
  /-- Work head positions shifted by `+ s` (length `k`, entries in `0 .. 2 * s`). -/
  workPos : List ℕ
  /-- Flat presence bitmask of length `k * (2 * s + 1)` for work-tape cells. -/
  workPres : List Bool
  /-- Flat value bitmask of length `k * (2 * s + 1)` for work-tape cells. -/
  workVal : List Bool
  /-- Output tape bits (capped at `outCap`). -/
  out : List Bool
  /-- Write-only resetting query buffer (empty for oracle-free `CatalyticTM`). -/
  qBuf : List Bool
  deriving DecidableEq

/-- Framed polynomial-time encoding of `FlatCatCfg`. -/
enc_structure encFlatCatCfg : FlatCatCfg where
  ok : encBool,
  st : (encOption encUnary),
  inPos : encUnary,
  catPos : encUnary,
  catTape : encBits,
  workPos : (encList encUnary),
  workPres : encBits,
  workVal : encBits,
  out : encBits,
  qBuf : encBits

/-- Flat transition action (covering both `.step` and `.query` of `CatalyticOracleTM`). -/
structure FlatOracleAct where
  /-- `true` for an oracle `.query`, `false` for a `.step`. -/
  isQuery : Bool
  /-- Target state on negative oracle answer. -/
  nextNo : ℕ
  /-- Target state on positive oracle answer. -/
  nextYes : ℕ
  /-- Next control state on a `.step` action. -/
  nextState : Option ℕ
  /-- Input head move: `0` = left, `1` = stay, `2` = right. -/
  inMove : ℕ
  /-- Per-work-tape write action (`none` = no write, `some o` = write `o`). -/
  workWrites : List (Option (Option Bool))
  /-- Per-work-tape head move (`0`/`1`/`2`). -/
  workMoves : List ℕ
  /-- Optional output bit appended. -/
  outWrite : Option Bool
  /-- Optional catalytic bit written. -/
  catWrite : Option Bool
  /-- Catalytic head move (`0`/`1`/`2`). -/
  catMove : ℕ
  /-- Optional query-buffer bit appended. -/
  qWrite : Option Bool
  deriving DecidableEq

/-- Framed polynomial-time encoding of `FlatOracleAct`. -/
enc_structure encFlatOracleAct : FlatOracleAct where
  isQuery : encBool,
  nextNo : encUnary,
  nextYes : encUnary,
  nextState : (encOption encUnary),
  inMove : encUnary,
  workWrites : (encList (encOption (encOption encBool))),
  workMoves : (encList encUnary),
  outWrite : (encOption encBool),
  catWrite : (encOption encBool),
  catMove : encUnary,
  qWrite : (encOption encBool)

/-- Parameters shared across steps of a flat simulation run: `(inp, s, outCap)`. -/
structure FlatSimPar where
  /-- Read-only input word. -/
  inp : List Bool
  /-- Work-space window radius `s`. -/
  s : ℕ
  /-- Maximum output length `outCap`. -/
  outCap : ℕ
  deriving DecidableEq

/-- Framed polynomial-time encoding of `FlatSimPar`. -/
enc_structure encFlatSimPar : FlatSimPar where
  inp : encBits,
  s : encUnary,
  outCap : encUnary

/-- Encode a `SignType` move as `0` (neg), `1` (zero), or `2` (pos). -/
@[expose] def signToNat : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

theorem signToNat_neg : signToNat .neg = 0 := rfl
theorem signToNat_zero : signToNat .zero = 1 := rfl
theorem signToNat_pos : signToNat .pos = 2 := rfl

/-- Encode an `Option Bool` tape symbol as `0`, `1`, or `2`. -/
@[expose] def optBoolCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Decode `0, 1, 2` back to `Option Bool`. -/
@[expose] def natToOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natToOptBool_optBoolCode (o : Option Bool) :
    natToOptBool (optBoolCode o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Update a bit string at index `idx` (leaving length unchanged when `idx < l.length`). -/
@[expose] def bitsSet (l : List Bool) (idx : ℕ) (b : Bool) : List Bool :=
  if idx < l.length then l.take idx ++ [b] ++ l.drop (idx + 1) else l

theorem bitsSet_eq (l : List Bool) (idx : ℕ) (b : Bool) :
    bitsSet l idx b =
      if idx < l.length then l.take idx ++ [b] ++ l.drop (idx + 1) else l := rfl

theorem length_bitsSet (l : List Bool) (idx : ℕ) (b : Bool) :
    (bitsSet l idx b).length = l.length := by
  unfold bitsSet
  split_ifs with h
  · simp [List.length_take, List.length_drop]; omega
  · rfl

theorem getD_bitsSet (l : List Bool) (idx j : ℕ) (b d : Bool) (hidx : idx < l.length) :
    (bitsSet l idx b).getD j d = if j = idx then b else l.getD j d := by
  unfold bitsSet
  simp only [hidx, ↓reduceIte]
  by_cases hj : j < l.length
  · have hlen : (l.take idx ++ [b] ++ l.drop (idx + 1)).length = l.length := by
      simp [List.length_take, List.length_drop]; omega
    rw [list_getD_of_lt _ j d (by omega), list_getD_of_lt _ j d hj]
    by_cases h1 : j < idx
    · have hne : j ≠ idx := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · by_cases h2 : j = idx
      · subst h2
        simp only [↓reduceIte]
        rw [List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_append_right (by simp [List.length_take])]
        simp [List.length_take, Nat.min_eq_left hidx.le]
      · simp only [h2, ↓reduceIte]
        rw [List.getElem_append_right (by simp [List.length_take]; omega)]
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hidx.le, List.getElem_drop]
        congr 1; omega
  · have hne : j ≠ idx := by omega
    have hlen : (l.take idx ++ [b] ++ l.drop (idx + 1)).length = l.length := by
      simp [List.length_take, List.length_drop]; omega
    simp only [hne, ↓reduceIte]
    rw [list_getD_of_ge _ j d (by omega), list_getD_of_ge _ j d (by omega)]

/-- Clamped head movement on a finite tape of length `L` (positions `0 .. L + 1`). -/
@[expose] def moveClamped (L pos mv : ℕ) : ℕ :=
  if mv == 0 then pos - 1
  else if mv == 2 then if pos < L + 1 then pos + 1 else pos
  else pos

theorem moveClamped_eq (L pos mv : ℕ) :
    moveClamped L pos mv =
      if mv == 0 then pos - 1
      else if mv == 2 then if pos < L + 1 then pos + 1 else pos
      else pos := rfl

theorem moveClamped_eq_moveInputPos {L : ℕ} (pos : Fin (L + 2)) (d : SignType) :
    moveClamped L pos.val (signToNat d) = (Turing.moveInputPos pos d).val := by
  unfold moveClamped signToNat Turing.moveInputPos
  have hlt := pos.isLt
  cases d with
  | neg =>
    have hc : (SignType.neg.cast : ℤ) = -1 := rfl
    simp only [beq_self_eq_true, ↓reduceIte, hc]
    have h1 : ((pos.val : ℤ) + -1).toNat = pos.val - 1 := by omega
    have h2 : pos.val - 1 < L + 2 := by omega
    simp [h1, h2]
  | zero =>
    have hc : (SignType.zero.cast : ℤ) = 0 := rfl
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc, add_zero, Int.toNat_natCast, hlt,
      ↓reduceDIte]
  | pos =>
    have hc : (SignType.pos.cast : ℤ) = 1 := rfl
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hc]
    have h1 : ((pos.val : ℤ) + 1).toNat = pos.val + 1 := by omega
    simp only [h1]
    split_ifs <;> simp <;> omega

/-- Read a symbol from a length-`L` tape at clamped head position `pos : 0 .. L + 1`. -/
@[expose] def readClamped (tape : List Bool) (pos : ℕ) : Option Bool :=
  if pos == 0 || tape.length + 1 ≤ pos then none else tape[pos - 1]?

theorem readClamped_eq (tape : List Bool) (pos : ℕ) :
    readClamped tape pos =
      if pos == 0 || tape.length + 1 ≤ pos then none else tape[pos - 1]? := rfl

/-- Encode a `CatalyticOracleAction` on `Fin nQ` as a `FlatOracleAct`. -/
@[expose] def flatActionOf {k nQ : ℕ} (act : CatalyticOracleAction k (Fin nQ)) : FlatOracleAct :=
  match act with
  | .query nextNo nextYes =>
    { isQuery := true, nextNo := nextNo.val, nextYes := nextYes.val,
      nextState := none, inMove := 1, workWrites := [], workMoves := [],
      outWrite := none, catWrite := none, catMove := 1, qWrite := none }
  | .step a qb =>
    { isQuery := false, nextNo := 0, nextYes := 0,
      nextState := a.base.state.map Fin.val,
      inMove := signToNat a.base.inputTape,
      workWrites := List.ofFn fun i : Fin k => (a.base.workTapes i).1,
      workMoves := List.ofFn fun i : Fin k => signToNat (a.base.workTapes i).2,
      outWrite := a.base.output,
      catWrite := a.catWrite,
      catMove := signToNat a.catMove,
      qWrite := qb }

theorem flatActionOf_query {k nQ : ℕ} (nextNo nextYes : Fin nQ) :
    flatActionOf (k := k) (.query nextNo nextYes) =
      { isQuery := true, nextNo := nextNo.val, nextYes := nextYes.val,
        nextState := none, inMove := 1, workWrites := [], workMoves := [],
        outWrite := none, catWrite := none, catMove := 1, qWrite := none } := rfl

theorem flatActionOf_step {k nQ : ℕ} (a : CatalyticAction k (Fin nQ)) (qb : Option Bool) :
    flatActionOf (.step a qb) =
      { isQuery := false, nextNo := 0, nextYes := 0,
        nextState := a.base.state.map Fin.val,
        inMove := signToNat a.base.inputTape,
        workWrites := List.ofFn fun i : Fin k => (a.base.workTapes i).1,
        workMoves := List.ofFn fun i : Fin k => signToNat (a.base.workTapes i).2,
        outWrite := a.base.output,
        catWrite := a.catWrite,
        catMove := signToNat a.catMove,
        qWrite := qb } := rfl

/-- Base-3 encoding of a list of `Option Bool` symbols (length `k`). -/
@[expose] def workSymsCode (l : List (Option Bool)) : ℕ :=
  l.foldl (fun acc o => 3 * acc + optBoolCode o) 0

/-- Decode a base-3 code `c < 3 ^ k` back into `Fin k → Option Bool`. -/
@[expose] def decodeWorkSyms (k c : ℕ) : Fin k → Option Bool :=
  fun i => natToOptBool ((c / 3 ^ (k - 1 - i.val)) % 3)

private theorem workSymsCode_ofFn_lt {k : ℕ} (f : Fin k → Option Bool) :
    workSymsCode (List.ofFn f) < 3 ^ k := by
  have hgen : ∀ (l : List (Option Bool)) (acc : ℕ),
      l.foldl (fun a o => 3 * a + optBoolCode o) acc < (acc + 1) * 3 ^ l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons o l ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have ho : optBoolCode o < 3 := by cases o with | none => decide | some b => cases b <;> decide
      have h1 := ih (3 * acc + optBoolCode o)
      have h2 : (3 * acc + optBoolCode o + 1) * 3 ^ l.length ≤ (acc + 1) * 3 ^ (l.length + 1) := by
        rw [pow_succ']
        have : 3 * acc + optBoolCode o + 1 ≤ 3 * (acc + 1) := by omega
        calc (3 * acc + optBoolCode o + 1) * 3 ^ l.length
            ≤ 3 * (acc + 1) * 3 ^ l.length := Nat.mul_le_mul_right _ this
          _ = (acc + 1) * (3 * 3 ^ l.length) := by ring
      exact lt_of_lt_of_le h1 h2
  simpa [workSymsCode] using hgen (List.ofFn f) 0

private theorem workSymsCode_foldl_eq (l : List (Option Bool)) (acc : ℕ) :
    l.foldl (fun a o => 3 * a + optBoolCode o) acc =
      acc * 3 ^ l.length +
      ∑ i : Fin l.length, optBoolCode l[i.val] * 3 ^ (l.length - 1 - i.val) := by
  induction l generalizing acc with
  | nil => simp
  | cons o l ih =>
    simp only [List.foldl_cons, List.length_cons, ih]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
    have hsub : (∑ x : Fin l.length, optBoolCode l[x.val] * 3 ^ (l.length - (x.val + 1))) =
        ∑ x : Fin l.length, optBoolCode l[x.val] * 3 ^ (l.length - 1 - x.val) :=
      Finset.sum_congr rfl fun x _ => by congr 2; omega
    rw [hsub, pow_succ']
    ring

private theorem decodeWorkSyms_workSymsCode {k : ℕ} (f : Fin k → Option Bool) :
    decodeWorkSyms k (workSymsCode (List.ofFn f)) = f := by
  funext j
  unfold decodeWorkSyms workSymsCode
  rw [workSymsCode_foldl_eq, zero_mul, zero_add]
  have hsum : (∑ i : Fin (List.ofFn f).length,
      optBoolCode (List.ofFn f)[i.val] * 3 ^ ((List.ofFn f).length - 1 - i.val)) =
      ∑ i : Fin k, optBoolCode (f i) * 3 ^ (k - 1 - i.val) := by
    refine Finset.sum_equiv (Fin.castOrderIso List.length_ofFn).toEquiv (fun _ => by simp)
      fun i _ => ?_
    simp [List.length_ofFn]; rfl
  rw [hsum]
  let term (i : Fin k) : ℕ := optBoolCode (f i) * 3 ^ (k - 1 - i.val)
  have hhi_dvd : ∀ i : Fin k, i.val < j.val → 3 ^ (k - 1 - j.val + 1) ∣ term i := by
    intro i hi
    refine dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) _
  have hlo_lt : (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i) <
      3 ^ (k - 1 - j.val) := by
    have hbound : ∀ m : ℕ, (∑ r ∈ Finset.range m, 2 * 3 ^ r) + 1 = 3 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hle : (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i) ≤
        ∑ r ∈ Finset.range (k - 1 - j.val), 2 * 3 ^ r := by
      have hinj : ∀ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
          k - 1 - i.val ∈ Finset.range (k - 1 - j.val) := fun i hi => by
        have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
              2 * 3 ^ (k - 1 - i.val) := Finset.sum_le_sum fun i _ => by
            have : optBoolCode (f i) ≤ 2 := by
              cases f i with | none => decide | some b => cases b <;> decide
            exact Nat.mul_le_mul_right _ this
        _ = ∑ r ∈ (Finset.univ.filter (fun i : Fin k => j.val < i.val)).image
              (fun i : Fin k => k - 1 - i.val), 2 * 3 ^ r := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            dsimp only at hab
            have := a.isLt; have := b.isLt
            exact Fin.ext (by omega)
        _ ≤ ∑ r ∈ Finset.range (k - 1 - j.val), 2 * 3 ^ r :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hinj)
    have := hbound (k - 1 - j.val); omega
  have hpart : ∑ i : Fin k, term i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), term i) +
      term j +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < j.val)
      term).symm
    have h2 : Finset.univ.filter (fun i : Fin k => ¬ i.val < j.val) =
        insert j (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [h1, h2, Finset.sum_insert (by simp), add_assoc]
  rw [hpart]
  obtain ⟨Q, hQ⟩ : 3 ^ (k - 1 - j.val + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), term i :=
    Finset.dvd_sum fun i hi => hhi_dvd i (Finset.mem_filter.mp hi).2
  set p := 3 ^ (k - 1 - j.val)
  have hp_pos : 0 < p := by positivity
  have hQ' : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), term i =
      (3 * Q) * p := by
    rw [hQ, pow_succ']; ring
  rw [hQ']
  have hadd : (3 * Q) * p + term j +
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), term i) +
        (3 * Q + optBoolCode (f j)) * p := by
    dsimp only [term, p]; ring
  rw [hadd, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by
      cases f j with | none => decide | some b => cases b <;> decide)]
  exact natToOptBool_optBoolCode (f j)

/-- Key encoding `(q, inSym, workSyms, catSym) ↦ code < nQ * 3 ^ (k + 2)`. -/
@[expose] def trKeyCode (k q : ℕ) (inSym : Option Bool) (workSyms : List (Option Bool))
    (catSym : Option Bool) : ℕ :=
  ((q * 3 + optBoolCode inSym) * 3 ^ k + workSymsCode workSyms) * 3 + optBoolCode catSym

theorem trKeyCode_eq (k q : ℕ) (inSym : Option Bool) (workSyms : List (Option Bool))
    (catSym : Option Bool) :
    trKeyCode k q inSym workSyms catSym =
      ((q * 3 + optBoolCode inSym) * 3 ^ k + workSymsCode workSyms) * 3 +
        optBoolCode catSym := rfl

/-- Constant transition table of length `nQ * 3 ^ (k + 2)` for `M`. -/
@[expose] def trTableOf {k nQ : ℕ} (hnQ : 0 < nQ) (M : CatalyticOracleTM k (Fin nQ)) :
    List FlatOracleAct :=
  (List.range (nQ * 3 ^ (k + 2))).map fun idx =>
    let catSym := natToOptBool (idx % 3)
    let r1 := idx / 3
    let workSyms := decodeWorkSyms k (r1 % 3 ^ k)
    let r2 := r1 / 3 ^ k
    let inSym := natToOptBool (r2 % 3)
    let q : Fin nQ := ⟨(r2 / 3) % nQ, Nat.mod_lt _ hnQ⟩
    flatActionOf (M.tr q inSym workSyms catSym)

theorem trTableOf_eq {k nQ : ℕ} (hnQ : 0 < nQ) (M : CatalyticOracleTM k (Fin nQ)) :
    trTableOf hnQ M =
      (List.range (nQ * 3 ^ (k + 2))).map fun idx =>
        let catSym := natToOptBool (idx % 3)
        let r1 := idx / 3
        let workSyms := decodeWorkSyms k (r1 % 3 ^ k)
        let r2 := r1 / 3 ^ k
        let inSym := natToOptBool (r2 % 3)
        let q : Fin nQ := ⟨(r2 / 3) % nQ, Nat.mod_lt _ hnQ⟩
        flatActionOf (M.tr q inSym workSyms catSym) := rfl

/-- Fallback action (no-op step) used for out-of-range table lookup. -/
@[simps -isSimp, expose] def defaultFlatAct : FlatOracleAct where
  isQuery := false
  nextNo := 0
  nextYes := 0
  nextState := none
  inMove := 1
  workWrites := []
  workMoves := []
  outWrite := none
  catWrite := none
  catMove := 1
  qWrite := none

theorem defaultFlatAct_eq :
    defaultFlatAct =
      { isQuery := false, nextNo := 0, nextYes := 0, nextState := none, inMove := 1,
        workWrites := [], workMoves := [], outWrite := none, catWrite := none, catMove := 1,
        qWrite := none } := rfl

theorem trTableOf_getD {k nQ : ℕ} (hnQ : 0 < nQ) (M : CatalyticOracleTM k (Fin nQ))
    (q : Fin nQ) (inSym : Option Bool) (workSyms : Fin k → Option Bool) (catSym : Option Bool) :
    (trTableOf hnQ M).getD (trKeyCode k q.val inSym (List.ofFn workSyms) catSym) defaultFlatAct =
      flatActionOf (M.tr q inSym workSyms catSym) := by
  set idx := trKeyCode k q.val inSym (List.ofFn workSyms) catSym
  have hwc_lt : workSymsCode (List.ofFn workSyms) < 3 ^ k := workSymsCode_ofFn_lt workSyms
  have hin_lt : optBoolCode inSym < 3 := by
    cases inSym with | none => decide | some b => cases b <;> decide
  have hcat_lt : optBoolCode catSym < 3 := by
    cases catSym with | none => decide | some b => cases b <;> decide
  have h3k_pos : 0 < 3 ^ k := by positivity
  have hidx_lt : idx < nQ * 3 ^ (k + 2) := by
    have hq_le : q.val + 1 ≤ nQ := q.isLt
    have h1 : q.val * 3 + optBoolCode inSym + 1 ≤ nQ * 3 := by omega
    have h2 : (q.val * 3 + optBoolCode inSym) * 3 ^ k + workSymsCode (List.ofFn workSyms) + 1 ≤
        nQ * 3 * 3 ^ k := by
      have := Nat.mul_le_mul_right (3 ^ k) h1
      rw [Nat.add_mul, one_mul] at this
      omega
    have h3 : idx < nQ * 3 * 3 ^ k * 3 := by
      dsimp only [idx, trKeyCode]; omega
    have hpow : nQ * 3 * 3 ^ k * 3 = nQ * 3 ^ (k + 2) := by
      rw [pow_add]; ring
    omega
  rw [list_getD_of_lt _ _ _ (by simp [trTableOf, hidx_lt])]
  simp only [trTableOf, List.getElem_map, List.getElem_range]
  have hmod1 : idx % 3 = optBoolCode catSym := by
    dsimp only [idx, trKeyCode]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcat_lt]
  have hdiv1 : idx / 3 = (q.val * 3 + optBoolCode inSym) * 3 ^ k +
      workSymsCode (List.ofFn workSyms) := by
    dsimp only [idx, trKeyCode]; omega
  have hmod2 : (idx / 3) % 3 ^ k = workSymsCode (List.ofFn workSyms) := by
    rw [hdiv1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hwc_lt]
  have hdiv2 : (idx / 3) / 3 ^ k = q.val * 3 + optBoolCode inSym := by
    rw [hdiv1, mul_comm _ (3 ^ k), Nat.mul_add_div h3k_pos, Nat.div_eq_of_lt hwc_lt, add_zero]
  have hmod3 : ((idx / 3) / 3 ^ k) % 3 = optBoolCode inSym := by
    rw [hdiv2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hin_lt]
  have hdiv3 : ((idx / 3) / 3 ^ k) / 3 = q.val := by
    rw [hdiv2]; omega
  simp only [hmod1, hmod2, hmod3, hdiv3, natToOptBool_optBoolCode, decodeWorkSyms_workSymsCode]
  have hq_eq : (⟨q.val % nQ, Nat.mod_lt _ hnQ⟩ : Fin nQ) = q :=
    Fin.ext (Nat.mod_eq_of_lt q.isLt)
  rw [hq_eq]

/-- Read the `i`-th work-tape symbol of `cfg` at window radius `s`. -/
@[expose] def flatReadWork (s : ℕ) (cfg : FlatCatCfg) (i : ℕ) : Option Bool :=
  let p := cfg.workPos.getD i 0
  let idx := i * (2 * s + 1) + p
  if cfg.workPres.getD idx false then some (cfg.workVal.getD idx false) else none

theorem flatReadWork_eq (s : ℕ) (cfg : FlatCatCfg) (i : ℕ) :
    flatReadWork s cfg i =
      (let p := cfg.workPos.getD i 0
      let idx := i * (2 * s + 1) + p
      if cfg.workPres.getD idx false then some (cfg.workVal.getD idx false) else none) := rfl

/-- Apply a single work-tape update `(i, writeOpt, mv)` to `(ok, workPos, workPres, workVal)`. -/
@[expose] def applyOneWork (s i : ℕ) (wOpt : Option (Option Bool)) (mv : ℕ)
    (st : (Bool × List ℕ) × (List Bool × List Bool)) :
    (Bool × List ℕ) × (List Bool × List Bool) :=
  let ok := st.1.1
  let wpos := st.1.2
  let pres := st.2.1
  let val := st.2.2
  let p := wpos.getD i 0
  let idx := i * (2 * s + 1) + p
  let (pres', val') := match wOpt with
    | none => (pres, val)
    | some none => (bitsSet pres idx false, val)
    | some (some b) => (bitsSet pres idx true, bitsSet val idx b)
  let (ok', p') :=
    if mv == 0 then
      if p == 0 then (false, 0) else (ok, p - 1)
    else if mv == 2 then
      if p < 2 * s then (ok, p + 1) else (false, 2 * s)
    else (ok, p)
  let wpos' := if i < wpos.length then wpos.take i ++ [p'] ++ wpos.drop (i + 1) else wpos
  ((ok', wpos'), (pres', val'))

theorem applyOneWork_eq (s i : ℕ) (wOpt : Option (Option Bool)) (mv : ℕ)
    (st : (Bool × List ℕ) × (List Bool × List Bool)) :
    applyOneWork s i wOpt mv st =
      (let ok := st.1.1
      let wpos := st.1.2
      let pres := st.2.1
      let val := st.2.2
      let p := wpos.getD i 0
      let idx := i * (2 * s + 1) + p
      let (pres', val') := match wOpt with
        | none => (pres, val)
        | some none => (bitsSet pres idx false, val)
        | some (some b) => (bitsSet pres idx true, bitsSet val idx b)
      let (ok', p') :=
        if mv == 0 then
          if p == 0 then (false, 0) else (ok, p - 1)
        else if mv == 2 then
          if p < 2 * s then (ok, p + 1) else (false, 2 * s)
        else (ok, p)
      let wpos' := if i < wpos.length then wpos.take i ++ [p'] ++ wpos.drop (i + 1) else wpos
      ((ok', wpos'), (pres', val'))) := rfl

/-- Apply all `k` work-tape updates in order `0 .. k - 1`. -/
@[expose] def applyAllWork (k s : ℕ) (writes : List (Option (Option Bool))) (moves : List ℕ)
    (st : (Bool × List ℕ) × (List Bool × List Bool)) :
    (Bool × List ℕ) × (List Bool × List Bool) :=
  (List.range k).foldl (fun acc i =>
    applyOneWork s i (writes.getD i none) (moves.getD i 1) acc) st

theorem applyAllWork_eq (k s : ℕ) (writes : List (Option (Option Bool))) (moves : List ℕ)
    (st : (Bool × List ℕ) × (List Bool × List Bool)) :
    applyAllWork k s writes moves st =
      (List.range k).foldl (fun acc i =>
        applyOneWork s i (writes.getD i none) (moves.getD i 1) acc) st := rfl

/-- Look up the flat action for the current configuration `cfg` in `trTable`. -/
@[expose] def flatLookupAct (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) : FlatOracleAct :=
  let q := cfg.st.getD 0
  let inSym := readClamped par.inp cfg.inPos
  let workSyms := (List.range k).map (flatReadWork par.s cfg)
  let catSym := readClamped cfg.catTape cfg.catPos
  trTable.getD (trKeyCode k q inSym workSyms catSym) defaultFlatAct

theorem flatLookupAct_eq (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) :
    flatLookupAct k trTable par cfg =
      (let q := cfg.st.getD 0
      let inSym := readClamped par.inp cfg.inPos
      let workSyms := (List.range k).map (flatReadWork par.s cfg)
      let catSym := readClamped cfg.catTape cfg.catPos
      trTable.getD (trKeyCode k q inSym workSyms catSym) defaultFlatAct) := rfl

/-- Deterministic application of a non-query `FlatOracleAct` to `cfg`. -/
@[expose] def applyFlatStepAct (k : ℕ) (par : FlatSimPar) (cfg : FlatCatCfg)
    (act : FlatOracleAct) : FlatCatCfg :=
  let wRes := applyAllWork k par.s act.workWrites act.workMoves
    ((cfg.ok, cfg.workPos), (cfg.workPres, cfg.workVal))
  let inPos' := moveClamped par.inp.length cfg.inPos act.inMove
  let catTape' := match act.catWrite with
    | none => cfg.catTape
    | some b =>
      if cfg.catPos == 0 || cfg.catTape.length + 1 ≤ cfg.catPos then cfg.catTape
      else bitsSet cfg.catTape (cfg.catPos - 1) b
  let catPos' := moveClamped cfg.catTape.length cfg.catPos act.catMove
  let (okOut, out') := match act.outWrite with
    | none => (wRes.1.1, cfg.out)
    | some b =>
      if cfg.out.length < par.outCap then (wRes.1.1, cfg.out ++ [b])
      else (false, cfg.out)
  let qBuf' := match act.qWrite with
    | none => cfg.qBuf
    | some b => cfg.qBuf ++ [b]
  { ok := okOut, st := act.nextState, inPos := inPos', catPos := catPos', catTape := catTape',
    workPos := wRes.1.2, workPres := wRes.2.1, workVal := wRes.2.2, out := out', qBuf := qBuf' }

theorem applyFlatStepAct_eq (k : ℕ) (par : FlatSimPar) (cfg : FlatCatCfg)
    (act : FlatOracleAct) :
    applyFlatStepAct k par cfg act =
      (let wRes := applyAllWork k par.s act.workWrites act.workMoves
        ((cfg.ok, cfg.workPos), (cfg.workPres, cfg.workVal))
      let inPos' := moveClamped par.inp.length cfg.inPos act.inMove
      let catTape' := match act.catWrite with
        | none => cfg.catTape
        | some b =>
          if cfg.catPos == 0 || cfg.catTape.length + 1 ≤ cfg.catPos then cfg.catTape
          else bitsSet cfg.catTape (cfg.catPos - 1) b
      let catPos' := moveClamped cfg.catTape.length cfg.catPos act.catMove
      let (okOut, out') := match act.outWrite with
        | none => (wRes.1.1, cfg.out)
        | some b =>
          if cfg.out.length < par.outCap then (wRes.1.1, cfg.out ++ [b])
          else (false, cfg.out)
      let qBuf' := match act.qWrite with
        | none => cfg.qBuf
        | some b => cfg.qBuf ++ [b]
      { ok := okOut, st := act.nextState, inPos := inPos', catPos := catPos', catTape := catTape',
        workPos := wRes.1.2, workPres := wRes.2.1, workVal := wRes.2.2, out := out',
        qBuf := qBuf' }) := rfl

/-- Initial flat configuration for `q₀`, catalytic tape `catTape`, and window radius `s`. -/
@[simps -isSimp, expose] def flatInitCfg (k q₀ s : ℕ) (catTape : List Bool) : FlatCatCfg where
  ok := true
  st := some q₀
  inPos := 1
  catPos := 0
  catTape := catTape
  workPos := List.replicate k s
  workPres := List.replicate (k * (2 * s + 1)) false
  workVal := List.replicate (k * (2 * s + 1)) false
  out := []
  qBuf := []

theorem flatInitCfg_eq (k q₀ s : ℕ) (catTape : List Bool) :
    flatInitCfg k q₀ s catTape =
      { ok := true, st := some q₀, inPos := 1, catPos := 0, catTape := catTape,
        workPos := List.replicate k s, workPres := List.replicate (k * (2 * s + 1)) false,
        workVal := List.replicate (k * (2 * s + 1)) false, out := [], qBuf := [] } := rfl

/-- One oracle-step program for `CatalyticOracleTM` simulation. -/
@[expose] def flatOracleStepProg (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) : WordQueryComp Unit FlatCatCfg :=
  if cfg.ok && cfg.st.isSome then
    let act := flatLookupAct k trTable par cfg
    if act.isQuery then
      (fun b => { cfg with st := some (if b then act.nextYes else act.nextNo), qBuf := [] }) <$>
        queryBit cfg.qBuf
    else pure (applyFlatStepAct k par cfg act)
  else pure cfg

theorem flatOracleStepProg_eq (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) :
    flatOracleStepProg k trTable par cfg =
      (if cfg.ok && cfg.st.isSome then
        let act := flatLookupAct k trTable par cfg
        if act.isQuery then
          (fun b =>
            { cfg with st := some (if b then act.nextYes else act.nextNo), qBuf := [] }) <$>
            queryBit cfg.qBuf
        else pure (applyFlatStepAct k par cfg act)
      else pure cfg) := rfl

/-- One deterministic step for oracle-free `CatalyticTM` simulation. -/
@[expose] def flatDetStep (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) : FlatCatCfg :=
  if cfg.ok && cfg.st.isSome then
    applyFlatStepAct k par cfg (flatLookupAct k trTable par cfg)
  else cfg

theorem flatDetStep_eq (k : ℕ) (trTable : List FlatOracleAct) (par : FlatSimPar)
    (cfg : FlatCatCfg) :
    flatDetStep k trTable par cfg =
      if cfg.ok && cfg.st.isSome then
        applyFlatStepAct k par cfg (flatLookupAct k trTable par cfg)
      else cfg := rfl

end FlatSimulatorDefs

end Papers.arxiv_2512_09374
