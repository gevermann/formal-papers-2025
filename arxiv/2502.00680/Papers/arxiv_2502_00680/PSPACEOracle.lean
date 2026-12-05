module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
public import Papers.arxiv_2502_00680.BSSTheorem1
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Oracle Machines and Theorem 2(a) (`QBF` Collapse)

This module defines deterministic polynomial-space oracle Turing machines (`PSPACEWithOracle`),
proves `PSPACE^A = PSPACE` for every `A ∈ PSPACE`, and establishes **Theorem 2(a)** of Meer and
Wurm (`arXiv:2502.00680`): relative to the `PSPACE`-complete oracle `QBF`,
`P^QBF = NP^QBF = ∃ℝ^QBF = PSPACE^QBF = PSPACE`.

## Main definitions

* `Papers.arxiv_2502_00680.PSPACEWithOracle`: deterministic polynomial-space oracle class
  `PSPACE^A`.
* `Papers.arxiv_2502_00680.oracleQBF`: real-embedded `QBF` oracle
  `bitsToReals '' (encQBF '' TQBF)`.

## Main results

* `Papers.arxiv_2502_00680.PSPACEWithOracle_eq_PSPACE`: `PSPACE^A = PSPACE` for `A ∈ PSPACE`.
* `Papers.arxiv_2502_00680.ExistsRWithOracle_oracleQBF_eq_PSPACE`: `∃ℝ^QBF = PSPACE`.
* `Papers.arxiv_2502_00680.theorem2a`: **Theorem 2(a)**
  (`P^QBF = NP^QBF = ∃ℝ^QBF = PSPACE^QBF = PSPACE`).
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity Cslib.Turing
open Turing Turing.MultiTapeTM Turing.MultiTapeMachine Turing.MultiTapePTM
open Turing.MultiTapeTM.ComputableInPolyTime

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Part 1: Deterministic polynomial-space oracle class `PSPACE^A` -/

/-- **Deterministic polynomial-space oracle Turing machine class `PSPACE^A`**: languages decided
by a deterministic oracle multi-tape machine (`MultiTapePTM k Bool Control Unit` with coins fixed
to `false`) whose total work, output, query, and answer storage stays bounded by a polynomial `S`
along every halting run. -/
@[expose] def PSPACEWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (Set α) :=
  {L | ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Unit) (S : ℕ → ℕ),
      Cslib.PolynomiallyBounded S ∧
      ∀ a : α, ∃ T : ℕ,
        let cfg := fun i => (machine.answerStep (languageOracle A))^[i]
          (FiniteConfig.init machine.initial (enc a))
        (cfg T).tapes.state = none ∧
        (∀ i ≤ T, FiniteConfig.SpaceBound (enc a).length (S (enc a).length) 1 (cfg i)) ∧
        (a ∈ L ↔ (cfg T).tapes.output = encBool true)}

private theorem stackTape_read_last_ne_none {Symbol : Type*} (st : StackTape Symbol)
    (hpos : 0 < st.length) : st.read (st.length - 1) ≠ none := by
  rcases st with ⟨l, hlast⟩
  cases l with
  | nil => simp [StackTape.length] at hpos
  | cons a tl =>
    have hlt : (a :: tl).length - 1 < (a :: tl).length := by simp
    have hget : (a :: tl).getLast? = some ((a :: tl)[(a :: tl).length - 1]'hlt) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
    intro hnone
    apply hlast
    rw [hget]
    have hread : ({ toList := a :: tl, toList_getLast?_ne_some_none := hlast } :
        StackTape Symbol).read ((a :: tl).length - 1) = (a :: tl)[(a :: tl).length - 1]'hlt := by
      rw [StackTape.read_eq_getElem?]
      simp
    rw [← hread]
    exact congrArg some hnone

private theorem biTape_spaceUsed_of_support {Symbol : Type*} {tape : BiTape Symbol}
    {f : ℤ → Option Symbol} {head : ℤ} {s : ℕ}
    (hrep : tape.Represents f head) (hhead : head.natAbs ≤ s)
    (hsupp : ∀ z : ℤ, f z ≠ none → z.natAbs ≤ s) :
    tape.spaceUsed ≤ 2 * s + 1 := by
  have hleft : tape.left.length ≤ (head + s).toNat := by
    by_cases h0 : tape.left.length = 0
    · omega
    · have hne := stackTape_read_last_ne_none tape.left (Nat.pos_of_ne_zero h0)
      have hread : tape.read (Int.negSucc (tape.left.length - 1)) =
          tape.left.read (tape.left.length - 1) := rfl
      rw [← hread, hrep] at hne
      have hbd := hsupp _ hne
      have : Int.negSucc (tape.left.length - 1) = -(tape.left.length : ℤ) := by omega
      rw [this] at hbd
      omega
  have hright : tape.right.length ≤ ((s : ℤ) - head).toNat := by
    by_cases h0 : tape.right.length = 0
    · omega
    · have hne := stackTape_read_last_ne_none tape.right (Nat.pos_of_ne_zero h0)
      have hread : tape.read (Int.ofNat ((tape.right.length - 1) + 1)) =
          tape.right.read (tape.right.length - 1) := rfl
      rw [← hread, hrep] at hne
      have hbd := hsupp _ hne
      have hlen1 : tape.right.length - 1 + 1 = tape.right.length := by omega
      have hof : Int.ofNat ((tape.right.length - 1) + 1) = (tape.right.length : ℤ) := by
        simp [Int.ofNat_eq_natCast, hlen1]
      rw [hof] at hbd
      omega
  unfold BiTape.spaceUsed
  omega

private theorem runFrom_workTape_visited_and_support {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (w : List Bool) (s : ℕ)
    (hsp : tm.RunsInSpace w s) (t : ℕ) (r : Fin k) :
    ((tm.runFrom (tm.initCfg w) t).workTapePos r).natAbs ≤ s ∧
    ∀ z : ℤ, (tm.runFrom (tm.initCfg w) t).workTapes r z ≠ none → z.natAbs ≤ s := by
  have hvis_bound : ∀ (n : ℕ) (i : ℕ), i ≤ n →
      ∀ z : ℤ, min 0 ((tm.runFrom (tm.initCfg w) i).workTapePos r) ≤ z →
        z ≤ max 0 ((tm.runFrom (tm.initCfg w) i).workTapePos r) →
        z ∈ (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n).visitedByTapeHead r := by
    intro n i hi
    induction i with
    | zero =>
      intro z hlo hhi
      have hpos0 : (tm.runFrom (tm.initCfg w) 0).workTapePos r = 0 := rfl
      simp only [hpos0, min_self, max_self] at hlo hhi
      have hz0 : z = 0 := by omega
      subst hz0
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      refine ⟨tm.initCfg w, ?_, rfl⟩
      exact ⟨⟨0, by omega⟩, rfl⟩
    | succ i ih =>
      intro z hlo hhi
      set p := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n
      have hstep_pos :
          |(tm.runFrom (tm.initCfg w) (i + 1)).workTapePos r -
            (tm.runFrom (tm.initCfg w) i).workTapePos r| ≤ 1 := by
        have hstepEq : tm.runFrom (tm.initCfg w) (i + 1) =
            tm.step (tm.runFrom (tm.initCfg w) i) :=
          Function.iterate_succ_apply' tm.step i (tm.initCfg w)
        rw [hstepEq]
        cases hst : (tm.runFrom (tm.initCfg w) i).state with
        | none => rw [tm.step_of_halt hst]; simp
        | some q =>
          rw [tm.step_workTapePos_of_state hst r, add_sub_cancel_left]
          cases ((tm.tr q _ _).workTapes r).2 <;> norm_num [SignType.cast]
      rw [abs_le] at hstep_pos
      by_cases hzeq : z = (tm.runFrom (tm.initCfg w) (i + 1)).workTapePos r
      · subst z
        rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
        refine ⟨tm.runFrom (tm.initCfg w) (i + 1), ?_, rfl⟩
        exact ⟨⟨i + 1, by change i + 1 < n + 1; omega⟩, rfl⟩
      · refine ih (by omega) z ?_ ?_ <;> omega
  have hpos_le : ∀ n : ℕ, ((tm.runFrom (tm.initCfg w) n).workTapePos r).natAbs ≤ s := by
    intro n
    set p := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) n
    have hps : p.space ≤ s := (MultiTapeTM.runsInSpace_iff.mp hsp) n
    have hcard : p.spaceUsedByTape r ≤ s := by
      have hle : p.spaceUsedByTape r ≤ ∑ j : Fin k, p.spaceUsedByTape j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      exact hle.trans hps
    let pos := (tm.runFrom (tm.initCfg w) n).workTapePos r
    have hsub : Finset.Icc (min 0 pos) (max 0 pos) ⊆ p.visitedByTapeHead r := fun z hz => by
      rw [Finset.mem_Icc] at hz
      exact hvis_bound n n le_rfl z hz.1 hz.2
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    change (max 0 pos + 1 - min 0 pos).toNat ≤ p.spaceUsedByTape r at hc
    omega
  refine ⟨hpos_le t, ?_⟩
  induction t with
  | zero => intro z hz; exact absurd rfl hz
  | succ t ih =>
    intro z hz
    have hstepEq : tm.runFrom (tm.initCfg w) (t + 1) =
        tm.step (tm.runFrom (tm.initCfg w) t) :=
      Function.iterate_succ_apply' tm.step t (tm.initCfg w)
    rw [hstepEq] at hz
    cases hst : (tm.runFrom (tm.initCfg w) t).state with
    | none => rw [tm.step_of_halt hst] at hz; exact ih z hz
    | some q =>
      rw [tm.step_workTapes_of_state hst r] at hz
      split at hz
      · exact ih z hz
      · by_cases heq : z = (tm.runFrom (tm.initCfg w) t).workTapePos r
        · subst heq; exact hpos_le t
        · rw [Function.update_of_ne heq] at hz; exact ih z hz

private theorem rep_transfer {k : ℕ} {Symbol State : Type}
    {fin : FiniteCfg k Symbol State} {inp : List Symbol} (hIn : fin.input = inp)
    {c : Cfg k Symbol State inp}
    (hR : fin.Represents (hIn.symm ▸ c)) :
    fin.state = c.state ∧ fin.inputSymbol = c.inputSymbol ∧
    fin.workTapeSymbols = c.workTapeSymbols ∧ fin.output = c.output ∧
    (∀ r, (fin.workTapes r).Represents (c.workTapes r) (c.workTapePos r)) ∧
    (∀ act : Action k Symbol State,
      (fin.step act).Represents (hIn.symm ▸ act.apply c)) := by
  rcases fin with ⟨inp', st, ip, wt, out⟩
  dsimp only at hIn
  subst hIn
  exact ⟨hR.state, hR.inputSymbol, hR.workTapeSymbols, hR.output, hR.workTapes, hR.step⟩

/-- Every problem in `PSPACE` lies in `PSPACEWithOracle A` for every oracle `A`. -/
theorem PSPACE_subset_PSPACEWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PSPACE enc ⊆ PSPACEWithOracle A enc := by
  classical
  intro L hL
  obtain ⟨t, s, hs, k, State, hFin, tm, hDec⟩ := mem_PSPACE_iff.mp hL
  obtain ⟨c, d, hsc⟩ := hs.exists_le
  let machine : MultiTapePTM k Bool State Unit :=
    { initial := tm.q₀
      tr := fun q inp work _ _ => .step (tm.tr q inp work) (fun _ => none) (fun _ => 0) }
  let S : ℕ → ℕ := fun n => 2 * (c * (n + 1) ^ d) + 2
  have hS_poly : Cslib.PolynomiallyBounded S := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨2 * c + 2, d, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    dsimp only [S]
    nlinarith
  refine ⟨k, State, hFin, machine, S, hS_poly, fun a => ?_⟩
  have hDecA := hDec a
  have hSpace : tm.RunsInSpace (enc a) (s a) := hDecA.2.2
  obtain ⟨rp, hrpHead, hrpHalt, hrpOut, hrpLen, _⟩ :=
    (computesInTimeAndSpace_iff_exists_runPath (tm := tm) (input := enc a)
      (output := encBool (indicator L a)) (t := t a) (s := s a)).mp hDecA
  have hRunLast : tm.runFrom (tm.initCfg (enc a)) rp.length = rp.last := by
    rw [← hrpHead]; exact (tm.runPath_last_eq_runFrom rp).symm
  let T := rp.length
  have hHaltT : (tm.runFrom (tm.initCfg (enc a)) T).state = none := hRunLast.symm ▸ hrpHalt
  have hOutT : (tm.runFrom (tm.initCfg (enc a)) T).output = encBool (indicator L a) :=
    hRunLast.symm ▸ hrpOut
  let cfg := fun i => (machine.answerStep (languageOracle A))^[i]
    (FiniteConfig.init machine.initial (enc a))
  have hRep : ∀ i,
      (cfg i).channels = (fun _ => ([], BiTape.nil)) ∧
      ∃ hIn : (cfg i).tapes.input = enc a,
        (cfg i).tapes.Represents (hIn.symm ▸ tm.runFrom (tm.initCfg (enc a)) i) := by
    intro i
    induction i with
    | zero =>
      exact ⟨rfl, rfl, FiniteCfg.represents_init tm.q₀ (enc a)⟩
    | succ i ih =>
      obtain ⟨hCh, hIn, hR⟩ := ih
      obtain ⟨hSt, hInSym, hWtSym, _, _, hStep⟩ := rep_transfer hIn hR
      have hstepEq : cfg (i + 1) = machine.answerStep (languageOracle A) (cfg i) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstepEq]
      unfold answerStep
      cases hs_i : (cfg i).tapes.state with
      | none =>
        have hnone : (tm.runFrom (tm.initCfg (enc a)) i).state = none := hSt.symm.trans hs_i
        have hrunEq :
            tm.runFrom (tm.initCfg (enc a)) (i + 1) = tm.runFrom (tm.initCfg (enc a)) i := by
          have hs' : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
              tm.step (tm.runFrom (tm.initCfg (enc a)) i) :=
            Function.iterate_succ_apply' tm.step i (tm.initCfg (enc a))
          rw [hs', tm.step_of_halt hnone]
        refine ⟨hCh, hIn, ?_⟩
        rw [hrunEq]; exact hR
      | some q =>
        simp only [machine, FiniteConfig.step, Option.toList_none, List.append_nil]
        refine ⟨funext fun _ => by rw [hCh]; rfl, hIn, ?_⟩
        have hstQ : (tm.runFrom (tm.initCfg (enc a)) i).state = some q := hSt.symm.trans hs_i
        have hnext : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
            (tm.tr q (cfg i).tapes.inputSymbol (cfg i).tapes.workTapeSymbols).apply
              (tm.runFrom (tm.initCfg (enc a)) i) := by
          have hs' : tm.runFrom (tm.initCfg (enc a)) (i + 1) =
              tm.step (tm.runFrom (tm.initCfg (enc a)) i) :=
            Function.iterate_succ_apply' tm.step i (tm.initCfg (enc a))
          rw [hs', tm.step_of_state hstQ, hInSym, hWtSym]
        rw [hnext]
        exact hStep _
  have hOutMono : ∀ i j, i ≤ j → (tm.runFrom (tm.initCfg (enc a)) i).output.length ≤
      (tm.runFrom (tm.initCfg (enc a)) j).output.length := by
    intro i j hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      refine ih.trans ?_
      have hs' : tm.runFrom (tm.initCfg (enc a)) (i + (m + 1)) =
          tm.step (tm.runFrom (tm.initCfg (enc a)) (i + m)) := by
        rw [← Nat.add_assoc]; exact Function.iterate_succ_apply' tm.step (i + m) _
      rw [hs']
      cases hst : (tm.runFrom (tm.initCfg (enc a)) (i + m)).state with
      | none => rw [tm.step_of_halt hst]
      | some q =>
        rw [tm.step_of_state hst]
        simp only [Action.apply, List.length_append]
        omega
  refine ⟨T, ?_, ?_, ?_⟩
  · obtain ⟨_, hIn, hR⟩ := hRep T
    exact (rep_transfer hIn hR).1.trans hHaltT
  · intro i hi
    obtain ⟨hCh, hIn, hR⟩ := hRep i
    obtain ⟨_, _, _, hOutEq, hWtRep, _⟩ := rep_transfer hIn hR
    have hSa : s a ≤ c * ((enc a).length + 1) ^ d := hsc a
    refine ⟨by rw [hIn], ?_, ?_, ?_, ?_⟩
    · intro r
      obtain ⟨hpos, hsupp⟩ := runFrom_workTape_visited_and_support tm (enc a) (s a) hSpace i r
      have hsu := biTape_spaceUsed_of_support (hWtRep r) hpos hsupp
      dsimp only [cfg, S] at hsu ⊢
      omega
    · rw [hOutEq]
      have hlen1 : (tm.runFrom (tm.initCfg (enc a)) i).output.length ≤ 1 := by
        have h1 := hOutMono i T hi
        rw [hOutT] at h1
        exact h1.trans (by rfl)
      dsimp only [S]
      omega
    · intro u; rw [hCh]; simp
    · intro u; rw [hCh]; simp [BiTape.spaceUsed, BiTape.nil, StackTape.length_nil]
  · obtain ⟨_, hIn, hR⟩ := hRep T
    rw [(rep_transfer hIn hR).2.2.2.1, hOutT]
    by_cases ha : a ∈ L
    · have hind : indicator L a = true := (indicator_eq_iff.mp rfl a).mp ha
      simp [ha, hind]
    · have hind : indicator L a = false :=
        Bool.eq_false_iff.mpr fun h => ha ((indicator_eq_iff.mp rfl a).mpr h)
      simp [ha, hind, encBool]

private theorem answerStep_of_halted {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    {cfg : FiniteConfig k Bool Control Unit} (hh : cfg.tapes.state = none) :
    machine.answerStep ans cfg = cfg := by
  unfold answerStep
  rw [hh]

private theorem iterate_answerStep_of_halted {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    {cfg : FiniteConfig k Bool Control Unit} {t n : ℕ} (hle : t ≤ n)
    (hh : ((machine.answerStep ans)^[t] cfg).tapes.state = none) :
    (machine.answerStep ans)^[n] cfg = (machine.answerStep ans)^[t] cfg := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => rfl
  | succ m ih =>
    change (machine.answerStep ans)^[(t + m) + 1] cfg = (machine.answerStep ans)^[t] cfg
    rw [Function.iterate_succ_apply', ih, answerStep_of_halted machine ans hh]

private def finListsLe : ℕ → Finset (List Bool)
  | 0 => {[]}
  | B + 1 =>
    finListsLe B ∪ ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·))

private theorem mem_finListsLe {B : ℕ} {w : List Bool} (hw : w.length ≤ B) :
    w ∈ finListsLe B := by
  induction B generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst this; simp [finListsLe]
  | succ B ih =>
    cases w with
    | nil => exact Finset.mem_union_left _ (ih (by simp))
    | cons b tl =>
      have htl : tl ∈ finListsLe B := ih (by simp at hw; omega)
      cases b
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))

private theorem card_finListsLe (B : ℕ) : (finListsLe B).card < 2 ^ (B + 1) := by
  induction B with
  | zero => simp [finListsLe]
  | succ B ih =>
    have hsub : finListsLe (B + 1) ⊆
        {[]} ∪ ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·)) := by
      intro w hw
      have hlen : w.length ≤ B + 1 := by
        -- Prove membership implies length ≤ B + 1
        have hlenAux : ∀ n x, x ∈ finListsLe n → x.length ≤ n := by
          intro n; induction n with
          | zero => intro x hx; simp only [finListsLe, Finset.mem_singleton] at hx; subst hx; simp
          | succ n ihn =>
            intro x hx
            simp only [finListsLe, Finset.mem_union, Finset.mem_image] at hx
            rcases hx with h | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
            · have := ihn x h; omega
            · have := ihn y hy; simp; omega
            · have := ihn y hy; simp; omega
        exact hlenAux (B + 1) w hw
      cases w with
      | nil => exact Finset.mem_union_left _ (by simp)
      | cons b tl =>
        have htl : tl ∈ finListsLe B := mem_finListsLe (by simp at hlen; omega)
        cases b
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨tl, htl, rfl⟩))
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le {[]}
      ((finListsLe B).image (false :: ·) ∪ (finListsLe B).image (true :: ·))
    have hc3 := Finset.card_union_le ((finListsLe B).image (false :: ·))
      ((finListsLe B).image (true :: ·))
    have hc4 := Finset.card_image_le (s := finListsLe B) (f := (false :: ·))
    have hc5 := Finset.card_image_le (s := finListsLe B) (f := (true :: ·))
    have hpow : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by ring
    simp only [Finset.card_singleton] at hc2
    omega

private theorem halting_time_lt_two_pow {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (ans : Unit × List Bool → List Bool)
    (init : FiniteConfig k Bool Control Unit) (T B : ℕ)
    (hHalt : ((machine.answerStep ans)^[T] init).tapes.state = none)
    (hLen : ∀ i ≤ T, (encFiniteConfig ((machine.answerStep ans)^[i] init)).length ≤ B) :
    ∃ t₀ < 2 ^ (B + 1), t₀ ≤ T ∧
      ((machine.answerStep ans)^[t₀] init).tapes.state = none := by
  classical
  have hex : ∃ t, ((machine.answerStep ans)^[t] init).tapes.state = none := ⟨T, hHalt⟩
  let t₀ := Nat.find hex
  have ht₀_halt : ((machine.answerStep ans)^[t₀] init).tapes.state = none := Nat.find_spec hex
  have ht₀_le : t₀ ≤ T := Nat.find_min' hex hHalt
  have ht₀_min : ∀ i < t₀, ((machine.answerStep ans)^[i] init).tapes.state ≠ none :=
    fun i hi => Nat.find_min hex hi
  by_contra hnot
  push Not at hnot
  have hge : 2 ^ (B + 1) ≤ t₀ := by
    by_contra hlt
    exact hnot t₀ (by omega) ht₀_le ht₀_halt
  let f : Fin (2 ^ (B + 1)) → List Bool := fun i =>
    encFiniteConfig ((machine.answerStep ans)^[i.val] init)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ (B + 1)))), f i ∈ finListsLe B := fun i _ =>
    mem_finListsLe (hLen i.val (by omega))
  have hcard : (finListsLe B).card < (Finset.univ : Finset (Fin (2 ^ (B + 1)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact card_finListsLe B
  obtain ⟨i, _, j, _, hij, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hcfgEq : (machine.answerStep ans)^[i.val] init = (machine.answerStep ans)^[j.val] init :=
    encFiniteConfig.injective hfeq
  have hContra : ∀ a b : ℕ, a < b → b < 2 ^ (B + 1) →
      (machine.answerStep ans)^[a] init = (machine.answerStep ans)^[b] init → False := by
    intro a b hab hb heq
    have hper : ∀ m : ℕ,
        (machine.answerStep ans)^[a + m] init =
          (machine.answerStep ans)^[a + m % (b - a)] init := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        by_cases hm : m < b - a
        · rw [Nat.mod_eq_of_lt hm]
        · have hsub : a + m = (m - (b - a)) + b := by omega
          have hstep1 : (machine.answerStep ans)^[a + m] init =
              (machine.answerStep ans)^[a + (m - (b - a))] init := by
            rw [hsub, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
            congr 1; omega
          rw [hstep1, ih (m - (b - a)) (by omega)]
          congr 2
          rw [← Nat.mod_eq_sub_mod (by omega)]
    have hat : a < t₀ := by omega
    have hbt : b < t₀ := by omega
    have hhit := hper (t₀ - a)
    have hadd : a + (t₀ - a) = t₀ := by omega
    rw [hadd] at hhit
    have hlt_t0 : a + (t₀ - a) % (b - a) < t₀ := by
      have hmod : (t₀ - a) % (b - a) < b - a := Nat.mod_lt _ (by omega)
      omega
    exact ht₀_min _ hlt_t0 (hhit ▸ ht₀_halt)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hContra i.val j.val hlt j.isLt hcfgEq
  · exact hContra j.val i.val hlt i.isLt hcfgEq.symm

/-- **`PSPACE` relative to an oracle in `PSPACE` collapses to `PSPACE`**: simulated in polynomial
space via pigeonhole bound `2 ^ (B + 1)` and `ComputableInO.iterate`. -/
theorem PSPACEWithOracle_subset_PSPACE {α : Type} {A : Set (List Bool)} (enc : α ↪ List Bool)
    (hA : A ∈ PSPACE encBits) : PSPACEWithOracle A enc ⊆ PSPACE enc := by
  classical
  obtain ⟨TA, SA, hSA, g, hg, hgA⟩ := exists_computableInO_of_mem_PSPACE hA
  have hg' : g = fun w => decide (w ∈ A) := funext fun w =>
    Bool.eq_iff_iff.mpr ⟨fun h => decide_eq_true ((hgA w).mpr h),
      fun h => (hgA w).mp (of_decide_eq_true h)⟩
  subst hg'
  rintro L ⟨k, Control, hFin, machine, S, hSpoly, hSpec⟩
  let _ : Fintype Control := Fintype.ofFinite Control
  let _ : Inhabited (FiniteConfig k Bool Control Unit) :=
    ⟨FiniteConfig.init machine.initial []⟩
  obtain ⟨cS, dS, hcS⟩ := Cslib.polynomiallyBounded_iff_le.mp hSpoly
  obtain ⟨e, hstep⟩ := machine.answerStep_inO hg
  obtain ⟨cg, dg, hSg⟩ := hSA.exists_le
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  let Bfn : α → ℕ := fun a =>
    cf * ((enc a).length + cS * ((enc a).length + 1) ^ dS + 1 + 1)
  let Nfn : α → ℕ := fun a => 2 ^ (Bfn a + 1)
  have hB_pt : ComputableInPolyTime Bfn enc encUnary := by
    have hlen : ComputableInPolyTime (fun a => (enc a).length) enc encUnary :=
      ComputableInPolyTime.encoding_length enc
    let q : Polynomial ℕ := Polynomial.C cf *
      (Polynomial.X + Polynomial.C cS * (Polynomial.X + 1) ^ dS + Polynomial.C 2)
    exact pt_of_eq ((ComputableInPolyTime.unary_eval q).comp hlen) fun a => by
      simp [q, Bfn]
  have hN_pt : ComputableInPolyTime Nfn enc encNat := by
    have hbits : ComputableInPolyTime (fun a => List.replicate (Bfn a + 1) false ++ [true])
        enc encBits :=
      bitsAppend ((bitsReplicate false).comp (unary_add' hB_pt (.const 1))) (.const [true])
    refine hbits.of_enc_eq fun a => ?_
    simp only [encBits_apply, encNat_apply, Nfn]
    have htwo : ∀ m : ℕ, Nat.bits (2 ^ m) = List.replicate m false ++ [true] := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 ^ (m + 1) = Nat.bit false (2 ^ m) by simp [Nat.bit_val, pow_succ'],
          Nat.bits_append_bit _ false (fun h => absurd h (Nat.two_pow_pos m).ne'), ih]
        simp [List.replicate_succ]
    exact htwo (Bfn a + 1)
  obtain ⟨dn, _, hn⟩ := hN_pt.exists_degree
  have hinit : ComputableInPolyTime
      (fun a => FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (enc a))
      enc encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init (by fun_prop) _
  obtain ⟨di, _, hinit⟩ := hinit.exists_degree
  have hout : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool Control Unit => decide (cfg.tapes.output = encBool true))
      encFiniteConfig encBool := by
    have ho : ComputableInPolyTime
        (fun cfg : FiniteConfig k Bool Control Unit => cfg.tapes.output)
        encFiniteConfig encBits := by
      fun_prop
    exact pt_of_eq (ComputableInPolyTime.beq ho (.const (encBool true))) fun cfg =>
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])
  obtain ⟨do', _, hout⟩ := hout.exists_degree
  set step := machine.answerStep (languageOracle A)
  have hstep_eq : (machine.answerStep fun q => [decide (q.2 ∈ A)]) = step := rfl
  have htraj : ∀ a : α,
      (∀ i ≤ Nfn a,
        FiniteConfig.SpaceBound (enc a).length (cS * ((enc a).length + 1) ^ dS) 1
          (step^[i] (FiniteConfig.init machine.initial (enc a)))) ∧
      (a ∈ L ↔ (step^[Nfn a] (FiniteConfig.init machine.initial (enc a))).tapes.output =
        encBool true) := by
    intro a
    obtain ⟨T, hHaltT, hSBT, hAccT⟩ := hSpec a
    have hSBT' : ∀ i ≤ T,
        FiniteConfig.SpaceBound (enc a).length (cS * ((enc a).length + 1) ^ dS) 1
          (step^[i] (FiniteConfig.init machine.initial (enc a))) := fun i hi =>
      (hSBT i hi).mono le_rfl (hcS (enc a).length) le_rfl
    have hLenT : ∀ i ≤ T,
        (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := fun i hi => hcf _ _ _ _ (hSBT' i hi)
    obtain ⟨t₀, ht₀_lt, ht₀_leT, ht₀_halt⟩ :=
      halting_time_lt_two_pow machine (languageOracle A)
        (FiniteConfig.init machine.initial (enc a)) T (Bfn a) hHaltT hLenT
    have hEqN : step^[Nfn a] (FiniteConfig.init machine.initial (enc a)) =
        step^[t₀] (FiniteConfig.init machine.initial (enc a)) :=
      iterate_answerStep_of_halted machine (languageOracle A) (Nat.le_of_lt ht₀_lt) ht₀_halt
    have hEqT : step^[T] (FiniteConfig.init machine.initial (enc a)) =
        step^[t₀] (FiniteConfig.init machine.initial (enc a)) :=
      iterate_answerStep_of_halted machine (languageOracle A) ht₀_leT ht₀_halt
    refine ⟨fun i _ => ?_, ?_⟩
    · by_cases hi : i ≤ t₀
      · exact hSBT' i (hi.trans ht₀_leT)
      · rw [iterate_answerStep_of_halted machine (languageOracle A) (by omega) ht₀_halt]
        exact hSBT' t₀ ht₀_leT
    · dsimp only at hAccT
      rw [hAccT, hEqN, hEqT]
  have hit := ComputableInO.iterate hn.inO hinit.inO (hstep_eq ▸ hstep)
    (R := fun a => (Bfn a + 1) ^ e + wordMax TA (cS * ((enc a).length + 1) ^ dS))
    (Q := fun a => (Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg)
    (B := Bfn)
    (fun a i hi => by
      have hsb := (htraj a).1 i hi
      have hl : (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := hcf _ _ _ _ hsb
      have hreq := machine.length_pendingRequest_le hsb
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) e)
        (le_wordMax TA hreq))
    (fun a i hi => by
      have hsb := (htraj a).1 i hi
      have hl : (encFiniteConfig (step^[i] (FiniteConfig.init machine.initial (enc a)))).length ≤
          Bfn a := hcf _ _ _ _ hsb
      have hreq := machine.length_pendingRequest_le hsb
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) e)
        ((hSg _).trans (Nat.mul_le_mul_left cg
          (Nat.pow_le_pow_left (Nat.add_le_add_right hreq 1) dg))))
    (fun a i hi => hcf _ _ _ _ ((htraj a).1 i hi))
  have hlenN : ∀ a, (encNat (Nfn a)).length ≤ Bfn a + 2 := fun a => by
    have htwo : ∀ m : ℕ, (Nat.bits (2 ^ m)).length = m + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 ^ (m + 1) = Nat.bit false (2 ^ m) by simp [Nat.bit_val, pow_succ'],
          Nat.bits_append_bit _ false (fun h => absurd h (Nat.two_pow_pos m).ne')]
        simp [ih]
    rw [encNat_apply, htwo]
  have hcomp := (hout.inO.comp hit).mono_le
    (T' := fun a => _ + (Bfn a + 1) ^ do')
    (S' := fun a => ((enc a).length + 1) ^ dn + ((enc a).length + 1) ^ di +
      ((Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg) +
      Bfn a + (Bfn a + 2) + (Bfn a + 1) ^ do')
    (fun a =>
      Nat.add_le_add_left
        (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hcf _ _ _ _ ((htraj a).1 (Nfn a) le_rfl)) 1) do') _)
    (fun a => by
      have h1 := hcf _ _ _ _ ((htraj a).1 (Nfn a) le_rfl)
      have h2 := hlenN a
      have h3 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) do'
      have h4 := Nat.add_le_add_left h2 (((enc a).length + 1) ^ dn + ((enc a).length + 1) ^ di +
        ((Bfn a + 1) ^ e + cg * (cS * ((enc a).length + 1) ^ dS + 1) ^ dg) + Bfn a)
      exact Nat.add_le_add h4 h3)
  refine mem_PSPACE_of_computableInO hcomp ?_ fun a => ?_
  · let F : ℕ → ℕ := fun n =>
      let B := cf * (n + cS * (n + 1) ^ dS + 1 + 1)
      (n + 1) ^ dn + (n + 1) ^ di +
        ((B + 1) ^ e + cg * (cS * (n + 1) ^ dS + 1) ^ dg) +
        B + (B + 2) + (B + 1) ^ do'
    have hF : Cslib.PolynomiallyBounded F := by
      dsimp only [F]; fun_prop
    exact PolyBounded.of_polynomiallyBounded (fun a => (enc a).length) hF
  · simp only [Function.comp_apply, decide_eq_true_eq]
    exact (htraj a).2

/-- Relative to any oracle `A ∈ PSPACE`, `PSPACE^A = PSPACE`. -/
theorem PSPACEWithOracle_eq_PSPACE {α : Type} {A : Set (List Bool)} (enc : α ↪ List Bool)
    (hA : A ∈ PSPACE encBits) : PSPACEWithOracle A enc = PSPACE enc :=
  Set.Subset.antisymm (PSPACEWithOracle_subset_PSPACE enc hA) (PSPACE_subset_PSPACEWithOracle A enc)

/-! ### Part 2: Theorem 2(a) — Oracle `QBF` collapses `P`, `NP`, `∃ℝ`, and `PSPACE` -/

/-- Real-embedded `QBF` oracle `bitsToReals '' (encQBF '' TQBF)`. -/
@[expose] def oracleQBF : Set (List ℝ) :=
  bitsToReals '' (encQBF '' TQBF)

private def decodeStepSpec (T : ℕ) (chunk : List Bool) : StepQuerySpec :=
  let isNonBit := chunk.getD 0 false
  let ans := chunk.getD 1 false
  let count := ((chunk.drop 2).take T).count true
  if isNonBit then .nonBit count
  else .bitQuery (((chunk.drop (2 + T)).take T).take count) ans

private def decodeSched (T : ℕ) (u : List Bool) : List StepQuerySpec :=
  (List.range T).map fun t => decodeStepSpec T ((u.drop (t * (2 * T + 2))).take (2 * T + 2))

private theorem exists_chunk_decodeStepSpec {T : ℕ} {s : StepQuerySpec} (hs : s.SizeBound T) :
    ∃ chunk : List Bool, chunk.length = 2 * T + 2 ∧ decodeStepSpec T chunk = s := by
  cases s with
  | bitQuery b ans =>
    have hbl : b.length ≤ T := hs
    let chunk : List Bool :=
      false :: ans :: (List.replicate b.length true ++ List.replicate (T - b.length) false) ++
      (b ++ List.replicate (T - b.length) false)
    refine ⟨chunk, by simp [chunk]; omega, ?_⟩
    unfold decodeStepSpec
    have h0 : chunk.getD 0 false = false := rfl
    have h1 : chunk.getD 1 false = ans := rfl
    have hdrop2 : (chunk.drop 2).take T =
        List.replicate b.length true ++ List.replicate (T - b.length) false := by
      simp only [chunk, List.cons_append, List.drop_succ_cons, List.drop_zero]
      rw [List.take_left' (by simp; omega)]
    have hcnt : ((chunk.drop 2).take T).count true = b.length := by
      rw [hdrop2, List.count_append, List.count_replicate, List.count_replicate]
      simp
    have hdrop2T : (chunk.drop (2 + T)).take T = b ++ List.replicate (T - b.length) false := by
      have hlenR :
          (List.replicate b.length true ++ List.replicate (T - b.length) false).length = T := by
        simp; omega
      rw [← List.drop_drop]
      simp only [chunk, List.cons_append, List.drop_succ_cons, List.drop_zero]
      rw [List.drop_left' hlenR, List.take_of_length_le (by simp; omega)]
    rw [h0, h1, hcnt, hdrop2T]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.take_left']
    rfl
  | nonBit k =>
    have hk : k < T := hs
    let chunk : List Bool :=
      true :: false :: (List.replicate k true ++ List.replicate (T - k) false) ++
      List.replicate T false
    refine ⟨chunk, by simp [chunk]; omega, ?_⟩
    unfold decodeStepSpec
    have h0 : chunk.getD 0 false = true := rfl
    have hdrop2 : (chunk.drop 2).take T =
        List.replicate k true ++ List.replicate (T - k) false := by
      simp only [chunk, List.cons_append, List.drop_succ_cons, List.drop_zero]
      rw [List.take_left' (by simp; omega)]
    have hcnt : ((chunk.drop 2).take T).count true = k := by
      rw [hdrop2, List.count_append, List.count_replicate, List.count_replicate]
      simp
    rw [h0, hcnt]
    rfl

private theorem exists_word_decodeSched {T : ℕ} {sched : List StepQuerySpec}
    (hlen : sched.length = T) (hbd : ∀ s ∈ sched, s.SizeBound T) :
    ∃ u : List Bool, u.length = T * (2 * T + 2) ∧ decodeSched T u = sched := by
  have hch : ∀ i : Fin T,
      ∃ ch : List Bool, ch.length = 2 * T + 2 ∧ decodeStepSpec T ch = sched[i.val]'(by omega) :=
    fun i => exists_chunk_decodeStepSpec (hbd _ (List.getElem_mem _))
  let chunks : List (List Bool) := List.ofFn fun i : Fin T => (hch i).choose
  let u : List Bool := chunks.flatten
  have hclen : ∀ c ∈ chunks, c.length = 2 * T + 2 := by
    intro c hc
    simp only [chunks, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    exact (hch i).choose_spec.1
  have hulen : u.length = T * (2 * T + 2) := by
    have hsum : (chunks.map List.length).sum = chunks.length * (2 * T + 2) := by
      have : chunks.map List.length = List.replicate chunks.length (2 * T + 2) := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_map, List.getElem_replicate]
        exact hclen _ (List.getElem_mem _)
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [List.length_flatten, hsum]
    simp [chunks]
  refine ⟨u, hulen, ?_⟩
  refine List.ext_getElem (by simp [decodeSched, hlen]) fun t ht₁ ht₂ => ?_
  have htT : t < T := by simpa [decodeSched] using ht₁
  simp only [decodeSched, List.getElem_map, List.getElem_range]
  have hslice :
      (u.drop (t * (2 * T + 2))).take (2 * T + 2) = chunks[t]'(by simp [chunks, htT]) := by
    have htChunks : t < chunks.length := by simp [chunks, htT]
    have hsplit :
        chunks = chunks.take t ++ chunks[t]'htChunks :: chunks.drop (t + 1) := by
      rw [List.cons_getElem_drop_succ, List.take_append_drop]
    have htakeLen : (chunks.take t).flatten.length = t * (2 * T + 2) := by
      have hm : (chunks.take t).map List.length = List.replicate t (2 * T + 2) := by
        refine List.ext_getElem (by simp [chunks]; omega) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
        exact hclen _ (List.getElem_mem _)
      rw [List.length_flatten, hm, List.sum_replicate, smul_eq_mul]
    have hcurLen : (chunks[t]'htChunks).length = 2 * T + 2 :=
      hclen _ (List.getElem_mem _)
    have hfl :
        u = (chunks.take t).flatten ++ (chunks[t]'htChunks ++ (chunks.drop (t + 1)).flatten) := by
      change chunks.flatten = _
      conv_lhs => rw [hsplit]
      rw [List.flatten_append, List.flatten_cons]
    rw [hfl, ← htakeLen, List.drop_left, List.take_left' hcurLen]
  rw [hslice]
  simp only [chunks, List.getElem_ofFn]
  exact (hch ⟨t, htT⟩).choose_spec.2

private theorem pt_decodeStepSpec :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeStepSpec p.1 p.2)
      (encPair encUnary encBits) encStepQuerySpec := by
  let encP := encPair encUnary encBits
  have hT : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hch : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have h0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD 0 false) encP encBool :=
    bitsGetDWithInput hch (.const 0) false
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD 1 false) encP encBool :=
    bitsGetDWithInput hch (.const 1) false
  have hslice1 : ComputableInPolyTime (fun p : ℕ × List Bool => (p.2.drop 2).take p.1)
      encP encBits :=
    bitsTakeWithInput (bitsDropWithInput hch (.const 2)) hT
  have hcnt : ComputableInPolyTime (fun p : ℕ × List Bool => ((p.2.drop 2).take p.1).count true)
      encP encUnary := by
    have h := bitsCountPWithInput (test := fun (_ : ℕ × List Bool) (b : Bool) => b)
      hslice1 (snd encP encBool)
    refine pt_of_eq h fun p => ?_
    simp [List.count_eq_countP]
  have hslice2 : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((p.2.drop (2 + p.1)).take p.1).take (((p.2.drop 2).take p.1).count true))
      encP encBits :=
    bitsTakeWithInput
      (bitsTakeWithInput (bitsDropWithInput hch (unary_add' (.const 2) hT)) hT) hcnt
  have htup : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        if p.2.getD 0 false then
          (true, (([] : List Bool), (false, ((p.2.drop 2).take p.1).count true)))
        else
          (false, (((p.2.drop (2 + p.1)).take p.1).take (((p.2.drop 2).take p.1).count true),
            (p.2.getD 1 false, 0))))
      encP (encPair encBool (encPair encBits (encPair encBool encUnary))) :=
    ComputableInPolyTime.ite' h0
      ((ComputableInPolyTime.const true).prod
        ((ComputableInPolyTime.const ([] : List Bool)).prod
          ((ComputableInPolyTime.const false).prod hcnt)))
      ((ComputableInPolyTime.const false).prod
        (hslice2.prod (h1.prod (ComputableInPolyTime.const 0))))
  refine htup.of_enc_eq fun p => ?_
  unfold decodeStepSpec
  dsimp only
  cases p.2.getD 0 false
  · exact (encStepQuerySpec_bitQuery _ _).symm
  · exact (encStepQuerySpec_nonBit _).symm

private theorem pt_decodeSched :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeSched p.1 p.2)
      (encPair encUnary encBits) (encList encStepQuerySpec) := by
  let encP := encPair encUnary encBits
  let encPT := encPair encP encUnary
  have hT : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hT' : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1) encPT encUnary :=
    hT.comp (fst _ _)
  have hu' : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2) encPT encBits :=
    (snd _ _).comp (fst _ _)
  have ht' : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2) encPT encUnary := .snd _ _
  have hW' : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => 2 * q.1.1 + 2) encPT encUnary :=
    unary_add' (unary_mul' (.const 2) hT') (.const 2)
  have hchunk : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ => (q.1.2.drop (q.2 * (2 * q.1.1 + 2))).take (2 * q.1.1 + 2))
      encPT encBits :=
    bitsTakeWithInput (bitsDropWithInput hu' (unary_mul' ht' hW')) hW'
  exact mapWith (par := id) (list := fun p : ℕ × List Bool => List.range p.1)
    (pt_decodeStepSpec.comp (hT'.prod hchunk)) .id' (unary_range' hT)

/-- **`∃ℝ^QBF ⊆ PSPACE`** (key inclusion of Theorem 2(a)): guesses a polynomial-length bitstring
encoding a `T`-step query schedule `StepQuerySpec`, checks BSS arithmetization solvability in
`QPS0 ∈ PSPACE`, and universally verifies `QBF`-consistency of every step using `PSPACE` closure
under complement and bounded existential quantification. -/
theorem ExistsRWithOracle_oracleQBF_subset_PSPACE :
    ExistsRWithOracle oracleQBF ⊆ PSPACE encBits := by
  rintro L ⟨M, p, hM⟩
  let Tfn : List Bool → ℕ := fun w => p.eval w.length
  have hT_pt : ComputableInPolyTime Tfn encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.length_bits)
  let encWU := encPair encBits encBits
  let B₁ : Set (List Bool × List Bool) :=
    {x | encQPS (arithmetizeBSS M x.1 (Tfn x.1) (decodeSched (Tfn x.1) x.2)) ∈ QPS0}
  have hB₁ : B₁ ∈ PSPACE encWU := by
    have h1 : ComputableInPolyTime
        (fun x : List Bool × List Bool => (Tfn x.1, x.2)) encWU (encPair encUnary encBits) :=
      (hT_pt.comp (fst encBits encBits)).prod (snd encBits encBits)
    have h2 : ComputableInPolyTime
        (fun x : List Bool × List Bool => decodeSched (Tfn x.1) x.2)
        encWU (encList encStepQuerySpec) :=
      pt_decodeSched.comp h1
    have h3 : ComputableInPolyTime
        (fun x : List Bool × List Bool => (x.1, decodeSched (Tfn x.1) x.2))
        encWU (encPair encBits (encList encStepQuerySpec)) :=
      (fst encBits encBits).prod h2
    have h4 := (computableInPolyTime_arithmetizeBSS_sched M p).comp h3
    have hred := encoding_comp h4
    exact PolyTimeReducible.mem_PSPACE ⟨_, hred, fun _ => Iff.rfl⟩ QPS0_mem_PSPACE
  let B₂ : Set (List Bool × List Bool) :=
    {x | ∀ s ∈ decodeSched (Tfn x.1) x.2, s.ConsistentWith (encQBF '' TQBF)}
  have hB₂ : B₂ ∈ PSPACE encWU := by
    let encWUV := encPair encWU encBits
    let chunkAt : (List Bool × List Bool) × List Bool → List Bool := fun q =>
      let T := Tfn q.1.1
      let t := q.2.count true
      (q.1.2.drop (t * (2 * T + 2))).take (2 * T + 2)
    have hT_wuv : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => Tfn q.1.1)
        encWUV encUnary := hT_pt.comp ((fst _ _).comp (fst _ _))
    have ht_wuv : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => q.2.count true) encWUV encUnary := by
      have h := bitsCountPWithInput
        (test := fun (_ : (List Bool × List Bool) × List Bool) (b : Bool) => b)
        (snd encWU encBits) (snd encWUV encBool)
      exact pt_of_eq h fun q => by simp [List.count_eq_countP]
    have hu_wuv : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2)
        encWUV encBits := (snd _ _).comp (fst _ _)
    have hW_wuv : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => 2 * Tfn q.1.1 + 2) encWUV encUnary :=
      unary_add' (unary_mul' (.const 2) hT_wuv) (.const 2)
    have hch_pt : ComputableInPolyTime chunkAt encWUV encBits :=
      bitsTakeWithInput (bitsDropWithInput hu_wuv (unary_mul' ht_wuv hW_wuv)) hW_wuv
    have h0_pt : ComputableInPolyTime (fun q => (chunkAt q).getD 0 false) encWUV encBool :=
      bitsGetDWithInput hch_pt (.const 0) false
    have h1_pt : ComputableInPolyTime (fun q => (chunkAt q).getD 1 false) encWUV encBool :=
      bitsGetDWithInput hch_pt (.const 1) false
    have hqbits_pt : ComputableInPolyTime
        (fun q => (((chunkAt q).drop (2 + Tfn q.1.1)).take (Tfn q.1.1)).take
          ((((chunkAt q).drop 2).take (Tfn q.1.1)).count true)) encWUV encBits := by
      have hcnt : ComputableInPolyTime
          (fun q => (((chunkAt q).drop 2).take (Tfn q.1.1)).count true) encWUV encUnary := by
        have h := bitsCountPWithInput
          (test := fun (_ : (List Bool × List Bool) × List Bool) (b : Bool) => b)
          (bitsTakeWithInput (bitsDropWithInput hch_pt (.const 2)) hT_wuv) (snd encWUV encBool)
        exact pt_of_eq h fun q => by simp [List.count_eq_countP]
      exact bitsTakeWithInput
        (bitsTakeWithInput (bitsDropWithInput hch_pt (unary_add' (.const 2) hT_wuv)) hT_wuv) hcnt
    have hlt_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => decide (q.2.count true < Tfn q.1.1))
        encWUV encBool := by
      have h : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × List Bool =>
            if (Tfn q.1.1 - q.2.count true == 0) then false else true)
          encWUV encBool :=
        ComputableInPolyTime.ite' (unary_beq (unary_sub' hT_wuv ht_wuv) (.const 0))
          (.const false) (.const true)
      refine pt_of_eq h fun q => ?_
      by_cases hlt : q.2.count true < Tfn q.1.1
      · have hne : Tfn q.1.1 - q.2.count true ≠ 0 := by omega
        simp [hlt, hne]
      · have h0 : Tfn q.1.1 - q.2.count true = 0 := by omega
        simp [hlt, h0]
    let qMem : Set ((List Bool × List Bool) × List Bool) :=
      {q | (((chunkAt q).drop (2 + Tfn q.1.1)).take (Tfn q.1.1)).take
        ((((chunkAt q).drop 2).take (Tfn q.1.1)).count true) ∈ encQBF '' TQBF}
    have hqMem : qMem ∈ PSPACE encWUV :=
      PolyTimeReducible.mem_PSPACE ⟨_, hqbits_pt, fun _ => Iff.rfl⟩ image_TQBF_pspaceComplete.1
    let P_lt : Set ((List Bool × List Bool) × List Bool) := {q | q.2.count true < Tfn q.1.1}
    let P_bit : Set ((List Bool × List Bool) × List Bool) := {q | (chunkAt q).getD 0 false = false}
    let P_ansT : Set ((List Bool × List Bool) × List Bool) := {q | (chunkAt q).getD 1 false = true}
    have hP_lt : P_lt ∈ PSPACE encWUV :=
      P_subset_PSPACE ⟨_, hlt_pt, fun _ => by simp [P_lt]⟩
    have hP_bit : P_bit ∈ PSPACE encWUV :=
      P_subset_PSPACE ⟨_, ComputableInPolyTime.bool_not.comp h0_pt, fun _ => by simp [P_bit]⟩
    have hP_ansT : P_ansT ∈ PSPACE encWUV :=
      P_subset_PSPACE ⟨_, h1_pt, fun _ => by simp [P_ansT]⟩
    let Bad : Set ((List Bool × List Bool) × List Bool) :=
      P_lt ∩ P_bit ∩ ((P_ansT ∩ qMemᶜ) ∪ (P_ansTᶜ ∩ qMem))
    have hBad : Bad ∈ PSPACE encWUV :=
      inter_mem_PSPACE (inter_mem_PSPACE hP_lt hP_bit)
        (union_mem_PSPACE (inter_mem_PSPACE hP_ansT (compl_mem_PSPACE hqMem))
          (inter_mem_PSPACE (compl_mem_PSPACE hP_ansT) hqMem))
    have hExBad : {x : List Bool × List Bool | ∃ v : List Bool, v.length = Tfn x.1 ∧ (x, v) ∈ Bad}
        ∈ PSPACE encWU :=
      setOf_exists_mem_PSPACE hBad (hT_pt.comp (fst encBits encBits))
    have hB2_eq : B₂ =
        {x : List Bool × List Bool | ∃ v : List Bool, v.length = Tfn x.1 ∧ (x, v) ∈ Bad}ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B₂, decodeSched, List.mem_map,
        List.mem_range]
      constructor
      · rintro hall ⟨v, _, hbad⟩
        obtain ⟨⟨hlt, hbit⟩, hmis⟩ := hbad
        have hcon := hall _ ⟨v.count true, hlt, rfl⟩
        unfold decodeStepSpec at hcon
        change StepQuerySpec.ConsistentWith (encQBF '' TQBF)
          (if (chunkAt (x, v)).getD 0 false then _ else _) at hcon
        rw [hbit] at hcon
        simp only [Bool.false_eq_true, ↓reduceIte, StepQuerySpec.consistentWith_bitQuery] at hcon
        rcases hmis with ⟨hans, hnot⟩ | ⟨hnans, hmem⟩
        · exact hnot (hcon.mp hans)
        · exact hnans (hcon.mpr hmem)
      · rintro hno s ⟨t, ht, rfl⟩
        unfold decodeStepSpec
        cases h0 : ((x.2.drop (t * (2 * Tfn x.1 + 2))).take (2 * Tfn x.1 + 2)).getD 0 false
        · simp only [Bool.false_eq_true, ↓reduceIte, StepQuerySpec.consistentWith_bitQuery]
          let v : List Bool := List.replicate t true ++ List.replicate (Tfn x.1 - t) false
          have hvlen : v.length = Tfn x.1 := by simp [v]; omega
          have hvcnt : v.count true = t := by
            simp [v, List.count_append, List.count_replicate]
          have hchEq :
              chunkAt (x, v) = (x.2.drop (t * (2 * Tfn x.1 + 2))).take (2 * Tfn x.1 + 2) := by
            simp [chunkAt, hvcnt]
          have hnotBad : (x, v) ∉ Bad := fun hb => hno ⟨v, hvlen, hb⟩
          constructor
          · intro hans
            by_contra hnm
            apply hnotBad
            refine ⟨⟨by dsimp only [P_lt, Set.mem_ofPred_eq]; rw [hvcnt]; exact ht,
              by dsimp only [P_bit, Set.mem_ofPred_eq]; rw [hchEq]; exact h0⟩, Or.inl ⟨?_, ?_⟩⟩
            · simp only [P_ansT, Set.mem_ofPred_eq, hchEq]; exact hans
            · simp only [Set.mem_compl_iff, qMem, Set.mem_ofPred_eq, hchEq]; exact hnm
          · intro hm
            by_contra hna
            apply hnotBad
            refine ⟨⟨by dsimp only [P_lt, Set.mem_ofPred_eq]; rw [hvcnt]; exact ht,
              by dsimp only [P_bit, Set.mem_ofPred_eq]; rw [hchEq]; exact h0⟩, Or.inr ⟨?_, ?_⟩⟩
            · simp only [Set.mem_compl_iff, P_ansT, Set.mem_ofPred_eq, hchEq]; exact hna
            · simp only [qMem, Set.mem_ofPred_eq, hchEq]; exact hm
        · simp
    rw [hB2_eq]
    exact compl_mem_PSPACE hExBad
  have hLenU :
      ComputableInPolyTime (fun w : List Bool => Tfn w * (2 * Tfn w + 2)) encBits encUnary :=
    unary_mul' hT_pt (unary_add' (unary_mul' (.const 2) hT_pt) (.const 2))
  have hAll := setOf_exists_mem_PSPACE (inter_mem_PSPACE hB₁ hB₂) hLenU
  have hEqL : L = {w : List Bool | ∃ u : List Bool, u.length = Tfn w * (2 * Tfn w + 2) ∧
      (w, u) ∈ B₁ ∩ B₂} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, B₁, B₂, encQPS_mem_QPS0_iff,
      isSolvable_arithmetizeBSS_iff, hM w]
    constructor
    · rintro ⟨z, hz⟩
      rw [oracleQBF, exists_sched_acceptsWithSched_iff_acceptsIn] at hz
      obtain ⟨sched, hlen, hconbd, hacc⟩ := hz
      obtain ⟨u, hulen, hdec⟩ := exists_word_decodeSched hlen (fun s hs => (hconbd s hs).2)
      refine ⟨u, hulen, ⟨z, ?_⟩, ?_⟩
      · rwa [hdec]
      · rw [hdec]; exact fun s hs => (hconbd s hs).1
    · rintro ⟨u, _, ⟨z, hmat, hacc⟩, hcon⟩
      refine ⟨z, ?_⟩
      have hcon' : ∀ t < Tfn w,
          ((decodeSched (Tfn w) u).getD t (.nonBit 0)).ConsistentWith (encQBF '' TQBF) := by
        intro t ht
        have hlt : t < (decodeSched (Tfn w) u).length := by simp [decodeSched, ht]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hcon _ (List.getElem_mem hlt)
      rw [BSSMachine.acceptsIn_iff, oracleQBF,
        ← BSSMachine.runWithSched_eq_run_of_consistent hcon' hmat (Tfn w) le_rfl]
      exact hacc
  rw [hEqL]
  exact hAll

/-- **`PSPACE ⊆ ∃ℝ^QBF`** via `QBF`'s `PSPACE`-completeness and
`polyTime_oracleQuery_mem_ExistsRWithOracle`. -/
theorem PSPACE_subset_ExistsRWithOracle_oracleQBF :
    PSPACE encBits ⊆ ExistsRWithOracle oracleQBF := by
  intro L hL
  obtain ⟨f, hf, hred⟩ := image_TQBF_pspaceComplete.2 encBits L hL
  have hmem := polyTime_oracleQuery_mem_ExistsRWithOracle hf oracleQBF
  convert hmem using 1
  ext w
  simp only [Set.mem_ofPred_eq, oracleQBF, Set.mem_image, bitsToReals_injective.eq_iff,
    exists_eq_right]
  exact hred w

/-- **`∃ℝ^QBF = PSPACE`**. -/
theorem ExistsRWithOracle_oracleQBF_eq_PSPACE :
    ExistsRWithOracle oracleQBF = PSPACE encBits :=
  Set.Subset.antisymm ExistsRWithOracle_oracleQBF_subset_PSPACE
    PSPACE_subset_ExistsRWithOracle_oracleQBF

/-- **Theorem 2(a)**: Relative to the `PSPACE`-complete oracle `QBF` (`encQBF '' TQBF` on Turing
machines and `oracleQBF = bitsToReals '' (encQBF '' TQBF)` on `∃ℝ^A`),
`P^QBF = NP^QBF = ∃ℝ^QBF = PSPACE^QBF = PSPACE`. -/
theorem theorem2a :
    PWithOracle (encQBF '' TQBF) encBits = NPWithOracle (encQBF '' TQBF) encBits ∧
    NPWithOracle (encQBF '' TQBF) encBits = ExistsRWithOracle oracleQBF ∧
    ExistsRWithOracle oracleQBF = PSPACEWithOracle (encQBF '' TQBF) encBits ∧
    PSPACEWithOracle (encQBF '' TQBF) encBits = PSPACE encBits := by
  have hP := PWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits
  have hNP := NPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits
  have hER := ExistsRWithOracle_oracleQBF_eq_PSPACE
  have hPS := PSPACEWithOracle_eq_PSPACE encBits image_TQBF_pspaceComplete.1
  exact ⟨hP.trans hNP.symm, hNP.trans hER.symm, hER.trans hPS.symm, hPS⟩


end Papers.arxiv_2502_00680
