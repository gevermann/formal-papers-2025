module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Egidy, Christian Glaßer, and Fynn
   Godau, "The Complexity of Computing Second Solutions", lipics-mfcs-2025-43, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.TFNP.SelfReducibility
public import Papers.lipics_mfcs_2025_43.OnePaddable

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Intermediate Construction `α`, Prime-Divisor Example, and Domain Splitting

This module formalizes Subsections 4.1–4.2 (`α(A, B)` and splitting `ran(p)`) of Fabian Egidy,
Christian Glaßer, and Fynn Godau, *"The Complexity of Computing Second Solutions"* (MFCS 2025,
DOI `10.4230/LIPIcs.MFCS.2025.43`):

* **Poly-time oracle closure & helpers**: `TuringSearchReducible.mem_FPSearch_of_mem_FPSearch`,
  `OneTuringSearchReducible.mem_FPSearch_of_mem_FPSearch`, and `decodeFirstSol` for parsing valid
  first-solution instances `⟨x, y⟩`.
* **Definition 4.4**: Splitting `ran(p)` into `ran(p₀) ∪ ran(p₁) ∪ {p([])}`.
* **Definition 4.1 & Lemma 4.2**: The intermediate construction `α(A, B)` (`alphaRel`) and its
  domain, many-one domain equivalence (guarded by nonemptiness and non-universality of `dom B`),
  and metric equivalence properties.
* **Example 4.3**: A `TFNP` bitstring formulation `totalDivisorSearch` of prime factorization for
  which `α(Pr, ∅)` is solvable in polynomial time.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing.MultiTapeTM

section PolyTimeHelpers

theorem computableInPolyTime_isLengthOne :
    ComputableInPolyTime (fun ys : List (List Bool) => decide (ys.length = 1))
      (encList encBits) encBool :=
  (ComputableInPolyTime.length_list encBits).decide_eq' (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_listHeadD :
    ComputableInPolyTime (fun ys : List (List Bool) => ys.headD [])
      (encList encBits) encBits :=
  ComputableInPolyTime.headD []

theorem computableInPolyTime_flipHead :
    ComputableInPolyTime (fun y : List Bool => (!(y.headD false)) :: y.tail) encBits encBits :=
  ComputableInPolyTime.bitsCons
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.headD false))
    ComputableInPolyTime.bitsTail

/-- Decode an instance `u` of `C_[1]` and verify via `VC` that `y ∈ C(x)`, returning
`some (x, y)` on valid instances and `none` otherwise. -/
@[expose] def decodeFirstSol (VC : List Bool × List Bool → Bool) (u : List Bool) :
    Option (List Bool × List Bool) :=
  (tupleDecode u).elim none fun pxy =>
    if pxy.2.length = 1 then
      let y := pxy.2.headD []
      if VC (pxy.1, y) then some (pxy.1, y) else none
    else none

theorem computableInPolyTime_decodeFirstSol {VC : List Bool × List Bool → Bool}
    (hVC : ComputableInPolyTime VC (encPair encBits encBits) encBool) :
    ComputableInPolyTime (decodeFirstSol VC) encBits (encOption (encPair encBits encBits)) := by
  refine computableInPolyTime_tupleDecode.optionElimWithInput (ComputableInPolyTime.const none) ?_
  have hpxy := ComputableInPolyTime.snd encBits (encPair encBits (encList encBits))
  have hx := (ComputableInPolyTime.fst encBits (encList encBits)).comp hpxy
  have hy := computableInPolyTime_listHeadD.comp
    ((ComputableInPolyTime.snd encBits (encList encBits)).comp hpxy)
  have hlen1 := computableInPolyTime_isLengthOne.comp
    ((ComputableInPolyTime.snd encBits (encList encBits)).comp hpxy)
  have hvc := hVC.comp (hx.prod hy)
  have hsome := (ComputableInPolyTime.optionSome (encPair encBits encBits)).comp (hx.prod hy)
  exact ComputableInPolyTime.ite_decide hlen1
    (hvc.ite' hsome (ComputableInPolyTime.const none))
    (ComputableInPolyTime.const none)

theorem decodeFirstSol_eq_some_iff {C : SearchRel} {VC : List Bool × List Bool → Bool}
    (hRVC : ∀ x y, C x y ↔ VC (x, y) = true) {u x y : List Bool} :
    decodeFirstSol VC u = some (x, y) ↔ u = tupleEncode x [y] ∧ C x y := by
  dsimp only [decodeFirstSol]
  cases hd : tupleDecode u with
  | none =>
    have hnone := (tupleDecode_eq_none_iff u).mp hd
    simp only [Option.elim_none, reduceCtorEq, false_iff]
    rintro ⟨hu, _⟩
    exact hnone ⟨x, [y], hu.symm⟩
  | some pxy =>
    have hu : tupleEncode pxy.1 pxy.2 = u := (tupleDecode_eq_some_iff u pxy).mp hd
    simp only [Option.elim_some]
    by_cases hlen : pxy.2.length = 1
    · have hy_eq : pxy.2 = [pxy.2.headD []] := by
        cases hys : pxy.2 with
        | nil => simp [hys] at hlen
        | cons a t =>
          cases t with
          | nil => simp
          | cons _ _ => simp [hys] at hlen
      by_cases hvc : VC (pxy.1, pxy.2.headD []) = true
      · simp only [hlen, ↓reduceIte, hvc, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨hu.symm.trans (congrArg _ hy_eq), (hRVC _ _).mpr hvc⟩
        · rintro ⟨hu', hC⟩
          have heq := @tupleEncode_injective pxy (x, [y]) (hu.trans hu')
          rcases Prod.mk.inj heq with ⟨hx', hys'⟩
          have hy' : pxy.2.headD [] = y := by rw [hys']; simp
          exact ⟨hx', hy'⟩
      · have hvc' : VC (pxy.1, pxy.2.headD []) = false := Bool.eq_false_iff.mpr hvc
        simp only [hlen, ↓reduceIte, hvc', Bool.false_eq_true, reduceCtorEq, false_iff]
        rintro ⟨hu', hC⟩
        have heq := @tupleEncode_injective pxy (x, [y]) (hu.trans hu')
        rcases Prod.mk.inj heq with ⟨hx', hys'⟩
        have hy' : pxy.2.headD [] = y := by rw [hys']; simp
        rw [← hx', ← hy'] at hC
        exact hvc ((hRVC _ _).mp hC)
    · simp only [hlen, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨hu', _⟩
      have heq := @tupleEncode_injective pxy (x, [y]) (hu.trans hu')
      have hys' := (Prod.mk.inj heq).2
      exact hlen (by rw [hys']; rfl)

theorem decodeFirstSol_eq_none_notMem {C : SearchRel} {VC : List Bool × List Bool → Bool}
    (hRVC : ∀ x y, C x y ↔ VC (x, y) = true) {u : List Bool}
    (hnone : decodeFirstSol VC u = none) :
    ∀ w, ¬ additionalSolution 1 C u w := by
  rintro w ⟨x, ys, hu, hlen, _, _, hall, _⟩
  have hy_eq : ys = [ys.headD []] := by
    cases hys : ys with
    | nil => simp [hys] at hlen
    | cons a t =>
      cases t with
      | nil => simp
      | cons _ _ => simp [hys] at hlen
  have hxy : C x (ys.headD []) := hall (ys.headD []) (by rw [hy_eq]; simp)
  have hsome : decodeFirstSol VC u = some (x, ys.headD []) :=
    (decodeFirstSol_eq_some_iff hRVC).mpr ⟨hu.trans (congrArg _ hy_eq), hxy⟩
  rw [hsome] at hnone
  cases hnone

theorem additionalSolution_one_iff_of_decodeFirstSol {C : SearchRel}
    {VC : List Bool × List Bool → Bool} (hRVC : ∀ x y, C x y ↔ VC (x, y) = true)
    {u x y : List Bool} (hsome : decodeFirstSol VC u = some (x, y)) (w : List Bool) :
    additionalSolution 1 C u w ↔ w ≠ y ∧ C x w := by
  obtain ⟨hu, hCxy⟩ := (decodeFirstSol_eq_some_iff hRVC).mp hsome
  constructor
  · rintro ⟨x', ys', hu', _, _, hnot, _, hnext⟩
    rcases Prod.mk.inj (tupleEncode_injective (hu.symm.trans hu')) with ⟨hx', hys'⟩
    subst hx' hys'
    exact ⟨fun heq => hnot (by simp [heq]), hnext⟩
  · rintro ⟨hne, hnext⟩
    exact ⟨x, [y], hu, rfl, List.nodup_singleton _, by simp [hne], by simp [hCxy], hnext⟩

private def receiveWord {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : Turing.MultiTapePTM k Bool Control Operation)
    (p : Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool) :
    Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation :=
  match machine.pendingQuery p.1 with
  | some (op, next) => p.1.receive op next p.2
  | none => p.1

private theorem answerStep_word {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : Turing.MultiTapePTM k Bool Control Operation)
    (g : List Bool → List Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation) :
    machine.answerStep (fun q => g q.2) cfg =
      if (machine.pendingQuery cfg).isSome then
        receiveWord machine (cfg, g (machine.pendingRequest cfg))
      else machine.localStep cfg := by
  unfold Turing.MultiTapePTM.answerStep receiveWord Turing.MultiTapePTM.pendingRequest
    Turing.MultiTapePTM.localStep Turing.MultiTapePTM.pendingQuery
  cases cfg.tapes.state with
  | none => rfl
  | some control =>
    simp only [Option.map_some]
    cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
      false <;> rfl

private theorem receiveWord_pt {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    [Finite Control] [Fintype Operation]
    (machine : Turing.MultiTapePTM k Bool Control Operation) :
    ComputableInPolyTime (receiveWord machine)
      (encPair encFiniteConfig encBits) encFiniteConfig := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation × List Bool =>
      machine.pendingQuery p.1)
    (branch := fun q p => match q with
      | some (op, next) => p.1.receive op next p.2
      | none => p.1)
    (machine.pendingQuery_pt.comp (ComputableInPolyTime.fst encFiniteConfig encBits)) ?_
  rintro (_ | ⟨op, next⟩)
  · exact ComputableInPolyTime.fst _ _
  · exact ComputableInPolyTime.finiteConfig_receive
      (ComputableInPolyTime.fst encFiniteConfig encBits)
      (ComputableInPolyTime.snd encFiniteConfig encBits) op next

private theorem spaceBound_answerStep_word {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : Turing.MultiTapePTM k Bool Control Operation)
    (g : List Bool → List Bool) {inputSize steps answerSize : ℕ}
    {cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation}
    (h : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps answerSize cfg)
    (hg : ∀ req, req.length ≤ steps → (g req).length ≤ answerSize) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) answerSize
      (machine.answerStep (fun q => g q.2) cfg) := by
  unfold Turing.MultiTapePTM.answerStep
  split
  · exact h.mono le_rfl (Nat.le_succ _) le_rfl
  · split
    · exact h.step _ _ _
    · exact h.receive _ _ _ (hg _ (h.query _))

private theorem spaceBound_iterate_answerStep_word {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : Turing.MultiTapePTM k Bool Control Operation)
    (g : List Bool → List Bool) (input : List Bool) {cap answerSize : ℕ}
    (hg : ∀ req, req.length ≤ cap → (g req).length ≤ answerSize) :
    ∀ i, i ≤ cap → Turing.MultiTapeMachine.FiniteConfig.SpaceBound input.length i answerSize
      ((machine.answerStep fun q => g q.2)^[i]
        (Turing.MultiTapeMachine.FiniteConfig.init machine.initial input))
  | 0, _ => Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _
  | i + 1, hi => by
    rw [Function.iterate_succ_apply']
    exact spaceBound_answerStep_word machine g
      (spaceBound_iterate_answerStep_word machine g input hg i (Nat.le_of_succ_le hi))
      fun req hreq => hg req (hreq.trans (Nat.le_of_succ_le hi))

private theorem computableInPolyTime_word_run {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] [Finite Control] [Finite Operation]
    (machine : Turing.MultiTapePTM k Bool Control Operation)
    {g : List Bool → List Bool} (hg : ComputableInPolyTime g encBits encBits) (c d : ℕ) :
    ComputableInPolyTime (fun x => OracleComp.interpret (m := Id) (fun q => g q.2)
      (machine.run (pure false) (fun op word => OracleComp.query (op, word))
        (c * (x.length + 1) ^ d) x)) encBits encBits := by
  classical
  let _ := Fintype.ofFinite Operation
  obtain ⟨cf, hcf⟩ :=
    Turing.MultiTapeTM.length_encFiniteConfig_le (k := k) (State := Control)
      (Oracle := Operation)
  obtain ⟨pg, hpg⟩ := hg.polyBounded_length.exists_polynomial
  have hpg_mono : ∀ w cap, w.length ≤ cap → (g w).length ≤ pg.eval cap := fun w cap hw => by
    have h1 := hpg w
    simp only [encBits_apply] at h1
    exact h1.trans (Polynomial.eval_mono pg hw)
  have hstep : ComputableInPolyTime (machine.answerStep fun q => g q.2)
      encFiniteConfig encFiniteConfig :=
    (ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt)
      ((receiveWord_pt machine).comp
        (ComputableInPolyTime.id'.prod (hg.comp machine.pendingRequest_pt)))
      machine.localStep_pt).of_enc_eq fun cfg => answerStep_word machine g cfg ▸ rfl
  have hcount : ComputableInPolyTime (fun x : List Bool => c * (x.length + 1) ^ d)
      encBits encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encBits)).of_enc_eq fun _ => by simp
  let boundPoly : Polynomial ℕ :=
    Polynomial.C cf *
      (Polynomial.X + Polynomial.C c * (Polynomial.X + 1) ^ d +
        pg.comp (Polynomial.C c * (Polynomial.X + 1) ^ d) + 1)
  have hB : PolyBounded (fun x : List Bool => (encBits x).length)
      (fun x : List Bool => boundPoly.eval x.length) := by
    simpa only [encBits_apply] using
      PolyBounded.of_polynomiallyBounded (fun x : List Bool => x.length)
        (Cslib.PolynomiallyBounded.polynomial_eval boundPoly)
  have hit := ComputableInPolyTime.iterate hcount
    (ComputableInPolyTime.finiteConfig_init (word := id) ComputableInPolyTime.id'
      machine.initial)
    hstep hB fun x i hi => by
      have hsp := spaceBound_iterate_answerStep_word machine g x
        (fun req hreq => hpg_mono req _ hreq) i hi
      have heval : (pg.comp (Polynomial.C c * (Polynomial.X + 1) ^ d)).eval x.length =
          pg.eval (c * (x.length + 1) ^ d) := by
        simp [Polynomial.eval_comp]
      have hle : x.length + i + pg.eval (c * (x.length + 1) ^ d) + 1 ≤
          x.length + c * (x.length + 1) ^ d +
            (pg.comp (Polynomial.C c * (Polynomial.X + 1) ^ d)).eval x.length + 1 := by
        omega
      have hbd := (hcf _ _ _ _ hsp).trans (Nat.mul_le_mul_left cf hle)
      simpa [boundPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using hbd
  have hout : ComputableInPolyTime
      (fun cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Operation => cfg.tapes.output)
      encFiniteConfig encBits := by fun_prop
  exact (hout.comp hit).of_enc_eq fun x => congrArg encBits
    (machine.interpret_run_pure_false (fun q => g q.2) (c * (x.length + 1) ^ d) x)

/-- Any problem in `FNP` Turing-reducible (`≤_T^p`) to an `FPSearch` problem is itself in
`FPSearch`. -/
theorem TuringSearchReducible.mem_FPSearch_of_mem_FPSearch {f g : SearchRel}
    (hf : f ∈ FNPClass) (hg : g ∈ FPSearch encBits) (hred : TuringSearchReducible f g) :
    f ∈ FPSearch encBits := by
  obtain ⟨prog, hppt, hspec⟩ := hred
  obtain ⟨_, g', hg'_pt, hg'_sol⟩ := mem_FPSearch.mp hg
  have hsolve : IsRefinement f (evalSearchOracle prog g') := hspec g' hg'_sol
  refine mem_FPSearch.mpr ⟨hf, evalSearchOracle prog g', ?_, hsolve⟩
  obtain ⟨k, Control, hfin, machine, c, d, hrun⟩ :=
    Probability.IsOraclePPTOn.exists_run_pure_false hppt
  have hg_word : ComputableInPolyTime (fun w => encOption encBits (g' w)) encBits encBits :=
    ComputableInPolyTime.of_eq (fun _ => rfl) |>.comp hg'_pt
  have hcomp := computableInPolyTime_word_run machine hg_word c d
  have hdec : ComputableInPolyTime (Decoder.option Decoder.bits).decode
      encBits (encOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  refine (hdec.comp hcomp).of_enc_eq fun x => congrArg (encOption encBits) ?_
  have hr := hrun x (searchOracleHandler g')
  simp only [encBits_apply] at hr
  change OracleComp.interpret (m := Id) (fun q => encOption encBits (g' q.2))
      (machine.run (pure false) (fun op word => OracleComp.query (op, word))
        (c * (x.length + 1) ^ d) x) =
    encOption encBits (evalSearchOracle prog g' x) at hr
  change evalSearchOracle prog g' x =
    (Decoder.option Decoder.bits).decode
      (OracleComp.interpret (m := Id) (fun q => encOption encBits (g' q.2))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * (x.length + 1) ^ d) x))
  rw [hr, (Decoder.option Decoder.bits).decode_enc]

/-- Any problem in `FNP` `1-T`-reducible to an `FPSearch` problem is itself in `FPSearch`. -/
theorem OneTuringSearchReducible.mem_FPSearch_of_mem_FPSearch {f g : SearchRel}
    (hf : f ∈ FNPClass) (hg : g ∈ FPSearch encBits) (hred : OneTuringSearchReducible f g) :
    f ∈ FPSearch encBits :=
  hred.turingSearchReducible.mem_FPSearch_of_mem_FPSearch hf hg

end PolyTimeHelpers

/-! ### Definition 4.4: Splitting `ran(p)` into `ran(p₀) ∪ ran(p₁) ∪ {p([])}` -/

section SplitPadding

/-- Zero-prefixed branch `p₀(x) := p(false :: x)` (Definition 4.4). -/
@[expose] def padZero (p : List Bool → List Bool) (x : List Bool) : List Bool :=
  p (false :: x)

/-- One-prefixed branch `p₁(x) := p(true :: x)` (Definition 4.4). -/
@[expose] def padOne (p : List Bool → List Bool) (x : List Bool) : List Bool :=
  p (true :: x)

/-- Partial inverse helper for `padZero p` induced by a partial inverse `inv` of `p`. -/
@[expose] def invZero (inv : List Bool → Option (List Bool)) (x : List Bool) :
    Option (List Bool) :=
  (inv x).elim none fun z => if z.head? = some false then some z.tail else none

/-- Partial inverse helper for `padOne p` induced by a partial inverse `inv` of `p`. -/
@[expose] def invOne (inv : List Bool → Option (List Bool)) (x : List Bool) :
    Option (List Bool) :=
  (inv x).elim none fun z => if z.head? = some true then some z.tail else none

theorem computableInPolyTime_invZero {inv : List Bool → Option (List Bool)}
    (hinv : ComputableInPolyTime inv encBits (encOption encBits)) :
    ComputableInPolyTime (invZero inv) encBits (encOption encBits) := by
  refine hinv.optionElimWithInput (ComputableInPolyTime.const none) ?_
  have hhead := computableInPolyTime_bitsHead?.comp
    (ComputableInPolyTime.snd encBits encBits)
  have hcond := hhead.decide_eq' (ComputableInPolyTime.const (some false))
  exact ComputableInPolyTime.ite_decide hcond
    ((ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.snd encBits encBits)))
    (ComputableInPolyTime.const none)

theorem computableInPolyTime_invOne {inv : List Bool → Option (List Bool)}
    (hinv : ComputableInPolyTime inv encBits (encOption encBits)) :
    ComputableInPolyTime (invOne inv) encBits (encOption encBits) := by
  refine hinv.optionElimWithInput (ComputableInPolyTime.const none) ?_
  have hhead := computableInPolyTime_bitsHead?.comp
    (ComputableInPolyTime.snd encBits encBits)
  have hcond := hhead.decide_eq' (ComputableInPolyTime.const (some true))
  exact ComputableInPolyTime.ite_decide hcond
    ((ComputableInPolyTime.optionSome encBits).comp
      (ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.snd encBits encBits)))
    (ComputableInPolyTime.const none)

theorem invZero_isTotalPartialInverse {p : List Bool → List Bool}
    {inv : List Bool → Option (List Bool)} (hinv : IsTotalPartialInverse p inv) :
    IsTotalPartialInverse (padZero p) (invZero inv) := by
  intro x z
  simp only [invZero, padZero]
  cases hd : inv x with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff]
    intro hp
    have := (hinv x (false :: z)).mpr hp
    rw [hd] at this
    cases this
  | some w =>
    have hw : p w = x := (hinv x w).mp hd
    cases w with
    | nil =>
      simp only [Option.elim_some, List.head?_nil, reduceCtorEq, ↓reduceIte, false_iff]
      intro hp
      have hinj := hinv.injective (hw.trans hp.symm)
      cases hinj
    | cons b t =>
      cases b with
      | false =>
        simp only [Option.elim_some, List.head?_cons, ↓reduceIte, List.tail_cons,
          Option.some.injEq]
        constructor
        · rintro rfl; exact hw
        · intro hp
          have hinj := hinv.injective (hw.trans hp.symm)
          exact (List.cons.inj hinj).2
      | true =>
        simp only [Option.elim_some, List.head?_cons, Option.some.injEq, Bool.true_eq_false,
          ↓reduceIte, reduceCtorEq, false_iff]
        intro hp
        have hinj := hinv.injective (hw.trans hp.symm)
        cases hinj

theorem invOne_isTotalPartialInverse {p : List Bool → List Bool}
    {inv : List Bool → Option (List Bool)} (hinv : IsTotalPartialInverse p inv) :
    IsTotalPartialInverse (padOne p) (invOne inv) := by
  intro x z
  simp only [invOne, padOne]
  cases hd : inv x with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff]
    intro hp
    have := (hinv x (true :: z)).mpr hp
    rw [hd] at this
    cases this
  | some w =>
    have hw : p w = x := (hinv x w).mp hd
    cases w with
    | nil =>
      simp only [Option.elim_some, List.head?_nil, reduceCtorEq, ↓reduceIte, false_iff]
      intro hp
      have hinj := hinv.injective (hw.trans hp.symm)
      cases hinj
    | cons b t =>
      cases b with
      | false =>
        simp only [Option.elim_some, List.head?_cons, Option.some.injEq, Bool.false_eq_true,
          ↓reduceIte, reduceCtorEq, false_iff]
        intro hp
        have hinj := hinv.injective (hw.trans hp.symm)
        cases hinj
      | true =>
        simp only [Option.elim_some, List.head?_cons, ↓reduceIte, List.tail_cons,
          Option.some.injEq]
        constructor
        · rintro rfl; exact hw
        · intro hp
          have hinj := hinv.injective (hw.trans hp.symm)
          exact (List.cons.inj hinj).2

theorem polyTimeInvertible_padZero {p : List Bool → List Bool} (hp : PolyTimeInvertible p) :
    PolyTimeInvertible (padZero p) := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  exact ⟨hinj.comp (List.cons_injective),
    hp_pt.comp (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
      ComputableInPolyTime.id'),
    invZero inv, computableInPolyTime_invZero hinv_pt, invZero_isTotalPartialInverse hinv⟩

theorem polyTimeInvertible_padOne {p : List Bool → List Bool} (hp : PolyTimeInvertible p) :
    PolyTimeInvertible (padOne p) := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  exact ⟨hinj.comp (List.cons_injective),
    hp_pt.comp (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
      ComputableInPolyTime.id'),
    invOne inv, computableInPolyTime_invOne hinv_pt, invOne_isTotalPartialInverse hinv⟩

theorem padZero_ne_padOne {p : List Bool → List Bool} (hinj : Function.Injective p)
    (a b : List Bool) : padZero p a ≠ padOne p b :=
  fun h => by cases hinj h

theorem padZero_ne_nil {p : List Bool → List Bool} (hinj : Function.Injective p)
    (a : List Bool) : padZero p a ≠ p [] :=
  fun h => by cases hinj h

theorem padOne_ne_nil {p : List Bool → List Bool} (hinj : Function.Injective p)
    (a : List Bool) : padOne p a ≠ p [] :=
  fun h => by cases hinj h

theorem range_padZero_union_padOne_union_singleton_nil (p : List Bool → List Bool) :
    Set.range (padZero p) ∪ Set.range (padOne p) ∪ {p []} = Set.range p := by
  ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, padZero, padOne]
  constructor
  · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl)
    · exact ⟨false :: a, rfl⟩
    · exact ⟨true :: a, rfl⟩
    · exact ⟨[], rfl⟩
  · rintro ⟨z, rfl⟩
    cases z with
    | nil => exact Or.inr rfl
    | cons b t =>
      cases b with
      | false => exact Or.inl (Or.inl ⟨t, rfl⟩)
      | true => exact Or.inl (Or.inr ⟨t, rfl⟩)

end SplitPadding

/-! ### Definition 4.1, Lemma 4.2, and Example 4.3: Construction `α(A, B)` -/

section AlphaConstruction

/-- Intermediate search problem `α(A, B)` (Definition 4.1) using prefix bit `0` (`false`) and
`1` (`true`). -/
@[expose] def alphaRel (p : List Bool → List Bool) (A B : SearchRel) : SearchRel :=
  fun x y =>
    (x ∉ Set.range p ∧ ∃ b : Bool, ∃ t, y = b :: t ∧ A x t) ∨
    (x ∈ Set.range p ∧ (y = [false] ∨ ∃ z t, p z = x ∧ y = true :: t ∧ B z t))

theorem alphaRel_of_notMem_range {p : List Bool → List Bool} {A B : SearchRel}
    {x y : List Bool} (hx : x ∉ Set.range p) :
    alphaRel p A B x y ↔ ∃ b : Bool, ∃ t, y = b :: t ∧ A x t := by
  simp [alphaRel, hx]

theorem alphaRel_of_eq {p : List Bool → List Bool} (hinj : Function.Injective p)
    {A B : SearchRel} {x y z : List Bool} (hz : p z = x) :
    alphaRel p A B x y ↔ y = [false] ∨ ∃ t, y = true :: t ∧ B z t := by
  have hx : x ∈ Set.range p := ⟨z, hz⟩
  simp only [alphaRel, hx, not_true_eq_false, false_and, true_and, false_or]
  constructor
  · rintro (rfl | ⟨z', t, hz', rfl, hBz⟩)
    · exact Or.inl rfl
    · obtain rfl := hinj (hz.trans hz'.symm)
      exact Or.inr ⟨t, rfl, hBz⟩
  · rintro (rfl | ⟨t, rfl, hBz⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, t, hz, rfl, hBz⟩

/-- `α(A, B) ∈ FNP` whenever `A, B ∈ FNP` and `p` is polynomial-time invertible. -/
theorem alphaRel_mem_FNP {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p) :
    alphaRel p A B ∈ FNPClass := by
  obtain ⟨⟨pA, hpA⟩, VA, hVA, hRVA⟩ := mem_FNP.mp hA
  obtain ⟨⟨pB, hpB⟩, VB, hVB, hRVB⟩ := mem_FNP.mp hB
  obtain ⟨hinj, -, inv, hinv_pt, hinv⟩ := hp
  obtain ⟨Q, hQ⟩ := hinv_pt.exists_polynomial_eval_length_le pB
  let checkPair (x y : List Bool) : Bool :=
    (inv x).elim
      (!(y.isEmpty) && VA (x, y.tail))
      (fun z => decide (y = [false]) ||
        (decide (y.head? = some true) && VB (z, y.tail)))
  have hcheckPair : ComputableInPolyTime (fun q : List Bool × List Bool => checkPair q.1 q.2)
      (encPair encBits encBits) encBool := by
    have hinvx := hinv_pt.comp (ComputableInPolyTime.fst encBits encBits)
    have hy : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
    have hnone : ComputableInPolyTime (fun q : List Bool × List Bool =>
        !(q.2.isEmpty) && VA (q.1, q.2.tail)) (encPair encBits encBits) encBool := by
      have hne := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsIsEmpty.comp hy)
      have hva := hVA.comp ((ComputableInPolyTime.fst encBits encBits).prod
        (ComputableInPolyTime.bitsTail.comp hy))
      exact hne.bool_and' hva
    refine hinvx.optionElimWithInput hnone ?_
    have hy' : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => q.1.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.fst _ _)
    have hz : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => q.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.snd _ _
    have hzero := hy'.decide_eq' (ComputableInPolyTime.const [false])
    have hhead := (computableInPolyTime_bitsHead?.comp hy').decide_eq'
      (ComputableInPolyTime.const (some true))
    have hvb := hVB.comp (hz.prod (ComputableInPolyTime.bitsTail.comp hy'))
    exact hzero.bool_or' (hhead.bool_and' hvb)
  refine mem_FNP.mpr ⟨⟨pA + Q + 1, fun x y hy => ?_⟩,
    fun q => checkPair q.1 q.2, hcheckPair, fun x y => ?_⟩
  · rcases hy with ⟨_, b, t, rfl, hAt⟩ | ⟨⟨z, rfl⟩, rfl | ⟨z', t, hz', rfl, hBt⟩⟩
    · have ht := hpA x t hAt
      simp only [encBits_apply] at ht
      simp only [Polynomial.eval_add, Polynomial.eval_one, encBits_apply, List.length_cons]
      omega
    · simp only [Polynomial.eval_add, Polynomial.eval_one, encBits_apply, List.length_singleton]
      omega
    · obtain rfl := hinj hz'
      have ht := hpB z' t hBt
      have hz_le : z'.length ≤ (encOption encBits (inv (p z'))).length := by
        simp [hinv.apply_self z']
      have hq := (Polynomial.eval_mono pB hz_le).trans (hQ (p z'))
      simp only [encBits_apply] at ht hq ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons]
      omega
  · simp only [checkPair]
    cases hd : inv x with
    | none =>
      have hx : x ∉ Set.range p := (hinv.eq_none_iff x).mp hd
      rw [alphaRel_of_notMem_range hx]
      simp only [Option.elim_none, Bool.and_eq_true, Bool.not_eq_true']
      cases y with
      | nil => simp
      | cons b t =>
        simpa [List.isEmpty_cons, List.tail_cons] using hRVA x t
    | some z =>
      have hz : p z = x := (hinv x z).mp hd
      rw [alphaRel_of_eq hinj hz]
      simp only [Option.elim_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      cases y with
      | nil => simp
      | cons b t =>
        cases b with
        | false =>
          simp only [List.head?_cons, Option.some.injEq, Bool.false_eq_true, false_and, or_false]
          constructor
          · rintro (h | ⟨_, h, _⟩)
            · exact h
            · cases h
          · exact Or.inl
        | true =>
          simp only [List.head?_cons, List.tail_cons, true_and]
          constructor
          · rintro (h | ⟨t', ht, hBz⟩)
            · cases h
            · obtain rfl := (List.cons.inj ht).2
              exact Or.inr ((hRVB z t).mp hBz)
          · rintro (h | hvb)
            · cases h
            · exact Or.inr ⟨t, rfl, (hRVB z t).mpr hvb⟩

/-- **Lemma 4.2 (1)**: `dom(α(A, B)) = dom(A)` whenever `ran(p) ⊆ dom(A)` (holds even without
`B ≠ ∅`). -/
theorem lemma_4_2_1 {p : List Bool → List Bool} {A B : SearchRel}
    (hp : PolyTimeInvertible p) (hsub : Set.range p ⊆ dom A) :
    dom (alphaRel p A B) = dom A := by
  ext x
  simp only [mem_dom]
  by_cases hx : x ∈ Set.range p
  · obtain ⟨z, rfl⟩ := hx
    refine iff_of_true ⟨[false], (alphaRel_of_eq hp.1 rfl).mpr (Or.inl rfl)⟩ ?_
    exact hsub ⟨z, rfl⟩
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨_, t, _, hAt⟩ := (alphaRel_of_notMem_range hx).mp hy
      exact ⟨t, hAt⟩
    · rintro ⟨t, hAt⟩
      exact ⟨false :: t, (alphaRel_of_notMem_range hx).mpr ⟨false, t, rfl, hAt⟩⟩

/-- **Lemma 4.2 (2)** (exact domain hypotheses `(dom B).Nonempty` and `(dom B)ᶜ.Nonempty`):
`dom(α(A, B)_[1]) ≡ₘ dom(B)`. Both extra conditions are sharp: when `dom B = Σ*`, `many-one`
reduction from a non-universal set `dom(C_[1])` to `Σ*` is impossible. -/
theorem lemma_4_2_2 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p)
    (hb_ne : (dom B).Nonempty) (hb_c : (dom B)ᶜ.Nonempty) :
    ManyOneEquiv (dom (additionalSolution 1 (alphaRel p A B))) (dom B) := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  obtain ⟨_, VC, hVC, hRVC⟩ := mem_FNP.mp (alphaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩)
  obtain ⟨bYes, hbYes⟩ := hb_ne
  obtain ⟨bNo, hbNo⟩ := hb_c
  constructor
  · let r (u : List Bool) : List Bool :=
      (decodeFirstSol VC u).elim bNo fun xy =>
        (inv xy.1).elim bYes fun z => if xy.2 = [false] then z else bYes
    have hr_pt : ComputableInPolyTime r encBits encBits := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const bNo) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      refine (hinv_pt.comp hx).optionElimWithInput (ComputableInPolyTime.const bYes) ?_
      have hy' := hy.comp (ComputableInPolyTime.fst _ encBits)
      exact ComputableInPolyTime.ite_decide (hy'.decide_eq' (ComputableInPolyTime.const [false]))
        (ComputableInPolyTime.snd _ encBits) (ComputableInPolyTime.const bYes)
    refine ⟨r, hr_pt, fun u => ?_⟩
    simp only [r]
    cases hdec : decodeFirstSol VC u with
    | none =>
      simp only [Option.elim_none]
      refine iff_of_false ?_ hbNo
      rintro ⟨w, hw⟩
      exact decodeFirstSol_eq_none_notMem hRVC hdec w hw
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨-, hxy⟩ := (decodeFirstSol_eq_some_iff hRVC).mp hdec
      simp only [Option.elim_some, mem_dom,
        additionalSolution_one_iff_of_decodeFirstSol hRVC hdec]
      cases hinvx : inv x with
      | none =>
        have hx_not : x ∉ Set.range p := (hinv.eq_none_iff x).mp hinvx
        obtain ⟨b, t, hb, hAt⟩ := (alphaRel_of_notMem_range hx_not).mp hxy
        simp only [Option.elim_none]
        refine iff_of_true ⟨(!b) :: t, ?_, (alphaRel_of_notMem_range hx_not).mpr ⟨!b, t, rfl, hAt⟩⟩
          hbYes
        rw [hb]
        intro heq
        have hcons := (List.cons.inj heq).1
        cases b <;> cases hcons
      | some z =>
        have hz : p z = x := (hinv x z).mp hinvx
        simp only [Option.elim_some]
        by_cases hy0 : y = [false]
        · subst hy0
          simp only [↓reduceIte]
          constructor
          · rintro ⟨w, hne, hnext⟩
            rcases (alphaRel_of_eq hinj hz).mp hnext with hnil | ⟨t, _, hBt⟩
            · exact (hne hnil).elim
            · exact ⟨t, hBt⟩
          · rintro ⟨t, hBt⟩
            exact ⟨true :: t, by simp, (alphaRel_of_eq hinj hz).mpr (Or.inr ⟨t, rfl, hBt⟩)⟩
        · simp only [hy0, ↓reduceIte]
          exact iff_of_true ⟨[false], Ne.symm hy0, (alphaRel_of_eq hinj hz).mpr (Or.inl rfl)⟩
            hbYes
  · refine ⟨fun z => tupleEncode (p z) [[false]], ?_, fun z => ?_⟩
    · exact computableInPolyTime_tupleEncode.comp
        (hp_pt.prod (ComputableInPolyTime.const [[false]]))
    · simp only [mem_dom, additionalSolution_iff]
      constructor
      · rintro ⟨w, hBw⟩
        exact ⟨true :: w, p z, [[false]], rfl, rfl, List.nodup_singleton _, by simp,
          by simpa using (alphaRel_of_eq hinj rfl).mpr (Or.inl rfl),
          (alphaRel_of_eq hinj rfl).mpr (Or.inr ⟨w, rfl, hBw⟩)⟩
      · rintro ⟨yNext, x, ys, hu, _, _, hnot, _, hnext⟩
        rcases Prod.mk.inj (tupleEncode_injective hu) with ⟨hx, hys⟩
        subst hys
        rcases (alphaRel_of_eq hinj hx).mp hnext with rfl | ⟨t, _, hBt⟩
        · exact (hnot List.mem_cons_self).elim
        · exact ⟨t, hBt⟩

/-- **Lemma 4.2 (3)**: `α(A, B)_[1] ≡_{1-T}^p B` for every `A, B ∈ FNP` (holds unconditionally,
even when `B = ∅`). -/
theorem lemma_4_2_3 {p : List Bool → List Bool} {A B : SearchRel}
    (hA : A ∈ FNPClass) (hB : B ∈ FNPClass) (hp : PolyTimeInvertible p) :
    OneTuringSearchEquiv (additionalSolution 1 (alphaRel p A B)) B := by
  obtain ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩ := hp
  obtain ⟨_, VC, hVC, hRVC⟩ := mem_FNP.mp (alphaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩)
  constructor
  · let q (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol VC u).elim none fun xy =>
        if xy.2 = [false] then inv xy.1 else none
    let direct (u : List Bool) : Option (List Bool) :=
      (decodeFirstSol VC u).elim none fun xy =>
        (inv xy.1).elim (some ((!(xy.2.headD false)) :: xy.2.tail))
          (fun _ => if xy.2 = [false] then none else some [false])
    let post (r : List Bool × Option (List Bool)) : Option (List Bool) :=
      r.2.elim none fun w => some (true :: w)
    have hq : ComputableInPolyTime q encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      exact ComputableInPolyTime.ite_decide (hy.decide_eq' (ComputableInPolyTime.const [false]))
        (hinv_pt.comp hx) (ComputableInPolyTime.const (encOut := encOption encBits) none)
    have hdirect : ComputableInPolyTime direct encBits (encOption encBits) := by
      refine (computableInPolyTime_decodeFirstSol hVC).optionElimWithInput
        (ComputableInPolyTime.const none) ?_
      have hx := (ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hy := (ComputableInPolyTime.snd encBits encBits).comp
        (ComputableInPolyTime.snd encBits (encPair encBits encBits))
      have hflip := (ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_flipHead.comp hy)
      have hsome0 := ComputableInPolyTime.ite_decide
        (hy.decide_eq' (ComputableInPolyTime.const [false]))
        (ComputableInPolyTime.const (encOut := encOption encBits) none)
        (ComputableInPolyTime.const (encOut := encOption encBits) (some [false]))
      exact (hinv_pt.comp hx).optionElimWithInput hflip
        (hsome0.comp (ComputableInPolyTime.fst _ encBits))
    have hpost : ComputableInPolyTime post (encPair encBits (encOption encBits))
        (encOption encBits) := by
      refine (ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none) ?_
      exact (ComputableInPolyTime.optionSome encBits).comp
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true)
          (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))
    refine OneTuringSearchReducible.of_query_in_FNP hB q direct post hq hdirect hpost
      fun g' hg' u => ?_
    dsimp only [q, direct, post]
    cases hdec : decodeFirstSol VC u with
    | none =>
      simp only [Option.elim_none]
      constructor
      · intro w hw; cases hw
      · intro _ ⟨w, hw⟩; exact decodeFirstSol_eq_none_notMem hRVC hdec w hw
    | some xy =>
      rcases xy with ⟨x, y⟩
      obtain ⟨-, hxy⟩ := (decodeFirstSol_eq_some_iff hRVC).mp hdec
      simp only [Option.elim_some]
      by_cases hy0 : y = [false]
      · subst hy0
        simp only [↓reduceIte]
        cases hinvx : inv x with
        | none =>
          have hx_not : x ∉ Set.range p := (hinv.eq_none_iff x).mp hinvx
          obtain ⟨b, t, hb, hAt⟩ := (alphaRel_of_notMem_range hx_not).mp hxy
          cases hb
          simp only [Option.elim_none, List.headD_cons, List.tail_cons, Bool.not_false]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
            ⟨by simp, (alphaRel_of_notMem_range hx_not).mpr ⟨true, [], rfl, hAt⟩⟩
        | some z =>
          have hz : p z = x := (hinv x z).mp hinvx
          refine ⟨fun w hw => ?_, fun hnone h => ?_⟩
          · cases hgz : g' z with
            | none => simp [hgz] at hw
            | some t =>
              simp only [hgz, Option.elim_some, Option.some.injEq] at hw
              subst hw
              exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
                ⟨by simp, (alphaRel_of_eq hinj hz).mpr (Or.inr ⟨t, rfl, hg'.rel hgz⟩)⟩
          · obtain ⟨w, hw⟩ := h
            obtain ⟨hne, hnext⟩ := (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec w).mp hw
            rcases (alphaRel_of_eq hinj hz).mp hnext with hnil | ⟨t, _, hBt⟩
            · exact hne hnil
            · cases hgz : g' z with
              | none => exact hg'.notMem hgz ⟨t, hBt⟩
              | some _ => simp [hgz] at hnone
      · simp only [hy0, ↓reduceIte]
        cases hinvx : inv x with
        | none =>
          have hx_not : x ∉ Set.range p := (hinv.eq_none_iff x).mp hinvx
          obtain ⟨b, t, hb, hAt⟩ := (alphaRel_of_notMem_range hx_not).mp hxy
          simp only [Option.elim_none]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          rw [hb]
          refine (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr ⟨?_, ?_⟩
          · intro heq
            rw [hb] at heq
            simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at heq
            cases b <;> cases heq.1
          · exact (alphaRel_of_notMem_range hx_not).mpr ⟨!b, t, rfl, hAt⟩
        | some z =>
          have hz : p z = x := (hinv x z).mp hinvx
          simp only [Option.elim_some]
          refine ⟨fun w hw => ?_, fun h => by simp at h⟩
          obtain rfl := Option.some.inj hw
          exact (additionalSolution_one_iff_of_decodeFirstSol hRVC hdec _).mpr
            ⟨Ne.symm hy0, (alphaRel_of_eq hinj hz).mpr (Or.inl rfl)⟩
  · refine OneTuringSearchReducible.of_query_in_FNP
      (additionalSolution_mem_FNP 1 (alphaRel_mem_FNP hA hB ⟨hinj, hp_pt, inv, hinv_pt, hinv⟩))
      (fun z => some (tupleEncode (p z) [[false]]))
      (fun _ => none)
      (fun r => r.2.elim none fun w => some w.tail)
      ((ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_tupleEncode.comp
          (hp_pt.prod (ComputableInPolyTime.const [[false]]))))
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.snd encBits (encOption encBits)).optionElimWithInput
        (ComputableInPolyTime.const (encOut := encOption encBits) none)
        ((ComputableInPolyTime.optionSome encBits).comp
          (ComputableInPolyTime.bitsTail.comp
            (ComputableInPolyTime.snd (encPair encBits (encOption encBits)) encBits))))
      fun h' hh' z => ?_
    refine ⟨fun w hw => ?_, fun hnone h => ?_⟩
    · cases hq : h' (tupleEncode (p z) [[false]]) with
      | none => simp [hq] at hw
      | some yNext =>
        simp only [hq, Option.elim_some, Option.some.injEq] at hw
        subst hw
        obtain ⟨x', ys', hu', _, _, hnot, _, hnext⟩ := hh'.rel hq
        rcases Prod.mk.inj (tupleEncode_injective hu') with ⟨hx, hys⟩
        subst hys
        rcases (alphaRel_of_eq hinj hx).mp hnext with rfl | ⟨t, rfl, hBt⟩
        · exact (hnot List.mem_cons_self).elim
        · exact hBt
    · obtain ⟨t, hBt⟩ := h
      have hmem : additionalSolution 1 (alphaRel p A B) (tupleEncode (p z) [[false]])
          (true :: t) :=
        ⟨p z, [[false]], rfl, rfl, List.nodup_singleton _, by simp,
          by simpa using (alphaRel_of_eq hinj rfl).mpr (Or.inl rfl),
          (alphaRel_of_eq hinj rfl).mpr (Or.inr ⟨t, rfl, hBt⟩)⟩
      cases hq : h' (tupleEncode (p z) [[false]]) with
      | none => exact hh'.notMem hq ⟨true :: t, hmem⟩
      | some _ => simp [hq] at hnone

/-- Totalized bitstring search formulation of nontrivial divisor search (Example 4.3): on binary
encodings of composite numbers `1 < N ∧ ¬N.Prime`, valid outputs are nontrivial binary divisors of
`N`; on primes and trivial inputs, the unique fallback output is `[]`. -/
@[expose] def totalDivisorSearch (x w : List Bool) : Prop :=
  if 1 < ofBits x ∧ ¬ (ofBits x).Prime then divisorSearch (ofBits x) w else w = []

theorem totalDivisorSearch_eq_divisorSearch {N : ℕ} (hN : 1 < N) (hp : ¬ N.Prime) (w : List Bool) :
    totalDivisorSearch (encNat N) w ↔ divisorSearch N w := by
  simp [totalDivisorSearch, hN, hp]

theorem totalDivisorSearch_mem_TFNP : totalDivisorSearch ∈ TFNPClass := by
  obtain ⟨c, hc_pt, hc⟩ := mem_P.mp setOf_composite_mem_P
  obtain ⟨⟨pDiv, hpDiv⟩, VDiv, hVDiv, hRVDiv⟩ := mem_FNP.mp divisorSearch_mem_FNP
  let checkPair (x w : List Bool) : Bool :=
    if c (ofBits x) then VDiv (ofBits x, w) else decide (w = [])
  have hcheck : ComputableInPolyTime (fun q : List Bool × List Bool => checkPair q.1 q.2)
      (encPair encBits encBits) encBool := by
    have hnat : ComputableInPolyTime (fun q : List Bool × List Bool => ofBits q.1)
        (encPair encBits encBits) encNat :=
      ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.fst encBits encBits)
    have hc_comp := hc_pt.comp hnat
    have hv_comp := hVDiv.comp (hnat.prod (ComputableInPolyTime.snd encBits encBits))
    have hnil := (ComputableInPolyTime.snd encBits encBits).decide_eq'
      (ComputableInPolyTime.const [])
    exact hc_comp.ite' hv_comp hnil
  have hfnp : totalDivisorSearch ∈ FNPClass := by
    refine mem_FNP.mpr ⟨⟨pDiv, fun x w h => ?_⟩,
      fun q => checkPair q.1 q.2, hcheck, fun x w => ?_⟩
    · dsimp only [totalDivisorSearch] at h
      split_ifs at h with hcomp
      · have hlen := hpDiv (ofBits x) w h
        have hnat_le : (encNat (ofBits x)).length ≤ x.length := by
          rw [encNat_apply, bits_ofBits]
          exact (List.rdropWhile_prefix _ _).length_le
        exact hlen.trans (Polynomial.eval_mono pDiv hnat_le)
      · subst h; simp
    · dsimp only [totalDivisorSearch, checkPair]
      by_cases hcomp : 1 < ofBits x ∧ ¬ (ofBits x).Prime
      · have hc_true : c (ofBits x) = true := (hc (ofBits x)).mp hcomp
        simp only [hcomp, ↓reduceIte, hc_true]
        exact hRVDiv (ofBits x) w
      · have hc_false : c (ofBits x) = false := Bool.eq_false_iff.mpr fun ht =>
          hcomp ((hc (ofBits x)).mpr ht)
        simp only [hcomp, ↓reduceIte, hc_false, Bool.false_eq_true, decide_eq_true_eq]
  refine mem_TFNP.mpr ⟨hfnp, fun x => ?_⟩
  dsimp only [totalDivisorSearch]
  split_ifs with hcomp
  · have hmem : ofBits x ∈ searchDomain divisorSearch := searchDomain_divisorSearch ▸ hcomp
    exact hmem
  · exact ⟨[], rfl⟩

/-- **Example 4.3**: For `Pr = totalDivisorSearch ∈ TFNP`, taking `p = id` and `B = ∅`,
`α(Pr, ∅)` is polynomial-time solvable (`∈ FPSearch`), so `Pr ≤_{1-T}^p α(Pr, ∅)` would collapse
`Pr` into `FPSearch` (and yield polynomial-time factor splitting). -/
theorem example_4_3 :
    let Pr : SearchRel := totalDivisorSearch
    let Bempty : SearchRel := fun _ _ => False
    Pr ∈ TFNPClass ∧
      Bempty ∈ FNPClass ∧
      dom Pr = Set.univ ∧
      IsOnePaddableVia (dom Pr) id ∧
      alphaRel id Pr Bempty ∈ FPSearch encBits ∧
      (OneTuringSearchReducible Pr (alphaRel id Pr Bempty) →
        Pr ∈ FPSearch encBits ∧ divisorSearch ∈ FPSearch encNat) := by
  intro Pr Bempty
  have hp_id : PolyTimeInvertible id :=
    ⟨Function.injective_id, ComputableInPolyTime.id',
      some, ComputableInPolyTime.optionSome encBits, fun y x => by simp [eq_comm]⟩
  have hB_fnp : Bempty ∈ FNPClass :=
    mem_FNP.mpr ⟨⟨0, fun _ _ h => h.elim⟩, fun _ => false, ComputableInPolyTime.const false,
      fun _ _ => by simp [Bempty]⟩
  have hdom_Pr : dom Pr = Set.univ := tfnpClass_eq_dom_univ ▸ totalDivisorSearch_mem_TFNP |>.2
  have halpha_fp : alphaRel id Pr Bempty ∈ FPSearch encBits := by
    refine mem_FPSearch.mpr ⟨alphaRel_mem_FNP totalDivisorSearch_mem_TFNP.1 hB_fnp hp_id,
      fun _ => some [false], ComputableInPolyTime.const (some [false]), fun x => ?_⟩
    have hspec : ∀ y, alphaRel id Pr Bempty x y ↔ y = [false] := fun y =>
      (alphaRel_of_eq Function.injective_id (z := x) (x := x) rfl).trans (by simp [Bempty])
    refine ⟨fun y hy => ?_, fun h => by simp at h⟩
    obtain rfl := Option.some.inj hy
    exact (hspec [false]).mpr rfl
  refine ⟨totalDivisorSearch_mem_TFNP, hB_fnp, hdom_Pr, ⟨hp_id, by simp [hdom_Pr]⟩, halpha_fp,
    fun hred => ?_⟩
  have hPr_fp : Pr ∈ FPSearch encBits :=
    hred.mem_FPSearch_of_mem_FPSearch totalDivisorSearch_mem_TFNP.1 halpha_fp
  obtain ⟨-, s, hs_pt, hs_sol⟩ := mem_FPSearch.mp hPr_fp
  obtain ⟨c, hc_pt, hc⟩ := mem_P.mp setOf_composite_mem_P
  have hdiv_fp : divisorSearch ∈ FPSearch encNat := by
    let sNat (N : ℕ) : Option (List Bool) :=
      if c N then s (encNat N) else none
    have hsNat_pt : ComputableInPolyTime sNat encNat (encOption encBits) :=
      hc_pt.ite' (hs_pt.comp (ComputableInPolyTime.of_eq fun _ => rfl))
        (ComputableInPolyTime.const none)
    refine mem_FPSearch.mpr ⟨divisorSearch_mem_FNP, sNat, hsNat_pt, fun N => ?_⟩
    dsimp only [sNat]
    cases hcN : c N with
    | true =>
      have ⟨hN, hnotp⟩ := (hc N).mpr hcN
      simp only [↓reduceIte]
      refine ⟨fun w hw => (totalDivisorSearch_eq_divisorSearch hN hnotp w).mp (hs_sol.rel hw),
        fun hsnone ⟨w, hw⟩ => hs_sol.notMem hsnone
          ⟨w, (totalDivisorSearch_eq_divisorSearch hN hnotp w).mpr hw⟩⟩
    | false =>
      have hnotcomp : ¬ (1 < N ∧ ¬ N.Prime) := fun h => by
        rw [(hc N).mp h] at hcN
        cases hcN
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro w h; cases h
      · intro _ ⟨w, hw⟩
        have hmem : N ∈ searchDomain divisorSearch := ⟨w, hw⟩
        rw [searchDomain_divisorSearch] at hmem
        exact hnotcomp hmem
  exact ⟨hPr_fp, hdiv_fp⟩

end AlphaConstruction

end Papers.lipics_mfcs_2025_43
