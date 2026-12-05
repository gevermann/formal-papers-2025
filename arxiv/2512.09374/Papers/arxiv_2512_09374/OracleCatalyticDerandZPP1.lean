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

public import Papers.arxiv_2512_09374.OracleCatalyticDerand
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic.Linarith

/-!
# Two-Round `CL^{NP}_{2-round}` Derandomization of `ZPP^{NP[1]}`

Proves the fourth headline inclusion in `oracle.tex:298, 312`:

* `ZPPWithNP1_subset_SigmaP_two`: every language in `ZPP^{NP[1]}` lies in `Σ₂^P` (and hence in
  `PSPACE`), by simulating the single adaptive `NP` oracle query on both answer branches (`false`
  with first-query capture, and `true`).
* `ZPPWithNP1_subset_CLNonAdaptiveRoundsNP_two`: `ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` under standard
  Lean axioms, instantiating `derand_twoRound_core` with the Cai–Chakaravarthy nice-Yes / nice-No
  `NP` short-circuit verifiers and STV+NW hard-truth-table derandomization of the all-`false`
  oracle-reply branch.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Pure 1-Query Branch Simulation Lemmas -/

section OneQueryBranch

/-- Deterministic stateful handler replying `[false]` to every oracle query and recording the
first queried word. -/
private def stepF : Unit × List Bool → Option (List Bool) → List Bool × Option (List Bool) :=
  fun q st => ([false], if st.isSome then st else some q.2)

/-- Deterministic stateful handler replying `[true]` to the first oracle query and `[false]`
thereafter. -/
private def stepT : Unit × List Bool → Bool → List Bool × Bool :=
  fun _ st => (if st then [false] else [true], true)

/-- Running a deterministic `WordQueryComp` inside `ProbComp` against a pure stateful handler
reduces identically to `pure` of the `StateM` execution. -/
private theorem run_interpret_query_stateM_eq_pure {σ β : Type}
    (step : Unit × List Bool → σ → List Bool × σ)
    (p : WordQueryComp Unit β) (s : σ) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun q st => (pure (step q st) : ProbComp (List Bool × σ))))
      (OracleComp.interpret ProbOracleComp.query p)).run s =
      pure ((OracleComp.interpret (m := StateM σ) (fun q => (step q : StateM σ _)) p).run s) := by
  rw [OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  induction p using PFunctor.FreeM.induction generalizing s with
  | pure b => rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    change (pure (step q s) : ProbComp _) >>= (fun r => _) = _
    rw [pure_bind]
    exact ih (step q s).1 (step q s).2

/-- Once `stepF` has recorded a first query `some q`, subsequent queries leave the state
unchanged. -/
private theorem runF_snd_some {β : Type} (p : WordQueryComp Unit β) (q : List Bool) :
    ((OracleComp.interpret (m := StateM (Option (List Bool)))
      (fun r => (stepF r : StateM _ _)) p).run (some q)).2 = some q := by
  induction p using PFunctor.FreeM.induction with
  | pure b => rfl
  | lift_bind r cont ih =>
    rw [show (PFunctor.FreeM.lift r).bind cont = OracleComp.query r >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    exact ih [false]

/-- A query-free deterministic run produces the same result under `stepF` and `stepT` as under
`languageOracle A`. -/
private theorem runFT_of_queriesWith_nil {β : Type} (A : Set (List Bool))
    (p : WordQueryComp Unit β) (hq : OracleComp.queriesWith (languageOracle A) p = [])
    (stF : Option (List Bool)) (stT : Bool) :
    (OracleComp.interpret (m := StateM (Option (List Bool)))
        (fun r => (stepF r : StateM _ _)) p).run stF =
      (OracleComp.interpret (m := Id) (languageOracle A) p, stF) ∧
    (OracleComp.interpret (m := StateM Bool)
        (fun r => (stepT r : StateM _ _)) p).run stT =
      (OracleComp.interpret (m := Id) (languageOracle A) p, stT) := by
  induction p using PFunctor.FreeM.induction with
  | pure b => exact ⟨rfl, rfl⟩
  | lift_bind r cont _ =>
    have hcontra :
        r :: OracleComp.queriesWith (languageOracle A) (cont (languageOracle A r)) = [] := hq
    nomatch hcontra

/-- **1-Query Dichotomy**: for any deterministic oracle program making at most 1 query against
`languageOracle A`, inspecting `firstQ := (runF p none).2` separates the 0-query and 1-query cases
and determines `interpret (languageOracle A) p` from `outF` (when `firstQ = none` or `q ∉ A`) and
`outT` (when `firstQ = some q` with `q ∈ A`). -/
private theorem one_query_spec {β : Type} (A : Set (List Bool)) (p : WordQueryComp Unit β)
    (h1 : (OracleComp.queriesWith (languageOracle A) p).length ≤ 1) :
    let resF := (OracleComp.interpret (m := StateM (Option (List Bool)))
      (fun r => (stepF r : StateM _ _)) p).run none
    let resT := (OracleComp.interpret (m := StateM Bool)
      (fun r => (stepT r : StateM _ _)) p).run false
    (resF.2 = none → resF.1 = OracleComp.interpret (m := Id) (languageOracle A) p) ∧
    (∀ q, resF.2 = some q →
      (q ∉ A → resF.1 = OracleComp.interpret (m := Id) (languageOracle A) p) ∧
      (q ∈ A → resT.1 = OracleComp.interpret (m := Id) (languageOracle A) p)) := by
  induction p using PFunctor.FreeM.induction with
  | pure b =>
    refine ⟨fun _ => rfl, fun q hq => by cases hq⟩
  | lift_bind r cont _ =>
    rcases r with ⟨⟨⟩, q0⟩
    have hnil : OracleComp.queriesWith (languageOracle A)
        (cont (languageOracle A ((), q0))) = [] := by
      have hlen : (OracleComp.queriesWith (languageOracle A)
          (cont (languageOracle A ((), q0)))).length = 0 := by
        have h' : (((), q0) :: OracleComp.queriesWith (languageOracle A)
            (cont (languageOracle A ((), q0)))).length ≤ 1 := h1
        simp only [List.length_cons] at h'; omega
      exact List.eq_nil_of_length_eq_zero hlen
    have hstepF_eq : (OracleComp.interpret (m := StateM (Option (List Bool)))
        (fun req => (stepF req : StateM _ _))
        (OracleComp.query ((), q0) >>= cont)).run none =
        (OracleComp.interpret (m := StateM (Option (List Bool)))
          (fun req => (stepF req : StateM _ _)) (cont [false])).run (some q0) := by
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]; rfl
    have hstepT_eq : (OracleComp.interpret (m := StateM Bool)
        (fun req => (stepT req : StateM _ _))
        (OracleComp.query ((), q0) >>= cont)).run false =
        (OracleComp.interpret (m := StateM Bool)
          (fun req => (stepT req : StateM _ _)) (cont [true])).run true := by
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]; rfl
    have hsnd : ((OracleComp.interpret (m := StateM (Option (List Bool)))
        (fun req => (stepF req : StateM _ _))
        (OracleComp.query ((), q0) >>= cont)).run none).2 = some q0 := by
      rw [hstepF_eq]; exact runF_snd_some (cont [false]) q0
    refine ⟨fun hnone => absurd (hsnd.symm.trans hnone) (by simp), fun q hq => ?_⟩
    have hqq : q0 = q := Option.some.inj (hsnd.symm.trans hq)
    subst hqq
    refine ⟨fun hnotA => ?_, fun hinA => ?_⟩
    · have hans : languageOracle A ((), q0) = [false] := by
        classical
        simp [languageOracle, hnotA]
      rw [show (PFunctor.FreeM.lift ((), q0)).bind cont =
          OracleComp.query ((), q0) >>= cont from rfl,
        hstepF_eq, OracleComp.interpret_id_query_bind, hans]
      rw [hans] at hnil
      exact congrArg Prod.fst (runFT_of_queriesWith_nil A (cont [false]) hnil (some q0) true).1
    · have hans : languageOracle A ((), q0) = [true] := by
        classical
        simp [languageOracle, hinA]
      rw [show (PFunctor.FreeM.lift ((), q0)).bind cont =
          OracleComp.query ((), q0) >>= cont from rfl,
        hstepT_eq, OracleComp.interpret_id_query_bind, hans]
      rw [hans] at hnil
      exact congrArg Prod.fst (runFT_of_queriesWith_nil A (cont [true]) hnil (some q0) true).2

/-- Extract deterministic polynomial-time evaluators `outF`, `firstQ`, and `outT` simulating any
deterministic `IsOraclePPTOn` program under `stepF` and `stepT`. -/
private theorem extract_oneQuery_funcs {α : Type} {enc : α ↪ List Bool}
    {prog : α × List Bool → WordQueryComp Unit (Option Bool)}
    (hppt : IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (prog x))) :
    ∃ (outF outT : α × List Bool → Option Bool) (firstQ : α × List Bool → Option (List Bool)),
      ComputableInPolyTime outF (encPair enc encBits) (encOption encBool) ∧
      ComputableInPolyTime outT (encPair enc encBits) (encOption encBool) ∧
      ComputableInPolyTime firstQ (encPair enc encBits) (encOption encBits) ∧
      (∀ x, (outF x, firstQ x) =
        (OracleComp.interpret (m := StateM (Option (List Bool)))
          (fun req => (stepF req : StateM _ _)) (prog x)).run none) ∧
      (∀ x, outT x =
        ((OracleComp.interpret (m := StateM Bool)
          (fun req => (stepT req : StateM _ _)) (prog x)).run false).1) := by
  let inp := encPair enc encBits
  let encReq := encPair (encFinEnum Unit) encBits
  let encHInF := encHandlerCall inp (encFinEnum Unit) (encOption encBits)
  -- 1. Extract `(outF, firstQ)` via `run_interpret_preprocess_of_bounded_growth`.
  have hstepF_poly : ComputableInPolyTime
      (fun p : (α × List Bool) × (Unit × List Bool) × Option (List Bool) => stepF p.2.1 p.2.2)
      encHInF (encPair encBits (encOption encBits)) := by
    unfold stepF
    have hstF : ComputableInPolyTime
        (fun p : (α × List Bool) × (Unit × List Bool) × Option (List Bool) => p.2.2)
        encHInF (encOption encBits) :=
      (ComputableInPolyTime.snd encReq (encOption encBits)).comp
        (ComputableInPolyTime.snd inp (encPair encReq (encOption encBits)))
    have hq2F : ComputableInPolyTime
        (fun p : (α × List Bool) × (Unit × List Bool) × Option (List Bool) => p.2.1.2)
        encHInF encBits :=
      (ComputableInPolyTime.snd (encFinEnum Unit) encBits).comp
        ((ComputableInPolyTime.fst encReq (encOption encBits)).comp
          (ComputableInPolyTime.snd inp (encPair encReq (encOption encBits))))
    refine ComputableInPolyTime.prod (ComputableInPolyTime.const [false]) ?_
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.optionIsSome hstF)
      hstF
      ((ComputableInPolyTime.optionSome encBits).comp hq2F)
  have hgrowthF : PolyBounded
      (fun pair : (α × List Bool) × List Bool => (encPair inp encBits pair).length)
      (fun pair => pair.2.length + 1) :=
    PolyBounded.of_forall_le 2 1 fun ⟨a, w⟩ => by
      rw [pow_one, length_encPair, encBits_apply]
      omega
  have hrunF_ppt : IsPPTOn inp (encPair (encOption encBool) (encOption encBits))
      (fun x => (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req st => (pure (stepF req st) : ProbComp _)))
        (OracleComp.interpret ProbOracleComp.query (prog x))).run none) :=
    hppt.run_interpret_preprocess_of_bounded_growth
      (input := inp) (operationEncoding := encFinEnum Unit) (stateEncoding := encOption encBits)
      (prepare := id) (initial := fun _ => none) (growth := fun _ w => w.length + 1)
      ComputableInPolyTime.id'
      hstepF_poly.isPPTOn
      (ComputableInPolyTime.const none)
      (fun _ _ => True) (fun _ => trivial) hgrowthF
      (fun _ req st _ res hres => by
        have hres_eq : res = stepF req st := by
          simpa [ProbComp.eval_pure] using hres
        rw [hres_eq]
        refine ⟨trivial, ?_⟩
        cases st with
        | none => simp [stepF, encOption_none, encOption_some, encBits_apply]
        | some u => simp [stepF])
  obtain ⟨_, _, evalF, hevalF_poly, hevalF_supp, _⟩ := hrunF_ppt.exists_total_seeded_evaluator
  let fF : α × List Bool → Option Bool × Option (List Bool) := fun x => evalF x []
  have hfF_poly : ComputableInPolyTime fF inp (encPair (encOption encBool) (encOption encBits)) :=
    hevalF_poly.comp (ComputableInPolyTime.prod ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))
  have hfF_eq : ∀ x, fF x =
      (OracleComp.interpret (m := StateM (Option (List Bool)))
        (fun req => (stepF req : StateM _ _)) (prog x)).run none := by
    intro x
    have hmem := hevalF_supp x []
    rw [run_interpret_query_stateM_eq_pure stepF (prog x) none, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    exact hmem
  -- 2. Extract `outT` via `run_interpret_preprocess_of_state_le`.
  let encHInT := encHandlerCall inp (encFinEnum Unit) encBool
  have hstepT_poly : ComputableInPolyTime
      (fun p : (α × List Bool) × (Unit × List Bool) × Bool => stepT p.2.1 p.2.2)
      encHInT (encPair encBits encBool) := by
    unfold stepT
    have hstT : ComputableInPolyTime
        (fun p : (α × List Bool) × (Unit × List Bool) × Bool => p.2.2) encHInT encBool :=
      (ComputableInPolyTime.snd encReq encBool).comp
        (ComputableInPolyTime.snd inp (encPair encReq encBool))
    refine ComputableInPolyTime.prod ?_ (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.ite' hstT (ComputableInPolyTime.const [false])
      (ComputableInPolyTime.const [true])
  have hrunT_ppt : IsPPTOn inp (encPair (encOption encBool) encBool)
      (fun x => (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req st => (pure (stepT req st) : ProbComp _)))
        (OracleComp.interpret ProbOracleComp.query (prog x))).run false) :=
    hppt.run_interpret_preprocess_of_state_le
      (input := inp) (operationEncoding := encFinEnum Unit) (stateEncoding := encBool)
      (prepare := id) (initial := fun _ => false) (bound := fun _ => 1)
      ComputableInPolyTime.id'
      hstepT_poly.isPPTOn
      (ComputableInPolyTime.const false)
      (PolyBounded.const 1)
      (fun _ b => by simp [encBool_apply])
  obtain ⟨_, _, evalT, hevalT_poly, hevalT_supp, _⟩ := hrunT_ppt.exists_total_seeded_evaluator
  let fT : α × List Bool → Option Bool × Bool := fun x => evalT x []
  have hfT_poly : ComputableInPolyTime fT inp (encPair (encOption encBool) encBool) :=
    hevalT_poly.comp (ComputableInPolyTime.prod ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))
  have hfT_eq : ∀ x, fT x =
      (OracleComp.interpret (m := StateM Bool)
        (fun req => (stepT req : StateM _ _)) (prog x)).run false := by
    intro x
    have hmem := hevalT_supp x []
    rw [run_interpret_query_stateM_eq_pure stepT (prog x) false, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    exact hmem
  refine ⟨fun x => (fF x).1, fun x => (fT x).1, fun x => (fF x).2,
    (ComputableInPolyTime.fst _ _).comp hfF_poly,
    (ComputableInPolyTime.fst _ _).comp hfT_poly,
    (ComputableInPolyTime.snd _ _).comp hfF_poly,
    fun x => by simpa [Prod.mk.eta] using hfF_eq x,
    fun x => congrArg Prod.fst (hfT_eq x)⟩

/-- Polynomial upper bound on `pA.eval q.length` for any query `q` produced by `firstQ (a, r)` on
random tapes of length `p.eval |enc a|`. -/
private theorem exists_query_witness_poly {α : Type} {enc : α ↪ List Bool}
    {firstQ : α × List Bool → Option (List Bool)}
    (hfirstQ : ComputableInPolyTime firstQ (encPair enc encBits) (encOption encBits))
    (p pA : Polynomial ℕ) :
    ∃ pW : Polynomial ℕ, ∀ a (r q : List Bool), r.length = p.eval (enc a).length →
      firstQ (a, r) = some q → pA.eval q.length ≤ pW.eval (enc a).length := by
  obtain ⟨P, hP⟩ := hfirstQ.exists_polynomial_eval_length_le pA
  let pIn : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + p
  refine ⟨P.comp pIn, fun a r q hr hq => ?_⟩
  have hlen_in : (encPair enc encBits (a, r)).length ≤ pIn.eval (enc a).length := by
    rw [length_encPair, encBits_apply, hr]
    simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hq_le : q.length ≤ (encOption encBits (firstQ (a, r))).length := by
    rw [hq, encOption_some, encBits_apply]; simp
  have hmono : ∀ (Q : Polynomial ℕ) {u v : ℕ}, u ≤ v → Q.eval u ≤ Q.eval v :=
    fun Q {u v} huv => by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv i)
  calc pA.eval q.length
      ≤ pA.eval (encOption encBits (firstQ (a, r))).length := hmono pA hq_le
    _ ≤ P.eval (encPair enc encBits (a, r)).length := hP (a, r)
    _ ≤ P.eval (pIn.eval (enc a).length) := hmono P hlen_in
    _ = (P.comp pIn).eval (enc a).length := (Polynomial.eval_comp ..).symm

end OneQueryBranch

/-! ### 2. `ZPP^{NP[1]} ⊆ Σ₂^P` and `ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` (`oracle.tex:298, 312`) -/

section ZPPNP1Derand

private theorem computable_eq_some_bool {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Option Bool} (hg : ComputableInPolyTime g encIn (encOption encBool)) (b : Bool) :
    ComputableInPolyTime (fun x => decide (g x = some b)) encIn encBool := by
  have h : (fun x => decide (g x = some b)) =
      fun x => (g x).elim false
        (fun v => if v = true then decide (true = b) else decide (false = b)) := by
    funext x; cases g x with
    | none => simp
    | some v => cases v <;> simp
  rw [h]
  exact ComputableInPolyTime.optionElimWithInput hg (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite' (ComputableInPolyTime.snd encIn encBool)
      (ComputableInPolyTime.const (decide (true = b)))
      (ComputableInPolyTime.const (decide (false = b))))

/-- **`ZPP^{NP[1]} ⊆ Σ₂^P`**: every language decided with zero error and halting probability
`≥ 2/3` by a polynomial-time machine making at most 1 query to an `NP` oracle lies in `Σ₂^P`
(and hence in `PSPACE`). -/
theorem ZPPWithNP1_subset_SigmaP_two {α : Type} (enc : α ↪ List Bool) :
    ZPPWithNP1 enc ⊆ SigmaP 2 enc := by
  rintro L hL
  obtain ⟨A, hA, p, V, prog, hppt, hval, hq1, hdec⟩ := mem_ZPPWithNP1.mp hL
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  obtain ⟨outF, outT, firstQ, houtF, houtT, hfirstQ, hF_eq, hT_eq⟩ := extract_oneQuery_funcs hppt
  obtain ⟨pW, hpW⟩ := exists_query_witness_poly hfirstQ p pA
  let VSig : α × List Bool → Bool := fun x =>
    let r := x.2.take (p.eval (enc x.1).length)
    let rest := x.2.drop (p.eval (enc x.1).length)
    let w1 := rest.take (pW.eval (enc x.1).length)
    let w2 := rest.drop (pW.eval (enc x.1).length)
    (firstQ (x.1, r)).elim
      (decide (outF (x.1, r) = some true))
      (fun q =>
        let m := pA.eval q.length
        (decide (outT (x.1, r) = some true) && decide (m ≤ w1.length) && VA (q, w1.take m)) ||
        (decide (outF (x.1, r) = some true) && !(decide (m ≤ w2.length) && VA (q, w2.take m))))
  have hVSig_poly : ComputableInPolyTime VSig (encPair enc encBits) encBool := by
    let encIn := encPair enc encBits
    have hlenA : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits)
    have hpA_len : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
        encIn encUnary := (ComputableInPolyTime.unary_eval p).comp hlenA
    have hpW_len : ComputableInPolyTime (fun x : α × List Bool => pW.eval (enc x.1).length)
        encIn encUnary := (ComputableInPolyTime.unary_eval pW).comp hlenA
    have hr : ComputableInPolyTime (fun x : α × List Bool => x.2.take (p.eval (enc x.1).length))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hpA_len
    have hrest : ComputableInPolyTime
        (fun x : α × List Bool => x.2.drop (p.eval (enc x.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hpA_len
    have hw1 : ComputableInPolyTime
        (fun x : α × List Bool =>
          (x.2.drop (p.eval (enc x.1).length)).take (pW.eval (enc x.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput hrest hpW_len
    have hw2 : ComputableInPolyTime
        (fun x : α × List Bool =>
          (x.2.drop (p.eval (enc x.1).length)).drop (pW.eval (enc x.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hrest hpW_len
    have har : ComputableInPolyTime
        (fun x : α × List Bool => (x.1, x.2.take (p.eval (enc x.1).length))) encIn encIn :=
      ComputableInPolyTime.prod (ComputableInPolyTime.fst enc encBits) hr
    have hq_poly : ComputableInPolyTime
        (fun x : α × List Bool => firstQ (x.1, x.2.take (p.eval (enc x.1).length)))
        encIn (encOption encBits) := hfirstQ.comp har
    have hF_true : ComputableInPolyTime
        (fun x : α × List Bool =>
          decide (outF (x.1, x.2.take (p.eval (enc x.1).length)) = some true))
        encIn encBool := computable_eq_some_bool (houtF.comp har) true
    have hT_true : ComputableInPolyTime
        (fun x : α × List Bool =>
          decide (outT (x.1, x.2.take (p.eval (enc x.1).length)) = some true))
        encIn encBool := computable_eq_some_bool (houtT.comp har) true
    refine ComputableInPolyTime.optionElimWithInput hq_poly hF_true ?_
    let encP := encPair encIn encBits
    have hP1 : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => z.1) encP encIn :=
      ComputableInPolyTime.fst encIn encBits
    have hP2 : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => z.2) encP encBits :=
      ComputableInPolyTime.snd encIn encBits
    have hm : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => pA.eval z.2.length)
        encP encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp
        (ComputableInPolyTime.length_bits_comp hP2)
    have hw1' := hw1.comp hP1
    have hw2' := hw2.comp hP1
    have hle1 : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool =>
          decide (pA.eval z.2.length ≤ ((z.1.2.drop (p.eval (enc z.1.1).length)).take
            (pW.eval (enc z.1.1).length)).length)) encP encBool :=
      ComputableInPolyTime.unary_le' hm (ComputableInPolyTime.length_bits_comp hw1')
    have hle2 : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool =>
          decide (pA.eval z.2.length ≤ ((z.1.2.drop (p.eval (enc z.1.1).length)).drop
            (pW.eval (enc z.1.1).length)).length)) encP encBool :=
      ComputableInPolyTime.unary_le' hm (ComputableInPolyTime.length_bits_comp hw2')
    have hva1 : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool =>
          VA (z.2, ((z.1.2.drop (p.eval (enc z.1.1).length)).take
            (pW.eval (enc z.1.1).length)).take (pA.eval z.2.length))) encP encBool :=
      hVA.comp (ComputableInPolyTime.prod hP2 (ComputableInPolyTime.bitsTakeWithInput hw1' hm))
    have hva2 : ComputableInPolyTime
        (fun z : (α × List Bool) × List Bool =>
          VA (z.2, ((z.1.2.drop (p.eval (enc z.1.1).length)).drop
            (pW.eval (enc z.1.1).length)).take (pA.eval z.2.length))) encP encBool :=
      hVA.comp (ComputableInPolyTime.prod hP2 (ComputableInPolyTime.bitsTakeWithInput hw2' hm))
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (hT_true.comp hP1) hle1) hva1)
      (ComputableInPolyTime.bool_and' (hF_true.comp hP1)
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hle2 hva2)))
  refine mem_SigmaP.mpr ⟨[p + pW, pW], VSig, rfl, hVSig_poly, fun a => ?_⟩
  simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
    alternation_nil, List.append_nil, Polynomial.eval_add]
  have h1q_of_len : ∀ r : List Bool, r.length = p.eval (enc a).length →
      (firstQ (a, r) = none → outF (a, r) = V (a, r)) ∧
      (∀ q, firstQ (a, r) = some q →
        (q ∉ A → outF (a, r) = V (a, r)) ∧ (q ∈ A → outT (a, r) = V (a, r))) := by
    intro r hr
    have hof : List.ofFn (BitString.ofList (p.eval (enc a).length) r) = r :=
      BitString.ofFn_ofList hr
    have hqb := hq1 a (BitString.ofList (p.eval (enc a).length) r)
    rw [hof] at hqb
    have hsp := one_query_spec A (prog (a, r)) hqb
    dsimp only at hsp
    rw [hval (a, r), ← hF_eq (a, r), ← hT_eq (a, r)] at hsp
    exact hsp
  constructor
  · intro haL
    have hex_some : ∃ r : Fin (p.eval (enc a).length) → Bool,
        (V (a, List.ofFn r)).isSome = true := by
      by_contra hnone
      push Not at hnone
      have hcnt : acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) = 0 := by
        unfold acceptCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _; exact hnone r
      have h2 := (hdec a).2
      rw [hcnt] at h2
      have hpos : 0 < 2 ^ p.eval (enc a).length := by positivity
      omega
    obtain ⟨rFn, hr_some⟩ := hex_some
    set r := List.ofFn rFn
    have hr_len : r.length = p.eval (enc a).length := List.length_ofFn
    have hVr : V (a, r) = some true := by
      cases h : V (a, r) with
      | none => simp [h] at hr_some
      | some b =>
        have hb := ((hdec a).1 rFn b h).mpr haL
        rw [hb]
    obtain ⟨hnone_F, hsome_FT⟩ := h1q_of_len r hr_len
    cases hfq : firstQ (a, r) with
    | none =>
      have houtF_eq : outF (a, r) = some true := (hnone_F hfq).trans hVr
      refine ⟨r ++ List.replicate (pW.eval (enc a).length) false, by simp [hr_len],
        fun u₂ hu₂ => ?_⟩
      have htake : ((r ++ List.replicate (pW.eval (enc a).length) false) ++ u₂).take
          (p.eval (enc a).length) = r := by
        rw [List.append_assoc, List.take_left' hr_len]
      dsimp only [VSig]
      rw [htake, hfq, Option.elim_none, houtF_eq]
      rfl
    | some q =>
      have hm_le : pA.eval q.length ≤ pW.eval (enc a).length := hpW a r q hr_len hfq
      by_cases hqA : q ∈ A
      · obtain ⟨wA, hwA_len, hwA_ok⟩ := (hVerA q).mp hqA
        rw [encBits_apply] at hwA_len
        have houtT_eq : outT (a, r) = some true := ((hsome_FT q hfq).2 hqA).trans hVr
        let w1 := wA ++ List.replicate (pW.eval (enc a).length - pA.eval q.length) false
        have hw1_len : w1.length = pW.eval (enc a).length := by simp [w1, hwA_len]; omega
        refine ⟨r ++ w1, by simp [hr_len, hw1_len], fun u₂ hu₂ => ?_⟩
        have htake : ((r ++ w1) ++ u₂).take (p.eval (enc a).length) = r := by
          rw [List.append_assoc, List.take_left' hr_len]
        have hdrop : ((r ++ w1) ++ u₂).drop (p.eval (enc a).length) = w1 ++ u₂ := by
          rw [List.append_assoc, List.drop_left' hr_len]
        have hw1_take : (w1 ++ u₂).take (pW.eval (enc a).length) = w1 := List.take_left' hw1_len
        have hwA_take : w1.take (pA.eval q.length) = wA := List.take_left' hwA_len
        dsimp only [VSig]
        rw [htake, hdrop, hw1_take, hfq, Option.elim_some, houtT_eq, hw1_len, hwA_take, hwA_ok]
        simp [hm_le]
      · have houtF_eq : outF (a, r) = some true := ((hsome_FT q hfq).1 hqA).trans hVr
        let w1 := List.replicate (pW.eval (enc a).length) false
        have hw1_len : w1.length = pW.eval (enc a).length := List.length_replicate
        refine ⟨r ++ w1, by simp [hr_len, hw1_len], fun u₂ hu₂ => ?_⟩
        have htake : ((r ++ w1) ++ u₂).take (p.eval (enc a).length) = r := by
          rw [List.append_assoc, List.take_left' hr_len]
        have hdrop : ((r ++ w1) ++ u₂).drop (p.eval (enc a).length) = w1 ++ u₂ := by
          rw [List.append_assoc, List.drop_left' hr_len]
        have hw2_eq : (w1 ++ u₂).drop (pW.eval (enc a).length) = u₂ := List.drop_left' hw1_len
        have hVA_false : VA (q, u₂.take (pA.eval q.length)) = false := by
          by_contra hne
          have htrue : VA (q, u₂.take (pA.eval q.length)) = true :=
            Bool.eq_true_of_not_eq_false hne
          exact hqA ((hVerA q).mpr ⟨u₂.take (pA.eval q.length),
            by simp [encBits_apply, hu₂, hm_le], htrue⟩)
        dsimp only [VSig]
        rw [htake, hdrop, hw2_eq, hfq, Option.elim_some, houtF_eq, hVA_false]
        simp
  · rintro ⟨u₁, hu₁_len, hall⟩
    set r := u₁.take (p.eval (enc a).length)
    set w1 := u₁.drop (p.eval (enc a).length)
    have hr_len : r.length = p.eval (enc a).length := by simp [r, hu₁_len]
    have hw1_len : w1.length = pW.eval (enc a).length := by simp [w1, hu₁_len]
    have hu₁_eq : u₁ = r ++ w1 := (List.take_append_drop _ u₁).symm
    obtain ⟨hnone_F, hsome_FT⟩ := h1q_of_len r hr_len
    have hV_true_imp : V (a, r) = some true → a ∈ L := fun hVr => by
      have hof : List.ofFn (BitString.ofList (p.eval (enc a).length) r) = r :=
        BitString.ofFn_ofList hr_len
      rw [← hof] at hVr
      exact ((hdec a).1 _ true hVr).mp rfl
    cases hfq : firstQ (a, r) with
    | none =>
      have hv := hall (List.replicate (pW.eval (enc a).length) false) List.length_replicate
      have htake : (u₁ ++ List.replicate (pW.eval (enc a).length) false).take
          (p.eval (enc a).length) = r := by
        rw [hu₁_eq, List.append_assoc, List.take_left' hr_len]
      dsimp only [VSig] at hv
      rw [htake, hfq, Option.elim_none, decide_eq_true_eq] at hv
      exact hV_true_imp ((hnone_F hfq).symm.trans hv)
    | some q =>
      have hm_le : pA.eval q.length ≤ pW.eval (enc a).length := hpW a r q hr_len hfq
      by_cases hqA : q ∈ A
      · obtain ⟨wA, hwA_len, hwA_ok⟩ := (hVerA q).mp hqA
        rw [encBits_apply] at hwA_len
        let u₂ := wA ++ List.replicate (pW.eval (enc a).length - pA.eval q.length) false
        have hu₂_len : u₂.length = pW.eval (enc a).length := by simp [u₂, hwA_len]; omega
        have hv := hall u₂ hu₂_len
        have htake : (u₁ ++ u₂).take (p.eval (enc a).length) = r := by
          rw [hu₁_eq, List.append_assoc, List.take_left' hr_len]
        have hdrop : (u₁ ++ u₂).drop (p.eval (enc a).length) = w1 ++ u₂ := by
          rw [hu₁_eq, List.append_assoc, List.drop_left' hr_len]
        have hw1_t : (w1 ++ u₂).take (pW.eval (enc a).length) = w1 := List.take_left' hw1_len
        have hw2_d : (w1 ++ u₂).drop (pW.eval (enc a).length) = u₂ := List.drop_left' hw1_len
        have hu₂_t : u₂.take (pA.eval q.length) = wA := List.take_left' hwA_len
        dsimp only [VSig] at hv
        rw [htake, hdrop, hw1_t, hw2_d, hfq, Option.elim_some, hu₂_len, hu₂_t, hwA_ok] at hv
        simp only [hm_le, decide_true, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false,
          Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hV_true_imp (((hsome_FT q hfq).2 hqA).symm.trans hv.1.1)
      · have hVA1_false : VA (q, w1.take (pA.eval q.length)) = false := by
          by_contra hne
          have htrue : VA (q, w1.take (pA.eval q.length)) = true :=
            Bool.eq_true_of_not_eq_false hne
          exact hqA ((hVerA q).mpr ⟨w1.take (pA.eval q.length),
            by simp [encBits_apply, hw1_len, hm_le], htrue⟩)
        let u₂ := List.replicate (pW.eval (enc a).length) false
        have hv := hall u₂ List.length_replicate
        have htake : (u₁ ++ u₂).take (p.eval (enc a).length) = r := by
          rw [hu₁_eq, List.append_assoc, List.take_left' hr_len]
        have hdrop : (u₁ ++ u₂).drop (p.eval (enc a).length) = w1 ++ u₂ := by
          rw [hu₁_eq, List.append_assoc, List.drop_left' hr_len]
        have hw1_t : (w1 ++ u₂).take (pW.eval (enc a).length) = w1 := List.take_left' hw1_len
        dsimp only [VSig] at hv
        rw [htake, hdrop, hw1_t, hfq, Option.elim_some, hVA1_false] at hv
        simp only [Bool.and_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hV_true_imp (((hsome_FT q hfq).1 hqA).symm.trans hv.1)

/-- **Main Derandomization Theorem for `ZPP^{NP[1]}` (`oracle.tex:298, 312`)**:
`ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` under standard Lean axioms. -/
theorem ZPPWithNP1_subset_CLNonAdaptiveRoundsNP_two {α : Type} (enc : α ↪ List Bool) :
    ZPPWithNP1 enc ⊆ CLNonAdaptiveRoundsNP 2 enc := by
  classical
  intro L hL
  have hPSPACE : L ∈ PSPACE enc :=
    SigmaP_subset_PSPACE 2 (ZPPWithNP1_subset_SigmaP_two enc hL)
  obtain ⟨A, hA, p, V, prog, hppt, hval, hq1, hdec⟩ := mem_ZPPWithNP1.mp hL
  obtain ⟨pA, VA, hVA, hVerA⟩ := mem_NP.mp hA
  obtain ⟨outF, outT, firstQ, houtF, houtT, hfirstQ, hF_eq, hT_eq⟩ := extract_oneQuery_funcs hppt
  obtain ⟨pW, hpW⟩ := exists_query_witness_poly hfirstQ p pA
  let VNice0 (b : Bool) : α × List Bool → Bool := fun x =>
    let r := x.2.take (p.eval (enc x.1).length)
    let w1 := x.2.drop (p.eval (enc x.1).length)
    (firstQ (x.1, r)).elim
      (decide (outF (x.1, r) = some b))
      (fun q =>
        let m := pA.eval q.length
        decide (outT (x.1, r) = some b) && decide (m ≤ w1.length) && VA (q, w1.take m))
  have hVNice0_poly : ∀ b, ComputableInPolyTime (VNice0 b) (encPair enc encBits) encBool := by
    intro b
    let encIn := encPair enc encBits
    have hlenA : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length) encIn encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits)
    have hpA_len : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
        encIn encUnary := (ComputableInPolyTime.unary_eval p).comp hlenA
    have hr : ComputableInPolyTime (fun x : α × List Bool => x.2.take (p.eval (enc x.1).length))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hpA_len
    have hw1 : ComputableInPolyTime (fun x : α × List Bool => x.2.drop (p.eval (enc x.1).length))
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd enc encBits) hpA_len
    have har : ComputableInPolyTime
        (fun x : α × List Bool => (x.1, x.2.take (p.eval (enc x.1).length))) encIn encIn :=
      ComputableInPolyTime.prod (ComputableInPolyTime.fst enc encBits) hr
    refine ComputableInPolyTime.optionElimWithInput (hfirstQ.comp har)
      (computable_eq_some_bool (houtF.comp har) b) ?_
    let encP := encPair encIn encBits
    have hP1 : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => z.1) encP encIn :=
      ComputableInPolyTime.fst encIn encBits
    have hP2 : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => z.2) encP encBits :=
      ComputableInPolyTime.snd encIn encBits
    have hm : ComputableInPolyTime (fun z : (α × List Bool) × List Bool => pA.eval z.2.length)
        encP encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp (ComputableInPolyTime.length_bits_comp hP2)
    have hw1' := hw1.comp hP1
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' ((computable_eq_some_bool (houtT.comp har) b).comp hP1)
        (ComputableInPolyTime.unary_le' hm (ComputableInPolyTime.length_bits_comp hw1')))
      (hVA.comp (ComputableInPolyTime.prod hP2 (ComputableInPolyTime.bitsTakeWithInput hw1' hm)))
  let W0 : α × List Bool → Bool := fun x => decide (outF x = some true)
  have hW0_poly : ComputableInPolyTime W0 (encPair enc encBits) encBool :=
    computable_eq_some_bool houtF true
  obtain ⟨VYes, hVYes_poly, hVYes_ext⟩ := (hVNice0_poly true).exists_pair_bool_extension
  obtain ⟨VNo, hVNo_poly, hVNo_ext⟩ := (hVNice0_poly false).exists_pair_bool_extension
  obtain ⟨W, hW_poly, hW_ext⟩ := hW0_poly.exists_pair_bool_extension
  obtain ⟨e, Tc, hBτ, hTc⟩ := exists_derand_scale 0 p hW_poly
  let S : DerandOracleSpec :=
    { e := e
      q := 0
      p := p
      pNice := p + pW
      VYes := VYes
      VNo := VNo
      W := W
      hVYes := hVYes_poly
      hVNo := hVNo_poly
      hW := hW_poly }
  refine mem_CLNonAdaptiveRoundsNP.mpr ⟨derandOracle S, derandOracle_mem_NP S, ?_⟩
  have h1q_of_len : ∀ a (r : List Bool), r.length = p.eval (enc a).length →
      (firstQ (a, r) = none → outF (a, r) = V (a, r)) ∧
      (∀ q, firstQ (a, r) = some q →
        (q ∉ A → outF (a, r) = V (a, r)) ∧ (q ∈ A → outT (a, r) = V (a, r))) := by
    intro a r hr
    have hof : List.ofFn (BitString.ofList (p.eval (enc a).length) r) = r :=
      BitString.ofFn_ofList hr
    have hqb := hq1 a (BitString.ofList (p.eval (enc a).length) r)
    rw [hof] at hqb
    have hsp := one_query_spec A (prog (a, r)) hqb
    dsimp only at hsp
    rw [hval (a, r), ← hF_eq (a, r), ← hT_eq (a, r)] at hsp
    exact hsp
  have hNice_sound : ∀ a (b : Bool) (u : List Bool),
      u.length = (p + pW).eval (enc a).length → VNice0 b (a, u) = true →
      (b = true ↔ a ∈ L) := by
    intro a b u hu hvb
    set r := u.take (p.eval (enc a).length)
    set w1 := u.drop (p.eval (enc a).length)
    have hr_len : r.length = p.eval (enc a).length := by
      simp only [r, List.length_take, hu, Polynomial.eval_add]; omega
    obtain ⟨hnone_F, hsome_FT⟩ := h1q_of_len a r hr_len
    have hVr : V (a, r) = some b := by
      cases hfq : firstQ (a, r) with
      | none =>
        simp only [VNice0, r, hfq, Option.elim_none, decide_eq_true_eq] at hvb
        exact (hnone_F hfq).symm.trans hvb
      | some q =>
        simp only [VNice0, r, hfq, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hvb
        have hqA : q ∈ A := (hVerA q).mpr ⟨w1.take (pA.eval q.length),
          by rw [encBits_apply, List.length_take, min_eq_left hvb.1.2], hvb.2⟩
        exact ((hsome_FT q hfq).2 hqA).symm.trans hvb.1.1
    have hof : List.ofFn (BitString.ofList (p.eval (enc a).length) r) = r :=
      BitString.ofFn_ofList hr_len
    rw [← hof] at hVr
    exact (hdec a).1 _ b hVr
  refine derand_twoRound_core hPSPACE S
    (fun a ⟨u, hu, hvu⟩ => (hNice_sound a true u hu (by
      dsimp only [S] at hvu; rwa [hVYes_ext] at hvu)).mp rfl)
    (fun a ⟨u, hu, hvu⟩ haL => Bool.noConfusion
      ((hNice_sound a false u hu (by
        dsimp only [S] at hvu; rwa [hVNo_ext] at hvu)).mpr haL))
    (fun a T hNotY hNotN hhard => ?_)
  -- On non-nice inputs, every halting random tape agrees with the all-`false` branch `outF`.
  have houtF_eq_of_isSome : ∀ rFn : Fin (p.eval (enc a).length) → Bool,
      (V (a, List.ofFn rFn)).isSome = true → outF (a, List.ofFn rFn) = V (a, List.ofFn rFn) := by
    intro rFn hsome
    set r := List.ofFn rFn
    have hr_len : r.length = p.eval (enc a).length := List.length_ofFn
    obtain ⟨hnone_F, hsome_FT⟩ := h1q_of_len a r hr_len
    cases hfq : firstQ (a, r) with
    | none => exact hnone_F hfq
    | some q =>
      by_cases hqA : q ∈ A
      · exfalso
        obtain ⟨wA, hwA_len, hwA_ok⟩ := (hVerA q).mp hqA
        rw [encBits_apply] at hwA_len
        have hm_le : pA.eval q.length ≤ pW.eval (enc a).length := hpW a r q hr_len hfq
        let w1 := wA ++ List.replicate (pW.eval (enc a).length - pA.eval q.length) false
        have hw1_len : w1.length = pW.eval (enc a).length := by simp [w1, hwA_len]; omega
        have hu_len : (r ++ w1).length = (p + pW).eval (enc a).length := by
          simp [hr_len, hw1_len, Polynomial.eval_add]
        have htake : (r ++ w1).take (p.eval (enc a).length) = r := List.take_left' hr_len
        have hdrop : (r ++ w1).drop (p.eval (enc a).length) = w1 := List.drop_left' hr_len
        have hwA_take : w1.take (pA.eval q.length) = wA := List.take_left' hwA_len
        cases hVr : V (a, r) with
        | none => simp [hVr] at hsome
        | some b =>
          have houtT_eq : outT (a, r) = some b := ((hsome_FT q hfq).2 hqA).trans hVr
          cases b
          · apply hNotN
            refine ⟨r ++ w1, hu_len, ?_⟩
            dsimp only [S]
            rw [hVNo_ext]
            dsimp only [VNice0]
            rw [htake, hdrop, hfq, Option.elim_some, houtT_eq, hw1_len, hwA_take, hwA_ok]
            simp [hm_le]
          · apply hNotY
            refine ⟨r ++ w1, hu_len, ?_⟩
            dsimp only [S]
            rw [hVYes_ext]
            dsimp only [VNice0]
            rw [htake, hdrop, hfq, Option.elim_some, houtT_eq, hw1_len, hwA_take, hwA_ok]
            simp [hm_le]
      · exact (hsome_FT q hfq).1 hqA
  have hsd_eq : seedDecider (fun (u : (List Bool × List Bool) × List Bool) =>
        W (u.1.1, u.1.2 ++ u.2))
      (fun _ => nwGenSTV 81 (drB e (enc a).length) T (drSeed e (enc a).length)
        (drTau e (enc a).length - 1) (p.eval (enc a).length))
      (fun _ => drSeed e (enc a).length) (enc a, []) = decide (a ∈ L) := by
    refine hardTT_derand_seedDecider (hBτ (enc a).length) hhard
      (hTc (enc a) [] (by simp)) ?_ ?_
    · intro htrue
      have haL : a ∈ L := of_decide_eq_true htrue
      have hsub : acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) ≤
          acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
            W (u.1.1, u.1.2 ++ u.2)) (enc a, []) (p.eval (enc a).length) := by
        unfold acceptCount
        refine Finset.card_le_card fun rFn hrFn => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrFn ⊢
        have hVr : V (a, List.ofFn rFn) = some true := by
          cases h : V (a, List.ofFn rFn) with
          | none => simp [h] at hrFn
          | some b => rw [((hdec a).1 rFn b h).mpr haL]
        have hF : outF (a, List.ofFn rFn) = some true := (houtF_eq_of_isSome rFn hrFn).trans hVr
        simpa [hW_ext, W0] using hF
      have h2 := (hdec a).2
      omega
    · intro hfalse
      have haL : a ∉ L := of_decide_eq_false hfalse
      have hdisj : Disjoint
          (Finset.univ.filter fun rFn : Fin (p.eval (enc a).length) → Bool =>
            (V (a, List.ofFn rFn)).isSome = true)
          (Finset.univ.filter fun rFn : Fin (p.eval (enc a).length) → Bool =>
            W (enc a, [] ++ List.ofFn rFn) = true) := by
        rw [Finset.disjoint_left]
        intro rFn hr1 hr2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append, hW_ext, W0,
          decide_eq_true_eq] at hr1 hr2
        have hVr : V (a, List.ofFn rFn) = some false := by
          cases h : V (a, List.ofFn rFn) with
          | none => simp [h] at hr1
          | some b =>
            cases b
            · rfl
            · exact absurd (((hdec a).1 rFn true h).mp rfl) haL
        have hF : outF (a, List.ofFn rFn) = some false := (houtF_eq_of_isSome rFn hr1).trans hVr
        exact absurd (hF.symm.trans hr2) (by simp)
      have hsum : acceptCount (fun x => (V x).isSome) a (p.eval (enc a).length) +
          acceptCount (fun (u : (List Bool × List Bool) × List Bool) =>
            W (u.1.1, u.1.2 ++ u.2)) (enc a, []) (p.eval (enc a).length) ≤
          2 ^ p.eval (enc a).length := by
        unfold acceptCount
        rw [← Finset.card_union_of_disjoint hdisj]
        calc Finset.card (_ ∪ _)
            ≤ Finset.card (Finset.univ : Finset (Fin (p.eval (enc a).length) → Bool)) :=
              Finset.card_le_univ _
          _ = 2 ^ p.eval (enc a).length := by simp
      have h2 := (hdec a).2
      omega
  constructor
  · rintro ⟨y, hy, hsd⟩
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by simpa [S] using hy)
    subst hy0
    have h' : decide (a ∈ L) = true := hsd_eq.symm.trans hsd
    exact of_decide_eq_true h'
  · intro haL
    exact ⟨[], by simp [S], hsd_eq.trans (decide_eq_true haL)⟩

end ZPPNP1Derand

end Papers.arxiv_2512_09374
