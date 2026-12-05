module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16536.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Partial Function Synthesis Algorithm and Correctness (Section 3.4)

This module formalizes Algorithm 1, Proposition 1, and Remark 1 of Hozzová and Bjørner
(arXiv:2504.16536):

* **Algorithm 1** (`alg:skolem-synthesis`): state-transition semantics `SynthState`, `SynthStep`,
  `SynthRun`, and termination predicate `SynthTerminated`.
* **Proposition 1** (`prop:synthesis-correctness`):
  * Part 1 (`proposition_1_part1`): if Algorithm 1 terminates without producing `r = ⊥`, then
    `⟨C, R⟩` is a maximal partial synthesis solution satisfying conditions (3) and (4).
  * Proof invariant (`proposition_1_terminated_invariant`): every terminating run satisfies (3)
    and `(∃ y, ∀ u, Φ) → C ∨ C^⊥`.
  * Counterexample (`proposition_1_part2_counterexample`): under the Step-3 implicant contract
    (`π^∀[y] → ∀ u, Φ ∧ ¬C`), hitting `r = ⊥` does not by itself rule out a maximal solution to
    (4) (witnessed over infinite-domain EUF with `c = {a}`).
  * Sharp repair (`proposition_1_part2_exact_repaired`): when an `r = ⊥` step uses an exact
    universal projection, no maximal solution to (3)–(4) exists.
* **Remark 1** (`remark:completeness`): finite termination and completeness when existential
  projections come from a finite quantifier-free family.

## Main definitions

* `Papers.arxiv_2504_16536.SynthState` — loop state `(C, R, Φ_cur, C^⊥, hitBot)` of Algorithm 1.
* `Papers.arxiv_2504_16536.SynthStep` — single iteration of Algorithm 1 (Steps 3–6).
* `Papers.arxiv_2504_16536.SynthRun` — multi-step execution of Algorithm 1 from Step 1.
* `Papers.arxiv_2504_16536.SynthTerminated` — Step 2 termination predicate.
* `Papers.arxiv_2504_16536.ExactSynthStep` — exact-projection variant of Algorithm 1's steps.

## Main results

* `Papers.arxiv_2504_16536.proposition_1_part1` — Proposition 1 (no `r = ⊥` case).
* `Papers.arxiv_2504_16536.proposition_1_terminated_invariant` — universal invariant of
  Algorithm 1.
* `Papers.arxiv_2504_16536.proposition_1_part2_counterexample` — counterexample to literal
  Part 2 of Proposition 1 under under-approximating universal projections.
* `Papers.arxiv_2504_16536.proposition_1_part2_exact_repaired` — sharp repair of Part 2 under
  exact universal projection.
* `Papers.arxiv_2504_16536.remark_1_completeness_finite_family` — completeness for theories
  with finite QF projection pools.

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe u v u' v' w

/-! ### Algorithm 1: Partial Function Synthesis (`alg:skolem-synthesis`) -/

/-- State of Algorithm 1 (`alg:skolem-synthesis`) between iterations of Step 2. -/
structure SynthState (L_c : Language.{u, v}) (L_u : Language.{u', v'}) where
  /-- Accumulated domain condition `C`. -/
  cond : L_c.Sentence
  /-- Accumulated partial case program `R`. -/
  prog : CaseProgram L_c
  /-- Current refined specification `Φ` (updated in Step 5). -/
  curSpec : (L_c.sum L_u).Formula Unit
  /-- Disjunction `C^⊥` of projections produced when `r = ⊥` in Step 4. -/
  botCond : L_c.Sentence
  /-- Flag recording whether Step 4 ever returned `r = ⊥`. -/
  hitBot : Bool

/-- Step 1 of Algorithm 1: initialize `C := ⊥`, `R := ε`, `C^⊥ := ⊥`, `hitBot := false`. -/
def SynthState.init {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : SynthState L_c L_u where
  cond := ⊥
  prog := []
  curSpec := P.spec
  botCond := ⊥
  hitBot := false

@[simp]
theorem SynthState.init_cond {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : (SynthState.init P).cond = ⊥ := by
  rfl

@[simp]
theorem SynthState.init_prog {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : (SynthState.init P).prog = [] := by
  rfl

@[simp]
theorem SynthState.init_curSpec {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : (SynthState.init P).curSpec = P.spec := by
  rfl

@[simp]
theorem SynthState.init_botCond {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : (SynthState.init P).botCond = ⊥ := by
  rfl

@[simp]
theorem SynthState.init_hitBot {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (P : SynthProblem L_c L_u) : (SynthState.init P).hitBot = false := by
  rfl

/-- Step 2 termination condition of Algorithm 1: `∀ u, Φ ∧ ¬C` is unsatisfiable over `ℳ`. -/
def SynthTerminated {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (s : SynthState L_c L_u) : Prop :=
  ∀ M ∈ ℳ, ∀ a : M.carrier, ¬ (HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond)

theorem synthTerminated_iff {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (s : SynthState L_c L_u) :
    SynthTerminated ℳ s ↔
      ∀ M ∈ ℳ, ∀ a : M.carrier,
        ¬ (HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond) := by
  rfl

/-- One iteration (Steps 3–6) of Algorithm 1 (`alg:skolem-synthesis`). -/
inductive SynthStep {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) : SynthState L_c L_u → SynthState L_c L_u → Prop
  /-- Steps 3, 4 (realizer branch), and 6: find satisfiable QF `π^∀[y] → ∀ u, Φ ∧ ¬C`,
  find satisfiable QF `π^∃` and `r ∈ T_c` with `π^∃ → π^∀[r]`, and update
  `C := C ∨ π^∃`, `R := R | (π^∃ → r)`. -/
  | stepRealizer (s : SynthState L_c L_u)
      (piU : L_c.Formula Unit) (hpiU_qf : piU.IsQF) (hpiU_sat : IsSatFormulaY ℳ piU)
      (hpiU_imp : ∀ M ∈ ℳ, ∀ a : M.carrier, M.ModelsAt piU a →
        HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond)
      (piE : L_c.Sentence) (r : L_c.Term Empty)
      (hpiE_qf : piE.IsQF) (hpiE_sat : IsSatSentence ℳ piE)
      (hpiE_imp : ∀ M ∈ ℳ, M.ModelsSentence piE → M.ModelsAt piU (M.evalTerm r)) :
      SynthStep ℳ s
        { cond := s.cond ⊔ piE
          prog := s.prog ++ [(piE, r)]
          curSpec := s.curSpec
          botCond := s.botCond
          hitBot := s.hitBot }
  /-- Steps 3, 4 (`r = ⊥` branch), and 5: find satisfiable QF `π^∀[y] → ∀ u, Φ ∧ ¬C`,
  verify that `π^∀[y]` admits no computable realizer and find satisfiable QF `π^∃ → ∃ y, π^∀[y]`,
  and update `Φ := Φ ∧ ¬π^∃`, `C^⊥ := C^⊥ ∨ π^∃`, `hitBot := true`. -/
  | stepBot (s : SynthState L_c L_u)
      (piU : L_c.Formula Unit) (hpiU_qf : piU.IsQF) (hpiU_sat : IsSatFormulaY ℳ piU)
      (hpiU_imp : ∀ M ∈ ℳ, ∀ a : M.carrier, M.ModelsAt piU a →
        HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond)
      (hno_real : ∀ r : L_c.Term Empty, ¬ IsSatSentence ℳ (substYComp piU r))
      (piE : L_c.Sentence) (hpiE_qf : piE.IsQF) (hpiE_sat : IsSatSentence ℳ piE)
      (hpiE_ex : ∀ M ∈ ℳ, M.ModelsSentence piE → ∃ a : M.carrier, M.ModelsAt piU a) :
      SynthStep ℳ s
        { cond := s.cond
          prog := s.prog
          curSpec := s.curSpec ⊓ liftCompSentence (L_u := L_u) piE.not
          botCond := s.botCond ⊔ piE
          hitBot := true }

/-- Multi-step execution of Algorithm 1 starting from `SynthState.init P`. -/
def SynthRun {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (s : SynthState L_c L_u) : Prop :=
  Relation.ReflTransGen (SynthStep ℳ) (SynthState.init P) s

theorem synthRun_refl {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) :
    SynthRun ℳ P (SynthState.init P) :=
  Relation.ReflTransGen.refl

theorem synthRun_tail {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s₁ s₂ : SynthState L_c L_u} (hrun : SynthRun ℳ P s₁) (hstep : SynthStep ℳ s₁ s₂) :
    SynthRun ℳ P s₂ :=
  Relation.ReflTransGen.tail hrun hstep

/-! ### Invariants and Proposition 1 (`prop:synthesis-correctness`) -/

/-- Combined inductive invariant maintained by every execution of Algorithm 1. -/
structure SynthInvariant {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (s : SynthState L_c L_u) : Prop where
  /-- `C` is quantifier-free. -/
  cond_isQF : s.cond.IsQF
  /-- Every guard in `R` is quantifier-free. -/
  prog_isQF : s.prog.IsQF
  /-- `C^⊥` is quantifier-free. -/
  botCond_isQF : s.botCond.IsQF
  /-- `C` is equivalent to the disjunction of the guards in `R`. -/
  cond_iff_guards : ∀ M ∈ ℳ, M.ModelsSentence s.cond ↔ ∃ p ∈ s.prog, M.ModelsSentence p.1
  /-- Every individual branch `(c, r)` of `R` satisfies `c → ∀ u, Φ₀[r]`. -/
  branches_sound : ∀ p ∈ s.prog, ∀ M ∈ ℳ, M.ModelsSentence p.1 →
    HoldsForallUncomp M P.spec (M.evalTerm p.2)
  /-- `∀ u, Φ_cur[a]` is equivalent to `∀ u, Φ₀[a]` together with `¬C^⊥`. -/
  curSpec_iff : ∀ M ∈ ℳ, ∀ a : M.carrier,
    HoldsForallUncomp M s.curSpec a ↔
      HoldsForallUncomp M P.spec a ∧ ¬ M.ModelsSentence s.botCond
  /-- If `r = ⊥` was never hit, `C^⊥` is identically false. -/
  no_bot_cond : s.hitBot = false → ∀ M ∈ ℳ, ¬ M.ModelsSentence s.botCond

theorem synthInvariant_init {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u) :
    SynthInvariant ℳ P (SynthState.init P) where
  cond_isQF := BoundedFormula.IsQF.falsum
  prog_isQF := CaseProgram.isQF_nil
  botCond_isQF := BoundedFormula.IsQF.falsum
  cond_iff_guards := by
    intro M _
    simp [SynthState.init]
  branches_sound := by
    intro _ hp
    cases hp
  curSpec_iff := by
    intro M _ a
    simp [SynthState.init]
  no_bot_cond := by
    intro _ M _
    simp [SynthState.init]

theorem synthInvariant_step {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s₁ s₂ : SynthState L_c L_u}
    (hinv : SynthInvariant ℳ P s₁) (hstep : SynthStep ℳ s₁ s₂) :
    SynthInvariant ℳ P s₂ := by
  cases hstep with
  | stepRealizer piU _ _ hpiU_imp piE r hpiE_qf _ hpiE_imp =>
      refine
        { cond_isQF := BoundedFormula.IsQF.sup hinv.cond_isQF hpiE_qf
          prog_isQF := CaseProgram.isQF_append hinv.prog_isQF ?_
          botCond_isQF := hinv.botCond_isQF
          cond_iff_guards := ?_
          branches_sound := ?_
          curSpec_iff := hinv.curSpec_iff
          no_bot_cond := hinv.no_bot_cond }
      · rw [CaseProgram.isQF_iff]
        intro p hp
        rw [List.mem_singleton] at hp
        rw [hp]
        exact hpiE_qf
      · intro M hM
        rw [CompModel.modelsSentence_sup, hinv.cond_iff_guards M hM]
        constructor
        · rintro (⟨p, hp, hMp⟩ | hMpiE)
          · exact ⟨p, List.mem_append_left _ hp, hMp⟩
          · exact ⟨(piE, r), List.mem_append_right _ (List.mem_singleton_self _), hMpiE⟩
        · rintro ⟨p, hp, hMp⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact Or.inl ⟨p, hp, hMp⟩
          · rw [List.mem_singleton] at hp
            subst hp
            exact Or.inr hMp
      · intro p hp M hM hMp
        rcases List.mem_append.mp hp with hp | hp
        · exact hinv.branches_sound p hp M hM hMp
        · rw [List.mem_singleton] at hp
          subst hp
          have hpiU_at : M.ModelsAt piU (M.evalTerm r) := hpiE_imp M hM hMp
          have hcur := (hpiU_imp M hM (M.evalTerm r) hpiU_at).1
          exact ((hinv.curSpec_iff M hM (M.evalTerm r)).mp hcur).1
  | stepBot piU _ _ _ _ piE hpiE_qf _ _ =>
      refine
        { cond_isQF := hinv.cond_isQF
          prog_isQF := hinv.prog_isQF
          botCond_isQF := BoundedFormula.IsQF.sup hinv.botCond_isQF hpiE_qf
          cond_iff_guards := hinv.cond_iff_guards
          branches_sound := hinv.branches_sound
          curSpec_iff := ?_
          no_bot_cond := fun h => by cases h }
      intro M hM a
      have _ : Nonempty (L_u.Structure M.carrier) := nonempty_structure L_u M.carrier
      rw [holdsForallUncomp_inf_iff, holdsForallUncomp_liftCompSentence_iff,
        hinv.curSpec_iff M hM a, CompModel.modelsSentence_not, CompModel.modelsSentence_sup]
      tauto

theorem synthRun_invariant {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u} (hrun : SynthRun ℳ P s) :
    SynthInvariant ℳ P s := by
  induction hrun with
  | refl => exact synthInvariant_init ℳ P
  | tail _ hstep ih => exact synthInvariant_step ih hstep

theorem synthInvariant_satisfiesSufficientCond {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u} (hinv : SynthInvariant ℳ P s) :
    SatisfiesSufficientCond ℳ P s.cond s.prog := by
  rw [satisfiesSufficientCond_iff]
  refine ⟨hinv.cond_isQF, hinv.prog_isQF, fun M hM hMC => ?_⟩
  rw [programRealizesSpec_iff]
  intro d
  have hcov : ∃ p ∈ s.prog, M.ModelsSentence p.1 := (hinv.cond_iff_guards M hM).mp hMC
  exact CaseProgram.eval_satisfies_of_guards M s.prog
    (fun a => HoldsForallUncomp M P.spec a)
    (fun p hp hMp => hinv.branches_sound p hp M hM hMp) hcov d

/-- **Proposition 1 (Proof Invariant, `prop:synthesis-correctness`)**:
whenever Algorithm 1 terminates with state `s = ⟨C, R, …⟩`, `⟨C, R⟩` satisfies the sufficient
condition (3) `C → Φ[R]`, and `(∃ y, ∀ u, Φ) → C ∨ C^⊥` holds over `ℳ`. -/
theorem proposition_1_terminated_invariant {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u}
    (hrun : SynthRun ℳ P s) (hterm : SynthTerminated ℳ s) :
    SatisfiesSufficientCond ℳ P s.cond s.prog ∧
      ∀ M ∈ ℳ, (∃ a : M.carrier, HoldsForallUncomp M P.spec a) →
        M.ModelsSentence (s.cond ⊔ s.botCond) := by
  have hinv := synthRun_invariant hrun
  refine ⟨synthInvariant_satisfiesSufficientCond hinv, fun M hM ⟨a, ha⟩ => ?_⟩
  rw [CompModel.modelsSentence_sup]
  by_contra hneither
  push Not at hneither
  have hcur : HoldsForallUncomp M s.curSpec a :=
    (hinv.curSpec_iff M hM a).mpr ⟨ha, hneither.2⟩
  exact hterm M hM a ⟨hcur, hneither.1⟩

/-- **Proposition 1, Part 1 (`prop:synthesis-correctness`)**:
if Algorithm 1 terminates with `⟨C, R⟩` and never produced `r = ⊥` in Step 4, then `⟨C, R⟩` is a
maximal solution for the partial function synthesis problem (satisfying both (3) and (4)). -/
theorem proposition_1_part1 {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u}
    (hrun : SynthRun ℳ P s) (hterm : SynthTerminated ℳ s) (hnoBot : s.hitBot = false) :
    IsPartialSolution ℳ P s.cond s.prog := by
  have hinv := synthRun_invariant hrun
  obtain ⟨hsuf, hmax⟩ := proposition_1_terminated_invariant hrun hterm
  rw [isPartialSolution_iff, satisfiesMaximalCond_iff]
  refine ⟨hsuf, fun M hM hex => ?_⟩
  rcases (CompModel.modelsSentence_sup M s.cond s.botCond).mp (hmax M hM hex) with hC | hB
  · exact hC
  · exact absurd hB (hinv.no_bot_cond hnoBot M hM)

/-! ### Counterexample and Sharp Repair for Proposition 1, Part 2 -/

/-- Single-constant computable signature `{a}` used for the Proposition 1 Part 2 counterexample. -/
@[expose]
def singleConstLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- The constant symbol `a` as a closed term in `singleConstLang`. -/
def singleConstTermA : singleConstLang.Term Empty :=
  Term.func (l := 0) () Fin.elim0

/-- **Counterexample to the literal second sentence of Proposition 1
(`prop:synthesis-correctness`)**:
over infinite-domain EUF with computable signature `{a}` and `u = ∅`, the specification
`Φ[y] := (y ≃ a) ∨ (y ≄ a)` admits the total maximal solution `⟨⊤, [⊤ → a]⟩`, yet Algorithm 1
has a valid terminating run that hits `r = ⊥` in Step 4 (by choosing the under-approximating
implicant `π^∀[y] := y ≄ a` in Step 3) and terminates with `⟨⊥, []⟩`. -/
theorem proposition_1_part2_counterexample :
    let ℳ := infiniteModels.{0, 0, 0} singleConstLang
    let yTerm : (singleConstLang.sum Language.empty).Term Unit := Term.var ()
    let aTerm : (singleConstLang.sum Language.empty).Term Unit :=
      (LHom.sumInl : singleConstLang →ᴸ singleConstLang.sum Language.empty).onTerm
        (singleConstTermA.relabel Empty.elim)
    let Φ : (singleConstLang.sum Language.empty).Formula Unit :=
      (yTerm.equal aTerm) ⊔ (yTerm.equal aTerm).not
    let hΦ : Φ.IsQF :=
      BoundedFormula.IsQF.sup
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
        (BoundedFormula.IsQF.imp
          (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
          BoundedFormula.IsQF.falsum)
    let P : SynthProblem singleConstLang Language.empty := ⟨Φ, hΦ⟩
    IsPartialSolution ℳ P ⊤ (CaseProgram.single singleConstTermA) ∧
      ∃ s : SynthState singleConstLang Language.empty,
        SynthRun ℳ P s ∧ SynthTerminated ℳ s ∧ s.hitBot = true ∧
          s.cond = ⊥ ∧ s.prog = [] := by
  intro ℳ yTerm aTerm Φ hΦ P
  have hPhi_all : ∀ (M : CompModel.{0, 0, 0} singleConstLang) (a : M.carrier),
      HoldsForallUncomp M Φ a := by
    intro M a
    rw [holdsForallUncomp_iff]
    intro su
    rw [holdsWithUncomp_iff]
    let _ : Language.empty.Structure M.carrier := su
    change BoundedFormula.Realize ((yTerm.equal aTerm) ⊔ (yTerm.equal aTerm).not)
      (fun _ => a) default
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_not]
    exact em _
  have hsol : IsPartialSolution ℳ P ⊤ (CaseProgram.single singleConstTermA) := by
    rw [isPartialSolution_iff, satisfiesSufficientCond_iff, satisfiesMaximalCond_iff]
    refine ⟨⟨BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum,
      CaseProgram.isQF_single singleConstTermA, fun M _ _ => ?_⟩,
      fun M _ _ => (CompModel.modelsSentence_top M).mpr trivial⟩
    rw [programRealizesSpec_iff]
    intro d
    exact hPhi_all M _
  let aTermC : singleConstLang.Term Unit :=
    singleConstTermA.relabel (Empty.elim : Empty → Unit)
  let piU : singleConstLang.Formula Unit :=
    ((Term.var () : singleConstLang.Term Unit).equal aTermC).not
  have hpiU_qf : piU.IsQF :=
    BoundedFormula.IsQF.imp
      (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
      BoundedFormula.IsQF.falsum
  let natStruc : singleConstLang.Structure ℕ :=
    { funMap := fun {n} f _ => match n, f with | 0, () => (0 : ℕ)
      RelMap := fun {n} r => PEmpty.elim r }
  let Mnat : CompModel.{0, 0, 0} singleConstLang :=
    { carrier := ℕ, nonempty := ⟨0⟩, struc := natStruc }
  have hMnat_inf : Mnat ∈ ℳ := (mem_infiniteModels_iff Mnat).mpr (inferInstanceAs (Infinite ℕ))
  have hpiU_real : ∀ (M : CompModel.{0, 0, 0} singleConstLang) (a : M.carrier),
      M.ModelsAt piU a ↔ a ≠ M.evalTerm singleConstTermA := by
    intro M a
    rw [CompModel.modelsAt_iff, CompModel.evalTerm_eq]
    simp only [piU, aTermC, Formula.Realize, Term.equal, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl]
    have hcomp : ((fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit)) = Empty.elim := by
      funext e
      exact Empty.elim e
    rw [hcomp]
    rfl
  have hpiU_sat : IsSatFormulaY ℳ piU := by
    rw [isSatFormulaY_iff]
    refine ⟨Mnat, hMnat_inf, (1 : ℕ), (hpiU_real Mnat 1).mpr ?_⟩
    rw [CompModel.evalTerm_eq]
    change (1 : ℕ) ≠ (0 : ℕ)
    omega
  have hno_real : ∀ r : singleConstLang.Term Empty, ¬ IsSatSentence ℳ (substYComp piU r) := by
    intro r hsat
    rw [isSatSentence_iff] at hsat
    obtain ⟨M, _, hMr⟩ := hsat
    have hr_eq : r = singleConstTermA := by
      cases r with
      | var e => exact Empty.elim e
      | func f ts =>
          cases ‹ℕ› with
          | zero =>
              cases f
              have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
              subst hts
              rfl
          | succ _ => exact PEmpty.elim f
    subst hr_eq
    have hne := (hpiU_real M (M.evalTerm singleConstTermA)).mp
      ((modelsSentence_substYComp_iff M piU singleConstTermA).mp hMr)
    exact hne rfl
  have htop_qf : (⊤ : singleConstLang.Sentence).IsQF :=
    BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  have htop_sat : IsSatSentence ℳ (⊤ : singleConstLang.Sentence) := by
    rw [isSatSentence_iff]
    exact ⟨Mnat, hMnat_inf, (CompModel.modelsSentence_top Mnat).mpr trivial⟩
  have htop_ex : ∀ M ∈ ℳ, M.ModelsSentence (⊤ : singleConstLang.Sentence) →
      ∃ a : M.carrier, M.ModelsAt piU a := by
    intro M hM _
    have _ : Infinite M.carrier := (mem_infiniteModels_iff M).mp hM
    obtain ⟨a, ha⟩ :=
      Infinite.exists_notMem_finset ({M.evalTerm singleConstTermA} : Finset M.carrier)
    exact ⟨a, (hpiU_real M a).mpr (by simpa using ha)⟩
  have hstep : SynthStep ℳ (SynthState.init P)
      { cond := ⊥
        prog := []
        curSpec := P.spec ⊓
          liftCompSentence (L_u := Language.empty) (⊤ : singleConstLang.Sentence).not
        botCond := ⊥ ⊔ ⊤
        hitBot := true } :=
    SynthStep.stepBot (SynthState.init P) piU hpiU_qf hpiU_sat
      (fun M _ a _ => ⟨hPhi_all M a, by simp [SynthState.init]⟩)
      hno_real ⊤ htop_qf htop_sat htop_ex
  refine ⟨hsol, _, Relation.ReflTransGen.single hstep, ?_, rfl, rfl, rfl⟩
  intro M _ a ⟨hcur, _⟩
  have _ : Nonempty (Language.empty.Structure M.carrier) :=
    nonempty_structure Language.empty M.carrier
  have hnotTop := ((holdsForallUncomp_inf_iff M _ _ a).mp hcur).2
  have hnotTop' := (holdsForallUncomp_liftCompSentence_iff M
    (⊤ : singleConstLang.Sentence).not a).mp hnotTop
  simp at hnotTop'

/-- Exact-projection variant of Algorithm 1's `r = ⊥` step: the universal projection `π^∀[y]`
is equivalent (not merely an implicant) to `∀ u, Φ_cur ∧ ¬C` over `ℳ`. -/
inductive ExactSynthStep {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) : SynthState L_c L_u → SynthState L_c L_u → Prop
  /-- Standard realizer step (identical to `SynthStep.stepRealizer`). -/
  | stepRealizer (s : SynthState L_c L_u)
      (piU : L_c.Formula Unit) (hpiU_qf : piU.IsQF) (hpiU_sat : IsSatFormulaY ℳ piU)
      (hpiU_imp : ∀ M ∈ ℳ, ∀ a : M.carrier, M.ModelsAt piU a →
        HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond)
      (piE : L_c.Sentence) (r : L_c.Term Empty)
      (hpiE_qf : piE.IsQF) (hpiE_sat : IsSatSentence ℳ piE)
      (hpiE_imp : ∀ M ∈ ℳ, M.ModelsSentence piE → M.ModelsAt piU (M.evalTerm r)) :
      ExactSynthStep ℳ s
        { cond := s.cond ⊔ piE
          prog := s.prog ++ [(piE, r)]
          curSpec := s.curSpec
          botCond := s.botCond
          hitBot := s.hitBot }
  /-- Exact `r = ⊥` step: `π^∀[y] ↔ (∀ u, Φ_cur[y]) ∧ ¬C` over `ℳ`, `π^∀[y]` has no computable
  realizer, and satisfiable QF `π^∃ → ∃ y, π^∀[y]`. -/
  | stepBotExact (s : SynthState L_c L_u)
      (piU : L_c.Formula Unit) (hpiU_qf : piU.IsQF) (hpiU_sat : IsSatFormulaY ℳ piU)
      (hpiU_iff : ∀ M ∈ ℳ, ∀ a : M.carrier, M.ModelsAt piU a ↔
        HoldsForallUncomp M s.curSpec a ∧ ¬ M.ModelsSentence s.cond)
      (hno_real : ∀ r : L_c.Term Empty, ¬ IsSatSentence ℳ (substYComp piU r))
      (piE : L_c.Sentence) (hpiE_qf : piE.IsQF) (hpiE_sat : IsSatSentence ℳ piE)
      (hpiE_ex : ∀ M ∈ ℳ, M.ModelsSentence piE → ∃ a : M.carrier, M.ModelsAt piU a) :
      ExactSynthStep ℳ s
        { cond := s.cond
          prog := s.prog
          curSpec := s.curSpec ⊓ liftCompSentence (L_u := L_u) piE.not
          botCond := s.botCond ⊔ piE
          hitBot := true }

/-- Multi-step execution of Algorithm 1 with exact `r = ⊥` projections. -/
def ExactSynthRun {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (s : SynthState L_c L_u) : Prop :=
  Relation.ReflTransGen (ExactSynthStep ℳ) (SynthState.init P) s

theorem exactSynthStep_to_synthStep {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {s₁ s₂ : SynthState L_c L_u}
    (h : ExactSynthStep ℳ s₁ s₂) : SynthStep ℳ s₁ s₂ := by
  cases h with
  | stepRealizer piU h1 h2 h3 piE r h4 h5 h6 =>
      exact SynthStep.stepRealizer s₁ piU h1 h2 h3 piE r h4 h5 h6
  | stepBotExact piU h1 h2 h3 h4 piE h5 h6 h7 =>
      exact SynthStep.stepBot s₁ piU h1 h2 (fun M hM a ha => (h3 M hM a).mp ha) h4 piE h5 h6 h7

theorem exactSynthRun_to_synthRun {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u} (h : ExactSynthRun ℳ P s) : SynthRun ℳ P s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (exactSynthStep_to_synthStep hstep)

/-- **Sharp Repair of Proposition 1, Part 2 (`prop:synthesis-correctness`)**:
if a terminating exact-projection run of Algorithm 1 hits `r = ⊥`, then:
1. the returned pair `⟨s.cond, s.prog⟩` still satisfies the sufficient condition (3), and
2. there is NO maximal partial synthesis solution `⟨C', R'⟩` with `R' ≠ []` (and if `L_c` has at
   least one closed term, no maximal solution `⟨C', R'⟩` at all). -/
theorem proposition_1_part2_exact_repaired {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    {ℳ : ModelClass.{u, v, w} L_c} {P : SynthProblem L_c L_u}
    {s : SynthState L_c L_u}
    (hrun : ExactSynthRun ℳ P s) (hterm : SynthTerminated ℳ s) (hhit : s.hitBot = true) :
    SatisfiesSufficientCond ℳ P s.cond s.prog ∧
      (∀ C' R', R' ≠ [] → ¬ IsPartialSolution ℳ P C' R') ∧
      (Nonempty (L_c.Term Empty) → ∀ C' R', ¬ IsPartialSolution ℳ P C' R') := by
  have hsuf := (proposition_1_terminated_invariant (exactSynthRun_to_synthRun hrun) hterm).1
  have hex_witness :
      ∃ M ∈ ℳ, (∃ a : M.carrier, HoldsForallUncomp M P.spec a) ∧
        ∀ r : L_c.Term Empty, ¬ HoldsForallUncomp M P.spec (M.evalTerm r) := by
    clear hterm hsuf
    induction hrun with
    | refl =>
        simp [SynthState.init] at hhit
    | @tail s₁ s₂ hrun₁ hstep ih =>
        cases hstep with
        | stepRealizer _ _ _ _ _ _ _ _ _ =>
            exact ih hhit
        | stepBotExact piU _ _ hpiU_iff hno_real piE _ hpiE_sat hpiE_ex =>
            have hinv₁ := synthRun_invariant (exactSynthRun_to_synthRun hrun₁)
            rw [isSatSentence_iff] at hpiE_sat
            obtain ⟨M, hM, hMpiE⟩ := hpiE_sat
            obtain ⟨a, ha_piU⟩ := hpiE_ex M hM hMpiE
            obtain ⟨hcur_a, hnotC⟩ := (hpiU_iff M hM a).mp ha_piU
            obtain ⟨hP_a, hnotBot⟩ := (hinv₁.curSpec_iff M hM a).mp hcur_a
            refine ⟨M, hM, ⟨a, hP_a⟩, fun r hr => ?_⟩
            have hcur_r : HoldsForallUncomp M s₁.curSpec (M.evalTerm r) :=
              (hinv₁.curSpec_iff M hM (M.evalTerm r)).mpr ⟨hr, hnotBot⟩
            have hpiU_r : M.ModelsAt piU (M.evalTerm r) :=
              (hpiU_iff M hM (M.evalTerm r)).mpr ⟨hcur_r, hnotC⟩
            apply hno_real r
            rw [isSatSentence_iff]
            exact ⟨M, hM, (modelsSentence_substYComp_iff M piU r).mpr hpiU_r⟩
  obtain ⟨M, hM, hex, hnoreal⟩ := hex_witness
  refine ⟨hsuf, ?_, ?_⟩
  · intro C' R' hRne hsol
    rw [isPartialSolution_iff, satisfiesSufficientCond_iff, satisfiesMaximalCond_iff] at hsol
    have hMC' : M.ModelsSentence C' := hsol.2 M hM hex
    obtain ⟨d⟩ := M.nonempty
    have hreal : HoldsForallUncomp M P.spec (CaseProgram.eval M R' d) :=
      (programRealizesSpec_iff M P.spec R').mp (hsol.1.2.2 M hM hMC') d
    obtain ⟨p, _, hpval⟩ := CaseProgram.eval_mem_terms M R' hRne d
    rw [hpval] at hreal
    exact hnoreal p.2 hreal
  · rintro ⟨r₀⟩ C' R' hsol
    rw [isPartialSolution_iff, satisfiesSufficientCond_iff, satisfiesMaximalCond_iff] at hsol
    have hMC' : M.ModelsSentence C' := hsol.2 M hM hex
    by_cases hRne : R' = []
    · subst hRne
      have hreal : HoldsForallUncomp M P.spec (CaseProgram.eval M [] (M.evalTerm r₀)) :=
        (programRealizesSpec_iff M P.spec []).mp (hsol.1.2.2 M hM hMC') (M.evalTerm r₀)
      rw [CaseProgram.eval_nil] at hreal
      exact hnoreal r₀ hreal
    · obtain ⟨d⟩ := M.nonempty
      have hreal : HoldsForallUncomp M P.spec (CaseProgram.eval M R' d) :=
        (programRealizesSpec_iff M P.spec R').mp (hsol.1.2.2 M hM hMC') d
      obtain ⟨p, _, hpval⟩ := CaseProgram.eval_mem_terms M R' hRne d
      rw [hpval] at hreal
      exact hnoreal p.2 hreal

/-- **Unconditional non-degenerate joint non-vacuity witness for
`proposition_1_part2_exact_repaired`**:
over `singleConstLang` (`Σ_c = {a}`, `Σ_u = ∅`) and `infiniteModels singleConstLang` with
specification `Φ[y] := y ≄ a`, an exact 1-step `ExactSynthRun` hits `r = ⊥` with `π^∃ = ⊤`
and terminates (`SynthTerminated`), confirming that all hypotheses of
`proposition_1_part2_exact_repaired` hold jointly on a genuine non-trivial model class. -/
theorem proposition_1_part2_exact_witness :
    let ℳ := infiniteModels.{0, 0, 0} singleConstLang
    let aTermC : singleConstLang.Term Unit :=
      singleConstTermA.relabel (Empty.elim : Empty → Unit)
    let phi : (singleConstLang.sum Language.empty).Formula Unit :=
      ((Term.var () : (singleConstLang.sum Language.empty).Term Unit).equal
        ((LHom.sumInl : singleConstLang →ᴸ singleConstLang.sum Language.empty).onTerm aTermC)).not
    let hphi : phi.IsQF :=
      BoundedFormula.IsQF.imp
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
        BoundedFormula.IsQF.falsum
    let P : SynthProblem singleConstLang Language.empty := ⟨phi, hphi⟩
    ∃ s : SynthState singleConstLang Language.empty,
      ExactSynthRun ℳ P s ∧ SynthTerminated ℳ s ∧ s.hitBot = true := by
  intro ℳ aTermC phi hphi P
  let phiC : singleConstLang.Formula Unit :=
    ((Term.var () : singleConstLang.Term Unit).equal aTermC).not
  have hphiC : phiC.IsQF :=
    BoundedFormula.IsQF.imp
      (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
      BoundedFormula.IsQF.falsum
  have hphiC_real : ∀ (M : CompModel.{0, 0, 0} singleConstLang) (a : M.carrier),
      M.ModelsAt phiC a ↔ a ≠ M.evalTerm singleConstTermA := by
    intro M a
    rw [CompModel.modelsAt_iff, CompModel.evalTerm_eq]
    simp only [phiC, aTermC, Formula.Realize, Term.equal, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl]
    have hcomp : ((fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit)) = Empty.elim :=
      funext fun e => Empty.elim e
    rw [hcomp]; rfl
  have hphi_iff : ∀ (M : CompModel.{0, 0, 0} singleConstLang) (a : M.carrier),
      HoldsForallUncomp M phi a ↔ a ≠ M.evalTerm singleConstTermA := by
    intro M a
    have hreal_su : ∀ (su : Language.empty.Structure M.carrier),
        HoldsWithUncomp M su phi a ↔ a ≠ M.evalTerm singleConstTermA := by
      intro su
      rw [holdsWithUncomp_iff, CompModel.evalTerm_eq]
      let _ : Language.empty.Structure M.carrier := su
      change BoundedFormula.Realize phi (fun _ => a) default ↔ _
      simp only [phi, aTermC, Term.equal, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, LHom.realize_onTerm, Term.realize_relabel,
        Sum.elim_comp_inl]
      have hcomp : ((fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit)) = Empty.elim :=
        funext fun e => Empty.elim e
      rw [hcomp]; rfl
    rw [holdsForallUncomp_iff]
    constructor
    · intro h
      obtain ⟨su⟩ := nonempty_structure Language.empty M.carrier
      exact (hreal_su su).mp (h su)
    · intro ha su
      exact (hreal_su su).mpr ha
  have hterm_eq_a : ∀ r : singleConstLang.Term Empty, r = singleConstTermA := by
    intro r
    cases r with
    | var e => exact Empty.elim e
    | func f ts =>
        cases ‹ℕ› with
        | zero =>
            cases f
            have hts : ts = Fin.elim0 := funext fun i => Fin.elim0 i
            subst hts; rfl
        | succ _ => exact PEmpty.elim f
  let natStruc : singleConstLang.Structure ℕ :=
    { funMap := fun {n} f _ => match n, f with | 0, () => (0 : ℕ)
      RelMap := fun {n} r => PEmpty.elim r }
  let Mnat : CompModel.{0, 0, 0} singleConstLang :=
    { carrier := ℕ, nonempty := ⟨0⟩, struc := natStruc }
  have hMnat_inf : Mnat ∈ ℳ := (mem_infiniteModels_iff Mnat).mpr (inferInstanceAs (Infinite ℕ))
  have htop_qf : (⊤ : singleConstLang.Sentence).IsQF :=
    BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  have hstep : ExactSynthStep ℳ (SynthState.init P)
      { cond := ⊥
        prog := []
        curSpec := P.spec ⊓
          liftCompSentence (L_u := Language.empty) (⊤ : singleConstLang.Sentence).not
        botCond := ⊥ ⊔ ⊤
        hitBot := true } := by
    refine ExactSynthStep.stepBotExact (SynthState.init P) phiC hphiC ?_ ?_ ?_ ⊤ htop_qf ?_ ?_
    · rw [isSatFormulaY_iff]
      refine ⟨Mnat, hMnat_inf, (1 : ℕ), (hphiC_real Mnat 1).mpr ?_⟩
      rw [CompModel.evalTerm_eq]
      change (1 : ℕ) ≠ 0; decide
    · intro M _ a
      rw [hphiC_real, SynthState.init_curSpec, SynthState.init_cond,
        CompModel.modelsSentence_bot, not_false_eq_true, and_true, hphi_iff]
    · intro r hsat
      rw [isSatSentence_iff] at hsat
      obtain ⟨M, _, hM⟩ := hsat
      have h1 := (modelsSentence_substYComp_iff M phiC r).mp hM
      rw [hphiC_real, hterm_eq_a r] at h1
      exact h1 rfl
    · rw [isSatSentence_iff]
      exact ⟨Mnat, hMnat_inf, (CompModel.modelsSentence_top Mnat).mpr trivial⟩
    · intro M hM _
      have _ : Infinite M.carrier := (mem_infiniteModels_iff M).mp hM
      obtain ⟨a, ha⟩ :=
        Infinite.exists_notMem_finset ({M.evalTerm singleConstTermA} : Finset M.carrier)
      exact ⟨a, (hphiC_real M a).mpr (by simpa using ha)⟩
  refine ⟨_, Relation.ReflTransGen.single hstep, ?_, rfl⟩
  rw [synthTerminated_iff]
  intro M _ a ⟨hcur, _⟩
  have _ : Nonempty (Language.empty.Structure M.carrier) :=
    nonempty_structure Language.empty M.carrier
  have hnotTop := ((holdsForallUncomp_inf_iff M _ _ a).mp hcur).2
  have hnotTop' := (holdsForallUncomp_liftCompSentence_iff M
    (⊤ : singleConstLang.Sentence).not a).mp hnotTop
  simp at hnotTop'

/-! ### Remark 1 (`remark:completeness`): Completeness under Finite Projection Families -/

/-- **Remark 1 (`remark:completeness`)**:
if every iteration of Algorithm 1 produces a realizer projection `π^∃` drawn from a finite pool
`pool : Finset L_c.Sentence` (as in theories admitting finite quantifier elimination / finite MBP
families), then any chain of `stepRealizer` steps has length at most `pool.card`. In particular,
given a step oracle that produces a `stepRealizer` step from `pool` whenever `s` is not
terminated, Algorithm 1 terminates in at most `pool.card` steps with a maximal partial solution. -/
theorem remark_1_completeness_finite_family {L_c : Language.{u, v}} {L_u : Language.{u', v'}}
    (ℳ : ModelClass.{u, v, w} L_c) (P : SynthProblem L_c L_u)
    (pool : Finset L_c.Sentence)
    (oracle : ∀ s : SynthState L_c L_u,
      SynthRun ℳ P s → s.hitBot = false → ¬ SynthTerminated ℳ s →
      ∃ piE ∈ pool, ∃ r : L_c.Term Empty, ∃ s',
        SynthStep ℳ s s' ∧ s'.cond = s.cond ⊔ piE ∧ s'.prog = s.prog ++ [(piE, r)] ∧
        s'.hitBot = false ∧ IsSatSentence ℳ piE ∧
        ∀ M ∈ ℳ, M.ModelsSentence piE → ¬ M.ModelsSentence s.cond) :
    ∃ s : SynthState L_c L_u,
      SynthRun ℳ P s ∧ SynthTerminated ℳ s ∧ IsPartialSolution ℳ P s.cond s.prog := by
  classical
  let remaining (s : SynthState L_c L_u) : Finset L_c.Sentence :=
    pool.filter (fun φ => ¬ ∀ M ∈ ℳ, M.ModelsSentence φ → M.ModelsSentence s.cond)
  suffices h : ∀ (k : ℕ) (s : SynthState L_c L_u),
      SynthRun ℳ P s → s.hitBot = false → (remaining s).card ≤ k →
      ∃ s', SynthRun ℳ P s' ∧ SynthTerminated ℳ s' ∧ s'.hitBot = false by
    obtain ⟨s', hrun, hterm, hnb⟩ :=
      h pool.card (SynthState.init P) Relation.ReflTransGen.refl rfl (Finset.card_filter_le _ _)
    exact ⟨s', hrun, hterm, proposition_1_part1 hrun hterm hnb⟩
  intro k
  induction k with
  | zero =>
      intro s hrun hnb hcard
      by_cases hterm : SynthTerminated ℳ s
      · exact ⟨s, hrun, hterm, hnb⟩
      · obtain ⟨piE, hpiE_pool, _, _, _, _, _, _, hpiE_sat, hpiE_disj⟩ := oracle s hrun hnb hterm
        rw [isSatSentence_iff] at hpiE_sat
        have hmem : piE ∈ remaining s := by
          refine Finset.mem_filter.mpr ⟨hpiE_pool, fun himp => ?_⟩
          obtain ⟨M, hM, hMpiE⟩ := hpiE_sat
          exact hpiE_disj M hM hMpiE (himp M hM hMpiE)
        have hpos : 0 < (remaining s).card := Finset.card_pos.mpr ⟨piE, hmem⟩
        omega
  | succ k ih =>
      intro s hrun hnb hcard
      by_cases hterm : SynthTerminated ℳ s
      · exact ⟨s, hrun, hterm, hnb⟩
      · obtain ⟨piE, hpiE_pool, _, s', hstep, hcond', _, hnb', hpiE_sat, hpiE_disj⟩ :=
          oracle s hrun hnb hterm
        rw [isSatSentence_iff] at hpiE_sat
        have hmem : piE ∈ remaining s := by
          refine Finset.mem_filter.mpr ⟨hpiE_pool, fun himp => ?_⟩
          obtain ⟨M, hM, hMpiE⟩ := hpiE_sat
          exact hpiE_disj M hM hMpiE (himp M hM hMpiE)
        have hnotmem' : piE ∉ remaining s' := by
          intro hmem'
          have hnotimp := (Finset.mem_filter.mp hmem').2
          apply hnotimp
          intro M _ hMpiE
          rw [hcond', CompModel.modelsSentence_sup]
          exact Or.inr hMpiE
        have hsub : remaining s' ⊆ (remaining s).erase piE := by
          intro φ hφ
          have ⟨hφ_pool, hφ_notimp'⟩ := Finset.mem_filter.mp hφ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hφ_pool, fun himp => ?_⟩⟩
          · intro hEq
            subst hEq
            exact hnotmem' hφ
          · apply hφ_notimp'
            intro M hM hMφ
            rw [hcond', CompModel.modelsSentence_sup]
            exact Or.inl (himp M hM hMφ)
        have hcard' : (remaining s').card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem] at h1
          omega
        exact ih s' (Relation.ReflTransGen.tail hrun hstep) hnb' hcard'

end Papers.arxiv_2504_16536
