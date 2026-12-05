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

public import Papers.arxiv_2504_16536.SynthesisAlgorithm

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Worked Synthesis Examples from Section 3 (Examples 1–5)

This module verifies all worked synthesis examples in Section 3 of Hozzová and Bjørner
(arXiv:2504.16536):

* **Example 1** (`ex:running1`, 2-knapsack): optimality of the 4-branch `case` realizer.
* **Section 3.2** (half of an even integer): unrealizability without uncomputables vs.
  total realizability with an uncomputable witness `u`.
* **Example 2** (`ex:workshop-spec`) and **Example 5** (`ex:workshop`): total realizer
  `case Sun : A; default : V` and explicit 3-step Algorithm 1 execution trace.
* **Example 3** (`ex:qy_or_aby`): maximal partial solution `⟨a ≃ b, a⟩` for `q(y) ∨ a ≃ b ≃ y`,
  non-existence of any maximal QF partial solution for `p(u) ∨ a ≃ b ≃ y`, and strictness of
  `(p(a) ∧ p(b)) ∨ a ≃ b`.
* **Example 4** (`ex:no-finite-qf-interpolant`): characterization and non-existence of any
  finite quantifier-free uniform interpolant over LIA + `{p, a, b}`.

## Main results

* `Papers.arxiv_2504_16536.example_1_knapsack_realizer`
* `Papers.arxiv_2504_16536.section_3_2_half_of_even`
* `Papers.arxiv_2504_16536.example_2_workshop_total`
* `Papers.arxiv_2504_16536.example_5_workshop_algorithm1_run`
* `Papers.arxiv_2504_16536.example_3_qy_or_aby_solution`
* `Papers.arxiv_2504_16536.example_3_pu_no_maximal_solution`
* `Papers.arxiv_2504_16536.example_4_no_finite_qf_interpolant`

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe w

/-! ### Example 1 (`ex:running1`, 2-knapsack) and Section 3.2 -/

/-- Valid pick predicate `φ[y₁, y₂]` from Example 1 (`ex:running1`, 2-knapsack). -/
def knapsackValidPick (w₁ w₂ c y₁ y₂ : ℤ) : Prop :=
  (y₁ = 0 ∨ y₁ = w₁) ∧ (y₂ = 0 ∨ y₂ = w₂) ∧ y₁ + y₂ ≤ c

/-- The 4-branch `case` realizer from Example 1 (`ex:running1`, lines 310–315). -/
def knapsackRealizer (w₁ w₂ c : ℤ) : ℤ × ℤ :=
  if w₁ + w₂ ≤ c then (w₁, w₂)
  else if w₁ ≤ c ∧ (w₁ ≥ w₂ ∨ w₂ > c) then (w₁, 0)
  else if w₂ ≤ c ∧ (w₂ > w₁ ∨ w₁ > c) then (0, w₂)
  else (0, 0)

/-- **Example 1 (`ex:running1`, 2-knapsack)**:
for all non-negative weights `w₁, w₂` and capacity `c`, `knapsackRealizer w₁ w₂ c` is a valid
pick whose total weight is maximal among all valid picks `(u₁, u₂)`. -/
theorem example_1_knapsack_realizer (w₁ w₂ c : ℤ)
    (hc : 0 ≤ c) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    let y := knapsackRealizer w₁ w₂ c
    knapsackValidPick w₁ w₂ c y.1 y.2 ∧
      ∀ u₁ u₂ : ℤ, knapsackValidPick w₁ w₂ c u₁ u₂ → u₁ + u₂ ≤ y.1 + y.2 := by
  dsimp only [knapsackRealizer, knapsackValidPick]
  split_ifs with h1 h2 h3
  · refine ⟨⟨Or.inr rfl, Or.inr rfl, h1⟩, fun u₁ u₂ ⟨hu₁, hu₂, _⟩ => ?_⟩
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> omega
  · refine ⟨⟨Or.inr rfl, Or.inl rfl, by omega⟩, fun u₁ u₂ ⟨hu₁, hu₂, hsum⟩ => ?_⟩
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> omega
  · refine ⟨⟨Or.inl rfl, Or.inr rfl, by omega⟩, fun u₁ u₂ ⟨hu₁, hu₂, hsum⟩ => ?_⟩
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> omega
  · refine ⟨⟨Or.inl rfl, Or.inl rfl, by omega⟩, fun u₁ u₂ ⟨hu₁, hu₂, hsum⟩ => ?_⟩
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> omega

/-- **Section 3.2 (Expressivity of Uncomputables, lines 328–329)**:
over `ℤ`, `2 * y = x` has no total solution, whereas `2 * u = x → 2 * y = x` (with uncomputable
`u`) has the total solution `x / 2`. -/
theorem section_3_2_half_of_even :
    (¬ ∃ f : ℤ → ℤ, ∀ x : ℤ, 2 * f x = x) ∧
      ∃ f : ℤ → ℤ, ∀ x u : ℤ, 2 * u = x → 2 * f x = x := by
  refine ⟨?_, ⟨fun x => x / 2, fun x u hu => by dsimp only; omega⟩⟩
  rintro ⟨f, hf⟩
  have h1 := hf 1
  omega

/-! ### Example 2 (`ex:workshop-spec`) and Example 5 (`ex:workshop`) -/

/-- Computable constants `A, V` for the Workshop specification. -/
inductive WorkshopConst : Type
  | A | V
  deriving DecidableEq

/-- 0-ary predicates `Sun, Mon` in the Workshop specification. -/
inductive WorkshopPred : Type
  | Sun | Mon
  deriving DecidableEq

/-- Computable language for the Workshop problem (`A, V, Sun, Mon`). -/
@[expose]
def workshopCompLang : Language.{0, 0} where
  Functions
    | 0 => WorkshopConst
    | _ + 1 => PEmpty
  Relations
    | 0 => WorkshopPred
    | _ + 1 => PEmpty

/-- Uncomputable language `{w}` for the Workshop problem (unary predicate `w`). -/
@[expose]
def workshopUncompLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- Closed term `A` in `workshopCompLang`. -/
def workshopTermA : workshopCompLang.Term Empty :=
  Term.func (l := 0) WorkshopConst.A Fin.elim0

/-- Closed term `V` in `workshopCompLang`. -/
def workshopTermV : workshopCompLang.Term Empty :=
  Term.func (l := 0) WorkshopConst.V Fin.elim0

/-- Sentence `Sun` in `workshopCompLang`. -/
def workshopSun : workshopCompLang.Sentence :=
  Relations.formula (L := workshopCompLang) (n := 0) WorkshopPred.Sun Fin.elim0

/-- Sentence `Mon` in `workshopCompLang`. -/
def workshopMon : workshopCompLang.Sentence :=
  Relations.formula (L := workshopCompLang) (n := 0) WorkshopPred.Mon Fin.elim0

/-- The Workshop synthesis specification `Φ[y]` from Example 2 (`ex:workshop-spec`):
`((Mon ∨ Sun) ∧ (Mon → w(V)) ∧ (Sun → w(A))) → w(y)`. -/
def workshopSpec : (workshopCompLang.sum workshopUncompLang).Formula Unit :=
  let sunF := liftCompSentence (L_u := workshopUncompLang) workshopSun
  let monF := liftCompSentence (L_u := workshopUncompLang) workshopMon
  let wRel : (workshopCompLang.sum workshopUncompLang).Relations 1 := Sum.inr ()
  let aT : (workshopCompLang.sum workshopUncompLang).Term Unit :=
    (LHom.sumInl : workshopCompLang →ᴸ workshopCompLang.sum workshopUncompLang).onTerm
      (workshopTermA.relabel Empty.elim)
  let vT : (workshopCompLang.sum workshopUncompLang).Term Unit :=
    (LHom.sumInl : workshopCompLang →ᴸ workshopCompLang.sum workshopUncompLang).onTerm
      (workshopTermV.relabel Empty.elim)
  let wA := Relations.formula wRel ![aT]
  let wV := Relations.formula wRel ![vT]
  let wY := Relations.formula wRel ![Term.var ()]
  ((monF ⊔ sunF) ⊓ (monF.imp wV) ⊓ (sunF.imp wA)).imp wY

theorem workshopSpec_isQF : workshopSpec.IsQF := by
  have hSun : workshopSun.IsQF := Relations.isQF _ _
  have hMon : workshopMon.IsQF := Relations.isQF _ _
  have hSunL : (liftCompSentence (L_u := workshopUncompLang) workshopSun).IsQF :=
    isQF_liftCompSentence hSun
  have hMonL : (liftCompSentence (L_u := workshopUncompLang) workshopMon).IsQF :=
    isQF_liftCompSentence hMon
  exact BoundedFormula.IsQF.imp
    (BoundedFormula.IsQF.inf
      (BoundedFormula.IsQF.inf (BoundedFormula.IsQF.sup hMonL hSunL)
        (BoundedFormula.IsQF.imp hMonL (Relations.isQF _ _)))
      (BoundedFormula.IsQF.imp hSunL (Relations.isQF _ _)))
    (Relations.isQF _ _)

/-- The Workshop synthesis problem `⟨Φ, {w}, y⟩`. -/
def workshopProblem : SynthProblem workshopCompLang workshopUncompLang :=
  ⟨workshopSpec, workshopSpec_isQF⟩

private theorem holdsWithUncomp_workshopSpec_iff
    (M : CompModel.{0, 0, w} workshopCompLang) (su : workshopUncompLang.Structure M.carrier)
    (a : M.carrier) :
    HoldsWithUncomp M su workshopSpec a ↔
      ((M.ModelsSentence workshopMon ∨ M.ModelsSentence workshopSun) ∧
        (M.ModelsSentence workshopMon → su.RelMap (n := 1) () ![M.evalTerm workshopTermV]) ∧
        (M.ModelsSentence workshopSun → su.RelMap (n := 1) () ![M.evalTerm workshopTermA])) →
      su.RelMap (n := 1) () ![a] := by
  let _ : workshopUncompLang.Structure M.carrier := su
  have hSun := holdsWithUncomp_liftCompSentence_iff M su workshopSun a
  have hMon := holdsWithUncomp_liftCompSentence_iff M su workshopMon a
  have hwT : ∀ t : workshopCompLang.Term Empty,
      HoldsWithUncomp M su
        (Relations.formula (Sum.inr () : (workshopCompLang.sum workshopUncompLang).Relations 1)
          ![(LHom.sumInl : workshopCompLang →ᴸ workshopCompLang.sum workshopUncompLang).onTerm
            (t.relabel Empty.elim)]) a ↔
      su.RelMap (n := 1) () ![M.evalTerm t] := by
    intro t
    rw [holdsWithUncomp_iff, CompModel.evalTerm_eq]
    change su.RelMap (n := 1) () _ ↔ su.RelMap (n := 1) () ![t.realize Empty.elim]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i
    simp only [Term.realize_relabel, Sum.elim_comp_inl]
    change ((LHom.sumInl : workshopCompLang →ᴸ workshopCompLang.sum workshopUncompLang).onTerm
      (t.relabel Empty.elim)).realize (fun _ : Unit => a) = t.realize Empty.elim
    rw [LHom.realize_onTerm, Term.realize_relabel]
    congr 1
    funext e
    exact Empty.elim e
  have hwY :
      HoldsWithUncomp M su
        (Relations.formula (Sum.inr () : (workshopCompLang.sum workshopUncompLang).Relations 1)
          ![Term.var ()]) a ↔
      su.RelMap (n := 1) () ![a] := by
    rw [holdsWithUncomp_iff]
    change su.RelMap (n := 1) () _ ↔ su.RelMap (n := 1) () ![a]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i
    rfl
  have hSun' := (holdsWithUncomp_iff M su (liftCompSentence workshopSun) a).symm.trans hSun
  have hMon' := (holdsWithUncomp_iff M su (liftCompSentence workshopMon) a).symm.trans hMon
  have hwV' := (holdsWithUncomp_iff M su _ a).symm.trans (hwT workshopTermV)
  have hwA' := (holdsWithUncomp_iff M su _ a).symm.trans (hwT workshopTermA)
  have hwY' := (holdsWithUncomp_iff M su _ a).symm.trans hwY
  rw [holdsWithUncomp_iff]
  unfold workshopSpec
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup]
  refine Iff.trans (imp_congr
    (and_congr
      (and_congr (or_congr hMon' hSun') (imp_congr hMon' hwV'))
      (imp_congr hSun' hwA'))
    hwY') ?_
  exact ⟨fun h ⟨h1, h2, h3⟩ => h ⟨⟨h1, h2⟩, h3⟩, fun h ⟨⟨h1, h2⟩, h3⟩ => h ⟨h1, h2, h3⟩⟩

/-- **Example 2 (`ex:workshop-spec`)**:
`case Sun : A; default : V` is a total realizer for the Workshop problem over all models. -/
theorem example_2_workshop_total :
    IsTotalRealizer (allModels.{0, 0, w} workshopCompLang) workshopProblem
      [(workshopSun, workshopTermA), (⊤, workshopTermV)] := by
  rw [isTotalRealizer_iff]
  refine ⟨List.cons_ne_nil _ _, ?_, fun M _ => ?_⟩
  · rw [CaseProgram.isQF_iff]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Relations.isQF _ _
    · rw [List.mem_singleton] at hp'
      rw [hp']
      exact BoundedFormula.IsQF.imp BoundedFormula.IsQF.falsum BoundedFormula.IsQF.falsum
  · rw [programRealizesSpec_iff]
    intro d
    rw [holdsForallUncomp_iff]
    intro su
    dsimp only [workshopProblem]
    rw [holdsWithUncomp_workshopSpec_iff, CaseProgram.eval_two]
    rintro ⟨hday, hmon, hsun⟩
    split_ifs with hs
    · exact hsun hs
    · exact hmon (hday.resolve_right hs)

/-- **Example 5 (`ex:workshop`)**:
Algorithm 1 has a 3-iteration terminating run on `workshopProblem` following the exact three cases
`(¬Mon ∧ ¬Sun → V) | (Sun → A) | (Mon ∧ ¬Sun → V)`, producing a maximal total solution. -/
theorem example_5_workshop_algorithm1_run :
    ∃ s : SynthState workshopCompLang workshopUncompLang,
      SynthRun (allModels.{0, 0, 0} workshopCompLang) workshopProblem s ∧
      SynthTerminated (allModels.{0, 0, 0} workshopCompLang) s ∧
      s.hitBot = false ∧
      IsPartialSolution (allModels.{0, 0, 0} workshopCompLang) workshopProblem s.cond s.prog ∧
      IsValidSentence (allModels.{0, 0, 0} workshopCompLang) s.cond := by
  let ℳ := allModels.{0, 0, 0} workshopCompLang
  let mkMod (bSun bMon : Bool) : CompModel.{0, 0, 0} workshopCompLang :=
    { carrier := Unit
      nonempty := ⟨()⟩
      struc :=
        { funMap := fun {n} f _ => match n, f with | 0, _ => ()
          RelMap := fun {n} r _ =>
            match n, r with
            | 0, WorkshopPred.Sun => bSun = true
            | 0, WorkshopPred.Mon => bMon = true } }
  have hSun_mk : ∀ bS bM, (mkMod bS bM).ModelsSentence workshopSun ↔ bS = true := by
    intro bS bM
    rw [CompModel.modelsSentence_iff]
    rfl
  have hMon_mk : ∀ bS bM, (mkMod bS bM).ModelsSentence workshopMon ↔ bM = true := by
    intro bS bM
    rw [CompModel.modelsSentence_iff]
    rfl
  have hSun_qf : workshopSun.IsQF := Relations.isQF _ _
  have hMon_qf : workshopMon.IsQF := Relations.isQF _ _
  -- Step 1: C₁ = ¬Mon ∧ ¬Sun, r₁ = V
  let c1 : workshopCompLang.Sentence := workshopMon.not ⊓ workshopSun.not
  let piU1 : workshopCompLang.Formula Unit := c1.relabel Empty.elim
  have hc1_qf : c1.IsQF :=
    BoundedFormula.IsQF.inf
      (BoundedFormula.IsQF.imp hMon_qf BoundedFormula.IsQF.falsum)
      (BoundedFormula.IsQF.imp hSun_qf BoundedFormula.IsQF.falsum)
  have hpiU1_qf : piU1.IsQF := hc1_qf.relabel _
  have hc1_iff : ∀ M : CompModel.{0, 0, 0} workshopCompLang,
      M.ModelsSentence c1 ↔ ¬ M.ModelsSentence workshopMon ∧ ¬ M.ModelsSentence workshopSun := by
    intro M
    simp only [c1, CompModel.modelsSentence_inf, CompModel.modelsSentence_not]
  have hpiU1_iff : ∀ (M : CompModel.{0, 0, 0} workshopCompLang) (a : M.carrier),
      M.ModelsAt piU1 a ↔ ¬ M.ModelsSentence workshopMon ∧ ¬ M.ModelsSentence workshopSun := by
    intro M a
    rw [CompModel.modelsAt_iff]
    simp only [piU1]
    rw [Formula.realize_relabel]
    have hcomp : (fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit) = default := by
      funext e; exact Empty.elim e
    rw [hcomp]
    exact (CompModel.modelsSentence_iff M c1).symm.trans (hc1_iff M)
  let s1 : SynthState workshopCompLang workshopUncompLang :=
    { cond := (SynthState.init workshopProblem).cond ⊔ c1
      prog := (SynthState.init workshopProblem).prog ++ [(c1, workshopTermV)]
      curSpec := (SynthState.init workshopProblem).curSpec
      botCond := (SynthState.init workshopProblem).botCond
      hitBot := (SynthState.init workshopProblem).hitBot }
  have hstep1 : SynthStep ℳ (SynthState.init workshopProblem) s1 :=
    SynthStep.stepRealizer (SynthState.init workshopProblem) piU1 hpiU1_qf
      ((isSatFormulaY_iff ℳ piU1).mpr ⟨mkMod false false, mem_allModels _, (),
        (hpiU1_iff (mkMod false false) ()).mpr
          ⟨by rw [hMon_mk]; decide, by rw [hSun_mk]; decide⟩⟩)
      (fun M _ a ha => by
        obtain ⟨hnM, hnS⟩ := (hpiU1_iff M a).mp ha
        refine ⟨?_, by simp⟩
        rw [SynthState.init_curSpec, holdsForallUncomp_iff]
        intro su
        dsimp only [workshopProblem]
        rw [holdsWithUncomp_workshopSpec_iff]
        rintro ⟨hday, _, _⟩
        exact absurd hday (by tauto))
      c1 workshopTermV hc1_qf
      ((isSatSentence_iff ℳ c1).mpr ⟨mkMod false false, mem_allModels _,
        (hc1_iff (mkMod false false)).mpr
          ⟨by rw [hMon_mk]; decide, by rw [hSun_mk]; decide⟩⟩)
      (fun M _ hc => (hpiU1_iff M _).mpr ((hc1_iff M).mp hc))
  -- Step 2: C₂ = Sun, r₂ = A
  let aTermU : workshopCompLang.Term Unit := workshopTermA.relabel Empty.elim
  let piU2 : workshopCompLang.Formula Unit :=
    (aTermU.equal (Term.var ())) ⊓ workshopSun.relabel Empty.elim
  have hpiU2_qf : piU2.IsQF :=
    BoundedFormula.IsQF.inf
      (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
      (hSun_qf.relabel _)
  have hpiU2_iff : ∀ (M : CompModel.{0, 0, 0} workshopCompLang) (a : M.carrier),
      M.ModelsAt piU2 a ↔ M.evalTerm workshopTermA = a ∧ M.ModelsSentence workshopSun := by
    intro M a
    rw [CompModel.modelsAt_iff, CompModel.evalTerm_eq, CompModel.modelsSentence_iff]
    simp only [piU2, aTermU, Sentence.Realize, Formula.Realize, Term.equal,
      BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual]
    have h1 : (Term.relabel Sum.inl (workshopTermA.relabel (Empty.elim : Empty → Unit))).realize
        (Sum.elim (fun _ => a) (default : Fin 0 → M.carrier)) =
        workshopTermA.realize Empty.elim := by
      rw [Term.realize_relabel, Sum.elim_comp_inl, Term.realize_relabel]
      congr 1; funext e; exact Empty.elim e
    have h2 : (Term.relabel Sum.inl (Term.var () : workshopCompLang.Term Unit)).realize
        (Sum.elim (fun _ => a) (default : Fin 0 → M.carrier)) = a := rfl
    have h3 : (workshopSun.relabel Empty.elim).Realize (fun _ : Unit => a) ↔
        Formula.Realize workshopSun (default : Empty → M.carrier) := by
      rw [Formula.realize_relabel]
      have hcomp : (fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit) = default := by
        funext e; exact Empty.elim e
      rw [hcomp]
    rw [h1, h2]
    exact and_congr_right fun _ => h3
  let s2 : SynthState workshopCompLang workshopUncompLang :=
    { cond := s1.cond ⊔ workshopSun
      prog := s1.prog ++ [(workshopSun, workshopTermA)]
      curSpec := s1.curSpec
      botCond := s1.botCond
      hitBot := s1.hitBot }
  have hstep2 : SynthStep ℳ s1 s2 :=
    SynthStep.stepRealizer s1 piU2 hpiU2_qf
      ((isSatFormulaY_iff ℳ piU2).mpr ⟨mkMod true false, mem_allModels _, (),
        (hpiU2_iff (mkMod true false) ()).mpr ⟨rfl, (hSun_mk true false).mpr rfl⟩⟩)
      (fun M _ a ha => by
        obtain ⟨hEq, hS⟩ := (hpiU2_iff M a).mp ha
        refine ⟨?_, ?_⟩
        · dsimp only [s1]
          rw [SynthState.init_curSpec, holdsForallUncomp_iff]
          intro su
          dsimp only [workshopProblem]
          rw [holdsWithUncomp_workshopSpec_iff]
          rintro ⟨_, _, hsun⟩
          rw [← hEq]
          exact hsun hS
        · dsimp only [s1]
          simp only [SynthState.init_cond, CompModel.modelsSentence_sup,
            CompModel.modelsSentence_bot, false_or]
          exact fun hc => ((hc1_iff M).mp hc).2 hS)
      workshopSun workshopTermA hSun_qf
      ((isSatSentence_iff ℳ workshopSun).mpr
        ⟨mkMod true false, mem_allModels _, (hSun_mk true false).mpr rfl⟩)
      (fun M _ hS => (hpiU2_iff M _).mpr ⟨rfl, hS⟩)
  -- Step 3: C₃ = Mon ∧ ¬Sun, r₃ = V
  let vTermU : workshopCompLang.Term Unit := workshopTermV.relabel Empty.elim
  let c3 : workshopCompLang.Sentence := workshopMon ⊓ workshopSun.not
  let piU3 : workshopCompLang.Formula Unit :=
    (vTermU.equal (Term.var ())) ⊓ c3.relabel Empty.elim
  have hc3_qf : c3.IsQF :=
    BoundedFormula.IsQF.inf hMon_qf (BoundedFormula.IsQF.imp hSun_qf BoundedFormula.IsQF.falsum)
  have hpiU3_qf : piU3.IsQF :=
    BoundedFormula.IsQF.inf
      (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
      (hc3_qf.relabel _)
  have hc3_iff : ∀ M : CompModel.{0, 0, 0} workshopCompLang,
      M.ModelsSentence c3 ↔ M.ModelsSentence workshopMon ∧ ¬ M.ModelsSentence workshopSun := by
    intro M
    simp only [c3, CompModel.modelsSentence_inf, CompModel.modelsSentence_not]
  have hpiU3_iff : ∀ (M : CompModel.{0, 0, 0} workshopCompLang) (a : M.carrier),
      M.ModelsAt piU3 a ↔
        M.evalTerm workshopTermV = a ∧ M.ModelsSentence workshopMon ∧
        ¬ M.ModelsSentence workshopSun := by
    intro M a
    rw [CompModel.modelsAt_iff, CompModel.evalTerm_eq]
    simp only [piU3, vTermU, Formula.Realize, Term.equal, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual]
    have h1 : (Term.relabel Sum.inl (workshopTermV.relabel (Empty.elim : Empty → Unit))).realize
        (Sum.elim (fun _ => a) (default : Fin 0 → M.carrier)) =
        workshopTermV.realize Empty.elim := by
      rw [Term.realize_relabel, Sum.elim_comp_inl, Term.realize_relabel]
      congr 1; funext e; exact Empty.elim e
    have h2 : (Term.relabel Sum.inl (Term.var () : workshopCompLang.Term Unit)).realize
        (Sum.elim (fun _ => a) (default : Fin 0 → M.carrier)) = a := rfl
    have h3 : (c3.relabel Empty.elim).Realize (fun _ : Unit => a) ↔ M.ModelsSentence c3 := by
      rw [Formula.realize_relabel, CompModel.modelsSentence_iff]
      have hcomp : (fun _ : Unit => a) ∘ (Empty.elim : Empty → Unit) = default := by
        funext e; exact Empty.elim e
      rw [hcomp]
      rfl
    rw [h1, h2]
    exact and_congr_right fun _ => h3.trans (hc3_iff M)
  let s3 : SynthState workshopCompLang workshopUncompLang :=
    { cond := s2.cond ⊔ c3
      prog := s2.prog ++ [(c3, workshopTermV)]
      curSpec := s2.curSpec
      botCond := s2.botCond
      hitBot := s2.hitBot }
  have hstep3 : SynthStep ℳ s2 s3 :=
    SynthStep.stepRealizer s2 piU3 hpiU3_qf
      ((isSatFormulaY_iff ℳ piU3).mpr ⟨mkMod false true, mem_allModels _, (),
        (hpiU3_iff (mkMod false true) ()).mpr
          ⟨rfl, (hMon_mk false true).mpr rfl, by rw [hSun_mk]; decide⟩⟩)
      (fun M _ a ha => by
        obtain ⟨hEq, hM, hnS⟩ := (hpiU3_iff M a).mp ha
        refine ⟨?_, ?_⟩
        · dsimp only [s2, s1]
          rw [SynthState.init_curSpec, holdsForallUncomp_iff]
          intro su
          dsimp only [workshopProblem]
          rw [holdsWithUncomp_workshopSpec_iff]
          rintro ⟨_, hmon, _⟩
          rw [← hEq]
          exact hmon hM
        · dsimp only [s2, s1]
          simp only [SynthState.init_cond, CompModel.modelsSentence_sup,
            CompModel.modelsSentence_bot, false_or]
          rintro (hc | hS)
          · exact ((hc1_iff M).mp hc).1 hM
          · exact hnS hS)
      c3 workshopTermV hc3_qf
      ((isSatSentence_iff ℳ c3).mpr ⟨mkMod false true, mem_allModels _,
        (hc3_iff (mkMod false true)).mpr
          ⟨(hMon_mk false true).mpr rfl, by rw [hSun_mk]; decide⟩⟩)
      (fun M _ hc =>
        let ⟨hM, hnS⟩ := (hc3_iff M).mp hc
        (hpiU3_iff M _).mpr ⟨rfl, hM, hnS⟩)
  have hrun : SynthRun ℳ workshopProblem s3 :=
    synthRun_tail (synthRun_tail (synthRun_tail (synthRun_refl ℳ workshopProblem) hstep1) hstep2)
      hstep3
  have hvalid : IsValidSentence ℳ s3.cond := by
    rw [isValidSentence_iff]
    intro M _
    dsimp only [s3, s2, s1]
    simp only [SynthState.init_cond, CompModel.modelsSentence_sup, CompModel.modelsSentence_bot,
      false_or, hc1_iff, hc3_iff]
    tauto
  have hterm : SynthTerminated ℳ s3 := by
    rw [synthTerminated_iff]
    intro M hM _ ⟨_, hnotC⟩
    exact hnotC ((isValidSentence_iff ℳ s3.cond).mp hvalid M hM)
  have hnb : s3.hitBot = false := by simp [s3, s2, s1]
  exact ⟨s3, hrun, hterm, hnb, proposition_1_part1 hrun hterm hnb, hvalid⟩

/-! ### Example 3 (`ex:qy_or_aby`) -/

/-- Two-constant signature `{a, b}` for Example 3. -/
inductive TwoConst : Type
  | a | b
  deriving DecidableEq

/-- Computable language `{a, b}` for the first part of Example 3. -/
@[expose]
def abLang : Language.{0, 0} where
  Functions
    | 0 => TwoConst
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- Uncomputable unary predicate `{q}` for the first part of Example 3. -/
@[expose]
def qPredLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- Constant term `a` in `abLang`. -/
def abTermA : abLang.Term Empty := Term.func (l := 0) TwoConst.a Fin.elim0

/-- Constant term `b` in `abLang`. -/
def abTermB : abLang.Term Empty := Term.func (l := 0) TwoConst.b Fin.elim0

/-- Sentence `a ≃ b` in `abLang`. -/
def abEqSentence : abLang.Sentence := abTermA.equal abTermB

/-- **Example 3, Part 1 (`ex:qy_or_aby`)**:
for `Φ := q(y) ∨ (a ≃ b ∧ b ≃ y)` with `u = {q}` and `c = {a, b}`, `⟨a ≃ b, a⟩` is a maximal
partial synthesis solution over all models. -/
theorem example_3_qy_or_aby_solution :
    let aU : (abLang.sum qPredLang).Term Unit :=
      (LHom.sumInl : abLang →ᴸ abLang.sum qPredLang).onTerm (abTermA.relabel Empty.elim)
    let bU : (abLang.sum qPredLang).Term Unit :=
      (LHom.sumInl : abLang →ᴸ abLang.sum qPredLang).onTerm (abTermB.relabel Empty.elim)
    let Φ : (abLang.sum qPredLang).Formula Unit :=
      Relations.formula (Sum.inr () : (abLang.sum qPredLang).Relations 1) ![Term.var ()] ⊔
        (aU.equal bU ⊓ bU.equal (Term.var ()))
    let hΦ : Φ.IsQF :=
      BoundedFormula.IsQF.sup
        (Relations.isQF _ _)
        (BoundedFormula.IsQF.inf
          (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
          (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)))
    IsPartialSolution (allModels.{0, 0, w} abLang) ⟨Φ, hΦ⟩ abEqSentence
      (CaseProgram.single abTermA) := by
  intro aU bU Φ hΦ
  have hreal : ∀ (M : CompModel.{0, 0, w} abLang) (su : qPredLang.Structure M.carrier)
      (y : M.carrier),
      HoldsWithUncomp M su Φ y ↔
        su.RelMap (n := 1) () ![y] ∨
          (M.evalTerm abTermA = M.evalTerm abTermB ∧ M.evalTerm abTermB = y) := by
    intro M su y
    rw [holdsWithUncomp_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    let _ : qPredLang.Structure M.carrier := su
    have haU :
        (Term.relabel Sum.inl aU).realize (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) =
        abTermA.realize Empty.elim := by
      simp only [aU, Term.realize_relabel, Sum.elim_comp_inl, LHom.realize_onTerm]
      congr 1; funext e; exact Empty.elim e
    have hbU :
        (Term.relabel Sum.inl bU).realize (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) =
        abTermB.realize Empty.elim := by
      simp only [bU, Term.realize_relabel, Sum.elim_comp_inl, LHom.realize_onTerm]
      congr 1; funext e; exact Empty.elim e
    have hy : (Term.relabel Sum.inl (Term.var () : (abLang.sum qPredLang).Term Unit)).realize
        (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) = y := rfl
    simp only [Φ, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      Term.equal, BoundedFormula.realize_bdEqual, haU, hbU, hy, Relations.formula]
    apply or_congr_left
    change su.RelMap (n := 1) () _ ↔ su.RelMap (n := 1) () ![y]
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i
    rfl
  have hEq_iff : ∀ M : CompModel.{0, 0, w} abLang,
      M.ModelsSentence abEqSentence ↔ M.evalTerm abTermA = M.evalTerm abTermB := by
    intro M
    rw [CompModel.modelsSentence_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    simp only [abEqSentence, Sentence.Realize, Formula.Realize, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl]
    constructor <;> intro h <;> convert h
  rw [isPartialSolution_iff, satisfiesSufficientCond_iff, satisfiesMaximalCond_iff]
  refine ⟨⟨BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _),
    CaseProgram.isQF_single abTermA, fun M _ hM => ?_⟩, fun M _ ⟨y, hy⟩ => ?_⟩
  · rw [programRealizesSpec_iff]
    intro d
    rw [CaseProgram.eval_single, holdsForallUncomp_iff]
    intro su
    have hEq := (hEq_iff M).mp hM
    exact (hreal M su _).mpr (Or.inr ⟨hEq, hEq.symm⟩)
  · rw [holdsForallUncomp_iff] at hy
    let qFalse : qPredLang.Structure M.carrier :=
      { funMap := fun {n} f => PEmpty.elim f
        RelMap := fun {n} r _ => match n, r with | 1, () => False }
    have hq := (hreal M qFalse y).mp (hy qFalse)
    rcases hq with hF | ⟨hEq, _⟩
    · exact False.elim hF
    · exact (hEq_iff M).mpr hEq

/-- Computable language `{p, a, b}` for the second part of Example 3. -/
@[expose]
def pabLang : Language.{0, 0} where
  Functions
    | 0 => TwoConst
    | _ + 1 => PEmpty
  Relations
    | 1 => Unit
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- Uncomputable constant `{u}` for the second part of Example 3. -/
@[expose]
def uConstLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- Constant `a` in `pabLang`. -/
def pabTermA : pabLang.Term Empty := Term.func (l := 0) TwoConst.a Fin.elim0

/-- Constant `b` in `pabLang`. -/
def pabTermB : pabLang.Term Empty := Term.func (l := 0) TwoConst.b Fin.elim0

@[instance_reducible]
private def pabStrucAll : pabLang.Structure (Fin 3) where
  funMap := fun {n} f _ => match n, f with
    | 0, TwoConst.a => (0 : Fin 3)
    | 0, TwoConst.b => (1 : Fin 3)
  RelMap := fun {n} r _ => match n, r with | 1, () => True

@[instance_reducible]
private def pabStrucTwo : pabLang.Structure (Fin 3) where
  funMap := fun {n} f _ => match n, f with
    | 0, TwoConst.a => (0 : Fin 3)
    | 0, TwoConst.b => (1 : Fin 3)
  RelMap := fun {n} r xs => match n, r with | 1, () => xs 0 ≠ (2 : Fin 3)

private theorem pabLang_qf_agree {n : ℕ} (ψ : pabLang.BoundedFormula Empty n)
    (xs : Fin n → Fin 3) (hxs : ∀ i, xs i ≠ 2) (hqf : ψ.IsQF) :
    @BoundedFormula.Realize pabLang (Fin 3) pabStrucAll Empty n ψ default xs ↔
      @BoundedFormula.Realize pabLang (Fin 3) pabStrucTwo Empty n ψ default xs := by
  have hterm : ∀ t : pabLang.Term (Empty ⊕ Fin n),
      @Term.realize pabLang (Fin 3) pabStrucAll _ (Sum.elim default xs) t =
        @Term.realize pabLang (Fin 3) pabStrucTwo _ (Sum.elim default xs) t ∧
      @Term.realize pabLang (Fin 3) pabStrucAll _ (Sum.elim default xs) t ≠ (2 : Fin 3) := by
    intro t
    cases t with
    | var v =>
        cases v with
        | inl e => exact Empty.elim e
        | inr i => exact ⟨rfl, hxs i⟩
    | func f ts =>
        cases ‹ℕ› with
        | zero =>
            cases f
            · exact ⟨rfl, by change (0 : Fin 3) ≠ 2; decide⟩
            · exact ⟨rfl, by change (1 : Fin 3) ≠ 2; decide⟩
        | succ _ => exact PEmpty.elim f
  induction hqf with
  | falsum => rfl
  | of_isAtomic ha =>
      cases ha with
      | equal t₁ t₂ =>
          have h1 := (hterm t₁).1
          have h2 := (hterm t₂).1
          change (@Term.realize pabLang (Fin 3) pabStrucAll _ (Sum.elim default xs) t₁ =
              @Term.realize pabLang (Fin 3) pabStrucAll _ (Sum.elim default xs) t₂) ↔
            (@Term.realize pabLang (Fin 3) pabStrucTwo _ (Sum.elim default xs) t₁ =
              @Term.realize pabLang (Fin 3) pabStrucTwo _ (Sum.elim default xs) t₂)
          rw [h1, h2]
      | rel R ts =>
          cases ‹ℕ› with
          | zero => exact PEmpty.elim R
          | succ k =>
              cases k with
              | zero =>
                  cases R
                  have h0 := hterm (ts 0)
                  change True ↔
                    @Term.realize pabLang (Fin 3) pabStrucTwo _ (Sum.elim default xs) (ts 0) ≠
                      (2 : Fin 3)
                  rw [← h0.1]
                  exact ⟨fun _ => h0.2, fun _ => trivial⟩
              | succ _ => exact PEmpty.elim R
  | imp _ _ ih₁ ih₂ =>
      exact imp_congr ih₁ ih₂

/-- **Example 3, Part 2 (`ex:qy_or_aby`)**:
for `Φ := p(u) ∨ (a ≃ b ∧ b ≃ y)` with `u = {u}` and `c = {p, a, b}`:
1. `⟨a ≃ b, a⟩` satisfies condition (3) but NOT condition (4);
2. there is NO maximal quantifier-free partial solution `⟨C, R⟩` over all models;
3. the quantifier-free sentence `(p(a) ∧ p(b)) ∨ a ≃ b` is implied by `∃ y, ∀ u, Φ` and is
   strictly stronger than `⊤` (refining the paper's parenthetical remark on line 377). -/
theorem example_3_pu_no_maximal_solution :
    let aU : (pabLang.sum uConstLang).Term Unit :=
      (LHom.sumInl : pabLang →ᴸ pabLang.sum uConstLang).onTerm (pabTermA.relabel Empty.elim)
    let bU : (pabLang.sum uConstLang).Term Unit :=
      (LHom.sumInl : pabLang →ᴸ pabLang.sum uConstLang).onTerm (pabTermB.relabel Empty.elim)
    let uT : (pabLang.sum uConstLang).Term Unit :=
      Term.func (l := 0) (Sum.inr ()) Fin.elim0
    let Φ : (pabLang.sum uConstLang).Formula Unit :=
      Relations.formula (Sum.inl () : (pabLang.sum uConstLang).Relations 1) ![uT] ⊔
        (aU.equal bU ⊓ bU.equal (Term.var ()))
    let hΦ : Φ.IsQF :=
      BoundedFormula.IsQF.sup
        (Relations.isQF _ _)
        (BoundedFormula.IsQF.inf
          (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
          (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _)))
    let P : SynthProblem pabLang uConstLang := ⟨Φ, hΦ⟩
    let eqAB : pabLang.Sentence := pabTermA.equal pabTermB
    let strongerC : pabLang.Sentence :=
      (Relations.formula (L := pabLang) (n := 1) () ![pabTermA] ⊓
        Relations.formula (L := pabLang) (n := 1) () ![pabTermB]) ⊔ eqAB
    SatisfiesSufficientCond (allModels.{0, 0, 0} pabLang) P eqAB (CaseProgram.single pabTermA) ∧
      ¬ SatisfiesMaximalCond (allModels.{0, 0, 0} pabLang) P eqAB ∧
      (∀ C R, ¬ IsPartialSolution (allModels.{0, 0, 0} pabLang) P C R) ∧
      (strongerC.IsQF ∧ SatisfiesMaximalCond (allModels.{0, 0, 0} pabLang) P strongerC ∧
        ¬ IsValidSentence (allModels.{0, 0, 0} pabLang) strongerC) := by
  intro aU bU uT Φ hΦ P eqAB strongerC
  have hreal : ∀ (M : CompModel.{0, 0, 0} pabLang) (su : uConstLang.Structure M.carrier)
      (y : M.carrier),
      HoldsWithUncomp M su Φ y ↔
        M.struc.RelMap (n := 1) () ![su.funMap (n := 0) () Fin.elim0] ∨
          (M.evalTerm pabTermA = M.evalTerm pabTermB ∧ M.evalTerm pabTermB = y) := by
    intro M su y
    rw [holdsWithUncomp_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    let _ : uConstLang.Structure M.carrier := su
    have haU :
        (Term.relabel Sum.inl aU).realize (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) =
        pabTermA.realize Empty.elim := by
      simp only [aU, Term.realize_relabel, Sum.elim_comp_inl, LHom.realize_onTerm]
      congr 1; funext e; exact Empty.elim e
    have hbU :
        (Term.relabel Sum.inl bU).realize (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) =
        pabTermB.realize Empty.elim := by
      simp only [bU, Term.realize_relabel, Sum.elim_comp_inl, LHom.realize_onTerm]
      congr 1; funext e; exact Empty.elim e
    have hy : (Term.relabel Sum.inl (Term.var () : (pabLang.sum uConstLang).Term Unit)).realize
        (Sum.elim (fun _ => y) (default : Fin 0 → M.carrier)) = y := rfl
    simp only [Φ, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      Term.equal, BoundedFormula.realize_bdEqual, haU, hbU, hy, Relations.formula]
    apply or_congr_left
    change M.struc.RelMap (n := 1) () _ ↔ _
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i
    simp only [uT, Term.realize_relabel]
    change su.funMap (n := 0) () _ = su.funMap (n := 0) () Fin.elim0
    congr 1
    funext j
    exact Fin.elim0 j
  have hforall_iff : ∀ (M : CompModel.{0, 0, 0} pabLang) (y : M.carrier),
      HoldsForallUncomp M Φ y ↔
        (∀ x : M.carrier, M.struc.RelMap (n := 1) () ![x]) ∨
          (M.evalTerm pabTermA = M.evalTerm pabTermB ∧ M.evalTerm pabTermB = y) := by
    intro M y
    rw [holdsForallUncomp_iff]
    constructor
    · intro h
      by_cases hAB : M.evalTerm pabTermA = M.evalTerm pabTermB ∧ M.evalTerm pabTermB = y
      · exact Or.inr hAB
      · left
        intro x
        let su : uConstLang.Structure M.carrier :=
          { funMap := fun {n} f _ => match n, f with | 0, () => x
            RelMap := fun {n} r => PEmpty.elim r }
        exact ((hreal M su y).mp (h su)).resolve_right hAB
    · rintro (hp | hAB) su
      · exact (hreal M su y).mpr (Or.inl (hp _))
      · exact (hreal M su y).mpr (Or.inr hAB)
  have heqAB_iff : ∀ M : CompModel.{0, 0, 0} pabLang,
      M.ModelsSentence eqAB ↔ M.evalTerm pabTermA = M.evalTerm pabTermB := by
    intro M
    rw [CompModel.modelsSentence_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    simp only [eqAB, Sentence.Realize, Formula.Realize, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl]
    constructor <;> intro h <;> convert h
  let MAll : CompModel.{0, 0, 0} pabLang :=
    { carrier := Fin 3, nonempty := ⟨0⟩, struc := pabStrucAll }
  let MTwo : CompModel.{0, 0, 0} pabLang :=
    { carrier := Fin 3, nonempty := ⟨0⟩, struc := pabStrucTwo }
  have hMAll_ex : ∃ y : MAll.carrier, HoldsForallUncomp MAll Φ y :=
    ⟨0, (hforall_iff MAll 0).mpr (Or.inl fun _ => trivial)⟩
  have hMTwo_none : ∀ y : MTwo.carrier, ¬ HoldsForallUncomp MTwo Φ y := by
    intro y hy
    rcases (hforall_iff MTwo y).mp hy with hp | ⟨hAB, _⟩
    · exact hp 2 rfl
    · rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq] at hAB
      exact absurd hAB (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satisfiesSufficientCond_iff]
    refine ⟨BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _),
      CaseProgram.isQF_single pabTermA, fun M _ hM => ?_⟩
    rw [programRealizesSpec_iff]
    intro d
    rw [CaseProgram.eval_single]
    have hAB := (heqAB_iff M).mp hM
    exact (hforall_iff M _).mpr (Or.inr ⟨hAB, hAB.symm⟩)
  · intro hmax
    rw [satisfiesMaximalCond_iff] at hmax
    have hEq := (heqAB_iff MAll).mp (hmax MAll (mem_allModels _) hMAll_ex)
    rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq] at hEq
    exact absurd hEq (by decide)
  · intro C R hsol
    rw [isPartialSolution_iff, satisfiesSufficientCond_iff, satisfiesMaximalCond_iff] at hsol
    have hMC_All : MAll.ModelsSentence C := hsol.2 MAll (mem_allModels _) hMAll_ex
    have hMC_Two : MTwo.ModelsSentence C := by
      rw [CompModel.modelsSentence_iff] at hMC_All ⊢
      simp only [Sentence.Realize, Formula.Realize] at hMC_All ⊢
      have hdef : (@default (Empty → MAll.carrier) Unique.instInhabited) =
          (@default (Empty → Fin 3) Pi.instInhabited) := by
        funext e; exact Empty.elim e
      have hdef2 : (@default (Fin 0 → MAll.carrier) Unique.instInhabited) =
          (@default (Fin 0 → Fin 3) Pi.instInhabited) := by
        funext i; exact Fin.elim0 i
      rw [hdef, hdef2] at hMC_All ⊢
      exact (pabLang_qf_agree C default (fun i => Fin.elim0 i) hsol.1.1).mp hMC_All
    have hrealTwo : ProgramRealizesSpec MTwo Φ R := hsol.1.2.2 MTwo (mem_allModels _) hMC_Two
    exact hMTwo_none (CaseProgram.eval MTwo R 0) ((programRealizesSpec_iff MTwo Φ R).mp hrealTwo 0)
  · have hstr_qf : strongerC.IsQF :=
      BoundedFormula.IsQF.sup
        (BoundedFormula.IsQF.inf (Relations.isQF _ _) (Relations.isQF _ _))
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
    refine ⟨hstr_qf, ?_, ?_⟩
    · rw [satisfiesMaximalCond_iff]
      intro M _ ⟨y, hy⟩
      rw [CompModel.modelsSentence_sup, CompModel.modelsSentence_inf]
      rcases (hforall_iff M y).mp hy with hp | ⟨hAB, _⟩
      · left
        have hpRel : ∀ t : pabLang.Term Empty,
            M.ModelsSentence (Relations.formula (L := pabLang) (n := 1) () ![t]) := by
          intro t
          rw [CompModel.modelsSentence_iff]
          change M.struc.RelMap (n := 1) () _
          have hvec : (fun i : Fin 1 =>
              Term.realize (Sum.elim (default : Empty → M.carrier) (default : Fin 0 → M.carrier))
                (Term.relabel Sum.inl (![t] i))) =
              ![t.realize Empty.elim] := by
            funext i
            fin_cases i
            simp only [Term.realize_relabel, Sum.elim_comp_inl]
            change t.realize (default : Empty → M.carrier) = t.realize Empty.elim
            congr 1; funext e; exact Empty.elim e
          rw [hvec]
          exact hp _
        exact ⟨hpRel pabTermA, hpRel pabTermB⟩
      · right
        exact (heqAB_iff M).mpr hAB
    · intro hval
      rw [isValidSentence_iff] at hval
      let MFalse : CompModel.{0, 0, 0} pabLang :=
        { carrier := Fin 2
          nonempty := ⟨0⟩
          struc :=
            { funMap := fun {n} f _ => match n, f with
                | 0, TwoConst.a => (0 : Fin 2)
                | 0, TwoConst.b => (1 : Fin 2)
              RelMap := fun {n} r _ => match n, r with | 1, () => False } }
      have h := hval MFalse (mem_allModels _)
      rw [CompModel.modelsSentence_sup, CompModel.modelsSentence_inf] at h
      rcases h with ⟨hF, _⟩ | hEq
      · rw [CompModel.modelsSentence_iff] at hF
        exact hF
      · have hEq' := (heqAB_iff MFalse).mp hEq
        rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq] at hEq'
        exact absurd hEq' (by decide)

/-! ### Example 4 (`ex:no-finite-qf-interpolant`): Non-existence of Finite QF Interpolants -/

/-- A quantifier-free formula over linear integer arithmetic with constants `a, b` and a unary
uninterpreted predicate `p` (matching Example 4, `ex:no-finite-qf-interpolant`). -/
inductive IntPFormula : Type
  /-- Affine integer comparison `c_a * a + c_b * b + c_0 ≤ 0`. -/
  | leAtom (ca cb c0 : ℤ) : IntPFormula
  /-- Uninterpreted predicate query `p(c_a * a + c_b * b + c_0)`. -/
  | pAtom (ca cb c0 : ℤ) : IntPFormula
  /-- Negation `¬φ`. -/
  | not (φ : IntPFormula) : IntPFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : IntPFormula) : IntPFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : IntPFormula) : IntPFormula

/-- Evaluation of an `IntPFormula` at integers `a, b` and predicate `p : ℤ → Prop`. -/
def IntPFormula.eval (a b : ℤ) (p : ℤ → Prop) : IntPFormula → Prop
  | .leAtom ca cb c0 => ca * a + cb * b + c0 ≤ 0
  | .pAtom ca cb c0 => p (ca * a + cb * b + c0)
  | .not φ => ¬ φ.eval a b p
  | .and φ ψ => φ.eval a b p ∧ ψ.eval a b p
  | .or φ ψ => φ.eval a b p ∨ ψ.eval a b p

/-- Finite set of integers at which `p` is queried by `φ` for given `(a, b)`. -/
def IntPFormula.queriedPoints (a b : ℤ) : IntPFormula → Finset ℤ
  | .leAtom _ _ _ => ∅
  | .pAtom ca cb c0 => {ca * a + cb * b + c0}
  | .not φ => φ.queriedPoints a b
  | .and φ ψ => φ.queriedPoints a b ∪ ψ.queriedPoints a b
  | .or φ ψ => φ.queriedPoints a b ∪ ψ.queriedPoints a b

theorem IntPFormula.eval_congr_queried (a b : ℤ) (p₁ p₂ : ℤ → Prop) (φ : IntPFormula)
    (hagree : ∀ z ∈ φ.queriedPoints a b, p₁ z ↔ p₂ z) :
    φ.eval a b p₁ ↔ φ.eval a b p₂ := by
  induction φ with
  | leAtom _ _ _ => rfl
  | pAtom ca cb c0 =>
      exact hagree _ (Finset.mem_singleton_self _)
  | not φ ih =>
      exact not_congr (ih hagree)
  | and φ ψ ih₁ ih₂ =>
      exact and_congr
        (ih₁ fun z hz => hagree z (Finset.mem_union_left _ hz))
        (ih₂ fun z hz => hagree z (Finset.mem_union_right _ hz))
  | or φ ψ ih₁ ih₂ =>
      exact or_congr
        (ih₁ fun z hz => hagree z (Finset.mem_union_left _ hz))
        (ih₂ fun z hz => hagree z (Finset.mem_union_right _ hz))

/-- **Example 4 (`ex:no-finite-qf-interpolant`)**:
for `Φ[y] := (a = y) ∧ ¬(p(u) ∧ a < u ∧ u < b)` over `ℤ` with `u = {u}`:
1. `∃ y, ∀ u, Φ[y]` is equivalent to
   `(b ≤ a + 1) ∨ ∃ k : ℕ, 1 < k ∧ a + k = b ∧ ∀ i : ℕ, 0 < i → i < k → ¬ p (a + i)`;
2. NO finite quantifier-free formula `C : IntPFormula` over LIA + `{p, a, b}` is equivalent to
   `∃ y, ∀ u, Φ[y]` (so no finite maximal partial synthesis solution exists). -/
theorem example_4_no_finite_qf_interpolant :
    (∀ (a b : ℤ) (p : ℤ → Prop),
      (∃ y : ℤ, ∀ u : ℤ, a = y ∧ ¬ (p u ∧ a < u ∧ u < b)) ↔
        (b ≤ a + 1 ∨ ∃ k : ℕ, 1 < k ∧ a + (k : ℤ) = b ∧
          ∀ i : ℕ, 0 < i → i < k → ¬ p (a + (i : ℤ)))) ∧
    (¬ ∃ C : IntPFormula, ∀ (a b : ℤ) (p : ℤ → Prop),
      C.eval a b p ↔ ∃ y : ℤ, ∀ u : ℤ, a = y ∧ ¬ (p u ∧ a < u ∧ u < b)) := by
  constructor
  · intro a b p
    constructor
    · rintro ⟨y, hy⟩
      by_cases hle : b ≤ a + 1
      · exact Or.inl hle
      · right
        refine ⟨(b - a).toNat, by omega, by omega, fun i hi hik hpi => ?_⟩
        exact (hy (a + i)).2 ⟨hpi, by omega, by omega⟩
    · rintro (hle | ⟨k, hk, hEq, hnp⟩)
      · exact ⟨a, fun u => ⟨rfl, fun ⟨_, h1, h2⟩ => by omega⟩⟩
      · refine ⟨a, fun u => ⟨rfl, fun ⟨hpu, h1, h2⟩ => ?_⟩⟩
        have h := hnp (u - a).toNat (by omega) (by omega)
        have hu : a + ((u - a).toNat : ℤ) = u := by omega
        rw [hu] at h
        exact h hpu
  · rintro ⟨C, hC⟩
    have hcard_le : ∃ N : ℕ, ∀ a b : ℤ, (C.queriedPoints a b).card ≤ N := by
      clear hC
      induction C with
      | leAtom _ _ _ => exact ⟨0, fun _ _ => by simp [IntPFormula.queriedPoints]⟩
      | pAtom _ _ _ => exact ⟨1, fun _ _ => by simp [IntPFormula.queriedPoints]⟩
      | not φ ih => exact ih
      | and φ ψ ih₁ ih₂ =>
          obtain ⟨N₁, h₁⟩ := ih₁
          obtain ⟨N₂, h₂⟩ := ih₂
          refine ⟨N₁ + N₂, fun a b => ?_⟩
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h₁ a b) (h₂ a b))
      | or φ ψ ih₁ ih₂ =>
          obtain ⟨N₁, h₁⟩ := ih₁
          obtain ⟨N₂, h₂⟩ := ih₂
          refine ⟨N₁ + N₂, fun a b => ?_⟩
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h₁ a b) (h₂ a b))
    obtain ⟨N, hN⟩ := hcard_le
    let a : ℤ := 0
    let b : ℤ := (N : ℤ) + 2
    let interval : Finset ℤ := Finset.Ioo a b
    have hinter_card : interval.card = N + 1 := by
      change (Finset.Ioo (0 : ℤ) ((N : ℤ) + 2)).card = N + 1
      rw [Int.card_Ioo]
      omega
    have hlt : (C.queriedPoints a b).card < interval.card := by
      rw [hinter_card]
      exact Nat.lt_succ_of_le (hN a b)
    obtain ⟨u₀, hu₀_mem, hu₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hu₀_bounds : a < u₀ ∧ u₀ < b := Finset.mem_Ioo.mp hu₀_mem
    let p₁ : ℤ → Prop := fun _ => False
    let p₂ : ℤ → Prop := fun z => z = u₀
    have hagree : ∀ z ∈ C.queriedPoints a b, p₁ z ↔ p₂ z := by
      intro z hz
      simp only [p₁, p₂, false_iff]
      intro hEq
      subst hEq
      exact hu₀_not hz
    have hC1 : C.eval a b p₁ :=
      (hC a b p₁).mpr ⟨a, fun _ => ⟨rfl, fun ⟨hF, _, _⟩ => hF⟩⟩
    have hC2 : C.eval a b p₂ :=
      (IntPFormula.eval_congr_queried a b p₁ p₂ C hagree).mp hC1
    obtain ⟨_, hy⟩ := (hC a b p₂).mp hC2
    exact (hy u₀).2 ⟨rfl, hu₀_bounds.1, hu₀_bounds.2⟩

end Papers.arxiv_2504_16536
