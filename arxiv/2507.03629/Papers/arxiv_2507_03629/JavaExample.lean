module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sérgio Queiroz de Medeiros, Fabio
   Mascarenhas, "Towards Automatic Error Recovery in Parsing Expression", arXiv:2507.03629,
   https://arxiv.org/abs/2507.03629, DOI: https://doi.org/10.1145/3264637.3264638. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03629.Algorithm
import Mathlib.Tactic.Common

/-!
# Tiny Java PEG Case Study (Figures 1, 2, and 3)

This module formalizes the tiny Java subset PEG of Figure 1 (`fig:javagrammar`,
`main.tex:215-240`), its manually labeled version of Figure 2 (`fig:javalabels`,
`main.tex:328-353`), the erroneous Java program of Figure 3 (`fig:javaerror`,
`main.tex:382-401`), and all claims about error reporting, recovery expressions, and
Algorithm 1's output on this grammar (`main.tex:373-449, 612-618`).

## Main definitions

* `JavaNT`, `JavaTerm`, `JavaLabel`: non-terminals (13), terminals (27), and Figure 2 labels (26).
* `javaGrammar`: unlabeled tiny Java PEG (Figure 1, `main.tex:215-240`).
* `javaLabeledGrammar`: manually labeled tiny Java PEG (Figure 2, `main.tex:328-353`).
* `javaErrorProgram`: tokenized Java program with missing `)` at line 5 and missing `;` at
  line 7 (Figure 3, `main.tex:382-401`).
* `javaWithRpwRecovery`, `javaWithFullRecovery`: Figure 2 equipped with the recovery expression
  `(!FIRST(Stmt) .)*` for `rpw` (`main.tex:426`) and `(!FOLLOW(AssignStmt) .)*` for `semia`.

## Main results

* `javaLabels_count_eq_26`: Figure 2 has exactly 26 distinct labels (`main.tex:441`).
* `javaError_noRecovery_throws_rpw`: without recovery on `rpw`, Figure 2 throws `rpw` at line 5
  and stops without reporting `semia` (`main.tex:373-380, 403-405`).
* `javaError_withRpwRecovery_throws_semia`: attaching `(!FIRST(Stmt) .)*` to `rpw` recovers at
  line 5 and reports the second error `semia` at line 7 (`main.tex:422-436`).
* `javaError_fullRecovery_completes`: also attaching `(!FOLLOW(AssignStmt) .)*` to `semia`
  completes the entire parse reporting both `rpw` and `semia` (`main.tex:437-439`).
* `annotate_javaGrammar_matches_fig2_except_else`: Algorithm 1 on Figure 1 (excluding `Prog`)
  inserts exactly 25 labels matching Figure 2 everywhere except `[Stmt]^else`, and
  `javaGrammar_dangling_else` proves `ELSE ∈ FOLLOW(IfStmt)` causes non-disjointness of
  `ELSE Stmt / ε` (`main.tex:612-618`).
* `annotate_javaGrammar_recovers_fig3`: the grammar automatically produced by Algorithm 1
  recovers from both errors in Figure 3 and parses the entire program to `.ok []`.
-/

public section

namespace Papers.arxiv_2507_03629

/-- The 13 non-terminals of the tiny Java PEG (`fig:javagrammar`, `main.tex:218-234`). -/
inductive JavaNT : Type where
  | prog | blockStmt | stmt | ifStmt | whileStmt | decStmt | assignStmt
  | printStmt | exp | relExp | addExp | mulExp | atomExp
  deriving DecidableEq, Repr

/-- The 27 terminals of the tiny Java PEG (`fig:javagrammar`, `main.tex:218-234`). -/
inductive JavaTerm : Type where
  | kwPublic | kwClass | name | lcur | kwStatic | kwVoid | kwMain
  | lpar | kwString | lbra | rbra | rpar | rcur
  | kwIf | kwElse | kwWhile | kwInt | assign | semi | println
  | eq | lt | plus | minus | times | div | number
  deriving DecidableEq, Repr

/-- The 26 distinct failure labels of Figure 2 (`fig:javalabels`, `main.tex:330-347, 441`). -/
inductive JavaLabel : Type where
  | rcblk | lpif | condi | rpif | thenLab | elseLab
  | lpw | condw | rpw | body
  | ndec | edec | semid
  | assignLab | rval | semia
  | lpp | eprint | rpp | semip
  | relexp | addexp | mulexp | atomexp | parexp | rpe
  deriving DecidableEq, Repr

/-- Complete list of all 13 `JavaNT` non-terminals. -/
@[expose] def javaNTs : List JavaNT :=
  [.prog, .blockStmt, .stmt, .ifStmt, .whileStmt, .decStmt, .assignStmt,
   .printStmt, .exp, .relExp, .addExp, .mulExp, .atomExp]

/-- The 12 non-terminals annotated in Figure 2 (excluding `Prog`, per `main.tex:322, 614`). -/
@[expose] def javaAnnotatedNTs : List JavaNT :=
  [.blockStmt, .stmt, .ifStmt, .whileStmt, .decStmt, .assignStmt,
   .printStmt, .exp, .relExp, .addExp, .mulExp, .atomExp]

/-- Complete list of all 27 `JavaTerm` terminals. -/
@[expose] def javaTerms : List JavaTerm :=
  [.kwPublic, .kwClass, .name, .lcur, .kwStatic, .kwVoid, .kwMain,
   .lpar, .kwString, .lbra, .rbra, .rpar, .rcur,
   .kwIf, .kwElse, .kwWhile, .kwInt, .assign, .semi, .println,
   .eq, .lt, .plus, .minus, .times, .div, .number]

/-- Complete list of all 26 `JavaLabel` labels from Figure 2. -/
@[expose] def javaLabels : List JavaLabel :=
  [.rcblk, .lpif, .condi, .rpif, .thenLab, .elseLab,
   .lpw, .condw, .rpw, .body,
   .ndec, .edec, .semid,
   .assignLab, .rval, .semia,
   .lpp, .eprint, .rpp, .semip,
   .relexp, .addexp, .mulexp, .atomexp, .parexp, .rpe]

/-- Figure 2 has exactly 26 distinct labels (`main.tex:441`). -/
theorem javaLabels_count_eq_26 :
    javaLabels.length = 26 ∧ javaLabels.Nodup ∧ ∀ l : JavaLabel, l ∈ javaLabels := by
  refine ⟨rfl, by decide, fun l ↦ ?_⟩
  cases l <;> decide

private theorem mem_javaNTs (A : JavaNT) : A ∈ javaNTs := by
  cases A <;> decide

private theorem mem_javaTerms (a : JavaTerm) : a ∈ javaTerms := by
  cases a <;> decide

/-- Unlabeled PEG for the tiny Java subset (Figure 1, `fig:javagrammar`, `main.tex:215-240`). -/
@[expose] def javaGrammar : LabeledPEG JavaNT JavaTerm Empty where
  rules
    | .prog => ParsingExpr.seqList
        [.term .kwPublic, .term .kwClass, .term .name, .term .lcur,
         .term .kwPublic, .term .kwStatic, .term .kwVoid, .term .kwMain,
         .term .lpar, .term .kwString, .term .lbra, .term .rbra,
         .term .name, .term .rpar, .nonTerm .blockStmt, .term .rcur]
    | .blockStmt => ParsingExpr.seqList
        [.term .lcur, .star (.nonTerm .stmt), .term .rcur]
    | .stmt => ParsingExpr.choiceList
        [.nonTerm .ifStmt, .nonTerm .whileStmt, .nonTerm .printStmt,
         .nonTerm .decStmt, .nonTerm .assignStmt, .nonTerm .blockStmt]
    | .ifStmt => ParsingExpr.seqList
        [.term .kwIf, .term .lpar, .nonTerm .exp, .term .rpar, .nonTerm .stmt,
         .choice (.seq (.term .kwElse) (.nonTerm .stmt)) .eps]
    | .whileStmt => ParsingExpr.seqList
        [.term .kwWhile, .term .lpar, .nonTerm .exp, .term .rpar, .nonTerm .stmt]
    | .decStmt => ParsingExpr.seqList
        [.term .kwInt, .term .name, .choice (.seq (.term .assign) (.nonTerm .exp)) .eps,
         .term .semi]
    | .assignStmt => ParsingExpr.seqList
        [.term .name, .term .assign, .nonTerm .exp, .term .semi]
    | .printStmt => ParsingExpr.seqList
        [.term .println, .term .lpar, .nonTerm .exp, .term .rpar, .term .semi]
    | .exp => .seq (.nonTerm .relExp) (.star (.seq (.term .eq) (.nonTerm .relExp)))
    | .relExp => .seq (.nonTerm .addExp) (.star (.seq (.term .lt) (.nonTerm .addExp)))
    | .addExp => .seq (.nonTerm .mulExp)
        (.star (.seq (.choice (.term .plus) (.term .minus)) (.nonTerm .mulExp)))
    | .mulExp => .seq (.nonTerm .atomExp)
        (.star (.seq (.choice (.term .times) (.term .div)) (.nonTerm .atomExp)))
    | .atomExp => ParsingExpr.choiceList
        [ParsingExpr.seqList [.term .lpar, .nonTerm .exp, .term .rpar],
         .term .number, .term .name]
  recovery := Empty.elim
  start := .nonTerm .prog

/-- Manually labeled PEG for the tiny Java subset (Figure 2, `fig:javalabels`,
`main.tex:328-353`, without recovery expressions). -/
@[expose] def javaLabeledGrammar : LabeledPEG JavaNT JavaTerm JavaLabel where
  rules
    | .prog => ParsingExpr.seqList
        [.term .kwPublic, .term .kwClass, .term .name, .term .lcur,
         .term .kwPublic, .term .kwStatic, .term .kwVoid, .term .kwMain,
         .term .lpar, .term .kwString, .term .lbra, .term .rbra,
         .term .name, .term .rpar, .nonTerm .blockStmt, .term .rcur]
    | .blockStmt => ParsingExpr.seqList
        [.term .lcur, .star (.nonTerm .stmt), (ParsingExpr.term .rcur).labeled .rcblk]
    | .stmt => ParsingExpr.choiceList
        [.nonTerm .ifStmt, .nonTerm .whileStmt, .nonTerm .printStmt,
         .nonTerm .decStmt, .nonTerm .assignStmt, .nonTerm .blockStmt]
    | .ifStmt => ParsingExpr.seqList
        [.term .kwIf, (ParsingExpr.term .lpar).labeled .lpif,
         (ParsingExpr.nonTerm .exp).labeled .condi,
         (ParsingExpr.term .rpar).labeled .rpif,
         (ParsingExpr.nonTerm .stmt).labeled .thenLab,
         .choice (.seq (.term .kwElse) ((ParsingExpr.nonTerm .stmt).labeled .elseLab)) .eps]
    | .whileStmt => ParsingExpr.seqList
        [.term .kwWhile, (ParsingExpr.term .lpar).labeled .lpw,
         (ParsingExpr.nonTerm .exp).labeled .condw,
         (ParsingExpr.term .rpar).labeled .rpw,
         (ParsingExpr.nonTerm .stmt).labeled .body]
    | .decStmt => ParsingExpr.seqList
        [.term .kwInt, (ParsingExpr.term .name).labeled .ndec,
         .choice (.seq (.term .assign) ((ParsingExpr.nonTerm .exp).labeled .edec)) .eps,
         (ParsingExpr.term .semi).labeled .semid]
    | .assignStmt => ParsingExpr.seqList
        [.term .name, (ParsingExpr.term .assign).labeled .assignLab,
         (ParsingExpr.nonTerm .exp).labeled .rval,
         (ParsingExpr.term .semi).labeled .semia]
    | .printStmt => ParsingExpr.seqList
        [.term .println, (ParsingExpr.term .lpar).labeled .lpp,
         (ParsingExpr.nonTerm .exp).labeled .eprint,
         (ParsingExpr.term .rpar).labeled .rpp,
         (ParsingExpr.term .semi).labeled .semip]
    | .exp => .seq (.nonTerm .relExp)
        (.star (.seq (.term .eq) ((ParsingExpr.nonTerm .relExp).labeled .relexp)))
    | .relExp => .seq (.nonTerm .addExp)
        (.star (.seq (.term .lt) ((ParsingExpr.nonTerm .addExp).labeled .addexp)))
    | .addExp => .seq (.nonTerm .mulExp)
        (.star (.seq (.choice (.term .plus) (.term .minus))
          ((ParsingExpr.nonTerm .mulExp).labeled .mulexp)))
    | .mulExp => .seq (.nonTerm .atomExp)
        (.star (.seq (.choice (.term .times) (.term .div))
          ((ParsingExpr.nonTerm .atomExp).labeled .atomexp)))
    | .atomExp => ParsingExpr.choiceList
        [ParsingExpr.seqList
          [.term .lpar, (ParsingExpr.nonTerm .exp).labeled .parexp,
           (ParsingExpr.term .rpar).labeled .rpe],
         .term .number, .term .name]
  recovery := fun _ ↦ none
  start := .nonTerm .prog

/-- Expected `IfStmt` rule produced by Algorithm 1 (identical to Figure 2 except `[Stmt]^else`
is left unlabeled due to the dangling else, `main.tex:615-618`). -/
@[expose] def javaIfStmtWithoutElseLabel : ParsingExpr JavaNT JavaTerm Unit :=
  ParsingExpr.seqList
    [.term .kwIf, (ParsingExpr.term .lpar).labeled (),
     (ParsingExpr.nonTerm .exp).labeled (),
     (ParsingExpr.term .rpar).labeled (),
     (ParsingExpr.nonTerm .stmt).labeled (),
     .choice (.seq (.term .kwElse) (.nonTerm .stmt)) .eps]

/-- Remaining token suffix at line 5 of Figure 3 (starting at `{` where `)` is missing). -/
@[expose] def javaErrorLine5Suffix : List JavaTerm :=
  [.lcur,
   .name, .assign, .name, .times, .name, .semi,
   .name, .assign, .name, .minus, .number,
   .rcur,
   .println, .lpar, .name, .rpar, .semi,
   .rcur, .rcur]

/-- Remaining token suffix at the end of line 7 / start of line 8 of Figure 3 (starting at `}`
where `;` is missing). -/
@[expose] def javaErrorLine7Suffix : List JavaTerm :=
  [.rcur,
   .println, .lpar, .name, .rpar, .semi,
   .rcur, .rcur]

/-- Tokenized erroneous Java program of Figure 3 (`fig:javaerror`, `main.tex:382-401`):
missing `)` on line 5 (`while(0 < n {`) and missing `;` on line 7 (`n = n - 1`). -/
@[expose] def javaErrorProgram : List JavaTerm :=
  [.kwPublic, .kwClass, .name, .lcur,
   .kwPublic, .kwStatic, .kwVoid, .kwMain, .lpar, .kwString, .lbra, .rbra, .name, .rpar, .lcur,
   .kwInt, .name, .assign, .number, .semi,
   .kwInt, .name, .assign, .number, .semi,
   .kwWhile, .lpar, .number, .lt, .name] ++ javaErrorLine5Suffix

/-- Figure 2 equipped with the recovery expression `(!FIRST(Stmt) .)*` for `rpw`
(`main.tex:422-436`). -/
@[expose] def javaWithRpwRecovery : LabeledPEG JavaNT JavaTerm JavaLabel :=
  javaLabeledGrammar.withRecovery fun
    | .rpw => some (recoveryExpr javaTerms (firstNTList javaNTs javaTerms javaGrammar .stmt))
    | _ => none

/-- Figure 2 equipped with recovery expressions for both `rpw` (`(!FIRST(Stmt) .)*`) and
`semia` (`(!FOLLOW(AssignStmt) .)*`) (`main.tex:437-439`). -/
@[expose] def javaWithFullRecovery : LabeledPEG JavaNT JavaTerm JavaLabel :=
  javaLabeledGrammar.withRecovery fun
    | .rpw => some (recoveryExpr javaTerms (firstNTList javaNTs javaTerms javaGrammar .stmt))
    | .semia =>
        some (recoveryExpr javaTerms (followNTList javaNTs javaTerms javaGrammar .assignStmt))
    | _ => none

/-- **Figure 3 Error Reporting without Recovery (`main.tex:373-380, 403-405`)**: parsing
Figure 3 with Figure 2's labeled PEG (no recovery expressions) throws `rpw` at line 5 and
halts without reaching the second error `semia`. -/
theorem javaError_noRecovery_throws_rpw :
    Eval javaLabeledGrammar javaLabeledGrammar.start javaErrorProgram
      (.err .rpw javaErrorLine5Suffix) :=
  evalFuel_sound 200 _ _ _ (by rfl)

/-- **Figure 3 Recovery from `rpw` (`main.tex:422-436`)**: attaching `(!FIRST(Stmt) .)*` to
`rpw` allows the parser to recover at line 5, resume parsing the loop body, and throw the
second error `semia` at line 7 (logging `rpw` followed by `semia`). -/
theorem javaError_withRpwRecovery_throws_semia :
    EvalRec javaWithRpwRecovery javaWithRpwRecovery.start javaErrorProgram
      (.err .semia javaErrorLine7Suffix)
      [(.rpw, javaErrorLine5Suffix), (.semia, javaErrorLine7Suffix)] :=
  evalRecFuel_sound 200 _ _ _ _ (by rfl)

/-- **Figure 3 Full Recovery (`main.tex:437-439`)**: attaching recovery expressions to both
`rpw` and `semia` parses the entire Figure 3 program to `.ok []` while logging both syntax
errors `[rpw, semia]`. -/
theorem javaError_fullRecovery_completes :
    EvalRec javaWithFullRecovery javaWithFullRecovery.start javaErrorProgram
      (.ok []) [(.rpw, javaErrorLine5Suffix), (.semia, javaErrorLine7Suffix)] :=
  evalRecFuel_sound 200 _ _ _ _ (by rfl)

/-- **Dangling Else Non-Disjointness (`main.tex:616-618`)**: in Figure 1's Java grammar,
`ELSE ∈ FOLLOW(IfStmt)`, so the choice `ELSE Stmt / ε` is not disjoint. -/
theorem javaGrammar_dangling_else :
    Lookahead.term .kwElse ∈ followNT javaGrammar .ifStmt ∧
    ¬ Disjoint
        (first javaGrammar (.seq (.term .kwElse) (.nonTerm .stmt)))
        (calck javaGrammar .eps (followNT javaGrammar .ifStmt)) := by
  have hElse : Lookahead.term .kwElse ∈ followNT javaGrammar .ifStmt := by
    rw [← setOf_followNTList_eq_followNT mem_javaNTs mem_javaTerms javaGrammar]
    decide
  refine ⟨hElse, fun hdisj ↦ ?_⟩
  have hL : Lookahead.term .kwElse ∈
      first javaGrammar (.seq (.term .kwElse) (.nonTerm .stmt)) := by
    rw [← setOf_firstExprList_eq_first mem_javaNTs mem_javaTerms javaGrammar]
    decide
  have hR : Lookahead.term .kwElse ∈
      calck javaGrammar .eps (followNT javaGrammar .ifStmt) := by
    rw [← setOf_followNTList_eq_followNT mem_javaNTs mem_javaTerms javaGrammar,
      ← setOf_calckList_eq_calck mem_javaNTs mem_javaTerms javaGrammar]
    decide
  exact Set.disjoint_left.mp hdisj hL hR

/-- **Algorithm 1 on Figure 1 (`main.tex:612-618`)**: annotating Figure 1 (excluding `Prog`,
matching Figure 2) inserts exactly 25 labels and produces the exact label placement of
Figure 2 on every rule except `IfStmt`, where `[Stmt]^else` is omitted due to the dangling
else. -/
theorem annotate_javaGrammar_matches_fig2_except_else :
    let res := annotateSubsetWithState javaNTs javaTerms javaAnnotatedNTs javaGrammar
    res.2.nextLabel = 25 ∧
    (∀ A : JavaNT, A ≠ .ifStmt →
      (res.1.rules A).eraseAllLabelNames = (javaLabeledGrammar.rules A).eraseAllLabelNames) ∧
    (res.1.rules .ifStmt).eraseAllLabelNames = javaIfStmtWithoutElseLabel ∧
    (res.1.rules .ifStmt).eraseAllLabelNames ≠
      (javaLabeledGrammar.rules .ifStmt).eraseAllLabelNames := by
  have hAll :
      let res := annotateSubsetWithState javaNTs javaTerms javaAnnotatedNTs javaGrammar
      ([JavaNT.prog, .blockStmt, .stmt, .ifStmt, .whileStmt, .decStmt, .assignStmt,
        .printStmt, .exp, .relExp, .addExp, .mulExp, .atomExp].map
          (fun A ↦ (res.1.rules A).eraseAllLabelNames), res.2.nextLabel) =
      ([JavaNT.prog, .blockStmt, .stmt, .ifStmt, .whileStmt, .decStmt, .assignStmt,
        .printStmt, .exp, .relExp, .addExp, .mulExp, .atomExp].map
          (fun A ↦ if A = .ifStmt then javaIfStmtWithoutElseLabel
            else (javaLabeledGrammar.rules A).eraseAllLabelNames), 25) := by
    rfl
  dsimp only at hAll ⊢
  obtain ⟨hRules, hCount⟩ := Prod.mk.inj hAll
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hRules
  obtain ⟨hProg, hBlock, hStmt, hIf, hWhile, hDec, hAssign, hPrint,
    hExp, hRel, hAdd, hMul, hAtom⟩ := hRules
  simp only [↓reduceIte, reduceCtorEq] at hProg hBlock hStmt hIf hWhile hDec hAssign hPrint
  simp only [↓reduceIte, reduceCtorEq] at hExp hRel hAdd hMul hAtom
  refine ⟨hCount, fun A hA ↦ ?_, hIf, ?_⟩
  · cases A with
    | ifStmt => exact (hA rfl).elim
    | prog => exact hProg
    | blockStmt => exact hBlock
    | stmt => exact hStmt
    | whileStmt => exact hWhile
    | decStmt => exact hDec
    | assignStmt => exact hAssign
    | printStmt => exact hPrint
    | exp => exact hExp
    | relExp => exact hRel
    | addExp => exact hAdd
    | mulExp => exact hMul
    | atomExp => exact hAtom
  · rw [hIf]
    intro heq
    have hcnt := congrArg ParsingExpr.throwCount heq
    exact absurd hcnt (by decide)

/-- **End-to-End Automatic Error Recovery on Figure 3**: the grammar automatically generated
by Algorithm 1 from Figure 1 (including generated recovery expressions `(!flw .)*`) recovers
from both syntax errors in Figure 3 and parses the complete program to `.ok []` with exactly
two logged errors at line 5 and line 7. -/
theorem annotate_javaGrammar_recovers_fig3 :
    let G' := (annotateSubsetWithState javaNTs javaTerms javaAnnotatedNTs javaGrammar).1
    ∃ l₁ l₂ : Empty ⊕ ℕ,
      EvalRec G' G'.start javaErrorProgram (.ok [])
        [(l₁, javaErrorLine5Suffix), (l₂, javaErrorLine7Suffix)] := by
  refine ⟨Sum.inr 7, Sum.inr 14, evalRecFuel_sound 200 _ _ _ _ (by rfl)⟩

end Papers.arxiv_2507_03629

end
