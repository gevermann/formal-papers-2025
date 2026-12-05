module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Ramos, Anjolina Oliveira, Ruy de
   Queiroz, Tiago de Veras, "A Modular Lean 4 Framework for Confluence and Strong Normalization
   of Lambda Calculi with Products and Sums", arXiv:2512.09280,
   https://arxiv.org/abs/2512.09280. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09280.Rewriting

/-!
# Term Rewriting and String Rewriting Case Studies via Newman's Lemma

This module formalizes Section 4.3 (`main.tex:337-344`) of `arXiv:2512.09280`:
1. Arithmetic expression term rewriting (`e ::= 0 | 1 | e + e | e * e`), proved terminating via
   expression size, locally confluent via critical pair analysis, and confluent via Newman's lemma.
2. String rewriting over `{a, b}*` with idempotency rules `aa → a` and `bb → b`, proved
   terminating via string length, locally confluent via critical pair analysis, and confluent
   via Newman's lemma.

## Main definitions

* `ArithExpr`, `ArithExpr.size`, `ArithStep`: arithmetic expressions and simplifying rewrite rules.
* `Sym`, `StrStep`: alphabet `{a, b}` and idempotent string rewriting (`aa → a`, `bb → b`).

## Main results

* `arith_terminating`, `arith_localConfluent`, `arith_confluent`: confluence of arithmetic
  expression rewriting via `Rewriting.newman`.
* `str_terminating`, `str_localConfluent`, `str_confluent`: confluence of `{a, b}*` idempotent
  string rewriting via `Rewriting.newman`.
-/

public section

namespace Papers.arxiv_2512_09280.CaseStudies

open Papers.arxiv_2512_09280.Rewriting

/-! ### Arithmetic Expression Term Rewriting (`main.tex:340-343`) -/

/-- Arithmetic expressions `e ::= 0 | 1 | e + e | e × e` (`main.tex:340`). -/
public inductive ArithExpr : Type where
  /-- Constant `0`. -/
  | zero : ArithExpr
  /-- Constant `1`. -/
  | one : ArithExpr
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : ArithExpr) : ArithExpr
  /-- Multiplication `e₁ × e₂`. -/
  | mul (e₁ e₂ : ArithExpr) : ArithExpr
  deriving DecidableEq, Repr

/-- Expression tree size measure used to establish termination. -/
@[expose] public def ArithExpr.size : ArithExpr → Nat
  | .zero => 1
  | .one => 1
  | .add e₁ e₂ => e₁.size + e₂.size + 1
  | .mul e₁ e₂ => e₁.size + e₂.size + 1

private lemma arithExpr_size_pos (e : ArithExpr) : 0 < e.size := by
  cases e <;> simp [ArithExpr.size]

/-- Single-step algebraic simplification rules for arithmetic expressions. -/
public inductive ArithStep : ArithExpr → ArithExpr → Prop where
  /-- `0 + e → e`. -/
  | addZeroL (e : ArithExpr) : ArithStep (.add .zero e) e
  /-- `e + 0 → e`. -/
  | addZeroR (e : ArithExpr) : ArithStep (.add e .zero) e
  /-- `0 × e → 0`. -/
  | mulZeroL (e : ArithExpr) : ArithStep (.mul .zero e) .zero
  /-- `e × 0 → 0`. -/
  | mulZeroR (e : ArithExpr) : ArithStep (.mul e .zero) .zero
  /-- `1 × e → e`. -/
  | mulOneL (e : ArithExpr) : ArithStep (.mul .one e) e
  /-- `e × 1 → e`. -/
  | mulOneR (e : ArithExpr) : ArithStep (.mul e .one) e
  /-- Left congruence for addition. -/
  | addL {e₁ e₁' : ArithExpr} (e₂ : ArithExpr) :
      ArithStep e₁ e₁' → ArithStep (.add e₁ e₂) (.add e₁' e₂)
  /-- Right congruence for addition. -/
  | addR (e₁ : ArithExpr) {e₂ e₂' : ArithExpr} :
      ArithStep e₂ e₂' → ArithStep (.add e₁ e₂) (.add e₁ e₂')
  /-- Left congruence for multiplication. -/
  | mulL {e₁ e₁' : ArithExpr} (e₂ : ArithExpr) :
      ArithStep e₁ e₁' → ArithStep (.mul e₁ e₂) (.mul e₁' e₂)
  /-- Right congruence for multiplication. -/
  | mulR (e₁ : ArithExpr) {e₂ e₂' : ArithExpr} :
      ArithStep e₂ e₂' → ArithStep (.mul e₁ e₂) (.mul e₁ e₂')

/-- Every arithmetic rewrite step strictly decreases expression size. -/
public theorem arithStep_size_lt {e₁ e₂ : ArithExpr} (h : ArithStep e₁ e₂) :
    e₂.size < e₁.size := by
  induction h with
  | addZeroL e => simp only [ArithExpr.size]; omega
  | addZeroR e => simp only [ArithExpr.size]; omega
  | mulZeroL e =>
    have hp := arithExpr_size_pos e
    simp only [ArithExpr.size]; omega
  | mulZeroR e =>
    have hp := arithExpr_size_pos e
    simp only [ArithExpr.size]; omega
  | mulOneL e => simp only [ArithExpr.size]; omega
  | mulOneR e => simp only [ArithExpr.size]; omega
  | addL _ _ ih => simp only [ArithExpr.size]; omega
  | addR _ _ ih => simp only [ArithExpr.size]; omega
  | mulL _ _ ih => simp only [ArithExpr.size]; omega
  | mulR _ _ ih => simp only [ArithExpr.size]; omega

/-- Arithmetic expression rewriting is terminating (`main.tex:342`). -/
public theorem arith_terminating : Terminating ArithStep :=
  Subrelation.wf (fun hab ↦ arithStep_size_lt hab) (InvImage.wf ArithExpr.size Nat.lt_wfRel.wf)

private lemma arithStar_addL {e₁ e₁' : ArithExpr} (e₂ : ArithExpr)
    (h : Star ArithStep e₁ e₁') : Star ArithStep (.add e₁ e₂) (.add e₁' e₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.addL e₂ hstep)

private lemma arithStar_addR (e₁ : ArithExpr) {e₂ e₂' : ArithExpr}
    (h : Star ArithStep e₂ e₂') : Star ArithStep (.add e₁ e₂) (.add e₁ e₂') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.addR e₁ hstep)

private lemma arithStar_mulL {e₁ e₁' : ArithExpr} (e₂ : ArithExpr)
    (h : Star ArithStep e₁ e₁') : Star ArithStep (.mul e₁ e₂) (.mul e₁' e₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.mulL e₂ hstep)

private lemma arithStar_mulR (e₁ : ArithExpr) {e₂ e₂' : ArithExpr}
    (h : Star ArithStep e₂ e₂') : Star ArithStep (.mul e₁ e₂) (.mul e₁ e₂') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.mulR e₁ hstep)

/-- Arithmetic expression rewriting is locally confluent by critical pair analysis
(`main.tex:342-343`). -/
public theorem arith_localConfluent : LocalConfluent ArithStep := by
  intro a b c hab hac
  induction hab generalizing c with
  | addZeroL e =>
    cases hac with
    | addZeroL => exact ⟨e, .refl, .refl⟩
    | addZeroR => exact ⟨.zero, .refl, .refl⟩
    | addL _ h => cases h
    | addR _ h => exact ⟨_, .single h, .single (.addZeroL _)⟩
  | addZeroR e =>
    cases hac with
    | addZeroL => exact ⟨.zero, .refl, .refl⟩
    | addZeroR => exact ⟨e, .refl, .refl⟩
    | addL _ h => exact ⟨_, .single h, .single (.addZeroR _)⟩
    | addR _ h => cases h
  | mulZeroL e =>
    cases hac with
    | mulZeroL => exact ⟨.zero, .refl, .refl⟩
    | mulZeroR => exact ⟨.zero, .refl, .refl⟩
    | mulOneR => exact ⟨.zero, .refl, .refl⟩
    | mulL _ h => cases h
    | mulR _ _ => exact ⟨.zero, .refl, .single (.mulZeroL _)⟩
  | mulZeroR e =>
    cases hac with
    | mulZeroL => exact ⟨.zero, .refl, .refl⟩
    | mulZeroR => exact ⟨.zero, .refl, .refl⟩
    | mulOneL => exact ⟨.zero, .refl, .refl⟩
    | mulL _ _ => exact ⟨.zero, .refl, .single (.mulZeroR _)⟩
    | mulR _ h => cases h
  | mulOneL e =>
    cases hac with
    | mulZeroR => exact ⟨.zero, .refl, .refl⟩
    | mulOneL => exact ⟨e, .refl, .refl⟩
    | mulOneR => exact ⟨.one, .refl, .refl⟩
    | mulL _ h => cases h
    | mulR _ h => exact ⟨_, .single h, .single (.mulOneL _)⟩
  | mulOneR e =>
    cases hac with
    | mulZeroL => exact ⟨.zero, .refl, .refl⟩
    | mulOneL => exact ⟨.one, .refl, .refl⟩
    | mulOneR => exact ⟨e, .refl, .refl⟩
    | mulL _ h => exact ⟨_, .single h, .single (.mulOneR _)⟩
    | mulR _ h => cases h
  | addL e₂ h1 ih =>
    cases hac with
    | addZeroL => cases h1
    | addZeroR => exact ⟨_, .single (.addZeroR _), .single h1⟩
    | addL _ h2 =>
      obtain ⟨d, hd1, hd2⟩ := ih h2
      exact ⟨.add d e₂, arithStar_addL e₂ hd1, arithStar_addL e₂ hd2⟩
    | addR _ h2 => exact ⟨.add _ _, .single (.addR _ h2), .single (.addL _ h1)⟩
  | addR e₁ h1 ih =>
    cases hac with
    | addZeroL => exact ⟨_, .single (.addZeroL _), .single h1⟩
    | addZeroR => cases h1
    | addL _ h2 => exact ⟨.add _ _, .single (.addL _ h2), .single (.addR _ h1)⟩
    | addR _ h2 =>
      obtain ⟨d, hd1, hd2⟩ := ih h2
      exact ⟨.add e₁ d, arithStar_addR e₁ hd1, arithStar_addR e₁ hd2⟩
  | mulL e₂ h1 ih =>
    cases hac with
    | mulZeroL => cases h1
    | mulZeroR => exact ⟨.zero, .single (.mulZeroR _), .refl⟩
    | mulOneL => cases h1
    | mulOneR => exact ⟨_, .single (.mulOneR _), .single h1⟩
    | mulL _ h2 =>
      obtain ⟨d, hd1, hd2⟩ := ih h2
      exact ⟨.mul d e₂, arithStar_mulL e₂ hd1, arithStar_mulL e₂ hd2⟩
    | mulR _ h2 => exact ⟨.mul _ _, .single (.mulR _ h2), .single (.mulL _ h1)⟩
  | mulR e₁ h1 ih =>
    cases hac with
    | mulZeroL => exact ⟨.zero, .single (.mulZeroL _), .refl⟩
    | mulZeroR => cases h1
    | mulOneL => exact ⟨_, .single (.mulOneL _), .single h1⟩
    | mulOneR => cases h1
    | mulL _ h2 => exact ⟨.mul _ _, .single (.mulL _ h2), .single (.mulR _ h1)⟩
    | mulR _ h2 =>
      obtain ⟨d, hd1, hd2⟩ := ih h2
      exact ⟨.mul e₁ d, arithStar_mulR e₁ hd1, arithStar_mulR e₁ hd2⟩

/-- Arithmetic expression rewriting is confluent by Newman's lemma (`main.tex:339-343`). -/
public theorem arith_confluent : Confluent ArithStep :=
  newman arith_terminating arith_localConfluent

/-! ### String Rewriting over `{a, b}*` with `aa → a`, `bb → b` (`main.tex:340-343`) -/

/-- Two-letter alphabet `{a, b}` (`main.tex:341`). -/
public inductive Sym : Type where
  /-- Letter `a`. -/
  | a : Sym
  /-- Letter `b`. -/
  | b : Sym
  deriving DecidableEq, Repr

/-- Single-step string rewriting over `{a, b}*` with idempotency rules `aa → a` and `bb → b`
(`main.tex:341-342`). -/
public inductive StrStep : List Sym → List Sym → Prop where
  /-- Rule `aa → a` at the head of the string. -/
  | aa (rest : List Sym) : StrStep (.a :: .a :: rest) (.a :: rest)
  /-- Rule `bb → b` at the head of the string. -/
  | bb (rest : List Sym) : StrStep (.b :: .b :: rest) (.b :: rest)
  /-- Context closure: rewrite inside the tail of the string. -/
  | cons (c : Sym) {u v : List Sym} : StrStep u v → StrStep (c :: u) (c :: v)

/-- Contextual characterization of `StrStep`: `w₁ → w₂` iff `w₁ = u ++ [c, c] ++ v` and
`w₂ = u ++ [c] ++ v` for some prefix `u`, suffix `v`, and letter `c ∈ {a, b}`. -/
public theorem strStep_iff_ctx (w₁ w₂ : List Sym) :
    StrStep w₁ w₂ ↔
      ∃ (u v : List Sym) (c : Sym), w₁ = u ++ [c, c] ++ v ∧ w₂ = u ++ [c] ++ v := by
  constructor
  · intro h
    induction h with
    | aa rest => exact ⟨[], rest, .a, rfl, rfl⟩
    | bb rest => exact ⟨[], rest, .b, rfl, rfl⟩
    | cons c _ ih =>
      obtain ⟨u, v, d, rfl, rfl⟩ := ih
      exact ⟨c :: u, v, d, rfl, rfl⟩
  · rintro ⟨u, v, c, rfl, rfl⟩
    induction u with
    | nil =>
      cases c with
      | a => exact .aa v
      | b => exact .bb v
    | cons x xs ih => exact .cons x ih

/-- Every string rewrite step strictly decreases string length. -/
public theorem strStep_length_lt {u v : List Sym} (h : StrStep u v) : v.length < u.length := by
  induction h with
  | aa rest => simp
  | bb rest => simp
  | cons _ _ ih => simp; omega

/-- String rewriting with `aa → a`, `bb → b` is terminating (`main.tex:342`). -/
public theorem str_terminating : Terminating StrStep :=
  Subrelation.wf (fun hab ↦ strStep_length_lt hab) (InvImage.wf List.length Nat.lt_wfRel.wf)

private lemma strStar_cons (c : Sym) {u v : List Sym} (h : Star StrStep u v) :
    Star StrStep (c :: u) (c :: v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.cons c hstep)

/-- String rewriting with `aa → a`, `bb → b` is locally confluent by critical pair analysis
(`main.tex:342-343`). -/
public theorem str_localConfluent : LocalConfluent StrStep := by
  intro w w₁ w₂ h1 h2
  induction h1 generalizing w₂ with
  | aa rest =>
    cases h2 with
    | aa => exact ⟨.a :: rest, .refl, .refl⟩
    | cons _ h2' =>
      cases h2' with
      | aa rest' => exact ⟨.a :: .a :: rest', .refl, .refl⟩
      | cons _ hrest => exact ⟨.a :: _, .single (.cons .a hrest), .single (.aa _)⟩
  | bb rest =>
    cases h2 with
    | bb => exact ⟨.b :: rest, .refl, .refl⟩
    | cons _ h2' =>
      cases h2' with
      | bb rest' => exact ⟨.b :: .b :: rest', .refl, .refl⟩
      | cons _ hrest => exact ⟨.b :: _, .single (.cons .b hrest), .single (.bb _)⟩
  | cons c h1' ih =>
    cases h2 with
    | aa rest =>
      cases h1' with
      | aa rest' => exact ⟨.a :: .a :: rest', .refl, .refl⟩
      | cons _ hrest => exact ⟨.a :: _, .single (.aa _), .single (.cons .a hrest)⟩
    | bb rest =>
      cases h1' with
      | bb rest' => exact ⟨.b :: .b :: rest', .refl, .refl⟩
      | cons _ hrest => exact ⟨.b :: _, .single (.bb _), .single (.cons .b hrest)⟩
    | cons _ h2' =>
      obtain ⟨d, hd1, hd2⟩ := ih h2'
      exact ⟨c :: d, strStar_cons c hd1, strStar_cons c hd2⟩

/-- String rewriting over `{a, b}*` with `aa → a`, `bb → b` is confluent by Newman's lemma
(`main.tex:340-343`). -/
public theorem str_confluent : Confluent StrStep :=
  newman str_terminating str_localConfluent

/-- Non-vacuity witness for both Newman's lemma case studies. -/
public theorem caseStudies_nonvacuity :
    (∃ e e₁ e₂ : ArithExpr,
      ArithStep e e₁ ∧ ArithStep e e₂ ∧ e₁ ≠ e₂ ∧ Joinable ArithStep e₁ e₂) ∧
    (∃ w w₁ w₂ : List Sym,
      StrStep w w₁ ∧ StrStep w w₂ ∧ w₁ ≠ w₂ ∧ Joinable StrStep w₁ w₂) := by
  refine ⟨?_, ?_⟩
  · let e : ArithExpr := .add (.add .zero .one) .zero
    let e₁ : ArithExpr := .add .one .zero
    let e₂ : ArithExpr := .add .zero .one
    have h1 : ArithStep e e₁ := .addL .zero (.addZeroL .one)
    have h2 : ArithStep e e₂ := .addZeroR (.add .zero .one)
    exact ⟨e, e₁, e₂, h1, h2, by decide, arith_confluent (.single h1) (.single h2)⟩
  · let w : List Sym := [.a, .a, .b, .b]
    let w₁ : List Sym := [.a, .b, .b]
    let w₂ : List Sym := [.a, .a, .b]
    have h1 : StrStep w w₁ := .aa [.b, .b]
    have h2 : StrStep w w₂ := .cons .a (.cons .a (.bb []))
    exact ⟨w, w₁, w₂, h1, h2, by decide, str_confluent (.single h1) (.single h2)⟩

end Papers.arxiv_2512_09280.CaseStudies
