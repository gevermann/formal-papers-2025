module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, Chris Martens, Frank
   Pfenning, "Substructural Parametricity", arXiv:2503.03153, https://arxiv.org/abs/2503.03153.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03153.Syntax

/-!
# Call-by-Value Big-Step Operational Semantics

Big-step operational semantics `e ↪ v` (Figures 2 and 5 of `arXiv:2503.03153`, extended with
application of structurally recursive functions `fix f x body`), together with determinism,
value evaluation, closedness preservation, and reverse-evaluation lemmas.

## Main definitions

- `Papers.arxiv_2503_03153.Eval`: big-step evaluation relation `e ↪ v`.
- `Papers.arxiv_2503_03153.foldrExpr`: iterated right-fold expression
  `g(v₁, g(v₂, ..., g(vₙ, b)))`.

## Main results

- `Papers.arxiv_2503_03153.Eval.deterministic`: uniqueness of big-step evaluation results.
- `Papers.arxiv_2503_03153.Eval.isClosed`: closedness preservation under evaluation.
- `Papers.arxiv_2503_03153.Eval.app_of_left`: reverse-evaluation congruence for function
  application.
-/

public section

namespace Papers.arxiv_2503_03153

/-- Call-by-value big-step operational semantics `e ↪ v` (Figures 2 and 5, plus recursive function
application). -/
public inductive Eval : Expr → Val → Prop where
  | unit : Eval .unit .unit
  | lam (x : Var) (body : Expr) : Eval (.lam x body) (.lam x body)
  | fix (f x : Var) (body : Expr) : Eval (.fix f x body) (.fix f x body)
  | appLam {e₁ e₂ body : Expr} {x : Var} {v₂ v : Val} :
      Eval e₁ (.lam x body) →
      Eval e₂ v₂ →
      Eval (body.subst x v₂.toExpr) v →
      Eval (.app e₁ e₂) v
  | appFix {e₁ e₂ body : Expr} {f x : Var} {v₂ v : Val} :
      Eval e₁ (.fix f x body) →
      Eval e₂ v₂ →
      Eval ((body.subst x v₂.toExpr).subst f (Val.fix f x body).toExpr) v →
      Eval (.app e₁ e₂) v
  | pair {e₁ e₂ : Expr} {v₁ v₂ : Val} :
      Eval e₁ v₁ →
      Eval e₂ v₂ →
      Eval (.pair e₁ e₂) (.pair v₁ v₂)
  | matchPair {e body : Expr} {x y : Var} {v₁ v₂ v' : Val} :
      Eval e (.pair v₁ v₂) →
      Eval ((body.subst y v₂.toExpr).subst x v₁.toExpr) v' →
      Eval (.matchPair e x y body) v'
  | matchUnit {e body : Expr} {v' : Val} :
      Eval e .unit →
      Eval body v' →
      Eval (.matchUnit e body) v'
  | inj {l : Label} {e : Expr} {v : Val} :
      Eval e v →
      Eval (.inj l e) (.inj l v)
  | matchSum {e body : Expr} {bs : List (Label × Var × Expr)} {l : Label} {x : Var}
      {v v' : Val} :
      Eval e (.inj l v) →
      bs.lookup l = some (x, body) →
      Eval (body.subst x v.toExpr) v' →
      Eval (.matchSum e bs) v'

/-- Every value evaluates to itself. -/
public theorem eval_val (v : Val) : Eval v.toExpr v := by
  induction v with
  | unit => exact .unit
  | lam x body => exact .lam x body
  | fix f x body => exact .fix f x body
  | pair v₁ v₂ ih₁ ih₂ => exact .pair ih₁ ih₂
  | inj l v ih => exact .inj ih

/-- Every closed value evaluates to its underlying value. -/
public theorem eval_closedVal (v : ClosedVal) : Eval v.toExpr v.val :=
  eval_val v.val

/-- Big-step evaluation is deterministic. -/
public theorem Eval.deterministic {e : Expr} {v₁ v₂ : Val}
    (h₁ : Eval e v₁) (h₂ : Eval e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | unit => cases h₂; rfl
  | lam => cases h₂; rfl
  | fix => cases h₂; rfl
  | appLam he₁ he₂ hbody ih₁ ih₂ ihb =>
      cases h₂ with
      | appLam he₁' he₂' hbody' =>
          have hlam := ih₁ he₁'
          have hv₂ := ih₂ he₂'
          cases hlam
          subst hv₂
          exact ihb hbody'
      | appFix he₁' _ _ =>
          have h := ih₁ he₁'
          cases h
  | appFix he₁ he₂ hbody ih₁ ih₂ ihb =>
      cases h₂ with
      | appLam he₁' _ _ =>
          have h := ih₁ he₁'
          cases h
      | appFix he₁' he₂' hbody' =>
          have hfix := ih₁ he₁'
          have hv₂ := ih₂ he₂'
          cases hfix
          subst hv₂
          exact ihb hbody'
  | pair he₁ he₂ ih₁ ih₂ =>
      cases h₂ with
      | pair he₁' he₂' =>
          rw [ih₁ he₁', ih₂ he₂']
  | matchPair he hbody ihe ihb =>
      cases h₂ with
      | matchPair he' hbody' =>
          have hp := ihe he'
          cases hp
          exact ihb hbody'
  | matchUnit he hbody _ ihb =>
      cases h₂ with
      | matchUnit _ hbody' => exact ihb hbody'
  | inj he ih =>
      cases h₂ with
      | inj he' => rw [ih he']
  | matchSum he hlook hbody ihe ihb =>
      cases h₂ with
      | matchSum he' hlook' hbody' =>
          have hi := ihe he'
          cases hi
          rw [hlook] at hlook'
          cases hlook'
          exact ihb hbody'

/-- A value evaluates only to itself. -/
public theorem eval_val_iff {v w : Val} : Eval v.toExpr w ↔ w = v :=
  ⟨fun h ↦ h.deterministic (eval_val v), fun h ↦ h ▸ eval_val v⟩

/-- Big-step evaluation preserves closedness of expressions. -/
public theorem Eval.isClosed {e : Expr} {v : Val} (h : Eval e v) (hc : e.IsClosed) :
    v.toExpr.IsClosed := by
  induction h with
  | unit => exact hc
  | lam => exact hc
  | fix => exact hc
  | @appLam e₁ e₂ body x v₂ v he₁ he₂ hbody ih₁ ih₂ ihb =>
      have hc₁ : e₁.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hc₂ : e₂.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hlam : (Val.lam x body).toExpr.IsClosed := ih₁ hc₁
      have hv₂ : v₂.toExpr.IsClosed := ih₂ hc₂
      apply ihb
      intro z hz
      have hr := body.mem_freeVars_subst hv₂ hz
      exact hlam z (by simp [hr.1, hr.2])
  | @appFix e₁ e₂ body f x v₂ v he₁ he₂ hbody ih₁ ih₂ ihb =>
      have hc₁ : e₁.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hc₂ : e₂.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hfix : (Val.fix f x body).toExpr.IsClosed := ih₁ hc₁
      have hv₂ : v₂.toExpr.IsClosed := ih₂ hc₂
      apply ihb
      intro z hz
      have hr₁ := (body.subst x v₂.toExpr).mem_freeVars_subst hfix hz
      have hr₂ := body.mem_freeVars_subst hv₂ hr₁.1
      exact hfix z (by simp [hr₂.1, hr₁.2, hr₂.2])
  | @pair e₁ e₂ v₁ v₂ he₁ he₂ ih₁ ih₂ =>
      have hc₁ : e₁.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hc₂ : e₂.IsClosed := fun z hz ↦ hc z (by simp [hz])
      intro z hz
      simp only [Val.toExpr_pair, Expr.freeVars_pair, List.mem_append] at hz
      rcases hz with h₁ | h₂
      · exact ih₁ hc₁ z h₁
      · exact ih₂ hc₂ z h₂
  | @matchPair e body x y v₁ v₂ v' he hbody ihe ihb =>
      have hce : e.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hp : (Val.pair v₁ v₂).toExpr.IsClosed := ihe hce
      have hv₁ := Val.closed_pair_left hp
      have hv₂ := Val.closed_pair_right hp
      apply ihb
      intro z hz
      have hr₁ := (body.subst y v₂.toExpr).mem_freeVars_subst hv₁ hz
      have hr₂ := body.mem_freeVars_subst hv₂ hr₁.1
      exact hc z (by simp [hr₂.1, hr₁.2, hr₂.2])
  | matchUnit _ _ _ ihb =>
      exact ihb fun z hz ↦ hc z (by simp [hz])
  | inj _ ih => exact ih hc
  | @matchSum e body bs l x v v' he hlook _ ihe ihb =>
      have hce : e.IsClosed := fun z hz ↦ hc z (by simp [hz])
      have hi : (Val.inj l v).toExpr.IsClosed := ihe hce
      have hv := Val.closed_inj hi
      apply ihb
      intro z hz
      have hr := body.mem_freeVars_subst hv hz
      apply hc z
      simp only [Expr.freeVars_matchSum, Expr.freeVarsBranches_eq_flatMap, List.mem_append]
      right
      exact List.mem_flatMap.mpr ⟨(l, x, body), mem_of_lookup_eq_some hlook, by simp [hr.1, hr.2]⟩

/-- Reverse evaluation on the function position of an application. -/
public theorem Eval.app_of_left {e₁ e₂ : Expr} {v₁ v : Val}
    (h₁ : Eval e₁ v₁) (happ : Eval (.app v₁.toExpr e₂) v) : Eval (.app e₁ e₂) v := by
  cases happ with
  | appLam hf ha hb =>
      have heq := eval_val_iff.mp hf
      subst heq
      exact .appLam h₁ ha hb
  | appFix hf ha hb =>
      have heq := eval_val_iff.mp hf
      subst heq
      exact .appFix h₁ ha hb

/-- Reverse evaluation on the argument position of an application. -/
public theorem Eval.app_of_right {e₁ e₂ : Expr} {v₂ v : Val}
    (h₂ : Eval e₂ v₂) (happ : Eval (.app e₁ v₂.toExpr) v) : Eval (.app e₁ e₂) v := by
  cases happ with
  | appLam hf ha hb =>
      have heq := eval_val_iff.mp ha
      subst heq
      exact .appLam hf h₂ hb
  | appFix hf ha hb =>
      have heq := eval_val_iff.mp ha
      subst heq
      exact .appFix hf h₂ hb

/-- Applying a lambda abstraction to a value evaluates whenever the substituted body evaluates. -/
public theorem Eval.app_lam_of_subst {x : Var} {body : Expr} {v₂ v : Val}
    (h : Eval (body.subst x v₂.toExpr) v) : Eval (.app (.lam x body) v₂.toExpr) v :=
  .appLam (.lam x body) (eval_val v₂) h

/-- Applying a recursive function to a value evaluates whenever the unfolded body evaluates. -/
public theorem Eval.app_fix_of_subst {f x : Var} {body : Expr} {v₂ v : Val}
    (h : Eval ((body.subst x v₂.toExpr).subst f (Val.fix f x body).toExpr) v) :
    Eval (.app (.fix f x body) v₂.toExpr) v :=
  .appFix (.fix f x body) (eval_val v₂) h

/-- Iterated right-fold expression `g(v₁, g(v₂, ..., g(vₙ, b)))` (Section 7). -/
@[expose] public def foldrExpr (g b : Expr) : List Expr → Expr
  | [] => b
  | v :: vs => .app g (.pair v (foldrExpr g b vs))

/-- Evaluation of `foldrExpr` on the empty list. -/
public theorem eval_foldrExpr_nil {g b : ClosedVal} {w : Val} :
    Eval (foldrExpr g.toExpr b.toExpr []) w ↔ w = b.val :=
  eval_val_iff

/-- Evaluation of `foldrExpr` on a nonempty list of values. -/
public theorem eval_foldrExpr_cons {g b v : ClosedVal} {vs : List ClosedVal} {w : Val} :
    Eval (foldrExpr g.toExpr b.toExpr (v.toExpr :: vs.map ClosedVal.toExpr)) w ↔
      ∃ w' : Val, Eval (foldrExpr g.toExpr b.toExpr (vs.map ClosedVal.toExpr)) w' ∧
        Eval (.app g.toExpr (.pair v.toExpr w'.toExpr)) w := by
  constructor
  · intro h
    cases h with
    | appLam hf ha hb =>
        cases ha with
        | pair hv hrest =>
            have hveq := eval_val_iff.mp hv
            subst hveq
            exact ⟨_, hrest, .appLam hf (.pair (eval_val v.val) (eval_val _)) hb⟩
    | appFix hf ha hb =>
        cases ha with
        | pair hv hrest =>
            have hveq := eval_val_iff.mp hv
            subst hveq
            exact ⟨_, hrest, .appFix hf (.pair (eval_val v.val) (eval_val _)) hb⟩
  · rintro ⟨w', hrest, hstep⟩
    exact Eval.app_of_right (.pair (eval_val v.val) hrest) hstep

end Papers.arxiv_2503_03153
