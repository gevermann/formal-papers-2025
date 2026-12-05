module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Gluing
import Mathlib.Tactic.Linarith

/-!
# Semantic Skolemization for Prenex Formulas in Gödel Logics

This module formalizes Section 4 (`Skolemization`, `main.tex:824-966`) of `arXiv:2512.05772`.

## Main definitions

* `skolemExpansion`, `skolemInl`: language expansion adding fresh Skolem function symbols of
  every arity without raising the universe level.
* `skolemAux`, `skolemValid`, `skolemSat`: polarity-aware validity-Skolemization `A^S` and
  1-satisfiability-Skolemization `A^{S_sat}` (Definition 9, `main.tex:836-860`).

## Main results

* `entails_prenex_iff_skolemValid`: Validity Skolemization for all prenex formulas across all
  Gödel logics (`Γ ⊩_V Q x̄ A(x̄) ↔ Γ ⊩_V (Q x̄ A(x̄))^S`, Lemma 3, `lemma1`, `main.tex:895-940`).
* `valid_prenex_iff_skolemValid`: validity specialization (`Valid V φ ↔ Valid V (skolemValid φ)`).
* `isExPrenex_skolemValid`, `isFuncFree_skolemValid_of_isBSValid`: validity-Skolemization of a
  prenex (resp. BS) formula is purely existential (resp. purely existential and function-free).
* `sat₁_prenex_iff_skolemSat`: 1-satisfiability Skolemization for prenex formulas (Proposition 4,
  `main.tex:959-965`).
* `valid_skolemValid_example2a`, `not_valid_example2a_VDown`, `valid_skolemValid_example2b`,
  `not_valid_example2b_VStd`: failure of general (non-prenex) Skolemization (Example 2,
  `main.tex:877-884`).
* `example1_fc_valid_vs_orig_invalid`: witness for the `f(c)` vs `f(y)` discrepancy in Example 1
  (`main.tex:862-864`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Fresh Skolem function expansion -/

/-- Expand a language `L` with a countable supply of fresh Skolem function symbols of every
arity, keeping the same universe level `Language.{u, v}`. -/
@[expose] def skolemExpansion (L : Language.{u, v}) : Language.{u, v} where
  Functions n := L.Functions n ⊕ ULift.{u} ℕ
  Relations n := L.Relations n

/-- Canonical embedding of `L` into `skolemExpansion L`. -/
@[expose] def skolemInl (L : Language.{u, v}) : L →ᴸ skolemExpansion L where
  onFunction {_} f := Sum.inl f
  onRelation {_} R := R

/-- The `id`-th fresh `k`-ary Skolem function symbol in `skolemExpansion L`. -/
@[expose] def skolemFunc (L : Language.{u, v}) (k id : ℕ) : (skolemExpansion L).Functions k :=
  Sum.inr ⟨id⟩

/-! ### Polarity-aware Skolemization (Definition 9, `main.tex:836-860`) -/

section SkolemDef

variable {L : Language.{u, v}} {α : Type w}

/-- Lift a Skolem term environment `env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m)` under one
weak quantifier binder. -/
private def liftSkolemEnv {n m : ℕ}
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m)) :
    Fin (n + 1) → (skolemExpansion L).Term (α ⊕ Fin (m + 1)) :=
  Fin.snoc (fun i ↦ (env i).relabel (Sum.map id Fin.castSucc)) (.var (.inr (Fin.last m)))

/-- Extend a Skolem term environment by replacing the outermost strong quantifier with `t`. -/
private def bindSkolemEnv {n m : ℕ}
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m))
    (t : (skolemExpansion L).Term (α ⊕ Fin m)) :
    Fin (n + 1) → (skolemExpansion L).Term (α ⊕ Fin m) :=
  Fin.snoc env t

/-- Structural top-down polarity-aware Skolemization (Definition 9, `main.tex:836-860`).
At polarity `p`:
- strong `∀` (`p = .pos`) is replaced by `f_id(weakEx)`;
- strong `∃` (`p = .neg`) is replaced by `f_id(weakAll)`;
- weak quantifiers remain and append their de Bruijn index to `weakEx` / `weakAll`.
Returns the Skolemized formula together with the next unused Skolem identifier. -/
def skolemAux : ∀ {n m : ℕ}, Polarity → ℕ →
    (Fin n → (skolemExpansion L).Term (α ⊕ Fin m)) →
    List (Fin m) → List (Fin m) → GFormula L α n → GFormula (skolemExpansion L) α m × ℕ
  | _, _, _, nextId, _, _, _, .bot => (.bot, nextId)
  | _, _, _, nextId, env, _, _, .rel R ts =>
    let sub : α ⊕ Fin _ → (skolemExpansion L).Term (α ⊕ Fin _) :=
      Sum.elim (fun a ↦ .var (.inl a)) env
    (.rel ((skolemInl L).onRelation R) (fun i ↦ ((skolemInl L).onTerm (ts i)).subst sub), nextId)
  | _, _, p, nextId, env, wAll, wEx, .and φ ψ =>
    let r₁ := skolemAux p nextId env wAll wEx φ
    let r₂ := skolemAux p r₁.2 env wAll wEx ψ
    (r₁.1.and r₂.1, r₂.2)
  | _, _, p, nextId, env, wAll, wEx, .or φ ψ =>
    let r₁ := skolemAux p nextId env wAll wEx φ
    let r₂ := skolemAux p r₁.2 env wAll wEx ψ
    (r₁.1.or r₂.1, r₂.2)
  | _, _, p, nextId, env, wAll, wEx, .imp φ ψ =>
    let r₁ := skolemAux p.flip nextId env wAll wEx φ
    let r₂ := skolemAux p r₁.2 env wAll wEx ψ
    (r₁.1.imp r₂.1, r₂.2)
  | _, m, .pos, nextId, env, wAll, wEx, .all φ =>
    let skTerm : (skolemExpansion L).Term (α ⊕ Fin m) :=
      Term.func (skolemFunc L wEx.length nextId) (fun i ↦ Term.var (.inr (wEx[i])))
    skolemAux .pos (nextId + 1) (bindSkolemEnv env skTerm) wAll wEx φ
  | _, m, .neg, nextId, env, wAll, wEx, .all φ =>
    let wAll' := wAll.map Fin.castSucc ++ [Fin.last m]
    let wEx' := wEx.map Fin.castSucc
    let r := skolemAux .neg nextId (liftSkolemEnv env) wAll' wEx' φ
    (r.1.all, r.2)
  | _, m, .pos, nextId, env, wAll, wEx, .ex φ =>
    let wAll' := wAll.map Fin.castSucc
    let wEx' := wEx.map Fin.castSucc ++ [Fin.last m]
    let r := skolemAux .pos nextId (liftSkolemEnv env) wAll' wEx' φ
    (r.1.ex, r.2)
  | _, m, .neg, nextId, env, wAll, wEx, .ex φ =>
    let skTerm : (skolemExpansion L).Term (α ⊕ Fin m) :=
      Term.func (skolemFunc L wAll.length nextId) (fun i ↦ Term.var (.inr (wAll[i])))
    skolemAux .neg (nextId + 1) (bindSkolemEnv env skTerm) wAll wEx φ

/-- Validity-Skolemization `A^S` of a sentence (Definition 9, `main.tex:836-858`). -/
def skolemValid (φ : GSentence L) : GSentence (skolemExpansion L) :=
  (skolemAux .pos 0 Fin.elim0 [] [] φ).1

/-- 1-satisfiability-Skolemization `A^{S_sat}` of a sentence (Definition 9, `main.tex:859`). -/
def skolemSat (φ : GSentence L) : GSentence (skolemExpansion L) :=
  (skolemAux .neg 0 Fin.elim0 [] [] φ).1

end SkolemDef

/-! ### Structural properties of Skolemization -/

section SkolemStructural

variable {L : Language.{u, v}} {α : Type w}

private theorem isQF_skolemAux {n m : ℕ} (p : Polarity) (nextId : ℕ)
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m)) (wAll wEx : List (Fin m))
    {φ : GFormula L α n} (hqf : φ.IsQF) :
    (skolemAux p nextId env wAll wEx φ).1.IsQF := by
  induction φ generalizing p nextId with
  | bot => exact GFormula.isQF_bot
  | rel _ _ => exact GFormula.isQF_rel _ _
  | and φ ψ ih₁ ih₂ =>
    rcases GFormula.isQF_and_iff.mp hqf with ⟨h₁, h₂⟩
    exact GFormula.isQF_and_iff.mpr ⟨ih₁ p nextId env h₁, ih₂ p _ env h₂⟩
  | or φ ψ ih₁ ih₂ =>
    rcases GFormula.isQF_or_iff.mp hqf with ⟨h₁, h₂⟩
    exact GFormula.isQF_or_iff.mpr ⟨ih₁ p nextId env h₁, ih₂ p _ env h₂⟩
  | imp φ ψ ih₁ ih₂ =>
    rcases GFormula.isQF_imp_iff.mp hqf with ⟨h₁, h₂⟩
    exact GFormula.isQF_imp_iff.mpr ⟨ih₁ p.flip nextId env h₁, ih₂ p _ env h₂⟩
  | all φ => exact False.elim (GFormula.not_isQF_all φ hqf)
  | ex φ => exact False.elim (GFormula.not_isQF_ex φ hqf)

private theorem isExPrenex_skolemAux_pos {n m : ℕ} (nextId : ℕ)
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m)) (wAll wEx : List (Fin m))
    {φ : GFormula L α n} (hp : φ.IsPrenex) :
    (skolemAux .pos nextId env wAll wEx φ).1.IsExPrenex := by
  induction hp generalizing m nextId with
  | of_isQF hqf => exact .of_isQF (isQF_skolemAux .pos nextId env wAll wEx hqf)
  | all _ ih => exact ih (nextId + 1) _ wAll wEx
  | ex _ ih => exact .ex (ih nextId _ _ _)

private theorem isAllPrenex_skolemAux_neg {n m : ℕ} (nextId : ℕ)
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m)) (wAll wEx : List (Fin m))
    {φ : GFormula L α n} (hp : φ.IsPrenex) :
    (skolemAux .neg nextId env wAll wEx φ).1.IsAllPrenex := by
  induction hp generalizing m nextId with
  | of_isQF hqf => exact .of_isQF (isQF_skolemAux .neg nextId env wAll wEx hqf)
  | all _ ih => exact .all (ih nextId _ _ _)
  | ex _ ih => exact ih (nextId + 1) _ wAll wEx

/-- Validity-Skolemization of any prenex sentence is purely existential (`∃* ψ`). -/
theorem isExPrenex_skolemValid {φ : GSentence L} (hp : φ.IsPrenex) :
    (skolemValid φ).IsExPrenex :=
  isExPrenex_skolemAux_pos 0 Fin.elim0 [] [] hp

/-- 1-satisfiability-Skolemization of any prenex sentence is purely universal (`∀* ψ`). -/
theorem isAllPrenex_skolemSat {φ : GSentence L} (hp : φ.IsPrenex) :
    (skolemSat φ).IsAllPrenex :=
  isAllPrenex_skolemAux_neg 0 Fin.elim0 [] [] hp

private theorem termIsFuncFree_subst {L' : Language} {β γ : Type*} {t : L'.Term β}
    {σ : β → L'.Term γ} (ht : GFormula.TermIsFuncFree t)
    (hσ : ∀ b, GFormula.TermIsFuncFree (σ b)) :
    GFormula.TermIsFuncFree (t.subst σ) := by
  cases t with
  | var b => exact hσ b
  | @func k f ts =>
    cases k with
    | zero => exact GFormula.termIsFuncFree_const f _
    | succ k => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)

private theorem termIsFuncFree_onTerm_skolemInl {β : Type*} {t : L.Term β}
    (ht : GFormula.TermIsFuncFree t) :
    GFormula.TermIsFuncFree ((skolemInl L).onTerm t) := by
  cases t with
  | var _ => exact GFormula.termIsFuncFree_var _
  | @func k f ts =>
    cases k with
    | zero => exact GFormula.termIsFuncFree_const _ _
    | succ k => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)

private theorem termIsFuncFree_relabel {L' : Language} {β γ : Type*} (g : β → γ)
    {t : L'.Term β} (ht : GFormula.TermIsFuncFree t) :
    GFormula.TermIsFuncFree (t.relabel g) := by
  cases t with
  | var _ => exact GFormula.termIsFuncFree_var _
  | @func k f ts =>
    cases k with
    | zero => exact GFormula.termIsFuncFree_const f _
    | succ k => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)

private theorem isFuncFree_skolemAux_of_isQF {n m : ℕ} (p : Polarity) (nextId : ℕ)
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m))
    (henv : ∀ i, GFormula.TermIsFuncFree (env i)) (wAll wEx : List (Fin m))
    {φ : GFormula L α n} (hqf : φ.IsQF) (hff : φ.IsFuncFree) :
    (skolemAux p nextId env wAll wEx φ).1.IsFuncFree := by
  induction φ generalizing p nextId with
  | bot => exact GFormula.isFuncFree_bot
  | rel R ts =>
    refine GFormula.isFuncFree_rel_iff.mpr fun i ↦
      termIsFuncFree_subst (termIsFuncFree_onTerm_skolemInl
        (GFormula.isFuncFree_rel_iff.mp hff i)) ?_
    intro x; cases x with
    | inl a => exact GFormula.termIsFuncFree_var _
    | inr j => exact henv j
  | and a b ih₁ ih₂ =>
    exact GFormula.isFuncFree_and_iff.mpr
      ⟨ih₁ p nextId env henv (GFormula.isQF_and_iff.mp hqf).1
        (GFormula.isFuncFree_and_iff.mp hff).1,
       ih₂ p _ env henv (GFormula.isQF_and_iff.mp hqf).2
        (GFormula.isFuncFree_and_iff.mp hff).2⟩
  | or a b ih₁ ih₂ =>
    exact GFormula.isFuncFree_or_iff.mpr
      ⟨ih₁ p nextId env henv (GFormula.isQF_or_iff.mp hqf).1
        (GFormula.isFuncFree_or_iff.mp hff).1,
       ih₂ p _ env henv (GFormula.isQF_or_iff.mp hqf).2
        (GFormula.isFuncFree_or_iff.mp hff).2⟩
  | imp a b ih₁ ih₂ =>
    exact GFormula.isFuncFree_imp_iff.mpr
      ⟨ih₁ p.flip nextId env henv (GFormula.isQF_imp_iff.mp hqf).1
        (GFormula.isFuncFree_imp_iff.mp hff).1,
       ih₂ p _ env henv (GFormula.isQF_imp_iff.mp hqf).2
        (GFormula.isFuncFree_imp_iff.mp hff).2⟩
  | all c => exact False.elim (GFormula.not_isQF_all c hqf)
  | ex c => exact False.elim (GFormula.not_isQF_ex c hqf)

private theorem isFuncFree_skolemAux_of_isAllEx {n m : ℕ} (nextId : ℕ)
    (env : Fin n → (skolemExpansion L).Term (α ⊕ Fin m))
    (henv : ∀ i, GFormula.TermIsFuncFree (env i))
    (wAll : List (Fin m)) {φ : GFormula L α n}
    (hpre : φ.IsAllExPrenex) (hff : φ.IsFuncFree) :
    (skolemAux .pos nextId env wAll [] φ).1.IsFuncFree := by
  have hEx : ∀ {n' m' : ℕ} (id' : ℕ) (e' : Fin n' → (skolemExpansion L).Term (α ⊕ Fin m'))
      (_ : ∀ i, GFormula.TermIsFuncFree (e' i)) (wa we : List (Fin m'))
      {ψ : GFormula L α n'}, ψ.IsExPrenex → ψ.IsFuncFree →
      (skolemAux .pos id' e' wa we ψ).1.IsFuncFree := by
    intro n' m' id' e' he' wa we ψ hpe hff'
    induction hpe generalizing m' id' with
    | of_isQF hqf => exact isFuncFree_skolemAux_of_isQF .pos id' e' he' wa we hqf hff'
    | ex _ ih =>
      refine GFormula.isFuncFree_ex_iff.mpr (ih id' (liftSkolemEnv e') ?_ _ _
        (GFormula.isFuncFree_ex_iff.mp hff'))
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftSkolemEnv, Fin.snoc_last]
      · simp only [liftSkolemEnv, Fin.snoc_castSucc]
        exact termIsFuncFree_relabel _ (he' j)
  induction hpre generalizing nextId with
  | of_ex hex => exact hEx nextId env henv wAll [] hex hff
  | all _ ih =>
    refine ih (nextId + 1) _ ?_ (GFormula.isFuncFree_all_iff.mp hff)
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [bindSkolemEnv, Fin.snoc_last, List.length_nil]
      exact GFormula.termIsFuncFree_const _ _
    · simp only [bindSkolemEnv, Fin.snoc_castSucc]
      exact henv j

/-- Validity-Skolemization of a BS (`∀* ∃*`, function-free) sentence is purely existential and
function-free (all introduced Skolem functions are 0-ary constants, `main.tex:984`). -/
theorem isFuncFree_skolemValid_of_isBSValid {φ : GSentence L} (hbs : φ.IsBSValid) :
    (skolemValid φ).IsFuncFree :=
  isFuncFree_skolemAux_of_isAllEx 0 Fin.elim0 (fun i ↦ Fin.elim0 i) []
    (GFormula.isBSValid_iff.mp hbs).1 (GFormula.isBSValid_iff.mp hbs).2

end SkolemStructural

/-! ### Semantic proof of Lemma 3 (`lemma1`, `main.tex:895-940`): Validity Skolemization -/

section ValiditySkolemization

variable {L : Language.{u, v}}

/-- Predicate asserting that every Skolem function symbol occurring in a term has identifier
strictly below `bound`. -/
private def TermUsesBelow {β : Type*} (bound : ℕ) : (skolemExpansion L).Term β → Prop
  | .var _ => True
  | .func (.inl _) ts => ∀ i, TermUsesBelow bound (ts i)
  | .func (.inr ⟨id⟩) ts => id < bound ∧ ∀ i, TermUsesBelow bound (ts i)

private theorem termUsesBelow_relabel {β γ : Type*} {bound : ℕ} (g : β → γ) :
    ∀ {t : (skolemExpansion L).Term β}, TermUsesBelow bound t → TermUsesBelow bound (t.relabel g)
  | .var _, _ => trivial
  | .func (.inl _) _, h => fun i ↦ termUsesBelow_relabel g (h i)
  | .func (.inr ⟨_⟩) _, h => ⟨h.1, fun i ↦ termUsesBelow_relabel g (h.2 i)⟩

private theorem termUsesBelow_mono {β : Type*} {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    ∀ {t : (skolemExpansion L).Term β}, TermUsesBelow b₁ t → TermUsesBelow b₂ t
  | .var _, _ => trivial
  | .func (.inl _) _, h => fun i ↦ termUsesBelow_mono hle (h i)
  | .func (.inr ⟨_⟩) _, h => ⟨lt_of_lt_of_le h.1 hle, fun i ↦ termUsesBelow_mono hle (h.2 i)⟩

/-- Agreement of two `skolemExpansion L`-interpretations on all `L`-symbols (functions and
relations) and all Skolem function symbols with identifier `< bound`. -/
private def InterpAgreesBelow {V : GoedelSet} {M : Type*} (bound : ℕ)
    (I₁ I₂ : GInterp (skolemExpansion L) V M) : Prop :=
  (∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
    I₁.funMap (Sum.inl f) xs = I₂.funMap (Sum.inl f) xs) ∧
  (∀ {k : ℕ} (id : ℕ), id < bound → ∀ (xs : Fin k → M),
    I₁.funMap (Sum.inr ⟨id⟩) xs = I₂.funMap (Sum.inr ⟨id⟩) xs) ∧
  (∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M), I₁.relMap R xs = I₂.relMap R xs)

private theorem interpAgreesBelow_refl {V : GoedelSet} {M : Type*} (bound : ℕ)
    (I : GInterp (skolemExpansion L) V M) : InterpAgreesBelow bound I I :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem interpAgreesBelow_trans {V : GoedelSet} {M : Type*} {bound : ℕ}
    {I₁ I₂ I₃ : GInterp (skolemExpansion L) V M}
    (h₁₂ : InterpAgreesBelow bound I₁ I₂) (h₂₃ : InterpAgreesBelow bound I₂ I₃) :
    InterpAgreesBelow bound I₁ I₃ :=
  ⟨fun f xs ↦ (h₁₂.1 f xs).trans (h₂₃.1 f xs),
   fun id hid xs ↦ (h₁₂.2.1 id hid xs).trans (h₂₃.2.1 id hid xs),
   fun R xs ↦ (h₁₂.2.2 R xs).trans (h₂₃.2.2 R xs)⟩

private theorem interpAgreesBelow_mono {V : GoedelSet} {M : Type*} {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    {I₁ I₂ : GInterp (skolemExpansion L) V M} (h : InterpAgreesBelow b₂ I₁ I₂) :
    InterpAgreesBelow b₁ I₁ I₂ :=
  ⟨h.1, fun id hid xs ↦ h.2.1 id (lt_of_lt_of_le hid hle) xs, h.2.2⟩

private theorem realizeTerm_eq_of_agreesBelow {V : GoedelSet} {M : Type*} {β : Type*}
    {bound : ℕ} {I₁ I₂ : GInterp (skolemExpansion L) V M}
    (hag : InterpAgreesBelow bound I₁ I₂) (v : β → M) :
    ∀ {t : (skolemExpansion L).Term β}, TermUsesBelow bound t →
      I₁.realizeTerm v t = I₂.realizeTerm v t
  | .var _, _ => by simp [GInterp.realizeTerm_var]
  | .func f ts, h => by
    rw [GInterp.realizeTerm_func, GInterp.realizeTerm_func]
    cases f with
    | inl f₀ =>
      rw [hag.1]
      congr 1; funext i; exact realizeTerm_eq_of_agreesBelow hag v (h i)
    | inr id =>
      rcases id with ⟨j⟩
      rw [hag.2.1 j h.1]
      congr 1; funext i; exact realizeTerm_eq_of_agreesBelow hag v (h.2 i)

private theorem eval_onLHom_eq_of_agreesBelow {V : GoedelSet} {M : Type*} [Nonempty M]
    {bound : ℕ} {I₁ I₂ : GInterp (skolemExpansion L) V M}
    (hag : InterpAgreesBelow bound I₁ I₂) {n : ℕ} (xs : Fin n → M) (φ : GFormula L Empty n) :
    I₁.eval Empty.elim xs (GFormula.onLHom (skolemInl L) φ) =
      I₂.eval Empty.elim xs (GFormula.onLHom (skolemInl L) φ) := by
  have hred : I₁.reduct (skolemInl L) = I₂.reduct (skolemInl L) := by
    ext k f ys
    · rw [GInterp.reduct_funMap, GInterp.reduct_funMap]; exact hag.1 f ys
    · rw [GInterp.reduct_relMap, GInterp.reduct_relMap]; exact hag.2.2 f ys
  rw [GInterp.eval_onLHom, GInterp.eval_onLHom, hred]

/-- Update a single Skolem function `(arity, id)` in an interpretation. -/
private def updateSkolemFunc {V : GoedelSet} {M : Type*}
    (I : GInterp (skolemExpansion L) V M) (arity id : ℕ) (g : (Fin arity → M) → M) :
    GInterp (skolemExpansion L) V M where
  funMap {k} f xs :=
    match f with
    | .inl f₀ => I.funMap (.inl f₀) xs
    | .inr ⟨j⟩ =>
      if h : k = arity ∧ j = id then g (xs ∘ Fin.cast h.1.symm)
      else I.funMap (.inr ⟨j⟩) xs
  relMap := I.relMap
  relMap_mem := I.relMap_mem

private theorem agreesBelow_updateSkolemFunc {V : GoedelSet} {M : Type*}
    (I : GInterp (skolemExpansion L) V M) (arity id : ℕ) (g : (Fin arity → M) → M) :
    InterpAgreesBelow id I (updateSkolemFunc I arity id g) := by
  refine ⟨fun _ _ ↦ rfl, fun j hj xs ↦ ?_, fun _ _ ↦ rfl⟩
  have hne : ¬ (j = id) := ne_of_lt hj
  simp [updateSkolemFunc, hne]

private theorem eval_skolemAux_qf {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp (skolemExpansion L) V M) :
    ∀ {n m : ℕ} (p : Polarity) (nextId : ℕ)
      (env : Fin n → (skolemExpansion L).Term (Empty ⊕ Fin m))
      (wAll wEx : List (Fin m)) (ys : Fin m → M) {φ : GFormula L Empty n},
      φ.IsQF →
      I.eval Empty.elim ys (skolemAux p nextId env wAll wEx φ).1 =
        I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i))
          (GFormula.onLHom (skolemInl L) φ)
  | _, _, _, _, _, _, _, _, .bot, _ => by simp [skolemAux, GFormula.onLHom_bot, GInterp.eval_bot]
  | _, _, _, _, env, _, _, ys, .rel R ts, _ => by
    simp only [skolemAux, GFormula.onLHom_rel, GInterp.eval_rel]
    congr 1; funext i
    rw [I.realizeTerm_subst]
    congr 1; funext x; cases x with
    | inl e => exact Empty.elim e
    | inr j => rfl
  | _, _, p, nextId, env, wAll, wEx, ys, .and φ ψ, h => by
    simp only [skolemAux, GFormula.onLHom_and, GInterp.eval_and]
    rw [eval_skolemAux_qf I p nextId env wAll wEx ys (GFormula.isQF_and_iff.mp h).1,
      eval_skolemAux_qf I p _ env wAll wEx ys (GFormula.isQF_and_iff.mp h).2]
  | _, _, p, nextId, env, wAll, wEx, ys, .or φ ψ, h => by
    simp only [skolemAux, GFormula.onLHom_or, GInterp.eval_or]
    rw [eval_skolemAux_qf I p nextId env wAll wEx ys (GFormula.isQF_or_iff.mp h).1,
      eval_skolemAux_qf I p _ env wAll wEx ys (GFormula.isQF_or_iff.mp h).2]
  | _, _, p, nextId, env, wAll, wEx, ys, .imp φ ψ, h => by
    simp only [skolemAux, GFormula.onLHom_imp, GInterp.eval_imp]
    rw [eval_skolemAux_qf I p.flip nextId env wAll wEx ys (GFormula.isQF_imp_iff.mp h).1,
      eval_skolemAux_qf I p _ env wAll wEx ys (GFormula.isQF_imp_iff.mp h).2]
  | _, _, _, _, _, _, _, _, .all φ, h => False.elim (GFormula.not_isQF_all φ h)
  | _, _, _, _, _, _, _, _, .ex φ, h => False.elim (GFormula.not_isQF_ex φ h)

/-- Forward monotonicity of prenex validity-Skolemization:
`I(φ[env]) ≤ I((φ)^S)`. -/
private theorem eval_le_skolemAux_pos {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp (skolemExpansion L) V M) :
    ∀ {n m : ℕ} (nextId : ℕ) (env : Fin n → (skolemExpansion L).Term (Empty ⊕ Fin m))
      (wAll wEx : List (Fin m)) (ys : Fin m → M) {φ : GFormula L Empty n},
      φ.IsPrenex →
      I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i))
        (GFormula.onLHom (skolemInl L) φ) ≤
      I.eval Empty.elim ys (skolemAux .pos nextId env wAll wEx φ).1 := by
  intro n m nextId env wAll wEx ys φ hp
  induction hp generalizing m nextId with
  | of_isQF hqf =>
    exact le_of_eq (eval_skolemAux_qf I .pos nextId env wAll wEx ys hqf).symm
  | @all n' ψ _ ih =>
    simp only [GFormula.onLHom_all, GInterp.eval_all, skolemAux]
    let skTerm : (skolemExpansion L).Term (Empty ⊕ Fin m) :=
      Term.func (skolemFunc L wEx.length nextId) (fun i ↦ Term.var (.inr (wEx[i])))
    let u₀ : M := I.realizeTerm (Sum.elim Empty.elim ys) skTerm
    have hle_u₀ : sInf (Set.range fun u : M ↦
        I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
          (GFormula.onLHom (skolemInl L) ψ)) ≤
        I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u₀)
          (GFormula.onLHom (skolemInl L) ψ) :=
      csInf_le (V.bddBelow_range fun u ↦ I.eval_mem _ _ _) (Set.mem_range_self u₀)
    have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u₀ =
        fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (bindSkolemEnv env skTerm i) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [bindSkolemEnv, Fin.snoc_last, u₀]
      · simp [bindSkolemEnv, Fin.snoc_castSucc]
    rw [hsnoc] at hle_u₀
    exact le_trans hle_u₀ (ih (nextId + 1) (bindSkolemEnv env skTerm) wAll wEx ys)
  | @ex n' ψ _ ih =>
    simp only [GFormula.onLHom_ex, GInterp.eval_ex, skolemAux]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u =
        fun i ↦ I.realizeTerm (Sum.elim Empty.elim (Fin.snoc ys u)) (liftSkolemEnv env i) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftSkolemEnv, Fin.snoc_last]
      · simp only [liftSkolemEnv, Fin.snoc_castSucc, I.realizeTerm_relabel]
        congr 1; funext x; cases x with
        | inl e => exact Empty.elim e
        | inr k => simp [Fin.snoc_castSucc]
    dsimp only
    rw [hsnoc]
    exact le_trans (ih nextId (liftSkolemEnv env) _ _ (Fin.snoc ys u))
      (le_csSup (V.bddAbove_range fun w ↦ I.eval_mem _ _ _) (Set.mem_range_self u))

/-- Key approximation step for Lemma 3 (`lemma1`, `main.tex:907-940`):
given `d < d'` with `∀ ys, I(φ[env]) ≤ d`, there exists an interpretation `I'` agreeing with `I`
on `L` and all Skolem ids `< nextId` such that `∀ ys, I'((φ)^S) ≤ d'`. -/
private theorem exists_skolem_countermodel_aux {V : GoedelSet} {M : Type*} [Nonempty M] :
    ∀ {n m : ℕ} {φ : GFormula L Empty n}, φ.IsPrenex →
    ∀ (I : GInterp (skolemExpansion L) V M) (nextId : ℕ)
      (env : Fin n → (skolemExpansion L).Term (Empty ⊕ Fin m))
      (wAll : List (Fin m)),
      (∀ i, TermUsesBelow nextId (env i)) →
      ∀ {d d' : ℝ}, d < d' →
      (∀ ys : Fin m → M,
        I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i))
          (GFormula.onLHom (skolemInl L) φ) ≤ d) →
      ∃ I' : GInterp (skolemExpansion L) V M,
        InterpAgreesBelow nextId I I' ∧
        ∀ ys : Fin m → M,
          I'.eval Empty.elim ys (skolemAux .pos nextId env wAll (List.finRange m) φ).1 ≤ d' := by
  intro n m φ hp
  induction hp generalizing m with
  | of_isQF hqf =>
    intro I nextId env wAll _ d d' hdd' hbound
    refine ⟨I, interpAgreesBelow_refl nextId I, fun ys ↦ ?_⟩
    rw [eval_skolemAux_qf I .pos nextId env wAll (List.finRange m) ys hqf]
    exact le_trans (hbound ys) (le_of_lt hdd')
  | @ex n' ψ _ ih =>
    intro I nextId env wAll henv d d' hdd' hbound
    have hbound' : ∀ ys' : Fin (m + 1) → M,
        I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys') (liftSkolemEnv env i))
          (GFormula.onLHom (skolemInl L) ψ) ≤ d := by
      intro ys'
      have hsup := hbound (Fin.init ys')
      simp only [GFormula.onLHom_ex, GInterp.eval_ex] at hsup
      have hle := le_trans
        (le_csSup (V.bddAbove_range fun u ↦ I.eval_mem _ _ _)
          (Set.mem_range_self (ys' (Fin.last m)))) hsup
      have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim (Fin.init ys')) (env i))
          (ys' (Fin.last m)) =
          fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys') (liftSkolemEnv env i) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [liftSkolemEnv, Fin.snoc_last]
        · simp only [liftSkolemEnv, Fin.snoc_castSucc, I.realizeTerm_relabel]
          congr 1; funext x; cases x with
          | inl e => exact Empty.elim e
          | inr k => simp [Fin.init]
      rwa [hsnoc] at hle
    have henv' : ∀ i, TermUsesBelow nextId (liftSkolemEnv env i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftSkolemEnv, Fin.snoc_last, TermUsesBelow]
      · simp only [liftSkolemEnv, Fin.snoc_castSucc]
        exact termUsesBelow_relabel _ (henv j)
    have hfinRange :
        (List.finRange m).map Fin.castSucc ++ [Fin.last m] = List.finRange (m + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_finRange] at hi₂
        by_cases hlt : i < m
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange,
            List.getElem_finRange]
          rfl
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]
          simp [Fin.last]
    obtain ⟨I', hag, hI'⟩ :=
      ih I nextId (liftSkolemEnv env) (wAll.map Fin.castSucc) henv' hdd' hbound'
    refine ⟨I', hag, fun ys ↦ ?_⟩
    simp only [skolemAux, hfinRange, GInterp.eval_ex]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    exact hI' (Fin.snoc ys u)
  | @all n' ψ _ ih =>
    intro I nextId env wAll henv d d' hdd' hbound
    set dmid := (d + d') / 2
    have hdmid_eq : dmid = (d + d') / 2 := rfl
    have hd_lt : d < dmid := by linarith
    have hdmid_lt : dmid < d' := by linarith
    have hchoose : ∀ ys : Fin m → M, ∃ u : M,
        I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
          (GFormula.onLHom (skolemInl L) ψ) < dmid := by
      intro ys
      have hinf := hbound ys
      simp only [GFormula.onLHom_all, GInterp.eval_all] at hinf
      by_contra hall
      push Not at hall
      have hge : dmid ≤ sInf (Set.range fun u : M ↦
          I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
            (GFormula.onLHom (skolemInl L) ψ)) :=
        le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hall u)
      linarith
    choose g hg using hchoose
    let I₁ : GInterp (skolemExpansion L) V M := updateSkolemFunc I m nextId g
    have hag₁ : InterpAgreesBelow nextId I I₁ := agreesBelow_updateSkolemFunc I m nextId g
    let skTerm : (skolemExpansion L).Term (Empty ⊕ Fin m) :=
      Term.func (skolemFunc L (List.finRange m).length nextId)
        (fun i ↦ Term.var (.inr ((List.finRange m)[i])))
    have hlen : (List.finRange m).length = m := List.length_finRange
    have hsk_val : ∀ ys : Fin m → M,
        I₁.realizeTerm (Sum.elim Empty.elim ys) skTerm = g ys := by
      intro ys
      change I₁.realizeTerm (Sum.elim Empty.elim ys)
        (Term.func (skolemFunc L (List.finRange m).length nextId)
          (fun i ↦ Term.var (.inr ((List.finRange m)[i])))) = g ys
      rw [GInterp.realizeTerm_func]
      simp only [I₁, updateSkolemFunc, skolemFunc, GInterp.realizeTerm_var, Sum.elim_inr,
        hlen, and_self, ↓reduceDIte]
      congr 1; funext i
      simp
    have henv_eq : ∀ ys : Fin m → M, ∀ i : Fin n',
        I₁.realizeTerm (Sum.elim Empty.elim ys) (env i) =
          I.realizeTerm (Sum.elim Empty.elim ys) (env i) :=
      fun ys i ↦ (realizeTerm_eq_of_agreesBelow hag₁ (Sum.elim Empty.elim ys) (henv i)).symm
    have hbound₁ : ∀ ys : Fin m → M,
        I₁.eval Empty.elim (fun i ↦ I₁.realizeTerm (Sum.elim Empty.elim ys)
            (bindSkolemEnv env skTerm i))
          (GFormula.onLHom (skolemInl L) ψ) ≤ dmid := by
      intro ys
      rw [← eval_onLHom_eq_of_agreesBelow hag₁]
      have hsnoc : (fun i ↦ I₁.realizeTerm (Sum.elim Empty.elim ys) (bindSkolemEnv env skTerm i)) =
          Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) (g ys) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [bindSkolemEnv, Fin.snoc_last, hsk_val]
        · simp [bindSkolemEnv, Fin.snoc_castSucc, henv_eq]
      rw [hsnoc]
      exact le_of_lt (hg ys)
    have henv₁ : ∀ i, TermUsesBelow (nextId + 1) (bindSkolemEnv env skTerm i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [bindSkolemEnv, Fin.snoc_last, skTerm, skolemFunc, TermUsesBelow]
        exact ⟨Nat.lt_succ_self nextId, fun _ ↦ trivial⟩
      · simp only [bindSkolemEnv, Fin.snoc_castSucc]
        exact termUsesBelow_mono (Nat.le_succ nextId) (henv j)
    obtain ⟨I', hag₂, hI'⟩ :=
      ih I₁ (nextId + 1) (bindSkolemEnv env skTerm) wAll henv₁ hdmid_lt hbound₁
    refine ⟨I', interpAgreesBelow_trans hag₁ (interpAgreesBelow_mono (Nat.le_succ nextId) hag₂), ?_⟩
    simpa [skolemAux, skTerm] using hI'

/-- **Lemma 3 (Validity Skolemization)** (`lemma1`, `main.tex:895-940`):
for every Gödel set `V`, premise set `Γ`, and prenex sentence `φ`,
`Γ ⊩_V φ ↔ Γ ⊩_V φ^S` (where fresh Skolem function symbols live in `skolemExpansion L`). -/
theorem entails_prenex_iff_skolemValid (V : GoedelSet) (Γ : Set (GSentence L))
    {φ : GSentence L} (hp : φ.IsPrenex) :
    Entails V Γ φ ↔ Entails V (GFormula.onLHom (skolemInl L) '' Γ) (skolemValid φ) := by
  rw [entails_iff, entails_iff]
  constructor
  · intro h M _ I' hΓ
    have hred_Γ : ∀ ψ ∈ Γ, (I'.reduct (skolemInl L)).evalSentence ψ = 1 := by
      intro ψ hψ
      have h1 := hΓ (GFormula.onLHom (skolemInl L) ψ) ⟨ψ, hψ, rfl⟩
      rwa [GInterp.evalSentence_eq, GInterp.eval_onLHom, ← GInterp.evalSentence_eq] at h1
    have hφ1 : (I'.reduct (skolemInl L)).evalSentence φ = 1 := h M (I'.reduct (skolemInl L)) hred_Γ
    have hle := eval_le_skolemAux_pos I' 0 Fin.elim0 [] [] Fin.elim0 hp
    have hφ1' : I'.eval Empty.elim Fin.elim0 (GFormula.onLHom (skolemInl L) φ) = 1 := by
      rw [GInterp.eval_onLHom, ← GInterp.evalSentence_eq]; exact hφ1
    have hfin : (fun i : Fin 0 ↦ I'.realizeTerm (Sum.elim Empty.elim Fin.elim0) (Fin.elim0 i)) =
        Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [hfin, hφ1'] at hle
    rw [GInterp.evalSentence_eq]
    exact le_antisymm (I'.eval_le_one Empty.elim Fin.elim0 (skolemValid φ)) hle
  · intro h M hM I hΓ
    by_contra hne
    set d := I.evalSentence φ
    have hd_eq : d = I.eval Empty.elim Fin.elim0 φ := GInterp.evalSentence_eq I φ
    have hd_lt : d < 1 := lt_of_le_of_ne (hd_eq ▸ I.eval_le_one Empty.elim Fin.elim0 φ) hne
    let I₀ : GInterp (skolemExpansion L) V M :=
      { funMap := fun {k} f xs ↦
          match f with
          | .inl f₀ => I.funMap f₀ xs
          | .inr _ => Classical.arbitrary M
        relMap := I.relMap
        relMap_mem := I.relMap_mem }
    have hI₀_red : I₀.reduct (skolemInl L) = I := by
      ext k f xs
      · rw [GInterp.reduct_funMap]; rfl
      · rw [GInterp.reduct_relMap]; rfl
    have hbound : ∀ ys : Fin 0 → M,
        I₀.eval Empty.elim (fun i ↦ I₀.realizeTerm (Sum.elim Empty.elim ys) (Fin.elim0 i))
          (GFormula.onLHom (skolemInl L) φ) ≤ d := by
      intro ys
      have hfin : (fun i : Fin 0 ↦ I₀.realizeTerm (Sum.elim Empty.elim ys) (Fin.elim0 i)) =
          Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hfin, GInterp.eval_onLHom, hI₀_red, hd_eq]
    obtain ⟨I', hag, hI'⟩ :=
      exists_skolem_countermodel_aux hp I₀ 0 Fin.elim0 [] (fun i ↦ Fin.elim0 i)
        (d := d) (d' := (d + 1) / 2) (by linarith) hbound
    have hΓ' : ∀ χ ∈ GFormula.onLHom (skolemInl L) '' Γ, I'.evalSentence χ = 1 := by
      rintro _ ⟨ψ, hψ, rfl⟩
      rw [GInterp.evalSentence_eq, ← eval_onLHom_eq_of_agreesBelow hag, GInterp.eval_onLHom,
        hI₀_red, ← GInterp.evalSentence_eq]
      exact hΓ ψ hψ
    have hval1 := h M I' hΓ'
    have hlt1 : I'.evalSentence (skolemValid φ) ≤ (d + 1) / 2 := by
      simpa [GInterp.evalSentence_eq, skolemValid] using hI' Fin.elim0
    linarith

/-- Validity specialization of Lemma 3 (`lemma1`): a prenex sentence is valid in `G_V` iff its
validity-Skolemization is valid in `G_V`. -/
theorem valid_prenex_iff_skolemValid (V : GoedelSet) {φ : GSentence L} (hp : φ.IsPrenex) :
    Valid V φ ↔ Valid V (skolemValid φ) := by
  rw [valid_iff_entails_empty, valid_iff_entails_empty, entails_prenex_iff_skolemValid V ∅ hp]
  simp

end ValiditySkolemization

/-! ### Proposition 4 (`main.tex:959-965`): 1-satisfiability Skolemization -/

section SatSkolemization

variable {L : Language.{u, v}}

private theorem eval_skolemAux_neg_le {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp (skolemExpansion L) V M) :
    ∀ {n m : ℕ} (nextId : ℕ) (env : Fin n → (skolemExpansion L).Term (Empty ⊕ Fin m))
      (wAll wEx : List (Fin m)) (ys : Fin m → M) {φ : GFormula L Empty n},
      φ.IsPrenex →
      I.eval Empty.elim ys (skolemAux .neg nextId env wAll wEx φ).1 ≤
      I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i))
        (GFormula.onLHom (skolemInl L) φ) := by
  intro n m nextId env wAll wEx ys φ hp
  induction hp generalizing m nextId with
  | of_isQF hqf =>
    exact le_of_eq (eval_skolemAux_qf I .neg nextId env wAll wEx ys hqf)
  | @ex n' ψ _ ih =>
    simp only [GFormula.onLHom_ex, GInterp.eval_ex, skolemAux]
    let skTerm : (skolemExpansion L).Term (Empty ⊕ Fin m) :=
      Term.func (skolemFunc L wAll.length nextId) (fun i ↦ Term.var (.inr (wAll[i])))
    let u₀ : M := I.realizeTerm (Sum.elim Empty.elim ys) skTerm
    have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u₀ =
        fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (bindSkolemEnv env skTerm i) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [bindSkolemEnv, Fin.snoc_last, u₀]
      · simp [bindSkolemEnv, Fin.snoc_castSucc]
    refine le_trans (ih (nextId + 1) (bindSkolemEnv env skTerm) wAll wEx ys) ?_
    rw [← hsnoc]
    exact le_csSup (V.bddAbove_range fun u ↦ I.eval_mem _ _ _) (Set.mem_range_self u₀)
  | @all n' ψ _ ih =>
    simp only [GFormula.onLHom_all, GInterp.eval_all, skolemAux]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u =
        fun i ↦ I.realizeTerm (Sum.elim Empty.elim (Fin.snoc ys u)) (liftSkolemEnv env i) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftSkolemEnv, Fin.snoc_last]
      · simp only [liftSkolemEnv, Fin.snoc_castSucc, I.realizeTerm_relabel]
        congr 1; funext x; cases x with
        | inl e => exact Empty.elim e
        | inr k => simp [Fin.snoc_castSucc]
    dsimp only
    rw [hsnoc]
    exact le_trans (csInf_le (V.bddBelow_range fun w ↦ I.eval_mem _ _ _) (Set.mem_range_self u))
      (ih nextId (liftSkolemEnv env) _ _ (Fin.snoc ys u))

private theorem exists_skolemSat_classical_aux {M : Type*} [Nonempty M] :
    ∀ {n m : ℕ} {φ : GFormula L Empty n}, φ.IsPrenex →
    ∀ (I : GInterp (skolemExpansion L) (VFin 2 (le_refl 2)) M) (nextId : ℕ)
      (env : Fin n → (skolemExpansion L).Term (Empty ⊕ Fin m))
      (wEx : List (Fin m)),
      (∀ i, TermUsesBelow nextId (env i)) →
      (∀ ys : Fin m → M,
        I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i))
          (GFormula.onLHom (skolemInl L) φ) = 1) →
      ∃ I' : GInterp (skolemExpansion L) (VFin 2 (le_refl 2)) M,
        InterpAgreesBelow nextId I I' ∧
        ∀ ys : Fin m → M,
          I'.eval Empty.elim ys (skolemAux .neg nextId env (List.finRange m) wEx φ).1 = 1 := by
  intro n m φ hp
  induction hp generalizing m with
  | of_isQF hqf =>
    intro I nextId env wEx _ hsat
    refine ⟨I, interpAgreesBelow_refl nextId I, fun ys ↦ ?_⟩
    rw [eval_skolemAux_qf I .neg nextId env (List.finRange m) wEx ys hqf]
    exact hsat ys
  | @all n' ψ _ ih =>
    intro I nextId env wEx henv hsat
    have hsat' : ∀ ys' : Fin (m + 1) → M,
        I.eval Empty.elim (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys') (liftSkolemEnv env i))
          (GFormula.onLHom (skolemInl L) ψ) = 1 := by
      intro ys'
      have hall := hsat (Fin.init ys')
      simp only [GFormula.onLHom_all, GInterp.eval_all_eq_one_iff] at hall
      have hu := hall (ys' (Fin.last m))
      have hsnoc : Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim (Fin.init ys')) (env i))
          (ys' (Fin.last m)) =
          fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys') (liftSkolemEnv env i) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [liftSkolemEnv, Fin.snoc_last]
        · simp only [liftSkolemEnv, Fin.snoc_castSucc, I.realizeTerm_relabel]
          congr 1; funext x; cases x with
          | inl e => exact Empty.elim e
          | inr k => simp [Fin.init]
      rwa [hsnoc] at hu
    have henv' : ∀ i, TermUsesBelow nextId (liftSkolemEnv env i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [liftSkolemEnv, Fin.snoc_last, TermUsesBelow]
      · simp only [liftSkolemEnv, Fin.snoc_castSucc]
        exact termUsesBelow_relabel _ (henv j)
    have hfinRange :
        (List.finRange m).map Fin.castSucc ++ [Fin.last m] = List.finRange (m + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_finRange] at hi₂
        by_cases hlt : i < m
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange,
            List.getElem_finRange]
          rfl
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]
          simp [Fin.last]
    obtain ⟨I', hag, hI'⟩ := ih I nextId (liftSkolemEnv env) (wEx.map Fin.castSucc) henv' hsat'
    refine ⟨I', hag, fun ys ↦ ?_⟩
    simp only [skolemAux, hfinRange, GInterp.eval_all_eq_one_iff]
    intro u
    exact hI' (Fin.snoc ys u)
  | @ex n' ψ _ ih =>
    intro I nextId env wEx henv hsat
    have hchoose : ∀ ys : Fin m → M, ∃ u : M,
        I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
          (GFormula.onLHom (skolemInl L) ψ) = 1 := by
      intro ys
      have hsup := hsat ys
      simp only [GFormula.onLHom_ex, GInterp.eval_ex] at hsup
      by_contra hall
      push Not at hall
      have hzero : ∀ u : M,
          I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
            (GFormula.onLHom (skolemInl L) ψ) = 0 := by
        intro u
        have hmem := I.eval_mem Empty.elim
          (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
          (GFormula.onLHom (skolemInl L) ψ)
        rw [mem_VFin_two_iff] at hmem
        rcases hmem with h0 | h1
        · exact h0
        · exact False.elim (hall u h1)
      have hle0 : sSup (Set.range fun u : M ↦
          I.eval Empty.elim (Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) u)
            (GFormula.onLHom (skolemInl L) ψ)) ≤ 0 :=
        csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; dsimp only; rw [hzero u])
      linarith
    choose g hg using hchoose
    let I₁ := updateSkolemFunc I m nextId g
    have hag₁ := agreesBelow_updateSkolemFunc I m nextId g
    let skTerm : (skolemExpansion L).Term (Empty ⊕ Fin m) :=
      Term.func (skolemFunc L (List.finRange m).length nextId)
        (fun i ↦ Term.var (.inr ((List.finRange m)[i])))
    have hlen : (List.finRange m).length = m := List.length_finRange
    have hsk_val : ∀ ys : Fin m → M, I₁.realizeTerm (Sum.elim Empty.elim ys) skTerm = g ys := by
      intro ys
      change I₁.realizeTerm (Sum.elim Empty.elim ys)
        (Term.func (skolemFunc L (List.finRange m).length nextId)
          (fun i ↦ Term.var (.inr ((List.finRange m)[i])))) = g ys
      rw [GInterp.realizeTerm_func]
      simp only [I₁, updateSkolemFunc, skolemFunc, GInterp.realizeTerm_var, Sum.elim_inr,
        hlen, and_self, ↓reduceDIte]
      congr 1; funext i; simp
    have henv_eq : ∀ ys : Fin m → M, ∀ i : Fin n',
        I₁.realizeTerm (Sum.elim Empty.elim ys) (env i) =
          I.realizeTerm (Sum.elim Empty.elim ys) (env i) :=
      fun ys i ↦ (realizeTerm_eq_of_agreesBelow hag₁ (Sum.elim Empty.elim ys) (henv i)).symm
    have hsat₁ : ∀ ys : Fin m → M,
        I₁.eval Empty.elim (fun i ↦ I₁.realizeTerm (Sum.elim Empty.elim ys)
            (bindSkolemEnv env skTerm i))
          (GFormula.onLHom (skolemInl L) ψ) = 1 := by
      intro ys
      rw [← eval_onLHom_eq_of_agreesBelow hag₁]
      have hsnoc : (fun i ↦ I₁.realizeTerm (Sum.elim Empty.elim ys) (bindSkolemEnv env skTerm i)) =
          Fin.snoc (fun i ↦ I.realizeTerm (Sum.elim Empty.elim ys) (env i)) (g ys) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [bindSkolemEnv, Fin.snoc_last, hsk_val]
        · simp [bindSkolemEnv, Fin.snoc_castSucc, henv_eq]
      rw [hsnoc]
      exact hg ys
    have henv₁ : ∀ i, TermUsesBelow (nextId + 1) (bindSkolemEnv env skTerm i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [bindSkolemEnv, Fin.snoc_last, skTerm, skolemFunc, TermUsesBelow]
        exact ⟨Nat.lt_succ_self nextId, fun _ ↦ trivial⟩
      · simp only [bindSkolemEnv, Fin.snoc_castSucc]
        exact termUsesBelow_mono (Nat.le_succ nextId) (henv j)
    obtain ⟨I', hag₂, hI'⟩ := ih I₁ (nextId + 1) (bindSkolemEnv env skTerm) wEx henv₁ hsat₁
    refine ⟨I', interpAgreesBelow_trans hag₁ (interpAgreesBelow_mono (Nat.le_succ nextId) hag₂), ?_⟩
    simpa [skolemAux, skTerm] using hI'

/-- **Proposition 4** (`main.tex:959-965`): a prenex sentence is 1-satisfiable in `G_V` if and
only if its 1-satisfiability-Skolemization is 1-satisfiable in `G_V`. -/
theorem sat₁_prenex_iff_skolemSat (V : GoedelSet) {φ : GSentence L} (hp : φ.IsPrenex) :
    Sat₁ V φ ↔ Sat₁ V (skolemSat φ) := by
  rw [sat₁_iff_classical_of_isPrenex V hp,
    sat₁_iff_classical_of_isPrenex V (isAllPrenex_skolemSat hp).isPrenex]
  change Sat₁ (VFin 2 (le_refl 2)) φ ↔ Sat₁ (VFin 2 (le_refl 2)) (skolemSat φ)
  rw [sat₁_iff, sat₁_iff]
  constructor
  · rintro ⟨M, hM, I, hI⟩
    let I₀ : GInterp (skolemExpansion L) (VFin 2 (le_refl 2)) M :=
      { funMap := fun {k} f xs ↦
          match f with
          | .inl f₀ => I.funMap f₀ xs
          | .inr _ => Classical.arbitrary M
        relMap := I.relMap
        relMap_mem := I.relMap_mem }
    have hI₀_red : I₀.reduct (skolemInl L) = I := by
      ext k f xs
      · rw [GInterp.reduct_funMap]; rfl
      · rw [GInterp.reduct_relMap]; rfl
    have hsat : ∀ ys : Fin 0 → M,
        I₀.eval Empty.elim (fun i ↦ I₀.realizeTerm (Sum.elim Empty.elim ys) (Fin.elim0 i))
          (GFormula.onLHom (skolemInl L) φ) = 1 := by
      intro ys
      have hfin : (fun i : Fin 0 ↦ I₀.realizeTerm (Sum.elim Empty.elim ys) (Fin.elim0 i)) =
          Fin.elim0 := funext fun i ↦ Fin.elim0 i
      rw [hfin, GInterp.eval_onLHom, hI₀_red, ← GInterp.evalSentence_eq]
      exact hI
    obtain ⟨I', _, hI'⟩ :=
      exists_skolemSat_classical_aux hp I₀ 0 Fin.elim0 [] (fun i ↦ Fin.elim0 i) hsat
    exact ⟨M, hM, I', by simpa [GInterp.evalSentence_eq, skolemSat] using hI' Fin.elim0⟩
  · rintro ⟨M, hM, I', hI'⟩
    refine ⟨M, hM, I'.reduct (skolemInl L), ?_⟩
    have hle := eval_skolemAux_neg_le I' 0 Fin.elim0 [] [] Fin.elim0 hp
    have hfin : (fun i : Fin 0 ↦ I'.realizeTerm (Sum.elim Empty.elim Fin.elim0) (Fin.elim0 i)) =
        Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [hfin, GInterp.eval_onLHom] at hle
    have h1 : I'.eval Empty.elim Fin.elim0 (skolemSat φ) = 1 := by
      rw [← GInterp.evalSentence_eq]; exact hI'
    rw [GInterp.evalSentence_eq]
    exact le_antisymm ((I'.reduct (skolemInl L)).eval_le_one Empty.elim Fin.elim0 φ)
      (h1 ▸ hle)

end SatSkolemization

/-! ### Examples 1 and 2 (`main.tex:862-884`) -/

section SkolemExamples

variable {L : Language.{u, v}}

/-- Example 2a (`main.tex:878-880`): `(∀x P(x) ⊃ B) ⊃ ∃x (P(x) ⊃ B)`. -/
def example2aFormula (P : L.Relations 1) (B : L.Relations 0) : GSentence L :=
  let px : GFormula L Empty 1 := GFormula.rel P (fun _ ↦ Term.var (.inr (0 : Fin 1)))
  let b0 : GFormula L Empty 0 := GFormula.rel B Fin.elim0
  let b1 : GFormula L Empty 1 := GFormula.rel B Fin.elim0
  (px.all.imp b0).imp (px.imp b1).ex

/-- Example 2b (`main.tex:881-883`): `(A ⊃ ∃x Q(x)) ⊃ ∃x (A ⊃ Q(x))`. -/
def example2bFormula (A : L.Relations 0) (Q : L.Relations 1) : GSentence L :=
  let a0 : GFormula L Empty 0 := GFormula.rel A Fin.elim0
  let a1 : GFormula L Empty 1 := GFormula.rel A Fin.elim0
  let qx : GFormula L Empty 1 := GFormula.rel Q (fun _ ↦ Term.var (.inr (0 : Fin 1)))
  (a0.imp qx.ex).imp (a1.imp qx).ex

/-- The validity-Skolemization of Example 2a is valid in EVERY Gödel logic `G_V`. -/
theorem valid_skolemValid_example2a (V : GoedelSet) (P : L.Relations 1) (B : L.Relations 0) :
    Valid V (skolemValid (example2aFormula P B)) := by
  rw [valid_iff]
  intro M _ I
  rw [GInterp.evalSentence_eq]
  simp only [skolemValid, example2aFormula, skolemAux, Polarity.flip_pos, Polarity.flip_neg]
  rw [GInterp.eval_imp_eq_one_iff]
  simp only [GInterp.eval_imp, GInterp.eval_ex]
  let P' := (skolemInl L).onRelation P
  let B' := (skolemInl L).onRelation B
  let c : M := I.funMap (skolemFunc L 0 0) Fin.elim0
  have hle : goedelImp (I.relMap P' (fun _ ↦ c)) (I.relMap B' Fin.elim0) ≤
      sSup (Set.range fun u : M ↦
        goedelImp (I.relMap P' (fun _ ↦ u)) (I.relMap B' Fin.elim0)) :=
    le_csSup (V.bddAbove_range fun u ↦ goedelImp_mem (I.relMap_mem B' Fin.elim0))
      (Set.mem_range_self c)
  have hP_c : I.eval Empty.elim Fin.elim0
      (GFormula.rel P' fun i ↦
        ((skolemInl L).onTerm (Term.var (Sum.inr (0 : Fin 1)))).subst
          (Sum.elim (fun a ↦ Term.var (Sum.inl a))
            (bindSkolemEnv Fin.elim0
              (Term.func (skolemFunc L ([] : List (Fin 0)).length 0)
                fun j ↦ Term.var (Sum.inr (([] : List (Fin 0))[j])))))) =
      I.relMap P' (fun _ ↦ c) := by
    rw [GInterp.eval_rel]
    congr 1; funext _
    simp only [LHom.onTerm, Term.subst, Sum.elim_inr, bindSkolemEnv]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, GInterp.realizeTerm_func]
    change I.funMap (skolemFunc L 0 0) _ = c
    congr 1; funext j; exact Fin.elim0 j
  have hB : ∀ {k : ℕ} (ys : Fin k → M) (env : Fin k → (skolemExpansion L).Term (Empty ⊕ Fin k)),
      I.eval Empty.elim ys
        (GFormula.rel B' fun i ↦
          ((skolemInl L).onTerm (Fin.elim0 i)).subst
            (Sum.elim (fun a ↦ Term.var (Sum.inl a)) env)) =
      I.relMap B' Fin.elim0 := by
    intro k ys env
    rw [GInterp.eval_rel]
    congr 1; funext i; exact Fin.elim0 i
  have hP_u : ∀ u : M, I.eval Empty.elim (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u)
      (GFormula.rel P' fun _ ↦
        ((skolemInl L).onTerm (Term.var (Sum.inr (0 : Fin 1)))).subst
          (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (liftSkolemEnv Fin.elim0))) =
      I.relMap P' (fun _ ↦ u) := by
    intro u
    rw [GInterp.eval_rel]
    congr 1; funext _
    simp only [LHom.onTerm, Term.subst, Sum.elim_inr, liftSkolemEnv]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, GInterp.realizeTerm_var,
      Sum.elim_inr]
    exact Fin.snoc_last (α := fun _ ↦ M) u Fin.elim0
  simpa only [P', B', hP_c, hB, hP_u] using hle

/-- Example 2a is NOT valid in `G_↓` (hence not in `G_{[0,1]}`), confirming that general
non-prenex validity-Skolemization fails in Gödel logics (`main.tex:880`). -/
theorem not_valid_example2a_VDown (P : L.Relations 1) (B : L.Relations 0) :
    ¬Valid VDown (example2aFormula P B) := by
  rw [valid_iff]
  intro hval
  let I : GInterp L VDown (ULift.{max u v} ℕ) :=
    { funMap := fun _ _ ↦ ⟨0⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then (1 : ℝ) / (((args ⟨0, by omega⟩).down : ℝ) + 1) else 0
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · exact mem_VDown_iff.mpr (Or.inr ⟨(args ⟨0, by omega⟩).down, rfl⟩)
        · exact VDown.zero_mem }
  have h1 := hval (ULift.{max u v} ℕ) I
  rw [GInterp.evalSentence_eq] at h1
  have h0 : ∀ u : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
  simp only [example2aFormula, GInterp.eval_imp, GInterp.eval_all,
    GInterp.eval_ex, GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr, h0, I,
    show ¬ (0 = 1) by omega, ↓reduceDIte] at h1
  have hinf : sInf (Set.range fun u : ULift.{max u v} ℕ ↦ (1 : ℝ) / ((u.down : ℝ) + 1)) = 0 := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / sInf (Set.range fun u : ULift.{max u v} ℕ ↦
        (1 : ℝ) / ((u.down : ℝ) + 1)))
      have hle := csInf_le (VDown.bddBelow_range (fun u : ULift.{max u v} ℕ ↦
        mem_VDown_iff.mpr (Or.inr ⟨u.down, rfl⟩))) (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
      have h1' : 1 / ((N : ℝ) + 1) < sInf (Set.range fun u : ULift.{max u v} ℕ ↦
          (1 : ℝ) / ((u.down : ℝ) + 1)) := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hgt).mp hN
        linarith
      linarith
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩; positivity
  rw [hinf, goedelImp_of_le le_rfl] at h1
  have hzero : (fun u : ULift.{max u v} ℕ ↦
      goedelImp ((1 : ℝ) / ((u.down : ℝ) + 1)) 0) = fun _ ↦ 0 := by
    funext u; exact goedelImp_of_gt (by positivity)
  rw [hzero, Set.range_const, csSup_singleton, goedelImp_of_gt zero_lt_one] at h1
  norm_num at h1

/-- The validity-Skolemization of Example 2b is valid in EVERY Gödel logic `G_V`. -/
theorem valid_skolemValid_example2b (V : GoedelSet) (A : L.Relations 0) (Q : L.Relations 1) :
    Valid V (skolemValid (example2bFormula A Q)) := by
  rw [valid_iff]
  intro M _ I
  rw [GInterp.evalSentence_eq]
  simp only [skolemValid, example2bFormula, skolemAux, Polarity.flip_pos]
  rw [GInterp.eval_imp_eq_one_iff]
  simp only [GInterp.eval_imp, GInterp.eval_ex]
  let A' := (skolemInl L).onRelation A
  let Q' := (skolemInl L).onRelation Q
  let c : M := I.funMap (skolemFunc L 0 0) Fin.elim0
  have hle : goedelImp (I.relMap A' Fin.elim0) (I.relMap Q' (fun _ ↦ c)) ≤
      sSup (Set.range fun u : M ↦
        goedelImp (I.relMap A' Fin.elim0) (I.relMap Q' (fun _ ↦ u))) :=
    le_csSup (V.bddAbove_range fun u ↦ goedelImp_mem (I.relMap_mem Q' _))
      (Set.mem_range_self c)
  have hQ_c : I.eval Empty.elim Fin.elim0
      (GFormula.rel Q' fun i ↦
        ((skolemInl L).onTerm (Term.var (Sum.inr (0 : Fin 1)))).subst
          (Sum.elim (fun a ↦ Term.var (Sum.inl a))
            (bindSkolemEnv Fin.elim0
              (Term.func (skolemFunc L ([] : List (Fin 0)).length 0)
                fun j ↦ Term.var (Sum.inr (([] : List (Fin 0))[j])))))) =
      I.relMap Q' (fun _ ↦ c) := by
    rw [GInterp.eval_rel]
    congr 1; funext _
    simp only [LHom.onTerm, Term.subst, Sum.elim_inr, bindSkolemEnv]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, GInterp.realizeTerm_func]
    change I.funMap (skolemFunc L 0 0) _ = c
    congr 1; funext j; exact Fin.elim0 j
  have hA : ∀ {k : ℕ} (ys : Fin k → M) (env : Fin k → (skolemExpansion L).Term (Empty ⊕ Fin k)),
      I.eval Empty.elim ys
        (GFormula.rel A' fun i ↦
          ((skolemInl L).onTerm (Fin.elim0 i)).subst
            (Sum.elim (fun a ↦ Term.var (Sum.inl a)) env)) =
      I.relMap A' Fin.elim0 := by
    intro k ys env
    rw [GInterp.eval_rel]
    congr 1; funext i; exact Fin.elim0 i
  have hQ_u : ∀ u : M, I.eval Empty.elim (Fin.snoc (α := fun _ ↦ M) Fin.elim0 u)
      (GFormula.rel Q' fun _ ↦
        ((skolemInl L).onTerm (Term.var (Sum.inr (0 : Fin 1)))).subst
          (Sum.elim (fun a ↦ Term.var (Sum.inl a)) (liftSkolemEnv Fin.elim0))) =
      I.relMap Q' (fun _ ↦ u) := by
    intro u
    rw [GInterp.eval_rel]
    congr 1; funext _
    simp only [LHom.onTerm, Term.subst, Sum.elim_inr, liftSkolemEnv]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last, GInterp.realizeTerm_var,
      Sum.elim_inr]
    exact Fin.snoc_last (α := fun _ ↦ M) u Fin.elim0
  simpa only [A', Q', hQ_c, hA, hQ_u] using hle

/-- Example 2b is NOT valid in `G_{[0,1]}`, confirming that non-prenex validity-Skolemization
fails in `G_{[0,1]}` (`main.tex:883`). -/
theorem not_valid_example2b_VStd (A : L.Relations 0) (Q : L.Relations 1) :
    ¬Valid VStd (example2bFormula A Q) := by
  rw [valid_iff]
  intro hval
  let f : ULift.{max u v} ℕ → ℝ := fun u ↦ (1 : ℝ) / 2 - 1 / (2 * (u.down : ℝ) + 4)
  let I : GInterp L VStd (ULift.{max u v} ℕ) :=
    { funMap := fun _ _ ↦ ⟨0⟩
      relMap := fun {k} _ args ↦
        if hk : k = 1 then f (args ⟨0, by omega⟩) else 1 / 2
      relMap_mem := fun {k} _ args ↦ by
        split_ifs
        · rw [mem_VStd_iff]
          refine ⟨?_, ?_⟩
          · have h1 : (1 : ℝ) / (2 * ((args ⟨0, by omega⟩).down : ℝ) + 4) ≤ 1 / 4 := by
              have hge : (4 : ℝ) ≤ 2 * ((args ⟨0, by omega⟩).down : ℝ) + 4 := by linarith
              exact one_div_le_one_div_of_le (by norm_num) hge
            simp only [f]; linarith
          · have hpos : (0 : ℝ) ≤ 1 / (2 * ((args ⟨0, by omega⟩).down : ℝ) + 4) := by positivity
            simp only [f]; linarith
        · rw [mem_VStd_iff]; constructor <;> norm_num }
  have h1 := hval (ULift.{max u v} ℕ) I
  rw [GInterp.evalSentence_eq] at h1
  have h0 : ∀ u : ULift.{max u v} ℕ,
      Fin.snoc (α := fun _ ↦ ULift.{max u v} ℕ) Fin.elim0 u (0 : Fin 1) = u :=
    fun u ↦ Fin.snoc_last (α := fun _ ↦ ULift.{max u v} ℕ) u Fin.elim0
  simp only [example2bFormula, GInterp.eval_imp, GInterp.eval_ex,
    GInterp.eval_rel, GInterp.realizeTerm_var, Sum.elim_inr, h0, I,
    show ¬ (0 = 1) by omega, ↓reduceDIte] at h1
  have hf_lt : ∀ u, f u < 1 / 2 := fun u ↦ by
    have hpos : (0 : ℝ) < 1 / (2 * (u.down : ℝ) + 4) := by positivity
    simp only [f]; linarith
  have hsup : sSup (Set.range f) = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩; exact le_of_lt (hf_lt u)
    · by_contra hlt
      push Not at hlt
      have hε : 0 < 1 / 2 - sSup (Set.range f) := by linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 / 2 - sSup (Set.range f)))
      have hbdd : BddAbove (Set.range f) := ⟨1 / 2, by rintro _ ⟨u, rfl⟩; exact le_of_lt (hf_lt u)⟩
      have hle : f ⟨N⟩ ≤ sSup (Set.range f) :=
        le_csSup hbdd (Set.mem_range_self (⟨N⟩ : ULift.{max u v} ℕ))
      have hinv : 1 / (2 * (N : ℝ) + 4) < 1 / 2 - sSup (Set.range f) := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        linarith
      have hfN : f ⟨N⟩ = 1 / 2 - 1 / (2 * (N : ℝ) + 4) := rfl
      linarith
  rw [hsup, goedelImp_of_le le_rfl] at h1
  have hstep : (fun u ↦ goedelImp (1 / 2) (f u)) = f := funext fun u ↦ goedelImp_of_gt (hf_lt u)
  rw [hstep, hsup, goedelImp_of_gt (by norm_num)] at h1
  norm_num at h1

/-- Witness for Example 1 (`main.tex:862-864`): for `φ = ∀ x ∃ y ∀ z (P(y) ↔ P(z))`,
the original formula is NOT valid (nor is its true validity-Skolemization `∃ y (P(y) ↔ P(f(y)))`),
whereas replacing `∀ z` by the constant term `f(c)` as written in `main.tex:863` yields the
universally valid sentence `∃ y (P(y) ↔ P(f(c)))`. -/
theorem example1_fc_valid_vs_orig_invalid (V : GoedelSet) (P : L.Relations 1) :
    let orig : GSentence L :=
      GFormula.all (GFormula.ex (GFormula.all (GFormula.iff
        (GFormula.rel P (fun _ ↦ Term.var (.inr (1 : Fin 3))))
        (GFormula.rel P (fun _ ↦ Term.var (.inr (2 : Fin 3)))))))
    let fcVariant : GSentence (skolemExpansion L) :=
      let cTerm : (skolemExpansion L).Term (Empty ⊕ Fin 1) :=
        Term.func (skolemFunc L 0 0) Fin.elim0
      let fcTerm : (skolemExpansion L).Term (Empty ⊕ Fin 1) :=
        Term.func (skolemFunc L 1 1) ![cTerm]
      GFormula.ex (GFormula.iff
        (GFormula.rel ((skolemInl L).onRelation P) (fun _ ↦ Term.var (.inr (0 : Fin 1))))
        (GFormula.rel ((skolemInl L).onRelation P) (fun _ ↦ fcTerm)))
    ¬Valid V orig ∧ ¬Valid V (skolemValid orig) ∧ Valid V fcVariant := by
  intro orig fcVariant
  have hnot_orig : ¬Valid V orig := by
    rw [valid_iff]
    intro hval
    let I : GInterp L V (ULift.{max u v} Bool) :=
      { funMap := fun _ _ ↦ ⟨false⟩
        relMap := fun {k} _ args ↦
          if hk : k = 1 then (if (args ⟨0, by omega⟩).down then 1 else 0) else 0
        relMap_mem := fun {k} _ args ↦ by
          split_ifs
          · exact V.one_mem
          · exact V.zero_mem
          · exact V.zero_mem }
    have h1 := hval (ULift.{max u v} Bool) I
    rw [GInterp.evalSentence_eq] at h1
    simp only [orig, GInterp.eval_all_eq_one_iff] at h1
    have hfalse := h1 ⟨false⟩
    simp only [GInterp.eval_ex] at hfalse
    have hzero : ∀ y : ULift.{max u v} Bool,
        I.eval Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 ⟨false⟩) y)
          (GFormula.all (GFormula.iff
            (GFormula.rel P (fun _ ↦ Term.var (.inr (1 : Fin 3))))
            (GFormula.rel P (fun _ ↦ Term.var (.inr (2 : Fin 3)))))) = 0 := by
      intro y
      apply le_antisymm _ (I.eval_nonneg _ _ _)
      simp only [GInterp.eval_all]
      refine le_trans (csInf_le (V.bddBelow_range fun z ↦ I.eval_mem _ _ _)
        (Set.mem_range_self (⟨!y.down⟩ : ULift.{max u v} Bool))) ?_
      simp only [GInterp.eval_iff, GInterp.eval_rel,
        GInterp.realizeTerm_var, Sum.elim_inr, I, dite_true]
      have h1' : Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool)
          (Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool)
            (Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool) Fin.elim0 ⟨false⟩) y)
          ⟨!y.down⟩ (1 : Fin 3) = y := by
        change Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool) _ _ (Fin.castSucc (Fin.last 1)) = y
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      have h2' : Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool)
          (Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool)
            (Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool) Fin.elim0 ⟨false⟩) y)
          ⟨!y.down⟩ (2 : Fin 3) = ⟨!y.down⟩ := by
        change Fin.snoc (α := fun _ ↦ ULift.{max u v} Bool) _ _ (Fin.last 2) = ⟨!y.down⟩
        rw [Fin.snoc_last]
      rw [h1', h2']
      cases hy : y.down
      · simp [goedelImp_of_le, goedelImp_of_gt]
      · simp [goedelImp_of_le, goedelImp_of_gt]
    have hsup0 : sSup (Set.range fun y : ULift.{max u v} Bool ↦
        I.eval Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 ⟨false⟩) y)
          (GFormula.all (GFormula.iff
            (GFormula.rel P (fun _ ↦ Term.var (.inr (1 : Fin 3))))
            (GFormula.rel P (fun _ ↦ Term.var (.inr (2 : Fin 3))))))) = 0 := by
      simp [hzero]
    linarith
  have horig_pre : orig.IsPrenex :=
    .all (.ex (.all (.of_isQF (GFormula.isQF_and_iff.mpr
      ⟨GFormula.isQF_imp_iff.mpr ⟨GFormula.isQF_rel _ _, GFormula.isQF_rel _ _⟩,
       GFormula.isQF_imp_iff.mpr ⟨GFormula.isQF_rel _ _, GFormula.isQF_rel _ _⟩⟩))))
  have hnot_sk : ¬Valid V (skolemValid orig) :=
    fun h ↦ hnot_orig ((valid_prenex_iff_skolemValid V horig_pre).mpr h)
  have hval_fc : Valid V fcVariant := by
    rw [valid_iff]
    intro M _ I
    rw [GInterp.evalSentence_eq]
    simp only [fcVariant, GInterp.eval_ex]
    let w : M := I.funMap (skolemFunc L 1 1) ![I.funMap (skolemFunc L 0 0) Fin.elim0]
    have h1 : I.eval Empty.elim (Fin.snoc Fin.elim0 w) (GFormula.iff
        (GFormula.rel ((skolemInl L).onRelation P) (fun _ ↦ Term.var (.inr (0 : Fin 1))))
        (GFormula.rel ((skolemInl L).onRelation P) (fun _ ↦ Term.func (skolemFunc L 1 1)
          ![Term.func (skolemFunc L 0 0) Fin.elim0]))) = 1 := by
      have h0 : Fin.snoc (α := fun _ ↦ M) Fin.elim0 w (0 : Fin 1) = w :=
        Fin.snoc_last (α := fun _ ↦ M) w Fin.elim0
      have hterm : I.realizeTerm (Sum.elim Empty.elim (Fin.snoc Fin.elim0 w))
          (Term.func (skolemFunc L 1 1) ![Term.func (skolemFunc L 0 0) Fin.elim0]) = w := by
        simp only [GInterp.realizeTerm_func, w]
        congr 1; funext i; fin_cases i
        change I.realizeTerm _ (Term.func (skolemFunc L 0 0) Fin.elim0) =
          I.funMap (skolemFunc L 0 0) Fin.elim0
        rw [GInterp.realizeTerm_func]
        congr 1; funext j; exact Fin.elim0 j
      rw [GInterp.eval_iff, GInterp.eval_rel, GInterp.eval_rel]
      simp only [GInterp.realizeTerm_var, Sum.elim_inr, h0, hterm, goedelImp_of_le le_rfl,
        min_self]
    exact le_antisymm (V.le_one (V.sSup_range_mem fun u ↦ I.eval_mem _ _ _))
      (h1 ▸ le_csSup (V.bddAbove_range fun u ↦ I.eval_mem _ _ _) (Set.mem_range_self w))
  exact ⟨hnot_orig, hnot_sk, hval_fc⟩

end SkolemExamples

end Papers.arxiv_2512_05772
