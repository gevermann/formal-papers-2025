module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalmer Apinis, Danel Ahman, "A simple
   formalization of alpha-equivalence", arXiv:2507.10181 (v7), https://arxiv.org/abs/2507.10181,
   DOI: https://doi.org/10.46298/lmcs-22(4:15)2026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10181.Defs
public import Papers.arxiv_2507_10181.SyntaxAlpha

/-!
# Decision Procedure for Alpha-Equivalence

This module formalizes the soundness and completeness proofs for the executable decision procedure
of context-indexed $\alpha$-equivalence of untyped $\lambda$-terms from Apinis and Ahman (*A simple
formalization of alpha-equivalence*, `arXiv:2507.10181v7`, LMCS 22(4:15), 2026), building on
the definitions in `Papers.arxiv_2507_10181.Defs` and properties in
`Papers.arxiv_2507_10181.SyntaxAlpha`.

## Main declarations

- `decVarAlpha_nil_nil`, `decVarAlpha_nil_snoc`, `decVarAlpha_snoc_nil`, `decVarAlpha_snoc_snoc`:
  `@[simp]` equational lemmas for `decVarAlpha` on empty and right-extended (`snoc`) contexts.
- `varAlphaSpec`: correctness equivalence `decVarAlpha xs ys x y = true ↔ VarAlpha xs ys x y`.
- `decAlphaSpec`: correctness equivalence `decAlpha xs ys t u = true ↔ Alpha xs ys t u`.
- `instDecidableAlpha`: `Decidable` instance for `Alpha xs ys t u` derived from `decAlphaSpec`.
- `test1`, `test2`: worked positive and negative examples of deciding $\alpha$-equivalence on
  concrete string-named $\lambda$-terms.

## Source correspondence

- Section 8 and Appendix A: `varAlphaSpec` (`VarAlpha_spec`), `decAlphaSpec`.
- Examples in Section 8: `test1`, `test2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_10181

open scoped Papers.arxiv_2507_10181

/-! ### Deciding Variable Alpha-Equivalence -/

/-- In empty contexts, `decVarAlpha` decides variable equality. -/
@[simp]
theorem decVarAlpha_nil_nil {V : Type*} [DecidableEq V] (x y : V) :
    decVarAlpha [] [] x y = decide (x = y) := by
  rw [decVarAlpha_def, List.reverse_nil, decVarAlphaRev_nil_nil]

/-- An empty left context and a right-extended context never satisfy `decVarAlpha`. -/
@[simp]
theorem decVarAlpha_nil_snoc {V : Type*} [DecidableEq V] (ys : List V) (y' x y : V) :
    decVarAlpha [] (ys ++ [y']) x y = false := by
  simp only [decVarAlpha_def, List.reverse_nil, List.reverse_append, List.reverse_cons,
    List.nil_append, List.singleton_append, decVarAlphaRev_nil_cons]

/-- A right-extended left context and an empty right context never satisfy `decVarAlpha`. -/
@[simp]
theorem decVarAlpha_snoc_nil {V : Type*} [DecidableEq V] (xs : List V) (x' x y : V) :
    decVarAlpha (xs ++ [x']) [] x y = false := by
  simp only [decVarAlpha_def, List.reverse_nil, List.reverse_append, List.reverse_cons,
    List.nil_append, List.singleton_append, decVarAlphaRev_cons_nil]

/-- Right-extension recursion equation for `decVarAlpha`. -/
@[simp]
theorem decVarAlpha_snoc_snoc {V : Type*} [DecidableEq V] (xs ys : List V) (x' y' x y : V) :
    decVarAlpha (xs ++ [x']) (ys ++ [y']) x y =
      if x = x' then decide (y = y')
      else if y = y' then false
      else decVarAlpha xs ys x y := by
  simp only [decVarAlpha_def, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, decVarAlphaRev_cons_cons]

/-- Soundness and completeness of `decVarAlpha` with respect to `VarAlpha`. -/
theorem varAlphaSpec {V : Type*} [DecidableEq V] (xs ys : List V) (x y : V) :
    decVarAlpha xs ys x y = true ↔ VarAlpha xs ys x y := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y', rfl⟩
    · simp
    · rw [List.concat_eq_append]
      simp only [decVarAlpha_nil_snoc, Bool.false_eq_true, varAlpha_nil_left, false_iff, not_and]
      intro h
      simp at h
  | append_singleton xs' x' ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys', y', rfl⟩
    · simp only [decVarAlpha_snoc_nil, Bool.false_eq_true, varAlpha_nil_right, false_iff, not_and]
      intro h
      simp at h
    · rw [List.concat_eq_append, decVarAlpha_snoc_snoc, varAlpha_snoc_iff]
      by_cases hx : x = x' <;> by_cases hy : y = y'
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, ih ys']

/-! ### Deciding Term Alpha-Equivalence -/

/-- Soundness and completeness of `decAlpha` with respect to `Alpha`. -/
theorem decAlphaSpec {V : Type*} [DecidableEq V] (t u : Lam V) (xs ys : List V) :
    decAlpha xs ys t u = true ↔ Alpha xs ys t u := by
  induction t generalizing xs ys u with
  | var x =>
    cases u with
    | var y => simp [varAlphaSpec]
    | app => simp
    | abs => simp
  | app f1 t1 ih1 ih2 =>
    cases u with
    | var => simp
    | app f2 t2 => simp [Bool.and_eq_true, ih1, ih2]
    | abs => simp
  | abs a t1 ih =>
    cases u with
    | var => simp
    | app => simp
    | abs b t2 => simp [ih]

/-- Decidability instance for context-indexed $\alpha$-equivalence `Alpha xs ys t u`. -/
scoped instance instDecidableAlpha {V : Type*} [DecidableEq V] (xs ys : List V) (t u : Lam V) :
    Decidable (Alpha xs ys t u) :=
  decidable_of_iff (decAlpha xs ys t u = true) (decAlphaSpec t u xs ys)

/-! ### Worked Examples -/

/-- Positive decision example: $(\lambda q.\ z)\ y =_\alpha (\lambda w.\ z)\ y$. -/
theorem test1 :
    Alpha [] [] (.app (.abs "q" (.var "z")) (.var "y"))
      (.app (.abs "w" (.var "z")) (.var "y")) :=
  by decide

/-- Negative decision example: $(\lambda z.\ z)\ y \neq_\alpha (\lambda q.\ z)\ y$. -/
theorem test2 :
    ¬ Alpha [] [] (.app (.abs "z" (.var "z")) (.var "y"))
      (.app (.abs "q" (.var "z")) (.var "y")) :=
  by decide

end Papers.arxiv_2507_10181
