module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/


public import Papers.arxiv_2501_13114.ContinuousTerms
public import Papers.arxiv_2501_13114.DivisibleLGroup

import Mathlib.Tactic.NormNum

/-!
# $\ell u^*$-Terms, Unique Readability, Term Translation, and Chang / $\Gamma$ Semantic Bridges

This module formalizes $\ell u^*$-terms, unique readability, term evaluation in $2$-divisible
$\ell u$-groups, and the syntactic/semantic translation $\tau \mapsto \hat{\tau}$ from continuous
terms to $\ell u^*$-terms under standard Lean axioms:

1. **Alphabet $T_t$, $\ell u^*$-terms, unique readability, and $2$-divisible $\ell u$-group
   evaluation**:
   - Alphabet `LUStarSym V` (`zero` $0$, `add` $+$, `neg` $-$, `star` ${}^*$, `inf` $\wedge$,
     `sup` $\vee$, parentheses `(`, `)`, and variables `var v`), formation sequences
     `IsLUStarFormationSeq`, and well-formed $\ell u^*$-term strings `IsLUStarTermString`.
   - Proper-prefix freeness (`not_isLUStarTermString_of_properPrefix`), seven-way mutually
     exclusive unique readability (`luStarTermString_unique_readability`), inductive syntax tree
     `LUStarTerm V`, bijection `luStarTermEquivString`, and evaluation `LUStarTerm.eval` in any
     $2$-divisible $\ell u$-group $(G, u)$ interpreting $({}^*\tau)^G = f^{-1}(u + \tau^G)$
     (`halfElem hdiv (u + τ^G)`), agreeing with `unitStar` whenever $\tau^G \in [0, u]$
     (`LUStarTerm.eval_star_eq_unitStar`).
2. **Translation $\tau \mapsto \hat{\tau}$, source discrepancy counterexample, and Chang / $\Gamma$
   semantic bridge**:
   - Literal translation `ContinuousTerm.toLUStarTermLiteral` (`κ τᵢ ↦ *(y + τ̂ᵢ)`) together with
     unit-interval counterexamples `not_prop53_literal_translation_unitInterval` and
     `not_prop52_literal_translation_unitInterval` witnessing the double-$u$ shift under
     $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$.
   - Repaired translation `ContinuousTerm.toLUStarTerm` (`κ τᵢ ↦ *τ̂ᵢ`, together with `Fin n` to
     `Fin (n + 1)` and string-level translations, plus equivalence with pure-halving evaluation
     `LUStarTerm.evalHalf` of `toLUStarTermLiteral`), proving both
     $[\tau^A(a_1, \dots, a_n)] = \hat{\tau}^{G_A}([a_1], \dots, [a_n], [\bar{1}])$ in the Chang
     group $G_A$ and $\tau^{[0, u]}(g_1, \dots, g_n) = \hat{\tau}^G(g_1, \dots, g_n, u)$ in
     $\Gamma(G, u, *)$.

## Main declarations

- `Papers.arxiv_2501_13114.LUStarSym`,
  `Papers.arxiv_2501_13114.IsLUStarFormationSeq`,
  `Papers.arxiv_2501_13114.IsLUStarTermString`,
  `Papers.arxiv_2501_13114.not_isLUStarTermString_of_properPrefix`,
  `Papers.arxiv_2501_13114.luStarTermString_unique_readability`,
  `Papers.arxiv_2501_13114.LUStarTerm`,
  `Papers.arxiv_2501_13114.isLUStarTermString_iff_existsUnique_luStarTerm`,
  `Papers.arxiv_2501_13114.luStarTermEquivString`,
  `Papers.arxiv_2501_13114.LUStarTerm.eval`,
  `Papers.arxiv_2501_13114.LUStarTerm.eval_star_eq_unitStar`.
- `Papers.arxiv_2501_13114.ContinuousTerm.toLUStarTermLiteral`,
  `Papers.arxiv_2501_13114.not_prop53_literal_translation_unitInterval`,
  `Papers.arxiv_2501_13114.not_prop52_literal_translation_unitInterval`,
  `Papers.arxiv_2501_13114.ContinuousTerm.toLUStarTerm`,
  `Papers.arxiv_2501_13114.ContinuousTerm.toLUStarTermFin`,
  `Papers.arxiv_2501_13114.LUStarTerm.evalHalf`,
  `Papers.arxiv_2501_13114.eval_toLUStarTerm_eq_evalHalf_literal`,
  `Papers.arxiv_2501_13114.val_changGroupEmbed_eval_eq_toLUStarTerm_eval`,
  `Papers.arxiv_2501_13114.val_changGroupEmbed_eval_eq_toLUStarTermFin_eval`,
  `Papers.arxiv_2501_13114.val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval`,
  `Papers.arxiv_2501_13114.val_gammaContinuousAlgebra_eval_eq_toLUStarTermFin_eval`.

## Source correspondence

Corresponds to the second half of Section 5 (lines 911–973) of
`Continuous_algebra_1.tex`:
- Definition 5.3, Theorem 5.3, and $\ell u^*$-term evaluation (lines 911–931; with routine
  variable-index clarification $\tau_i = x_k$ in T1): `LUStarSym`, `LUStarSymOn`,
  `IsLUStarFormationStep`, `IsLUStarFormationSeq`, `IsLUStarTermString`,
  `not_isLUStarTermString_of_properPrefix`, `luStarTermString_unique_readability`, `LUStarTerm`,
  `isLUStarTermString_iff_existsUnique_luStarTerm`, `luStarTermEquivString`, `LUStarTerm.eval`,
  `evalLUStarTermString`, `LUStarTerm.eval_star_eq_unitStar`.
- Translation $\tau \mapsto \hat{\tau}$ and Propositions 5.2–5.3 (`\label{l5.2}`,
  lines 932–973): `ContinuousTerm.toLUStarTermLiteral`, `ContinuousTerm.toLUStarTerm`,
  `ContinuousTerm.toLUStarTermFin`, `translateContinuousTermString`,
  `val_changGroupEmbed_eval_eq_toLUStarTerm_eval`,
  `val_changGroupEmbed_eval_eq_toLUStarTermFin_eval`,
  `val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval`,
  `val_gammaContinuousAlgebra_eval_eq_toLUStarTermFin_eval`.

## Formalization Notes

- **Section 5, Translation Rule 5 (line 938 vs. lines 930, 952, 971 of `Continuous_algebra_1.tex`,
  `arXiv:2501.13114`)**: Line 930 defines the interpretation of ${}^*$ on $\ell u^*$-terms in a
  $2$-divisible $\ell u$-group $(G, u)$ by $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$, which already
  adds the strong unit $u$ prior to halving. Line 938 simultaneously defines the translation of
  $\kappa\tau_i$ into $T_{t+1}$ (where $y$ is evaluated at $[\bar{1}] = u$) as
  $\kappa\tau_i \mapsto {}^*(y + \hat{\tau}_i)$. Combining these two conventions shifts by $u$
  twice: on the canonical $2$-divisible $\ell u$-group $(G, u) = (\mathbb{R}, 1)$ with
  $\Gamma(\mathbb{R}, 1, *) = [0, 1]$ and $\tau = \kappa\bar{0}$, we have
  $\tau^{[0, 1]} = (0 + 1)/2 = 1/2$, whereas the literal translation ${}^*(y + 0)$ evaluates at
  $y = 1$ to $f^{-1}(1 + (1 + 0)) = 1 \neq 1/2$ (`not_prop53_literal_translation_unitInterval`,
  `not_prop52_literal_translation_unitInterval`). Defining the translation instead by
  $\kappa\tau_i \mapsto {}^*\hat{\tau}_i$ (`ContinuousTerm.toLUStarTerm`), as used in the paper's
  own proofs at lines 952, 971, 1087, and 1193 (or equivalently interpreting ${}^*$ on $T_{t+1}$
  as pure halving $f^{-1}(\sigma^G)$ paired with ${}^*(y + \hat{\tau}_i)$, proved equivalent in
  `eval_toLUStarTerm_eq_evalHalf_literal`), makes both semantic bridge propositions hold.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

section LUStarTerms

/-- Alphabet of symbols for $\ell u^*$-terms over a variable type `V`: constants and operations
`0` (`zero`), `+` (`add`), `-` (`neg`), `*` (`star`), `∧` (`inf`), `∨` (`sup`), parentheses
`(` (`lparen`) and `)` (`rparen`), and variables `var v`. -/
inductive LUStarSym (V : Type*) : Type _
  | zero : LUStarSym V
  | add : LUStarSym V
  | neg : LUStarSym V
  | star : LUStarSym V
  | inf : LUStarSym V
  | sup : LUStarSym V
  | lparen : LUStarSym V
  | rparen : LUStarSym V
  | var : V → LUStarSym V
  deriving DecidableEq, Repr

/-- Finite-variable specialization
$T_t = \{0, +, -, {}^*, \wedge, \vee, (, ), x_1, \dots, x_t\}$ of `LUStarSym (Fin t)`. -/
abbrev LUStarSymOn (t : ℕ) : Type := LUStarSym (Fin t)

/-- Strings over the $\ell u^*$-term alphabet `LUStarSym V`. -/
abbrev LUStarSymString (V : Type*) : Type _ := List (LUStarSym V)

/-- Single formation step (clauses T1–T7) for an $\ell u^*$-term string `s` given the list `prev`
of strictly earlier strings in a formation sequence. -/
def IsLUStarFormationStep {V : Type*} (prev : List (List (LUStarSym V)))
    (s : List (LUStarSym V)) : Prop :=
  (∃ v : V, s = [.var v]) ∨
  s = [.zero] ∨
  (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
  (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.inf] ++ τ₂ ++ [.rparen]) ∨
  (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.sup] ++ τ₂ ++ [.rparen]) ∨
  (∃ τ₁ ∈ prev, s = [.neg] ++ τ₁) ∨
  (∃ τ₁ ∈ prev, s = [.star] ++ τ₁)

/-- Definitional expansion of `IsLUStarFormationStep`. -/
theorem isLUStarFormationStep_def {V : Type*} (prev : List (List (LUStarSym V)))
    (s : List (LUStarSym V)) :
    IsLUStarFormationStep prev s =
      ((∃ v : V, s = [.var v]) ∨
       s = [.zero] ∨
       (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
       (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.inf] ++ τ₂ ++ [.rparen]) ∨
       (∃ τ₁ ∈ prev, ∃ τ₂ ∈ prev, s = [.lparen] ++ τ₁ ++ [.sup] ++ τ₂ ++ [.rparen]) ∨
       (∃ τ₁ ∈ prev, s = [.neg] ++ τ₁) ∨
       (∃ τ₁ ∈ prev, s = [.star] ++ τ₁)) := rfl

private lemma isLUStarFormationStep_mono {V : Type*}
    {prev₁ prev₂ : List (List (LUStarSym V))} (hsub : ∀ s ∈ prev₁, s ∈ prev₂)
    {s : List (LUStarSym V)} (hs : IsLUStarFormationStep prev₁ s) :
    IsLUStarFormationStep prev₂ s := by
  rcases hs with h | h |
    ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ |
    ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, τ₂, hsub τ₂ h₂, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, τ₂, hsub τ₂ h₂, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, τ₂, hsub τ₂ h₂, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hsub τ₁ h₁, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hsub τ₁ h₁, rfl⟩)))))

/-- A finite sequence `seq = [τ₁, …, τ_n]` of strings on `LUStarSym V` is an *$\ell u^*$-formation
sequence* if every entry `seq[i]` satisfies one of T1–T7 with respect to `seq.take i`. -/
def IsLUStarFormationSeq {V : Type*} (seq : List (List (LUStarSym V))) : Prop :=
  ∀ i : Fin seq.length, IsLUStarFormationStep (seq.take i.1) (seq.get i)

/-- Definitional expansion of `IsLUStarFormationSeq`. -/
theorem isLUStarFormationSeq_def {V : Type*} (seq : List (List (LUStarSym V))) :
    IsLUStarFormationSeq seq =
      (∀ i : Fin seq.length, IsLUStarFormationStep (seq.take i.1) (seq.get i)) := rfl

@[simp]
theorem isLUStarFormationSeq_nil {V : Type*} :
    IsLUStarFormationSeq ([] : List (List (LUStarSym V))) :=
  fun i ↦ Fin.elim0 i

theorem isLUStarFormationSeq_concat_iff {V : Type*} (seq : List (List (LUStarSym V)))
    (s : List (LUStarSym V)) :
    IsLUStarFormationSeq (seq ++ [s]) ↔
      IsLUStarFormationSeq seq ∧ IsLUStarFormationStep seq s := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hseq, hs⟩ i ↦ ?_⟩
  · have hi : i.1 < (seq ++ [s]).length := by simp
    have hstep := h ⟨i.1, hi⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt i.2),
      List.get_eq_getElem, List.getElem_append_left i.2] at hstep
  · have hlast := h ⟨seq.length, by simp⟩
    simpa [List.take_append_of_le_length] using hlast
  · by_cases hi : i.1 < seq.length
    · have hstep := hseq ⟨i.1, hi⟩
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi),
        List.get_eq_getElem, List.getElem_append_left hi]
    · have heq : i.1 = seq.length := by have := i.2; simp at this; omega
      simpa [heq, List.take_append_of_le_length] using hs

private lemma isLUStarFormationSeq_append {V : Type*}
    {seq₁ seq₂ : List (List (LUStarSym V))}
    (h₁ : IsLUStarFormationSeq seq₁) (h₂ : IsLUStarFormationSeq seq₂) :
    IsLUStarFormationSeq (seq₁ ++ seq₂) := by
  intro i
  by_cases hi : i.1 < seq₁.length
  · have hstep := h₁ ⟨i.1, hi⟩
    rwa [List.take_append_of_le_length (Nat.le_of_lt hi),
      List.get_eq_getElem, List.getElem_append_left hi]
  · have hle : seq₁.length ≤ i.1 := Nat.le_of_not_lt hi
    have hi₂ : i.1 - seq₁.length < seq₂.length := by have := i.2; simp at this; omega
    have hstep := h₂ ⟨i.1 - seq₁.length, hi₂⟩
    have hget : (seq₁ ++ seq₂).get i = seq₂.get ⟨i.1 - seq₁.length, hi₂⟩ := by
      simp [List.getElem_append_right hle]
    rw [hget, List.take_append]
    exact isLUStarFormationStep_mono (fun _ hx ↦ List.mem_append_right _ hx) hstep

private lemma isLUStarFormationSeq_take {V : Type*}
    {seq : List (List (LUStarSym V))} (hseq : IsLUStarFormationSeq seq) (k : ℕ) :
    IsLUStarFormationSeq (seq.take k) :=
  formationSeq_take_step IsLUStarFormationStep hseq k

/-- A string `τ` on `LUStarSym V` is an *$\ell u^*$-term string* if there exists a nonempty
formation sequence `seq` whose last element is `τ`. -/
def IsLUStarTermString {V : Type*} (τ : List (LUStarSym V)) : Prop :=
  ∃ (seq : List (List (LUStarSym V))) (hne : seq ≠ []),
    IsLUStarFormationSeq seq ∧ seq.getLast hne = τ

/-- Definitional expansion of `IsLUStarTermString`. -/
theorem isLUStarTermString_def {V : Type*} (τ : List (LUStarSym V)) :
    IsLUStarTermString τ =
      (∃ (seq : List (List (LUStarSym V))) (hne : seq ≠ []),
        IsLUStarFormationSeq seq ∧ seq.getLast hne = τ) := rfl

/-- Unfolding characterization of `IsLUStarTermString`. -/
@[simp, grind =]
theorem isLUStarTermString_iff {V : Type*} {τ : List (LUStarSym V)} :
    IsLUStarTermString τ ↔
      ∃ (seq : List (List (LUStarSym V))) (hne : seq ≠ []),
        IsLUStarFormationSeq seq ∧ seq.getLast hne = τ := Iff.rfl

/-- Every entry occurring in an $\ell u^*$-formation sequence is an $\ell u^*$-term string. -/
theorem isLUStarTermString_of_mem_formationSeq {V : Type*}
    {seq : List (List (LUStarSym V))} (hseq : IsLUStarFormationSeq seq)
    {s : List (LUStarSym V)} (hs : s ∈ seq) : IsLUStarTermString s := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  let pre := seq.take (i.1 + 1)
  have hne : pre ≠ [] := by
    intro h; have hlen := congrArg List.length h; simp [pre] at hlen
  refine ⟨pre, hne, isLUStarFormationSeq_take hseq (i.1 + 1), ?_⟩
  rw [List.getLast_eq_getElem hne]
  simp [pre]

/-- Clause T1: `[.var v]` is an $\ell u^*$-term string for every `v : V`. -/
theorem isLUStarTermString_var {V : Type*} (v : V) :
    IsLUStarTermString ([.var v] : List (LUStarSym V)) :=
  ⟨[[.var v]], List.cons_ne_nil _ _, fun i ↦ by
    have hi : i.1 = 0 := by
      have := i.2; simp only [List.length_cons, List.length_nil] at this; omega
    simp [IsLUStarFormationStep], rfl⟩

/-- Clause T2: `[.zero]` is an $\ell u^*$-term string. -/
theorem isLUStarTermString_zero {V : Type*} :
    IsLUStarTermString ([.zero] : List (LUStarSym V)) :=
  ⟨[[.zero]], List.cons_ne_nil _ _, fun i ↦ by
    have hi : i.1 = 0 := by
      have := i.2; simp only [List.length_cons, List.length_nil] at this; omega
    simp [IsLUStarFormationStep], rfl⟩

/-- Clause T3: if `τ₁` and `τ₂` are $\ell u^*$-term strings, so is
`[.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]`. -/
theorem isLUStarTermString_add {V : Type*} {τ₁ τ₂ : List (LUStarSym V)}
    (h₁ : IsLUStarTermString τ₁) (h₂ : IsLUStarTermString τ₂) :
    IsLUStarTermString ([.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  obtain ⟨seq₂, hne₂, hf₂, rfl⟩ := h₂
  refine ⟨(seq₁ ++ seq₂) ++ [[.lparen] ++ seq₁.getLast hne₁ ++ [.add] ++
      seq₂.getLast hne₂ ++ [.rparen]], by simp,
    (isLUStarFormationSeq_concat_iff _ _).mpr ⟨isLUStarFormationSeq_append hf₁ hf₂,
      Or.inr (Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.getLast_mem hne₁),
        _, List.mem_append_right _ (List.getLast_mem hne₂), rfl⟩))⟩, by simp⟩

/-- Clause T4: if `τ₁` and `τ₂` are $\ell u^*$-term strings, so is
`[.lparen] ++ τ₁ ++ [.inf] ++ τ₂ ++ [.rparen]`. -/
theorem isLUStarTermString_inf {V : Type*} {τ₁ τ₂ : List (LUStarSym V)}
    (h₁ : IsLUStarTermString τ₁) (h₂ : IsLUStarTermString τ₂) :
    IsLUStarTermString ([.lparen] ++ τ₁ ++ [.inf] ++ τ₂ ++ [.rparen]) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  obtain ⟨seq₂, hne₂, hf₂, rfl⟩ := h₂
  refine ⟨(seq₁ ++ seq₂) ++ [[.lparen] ++ seq₁.getLast hne₁ ++ [.inf] ++
      seq₂.getLast hne₂ ++ [.rparen]], by simp,
    (isLUStarFormationSeq_concat_iff _ _).mpr ⟨isLUStarFormationSeq_append hf₁ hf₂,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.getLast_mem hne₁),
        _, List.mem_append_right _ (List.getLast_mem hne₂), rfl⟩)))⟩, by simp⟩

/-- Clause T5: if `τ₁` and `τ₂` are $\ell u^*$-term strings, so is
`[.lparen] ++ τ₁ ++ [.sup] ++ τ₂ ++ [.rparen]`. -/
theorem isLUStarTermString_sup {V : Type*} {τ₁ τ₂ : List (LUStarSym V)}
    (h₁ : IsLUStarTermString τ₁) (h₂ : IsLUStarTermString τ₂) :
    IsLUStarTermString ([.lparen] ++ τ₁ ++ [.sup] ++ τ₂ ++ [.rparen]) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  obtain ⟨seq₂, hne₂, hf₂, rfl⟩ := h₂
  refine ⟨(seq₁ ++ seq₂) ++ [[.lparen] ++ seq₁.getLast hne₁ ++ [.sup] ++
      seq₂.getLast hne₂ ++ [.rparen]], by simp,
    (isLUStarFormationSeq_concat_iff _ _).mpr ⟨isLUStarFormationSeq_append hf₁ hf₂,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.mem_append_left _ (List.getLast_mem hne₁),
        _, List.mem_append_right _ (List.getLast_mem hne₂), rfl⟩))))⟩, by simp⟩

/-- Clause T6: if `τ₁` is an $\ell u^*$-term string, so is `[.neg] ++ τ₁`. -/
theorem isLUStarTermString_neg {V : Type*} {τ₁ : List (LUStarSym V)}
    (h₁ : IsLUStarTermString τ₁) : IsLUStarTermString ([.neg] ++ τ₁) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  refine ⟨seq₁ ++ [[.neg] ++ seq₁.getLast hne₁], by simp,
    (isLUStarFormationSeq_concat_iff _ _).mpr
      ⟨hf₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getLast_mem hne₁, rfl⟩)))))⟩,
    by simp⟩

/-- Clause T7: if `τ₁` is an $\ell u^*$-term string, so is `[.star] ++ τ₁`. -/
theorem isLUStarTermString_star {V : Type*} {τ₁ : List (LUStarSym V)}
    (h₁ : IsLUStarTermString τ₁) : IsLUStarTermString ([.star] ++ τ₁) := by
  obtain ⟨seq₁, hne₁, hf₁, rfl⟩ := h₁
  refine ⟨seq₁ ++ [[.star] ++ seq₁.getLast hne₁], by simp,
    (isLUStarFormationSeq_concat_iff _ _).mpr
      ⟨hf₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getLast_mem hne₁, rfl⟩)))))⟩,
    by simp⟩

/-- Decomposition of any $\ell u^*$-term string into one of T1–T7 whose immediate subterms are
themselves $\ell u^*$-term strings. -/
theorem isLUStarTermString_cases {V : Type*} {τ : List (LUStarSym V)}
    (hτ : IsLUStarTermString τ) :
    (∃ v : V, τ = [.var v]) ∨
    τ = [.zero] ∨
    (∃ τ₁ τ₂, IsLUStarTermString τ₁ ∧ IsLUStarTermString τ₂ ∧
      τ = [.lparen] ++ τ₁ ++ [.add] ++ τ₂ ++ [.rparen]) ∨
    (∃ τ₁ τ₂, IsLUStarTermString τ₁ ∧ IsLUStarTermString τ₂ ∧
      τ = [.lparen] ++ τ₁ ++ [.inf] ++ τ₂ ++ [.rparen]) ∨
    (∃ τ₁ τ₂, IsLUStarTermString τ₁ ∧ IsLUStarTermString τ₂ ∧
      τ = [.lparen] ++ τ₁ ++ [.sup] ++ τ₂ ++ [.rparen]) ∨
    (∃ τ₁, IsLUStarTermString τ₁ ∧ τ = [.neg] ++ τ₁) ∨
    (∃ τ₁, IsLUStarTermString τ₁ ∧ τ = [.star] ++ τ₁) := by
  obtain ⟨prev, hmem_sub, hstep⟩ := last_formationStep_of_termString hτ
  rcases hstep with h | h |
    ⟨τ₁, h₁, τ₂, h₂, heq⟩ | ⟨τ₁, h₁, τ₂, h₂, heq⟩ | ⟨τ₁, h₁, τ₂, h₂, heq⟩ |
    ⟨τ₁, h₁, heq⟩ | ⟨τ₁, h₁, heq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨τ₁, τ₂, hmem_sub τ₁ h₁, hmem_sub τ₂ h₂, heq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, τ₂, hmem_sub τ₁ h₁, hmem_sub τ₂ h₂, heq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, τ₂, hmem_sub τ₁ h₁, hmem_sub τ₂ h₂, heq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hmem_sub τ₁ h₁, heq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hmem_sub τ₁ h₁, heq⟩)))))

private def luStarSymEquivGen (V : Type*) :
    LUStarSym V ≃ GenSym (Fin 2) (Fin 3) V where
  toFun
    | .zero => .zero
    | .add => .binary 0
    | .inf => .binary 1
    | .sup => .binary 2
    | .neg => .unary 0
    | .star => .unary 1
    | .lparen => .lparen
    | .rparen => .rparen
    | .var v => .var v
  invFun
    | .zero => .zero
    | .binary 0 => .add
    | .binary 1 => .inf
    | .binary 2 => .sup
    | .unary 0 => .neg
    | .unary 1 => .star
    | .lparen => .lparen
    | .rparen => .rparen
    | .var v => .var v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | u | b | _ | _ | v
    · rfl
    · match u with | 0 => rfl | 1 => rfl
    · match b with | 0 => rfl | 1 => rfl | 2 => rfl
    · rfl
    · rfl
    · rfl

private lemma luStarFormationStep_iff_gen {V : Type*}
    (prev : List (List (LUStarSym V))) (s : List (LUStarSym V)) :
    IsLUStarFormationStep prev s ↔
      IsGenFormationStep (prev.map (List.map (luStarSymEquivGen V)))
        (s.map (luStarSymEquivGen V)) := by
  let e := luStarSymEquivGen V
  have hmap_inj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  refine ⟨?_, ?_⟩
  · rintro (⟨v, rfl⟩ | rfl |
      ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ | ⟨τ₁, h₁, τ₂, h₂, rfl⟩ |
      ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨0, τ₁.map e, List.mem_map_of_mem h₁,
        τ₂.map e, List.mem_map_of_mem h₂, by simp [e, luStarSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨1, τ₁.map e, List.mem_map_of_mem h₁,
        τ₂.map e, List.mem_map_of_mem h₂, by simp [e, luStarSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨2, τ₁.map e, List.mem_map_of_mem h₁,
        τ₂.map e, List.mem_map_of_mem h₂, by simp [e, luStarSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨0, τ₁.map e, List.mem_map_of_mem h₁,
        by simp [e, luStarSymEquivGen]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, τ₁.map e, List.mem_map_of_mem h₁,
        by simp [e, luStarSymEquivGen]⟩))
  · rintro (⟨v, hv⟩ | h0 | ⟨b, σ₁, h₁, σ₂, h₂, hbin⟩ | ⟨u, σ₁, h₁, hun⟩)
    · exact Or.inl ⟨v, hmap_inj hv⟩
    · exact Or.inr (Or.inl (hmap_inj h0))
    · obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨τ₂, hτ₂, rfl⟩ := List.mem_map.mp h₂
      match b with
      | 0 => exact Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, τ₂, hτ₂, hmap_inj (by
          simpa [e, luStarSymEquivGen] using hbin)⟩))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, τ₂, hτ₂, hmap_inj (by
          simpa [e, luStarSymEquivGen] using hbin)⟩)))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, τ₂, hτ₂, hmap_inj (by
          simpa [e, luStarSymEquivGen] using hbin)⟩))))
    · obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp h₁
      match u with
      | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨τ₁, hτ₁, hmap_inj (by
          simpa [e, luStarSymEquivGen] using hun)⟩)))))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨τ₁, hτ₁, hmap_inj (by
          simpa [e, luStarSymEquivGen] using hun)⟩)))))

private lemma isLUStarTermString_iff_isGenTermString {V : Type*}
    (τ : List (LUStarSym V)) :
    IsLUStarTermString τ ↔
      IsGenTermString (τ.map (luStarSymEquivGen V)) := by
  let e := luStarSymEquivGen V
  let f : List (LUStarSym V) → List (GenSym (Fin 2) (Fin 3) V) := List.map e
  let g : List (GenSym (Fin 2) (Fin 3) V) → List (LUStarSym V) := List.map e.symm
  have hgf : ∀ s, g (f s) = s := fun s ↦ by simp [f, g, e]
  have hfg : ∀ s, f (g s) = s := fun s ↦ by simp [f, g, e]
  refine ⟨fun ⟨seq, hne, hseq, hlast⟩ ↦ ?_, fun ⟨seq, hne, hseq, hlast⟩ ↦ ?_⟩
  · have hne' : seq.map f ≠ [] := by simpa using hne
    refine ⟨seq.map f, hne', fun i ↦ ?_, ?_⟩
    · have hi : i.1 < seq.length := by simpa using i.2
      have htake : (seq.map f).take i.1 = (seq.take i.1).map f := List.map_take.symm
      have hget : (seq.map f).get i = f (seq.get ⟨i.1, hi⟩) := by simp
      rw [htake, hget]
      exact (luStarFormationStep_iff_gen (seq.take i.1) (seq.get ⟨i.1, hi⟩)).mp
        (hseq ⟨i.1, hi⟩)
    · rw [List.getLast_map hne', hlast]
  · have hne' : seq.map g ≠ [] := by simpa using hne
    refine ⟨seq.map g, hne', fun i ↦ ?_, ?_⟩
    · have hi : i.1 < seq.length := by simpa using i.2
      refine (luStarFormationStep_iff_gen ((seq.map g).take i.1)
        ((seq.map g).get i)).mpr ?_
      have hmap_take : ((seq.map g).take i.1).map f = seq.take i.1 := by
        rw [← List.map_take, List.map_map]
        have hid : f ∘ g = id := funext hfg
        rw [hid, List.map_id]
      have hmap_get : ((seq.map g).get i).map e = seq.get ⟨i.1, hi⟩ := by
        simp [g, e]
      rw [hmap_take, hmap_get]
      exact hseq ⟨i.1, hi⟩
    · rw [List.getLast_map hne', hlast]
      exact hgf τ

/-- **Proper-Prefix Freeness of $\ell u^*$-Terms**: no proper initial segment (`p <+: τ` with
`p ≠ τ`) of an $\ell u^*$-term string `τ` is an $\ell u^*$-term string. -/
theorem not_isLUStarTermString_of_properPrefix {V : Type*}
    {p τ : List (LUStarSym V)}
    (hτ : IsLUStarTermString τ) (hp : p <+: τ) (hne : p ≠ τ) :
    ¬ IsLUStarTermString p := by
  rw [isLUStarTermString_iff_isGenTermString] at hτ ⊢
  have hinj : Function.Injective (List.map (luStarSymEquivGen V)) :=
    List.map_injective_iff.mpr (luStarSymEquivGen V).injective
  exact not_isGenTermString_of_properPrefix hτ (hp.map _) (hinj.ne hne)

/-- General binary-connective injectivity for parenthesized $\ell u^*$-term strings: if
`[.lparen] ++ τ₁ ++ [op₁] ++ τ₂ ++ [.rparen] = [.lparen] ++ σ₁ ++ [op₂] ++ σ₂ ++ [.rparen]`
with `τ₁, σ₁` $\ell u^*$-term strings and `op₁, op₂ ∈ {.add, .inf, .sup}`, then `op₁ = op₂`,
`τ₁ = σ₁`, and `τ₂ = σ₂`. -/
private lemma luStarTermString_binary_inj {V : Type*}
    {b₁ b₂ : Fin 3}
    {op₁ op₂ : LUStarSym V}
    (hop₁ : luStarSymEquivGen V op₁ = GenSym.binary b₁)
    (hop₂ : luStarSymEquivGen V op₂ = GenSym.binary b₂)
    {τ₁ τ₂ σ₁ σ₂ : List (LUStarSym V)}
    (hτ₁ : IsLUStarTermString τ₁) (hσ₁ : IsLUStarTermString σ₁)
    (heq : [.lparen] ++ τ₁ ++ [op₁] ++ τ₂ ++ [.rparen] =
      [.lparen] ++ σ₁ ++ [op₂] ++ σ₂ ++ [.rparen]) :
    op₁ = op₂ ∧ τ₁ = σ₁ ∧ τ₂ = σ₂ := by
  let e := luStarSymEquivGen V
  have hmap := congrArg (List.map e) heq
  simp only [List.map_append, List.map_cons, List.map_nil] at hmap
  have hmap' :
      [.lparen] ++ τ₁.map e ++ [e op₁] ++ τ₂.map e ++ [.rparen] =
        [.lparen] ++ σ₁.map e ++ [e op₂] ++ σ₂.map e ++ [.rparen] := by
    simpa [e, luStarSymEquivGen] using hmap
  rw [hop₁, hop₂] at hmap'
  have h12 := genTermString_binary_inj
    ((isLUStarTermString_iff_isGenTermString τ₁).mp hτ₁)
    ((isLUStarTermString_iff_isGenTermString σ₁).mp hσ₁) hmap'
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hop : op₁ = op₂ := e.injective (hop₁.trans ((congrArg GenSym.binary h12.1).trans hop₂.symm))
  exact ⟨hop, hinj h12.2.1, hinj h12.2.2⟩

/-! ### Inductive Syntax Tree `LUStarTerm V`, Bijection, and Group Evaluation -/

/-- Inductive syntax tree of $\ell u^*$-terms over a variable type `V`. -/
inductive LUStarTerm (V : Type*) : Type _
  | var : V → LUStarTerm V
  | zero : LUStarTerm V
  | add : LUStarTerm V → LUStarTerm V → LUStarTerm V
  | inf : LUStarTerm V → LUStarTerm V → LUStarTerm V
  | sup : LUStarTerm V → LUStarTerm V → LUStarTerm V
  | neg : LUStarTerm V → LUStarTerm V
  | star : LUStarTerm V → LUStarTerm V
  deriving DecidableEq, Repr

/-- Finite-variable specialization `LUStarTerm (Fin t)` corresponding to $\ell u^*$-terms over
$T_t = \{0, +, -, {}^*, \wedge, \vee, (, ), x_1, \dots, x_t\}$. -/
abbrev LUStarTermOn (t : ℕ) : Type := LUStarTerm (Fin t)

namespace LUStarTerm

/-- Serialize an inductive `LUStarTerm V` to its fully parenthesized symbol string in
`List (LUStarSym V)`. -/
def toString {V : Type*} : LUStarTerm V → List (LUStarSym V)
  | .var v => [.var v]
  | .zero => [.zero]
  | .add t₁ t₂ => [.lparen] ++ t₁.toString ++ [.add] ++ t₂.toString ++ [.rparen]
  | .inf t₁ t₂ => [.lparen] ++ t₁.toString ++ [.inf] ++ t₂.toString ++ [.rparen]
  | .sup t₁ t₂ => [.lparen] ++ t₁.toString ++ [.sup] ++ t₂.toString ++ [.rparen]
  | .neg t₁ => [.neg] ++ t₁.toString
  | .star t₁ => [.star] ++ t₁.toString

@[simp, grind =]
theorem toString_var {V : Type*} (v : V) : (var v).toString = [.var v] := rfl

@[simp, grind =]
theorem toString_zero {V : Type*} : (zero : LUStarTerm V).toString = [.zero] := rfl

@[simp, grind =]
theorem toString_add {V : Type*} (t₁ t₂ : LUStarTerm V) :
    (add t₁ t₂).toString = [.lparen] ++ t₁.toString ++ [.add] ++ t₂.toString ++ [.rparen] := rfl

@[simp, grind =]
theorem toString_inf {V : Type*} (t₁ t₂ : LUStarTerm V) :
    (inf t₁ t₂).toString = [.lparen] ++ t₁.toString ++ [.inf] ++ t₂.toString ++ [.rparen] := rfl

@[simp, grind =]
theorem toString_sup {V : Type*} (t₁ t₂ : LUStarTerm V) :
    (sup t₁ t₂).toString = [.lparen] ++ t₁.toString ++ [.sup] ++ t₂.toString ++ [.rparen] := rfl

@[simp, grind =]
theorem toString_neg {V : Type*} (t₁ : LUStarTerm V) :
    (neg t₁).toString = [.neg] ++ t₁.toString := rfl

@[simp, grind =]
theorem toString_star {V : Type*} (t₁ : LUStarTerm V) :
    (star t₁).toString = [.star] ++ t₁.toString := rfl

/-- The serialized string `t.toString` of every `t : LUStarTerm V` is a well-formed $\ell u^*$-term
string. -/
theorem isLUStarTermString_toString {V : Type*} (t : LUStarTerm V) :
    IsLUStarTermString t.toString := by
  induction t with
  | var v => exact isLUStarTermString_var v
  | zero => exact isLUStarTermString_zero
  | add _ _ ih₁ ih₂ => exact isLUStarTermString_add ih₁ ih₂
  | inf _ _ ih₁ ih₂ => exact isLUStarTermString_inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact isLUStarTermString_sup ih₁ ih₂
  | neg _ ih => exact isLUStarTermString_neg ih
  | star _ ih => exact isLUStarTermString_star ih

/-- `LUStarTerm.toString` is injective. -/
theorem toString_injective {V : Type*} :
    Function.Injective (toString : LUStarTerm V → List (LUStarSym V)) := by
  intro t₁
  induction t₁ with
  | var v =>
    intro t₂ h
    cases t₂ with
    | var w => exact congrArg var (LUStarSym.var.inj (List.cons.inj h).1)
    | _ => cases h
  | zero =>
    intro t₂ h
    cases t₂ with
    | zero => rfl
    | _ => cases h
  | add a₁ a₂ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | add b₁ b₂ =>
      obtain ⟨_, hs₁, hs₂⟩ := luStarTermString_binary_inj (b₁ := 0) (b₂ := 0) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      rw [ih₁ hs₁, ih₂ hs₂]
    | inf b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 0) (b₂ := 1) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | sup b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 0) (b₂ := 2) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | _ => cases h
  | inf a₁ a₂ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | add b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 1) (b₂ := 0) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | inf b₁ b₂ =>
      obtain ⟨_, hs₁, hs₂⟩ := luStarTermString_binary_inj (b₁ := 1) (b₂ := 1) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      rw [ih₁ hs₁, ih₂ hs₂]
    | sup b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 1) (b₂ := 2) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | _ => cases h
  | sup a₁ a₂ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | add b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 2) (b₂ := 0) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | inf b₁ b₂ =>
      obtain ⟨hop, _, _⟩ := luStarTermString_binary_inj (b₁ := 2) (b₂ := 1) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      cases hop
    | sup b₁ b₂ =>
      obtain ⟨_, hs₁, hs₂⟩ := luStarTermString_binary_inj (b₁ := 2) (b₂ := 2) rfl rfl
        (isLUStarTermString_toString a₁) (isLUStarTermString_toString b₁) h
      rw [ih₁ hs₁, ih₂ hs₂]
    | _ => cases h
  | neg a ih =>
    intro t₂ h
    cases t₂ with
    | neg b => exact congrArg neg (ih (List.cons.inj h).2)
    | _ => cases h
  | star a ih =>
    intro t₂ h
    cases t₂ with
    | star b => exact congrArg star (ih (List.cons.inj h).2)
    | _ => cases h

/-- Every $\ell u^*$-term string is the serialization of at least one `LUStarTerm V`. -/
theorem exists_luStarTerm_of_isLUStarTermString {V : Type*}
    {s : List (LUStarSym V)} (hs : IsLUStarTermString s) :
    ∃ t : LUStarTerm V, t.toString = s := by
  have key : ∀ n : ℕ, ∀ s : List (LUStarSym V), s.length = n → IsLUStarTermString s →
      ∃ t : LUStarTerm V, t.toString = s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hlen hs
      subst hlen
      rcases isLUStarTermString_cases hs with
        ⟨v, rfl⟩ | rfl |
        ⟨τ₁, τ₂, h₁, h₂, rfl⟩ | ⟨τ₁, τ₂, h₁, h₂, rfl⟩ | ⟨τ₁, τ₂, h₁, h₂, rfl⟩ |
        ⟨τ₁, h₁, rfl⟩ | ⟨τ₁, h₁, rfl⟩
      · exact ⟨.var v, rfl⟩
      · exact ⟨.zero, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp [List.length_append]) τ₁ rfl h₁
        obtain ⟨t₂, rfl⟩ := ih τ₂.length (by simp [List.length_append]; omega) τ₂ rfl h₂
        exact ⟨.add t₁ t₂, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp [List.length_append]) τ₁ rfl h₁
        obtain ⟨t₂, rfl⟩ := ih τ₂.length (by simp [List.length_append]; omega) τ₂ rfl h₂
        exact ⟨.inf t₁ t₂, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp [List.length_append]) τ₁ rfl h₁
        obtain ⟨t₂, rfl⟩ := ih τ₂.length (by simp [List.length_append]; omega) τ₂ rfl h₂
        exact ⟨.sup t₁ t₂, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp) τ₁ rfl h₁
        exact ⟨.neg t₁, rfl⟩
      · obtain ⟨t₁, rfl⟩ := ih τ₁.length (by simp) τ₁ rfl h₁
        exact ⟨.star t₁, rfl⟩
  exact key s.length s rfl hs

end LUStarTerm

/-- Characterization of $\ell u^*$-term strings by unique parse trees: `IsLUStarTermString s`
holds if and only if there exists a unique `t : LUStarTerm V` with `t.toString = s`. -/
theorem isLUStarTermString_iff_existsUnique_luStarTerm {V : Type*}
    (s : List (LUStarSym V)) :
    IsLUStarTermString s ↔ ∃! t : LUStarTerm V, t.toString = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨t, ht, _⟩ ↦ ht ▸ t.isLUStarTermString_toString⟩
  obtain ⟨t, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString hs
  exact ⟨t, rfl, fun t' ht' ↦ LUStarTerm.toString_injective ht'⟩

/-- Canonical bijection between inductive syntax trees `LUStarTerm V` and well-formed
$\ell u^*$-term strings `{s : List (LUStarSym V) // IsLUStarTermString s}`. -/
noncomputable def luStarTermEquivString (V : Type*) :
    LUStarTerm V ≃ {s : List (LUStarSym V) // IsLUStarTermString s} :=
  Equiv.ofBijective
    (fun t ↦ ⟨t.toString, t.isLUStarTermString_toString⟩)
    ⟨fun _ _ h ↦ LUStarTerm.toString_injective (congrArg Subtype.val h),
     fun s ↦ let ⟨t, ht⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString s.2
       ⟨t, Subtype.ext ht⟩⟩

@[simp, grind =]
theorem coe_luStarTermEquivString {V : Type*} (t : LUStarTerm V) :
    (luStarTermEquivString V t).1 = t.toString := rfl

@[simp, grind =]
theorem toString_luStarTermEquivString_symm {V : Type*}
    (s : {s : List (LUStarSym V) // IsLUStarTermString s}) :
    ((luStarTermEquivString V).symm s).toString = s.1 :=
  congrArg Subtype.val ((luStarTermEquivString V).apply_symm_apply s)

private def luStarTermTag {V : Type*} : LUStarTerm V → Fin 7
  | .var _ => 0
  | .zero => 1
  | .add _ _ => 2
  | .inf _ _ => 3
  | .sup _ _ => 4
  | .neg _ => 5
  | .star _ => 6

/-- **Unique Readability Theorem for $\ell u^*$-Terms**: every $\ell u^*$-term string `τ`
satisfies *exactly one* of the seven formation clauses T1–T7, and the witnessing variable or
immediate subterm(s) are uniquely determined. -/
theorem luStarTermString_unique_readability {V : Type*} {τ : List (LUStarSym V)}
    (hτ : IsLUStarTermString τ) :
    let P : Fin 7 → Prop
      | 0 => ∃! v : V, τ = [.var v]
      | 1 => τ = [.zero]
      | 2 => ∃! p : List (LUStarSym V) × List (LUStarSym V),
          IsLUStarTermString p.1 ∧ IsLUStarTermString p.2 ∧
            τ = [.lparen] ++ p.1 ++ [.add] ++ p.2 ++ [.rparen]
      | 3 => ∃! p : List (LUStarSym V) × List (LUStarSym V),
          IsLUStarTermString p.1 ∧ IsLUStarTermString p.2 ∧
            τ = [.lparen] ++ p.1 ++ [.inf] ++ p.2 ++ [.rparen]
      | 4 => ∃! p : List (LUStarSym V) × List (LUStarSym V),
          IsLUStarTermString p.1 ∧ IsLUStarTermString p.2 ∧
            τ = [.lparen] ++ p.1 ++ [.sup] ++ p.2 ++ [.rparen]
      | 5 => ∃! τ₁ : List (LUStarSym V), IsLUStarTermString τ₁ ∧ τ = [.neg] ++ τ₁
      | 6 => ∃! τ₁ : List (LUStarSym V), IsLUStarTermString τ₁ ∧ τ = [.star] ++ τ₁
    ∃! k : Fin 7, P k := by
  intro P
  obtain ⟨t, ht⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString hτ
  have hex : P (luStarTermTag t) := by
    subst ht
    cases t with
    | var v => exact ⟨v, rfl, fun w hw ↦ (LUStarSym.var.inj (List.cons.inj hw).1).symm⟩
    | zero => rfl
    | add t₁ t₂ =>
      refine ⟨(t₁.toString, t₂.toString),
        ⟨t₁.isLUStarTermString_toString, t₂.isLUStarTermString_toString, rfl⟩,
        fun ⟨σ₁, σ₂⟩ ⟨hσ₁, _, heq⟩ ↦ ?_⟩
      obtain ⟨_, h1, h2⟩ := luStarTermString_binary_inj (b₁ := 0) (b₂ := 0) rfl rfl
        hσ₁ t₁.isLUStarTermString_toString heq.symm
      exact Prod.ext h1 h2
    | inf t₁ t₂ =>
      refine ⟨(t₁.toString, t₂.toString),
        ⟨t₁.isLUStarTermString_toString, t₂.isLUStarTermString_toString, rfl⟩,
        fun ⟨σ₁, σ₂⟩ ⟨hσ₁, _, heq⟩ ↦ ?_⟩
      obtain ⟨_, h1, h2⟩ := luStarTermString_binary_inj (b₁ := 1) (b₂ := 1) rfl rfl
        hσ₁ t₁.isLUStarTermString_toString heq.symm
      exact Prod.ext h1 h2
    | sup t₁ t₂ =>
      refine ⟨(t₁.toString, t₂.toString),
        ⟨t₁.isLUStarTermString_toString, t₂.isLUStarTermString_toString, rfl⟩,
        fun ⟨σ₁, σ₂⟩ ⟨hσ₁, _, heq⟩ ↦ ?_⟩
      obtain ⟨_, h1, h2⟩ := luStarTermString_binary_inj (b₁ := 2) (b₂ := 2) rfl rfl
        hσ₁ t₁.isLUStarTermString_toString heq.symm
      exact Prod.ext h1 h2
    | neg t₁ =>
      exact ⟨t₁.toString, ⟨t₁.isLUStarTermString_toString, rfl⟩,
        fun σ₁ ⟨_, heq⟩ ↦ (List.cons.inj heq).2.symm⟩
    | star t₁ =>
      exact ⟨t₁.toString, ⟨t₁.isLUStarTermString_toString, rfl⟩,
        fun σ₁ ⟨_, heq⟩ ↦ (List.cons.inj heq).2.symm⟩
  refine ⟨luStarTermTag t, hex, fun j hj ↦ ?_⟩
  subst ht
  match j with
  | 0 =>
    rcases hj with ⟨v, hv, _⟩
    have hv' : LUStarTerm.var v = t := LUStarTerm.toString_injective hv.symm
    subst hv'; rfl
  | 1 =>
    have hz : LUStarTerm.zero = t := LUStarTerm.toString_injective hj.symm
    subst hz; rfl
  | 2 =>
    rcases hj with ⟨⟨σ₁, σ₂⟩, ⟨h₁, h₂, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₁
    obtain ⟨t₂, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₂
    have ha : LUStarTerm.add t₁ t₂ = t := LUStarTerm.toString_injective hσ.symm
    subst ha; rfl
  | 3 =>
    rcases hj with ⟨⟨σ₁, σ₂⟩, ⟨h₁, h₂, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₁
    obtain ⟨t₂, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₂
    have hi : LUStarTerm.inf t₁ t₂ = t := LUStarTerm.toString_injective hσ.symm
    subst hi; rfl
  | 4 =>
    rcases hj with ⟨⟨σ₁, σ₂⟩, ⟨h₁, h₂, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₁
    obtain ⟨t₂, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₂
    have hs : LUStarTerm.sup t₁ t₂ = t := LUStarTerm.toString_injective hσ.symm
    subst hs; rfl
  | 5 =>
    rcases hj with ⟨σ₁, ⟨h₁, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₁
    have hn : LUStarTerm.neg t₁ = t := LUStarTerm.toString_injective hσ.symm
    subst hn; rfl
  | 6 =>
    rcases hj with ⟨σ₁, ⟨h₁, hσ⟩, _⟩
    obtain ⟨t₁, rfl⟩ := LUStarTerm.exists_luStarTerm_of_isLUStarTermString h₁
    have hk : LUStarTerm.star t₁ = t := LUStarTerm.toString_injective hσ.symm
    subst hk; rfl

namespace LUStarTerm

/-- Evaluate an $\ell u^*$-term `t : LUStarTerm V` in a $2$-divisible $\ell u$-group `(G, u)` under
assignment `v : V → G`, interpreting `(*t)^G` as `f⁻¹(u + t^G) = halfElem hdiv (u + t^G)` where
`f : G → G` is the doubling automorphism `g ↦ g + g`. -/
noncomputable def eval {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) : LUStarTerm V → G
  | .var x => v x
  | .zero => 0
  | .add t₁ t₂ => t₁.eval u hdiv v + t₂.eval u hdiv v
  | .inf t₁ t₂ => t₁.eval u hdiv v ⊓ t₂.eval u hdiv v
  | .sup t₁ t₂ => t₁.eval u hdiv v ⊔ t₂.eval u hdiv v
  | .neg t₁ => -t₁.eval u hdiv v
  | .star t₁ => halfElem hdiv (u + t₁.eval u hdiv v)

@[simp, grind =]
theorem eval_var {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (x : V) :
    (var x).eval u hdiv v = v x := rfl

@[simp, grind =]
theorem eval_zero {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) :
    (zero : LUStarTerm V).eval u hdiv v = 0 := rfl

@[simp, grind =]
theorem eval_add {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t₁ t₂ : LUStarTerm V) :
    (add t₁ t₂).eval u hdiv v = t₁.eval u hdiv v + t₂.eval u hdiv v := rfl

@[simp, grind =]
theorem eval_inf {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t₁ t₂ : LUStarTerm V) :
    (inf t₁ t₂).eval u hdiv v = t₁.eval u hdiv v ⊓ t₂.eval u hdiv v := rfl

@[simp, grind =]
theorem eval_sup {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t₁ t₂ : LUStarTerm V) :
    (sup t₁ t₂).eval u hdiv v = t₁.eval u hdiv v ⊔ t₂.eval u hdiv v := rfl

@[simp, grind =]
theorem eval_neg {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t₁ : LUStarTerm V) :
    (neg t₁).eval u hdiv v = -t₁.eval u hdiv v := rfl

@[simp, grind =]
theorem eval_star {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t₁ : LUStarTerm V) :
    (star t₁).eval u hdiv v = halfElem hdiv (u + t₁.eval u hdiv v) := rfl

/-- When `t.eval u hdiv v ∈ Set.Icc (0 : G) u`, evaluating `.star t` agrees with the interval
operation `unitStar u hdiv`: `(*t)^G = (t^G)^*`. -/
theorem eval_star_eq_unitStar {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (t : LUStarTerm V)
    (hmem : t.eval u hdiv v ∈ Set.Icc (0 : G) u) :
    (star t).eval u hdiv v = unitStar u hdiv ⟨t.eval u hdiv v, hmem⟩ := rfl

/-- Pure-halving evaluation of an $\ell u^*$-term in a $2$-divisible $\ell$-group `G`, interpreting
`*σ` directly as `f⁻¹(σ^G) = halfElem hdiv σ^G` (without adding an implicit unit `u`), used when
the unit variable `y` is already added inside `*(y + ·)`. -/
noncomputable def evalHalf {V G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (hdiv : IsTwoDivisible G) (v : V → G) : LUStarTerm V → G
  | .var x => v x
  | .zero => 0
  | .add t₁ t₂ => t₁.evalHalf hdiv v + t₂.evalHalf hdiv v
  | .inf t₁ t₂ => t₁.evalHalf hdiv v ⊓ t₂.evalHalf hdiv v
  | .sup t₁ t₂ => t₁.evalHalf hdiv v ⊔ t₂.evalHalf hdiv v
  | .neg t₁ => -t₁.evalHalf hdiv v
  | .star t₁ => halfElem hdiv (t₁.evalHalf hdiv v)

/-- Rename variables in an `LUStarTerm` along `f : V → W`. -/
def map {V W : Type*} (f : V → W) : LUStarTerm V → LUStarTerm W
  | .var x => .var (f x)
  | .zero => .zero
  | .add t₁ t₂ => .add (t₁.map f) (t₂.map f)
  | .inf t₁ t₂ => .inf (t₁.map f) (t₂.map f)
  | .sup t₁ t₂ => .sup (t₁.map f) (t₂.map f)
  | .neg t₁ => .neg (t₁.map f)
  | .star t₁ => .star (t₁.map f)

@[simp, grind =]
theorem eval_map {V W G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (f : V → W) (v : W → G) (t : LUStarTerm V) :
    (t.map f).eval u hdiv v = t.eval u hdiv (v ∘ f) := by
  induction t with
  | var _ | zero => rfl
  | add _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | inf _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | neg _ ih => simp [map, ih]
  | star _ ih => simp [map, ih]

end LUStarTerm

/-- Evaluate a well-formed $\ell u^*$-term string `τ` (`hτ : IsLUStarTermString τ`) in a
$2$-divisible $\ell u$-group `(G, u)` under assignment `v : V → G`. -/
noncomputable def evalLUStarTermString {V G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) (hdiv : IsTwoDivisible G) (v : V → G)
    (τ : List (LUStarSym V)) (hτ : IsLUStarTermString τ) : G :=
  ((luStarTermEquivString V).symm ⟨τ, hτ⟩).eval u hdiv v

@[simp, grind =]
theorem evalLUStarTermString_toString {V G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) (hdiv : IsTwoDivisible G) (v : V → G)
    (t : LUStarTerm V) :
    evalLUStarTermString u hdiv v t.toString t.isLUStarTermString_toString =
      t.eval u hdiv v := by
  change ((luStarTermEquivString V).symm (luStarTermEquivString V t)).eval u hdiv v =
    t.eval u hdiv v
  rw [(luStarTermEquivString V).symm_apply_apply]

end LUStarTerms

/-! ### Section 4: Term Translation, Source Discrepancy Counterexample, and Semantic Bridges -/

section TermTranslation

namespace ContinuousTerm

/-- **Literal Rule-5 Translation** (`toLUStarTermLiteral`) from `ContinuousTerm V` to
`LUStarTerm (Option V)` (where `none` represents the extra unit variable $y$ and `some x`
represents $x \in V$), transcribing $\kappa\tau_i \mapsto {}^*(y + \hat{\tau}_i)$ verbatim from
line 938 of the source text. -/
def toLUStarTermLiteral {V : Type*} : ContinuousTerm V → LUStarTerm (Option V)
  | .zero => .zero
  | .var x => .var (some x)
  | .add t₁ t₂ => .inf (.var none) (.add t₁.toLUStarTermLiteral t₂.toLUStarTermLiteral)
  | .neg t₁ => .add (.var none) (.neg t₁.toLUStarTermLiteral)
  | .kappa t₁ => .star (.add (.var none) t₁.toLUStarTermLiteral)

@[simp, grind =]
theorem toLUStarTermLiteral_zero {V : Type*} :
    (zero : ContinuousTerm V).toLUStarTermLiteral = .zero := rfl

@[simp, grind =]
theorem toLUStarTermLiteral_var {V : Type*} (x : V) :
    (var x).toLUStarTermLiteral = .var (some x) := rfl

@[simp, grind =]
theorem toLUStarTermLiteral_add {V : Type*} (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).toLUStarTermLiteral =
      .inf (.var none) (.add t₁.toLUStarTermLiteral t₂.toLUStarTermLiteral) := rfl

@[simp, grind =]
theorem toLUStarTermLiteral_neg {V : Type*} (t₁ : ContinuousTerm V) :
    (neg t₁).toLUStarTermLiteral = .add (.var none) (.neg t₁.toLUStarTermLiteral) := rfl

@[simp, grind =]
theorem toLUStarTermLiteral_kappa {V : Type*} (t₁ : ContinuousTerm V) :
    (kappa t₁).toLUStarTermLiteral = .star (.add (.var none) t₁.toLUStarTermLiteral) := rfl

/-- **Repaired Term Translation** $\tau \mapsto \hat{\tau}$ from `ContinuousTerm V` to
`LUStarTerm (Option V)` (where `none` is the extra unit variable $y$ and `some x` is $x \in V$):
- $\bar{0} \mapsto 0$,
- $x \mapsto x$,
- $(\tau_1 \oplus \tau_2) \mapsto (y \wedge (\hat{\tau}_1 + \hat{\tau}_2))$,
- $\neg\tau_1 \mapsto (y + -\hat{\tau}_1)$,
- $\kappa\tau_1 \mapsto {}^*\hat{\tau}_1$ (since $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$ already
  incorporates $u + \cdot$). -/
def toLUStarTerm {V : Type*} : ContinuousTerm V → LUStarTerm (Option V)
  | .zero => .zero
  | .var x => .var (some x)
  | .add t₁ t₂ => .inf (.var none) (.add t₁.toLUStarTerm t₂.toLUStarTerm)
  | .neg t₁ => .add (.var none) (.neg t₁.toLUStarTerm)
  | .kappa t₁ => .star t₁.toLUStarTerm

@[simp, grind =]
theorem toLUStarTerm_zero {V : Type*} :
    (zero : ContinuousTerm V).toLUStarTerm = .zero := rfl

@[simp, grind =]
theorem toLUStarTerm_var {V : Type*} (x : V) :
    (var x).toLUStarTerm = .var (some x) := rfl

@[simp, grind =]
theorem toLUStarTerm_add {V : Type*} (t₁ t₂ : ContinuousTerm V) :
    (add t₁ t₂).toLUStarTerm = .inf (.var none) (.add t₁.toLUStarTerm t₂.toLUStarTerm) := rfl

@[simp, grind =]
theorem toLUStarTerm_neg {V : Type*} (t₁ : ContinuousTerm V) :
    (neg t₁).toLUStarTerm = .add (.var none) (.neg t₁.toLUStarTerm) := rfl

@[simp, grind =]
theorem toLUStarTerm_kappa {V : Type*} (t₁ : ContinuousTerm V) :
    (kappa t₁).toLUStarTerm = .star t₁.toLUStarTerm := rfl

/-- Finite-variable translation from `ContinuousTerm (Fin n)` ($S_n = \{\dots, x_1, \dots, x_n\}$)
to `LUStarTerm (Fin (n + 1))` ($T_{n+1} = \{\dots, x_1, \dots, x_n, y\}$), mapping `i : Fin n` to
`i.castSucc` and the extra unit variable $y$ to `Fin.last n`. -/
def toLUStarTermFin {n : ℕ} (τ : ContinuousTerm (Fin n)) : LUStarTerm (Fin (n + 1)) :=
  τ.toLUStarTerm.map (fun o ↦ o.elim (Fin.last n) Fin.castSucc)

end ContinuousTerm

/-- String-level translation from well-formed continuous term strings on `V` to well-formed
$\ell u^*$-term strings on `Option V`, well-defined by `continuousTermEquivString` and
`luStarTermEquivString`. -/
noncomputable def translateContinuousTermString {V : Type*}
    (s : {s : List (ContinuousSym V) // IsContinuousTermString s}) :
    {s' : List (LUStarSym (Option V)) // IsLUStarTermString s'} :=
  luStarTermEquivString (Option V) (((continuousTermEquivString V).symm s).toLUStarTerm)

@[simp, grind =]
theorem coe_translateContinuousTermString_toString {V : Type*} (t : ContinuousTerm V) :
    (translateContinuousTermString ⟨t.toString, t.isContinuousTermString_toString⟩).1 =
      t.toLUStarTerm.toString := by
  change (luStarTermEquivString (Option V)
    (((continuousTermEquivString V).symm (continuousTermEquivString V t)).toLUStarTerm)).1 = _
  rw [(continuousTermEquivString V).symm_apply_apply, coe_luStarTermEquivString]

/-! ### Counterexamples to Literal Rule 5 under $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$ -/

/-- **Counterexample to Literal Rule 5 for $\Gamma(\mathbb{R}, 1, *)$**: on the canonical
$2$-divisible $\ell u$-group $(G, u) = (\mathbb{R}, 1)$ with $\Gamma(\mathbb{R}, 1, *) = [0, 1]$
and $\tau = \kappa\bar{0}$ over $S_1$, evaluating $\tau$ in $\Gamma(\mathbb{R}, 1, *)$ gives
$1/2$, whereas evaluating the literal Rule-5 translation `τ.toLUStarTermLiteral` (`*(y + 0)`) at
$y = 1$ under $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$ gives $1 \neq 1/2$. -/
theorem not_prop53_literal_translation_unitInterval (g : Fin 1 → Set.Icc (0 : ℝ) 1) :
    let τ : ContinuousTerm (Fin 1) := .kappa .zero
    (@ContinuousTerm.eval (Fin 1) (Set.Icc (0 : ℝ) 1)
        (gammaContinuousAlgebra (1 : ℝ) isTwoDivisible_real) g τ).1 = 1 / 2 ∧
    τ.toLUStarTermLiteral.eval (1 : ℝ) isTwoDivisible_real
        (fun o ↦ Option.elim o (1 : ℝ) (fun x ↦ (g x).1)) = 1 ∧
    (@ContinuousTerm.eval (Fin 1) (Set.Icc (0 : ℝ) 1)
        (gammaContinuousAlgebra (1 : ℝ) isTwoDivisible_real) g τ).1 ≠
      τ.toLUStarTermLiteral.eval (1 : ℝ) isTwoDivisible_real
        (fun o ↦ Option.elim o (1 : ℝ) (fun x ↦ (g x).1)) := by
  intro τ
  have heval_gamma :
      (@ContinuousTerm.eval (Fin 1) (Set.Icc (0 : ℝ) 1)
        (gammaContinuousAlgebra (1 : ℝ) isTwoDivisible_real) g τ).1 = 1 / 2 := by
    rw [gammaContinuousAlgebra_real_eq_unitInterval]
    simp [τ, coe_mvZero_icc]
  have heval_lit :
      τ.toLUStarTermLiteral.eval (1 : ℝ) isTwoDivisible_real
        (fun o ↦ Option.elim o (1 : ℝ) (fun x ↦ (g x).1)) = 1 := by
    simp only [τ, ContinuousTerm.toLUStarTermLiteral_kappa,
      ContinuousTerm.toLUStarTermLiteral_zero, LUStarTerm.eval_star, LUStarTerm.eval_add,
      LUStarTerm.eval_var, LUStarTerm.eval_zero, Option.elim_none, add_zero]
    exact halfElem_double isTwoDivisible_real (1 : ℝ)
  exact ⟨heval_gamma, heval_lit, by rw [heval_gamma, heval_lit]; norm_num⟩

/-- **Counterexample to Literal Rule 5 for the Chang Group $G_{[0, 1]}$**: in the continuous
algebra $A = [0, 1]$, for $\tau = \kappa\bar{0}$ over $S_1$, the literal Rule-5 translation
`τ.toLUStarTermLiteral` evaluated in $G_A$ at $y = [\bar{1}]$ yields $[\bar{1}]$, which is
strictly unequal to $[\tau^A(a)] = [1/2]$. -/
theorem not_prop52_literal_translation_unitInterval (a : Fin 1 → Set.Icc (0 : ℝ) 1) :
    let A := Set.Icc (0 : ℝ) 1
    let τ : ContinuousTerm (Fin 1) := .kappa .zero
    (changGroupEmbed A (τ.eval a)).1 ≠
      τ.toLUStarTermLiteral.eval (changGroupUnit A) (isTwoDivisible_changGroup A)
        (fun o ↦ Option.elim o (changGroupUnit A) (fun x ↦ (changGroupEmbed A (a x)).1)) := by
  intro A τ h
  have hlit :
      τ.toLUStarTermLiteral.eval (changGroupUnit A) (isTwoDivisible_changGroup A)
        (fun o ↦ Option.elim o (changGroupUnit A) (fun x ↦ (changGroupEmbed A (a x)).1)) =
      (changGroupEmbed A MVAlgebra.mvOne).1 := by
    simp only [τ, ContinuousTerm.toLUStarTermLiteral_kappa,
      ContinuousTerm.toLUStarTermLiteral_zero, LUStarTerm.eval_star, LUStarTerm.eval_add,
      LUStarTerm.eval_var, LUStarTerm.eval_zero, Option.elim_none, add_zero,
      halfElem_double, val_changGroupEmbed_mvOne]
  have heq : τ.eval a = (MVAlgebra.mvOne : A) :=
    val_changGroupEmbed_injective A (h.trans hlit)
  have hval := congrArg Subtype.val heq
  simp [τ, A, coe_mvZero_icc, coe_mvOne_icc] at hval

/-- Equivalence of the two consistent conventions: evaluating the repaired translation
`τ.toLUStarTerm` under $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$ at $y = u$ produces the exact same
element of $G$ as evaluating the literal translation `τ.toLUStarTermLiteral` under pure halving
`LUStarTerm.evalHalf` at $y = u$. -/
theorem eval_toLUStarTerm_eq_evalHalf_literal {V G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (u : G) (hdiv : IsTwoDivisible G) (v : V → G) (τ : ContinuousTerm V) :
    τ.toLUStarTerm.eval u hdiv (fun o ↦ Option.elim o u v) =
      τ.toLUStarTermLiteral.evalHalf hdiv (fun o ↦ Option.elim o u v) := by
  induction τ with
  | zero | var _ => rfl
  | add _ _ ih₁ ih₂ => simp [LUStarTerm.evalHalf, ih₁, ih₂]
  | neg _ ih => simp [LUStarTerm.evalHalf, ih]
  | kappa _ ih => simp [LUStarTerm.evalHalf, ih]

/-! ### Repaired Semantic Bridge Propositions for Chang Groups and $\Gamma(G, u, *)$ -/

/-- **Chang Group Term Evaluation Bridge**: for any continuous algebra `A`, continuous term
`τ : ContinuousTerm V`, and assignment `a : V → A`,
`[τ^A(a)] = τ̂^{G_A}([a], [1̄])` in the Chang group `ChangGroup A`. -/
theorem val_changGroupEmbed_eval_eq_toLUStarTerm_eval {V A : Type*} [ContinuousAlgebra A]
    (a : V → A) (τ : ContinuousTerm V) :
    (changGroupEmbed A (τ.eval a)).1 =
      τ.toLUStarTerm.eval (changGroupUnit A) (isTwoDivisible_changGroup A)
        (fun o ↦ Option.elim o (changGroupUnit A) (fun x ↦ (changGroupEmbed A (a x)).1)) := by
  induction τ with
  | zero => exact val_changGroupEmbed_mvZero A
  | var x => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [ContinuousTerm.eval_add, val_changGroupEmbed_mvAdd, ContinuousTerm.toLUStarTerm_add,
      LUStarTerm.eval_inf, LUStarTerm.eval_var, LUStarTerm.eval_add, Option.elim_none,
      ih₁, ih₂, inf_comm]
  | neg t₁ ih =>
    rw [ContinuousTerm.eval_neg, val_changGroupEmbed_mvNeg, ContinuousTerm.toLUStarTerm_neg,
      LUStarTerm.eval_add, LUStarTerm.eval_var, LUStarTerm.eval_neg, Option.elim_none,
      ih, sub_eq_add_neg]
  | kappa t₁ ih =>
    rw [ContinuousTerm.eval_kappa, val_changGroupEmbed_kappa_eq_halfElem,
      ContinuousTerm.toLUStarTerm_kappa, LUStarTerm.eval_star, ih]

/-- Finite-tuple form of the **Chang Group Term Evaluation Bridge** on $S_n \to T_{n+1}$: for
`τ : ContinuousTerm (Fin n)` and `a : Fin n → A`,
`[τ^A(a_1, …, a_n)] = τ̂^{G_A}([a_1], …, [a_n], [1̄])`. -/
theorem val_changGroupEmbed_eval_eq_toLUStarTermFin_eval {n : ℕ} {A : Type*} [ContinuousAlgebra A]
    (a : Fin n → A) (τ : ContinuousTerm (Fin n)) :
    (changGroupEmbed A (τ.eval a)).1 =
      τ.toLUStarTermFin.eval (changGroupUnit A) (isTwoDivisible_changGroup A)
        (Fin.snoc (fun i ↦ (changGroupEmbed A (a i)).1) (changGroupUnit A)) := by
  rw [val_changGroupEmbed_eval_eq_toLUStarTerm_eval, ContinuousTerm.toLUStarTermFin,
    LUStarTerm.eval_map]
  congr 1
  ext o
  cases o with
  | none => simp [Fin.snoc]
  | some i => simp [Fin.snoc]

/-- **$\Gamma(G, u, *)$ Term Evaluation Bridge**: for any $2$-divisible $\ell u$-group `(G, u)`
with `0 ≤ u`, continuous term `τ : ContinuousTerm V`, and assignment `g : V → Set.Icc (0 : G) u`,
`(τ^{[0, u]}(g)).1 = τ̂^G(g, u)` in `G`. -/
theorem val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval {V G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)]
    (hdiv : IsTwoDivisible G) (g : V → Set.Icc (0 : G) u) (τ : ContinuousTerm V) :
    (@ContinuousTerm.eval V (Set.Icc (0 : G) u) (gammaContinuousAlgebra u hdiv) g τ).1 =
      τ.toLUStarTerm.eval u hdiv (fun o ↦ Option.elim o u (fun x ↦ (g x).1)) := by
  let _ : ContinuousAlgebra (Set.Icc (0 : G) u) := gammaContinuousAlgebra u hdiv
  induction τ with
  | zero => exact coe_mvZero_icc
  | var x => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    change (MVAlgebra.mvAdd (t₁.eval g) (t₂.eval g)).1 = _
    rw [coe_mvAdd_icc, ContinuousTerm.toLUStarTerm_add, LUStarTerm.eval_inf, LUStarTerm.eval_var,
      LUStarTerm.eval_add, Option.elim_none, ih₁, ih₂, inf_comm]
  | neg t₁ ih =>
    change (MVAlgebra.mvNeg (t₁.eval g)).1 = _
    rw [coe_mvNeg_icc, ContinuousTerm.toLUStarTerm_neg, LUStarTerm.eval_add, LUStarTerm.eval_var,
      LUStarTerm.eval_neg, Option.elim_none, ih, sub_eq_add_neg]
  | kappa t₁ ih =>
    change (@ContinuousAlgebra.kappa (Set.Icc (0 : G) u) (gammaContinuousAlgebra u hdiv)
      (t₁.eval g)).1 = _
    rw [val_kappa_gammaContinuousAlgebra_eq_halfElem, ContinuousTerm.toLUStarTerm_kappa,
      LUStarTerm.eval_star, ih]

/-- Finite-tuple form of the **$\Gamma(G, u, *)$ Term Evaluation Bridge** on $S_n \to T_{n+1}$: for
`τ : ContinuousTerm (Fin n)` and `g : Fin n → Set.Icc (0 : G) u`,
`(τ^{[0, u]}(g_1, …, g_n)).1 = τ̂^G(g_1, …, g_n, u)`. -/
theorem val_gammaContinuousAlgebra_eval_eq_toLUStarTermFin_eval {n : ℕ} {G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)]
    (hdiv : IsTwoDivisible G) (g : Fin n → Set.Icc (0 : G) u) (τ : ContinuousTerm (Fin n)) :
    (@ContinuousTerm.eval (Fin n) (Set.Icc (0 : G) u) (gammaContinuousAlgebra u hdiv) g τ).1 =
      τ.toLUStarTermFin.eval u hdiv (Fin.snoc (fun i ↦ (g i).1) u) := by
  rw [val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval, ContinuousTerm.toLUStarTermFin,
    LUStarTerm.eval_map]
  congr 1
  ext o
  cases o with
  | none => simp [Fin.snoc]
  | some i => simp [Fin.snoc]

/-- String-level **Chang Group Term Evaluation Bridge**: for any continuous term string `s`,
`[s^A(a)] = (translateContinuousTermString s)^G_A([a], [1̄])`. -/
theorem val_changGroupEmbed_evalString_eq_translate {V A : Type*} [ContinuousAlgebra A]
    (a : V → A) (s : {s : List (ContinuousSym V) // IsContinuousTermString s}) :
    (changGroupEmbed A (evalContinuousTermString a s.1 s.2)).1 =
      evalLUStarTermString (changGroupUnit A) (isTwoDivisible_changGroup A)
        (fun o ↦ Option.elim o (changGroupUnit A) (fun x ↦ (changGroupEmbed A (a x)).1))
        (translateContinuousTermString s).1 (translateContinuousTermString s).2 := by
  have heq := val_changGroupEmbed_eval_eq_toLUStarTerm_eval a ((continuousTermEquivString V).symm s)
  change (changGroupEmbed A (evalContinuousTermString a s.1 s.2)).1 =
    ((luStarTermEquivString (Option V)).symm
      (luStarTermEquivString (Option V) (((continuousTermEquivString V).symm s).toLUStarTerm))).eval
      (changGroupUnit A) (isTwoDivisible_changGroup A) _
  rw [(luStarTermEquivString (Option V)).symm_apply_apply]
  exact heq

/-- String-level **$\Gamma(G, u, *)$ Term Evaluation Bridge**: for any continuous term string `s`,
`s^{[0, u]}(g) = (translateContinuousTermString s)^G(g, u)`. -/
theorem val_gammaContinuousAlgebra_evalString_eq_translate {V G : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)]
    (hdiv : IsTwoDivisible G) (g : V → Set.Icc (0 : G) u)
    (s : {s : List (ContinuousSym V) // IsContinuousTermString s}) :
    (@evalContinuousTermString V (Set.Icc (0 : G) u) (gammaContinuousAlgebra u hdiv) g s.1 s.2).1 =
      evalLUStarTermString u hdiv (fun o ↦ Option.elim o u (fun x ↦ (g x).1))
        (translateContinuousTermString s).1 (translateContinuousTermString s).2 := by
  have heq := val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval u hdiv g
    ((continuousTermEquivString V).symm s)
  change (@evalContinuousTermString V (Set.Icc (0 : G) u) (gammaContinuousAlgebra u hdiv)
    g s.1 s.2).1 =
    ((luStarTermEquivString (Option V)).symm
      (luStarTermEquivString (Option V) (((continuousTermEquivString V).symm s).toLUStarTerm))).eval
      u hdiv _
  rw [(luStarTermEquivString (Option V)).symm_apply_apply]
  exact heq

end TermTranslation

end Papers.arxiv_2501_13114
