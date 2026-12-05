module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, Hrafn Valtýr Oddsson,
   "Proof-Theoretic Functional Completeness for the Connexive Logic C", arXiv:2507.06854 (v1),
   https://arxiv.org/abs/2507.06854v1, DOI: https://doi.org/10.1007/s11225-025-10200-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06854.ConnexiveLogic

/-!
# Higher-Order $R$-Expressions, Rule Schemata, and Kutschera Languages

Inductive syntax and structural theory of bilateral higher-order $R$-expressions, single-hole
$R$-expression and formula contexts, generalized von Kutschera introduction rule schemata with
Cartesian-product De Morgan dual refutation choices, and arbitrary propositional languages extending
the connexive base $\{{\sim}, \wedge, \vee, \rightarrow\}$.

## Main declarations

- `Polarity`: assertion (`pos`) versus direct refutation (`neg`) polarity with involutive `flip`.
- `RExpr`: $R$-expressions over formula carrier `F`, preventing consecutive double refutations
  syntactically while supporting involutive meta-refutation `RExpr.refute`, $R$-degree
  `RExpr.rDegree`, sequent predicate `RExpr.IsSequent`, $R$-subformula relation
  `RExpr.IsRSubformula`, and formula-component predicate `RExpr.IsFormulaComponent`.
- `RExprCtx`: single-hole $R$-expression contexts with `plug`, positivity predicate
  `IsPositiveAt`, and exact equivalence with `RExpr.IsRSubformula`.
- `ConnectiveSchema`, `branchChoices`: generalized $n$-ary introduction rule schemata and their
  Cartesian-product De Morgan dual refutation premise selections.
- `KutscheraLanguage`, `Formula`, `FormulaCtx`, `RExprFormulaCtx`: arbitrary propositional
  languages whose $n$-ary connectives are governed by Kutschera rule schemata, together with
  single-hole formula and $R$-expression contexts.
- `HasConnexiveBase`, `BaseConn`, `baseLanguage`, `WithBase`: languages equipped with the four
  connectives $\{{\sim}, \wedge, \vee, \rightarrow\}$ of $\mathtt{C}$ and arbitrary connective
  extensions.

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`:
  - Section 3: inductive $R$-expressions (`RExpr`), $R$-degree (`RExpr.rDegree`), sequents
    (`RExpr.IsSequent`), $R$-subformulas (`RExpr.IsRSubformula`), and formula components
    (`RExpr.IsFormulaComponent`).
  - Section 5: generalized connective schemata (I)–(IV) (`ConnectiveSchema`, `branchChoices`)
    and operator schemata for $\{{\sim}, \wedge, \vee, \rightarrow\}$ (`HasConnexiveBase`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u v w

/-! ### Polarity and $R$-Expressions -/

/-- Polarity of an $R$-expression: positive assertion (`pos`) or direct refutation (`neg`). -/
inductive Polarity : Type
  /-- Positive (unnegated) expression. -/
  | pos : Polarity
  /-- Direct refutation (`-S`). -/
  | neg : Polarity
  deriving DecidableEq, Repr

namespace Polarity

/-- Flips assertion polarity to refutation polarity and vice versa. -/
@[expose] def flip : Polarity → Polarity
  | pos => neg
  | neg => pos

/-- Evaluation of `Polarity.flip` on `pos`. -/
@[simp] theorem flip_pos : pos.flip = neg := rfl

/-- Evaluation of `Polarity.flip` on `neg`. -/
@[simp] theorem flip_neg : neg.flip = pos := rfl

/-- Double polarity flip is the identity. -/
@[simp, grind =] theorem flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Injectivity of `Polarity.flip`. -/
@[simp, grind =] theorem flip_inj {p q : Polarity} : p.flip = q.flip ↔ p = q := by
  cases p <;> cases q <;> decide

end Polarity

/-- Higher-order $R$-expressions over formula carrier `F`, encoding the grammar where every
formula and sequent has a single outer polarity (avoiding consecutive `--S`). -/
inductive RExpr (F : Type u) : Type u
  /-- Formula $A$ (`pos`) or direct formula refutation $-A$ (`neg`). -/
  | form (pol : Polarity) (A : F) : RExpr F
  /-- Higher-order sequent $(\Delta \Rightarrow T)$ (`pos`) or its refutation
  $-(\Delta \Rightarrow T)$ (`neg`). -/
  | seq (pol : Polarity) (ante : List (RExpr F)) (succ : RExpr F) : RExpr F

namespace RExpr

section Basic

variable {F : Type u} {G : Type v} {H : Type w}

/-- Embeds a formula $A$ as a positive $R$-expression of $R$-degree $0$. -/
@[expose, simp] def ofFormula (A : F) : RExpr F := .form .pos A

/-- Forms a positive $R$-expression $(\Delta \Rightarrow T)$. -/
@[expose, simp] def ofSeq (ante : List (RExpr F)) (succ : RExpr F) : RExpr F :=
  .seq .pos ante succ

/-- Involutive meta-refutation `-S` satisfying the convention `--S = S`. -/
@[expose] def refute : RExpr F → RExpr F
  | form p A => form p.flip A
  | seq p ante succ => seq p.flip ante succ

/-- Evaluation of `RExpr.refute` on `form`. -/
@[simp, grind =] theorem refute_form (p : Polarity) (A : F) :
    (form p A).refute = form p.flip A := rfl

/-- Evaluation of `RExpr.refute` on `seq`. -/
@[simp, grind =] theorem refute_seq (p : Polarity) (ante : List (RExpr F)) (succ : RExpr F) :
    (seq p ante succ).refute = seq p.flip ante succ := rfl

/-- Double meta-refutation `--S` equals `S`. -/
@[simp, grind =] theorem refute_refute (S : RExpr F) : S.refute.refute = S := by
  cases S with
  | form p _ => cases p <;> rfl
  | seq p _ _ => cases p <;> rfl

/-- Injectivity of `RExpr.refute`. -/
@[simp, grind =] theorem refute_inj {S T : RExpr F} : S.refute = T.refute ↔ S = T := by
  constructor
  · intro h
    simpa using congrArg refute h
  · exact congrArg refute

/-- Outer polarity of an $R$-expression. -/
@[expose] def polarity : RExpr F → Polarity
  | form p _ => p
  | seq p _ _ => p

/-- Evaluation of `RExpr.polarity` on `form`. -/
@[simp, grind =] theorem polarity_form (p : Polarity) (A : F) : (form p A).polarity = p := rfl

/-- Evaluation of `RExpr.polarity` on `seq`. -/
@[simp, grind =] theorem polarity_seq (p : Polarity) (ante : List (RExpr F)) (succ : RExpr F) :
    (seq p ante succ).polarity = p := rfl

/-- Polarity of `S.refute` is `S.polarity.flip`. -/
@[simp, grind =] theorem polarity_refute (S : RExpr F) :
    S.refute.polarity = S.polarity.flip := by
  cases S <;> rfl

mutual
  /-- Inductive $R$-degree of an $R$-expression (`0` for formulas and negated formulas,
  `max(Δ, T) + 1` for `Δ ⇒ T` and `-(Δ ⇒ T)`). -/
  @[expose] def rDegree : RExpr F → ℕ
    | form _ _ => 0
    | seq _ ante succ => max (rDegreeList ante) succ.rDegree + 1

  /-- Maximum $R$-degree across a list of $R$-expressions. -/
  @[expose] def rDegreeList : List (RExpr F) → ℕ
    | [] => 0
    | s :: rest => max s.rDegree (rDegreeList rest)
end

/-- $R$-degree of a formula or negated formula is `0`. -/
@[simp, grind =] theorem rDegree_form (p : Polarity) (A : F) : (form p A).rDegree = 0 := rfl

/-- $R$-degree of a sequent $R$-expression. -/
@[simp, grind =] theorem rDegree_seq (p : Polarity) (ante : List (RExpr F)) (succ : RExpr F) :
    (seq p ante succ).rDegree = max (rDegreeList ante) succ.rDegree + 1 := rfl

/-- $R$-degree of an empty list is `0`. -/
@[simp, grind =] theorem rDegreeList_nil : rDegreeList ([] : List (RExpr F)) = 0 := rfl

/-- $R$-degree of a non-empty list. -/
@[simp, grind =] theorem rDegreeList_cons (s : RExpr F) (rest : List (RExpr F)) :
    rDegreeList (s :: rest) = max s.rDegree (rDegreeList rest) := rfl

/-- Meta-refutation preserves $R$-degree. -/
@[simp, grind =] theorem rDegree_refute (S : RExpr F) : S.refute.rDegree = S.rDegree := by
  cases S <;> rfl

/-- Every element in `Δ` has $R$-degree at most `rDegreeList Δ`. -/
theorem rDegree_le_rDegreeList {S : RExpr F} {Δ : List (RExpr F)} (h : S ∈ Δ) :
    S.rDegree ≤ rDegreeList Δ := by
  induction Δ with
  | nil => nomatch h
  | cons U rest ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_max_left _ _
      · exact (ih h').trans (le_max_right _ _)

/-- An $R$-expression is a sequent iff its $R$-degree equals $1$. -/
@[expose] def IsSequent (S : RExpr F) : Prop := S.rDegree = 1

/-- Definitional expansion of `RExpr.IsSequent`. -/
lemma isSequent_def (S : RExpr F) : S.IsSequent = (S.rDegree = 1) := rfl

/-- Characterization of sequents as degree-1 $R$-expressions whose immediate parts have degree
`0`. -/
theorem isSequent_iff (S : RExpr F) :
    S.IsSequent ↔
      ∃ pol ante succ,
        S = seq pol ante succ ∧ (∀ U ∈ ante, U.rDegree = 0) ∧ succ.rDegree = 0 := by
  cases S with
  | form p A => simp [IsSequent]
  | seq p ante succ =>
      simp only [IsSequent, rDegree_seq]
      constructor
      · intro h
        have hMax : max (rDegreeList ante) succ.rDegree = 0 := by omega
        rcases Nat.max_eq_zero_iff.mp hMax with ⟨hAnte, hSucc⟩
        exact ⟨p, ante, succ, rfl,
          fun U hU ↦ Nat.eq_zero_of_le_zero (hAnte ▸ rDegree_le_rDegreeList hU), hSucc⟩
      · rintro ⟨pol, ante', succ', hEq, hAnte, hSucc⟩
        rcases seq.inj hEq with ⟨rfl, rfl, rfl⟩
        have hList : rDegreeList ante = 0 := by
          induction ante with
          | nil => rfl
          | cons U rest ih =>
              simp [hAnte U List.mem_cons_self,
                ih (fun V hV ↦ hAnte V (List.mem_cons_of_mem U hV))]
        rw [hList, hSucc]
        rfl

/-- Reflexive-transitive $R$-subformula relation on `RExpr F`. -/
inductive IsRSubformula : RExpr F → RExpr F → Prop
  /-- Every $R$-expression is an $R$-subformula of itself. -/
  | refl (S : RExpr F) : IsRSubformula S S
  /-- All $R$-subformulas of $A$ are $R$-subformulas of $-A$. -/
  | negForm {X : RExpr F} {A : F} :
      IsRSubformula X (.form .pos A) → IsRSubformula X (.form .neg A)
  /-- All $R$-subformulas of $(\Delta \Rightarrow T)$ are $R$-subformulas of
  $-(\Delta \Rightarrow T)$. -/
  | negSeq {X : RExpr F} {ante : List (RExpr F)} {succ : RExpr F} :
      IsRSubformula X (.seq .pos ante succ) → IsRSubformula X (.seq .neg ante succ)
  /-- All $R$-subformulas of any antecedent member $U \in \Delta$ are $R$-subformulas of
  $(\Delta \Rightarrow T)$. -/
  | seqAnte {X U : RExpr F} {ante : List (RExpr F)} {succ : RExpr F} :
      U ∈ ante → IsRSubformula X U → IsRSubformula X (.seq .pos ante succ)
  /-- All $R$-subformulas of the succedent $T$ are $R$-subformulas of $(\Delta \Rightarrow T)$. -/
  | seqSucc {X : RExpr F} {ante : List (RExpr F)} {succ : RExpr F} :
      IsRSubformula X succ → IsRSubformula X (.seq .pos ante succ)

/-- Transitivity of `RExpr.IsRSubformula`. -/
theorem IsRSubformula.trans {X Y Z : RExpr F}
    (h1 : IsRSubformula X Y) (h2 : IsRSubformula Y Z) : IsRSubformula X Z := by
  induction h2 with
  | refl => exact h1
  | negForm _ ih => exact .negForm ih
  | negSeq _ ih => exact .negSeq ih
  | seqAnte hU _ ih => exact .seqAnte hU ih
  | seqSucc _ ih => exact .seqSucc ih

/-- Monotonicity of $R$-degree under `RExpr.IsRSubformula`. -/
theorem IsRSubformula.rDegree_le {X Y : RExpr F} (h : IsRSubformula X Y) :
    X.rDegree ≤ Y.rDegree := by
  induction h with
  | refl => exact le_rfl
  | negForm _ ih => exact ih
  | negSeq _ ih => exact ih
  | seqAnte hU _ ih =>
      exact ih.trans ((rDegree_le_rDegreeList hU).trans
        ((le_max_left _ _).trans (Nat.le_succ _)))
  | seqSucc _ ih =>
      exact ih.trans ((le_max_right _ _).trans (Nat.le_succ _))

/-- Formula component predicate: $A$ is a formula component of $S$ when a degree-0
$R$-subformula of $S$ carries $A$. -/
@[expose] def IsFormulaComponent (A : F) (S : RExpr F) : Prop :=
  ∃ pol, IsRSubformula (.form pol A) S

/-- Definitional expansion of `RExpr.IsFormulaComponent`. -/
lemma isFormulaComponent_def (A : F) (S : RExpr F) :
    IsFormulaComponent A S = (∃ pol, IsRSubformula (.form pol A) S) := rfl

/-- Characterization of formula components as degree-0 $R$-subformulas of $S$. -/
theorem isFormulaComponent_iff (A : F) (S : RExpr F) :
    IsFormulaComponent A S ↔
      ∃ X : RExpr F, IsRSubformula X S ∧ X.rDegree = 0 ∧ (X = .form .pos A ∨ X = .form .neg A) := by
  constructor
  · rintro ⟨pol, hSub⟩
    cases pol with
    | pos => exact ⟨.form .pos A, hSub, rfl, Or.inl rfl⟩
    | neg => exact ⟨.form .neg A, hSub, rfl, Or.inr rfl⟩
  · rintro ⟨X, hSub, _, hEq | hEq⟩
    · exact ⟨.pos, hEq ▸ hSub⟩
    · exact ⟨.neg, hEq ▸ hSub⟩

mutual
  /-- Functorial action of a formula map `f : F → G` on `RExpr F`. -/
  @[expose] def map (f : F → G) : RExpr F → RExpr G
    | form p A => form p (f A)
    | seq p ante succ => seq p (mapList f ante) (succ.map f)

  /-- Elementwise `RExpr.map` on a list of $R$-expressions. -/
  @[expose] def mapList (f : F → G) : List (RExpr F) → List (RExpr G)
    | [] => []
    | u :: us => u.map f :: mapList f us
end

/-- Equivalence between `RExpr.mapList` and `List.map RExpr.map`. -/
@[simp, grind =] theorem mapList_eq_map (f : F → G) (xs : List (RExpr F)) :
    mapList f xs = xs.map (map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapList, ih]

/-- Evaluation of `RExpr.map` on `form`. -/
@[simp, grind =] theorem map_form (f : F → G) (p : Polarity) (A : F) :
    (form p A).map f = form p (f A) := rfl

/-- Evaluation of `RExpr.map` on `seq`. -/
@[simp, grind =] theorem map_seq (f : F → G) (p : Polarity) (ante : List (RExpr F))
    (succ : RExpr F) :
    (seq p ante succ).map f = seq p (ante.map (map f)) (succ.map f) := by
  rw [map, mapList_eq_map]

/-- `RExpr.map` commutes with `RExpr.refute`. -/
@[simp, grind =] theorem map_refute (f : F → G) (S : RExpr F) :
    S.refute.map f = (S.map f).refute := by
  cases S <;> rfl

/-- `RExpr.map` commutes with `RExpr.ofFormula`. -/
@[simp, grind =] theorem map_ofFormula (f : F → G) (A : F) :
    (ofFormula A).map f = ofFormula (f A) := rfl

mutual
  private theorem map_id_aux (S : RExpr F) : S.map id = S :=
    match S with
    | form _ _ => rfl
    | seq p ante succ => by rw [map, mapList_id_aux ante, map_id_aux succ]

  private theorem mapList_id_aux (xs : List (RExpr F)) : mapList id xs = xs :=
    match xs with
    | [] => rfl
    | u :: us => by rw [mapList, map_id_aux u, mapList_id_aux us]
end

/-- Identity law for `RExpr.map`. -/
@[simp, grind =] theorem map_id (S : RExpr F) : S.map id = S :=
  map_id_aux S

mutual
  private theorem map_comp_aux (g : G → H) (f : F → G) (S : RExpr F) :
      (S.map f).map g = S.map (g ∘ f) :=
    match S with
    | form _ _ => rfl
    | seq p ante succ => by rw [map, map, map, mapList_comp_aux g f ante, map_comp_aux g f succ]

  private theorem mapList_comp_aux (g : G → H) (f : F → G) (xs : List (RExpr F)) :
      mapList g (mapList f xs) = mapList (g ∘ f) xs :=
    match xs with
    | [] => rfl
    | u :: us => by rw [mapList, mapList, mapList, map_comp_aux g f u, mapList_comp_aux g f us]
end

/-- Composition law for `RExpr.map`. -/
@[simp, grind =] theorem map_comp (g : G → H) (f : F → G) (S : RExpr F) :
    (S.map f).map g = S.map (g ∘ f) :=
  map_comp_aux g f S

/-- Every formula component of `S.map f` lies in the range of `f`. -/
theorem isFormulaComponent_map {f : F → G} {S : RExpr F} {B : G}
    (h : IsFormulaComponent B (S.map f)) : ∃ A : F, f A = B ∧ IsFormulaComponent A S := by
  rcases h with ⟨p, hS⟩
  cases hSeq : S with
  | form p₀ A₀ =>
      rw [hSeq] at hS
      cases p₀ with
      | pos =>
          cases hS with
          | refl => exact ⟨A₀, rfl, ⟨.pos, .refl _⟩⟩
      | neg =>
          cases hS with
          | refl => exact ⟨A₀, rfl, ⟨.neg, .refl _⟩⟩
          | negForm h' =>
              cases h' with
              | refl => exact ⟨A₀, rfl, ⟨.pos, .negForm (.refl _)⟩⟩
  | seq p₀ ante succ =>
      rw [hSeq, map_seq] at hS
      cases p₀ with
      | pos =>
          cases hS with
          | seqAnte hU hX =>
              rcases List.mem_map.mp hU with ⟨V, hV, rfl⟩
              obtain ⟨A, rfl, ⟨q, hq⟩⟩ := isFormulaComponent_map ⟨p, hX⟩
              exact ⟨A, rfl, ⟨q, .seqAnte hV hq⟩⟩
          | seqSucc hX =>
              obtain ⟨A, rfl, ⟨q, hq⟩⟩ := isFormulaComponent_map ⟨p, hX⟩
              exact ⟨A, rfl, ⟨q, .seqSucc hq⟩⟩
      | neg =>
          cases hS with
          | negSeq h' =>
              cases h' with
              | seqAnte hU hX =>
                  rcases List.mem_map.mp hU with ⟨V, hV, rfl⟩
                  obtain ⟨A, rfl, ⟨q, hq⟩⟩ := isFormulaComponent_map ⟨p, hX⟩
                  exact ⟨A, rfl, ⟨q, .negSeq (.seqAnte hV hq)⟩⟩
              | seqSucc hX =>
                  obtain ⟨A, rfl, ⟨q, hq⟩⟩ := isFormulaComponent_map ⟨p, hX⟩
                  exact ⟨A, rfl, ⟨q, .negSeq (.seqSucc hq)⟩⟩
termination_by S.rDegree
decreasing_by
  all_goals rw [hSeq, rDegree_seq]
  · have := rDegree_le_rDegreeList hV; omega
  · omega
  · have := rDegree_le_rDegreeList hV; omega
  · omega

/-- Conversely, any $R$-expression over `G` whose formula components all lie in the range of
`f : F → G` arises as `S.map f` for some `S : RExpr F` (formalizing the Section 5 schema
premise side condition). -/
theorem exists_map_of_isFormulaComponent_mem_range {f : F → G} {U : RExpr G}
    (h : ∀ B : G, IsFormulaComponent B U → ∃ A : F, f A = B) :
    ∃ S : RExpr F, S.map f = U := by
  match U with
  | .form pol B =>
      obtain ⟨A, rfl⟩ := h B ⟨pol, .refl _⟩
      exact ⟨.form pol A, rfl⟩
  | .seq pol ante succ =>
      have hAnte : ∀ (xs : List (RExpr G)),
          (∀ V ∈ xs, ∀ B : G, IsFormulaComponent B V → ∃ A : F, f A = B) →
          (∀ V ∈ xs, V.rDegree < (seq pol ante succ).rDegree) →
          ∃ xs' : List (RExpr F), xs'.map (map f) = xs := by
        intro xs hxs hdeg
        induction xs with
        | nil => exact ⟨[], rfl⟩
        | cons V rest ih =>
            have hVdeg : V.rDegree < (seq pol ante succ).rDegree :=
              hdeg V List.mem_cons_self
            obtain ⟨V', rfl⟩ := exists_map_of_isFormulaComponent_mem_range
              (hxs V List.mem_cons_self)
            obtain ⟨rest', rfl⟩ := ih
              (fun W hW ↦ hxs W (List.mem_cons_of_mem _ hW))
              (fun W hW ↦ hdeg W (List.mem_cons_of_mem _ hW))
            exact ⟨V' :: rest', rfl⟩
      obtain ⟨ante', rfl⟩ := hAnte ante
        (fun V hV B ⟨q, hSub⟩ ↦ h B ⟨q, match pol with
          | .pos => .seqAnte hV hSub
          | .neg => .negSeq (.seqAnte hV hSub)⟩)
        (fun V hV ↦ by
          simp only [rDegree]
          have := rDegree_le_rDegreeList hV
          omega)
      obtain ⟨succ', rfl⟩ := exists_map_of_isFormulaComponent_mem_range fun B ⟨q, hSub⟩ ↦
        h B ⟨q, match pol with
          | .pos => .seqSucc hSub
          | .neg => .negSeq (.seqSucc hSub)⟩
      exact ⟨.seq pol ante' succ', map_seq f pol ante' succ'⟩
termination_by U.rDegree
decreasing_by
  all_goals simp only [rDegree] at *
  · exact hVdeg
  · omega

end Basic

end RExpr

/-! ### Single-Hole $R$-Expression Contexts -/

/-- Single-hole $R$-expression context over `F`, identifying one occurrence of an $R$-subformula
for replacement. -/
inductive RExprCtx (F : Type u) : Type u
  /-- Root hole `•`. -/
  | hole : RExprCtx F
  /-- Negated context `-C[•]`. -/
  | neg (ctx : RExprCtx F) : RExprCtx F
  /-- Occurrence inside an antecedent of a sequent `Δ₁, C[•], Δ₂ ⇒ T`. -/
  | seqLeft (before : List (RExpr F)) (ctx : RExprCtx F)
      (after : List (RExpr F)) (succ : RExpr F) : RExprCtx F
  /-- Occurrence inside the succedent of a sequent `Δ ⇒ C[•]`. -/
  | seqRight (ante : List (RExpr F)) (ctx : RExprCtx F) : RExprCtx F

namespace RExprCtx

variable {F : Type u} {G : Type v}

/-- Substitutes an $R$-expression `S` into the hole of context `C`. -/
@[expose, simp] def plug : RExprCtx F → RExpr F → RExpr F
  | hole, S => S
  | neg ctx, S => (ctx.plug S).refute
  | seqLeft before ctx after succ, S => .seq .pos (before ++ ctx.plug S :: after) succ
  | seqRight ante ctx, S => .seq .pos ante (ctx.plug S)

/-- Side condition that every `neg` wrapper in `C` sits directly above a positive
$R$-expression when `S` is plugged in (corresponding to an occurrence of `S` as an $R$-subformula
of `C.plug S`). -/
@[expose, simp] def IsPositiveAt : RExprCtx F → RExpr F → Prop
  | hole, _ => True
  | neg ctx, S => (ctx.plug S).polarity = .pos ∧ ctx.IsPositiveAt S
  | seqLeft _ ctx _ _, S => ctx.IsPositiveAt S
  | seqRight _ ctx, S => ctx.IsPositiveAt S

/-- Any positive occurrence `C.plug S` contains `S` as an $R$-subformula. -/
theorem isRSubformula_plug {C : RExprCtx F} {S : RExpr F} (h : C.IsPositiveAt S) :
    RExpr.IsRSubformula S (C.plug S) := by
  induction C with
  | hole => exact .refl S
  | neg ctx ih =>
      rcases h with ⟨hPol, hCtx⟩
      have hSub := ih hCtx
      cases hPlug : ctx.plug S with
      | form p A =>
          rw [hPlug, RExpr.polarity] at hPol
          subst hPol
          rw [plug, hPlug]
          exact RExpr.IsRSubformula.negForm (hPlug ▸ hSub)
      | seq p ante succ =>
          rw [hPlug, RExpr.polarity] at hPol
          subst hPol
          rw [plug, hPlug]
          exact RExpr.IsRSubformula.negSeq (hPlug ▸ hSub)
  | seqLeft before ctx after succ ih =>
      exact .seqAnte (List.mem_append_right before List.mem_cons_self) (ih h)
  | seqRight ante ctx ih =>
      exact .seqSucc (ih h)

private lemma exists_ctx_of_isRSubformula_pos {S U : RExpr F}
    (h : RExpr.IsRSubformula S U) :
    ∃ C : RExprCtx F, C.plug S = U ∧ C.IsPositiveAt S := by
  induction h with
  | refl => exact ⟨.hole, rfl, trivial⟩
  | negForm _ ih =>
      rcases ih with ⟨C, hPlug, hPos⟩
      refine ⟨.neg C, by simp [hPlug], ?_, hPos⟩
      simp [hPlug]
  | negSeq _ ih =>
      rcases ih with ⟨C, hPlug, hPos⟩
      refine ⟨.neg C, by simp [hPlug], ?_, hPos⟩
      simp [hPlug]
  | @seqAnte U ante succ hU _ ih =>
      obtain ⟨before, after, hEq⟩ := List.append_of_mem hU
      clear hU
      subst hEq
      rcases ih with ⟨C, hPlug, hPos⟩
      exact ⟨.seqLeft before C after succ, by simp [hPlug], hPos⟩
  | @seqSucc ante succ _ ih =>
      rcases ih with ⟨C, hPlug, hPos⟩
      exact ⟨.seqRight ante C, by simp [hPlug], hPos⟩

/-- Characterization of `RExpr.IsRSubformula S U` via single-hole contexts `RExprCtx`. -/
theorem isRSubformula_iff_exists_ctx (S U : RExpr F) :
    RExpr.IsRSubformula S U ↔ ∃ C : RExprCtx F, C.plug S = U ∧ C.IsPositiveAt S :=
  ⟨exists_ctx_of_isRSubformula_pos, fun ⟨_, hPlug, hPos⟩ ↦ hPlug ▸ isRSubformula_plug hPos⟩

/-- Functorial action of `f : F → G` on single-hole contexts `RExprCtx F`. -/
@[expose, simp] def map (f : F → G) : RExprCtx F → RExprCtx G
  | hole => hole
  | neg ctx => neg (ctx.map f)
  | seqLeft before ctx after succ =>
      seqLeft (before.map (RExpr.map f)) (ctx.map f) (after.map (RExpr.map f)) (succ.map f)
  | seqRight ante ctx => seqRight (ante.map (RExpr.map f)) (ctx.map f)

/-- `RExprCtx.map` commutes with `RExprCtx.plug`. -/
@[simp, grind =] theorem map_plug (f : F → G) (C : RExprCtx F) (S : RExpr F) :
    (C.map f).plug (S.map f) = (C.plug S).map f := by
  induction C <;> simp [*]

end RExprCtx

/-! ### Generalized Connective Schemata and De Morgan Dual Choices -/

/-- Generalized introduction rule schema for an $n$-ary logical connective in $\texttt{SC}_\infty$,
consisting of $t \ge 1$ rules, each with $s_i \ge 1$ premise $R$-expressions over `Fin n`. -/
structure ConnectiveSchema (n : ℕ) : Type where
  /-- Nonempty list of introduction branches, each a nonempty list of premise $R$-expressions. -/
  branches : List (List (RExpr (Fin n)))
  /-- At least one introduction rule is given ($t \ge 1$). -/
  branches_ne_nil : branches ≠ []
  /-- Each introduction rule has at least one premise ($s_i \ge 1$). -/
  premises_ne_nil : ∀ b ∈ branches, b ≠ []

/-- Cartesian product of choices picking one element from each list in `xss`. -/
@[expose] def branchChoices {α : Type u} : List (List α) → List (List α)
  | [] => [[]]
  | b :: bs => b.flatMap fun x ↦ (branchChoices bs).map (x :: ·)

/-- `branchChoices` of the empty list of branches. -/
@[simp, grind =] theorem branchChoices_nil {α : Type u} :
    branchChoices ([] : List (List α)) = [[]] := rfl

/-- `branchChoices` of a cons of branches. -/
@[simp] theorem branchChoices_cons {α : Type u} (b : List α) (bs : List (List α)) :
    branchChoices (b :: bs) = b.flatMap fun x ↦ (branchChoices bs).map (x :: ·) := rfl

/-- Membership characterization for `branchChoices`. -/
theorem mem_branchChoices_cons {α : Type u} {c : List α} {b : List α} {bs : List (List α)} :
    c ∈ branchChoices (b :: bs) ↔ ∃ x ∈ b, ∃ c' ∈ branchChoices bs, c = x :: c' := by
  simp only [branchChoices_cons, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, c', hc', rfl⟩
    exact ⟨x, hx, c', hc', rfl⟩
  · rintro ⟨x, hx, c', hc', rfl⟩
    exact ⟨x, hx, c', hc', rfl⟩

/-- `branchChoices` is nonempty whenever every branch is nonempty. -/
theorem branchChoices_ne_nil {α : Type u} {xss : List (List α)} (h : ∀ b ∈ xss, b ≠ []) :
    branchChoices xss ≠ [] := by
  induction xss with
  | nil => simp
  | cons b bs ih =>
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil b (h b List.mem_cons_self)
      obtain ⟨c', hc'⟩ := List.exists_mem_of_ne_nil (branchChoices bs)
        (ih fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb'))
      exact List.ne_nil_of_mem (mem_branchChoices_cons.mpr ⟨x, hx, c', hc', rfl⟩)

/-- Every choice list in `branchChoices xss` shares at least one element with every branch
`b ∈ xss`. -/
theorem exists_mem_of_mem_branchChoices {α : Type u} {xss : List (List α)} {c : List α}
    (hc : c ∈ branchChoices xss) {b : List α} (hb : b ∈ xss) :
    ∃ x, x ∈ b ∧ x ∈ c := by
  induction xss generalizing c with
  | nil => nomatch hb
  | cons b₀ bs ih =>
      rcases mem_branchChoices_cons.mp hc with ⟨x, hx, c', hc', rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨x, hx, List.mem_cons_self⟩
      · obtain ⟨y, hyb, hyc⟩ := ih hc' hb'
        exact ⟨y, hyb, List.mem_cons_of_mem x hyc⟩

/-- `branchChoices` commutes with `List.map`. -/
theorem branchChoices_map {α : Type u} {β : Type v} (f : α → β) (xss : List (List α)) :
    branchChoices (xss.map (List.map f)) = (branchChoices xss).map (List.map f) := by
  induction xss with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, branchChoices_cons, ih, List.flatMap_map, List.map_flatMap]
      congr 1
      funext x
      simp [List.map_map, Function.comp_def]

/-- The number of De Morgan dual refutation premise combinations equals the product
$r = s_1 \times \dots \times s_t$ of the individual branch lengths. -/
theorem length_branchChoices {α : Type u} (xss : List (List α)) :
    (branchChoices xss).length = (xss.map List.length).prod := by
  induction xss with
  | nil => simp
  | cons b bs ih =>
      simp only [branchChoices_cons, List.length_flatMap, List.map_cons, List.prod_cons, ← ih]
      induction b with
      | nil => simp
      | cons _ xs ihb =>
          simp only [List.length_map] at ihb
          simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons,
            ihb, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-! ### Kutschera Languages, Formulas, and Connexive Base -/

/-- A propositional connective signature where each $n$-ary connective is defined by a
Kutschera introduction rule schema. -/
structure KutscheraLanguage : Type (u + 1) where
  /-- Type of $n$-ary connective symbols. -/
  Conn : ℕ → Type u
  /-- Generalized rule schema governing each connective symbol. -/
  schema : ∀ {n : ℕ}, Conn n → ConnectiveSchema n

/-- Propositional formulas over Kutschera language `L` and atomic propositions `α`. -/
inductive Formula (L : KutscheraLanguage.{u}) (α : Type v) : Type (max u v)
  /-- Atomic proposition $p$. -/
  | atom (p : α) : Formula L α
  /-- Application of an $n$-ary connective $F(A_1, \dots, A_n)$. -/
  | conn {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) : Formula L α

namespace Formula

variable {L : KutscheraLanguage.{u}} {α : Type v} {β : Type w}

/-- `Formula L α` is inhabited whenever `α` is inhabited. -/
instance instInhabited [Inhabited α] : Inhabited (Formula L α) := ⟨.atom default⟩

/-- Simultaneous substitution of formulas for atomic propositions. -/
@[expose, simp] def subst (σ : α → Formula L β) : Formula L α → Formula L β
  | atom p => σ p
  | conn c args => conn c (fun i ↦ (args i).subst σ)

/-- Variable renaming on formulas. -/
@[expose, simp] def rename (f : α → β) : Formula L α → Formula L β :=
  subst (fun p ↦ atom (f p))

/-- Substitution with `atom` is the identity. -/
@[simp, grind =] theorem subst_atom (A : Formula L α) : A.subst atom = A := by
  induction A with
  | atom => rfl
  | conn c args ih =>
      simp only [subst]
      congr 1
      funext i
      exact ih i

/-- Composition law for formula substitution. -/
theorem subst_subst {γ : Type*} (τ : β → Formula L γ) (σ : α → Formula L β) (A : Formula L α) :
    (A.subst σ).subst τ = A.subst (fun p ↦ (σ p).subst τ) := by
  induction A with
  | atom => rfl
  | conn c args ih =>
      simp only [subst]
      congr 1
      funext i
      exact ih i

end Formula

/-- Single-hole formula context over `L` and `α`, identifying one particular subformula
occurrence for substitution. -/
inductive FormulaCtx (L : KutscheraLanguage.{u}) (α : Type v) : Type (max u v)
  /-- Root hole `•`. -/
  | hole : FormulaCtx L α
  /-- Occurrence inside the `idx`-th argument of connective `c`. -/
  | conn {n : ℕ} (c : L.Conn n) (idx : Fin n) (ctx : FormulaCtx L α)
      (args : Fin n → Formula L α) : FormulaCtx L α

namespace FormulaCtx

variable {L : KutscheraLanguage.{u}} {α : Type v}

/-- Substitutes a formula `A` into the hole of `C`. -/
@[expose, simp] def plug : FormulaCtx L α → Formula L α → Formula L α
  | hole, A => A
  | conn c idx ctx args, A => .conn c (Function.update args idx (ctx.plug A))

end FormulaCtx

/-- Single-hole context identifying one particular formula occurrence inside an
$R$-expression. -/
inductive RExprFormulaCtx (L : KutscheraLanguage.{u}) (α : Type v) : Type (max u v)
  /-- Formula occurrence at leaf `.form pol (ctx.plug •)`. -/
  | form (pol : Polarity) (ctx : FormulaCtx L α) : RExprFormulaCtx L α
  /-- Negated $R$-expression context `-C[•]`. -/
  | neg (ctx : RExprFormulaCtx L α) : RExprFormulaCtx L α
  /-- Occurrence inside an antecedent of `Δ₁, C[•], Δ₂ ⇒ T`. -/
  | seqLeft (before : List (RExpr (Formula L α))) (ctx : RExprFormulaCtx L α)
      (after : List (RExpr (Formula L α))) (succ : RExpr (Formula L α)) :
      RExprFormulaCtx L α
  /-- Occurrence inside the succedent of `Δ ⇒ C[•]`. -/
  | seqRight (ante : List (RExpr (Formula L α))) (ctx : RExprFormulaCtx L α) :
      RExprFormulaCtx L α

namespace RExprFormulaCtx

variable {L : KutscheraLanguage.{u}} {α : Type v}

/-- Substitutes a formula `A` into the hole of an `RExprFormulaCtx`. -/
@[expose, simp] def plug : RExprFormulaCtx L α → Formula L α → RExpr (Formula L α)
  | form pol ctx, A => .form pol (ctx.plug A)
  | neg ctx, A => (ctx.plug A).refute
  | seqLeft before ctx after succ, A => .seq .pos (before ++ ctx.plug A :: after) succ
  | seqRight ante ctx, A => .seq .pos ante (ctx.plug A)

end RExprFormulaCtx

/-- Canonical Kutschera schema for strong negation ${\sim} A$
($t = 1, s_1 = 1, S_{1 1} = -A$). -/
@[expose] def negSchema : ConnectiveSchema 1 where
  branches := [[.form .neg 0]]
  branches_ne_nil := by decide
  premises_ne_nil := by intro b hb; rw [List.mem_singleton] at hb; subst hb; decide

/-- Branch list of `negSchema`. -/
@[simp] theorem negSchema_branches : negSchema.branches = [[.form .neg 0]] := rfl

/-- Canonical Kutschera schema for conjunction $A \wedge B$
($t = 1, s_1 = 2, S_{1 1} = A, S_{1 2} = B$). -/
@[expose] def andSchema : ConnectiveSchema 2 where
  branches := [[.form .pos 0, .form .pos 1]]
  branches_ne_nil := by decide
  premises_ne_nil := by intro b hb; rw [List.mem_singleton] at hb; subst hb; decide

/-- Branch list of `andSchema`. -/
@[simp] theorem andSchema_branches :
    andSchema.branches = [[.form .pos 0, .form .pos 1]] := rfl

/-- Canonical Kutschera schema for disjunction $A \vee B$
($t = 2, s_1 = s_2 = 1, S_{1 1} = A, S_{2 1} = B$). -/
@[expose] def orSchema : ConnectiveSchema 2 where
  branches := [[.form .pos 0], [.form .pos 1]]
  branches_ne_nil := by decide
  premises_ne_nil := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · decide
    · rw [List.mem_singleton] at hb'; subst hb'; decide

/-- Branch list of `orSchema`. -/
@[simp] theorem orSchema_branches : orSchema.branches = [[.form .pos 0], [.form .pos 1]] := rfl

/-- Canonical Kutschera schema for connexive implication $A \rightarrow B$
($t = 1, s_1 = 1, S_{1 1} = (A \Rightarrow B)$). -/
@[expose] def impSchema : ConnectiveSchema 2 where
  branches := [[.seq .pos [.form .pos 0] (.form .pos 1)]]
  branches_ne_nil := by decide
  premises_ne_nil := by intro b hb; rw [List.mem_singleton] at hb; subst hb; decide

/-- Branch list of `impSchema`. -/
@[simp] theorem impSchema_branches :
    impSchema.branches = [[.seq .pos [.form .pos 0] (.form .pos 1)]] := rfl

/-- Typeclass equipping a Kutschera language `L` with the four connectives
$\{{\sim}, \wedge, \vee, \rightarrow\}$ of the connexive logic $\mathtt{C}$ governed by their
canonical rule schemata. -/
class HasConnexiveBase (L : KutscheraLanguage.{u}) : Type u where
  /-- Strong negation symbol ${\sim}$. -/
  neg : L.Conn 1
  /-- Conjunction symbol $\wedge$. -/
  conj : L.Conn 2
  /-- Disjunction symbol $\vee$. -/
  disj : L.Conn 2
  /-- Connexive implication symbol $\rightarrow$. -/
  imp : L.Conn 2
  /-- Schema of `neg` is `negSchema`. -/
  schema_neg : L.schema neg = negSchema
  /-- Schema of `conj` is `andSchema`. -/
  schema_conj : L.schema conj = andSchema
  /-- Schema of `disj` is `orSchema`. -/
  schema_disj : L.schema disj = orSchema
  /-- Schema of `imp` is `impSchema`. -/
  schema_imp : L.schema imp = impSchema

namespace Formula

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

/-- Strong negation ${\sim} A$ in `Formula L α`. -/
@[expose] def neg (A : Formula L α) : Formula L α := .conn HasConnexiveBase.neg ![A]

/-- Conjunction $A \wedge B$ in `Formula L α`. -/
@[expose] def conj (A B : Formula L α) : Formula L α := .conn HasConnexiveBase.conj ![A, B]

/-- Disjunction $A \vee B$ in `Formula L α`. -/
@[expose] def disj (A B : Formula L α) : Formula L α := .conn HasConnexiveBase.disj ![A, B]

/-- Connexive implication $A \rightarrow B$ in `Formula L α`. -/
@[expose] def imp (A B : Formula L α) : Formula L α := .conn HasConnexiveBase.imp ![A, B]

/-- Substitution commutes with `Formula.neg`. -/
@[simp, grind =] theorem subst_neg {β : Type w} (σ : α → Formula L β) (A : Formula L α) :
    A.neg.subst σ = (A.subst σ).neg := by
  simp only [neg, subst]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl

/-- Substitution commutes with `Formula.conj`. -/
@[simp, grind =] theorem subst_conj {β : Type w} (σ : α → Formula L β) (A B : Formula L α) :
    (A.conj B).subst σ = (A.subst σ).conj (B.subst σ) := by
  simp only [conj, subst]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Substitution commutes with `Formula.disj`. -/
@[simp, grind =] theorem subst_disj {β : Type w} (σ : α → Formula L β) (A B : Formula L α) :
    (A.disj B).subst σ = (A.subst σ).disj (B.subst σ) := by
  simp only [disj, subst]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Substitution commutes with `Formula.imp`. -/
@[simp, grind =] theorem subst_imp {β : Type w} (σ : α → Formula L β) (A B : Formula L α) :
    (A.imp B).subst σ = (A.subst σ).imp (B.subst σ) := by
  simp only [imp, subst]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Right-nested conjunction $A \wedge B_1 \wedge \dots \wedge B_k$ for a nonempty list. -/
@[expose, simp] def foldConj1 (x : Formula L α) : List (Formula L α) → Formula L α
  | [] => x
  | y :: ys => x.conj (foldConj1 y ys)

/-- Right-nested disjunction $A \vee B_1 \vee \dots \vee B_k$ for a nonempty list. -/
@[expose, simp] def foldDisj1 (x : Formula L α) : List (Formula L α) → Formula L α
  | [] => x
  | y :: ys => x.disj (foldDisj1 y ys)

/-- Substitution commutes with `Formula.foldConj1`. -/
@[simp, grind =] theorem subst_foldConj1 {β : Type w} (σ : α → Formula L β)
    (x : Formula L α) (xs : List (Formula L α)) :
    (foldConj1 x xs).subst σ = foldConj1 (x.subst σ) (xs.map (subst σ)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Substitution commutes with `Formula.foldDisj1`. -/
@[simp, grind =] theorem subst_foldDisj1 {β : Type w} (σ : α → Formula L β)
    (x : Formula L α) (xs : List (Formula L α)) :
    (foldDisj1 x xs).subst σ = foldDisj1 (x.subst σ) (xs.map (subst σ)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Predicate asserting that a `Formula L α` contains only the base connectives
$\{{\sim}, \wedge, \vee, \rightarrow\}$. -/
inductive IsCFragment : Formula L α → Prop
  /-- Every atomic proposition lies in the $\mathtt{C}$-fragment. -/
  | atom (p : α) : IsCFragment (.atom p)
  /-- Negation preserves the $\mathtt{C}$-fragment. -/
  | neg {A : Formula L α} : IsCFragment A → IsCFragment A.neg
  /-- Conjunction preserves the $\mathtt{C}$-fragment. -/
  | conj {A B : Formula L α} : IsCFragment A → IsCFragment B → IsCFragment (A.conj B)
  /-- Disjunction preserves the $\mathtt{C}$-fragment. -/
  | disj {A B : Formula L α} : IsCFragment A → IsCFragment B → IsCFragment (A.disj B)
  /-- Implication preserves the $\mathtt{C}$-fragment. -/
  | imp {A B : Formula L α} : IsCFragment A → IsCFragment B → IsCFragment (A.imp B)

end Formula

/-- Embedding of `CFormula α` into `Formula L α` for any language `L` with
`HasConnexiveBase L`. -/
@[expose, simp] def CFormula.toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} : CFormula α → Formula L α
  | .atom p => .atom p
  | .neg A => A.toFormula.neg
  | .conj A B => A.toFormula.conj B.toFormula
  | .disj A B => A.toFormula.disj B.toFormula
  | .imp A B => A.toFormula.imp B.toFormula

/-- Every embedded `CFormula` satisfies `Formula.IsCFragment`. -/
theorem CFormula.isCFragment_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} (A : CFormula α) : (A.toFormula (L := L)).IsCFragment := by
  induction A with
  | atom p => exact .atom p
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact .disj ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂

/-- The four primitive connective symbols of the pure connexive language `C`. -/
inductive BaseConn : ℕ → Type
  /-- Strong negation ${\sim}$. -/
  | neg : BaseConn 1
  /-- Conjunction $\wedge$. -/
  | conj : BaseConn 2
  /-- Disjunction $\vee$. -/
  | disj : BaseConn 2
  /-- Connexive implication $\rightarrow$. -/
  | imp : BaseConn 2
  deriving DecidableEq, Repr

/-- The pure Kutschera language of $\mathtt{C}$ with connectives
$\{{\sim}, \wedge, \vee, \rightarrow\}$. -/
@[expose] def baseLanguage : KutscheraLanguage.{0} where
  Conn := BaseConn
  schema := fun {n} c ↦ match n, c with
    | _, .neg => negSchema
    | _, .conj => andSchema
    | _, .disj => orSchema
    | _, .imp => impSchema

/-- Canonical `HasConnexiveBase` instance on `baseLanguage`. -/
instance instHasConnexiveBaseBaseLanguage : HasConnexiveBase baseLanguage where
  neg := .neg
  conj := .conj
  disj := .disj
  imp := .imp
  schema_neg := rfl
  schema_conj := rfl
  schema_disj := rfl
  schema_imp := rfl

/-- Extension of the connexive base language by an arbitrary family of additional connectives
`ext`. -/
@[expose] def WithBase (ext : KutscheraLanguage.{u}) : KutscheraLanguage.{u} where
  Conn n := ULift.{u} (BaseConn n) ⊕ ext.Conn n
  schema := fun {n} c ↦ match n, c with
    | _, .inl ⟨.neg⟩ => negSchema
    | _, .inl ⟨.conj⟩ => andSchema
    | _, .inl ⟨.disj⟩ => orSchema
    | _, .inl ⟨.imp⟩ => impSchema
    | _, .inr c' => ext.schema c'

/-- Canonical `HasConnexiveBase` instance on `WithBase ext`. -/
instance instHasConnexiveBaseWithBase (ext : KutscheraLanguage.{u}) :
    HasConnexiveBase (WithBase ext) where
  neg := .inl ⟨.neg⟩
  conj := .inl ⟨.conj⟩
  disj := .inl ⟨.disj⟩
  imp := .inl ⟨.imp⟩
  schema_neg := rfl
  schema_conj := rfl
  schema_disj := rfl
  schema_imp := rfl

/-- Schema of an extended connective in `WithBase ext`. -/
@[simp] theorem withBase_schema_inr (ext : KutscheraLanguage.{u}) {n : ℕ} (c : ext.Conn n) :
    (WithBase ext).schema (.inr c) = ext.schema c := rfl

/-- Schema of negation in `baseLanguage`. -/
@[simp] theorem baseLanguage_schema_neg : baseLanguage.schema .neg = negSchema := rfl

/-- Schema of conjunction in `baseLanguage`. -/
@[simp] theorem baseLanguage_schema_conj : baseLanguage.schema .conj = andSchema := rfl

/-- Schema of disjunction in `baseLanguage`. -/
@[simp] theorem baseLanguage_schema_disj : baseLanguage.schema .disj = orSchema := rfl

/-- Schema of implication in `baseLanguage`. -/
@[simp] theorem baseLanguage_schema_imp : baseLanguage.schema .imp = impSchema := rfl

private def baseFormulaToCFormula {α : Type v} : Formula baseLanguage α → CFormula α
  | .atom p => .atom p
  | .conn .neg args => .neg (baseFormulaToCFormula (args 0))
  | .conn .conj args => .conj (baseFormulaToCFormula (args 0)) (baseFormulaToCFormula (args 1))
  | .conn .disj args => .disj (baseFormulaToCFormula (args 0)) (baseFormulaToCFormula (args 1))
  | .conn .imp args => .imp (baseFormulaToCFormula (args 0)) (baseFormulaToCFormula (args 1))

private lemma baseFormulaToCFormula_toFormula {α : Type v} (A : CFormula α) :
    baseFormulaToCFormula (A.toFormula (L := baseLanguage)) = A := by
  induction A with
  | atom => rfl
  | neg _ ih => exact congrArg CFormula.neg ih
  | conj _ _ ih₁ ih₂ => exact congrArg₂ CFormula.conj ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact congrArg₂ CFormula.disj ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact congrArg₂ CFormula.imp ih₁ ih₂

private lemma toFormula_baseFormulaToCFormula {α : Type v} (A : Formula baseLanguage α) :
    (baseFormulaToCFormula A).toFormula = A := by
  induction A with
  | atom => rfl
  | @conn n c args ih =>
      match n, c, args, ih with
      | _, .neg, args, ih =>
          dsimp [baseFormulaToCFormula, CFormula.toFormula, Formula.neg]
          congr 1
          funext i; match i with | ⟨0, _⟩ => exact ih 0
      | _, .conj, args, ih =>
          dsimp [baseFormulaToCFormula, CFormula.toFormula, Formula.conj]
          congr 1
          funext i; match i with | ⟨0, _⟩ => exact ih 0 | ⟨1, _⟩ => exact ih 1
      | _, .disj, args, ih =>
          dsimp [baseFormulaToCFormula, CFormula.toFormula, Formula.disj]
          congr 1
          funext i; match i with | ⟨0, _⟩ => exact ih 0 | ⟨1, _⟩ => exact ih 1
      | _, .imp, args, ih =>
          dsimp [baseFormulaToCFormula, CFormula.toFormula, Formula.imp]
          congr 1
          funext i; match i with | ⟨0, _⟩ => exact ih 0 | ⟨1, _⟩ => exact ih 1

/-- Canonical equivalence between `CFormula α` and formulas over `baseLanguage`. -/
def cFormulaEquivBaseFormula (α : Type v) : CFormula α ≃ Formula baseLanguage α where
  toFun := CFormula.toFormula
  invFun := baseFormulaToCFormula
  left_inv := baseFormulaToCFormula_toFormula
  right_inv := toFormula_baseFormulaToCFormula

end Papers.arxiv_2507_06854
