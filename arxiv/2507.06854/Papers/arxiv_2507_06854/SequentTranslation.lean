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

public import Papers.arxiv_2507_06854.FunctionalCompleteness
public import Papers.arxiv_2507_06854.G3CCut

/-!
# Star Translation into `G3C` and Conservative Extension for `C`

Recursive translation $(\cdot)^*$ from arbitrary Kutschera languages into `CFormula`, exact
derivability equivalence between $\texttt{SC}_\infty$ and $\mathtt{G3C}$, conservative extension
on the $\{{\sim}, \wedge, \vee, \rightarrow\}$-fragment, and a concrete higher-order connective
instantiation.

## Main declarations

- `CFormula.subst`: simultaneous substitution of `CFormula`s for atomic propositions.
- `formulaStar`, `rexprStar`: recursive translation $(\cdot)^*$ mapping arbitrary formulas and
  $R$-expressions into `CFormula`.
- `lemma_scInf_iff_g3c`: exact derivability equivalence between $\texttt{SC}_\infty$ and
  $\mathtt{G3C}$, showing $\Delta \vdash S$ iff $\Delta^* \Rightarrow S^*$ in $\mathtt{G3C}$.
- `theorem_scInf_iff_g3c_cFormula`, `theorem_scInf_iff_g3c_cFragment`: conservative extension of
  $\mathtt{G3C}$ by $\texttt{SC}_\infty$ on the $\{{\sim}, \wedge, \vee, \rightarrow\}$-fragment.
- `higherOrderLanguage`, `higherOrderCondOr`: concrete non-vacuous extension of `baseLanguage` by a
  degree-$1$ ternary higher-order connective and its explicit $\mathtt{C}$-definition.

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`:
  - Section 6: translation $(\cdot)^*$ (`formulaStar`, `rexprStar`), Lemma 1
    (`lemma_scInf_iff_g3c`), and Theorem 6.3 (`theorem_scInf_iff_g3c_cFormula`,
    `theorem_scInf_iff_g3c_cFragment`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u v w

/-! ### Simultaneous Substitution and Recursive $(\cdot)^*$ Translation -/

namespace CFormula

/-- Simultaneous substitution of `CFormula`s for atomic propositions. -/
@[expose, simp] def subst {α : Type u} {β : Type v} (σ : α → CFormula β) :
    CFormula α → CFormula β
  | atom p => σ p
  | neg A => neg (A.subst σ)
  | conj A B => conj (A.subst σ) (B.subst σ)
  | disj A B => disj (A.subst σ) (B.subst σ)
  | imp A B => imp (A.subst σ) (B.subst σ)

end CFormula

section TranslationDefinitions

/-- Right-nested conjunction on `CFormula`. -/
@[expose, simp] def cFoldConj1 {α : Type u} (x : CFormula α) : List (CFormula α) → CFormula α
  | [] => x
  | y :: ys => .conj x (cFoldConj1 y ys)

/-- Right-nested disjunction on `CFormula`. -/
@[expose, simp] def cFoldDisj1 {α : Type u} (x : CFormula α) : List (CFormula α) → CFormula α
  | [] => x
  | y :: ys => .disj x (cFoldDisj1 y ys)

/-- Right-nested conjunction on a nonempty list of `CFormula`. -/
@[expose] def cFoldConjNE {α : Type u} : (l : List (CFormula α)) → l ≠ [] → CFormula α
  | [x], _ => x
  | x :: y :: rest, _ => .conj x (cFoldConjNE (y :: rest) (List.cons_ne_nil y rest))

/-- Right-nested disjunction on a nonempty list of `CFormula`. -/
@[expose] def cFoldDisjNE {α : Type u} : (l : List (CFormula α)) → l ≠ [] → CFormula α
  | [x], _ => x
  | x :: y :: rest, _ => .disj x (cFoldDisjNE (y :: rest) (List.cons_ne_nil y rest))

/-- Evaluation of `cFoldConjNE` on a singleton list. -/
@[simp] theorem cFoldConjNE_singleton {α : Type u} (x : CFormula α) (h : [x] ≠ []) :
    cFoldConjNE [x] h = x := rfl

/-- Evaluation of `cFoldConjNE` on a two-or-more element list. -/
@[simp] theorem cFoldConjNE_cons_cons {α : Type u} (x y : CFormula α) (rest : List (CFormula α))
    (h : x :: y :: rest ≠ []) :
    cFoldConjNE (x :: y :: rest) h =
      .conj x (cFoldConjNE (y :: rest) (List.cons_ne_nil y rest)) := rfl

/-- Evaluation of `cFoldDisjNE` on a singleton list. -/
@[simp] theorem cFoldDisjNE_singleton {α : Type u} (x : CFormula α) (h : [x] ≠ []) :
    cFoldDisjNE [x] h = x := rfl

/-- Evaluation of `cFoldDisjNE` on a two-or-more element list. -/
@[simp] theorem cFoldDisjNE_cons_cons {α : Type u} (x y : CFormula α) (rest : List (CFormula α))
    (h : x :: y :: rest ≠ []) :
    cFoldDisjNE (x :: y :: rest) h =
      .disj x (cFoldDisjNE (y :: rest) (List.cons_ne_nil y rest)) := rfl

/-- Evaluation of `cFoldConjNE` on a cons list. -/
@[grind =] theorem cFoldConjNE_cons {α : Type u} (x : CFormula α) (xs : List (CFormula α))
    (h : x :: xs ≠ []) : cFoldConjNE (x :: xs) h = cFoldConj1 x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Evaluation of `cFoldDisjNE` on a cons list. -/
@[grind =] theorem cFoldDisjNE_cons {α : Type u} (x : CFormula α) (xs : List (CFormula α))
    (h : x :: xs ≠ []) : cFoldDisjNE (x :: xs) h = cFoldDisj1 x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

private theorem cFoldConjNE_eq_cFoldConj1 {α : Type u} {l : List (CFormula α)} (hl : l ≠ []) :
    ∃ x xs, l = x :: xs ∧ cFoldConjNE l hl = cFoldConj1 x xs := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact ⟨x, xs, rfl, cFoldConjNE_cons x xs hl⟩

private theorem cFoldDisjNE_eq_cFoldDisj1 {α : Type u} {l : List (CFormula α)} (hl : l ≠ []) :
    ∃ x xs, l = x :: xs ∧ cFoldDisjNE l hl = cFoldDisj1 x xs := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact ⟨x, xs, rfl, cFoldDisjNE_cons x xs hl⟩

@[simp] private theorem cFoldConj1_subst {α : Type u} {β : Type v} (σ : α → CFormula β)
    (x : CFormula α) (xs : List (CFormula α)) :
    (cFoldConj1 x xs).subst σ = cFoldConj1 (x.subst σ) (xs.map (CFormula.subst σ)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

@[simp] private theorem cFoldDisj1_subst {α : Type u} {β : Type v} (σ : α → CFormula β)
    (x : CFormula α) (xs : List (CFormula α)) :
    (cFoldDisj1 x xs).subst σ = cFoldDisj1 (x.subst σ) (xs.map (CFormula.subst σ)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

private theorem cFoldConj1_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} (x : CFormula α) (xs : List (CFormula α)) :
    (cFoldConj1 x xs).toFormula (L := L) =
      Formula.foldConj1 x.toFormula (xs.map CFormula.toFormula) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

private theorem cFoldConjNE_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} : ∀ (l : List (CFormula α)) (hl : l ≠ []),
      (cFoldConjNE l hl).toFormula (L := L) =
        foldConjNE (l.map CFormula.toFormula) (mt List.map_eq_nil_iff.mp hl)
  | [], hl => absurd rfl hl
  | [x], _ => rfl
  | x :: y :: rest, _ => by
      simp [cFoldConjNE_toFormula (y :: rest) (List.cons_ne_nil y rest)]

private theorem cFoldDisjNE_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} : ∀ (l : List (CFormula α)) (hl : l ≠ []),
      (cFoldDisjNE l hl).toFormula (L := L) =
        foldDisjNE (l.map CFormula.toFormula) (mt List.map_eq_nil_iff.mp hl)
  | [], hl => absurd rfl hl
  | [x], _ => rfl
  | x :: y :: rest, _ => by
      simp [cFoldDisjNE_toFormula (y :: rest) (List.cons_ne_nil y rest)]

private theorem cFoldConjNE_subst {α : Type u} {β : Type v} (σ : α → CFormula β) :
    ∀ (l : List (CFormula α)) (hl : l ≠ []),
      (cFoldConjNE l hl).subst σ =
        cFoldConjNE (l.map (CFormula.subst σ)) (mt List.map_eq_nil_iff.mp hl)
  | [], hl => absurd rfl hl
  | [x], _ => rfl
  | x :: y :: rest, _ => by
      simp [cFoldConjNE_subst σ (y :: rest) (List.cons_ne_nil y rest)]

private theorem cFoldDisjNE_subst {α : Type u} {β : Type v} (σ : α → CFormula β) :
    ∀ (l : List (CFormula α)) (hl : l ≠ []),
      (cFoldDisjNE l hl).subst σ =
        cFoldDisjNE (l.map (CFormula.subst σ)) (mt List.map_eq_nil_iff.mp hl)
  | [], hl => absurd rfl hl
  | [x], _ => rfl
  | x :: y :: rest, _ => by
      simp [cFoldDisjNE_subst σ (y :: rest) (List.cons_ne_nil y rest)]

/-- Translates a list of antecedent `CFormula`s and a succedent `CFormula` into an implication. -/
@[expose, simp] def cSeqToCFormula {α : Type u} : List (CFormula α) → CFormula α → CFormula α
  | [], succ => succ
  | u :: us, succ => .imp (cFoldConj1 u us) succ

private theorem cSeqToCFormula_subst {α : Type u} {β : Type v} (σ : α → CFormula β) :
    ∀ (ante : List (CFormula α)) (succ : CFormula α),
      (cSeqToCFormula ante succ).subst σ =
        cSeqToCFormula (ante.map (CFormula.subst σ)) (succ.subst σ)
  | [], _ => rfl
  | _ :: _, _ => by simp

private theorem cSeqToCFormula_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} : ∀ (ante : List (CFormula α)) (succ : CFormula α),
      (cSeqToCFormula ante succ).toFormula (L := L) =
        seqToFormula (ante.map CFormula.toFormula) succ.toFormula
  | [], _ => rfl
  | _ :: _, _ => by simp [cFoldConj1_toFormula]

mutual
  /-- Canonical $\mathtt{C}$-formula representing an $R$-expression over `Fin n`. -/
  @[expose] def cRexprToCFormula {n : ℕ} : RExpr (Fin n) → CFormula (Fin n)
    | .form .pos i => .atom i
    | .form .neg i => .neg (.atom i)
    | .seq .pos ante succ => cSeqToCFormula (cRexprListToCFormula ante) (cRexprToCFormula succ)
    | .seq .neg ante succ =>
        .neg (cSeqToCFormula (cRexprListToCFormula ante) (cRexprToCFormula succ))

  /-- Elementwise `cRexprToCFormula` on a list of $R$-expressions over `Fin n`. -/
  @[expose] def cRexprListToCFormula {n : ℕ} : List (RExpr (Fin n)) → List (CFormula (Fin n))
    | [] => []
    | S :: rest => cRexprToCFormula S :: cRexprListToCFormula rest
end

@[simp] private theorem cRexprListToCFormula_eq_map {n : ℕ} (xs : List (RExpr (Fin n))) :
    cRexprListToCFormula xs = xs.map cRexprToCFormula := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cRexprListToCFormula, ih]

@[simp] private theorem cRexprToCFormula_form_pos {n : ℕ} (i : Fin n) :
    cRexprToCFormula (.form .pos i) = .atom i := rfl

@[simp] private theorem cRexprToCFormula_form_neg {n : ℕ} (i : Fin n) :
    cRexprToCFormula (.form .neg i) = .neg (.atom i) := rfl

@[simp] private theorem cRexprToCFormula_seq_pos {n : ℕ} (ante : List (RExpr (Fin n)))
    (succ : RExpr (Fin n)) :
    cRexprToCFormula (.seq .pos ante succ) =
      cSeqToCFormula (ante.map cRexprToCFormula) (cRexprToCFormula succ) := by
  simp [cRexprToCFormula]

@[simp] private theorem cRexprToCFormula_seq_neg {n : ℕ} (ante : List (RExpr (Fin n)))
    (succ : RExpr (Fin n)) :
    cRexprToCFormula (.seq .neg ante succ) =
      .neg (cSeqToCFormula (ante.map cRexprToCFormula) (cRexprToCFormula succ)) := by
  simp [cRexprToCFormula]

private theorem cRexprToCFormula_subst_toFormula {L : KutscheraLanguage.{u}} [HasConnexiveBase L]
    {α : Type v} {n : ℕ} (σ : Fin n → CFormula α) :
    ∀ (S : RExpr (Fin n)),
      ((cRexprToCFormula S).subst σ).toFormula (L := L) =
        rexprToFormula (S.map fun i ↦ (σ i).toFormula)
  | .form .pos _ => rfl
  | .form .neg _ => rfl
  | .seq .pos ante succ => by
      rw [RExpr.map_seq, rexprToFormula_seq_pos, cRexprToCFormula_seq_pos,
        cSeqToCFormula_subst, cSeqToCFormula_toFormula]
      simp only [List.map_map, Function.comp_def]
      congr 1
      · refine List.map_congr_left fun U _ ↦ cRexprToCFormula_subst_toFormula σ U
      · exact cRexprToCFormula_subst_toFormula σ succ
  | .seq .neg ante succ => by
      rw [RExpr.map_seq, rexprToFormula_seq_neg, rexprToFormula_seq_pos,
        cRexprToCFormula_seq_neg, CFormula.subst, cSeqToCFormula_subst, CFormula.toFormula,
        cSeqToCFormula_toFormula]
      congr 1
      simp only [List.map_map, Function.comp_def]
      congr 1
      · refine List.map_congr_left fun U _ ↦ cRexprToCFormula_subst_toFormula σ U
      · exact cRexprToCFormula_subst_toFormula σ succ

/-- Canonical defining $\mathtt{C}$-formula template for a `ConnectiveSchema n`. -/
@[expose] def schemaDefiningCFormula {n : ℕ} (sch : ConnectiveSchema n) : CFormula (Fin n) :=
  cFoldDisjNE
    (mapBranches
      (fun b hb ↦ cFoldConjNE (b.map cRexprToCFormula) (mt List.map_eq_nil_iff.mp hb))
      sch.branches sch.premises_ne_nil)
    (mapBranches_ne_nil _ sch.branches_ne_nil _)

/-- Definitional equation for `schemaDefiningCFormula`. -/
theorem schemaDefiningCFormula_eq {n : ℕ} (sch : ConnectiveSchema n) :
    schemaDefiningCFormula sch =
      cFoldDisjNE
        (mapBranches
          (fun b hb ↦ cFoldConjNE (b.map cRexprToCFormula) (mt List.map_eq_nil_iff.mp hb))
          sch.branches sch.premises_ne_nil)
        (mapBranches_ne_nil _ sch.branches_ne_nil _) :=
  rfl

/-- Recursive translation $A \mapsto A^*$ mapping any formula over an arbitrary Kutschera language
`L` into `CFormula α`. -/
@[expose] def formulaStar {L : KutscheraLanguage.{u}} {α : Type v} :
    Formula L α → CFormula α
  | .atom p => .atom p
  | .conn c args => (schemaDefiningCFormula (L.schema c)).subst (fun i ↦ formulaStar (args i))

/-- Definitional equation for `formulaStar` on a connective application. -/
theorem formulaStar_conn {L : KutscheraLanguage.{u}} {α : Type v} {n : ℕ}
    (c : L.Conn n) (args : Fin n → Formula L α) :
    formulaStar (.conn c args) =
      (schemaDefiningCFormula (L.schema c)).subst (fun i ↦ formulaStar (args i)) :=
  rfl

/-- Recursive translation $S \mapsto S^* = (\overline{S})^*$ mapping any $R$-expression over `L`
into `CFormula α`. -/
@[expose] def rexprStar {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}
    (S : RExpr (Formula L α)) : CFormula α :=
  formulaStar (rexprToFormula S)

/-- Definitional expansion of `rexprStar`. -/
lemma rexprStar_def {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}
    (S : RExpr (Formula L α)) : rexprStar S = formulaStar (rexprToFormula S) := rfl

/-- Evaluation of `formulaStar` on an atomic formula. -/
@[simp, grind =] theorem formulaStar_atom {L : KutscheraLanguage.{u}} {α : Type v} (p : α) :
    formulaStar (L := L) (.atom p) = .atom p := rfl

end TranslationDefinitions

/-! ### Exact Equivalence (Lemma 1) and Conservative Extension (Theorem 6.3) -/

section LemmaAndConservativeExtension

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

/-- Evaluation of `formulaStar` on strong negation ${\sim} A$. -/
@[simp, grind =] theorem formulaStar_neg (A : Formula L α) :
    formulaStar A.neg = .neg (formulaStar A) := by
  have h := formulaStar_conn (L := L) (α := α) HasConnexiveBase.neg ![A]
  rw [HasConnexiveBase.schema_neg] at h
  exact h

/-- Evaluation of `formulaStar` on conjunction $A \wedge B$. -/
@[simp, grind =] theorem formulaStar_conj (A B : Formula L α) :
    formulaStar (A.conj B) = .conj (formulaStar A) (formulaStar B) := by
  have h := formulaStar_conn (L := L) (α := α) HasConnexiveBase.conj ![A, B]
  rw [HasConnexiveBase.schema_conj] at h
  exact h

/-- Evaluation of `formulaStar` on disjunction $A \vee B$. -/
@[simp, grind =] theorem formulaStar_disj (A B : Formula L α) :
    formulaStar (A.disj B) = .disj (formulaStar A) (formulaStar B) := by
  have h := formulaStar_conn (L := L) (α := α) HasConnexiveBase.disj ![A, B]
  rw [HasConnexiveBase.schema_disj] at h
  exact h

/-- Evaluation of `formulaStar` on implication $A \rightarrow B$. -/
@[simp, grind =] theorem formulaStar_imp (A B : Formula L α) :
    formulaStar (A.imp B) = .imp (formulaStar A) (formulaStar B) := by
  have h := formulaStar_conn (L := L) (α := α) HasConnexiveBase.imp ![A, B]
  rw [HasConnexiveBase.schema_imp] at h
  exact h

/-- Evaluation of `formulaStar` on `Formula.foldConj1`. -/
@[simp, grind =] theorem formulaStar_foldConj1 (x : Formula L α) (xs : List (Formula L α)) :
    formulaStar (Formula.foldConj1 x xs) = cFoldConj1 (formulaStar x) (xs.map formulaStar) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Evaluation of `formulaStar` on `Formula.foldDisj1`. -/
@[simp, grind =] theorem formulaStar_foldDisj1 (x : Formula L α) (xs : List (Formula L α)) :
    formulaStar (Formula.foldDisj1 x xs) = cFoldDisj1 (formulaStar x) (xs.map formulaStar) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- `formulaStar` is an exact left inverse to `CFormula.toFormula`. -/
@[simp, grind =] theorem formulaStar_toFormula (C : CFormula α) :
    formulaStar (C.toFormula (L := L)) = C := by
  induction C with
  | atom => rfl
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- On any formula `A` in the $\mathtt{C}$-fragment, `(formulaStar A).toFormula = A`. -/
theorem toFormula_formulaStar_of_isCFragment {A : Formula L α} (h : A.IsCFragment) :
    (formulaStar A).toFormula (L := L) = A := by
  obtain ⟨C, rfl⟩ := (isCFragment_iff_exists_cFormula A).mp h
  rw [formulaStar_toFormula]

/-- Evaluation of `rexprStar` on a positive formula. -/
@[simp, grind =] theorem rexprStar_form_pos (A : Formula L α) :
    rexprStar (.form .pos A) = formulaStar A := rfl

/-- Evaluation of `rexprStar` on a negated formula. -/
@[simp, grind =] theorem rexprStar_form_neg (A : Formula L α) :
    rexprStar (.form .neg A) = .neg (formulaStar A) := by
  simp [rexprStar_def]

/-- Evaluation of `rexprStar` on a positive sequent with empty antecedent. -/
@[simp, grind =] theorem rexprStar_seq_pos_nil (succ : RExpr (Formula L α)) :
    rexprStar (.seq .pos [] succ) = rexprStar succ := by
  simp [rexprStar_def]

/-- Evaluation of `rexprStar` on a positive sequent with nonempty antecedent. -/
@[simp, grind =] theorem rexprStar_seq_pos_cons (u : RExpr (Formula L α))
    (us : List (RExpr (Formula L α))) (succ : RExpr (Formula L α)) :
    rexprStar (.seq .pos (u :: us) succ) =
      .imp (cFoldConj1 (rexprStar u) (us.map rexprStar)) (rexprStar succ) := by
  simp [rexprStar_def]
  rfl

/-- Evaluation of `rexprStar` on a negated sequent. -/
@[simp, grind =] theorem rexprStar_seq_neg (ante : List (RExpr (Formula L α)))
    (succ : RExpr (Formula L α)) :
    rexprStar (.seq .neg ante succ) = .neg (rexprStar (.seq .pos ante succ)) := by
  simp [rexprStar_def]

private theorem formulaStar_seqToFormula :
    ∀ (ante : List (Formula L α)) (succ : Formula L α),
      formulaStar (seqToFormula ante succ) =
        cSeqToCFormula (ante.map formulaStar) (formulaStar succ)
  | [], _ => rfl
  | _ :: _, _ => by simp

private theorem rexprStar_map {n : ℕ} (args : Fin n → Formula L α) :
    ∀ (S : RExpr (Fin n)),
      rexprStar (S.map args) = (cRexprToCFormula S).subst (fun i ↦ formulaStar (args i))
  | .form .pos _ => rfl
  | .form .neg _ => by simp
  | .seq .pos ante succ => by
      rw [RExpr.map_seq, rexprStar_def, rexprToFormula_seq_pos, formulaStar_seqToFormula,
        cRexprToCFormula_seq_pos, cSeqToCFormula_subst]
      simp only [List.map_map, Function.comp_def]
      congr 1
      · refine List.map_congr_left fun U _ ↦ rexprStar_map args U
      · exact rexprStar_map args succ
  | .seq .neg ante succ => by
      rw [RExpr.map_seq, rexprStar_seq_neg, rexprStar_def, rexprToFormula_seq_pos,
        formulaStar_seqToFormula, cRexprToCFormula_seq_neg, CFormula.subst,
        cSeqToCFormula_subst]
      congr 1
      simp only [List.map_map, Function.comp_def]
      congr 1
      · refine List.map_congr_left fun U hU ↦ rexprStar_map args U
      · exact rexprStar_map args succ
termination_by S => S.rDegree
decreasing_by
  all_goals simp [RExpr.rDegree]
  · have hDeg := RExpr.rDegree_le_rDegreeList ‹_›
    omega
  · omega
  · have hDeg := RExpr.rDegree_le_rDegreeList ‹_›
    omega
  · omega

private theorem schemaDefiningCFormula_subst_toFormula {n : ℕ} (sch : ConnectiveSchema n)
    (σ : Fin n → CFormula α) :
    ((schemaDefiningCFormula sch).subst σ).toFormula (L := L) =
      schemaDefiningFormula sch (fun i ↦ (σ i).toFormula) := by
  rw [schemaDefiningCFormula_eq, cFoldDisjNE_subst, cFoldDisjNE_toFormula,
    schemaDefiningFormula_eq]
  congr 1
  rw [map_mapBranches, map_mapBranches]
  refine mapBranches_congr _ _ fun b _ hb ↦ ?_
  rw [cFoldConjNE_subst, cFoldConjNE_toFormula, branchFormula_eq]
  congr 1
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun S _ ↦ cRexprToCFormula_subst_toFormula σ S

private theorem formulaStar_conn_eq {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    formulaStar (.conn c args) =
      cFoldDisjNE
        (mapBranches
          (fun b hb ↦ cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
            (mt List.map_eq_nil_iff.mp hb))
          (L.schema c).branches (L.schema c).premises_ne_nil)
        (mapBranches_ne_nil _ (L.schema c).branches_ne_nil _) := by
  rw [formulaStar_conn, schemaDefiningCFormula_eq, cFoldDisjNE_subst]
  congr 1
  rw [map_mapBranches]
  refine mapBranches_congr _ _ fun b _ hb ↦ ?_
  rw [cFoldConjNE_subst]
  congr 1
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun S _ ↦ (rexprStar_map args S).symm

private theorem strictEquiv_conj {A₁ A₂ B₁ B₂ : Formula L α}
    (hA : StrictEquiv L (.form .pos A₁) (.form .pos A₂))
    (hB : StrictEquiv L (.form .pos B₁) (.form .pos B₂)) :
    StrictEquiv L (.form .pos (A₁.conj B₁)) (.form .pos (A₂.conj B₂)) := by
  refine StrictEquivIn.conn HasConnexiveBase.conj fun i ↦ ?_
  match i with
  | ⟨0, _⟩ => exact hA
  | ⟨1, _⟩ => exact hB

private theorem strictEquiv_disj {A₁ A₂ B₁ B₂ : Formula L α}
    (hA : StrictEquiv L (.form .pos A₁) (.form .pos A₂))
    (hB : StrictEquiv L (.form .pos B₁) (.form .pos B₂)) :
    StrictEquiv L (.form .pos (A₁.disj B₁)) (.form .pos (A₂.disj B₂)) := by
  refine StrictEquivIn.conn HasConnexiveBase.disj fun i ↦ ?_
  match i with
  | ⟨0, _⟩ => exact hA
  | ⟨1, _⟩ => exact hB

private theorem strictEquiv_foldConjNE :
    ∀ {l₁ l₂ : List (Formula L α)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      List.Forall₂ (fun A B ↦ StrictEquiv L (.form .pos A) (.form .pos B)) l₁ l₂ →
      StrictEquiv L (.form .pos (foldConjNE l₁ h₁)) (.form .pos (foldConjNE l₂ h₂))
  | [], _, h₁, _, _ => absurd rfl h₁
  | _, [], _, h₂, _ => absurd rfl h₂
  | [x], [y], _, _, .cons hxy .nil => hxy
  | [_], _ :: _ :: _, _, _, .cons _ h => by cases h
  | _ :: _ :: _, [_], _, _, .cons _ h => by cases h
  | x₁ :: y₁ :: r₁, x₂ :: y₂ :: r₂, _, _, .cons hxy hRest =>
      strictEquiv_conj hxy
        (strictEquiv_foldConjNE (List.cons_ne_nil y₁ r₁) (List.cons_ne_nil y₂ r₂) hRest)

private theorem strictEquiv_foldDisjNE :
    ∀ {l₁ l₂ : List (Formula L α)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      List.Forall₂ (fun A B ↦ StrictEquiv L (.form .pos A) (.form .pos B)) l₁ l₂ →
      StrictEquiv L (.form .pos (foldDisjNE l₁ h₁)) (.form .pos (foldDisjNE l₂ h₂))
  | [], _, h₁, _, _ => absurd rfl h₁
  | _, [], _, h₂, _ => absurd rfl h₂
  | [x], [y], _, _, .cons hxy .nil => hxy
  | [_], _ :: _ :: _, _, _, .cons _ h => by cases h
  | _ :: _ :: _, [_], _, _, .cons _ h => by cases h
  | x₁ :: y₁ :: r₁, x₂ :: y₂ :: r₂, _, _, .cons hxy hRest =>
      strictEquiv_disj hxy
        (strictEquiv_foldDisjNE (List.cons_ne_nil y₁ r₁) (List.cons_ne_nil y₂ r₂) hRest)

private theorem forall₂_map {β γ δ : Type*} {R : γ → δ → Prop} (f : β → γ) (g : β → δ)
    (h : ∀ x, R (f x) (g x)) : ∀ l : List β, List.Forall₂ R (l.map f) (l.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (forall₂_map f g h xs)

private theorem forall₂_mapBranches {β γ δ : Type*} {R : γ → δ → Prop}
    (f : ∀ b : List β, b ≠ [] → γ) (g : ∀ b : List β, b ≠ [] → δ)
    (h : ∀ (b : List β) (hb : b ≠ []), R (f b hb) (g b hb)) :
    ∀ (bs : List (List β)) (hbs : ∀ b ∈ bs, b ≠ []),
      List.Forall₂ R (mapBranches f bs hbs) (mapBranches g bs hbs)
  | [], _ => .nil
  | b :: bs, hbs =>
      .cons (h b (hbs b List.mem_cons_self))
        (forall₂_mapBranches f g h bs (fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')))

private theorem strictEquiv_connDefiningFormula {n : ℕ} (c : L.Conn n)
    {f g : Fin n → Formula L α}
    (hArgs : ∀ i, StrictEquiv L (.form .pos (f i)) (.form .pos (g i))) :
    StrictEquiv L (.form .pos (connDefiningFormula c f))
      (.form .pos (connDefiningFormula c g)) := by
  simp only [connDefiningFormula_def, schemaDefiningFormula_eq]
  refine strictEquiv_foldDisjNE _ _ (forall₂_mapBranches _ _ (fun b hb ↦ ?_) _ _)
  simp only [branchFormula_eq]
  refine strictEquiv_foldConjNE _ _ (forall₂_map _ _ (fun S ↦ ?_) b)
  exact (theorem_substitution4 (S.map f)).trans
    ((StrictEquivIn.map hArgs S).trans (theorem_substitution4 (S.map g)).symm)

/-- Every formula `A` over `L` is strictly equivalent in $\texttt{SC}_\infty$ to
`(formulaStar A).toFormula`. -/
theorem strictEquiv_formulaStar :
    ∀ (A : Formula L α), StrictEquiv L (.form .pos A) (.form .pos (formulaStar A).toFormula)
  | .atom p => StrictEquivIn.refl [] (.form .pos (.atom p))
  | .conn c args => by
      have h1 := theorem_substitution5 c args
      have h2 := strictEquiv_connDefiningFormula c (fun i ↦ strictEquiv_formulaStar (args i))
      have hEq : (formulaStar (.conn c args)).toFormula (L := L) =
          connDefiningFormula c (fun i ↦ (formulaStar (args i)).toFormula) := by
        rw [formulaStar_conn, connDefiningFormula_def]
        exact schemaDefiningCFormula_subst_toFormula (L.schema c) (fun i ↦ formulaStar (args i))
      rw [hEq]
      exact h1.trans h2

/-- Every $R$-expression `S` over `L` is strictly equivalent in $\texttt{SC}_\infty$ to
`(rexprStar S).toFormula`. -/
theorem strictEquiv_rexprStar (S : RExpr (Formula L α)) :
    StrictEquiv L (.form .pos (rexprStar S).toFormula) S :=
  (strictEquiv_formulaStar (rexprToFormula S)).symm.trans (theorem_substitution4 S)

omit [HasConnexiveBase L] in
private theorem scInfProves_replace_ctx_and_succ
    {Δ₁ Δ₂ : List (RExpr (Formula L α))} {T₁ T₂ : RExpr (Formula L α)}
    (hCtx : List.Forall₂ (fun U V ↦ SCInfProves L [U] V) Δ₁ Δ₂)
    (hSucc : SCInfProves L [T₁] T₂) (hDeriv : SCInfProves L Δ₂ T₁) :
    SCInfProves L Δ₁ T₂ := by
  have h1 : SCInfProves L Δ₂ T₂ :=
    SCInfProves.cut hDeriv
      (SCInfProves.weaken (fun _ hx ↦ List.mem_singleton.mp hx ▸ List.mem_cons_self) hSucc)
  have h2 : SCInfProves L (Δ₂ ++ Δ₁) T₂ := SCInfProves.append_right Δ₁ h1
  refine SCInfProves.cut_list (fun V hV ↦ ?_) h2
  clear h1 h2 hDeriv hSucc
  induction hCtx with
  | nil => nomatch hV
  | @cons u₁ u₂ r₁ r₂ hu _ ih =>
      rcases List.mem_cons.mp hV with rfl | hV'
      · exact SCInfProves.weaken
          (fun _ hx ↦ List.mem_singleton.mp hx ▸ List.mem_cons_self) hu
      · exact SCInfProves.weaken (fun _ hx ↦ List.mem_cons_of_mem u₁ hx) (ih hV')

/-- Equivalence in $\texttt{SC}_\infty$ between $\Delta \vdash S$ and its star-translated formula
sequent $\Delta^* \vdash S^*$. -/
theorem scInfProves_iff_rexprStar_toFormula (Δ : List (RExpr (Formula L α)))
    (S : RExpr (Formula L α)) :
    SCInfProves L Δ S ↔
      SCInfProves L (Δ.map (fun U ↦ .form .pos (rexprStar U).toFormula))
        (.form .pos (rexprStar S).toFormula) := by
  constructor
  · intro h
    refine scInfProves_replace_ctx_and_succ
      (forall₂_map (fun U : RExpr (Formula L α) ↦ RExpr.form .pos (rexprStar U).toFormula)
        (fun U ↦ U) (fun U ↦ (strictEquiv_rexprStar U).1.1) Δ)
      (strictEquiv_rexprStar S).2.1 ?_
    simpa only [List.map_id'] using h
  · intro h
    have h1 := scInfProves_replace_ctx_and_succ
      (forall₂_map (fun U ↦ U)
        (fun U : RExpr (Formula L α) ↦ RExpr.form .pos (rexprStar U).toFormula)
        (fun U ↦ (strictEquiv_rexprStar U).2.1) Δ)
      (strictEquiv_rexprStar S).1.1 h
    simpa only [List.map_id'] using h1

private theorem neg_pos_of_pos_neg {Δ : List (RExpr (Formula L α))} {A : Formula L α}
    (h : SCInfProves L Δ (.form .pos A.neg)) : SCInfProves L Δ (.form .neg A) :=
  SCInfProves.cut h (SCInfProves.negL (SCInfProves.mem_ctx List.mem_cons_self))

private theorem neg_pos_intro_left {Δ : List (RExpr (Formula L α))} {A : Formula L α}
    {T : RExpr (Formula L α)} (h : SCInfProves L (.form .pos A.neg :: Δ) T) :
    SCInfProves L (.form .neg A :: Δ) T :=
  SCInfProves.cut (SCInfProves.negR (SCInfProves.mem_ctx List.mem_cons_self))
    (SCInfProves.weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right
      (List.mem_cons_of_mem (RExpr.form .neg A)))) h)

private theorem g3cDeriv_to_scInf :
    ∀ {Γ : List (CFormula α)} {C : CFormula α},
      G3CDeriv Γ C →
      SCInfProves L (Γ.map (fun B ↦ RExpr.form .pos B.toFormula)) (.form .pos C.toFormula)
  | _, _, .rf p hp =>
      SCInfProves.mem_ctx (List.mem_map.mpr ⟨.atom p, hp.mem_iff.mpr List.mem_cons_self, rfl⟩)
  | _, _, .rfNeg p hp =>
      SCInfProves.mem_ctx
        (List.mem_map.mpr ⟨.neg (.atom p), hp.mem_iff.mpr List.mem_cons_self, rfl⟩)
  | _, _, .andR d₁ d₂ =>
      SCInfProves.conjR (g3cDeriv_to_scInf d₁) (g3cDeriv_to_scInf d₂)
  | _, _, .andL _ _ hM d =>
      SCInfProves.perm (hM.symm.map _) (SCInfProves.conjL (g3cDeriv_to_scInf d))
  | _, _, .orR1 (B := B) d =>
      SCInfProves.disjR1 B.toFormula (g3cDeriv_to_scInf d)
  | _, _, .orR2 (A := A) d =>
      SCInfProves.disjR2 A.toFormula (g3cDeriv_to_scInf d)
  | _, _, .orL _ _ hM d₁ d₂ =>
      SCInfProves.perm (hM.symm.map _)
        (SCInfProves.disjL (g3cDeriv_to_scInf d₁) (g3cDeriv_to_scInf d₂))
  | _, _, .impR d =>
      SCInfProves.impRStar (g3cDeriv_to_scInf d)
  | _, _, .impL _ _ hM d₁ d₂ =>
      SCInfProves.perm (hM.symm.map _) (SCInfProves.cl _
        (SCInfProves.impLStar (g3cDeriv_to_scInf d₁)
          (SCInfProves.perm (List.Perm.swap _ _ _)
            (SCInfProves.wl _ (g3cDeriv_to_scInf d₂)))))
  | _, _, .negNegR d =>
      SCInfProves.negR (SCInfProves.negNegR' (g3cDeriv_to_scInf d))
  | _, _, .negNegL _ hM d =>
      SCInfProves.perm (hM.symm.map _)
        (SCInfProves.negL (SCInfProves.negNegL' (g3cDeriv_to_scInf d)))
  | _, _, .negAndR1 (B := B) d =>
      SCInfProves.negR
        (SCInfProves.negConjR1 B.toFormula (neg_pos_of_pos_neg (g3cDeriv_to_scInf d)))
  | _, _, .negAndR2 (A := A) d =>
      SCInfProves.negR
        (SCInfProves.negConjR2 A.toFormula (neg_pos_of_pos_neg (g3cDeriv_to_scInf d)))
  | _, _, .negAndL _ _ hM d₁ d₂ =>
      SCInfProves.perm (hM.symm.map _)
        (SCInfProves.negL (SCInfProves.negConjL
          (neg_pos_intro_left (g3cDeriv_to_scInf d₁))
          (neg_pos_intro_left (g3cDeriv_to_scInf d₂))))
  | _, _, .negOrR d₁ d₂ =>
      SCInfProves.negR (SCInfProves.negDisjR
        (neg_pos_of_pos_neg (g3cDeriv_to_scInf d₁))
        (neg_pos_of_pos_neg (g3cDeriv_to_scInf d₂)))
  | _, _, .negOrL _ _ hM d =>
      SCInfProves.perm (hM.symm.map _)
        (SCInfProves.negL (SCInfProves.negDisjL (neg_pos_intro_left
          (SCInfProves.perm (List.Perm.swap _ _ _)
            (neg_pos_intro_left (SCInfProves.perm (List.Perm.swap _ _ _)
              (g3cDeriv_to_scInf d)))))))
  | _, _, .negImpR d =>
      SCInfProves.negR (SCInfProves.negImpRStar (neg_pos_of_pos_neg (g3cDeriv_to_scInf d)))
  | _, _, .negImpL _ _ hM d₁ d₂ =>
      SCInfProves.perm (hM.symm.map _) (SCInfProves.cl _
        (SCInfProves.negL (SCInfProves.negImpLStar
          (g3cDeriv_to_scInf d₁)
          (SCInfProves.perm (List.Perm.swap _ _ _)
            (SCInfProves.wl _ (neg_pos_intro_left (g3cDeriv_to_scInf d₂)))))))

private theorem g3c_cFoldConj1_left {Γ' : List (CFormula α)} {C : CFormula α} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      cFoldConj1 x xs ∈ Γ' → G3CProves (x :: xs ++ Γ') C → G3CProves Γ' C
  | x, [], hMem, hPrem =>
      G3CProves.weaken (fun _ hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hMem) fun h ↦ h) hPrem
  | x, y :: ys, hMem, hPrem => by
      have ih := g3c_cFoldConj1_left y ys (List.mem_cons_of_mem x List.mem_cons_self)
        (G3CProves.weaken (fun _ hx ↦ by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto) hPrem)
      rcases ih with ⟨d'⟩
      exact G3CProves.contract_mem hMem ⟨.andL x (cFoldConj1 y ys) (.refl _) d'⟩

private theorem g3c_cFoldConj1_right {Γ' : List (CFormula α)} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      G3CProves Γ' x → (∀ y ∈ xs, G3CProves Γ' y) → G3CProves Γ' (cFoldConj1 x xs)
  | _, [], hx, _ => hx
  | x, y :: ys, ⟨dx⟩, hxs => by
      rcases g3c_cFoldConj1_right y ys (hxs y List.mem_cons_self)
        (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)) with ⟨dRest⟩
      exact ⟨.andR dx dRest⟩

private theorem g3c_cFoldDisj1_right_of_mem {Γ' : List (CFormula α)} {D : CFormula α} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      D ∈ x :: xs → G3CProves Γ' D → G3CProves Γ' (cFoldDisj1 x xs)
  | _, [], hMem, hD => by
      rw [List.mem_singleton] at hMem
      subst hMem
      exact hD
  | x, y :: ys, hMem, ⟨dD⟩ => by
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · exact ⟨.orR1 dD⟩
      · rcases g3c_cFoldDisj1_right_of_mem y ys hMem' ⟨dD⟩ with ⟨dRest⟩
        exact ⟨.orR2 dRest⟩

private theorem g3c_cFoldDisj1_left {Γ' : List (CFormula α)} {C : CFormula α} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      (∀ y ∈ x :: xs, G3CProves (y :: Γ') C) → G3CProves (cFoldDisj1 x xs :: Γ') C
  | x, [], hAll => hAll x List.mem_cons_self
  | x, y :: ys, hAll => by
      rcases hAll x List.mem_cons_self with ⟨dx⟩
      rcases g3c_cFoldDisj1_left y ys (fun z hz ↦ hAll z (List.mem_cons_of_mem x hz)) with ⟨dRest⟩
      exact ⟨.orL x (cFoldDisj1 y ys) (.refl _) dx dRest⟩

private theorem g3c_neg_cFoldConj1_right_of_mem {Γ' : List (CFormula α)} {D : CFormula α} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      D ∈ x :: xs → G3CProves Γ' (.neg D) → G3CProves Γ' (.neg (cFoldConj1 x xs))
  | _, [], hMem, hD => by
      rw [List.mem_singleton] at hMem
      subst hMem
      exact hD
  | x, y :: ys, hMem, ⟨dD⟩ => by
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · exact ⟨.negAndR1 dD⟩
      · rcases g3c_neg_cFoldConj1_right_of_mem y ys hMem' ⟨dD⟩ with ⟨dRest⟩
        exact ⟨.negAndR2 dRest⟩

private theorem g3c_neg_cFoldDisj1_right {Γ' : List (CFormula α)} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      (∀ y ∈ x :: xs, G3CProves Γ' (.neg y)) → G3CProves Γ' (.neg (cFoldDisj1 x xs))
  | x, [], hAll => hAll x List.mem_cons_self
  | x, y :: ys, hAll => by
      rcases hAll x List.mem_cons_self with ⟨dx⟩
      rcases g3c_neg_cFoldDisj1_right y ys
        (fun z hz ↦ hAll z (List.mem_cons_of_mem x hz)) with ⟨dRest⟩
      exact ⟨.negOrR dx dRest⟩

private theorem g3c_neg_cFoldDisj1_left {Γ' : List (CFormula α)} {C : CFormula α} :
    ∀ (x : CFormula α) (xs : List (CFormula α)),
      G3CProves (.neg x :: xs.map CFormula.neg ++ Γ') C →
      G3CProves (.neg (cFoldDisj1 x xs) :: Γ') C
  | _, [], hPrem => hPrem
  | x, y :: ys, hPrem => by
      have hPrem' : G3CProves (.neg y :: ys.map CFormula.neg ++ (.neg x :: Γ')) C :=
        G3CProves.weaken (fun _ hx ↦ by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto) hPrem
      rcases g3c_neg_cFoldDisj1_left y ys hPrem' with ⟨dRest⟩
      exact ⟨.negOrL x (cFoldDisj1 y ys) (.refl _) (dRest.perm (List.Perm.swap _ _ _))⟩

private theorem g3c_neg_rexprStar_of_refute {Γ' : List (CFormula α)} (S : RExpr (Formula L α)) :
    G3CProves Γ' (rexprStar S.refute) → G3CProves Γ' (.neg (rexprStar S)) := by
  cases S with
  | form p A =>
      cases p with
      | pos => simp
      | neg => rintro ⟨d⟩; simpa only [rexprStar_form_neg] using ⟨.negNegR d⟩
  | seq p ante succ =>
      cases p with
      | pos => simp
      | neg => rintro ⟨d⟩; simpa only [rexprStar_seq_neg] using ⟨.negNegR d⟩

private theorem g3c_neg_rexprStar_head_of_refute {Γ' : List (CFormula α)} {C : CFormula α}
    (S : RExpr (Formula L α)) :
    G3CProves (rexprStar S.refute :: Γ') C → G3CProves (.neg (rexprStar S) :: Γ') C := by
  cases S with
  | form p A =>
      cases p with
      | pos => simp
      | neg =>
          rintro ⟨d⟩
          simpa only [rexprStar_form_neg] using ⟨.negNegL _ (.refl _) d⟩
  | seq p ante succ =>
      cases p with
      | pos => simp
      | neg =>
          rintro ⟨d⟩
          simpa only [rexprStar_seq_neg] using ⟨.negNegL _ (.refl _) d⟩

private theorem g3c_neg_branch_single {n : ℕ} (args : Fin n → Formula L α)
    {C : CFormula α} :
    ∀ (b : List (RExpr (Fin n))) (hb : b ≠ []) (Γ' : List (CFormula α)),
      .neg (cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
        (mt List.map_eq_nil_iff.mp hb)) ∈ Γ' →
      (∀ S ∈ b, G3CProves (.neg (rexprStar (S.map args)) :: Γ') C) →
      G3CProves Γ' C
  | [], hb, _, _, _ => absurd rfl hb
  | [S], _, Γ', hMem, hLeaf =>
      G3CProves.weaken (fun _ hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hMem) fun h ↦ h)
        (hLeaf S List.mem_cons_self)
  | S₁ :: S₂ :: rest, _, Γ', hMem, hLeaf => by
      have hMem' : .neg (.conj (rexprStar (S₁.map args))
          (cFoldConjNE ((S₂ :: rest).map fun S ↦ rexprStar (S.map args))
            (mt List.map_eq_nil_iff.mp (List.cons_ne_nil S₂ rest)))) ∈ Γ' := hMem
      rcases hLeaf S₁ List.mem_cons_self with ⟨d₁⟩
      rcases g3c_neg_branch_single args (S₂ :: rest) (List.cons_ne_nil S₂ rest)
          (.neg (cFoldConjNE ((S₂ :: rest).map fun S ↦ rexprStar (S.map args))
            (mt List.map_eq_nil_iff.mp (List.cons_ne_nil S₂ rest))) :: Γ')
          List.mem_cons_self
          (fun S hS ↦ G3CProves.weaken (fun _ hx ↦ (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ List.mem_cons_self)
            (fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            (hLeaf S (List.mem_cons_of_mem S₁ hS))) with ⟨d₂⟩
      exact G3CProves.contract_mem hMem' ⟨.negAndL _ _ (.refl _) d₁ d₂⟩

private theorem g3c_neg_branches_all {n : ℕ} (args : Fin n → Formula L α) {C : CFormula α} :
    ∀ (bs : List (List (RExpr (Fin n)))) (hNe : ∀ b ∈ bs, b ≠ [])
      (Γ' : List (CFormula α)),
      (∀ (b : List (RExpr (Fin n))) (hb : b ∈ bs),
        .neg (cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
          (mt List.map_eq_nil_iff.mp (hNe b hb))) ∈ Γ') →
      (∀ choice ∈ branchChoices (bs.map (List.map fun S ↦ (S.map args).refute)),
        G3CProves (choice.map rexprStar ++ Γ') C) →
      G3CProves Γ' C
  | [], _, Γ', _, hLeaf => hLeaf [] List.mem_cons_self
  | b :: rest, hNe, Γ', hBs, hLeaf => by
      have hbNe : b ≠ [] := hNe b List.mem_cons_self
      refine g3c_neg_branch_single args b hbNe Γ' (hBs b List.mem_cons_self) fun S hS ↦ ?_
      refine g3c_neg_rexprStar_head_of_refute (S.map args) ?_
      refine g3c_neg_branches_all args rest (fun b' hb' ↦ hNe b' (List.mem_cons_of_mem b hb'))
        (rexprStar (S.map args).refute :: Γ')
        (fun b' hb' ↦ List.mem_cons_of_mem _ (hBs b' (List.mem_cons_of_mem b hb')))
        fun c₀ hc₀ ↦ ?_
      have hU : (S.map args).refute ∈ b.map (fun S ↦ (S.map args).refute) :=
        List.mem_map.mpr ⟨S, hS, rfl⟩
      exact G3CProves.weaken (fun _ hx ↦ by
        simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
        tauto)
        (hLeaf ((S.map args).refute :: c₀)
          (mem_branchChoices_cons.mpr ⟨_, hU, c₀, hc₀, rfl⟩))

private theorem scInfDeriv_to_g3c_liPos {Γ Δ : List (RExpr (Formula L α))}
    {S T : RExpr (Formula L α)}
    (ihΔ : ∀ U ∈ Δ, G3CProves (Γ.map rexprStar) (rexprStar U))
    (ihS : G3CProves (rexprStar S :: Γ.map rexprStar) (rexprStar T)) :
    G3CProves (rexprStar (.seq .pos Δ S) :: Γ.map rexprStar) (rexprStar T) := by
  cases Δ with
  | nil => simpa using ihS
  | cons u us =>
      rw [rexprStar_seq_pos_cons]
      have hAnte : G3CProves
          (.imp (cFoldConj1 (rexprStar u) (us.map rexprStar)) (rexprStar S) :: Γ.map rexprStar)
          (cFoldConj1 (rexprStar u) (us.map rexprStar)) := by
        refine g3c_cFoldConj1_right (rexprStar u) (us.map rexprStar) ?_ (fun y hy ↦ ?_)
        · exact G3CProves.weaken_cons _ (ihΔ u List.mem_cons_self)
        · rcases List.mem_map.mp hy with ⟨V, hV, rfl⟩
          exact G3CProves.weaken_cons _ (ihΔ V (List.mem_cons_of_mem u hV))
      rcases hAnte with ⟨dAnte⟩
      rcases ihS with ⟨dSucc⟩
      exact ⟨.impL _ _ (.refl _) dAnte dSucc⟩

private theorem scInfDeriv_to_g3c_liNeg {Δ Γ : List (RExpr (Formula L α))}
    {S T : RExpr (Formula L α)}
    (ihΓ : ∀ U ∈ Γ, G3CProves (Δ.map rexprStar) (rexprStar U))
    (ihS : G3CProves (rexprStar S.refute :: Δ.map rexprStar) (rexprStar T)) :
    G3CProves (rexprStar (.seq .neg Γ S) :: Δ.map rexprStar) (rexprStar T) := by
  have ihS' := g3c_neg_rexprStar_head_of_refute S ihS
  cases Γ with
  | nil =>
      rw [rexprStar_seq_neg, rexprStar_seq_pos_nil]
      exact ihS'
  | cons u us =>
      rw [rexprStar_seq_neg, rexprStar_seq_pos_cons]
      have hAnte : G3CProves
          (.neg (.imp (cFoldConj1 (rexprStar u) (us.map rexprStar)) (rexprStar S)) ::
            Δ.map rexprStar)
          (cFoldConj1 (rexprStar u) (us.map rexprStar)) := by
        refine g3c_cFoldConj1_right (rexprStar u) (us.map rexprStar) ?_ (fun y hy ↦ ?_)
        · exact G3CProves.weaken_cons _ (ihΓ u List.mem_cons_self)
        · rcases List.mem_map.mp hy with ⟨V, hV, rfl⟩
          exact G3CProves.weaken_cons _ (ihΓ V (List.mem_cons_of_mem u hV))
      rcases hAnte with ⟨dAnte⟩
      rcases ihS' with ⟨dSucc⟩
      exact ⟨.negImpL _ _ (.refl _) dAnte dSucc⟩

private theorem formulaStar_conn_fold {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    ∃ d ds,
      mapBranches (fun b hb ↦ cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
        (mt List.map_eq_nil_iff.mp hb)) (L.schema c).branches
        (L.schema c).premises_ne_nil = d :: ds ∧
      formulaStar (.conn c args) = cFoldDisj1 d ds := by
  rw [formulaStar_conn_eq]
  exact cFoldDisjNE_eq_cFoldDisj1
    (mapBranches_ne_nil
      (fun b hb ↦ cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
        (mt List.map_eq_nil_iff.mp hb))
      (L.schema c).branches_ne_nil (L.schema c).premises_ne_nil)

private theorem scInfDeriv_to_g3c_introPosL {Δ : List (RExpr (Formula L α))} {n : ℕ}
    (c : L.Conn n) (args : Fin n → Formula L α) {T : RExpr (Formula L α)}
    (ihBranches : ∀ b ∈ (L.schema c).branches,
      G3CProves (b.map (fun S ↦ rexprStar (S.map args)) ++ Δ.map rexprStar) (rexprStar T)) :
    G3CProves (rexprStar (.form .pos (.conn c args)) :: Δ.map rexprStar) (rexprStar T) := by
  rw [rexprStar_form_pos]
  obtain ⟨d, ds, hL, hFoldD⟩ := formulaStar_conn_fold c args
  rw [hFoldD]
  refine g3c_cFoldDisj1_left d ds fun y hy ↦ ?_
  have hyMap :
      y ∈ mapBranches (fun b hb ↦ cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
        (mt List.map_eq_nil_iff.mp hb)) (L.schema c).branches
        (L.schema c).premises_ne_nil := hL ▸ hy
  rcases (mem_mapBranches _ (L.schema c).premises_ne_nil).mp hyMap with ⟨b, hb, hne, rfl⟩
  obtain ⟨k, ks, hB, hFoldK⟩ := cFoldConjNE_eq_cFoldConj1 (mt List.map_eq_nil_iff.mp hne)
  rw [hFoldK]
  refine g3c_cFoldConj1_left k ks List.mem_cons_self ?_
  exact G3CProves.weaken (fun _ hx ↦ by
    have hEq : k :: ks = b.map (fun S ↦ rexprStar (S.map args)) := hB.symm
    rcases List.mem_append.mp hx with hx' | hx'
    · rw [← hEq] at hx'
      rcases List.mem_cons.mp hx' with rfl | hx''
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem k (List.mem_append_left _ hx'')
    · exact List.mem_cons_of_mem k (List.mem_append_right _
        (List.mem_cons_of_mem _ hx'))) (ihBranches b hb)

private theorem scInfDeriv_to_g3c_introNegL {Δ : List (RExpr (Formula L α))} {n : ℕ}
    (c : L.Conn n) (args : Fin n → Formula L α) {T : RExpr (Formula L α)}
    (ihChoices : ∀ choice ∈ branchChoices (negSchemaBranches c args),
      G3CProves (choice.map rexprStar ++ Δ.map rexprStar) (rexprStar T)) :
    G3CProves (rexprStar (.form .neg (.conn c args)) :: Δ.map rexprStar) (rexprStar T) := by
  rw [rexprStar_form_neg]
  obtain ⟨d, ds, hL, hFoldD⟩ := formulaStar_conn_fold c args
  rw [hFoldD]
  refine g3c_neg_cFoldDisj1_left d ds ?_
  refine g3c_neg_branches_all args (L.schema c).branches (L.schema c).premises_ne_nil
    (.neg d :: ds.map CFormula.neg ++ Δ.map rexprStar) (fun b hb ↦ ?_)
    fun choice hc ↦ ?_
  · have hMemPmap : cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
        (mt List.map_eq_nil_iff.mp ((L.schema c).premises_ne_nil b hb)) ∈ d :: ds := by
      rw [← hL, mem_mapBranches]
      exact ⟨b, hb, (L.schema c).premises_ne_nil b hb, rfl⟩
    rcases List.mem_cons.mp hMemPmap with hEq | hInDs
    · rw [hEq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hInDs))
  · exact G3CProves.weaken (fun _ hx ↦ by
      rcases List.mem_append.mp hx with hx' | hx'
      · exact List.mem_append_left _ hx'
      · exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ hx'))) (ihChoices choice hc)

private theorem scInfDeriv_to_g3c :
    ∀ {Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)},
      SCInfDerives L Δ S → G3CProves (Δ.map rexprStar) (rexprStar S)
  | _, S, .rf _ => ⟨G3CDeriv.id (rexprStar S) List.mem_cons_self⟩
  | _, _, .wl _ d =>
      G3CProves.weaken_cons _ (scInfDeriv_to_g3c d)
  | _, _, .pl _ _ _ _ d =>
      G3CProves.weaken (fun _ hx ↦ by
        simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        tauto) (scInfDeriv_to_g3c d)
  | _, _, .cl _ d =>
      G3CProves.contract (scInfDeriv_to_g3c d)
  | _, _, .cut d₁ d₂ =>
      G3CProves.cut (scInfDeriv_to_g3c d₁) (scInfDeriv_to_g3c d₂)
  | Γ, _, .riPos (Δ := Δ) d => by
      have ih := scInfDeriv_to_g3c d
      cases Δ with
      | nil => simpa using ih
      | cons u us =>
          rw [rexprStar_seq_pos_cons]
          refine ⟨.impR ?_⟩
          refine (g3c_cFoldConj1_left (rexprStar u) (us.map rexprStar)
            List.mem_cons_self ?_).some
          exact G3CProves.weaken (fun _ hx ↦ by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
            tauto) ih
  | _, _, .liPos hΔ hS =>
      scInfDeriv_to_g3c_liPos (fun U hU ↦ scInfDeriv_to_g3c (hΔ U hU)) (scInfDeriv_to_g3c hS)
  | Δ, _, .riNeg (Γ := Γ) (S := S) d => by
      have ih := g3c_neg_rexprStar_of_refute S (scInfDeriv_to_g3c d)
      cases Γ with
      | nil =>
          rw [rexprStar_seq_neg, rexprStar_seq_pos_nil]
          simpa using ih
      | cons u us =>
          rw [rexprStar_seq_neg, rexprStar_seq_pos_cons]
          refine ⟨.negImpR ?_⟩
          refine (g3c_cFoldConj1_left (rexprStar u) (us.map rexprStar)
            List.mem_cons_self ?_).some
          exact G3CProves.weaken (fun _ hx ↦ by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
            tauto) ih
  | _, _, .liNeg hΓ hS =>
      scInfDeriv_to_g3c_liNeg (fun U hU ↦ scInfDeriv_to_g3c (hΓ U hU)) (scInfDeriv_to_g3c hS)
  | Δ, _, .introPosR c args b hb hPrem => by
      rw [rexprStar_form_pos]
      obtain ⟨d, ds, hL, hFoldD⟩ := formulaStar_conn_fold c args
      rw [hFoldD]
      have hbMem : cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
          (mt List.map_eq_nil_iff.mp ((L.schema c).premises_ne_nil b hb)) ∈ d :: ds := by
        rw [← hL, mem_mapBranches]
        exact ⟨b, hb, (L.schema c).premises_ne_nil b hb, rfl⟩
      refine g3c_cFoldDisj1_right_of_mem d ds hbMem ?_
      obtain ⟨k, ks, hB, hFoldK⟩ := cFoldConjNE_eq_cFoldConj1
        (mt List.map_eq_nil_iff.mp ((L.schema c).premises_ne_nil b hb))
      rw [hFoldK]
      have hk : k ∈ b.map (fun S ↦ rexprStar (S.map args)) := hB ▸ List.mem_cons_self
      rcases List.mem_map.mp hk with ⟨S₀, hS₀, rfl⟩
      refine g3c_cFoldConj1_right (rexprStar (S₀.map args)) ks
        (scInfDeriv_to_g3c (hPrem S₀ hS₀)) fun y hy ↦ ?_
      have hyMap : y ∈ b.map (fun S ↦ rexprStar (S.map args)) :=
        hB ▸ List.mem_cons_of_mem _ hy
      rcases List.mem_map.mp hyMap with ⟨S₁, hS₁, rfl⟩
      exact scInfDeriv_to_g3c (hPrem S₁ hS₁)
  | _, _, .introPosL c args hBranches =>
      scInfDeriv_to_g3c_introPosL c args fun b hb ↦ by
        simpa [List.map_map, Function.comp_def] using scInfDeriv_to_g3c (hBranches b hb)
  | Δ, _, .introNegR c args choice hc hChoice => by
      rw [rexprStar_form_neg]
      obtain ⟨d, ds, hL, hFoldD⟩ := formulaStar_conn_fold c args
      rw [hFoldD]
      refine g3c_neg_cFoldDisj1_right d ds fun y hy ↦ ?_
      have hyMap :
          y ∈ mapBranches (fun b hb ↦ cFoldConjNE (b.map fun S ↦ rexprStar (S.map args))
            (mt List.map_eq_nil_iff.mp hb)) (L.schema c).branches
            (L.schema c).premises_ne_nil := hL ▸ hy
      rcases (mem_mapBranches _ (L.schema c).premises_ne_nil).mp hyMap with ⟨b, hb, hne, rfl⟩
      have hbNeg : b.map (fun S ↦ (S.map args).refute) ∈ negSchemaBranches c args :=
        List.mem_map.mpr ⟨b, hb, rfl⟩
      obtain ⟨U, hUb, hUc⟩ := exists_mem_of_mem_branchChoices hc hbNeg
      rcases List.mem_map.mp hUb with ⟨S, hS, rfl⟩
      obtain ⟨k, ks, hB, hFoldK⟩ := cFoldConjNE_eq_cFoldConj1 (mt List.map_eq_nil_iff.mp hne)
      rw [hFoldK]
      have hMemK : rexprStar (S.map args) ∈ k :: ks :=
        hB ▸ List.mem_map.mpr ⟨S, hS, rfl⟩
      exact g3c_neg_cFoldConj1_right_of_mem k ks hMemK
        (g3c_neg_rexprStar_of_refute (S.map args) (scInfDeriv_to_g3c (hChoice _ hUc)))
  | _, _, .introNegL c args hChoices =>
      scInfDeriv_to_g3c_introNegL c args fun choice hc ↦ by
        simpa [List.map_map, Function.comp_def] using scInfDeriv_to_g3c (hChoices choice hc)

/-- Exact equivalence between higher-order derivability in $\texttt{SC}_\infty$ and sequent
derivability in $\mathtt{G3C}$ under the translation $(\cdot)^*$. -/
theorem lemma_scInf_iff_g3c (Δ : List (RExpr (Formula L α))) (S : RExpr (Formula L α)) :
    SCInfProves L Δ S ↔ G3CProves (Δ.map rexprStar) (rexprStar S) := by
  constructor
  · rintro ⟨d⟩
    exact scInfDeriv_to_g3c d
  · rintro ⟨d⟩
    refine (scInfProves_iff_rexprStar_toFormula Δ S).mpr ?_
    simpa only [List.map_map, Function.comp_def, rexprStar_def] using g3cDeriv_to_scInf d

/-- Conservative extension of $\mathtt{G3C}$ by $\texttt{SC}_\infty$ on `CFormula`: a sequent of
$\mathtt{C}$-formulas is derivable in $\texttt{SC}_\infty$ iff it is derivable in $\mathtt{G3C}$. -/
theorem theorem_scInf_iff_g3c_cFormula (Δ : List (CFormula α)) (A : CFormula α) :
    SCInfProves L (Δ.map (fun B ↦ .form .pos B.toFormula)) (.form .pos A.toFormula) ↔
      G3CProves Δ A := by
  have h := lemma_scInf_iff_g3c (Δ.map (fun B : CFormula α ↦ .form .pos (B.toFormula (L := L))))
    (.form .pos A.toFormula)
  simpa only [List.map_map, Function.comp_def, rexprStar_form_pos, formulaStar_toFormula,
    List.map_id'] using h

/-- Conservative extension of $\mathtt{G3C}$ by $\texttt{SC}_\infty$ on the
$\{{\sim}, \wedge, \vee, \rightarrow\}$-fragment of any Kutschera language `L` with
`HasConnexiveBase L`. -/
theorem theorem_scInf_iff_g3c_cFragment (Δ : List (Formula L α)) (A : Formula L α)
    (hΔ : ∀ B ∈ Δ, B.IsCFragment) (hA : A.IsCFragment) :
    SCInfProves L (Δ.map (.form .pos)) (.form .pos A) ↔
      G3CProves (Δ.map formulaStar) (formulaStar A) := by
  refine ⟨fun h ↦ (lemma_scInf_iff_g3c (Δ.map (.form .pos)) (.form .pos A)).mp h |>.elim
    (fun d ↦ ⟨by simpa [Function.comp_def] using d⟩), fun ⟨d⟩ ↦ ?_⟩
  have hSc := g3cDeriv_to_scInf (L := L) d
  have hMapEq :
      (Δ.map formulaStar).map (fun B : CFormula α ↦ RExpr.form .pos (B.toFormula (L := L))) =
        Δ.map (.form .pos) := by
    rw [List.map_map]
    refine List.map_congr_left fun B hB ↦ ?_
    simp [toFormula_formulaStar_of_isCFragment (hΔ B hB)]
  rw [hMapEq, toFormula_formulaStar_of_isCFragment hA] at hSc
  exact hSc

end LemmaAndConservativeExtension

/-! ### Non-Vacuous Higher-Order Connective Instantiation -/

section ConcreteHigherOrderExample

/-- Connective signature containing a single ternary higher-order connective `condOr`. -/
inductive HigherOrderConn : ℕ → Type
  /-- Ternary higher-order connective introduced from `(A ⇒ B)` or `-(B ⇒ C)`. -/
  | condOr : HigherOrderConn 3
  deriving DecidableEq, Repr

/-- Generalized Kutschera schema for `condOr` with two branches of $R$-degree $1$:
$[(A \Rightarrow B)]$ and $[-(B \Rightarrow C)]$. -/
@[expose] def condOrSchema : ConnectiveSchema 3 where
  branches :=
    [ [.seq .pos [.form .pos 0] (.form .pos 1)],
      [.seq .neg [.form .pos 1] (.form .pos 2)] ]
  branches_ne_nil := by decide
  premises_ne_nil := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · decide
    · rw [List.mem_singleton] at hb'
      subst hb'
      decide

/-- Pure extension signature carrying `condOrSchema`. -/
abbrev higherOrderExt : KutscheraLanguage.{0} where
  Conn := HigherOrderConn
  schema := fun {n} c ↦ match n, c with
    | _, .condOr => condOrSchema

/-- Connexive base language extended with the ternary higher-order connective `condOr`. -/
abbrev higherOrderLanguage : KutscheraLanguage.{0} :=
  WithBase higherOrderExt

/-- Ternary higher-order connective application $H(A, B, C)$ in `higherOrderLanguage`. -/
@[expose] def higherOrderCondOr {α : Type u} (A B C : Formula higherOrderLanguage α) :
    Formula higherOrderLanguage α :=
  .conn (Sum.inr HigherOrderConn.condOr) ![A, B, C]

/-- The explicit defining formula of `higherOrderCondOr A B C` in the $\mathtt{C}$-fragment is
$(A \rightarrow B) \vee {\sim}(B \rightarrow C)$. -/
theorem higherOrderCondOr_definingFormula {α : Type u} (A B C : Formula higherOrderLanguage α) :
    connDefiningFormula (Sum.inr HigherOrderConn.condOr) ![A, B, C] =
      (A.imp B).disj (B.imp C).neg :=
  rfl

/-- Strict equivalence
$\vdash H(A, B, C) \Leftrightarrow^s (A \rightarrow B) \vee {\sim}(B \rightarrow C)$ in
`higherOrderLanguage`. -/
theorem higherOrderCondOr_strictEquiv {α : Type u} (A B C : Formula higherOrderLanguage α) :
    StrictEquiv higherOrderLanguage (.form .pos (higherOrderCondOr A B C))
      (.form .pos ((A.imp B).disj (B.imp C).neg)) := by
  rw [higherOrderCondOr, ← higherOrderCondOr_definingFormula]
  exact theorem_substitution5 (L := higherOrderLanguage) (Sum.inr HigherOrderConn.condOr) ![A, B, C]

/-- On atomic propositions, the explicit definition of `higherOrderCondOr` belongs to
`Formula.IsCFragment`. -/
theorem higherOrderCondOr_isCFragment {α : Type u} (p q r : α) :
    (connDefiningFormula (L := higherOrderLanguage) (Sum.inr HigherOrderConn.condOr)
      ![.atom p, .atom q, .atom r]).IsCFragment := by
  refine connDefiningFormula_isCFragment (L := higherOrderLanguage) (Sum.inr HigherOrderConn.condOr)
    ![.atom p, .atom q, .atom r] fun i ↦ ?_
  rcases i with ⟨_ | _ | _ | _, h⟩
  · exact .atom p
  · exact .atom q
  · exact .atom r
  · omega

private theorem formulaStar_higherOrderCondOr {α : Type u} (A B C : Formula higherOrderLanguage α) :
    formulaStar (higherOrderCondOr A B C) =
      ((formulaStar A).imp (formulaStar B)).disj ((formulaStar B).imp (formulaStar C)).neg :=
  (formulaStar_conn (L := higherOrderLanguage) (Sum.inr HigherOrderConn.condOr) ![A, B, C]).trans
    rfl

/-- Concrete derivability equivalence between $\texttt{SC}_\infty$ and $\mathtt{G3C}$ for
`higherOrderCondOr` on distinct atomic propositions. -/
theorem higherOrderCondOr_scInf_iff_g3c (p q r : ℕ) :
    SCInfProves higherOrderLanguage [.form .pos (higherOrderCondOr (.atom p) (.atom q) (.atom r))]
      (.form .pos (((Formula.atom p).imp (.atom q)).disj ((Formula.atom q).imp (.atom r)).neg)) ↔
      G3CProves [.disj (.imp (.atom p) (.atom q)) (.neg (.imp (.atom q) (.atom r)))]
        (.disj (.imp (.atom p) (.atom q)) (.neg (.imp (.atom q) (.atom r)))) := by
  have h := lemma_scInf_iff_g3c
    (L := higherOrderLanguage)
    [.form .pos (higherOrderCondOr (.atom p) (.atom q) (.atom r))]
    (.form .pos (((Formula.atom p).imp (.atom q)).disj ((Formula.atom q).imp (.atom r)).neg))
  simpa [formulaStar_higherOrderCondOr] using h

end ConcreteHigherOrderExample

end Papers.arxiv_2507_06854
