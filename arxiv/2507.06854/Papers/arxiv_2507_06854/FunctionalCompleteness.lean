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

public import Papers.arxiv_2507_06854.HigherOrderCalculus

/-!
# Proof-Theoretic Functional Completeness for `C`

Translation of higher-order $R$-expressions into $\mathtt{C}$-formulas ($S \mapsto \overline{S}$),
explicit defining schemata for arbitrary $n$-ary Kutschera connectives, elimination of higher-order
structural symbols ($\vdash \overline{S} \Leftrightarrow^s S$), and proof-theoretic functional
completeness of $\{{\sim}, \wedge, \vee, \rightarrow\}$ in $\texttt{SC}_\infty$.

## Main declarations

- `rexprToFormula`, `rexprListToFormula`: translation $S \mapsto \overline{S}$ eliminating higher
  $R$-degrees and meta-refutations in favor of $\{{\sim}, \wedge, \rightarrow\}$.
- `branchFormula`, `schemaDefiningFormula`, `connDefiningFormula`: explicit defining formula
  $(\overline{S_{1 1}} \wedge \dots \wedge \overline{S_{1 s_1}}) \vee \dots \vee
  (\overline{S_{t 1}} \wedge \dots \wedge \overline{S_{t s_t}})$ for any generalized connective.
- `theorem_substitution4`: strict equivalence $\vdash \overline{S} \Leftrightarrow^s S$ for every
  $R$-expression $S$.
- `theorem_substitution5`, `theorem_substitution5_ctx`, `theorem_substitution5_rexprCtx`: strict
  equivalence $\vdash F(A_1, \dots, A_n) \Leftrightarrow^s \mathrm{def}(F)(A_1, \dots, A_n)$ and
  contextual replacement in arbitrary formula and $R$-expression contexts.

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`:
  - Section 6: mapping $S \mapsto \overline{S}$ (`rexprToFormula`), Theorem 6.1
    (`theorem_substitution4`), and Theorem 6.2 (`theorem_substitution5`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u v w

/-! ### Translation $S \mapsto \overline{S}$ and Explicit Connective Defining Schemata -/

section RExprTranslation

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

/-- Translates an antecedent formula list and succedent formula into an implication (or the
succedent directly when the antecedent is empty). -/
@[expose, simp] def seqToFormula : List (Formula L α) → Formula L α → Formula L α
  | [], succF => succF
  | uF :: usF, succF => (Formula.foldConj1 uF usF).imp succF

mutual
  /-- Translates an $R$-expression $S$ into a formula $\overline{S}$ over `L` by expressing
  meta-refutation `-` via ${\sim}$, antecedent commas via $\wedge$, and sequent arrows $\Rightarrow$
  via $\rightarrow$. -/
  @[expose] def rexprToFormula : RExpr (Formula L α) → Formula L α
    | .form .pos A => A
    | .form .neg A => A.neg
    | .seq .pos ante succ => seqToFormula (rexprListToFormula ante) (rexprToFormula succ)
    | .seq .neg ante succ => (seqToFormula (rexprListToFormula ante) (rexprToFormula succ)).neg

  /-- Elementwise formula translation $\Delta \mapsto \overline{\Delta}$ on a list of
  $R$-expressions. -/
  @[expose] def rexprListToFormula : List (RExpr (Formula L α)) → List (Formula L α)
    | [] => []
    | S :: rest => rexprToFormula S :: rexprListToFormula rest
end

/-- Equivalence between `rexprListToFormula` and `List.map rexprToFormula`. -/
@[simp, grind =] theorem rexprListToFormula_eq_map (xs : List (RExpr (Formula L α))) :
    rexprListToFormula xs = xs.map rexprToFormula := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rexprListToFormula, ih]

/-- Evaluation of `rexprToFormula` on a positive formula. -/
@[simp, grind =] theorem rexprToFormula_form_pos (A : Formula L α) :
    rexprToFormula (.form .pos A) = A := rfl

/-- Evaluation of `rexprToFormula` on a negated formula. -/
@[simp, grind =] theorem rexprToFormula_form_neg (A : Formula L α) :
    rexprToFormula (.form .neg A) = A.neg := rfl

/-- Evaluation of `rexprToFormula` on a positive sequent. -/
@[simp] theorem rexprToFormula_seq_pos (ante : List (RExpr (Formula L α)))
    (succ : RExpr (Formula L α)) :
    rexprToFormula (.seq .pos ante succ) =
      seqToFormula (ante.map rexprToFormula) (rexprToFormula succ) := by
  simp [rexprToFormula]

/-- Evaluation of `rexprToFormula` on a positive sequent with empty antecedent. -/
@[grind =] theorem rexprToFormula_seq_pos_nil (succ : RExpr (Formula L α)) :
    rexprToFormula (.seq .pos [] succ) = rexprToFormula succ := rfl

/-- Evaluation of `rexprToFormula` on a positive sequent with nonempty antecedent. -/
@[grind =] theorem rexprToFormula_seq_pos_cons (u : RExpr (Formula L α))
    (us : List (RExpr (Formula L α))) (succ : RExpr (Formula L α)) :
    rexprToFormula (.seq .pos (u :: us) succ) =
      (Formula.foldConj1 (rexprToFormula u) (us.map rexprToFormula)).imp
        (rexprToFormula succ) := by
  simp

/-- Evaluation of `rexprToFormula` on a negated sequent. -/
@[simp, grind =] theorem rexprToFormula_seq_neg (ante : List (RExpr (Formula L α)))
    (succ : RExpr (Formula L α)) :
    rexprToFormula (.seq .neg ante succ) = (rexprToFormula (.seq .pos ante succ)).neg := rfl

/-- On positive $R$-expressions, `rexprToFormula S.refute` equals `(rexprToFormula S).neg`. -/
theorem rexprToFormula_refute_of_pos {S : RExpr (Formula L α)} (h : S.polarity = .pos) :
    rexprToFormula S.refute = (rexprToFormula S).neg := by
  cases S with
  | form p A => cases p <;> simp_all
  | seq p ante succ => cases p <;> simp_all

private theorem foldConj1_isCFragment {x : Formula L α} {xs : List (Formula L α)}
    (hx : x.IsCFragment) (hxs : ∀ y ∈ xs, y.IsCFragment) :
    (Formula.foldConj1 x xs).IsCFragment := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
      exact .conj hx (ih (hxs y List.mem_cons_self)
        (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)))

private theorem foldDisj1_isCFragment {x : Formula L α} {xs : List (Formula L α)}
    (hx : x.IsCFragment) (hxs : ∀ y ∈ xs, y.IsCFragment) :
    (Formula.foldDisj1 x xs).IsCFragment := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
      exact .disj hx (ih (hxs y List.mem_cons_self)
        (fun z hz ↦ hxs z (List.mem_cons_of_mem y hz)))

private theorem seqToFormula_isCFragment :
    ∀ (ante : List (Formula L α)) {succ : Formula L α},
      (∀ u ∈ ante, u.IsCFragment) → succ.IsCFragment →
      (seqToFormula ante succ).IsCFragment
  | [], _, _, hSucc => hSucc
  | _ :: _, _, hAnte, hSucc =>
      .imp (foldConj1_isCFragment (hAnte _ List.mem_cons_self)
        (fun v hv ↦ hAnte v (List.mem_cons_of_mem _ hv))) hSucc

/-- Whenever all formula components of `S` lie in the $\mathtt{C}$-fragment, `rexprToFormula S`
lies in the $\mathtt{C}$-fragment. -/
theorem rexprToFormula_isCFragment :
    ∀ (S : RExpr (Formula L α)),
      (∀ A, S.IsFormulaComponent A → A.IsCFragment) →
      (rexprToFormula S).IsCFragment
  | .form .pos A, h => h A ⟨.pos, .refl _⟩
  | .form .neg A, h => .neg (h A ⟨.neg, .refl _⟩)
  | .seq .pos ante succ, h => by
      rw [rexprToFormula_seq_pos]
      refine seqToFormula_isCFragment (ante.map rexprToFormula) (fun u hu ↦ ?_)
        (rexprToFormula_isCFragment succ fun A ⟨p, hSub⟩ ↦ h A ⟨p, .seqSucc hSub⟩)
      rcases List.mem_map.mp hu with ⟨U, hU, rfl⟩
      exact rexprToFormula_isCFragment U fun A ⟨p, hSub⟩ ↦ h A ⟨p, .seqAnte hU hSub⟩
  | .seq .neg ante succ, h => by
      rw [rexprToFormula_seq_neg, rexprToFormula_seq_pos]
      refine .neg (seqToFormula_isCFragment (ante.map rexprToFormula) (fun u hu ↦ ?_)
        (rexprToFormula_isCFragment succ fun A ⟨p, hSub⟩ ↦
          h A ⟨p, .negSeq (.seqSucc hSub)⟩))
      rcases List.mem_map.mp hu with ⟨U, hU, rfl⟩
      exact rexprToFormula_isCFragment U fun A ⟨p, hSub⟩ ↦
        h A ⟨p, .negSeq (.seqAnte hU hSub)⟩
termination_by S => S.rDegree
decreasing_by
  all_goals simp [RExpr.rDegree]
  · have hDeg := RExpr.rDegree_le_rDegreeList hU
    omega
  · omega
  · have hDeg := RExpr.rDegree_le_rDegreeList hU
    omega
  · omega

/-- For any schema expression `S : RExpr (Fin n)` and arguments `args : Fin n → Formula L α` in
the $\mathtt{C}$-fragment, `rexprToFormula (S.map args)` lies in the $\mathtt{C}$-fragment. -/
theorem rexprToFormula_map_isCFragment {n : ℕ} (args : Fin n → Formula L α)
    (hArgs : ∀ i, (args i).IsCFragment) (S : RExpr (Fin n)) :
    (rexprToFormula (S.map args)).IsCFragment := by
  match S with
  | .form .pos i => simpa using hArgs i
  | .form .neg i => simpa using (hArgs i).neg
  | .seq .pos ante succ =>
      rw [RExpr.map_seq, rexprToFormula_seq_pos]
      refine seqToFormula_isCFragment ((ante.map (RExpr.map args)).map rexprToFormula)
        (fun u hu ↦ ?_) (rexprToFormula_map_isCFragment args hArgs succ)
      rcases List.mem_map.mp hu with ⟨U, hU, rfl⟩
      rcases List.mem_map.mp hU with ⟨U₀, _, rfl⟩
      exact rexprToFormula_map_isCFragment args hArgs U₀
  | .seq .neg ante succ =>
      rw [RExpr.map_seq, rexprToFormula_seq_neg, rexprToFormula_seq_pos]
      refine .neg (seqToFormula_isCFragment ((ante.map (RExpr.map args)).map rexprToFormula)
        (fun u hu ↦ ?_) (rexprToFormula_map_isCFragment args hArgs succ))
      rcases List.mem_map.mp hu with ⟨U, hU, rfl⟩
      rcases List.mem_map.mp hU with ⟨U₀, _, rfl⟩
      exact rexprToFormula_map_isCFragment args hArgs U₀

/-- Right-nested conjunction on a nonempty list of formulas. -/
@[expose] def foldConjNE : (l : List (Formula L α)) → l ≠ [] → Formula L α
  | [x], _ => x
  | x :: y :: rest, _ => x.conj (foldConjNE (y :: rest) (List.cons_ne_nil y rest))

/-- Right-nested disjunction on a nonempty list of formulas. -/
@[expose] def foldDisjNE : (l : List (Formula L α)) → l ≠ [] → Formula L α
  | [x], _ => x
  | x :: y :: rest, _ => x.disj (foldDisjNE (y :: rest) (List.cons_ne_nil y rest))

/-- Evaluation of `foldConjNE` on a singleton list. -/
@[simp] theorem foldConjNE_singleton (x : Formula L α) (h : [x] ≠ []) :
    foldConjNE [x] h = x := rfl

/-- Evaluation of `foldConjNE` on a two-or-more element list. -/
@[simp] theorem foldConjNE_cons_cons (x y : Formula L α) (rest : List (Formula L α))
    (h : x :: y :: rest ≠ []) :
    foldConjNE (x :: y :: rest) h =
      x.conj (foldConjNE (y :: rest) (List.cons_ne_nil y rest)) := rfl

/-- Evaluation of `foldDisjNE` on a singleton list. -/
@[simp] theorem foldDisjNE_singleton (x : Formula L α) (h : [x] ≠ []) :
    foldDisjNE [x] h = x := rfl

/-- Evaluation of `foldDisjNE` on a two-or-more element list. -/
@[simp] theorem foldDisjNE_cons_cons (x y : Formula L α) (rest : List (Formula L α))
    (h : x :: y :: rest ≠ []) :
    foldDisjNE (x :: y :: rest) h =
      x.disj (foldDisjNE (y :: rest) (List.cons_ne_nil y rest)) := rfl

/-- Evaluation of `foldConjNE` on a cons list. -/
@[grind =] theorem foldConjNE_cons (x : Formula L α) (xs : List (Formula L α))
    (h : x :: xs ≠ []) : foldConjNE (x :: xs) h = Formula.foldConj1 x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- Evaluation of `foldDisjNE` on a cons list. -/
@[grind =] theorem foldDisjNE_cons (x : Formula L α) (xs : List (Formula L α))
    (h : x :: xs ≠ []) : foldDisjNE (x :: xs) h = Formula.foldDisj1 x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [ih]

omit [HasConnexiveBase L] in
/-- Maps a function across a list of branches, passing each branch's nonemptiness proof. -/
@[expose] def mapBranches {β : Type u} {γ : Type v} (f : ∀ b : List β, b ≠ [] → γ) :
    (bs : List (List β)) → (∀ b ∈ bs, b ≠ []) → List γ
  | [], _ => []
  | b :: bs, h => f b (h b List.mem_cons_self) ::
      mapBranches f bs (fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb'))

omit [HasConnexiveBase L] in
/-- Evaluation of `mapBranches` on `[]`. -/
@[simp] theorem mapBranches_nil {β : Type u} {γ : Type v} (f : ∀ b : List β, b ≠ [] → γ)
    (h : ∀ b ∈ ([] : List (List β)), b ≠ []) : mapBranches f [] h = [] := rfl

omit [HasConnexiveBase L] in
/-- Evaluation of `mapBranches` on `b :: bs`. -/
@[simp] theorem mapBranches_cons {β : Type u} {γ : Type v} (f : ∀ b : List β, b ≠ [] → γ)
    (b : List β) (bs : List (List β)) (h : ∀ x ∈ b :: bs, x ≠ []) :
    mapBranches f (b :: bs) h =
      f b (h b List.mem_cons_self) ::
        mapBranches f bs (fun b' hb' ↦ h b' (List.mem_cons_of_mem b hb')) := rfl

omit [HasConnexiveBase L] in
/-- `mapBranches` preserves nonemptiness. -/
theorem mapBranches_ne_nil {β : Type u} {γ : Type v} (f : ∀ b : List β, b ≠ [] → γ) :
    ∀ {bs : List (List β)}, bs ≠ [] → (h : ∀ b ∈ bs, b ≠ []) → mapBranches f bs h ≠ []
  | [], hbs, _ => absurd rfl hbs
  | _ :: _, _, _ => List.cons_ne_nil _ _

omit [HasConnexiveBase L] in
/-- Membership characterization for `mapBranches`. -/
theorem mem_mapBranches {β : Type u} {γ : Type v} (f : ∀ b : List β, b ≠ [] → γ) :
    ∀ {bs : List (List β)} (h : ∀ b ∈ bs, b ≠ []) {u : γ},
      u ∈ mapBranches f bs h ↔ ∃ (b : List β), b ∈ bs ∧ ∃ (hne : b ≠ []), f b hne = u
  | [], _, _ => by
      constructor
      · intro h; nomatch h
      · rintro ⟨_, hb, _⟩; nomatch hb
  | b :: bs, h, u => by
      rw [mapBranches_cons, List.mem_cons, mem_mapBranches f]
      constructor
      · rintro (rfl | ⟨b', hb', hne', rfl⟩)
        · exact ⟨b, List.mem_cons_self, h b List.mem_cons_self, rfl⟩
        · exact ⟨b', List.mem_cons_of_mem b hb', hne', rfl⟩
      · rintro ⟨b', hb', hne', rfl⟩
        rcases List.mem_cons.mp hb' with rfl | hb''
        · exact Or.inl rfl
        · exact Or.inr ⟨b', hb'', hne', rfl⟩

omit [HasConnexiveBase L] in
/-- Mapping a function after `mapBranches` fuses into `mapBranches`. -/
theorem map_mapBranches {β : Type u} {γ : Type v} {δ : Type w}
    (f : ∀ b : List β, b ≠ [] → γ) (g : γ → δ) :
    ∀ (bs : List (List β)) (h : ∀ b ∈ bs, b ≠ []),
      (mapBranches f bs h).map g = mapBranches (fun b hb ↦ g (f b hb)) bs h
  | [], _ => rfl
  | _ :: bs, h => by simp [map_mapBranches f g bs]

omit [HasConnexiveBase L] in
/-- Congruence of `mapBranches` under pointwise equality on branches. -/
theorem mapBranches_congr {β : Type u} {γ : Type v} {f₁ f₂ : ∀ b : List β, b ≠ [] → γ} :
    ∀ {bs : List (List β)} (h₁ : ∀ b ∈ bs, b ≠ []) (h₂ : ∀ b ∈ bs, b ≠ []),
      (∀ (b : List β), b ∈ bs → ∀ (hne : b ≠ []), f₁ b hne = f₂ b hne) →
      mapBranches f₁ bs h₁ = mapBranches f₂ bs h₂
  | [], _, _, _ => rfl
  | b :: _, h₁, _, hEq =>
      congrArg₂ List.cons
        (hEq b List.mem_cons_self (h₁ b List.mem_cons_self))
        (mapBranches_congr _ _ (fun b' hb' hne' ↦ hEq b' (List.mem_cons_of_mem b hb') hne'))

/-- Conjunction $\overline{S_{i 1}} \wedge \dots \wedge \overline{S_{i s_i}}$ of translated
premises for a nonempty schema branch `b`. -/
@[expose] def branchFormula {n : ℕ} (b : List (RExpr (Fin n))) (hb : b ≠ [])
    (args : Fin n → Formula L α) : Formula L α :=
  foldConjNE (b.map fun S ↦ rexprToFormula (S.map args)) (mt List.map_eq_nil_iff.mp hb)

/-- Definitional equation for `branchFormula`. -/
theorem branchFormula_eq {n : ℕ} (b : List (RExpr (Fin n))) (hb : b ≠ [])
    (args : Fin n → Formula L α) :
    branchFormula b hb args =
      foldConjNE (b.map fun S ↦ rexprToFormula (S.map args)) (mt List.map_eq_nil_iff.mp hb) :=
  rfl

/-- Explicit defining formula
$(\overline{S_{1 1}} \wedge \dots \wedge \overline{S_{1 s_1}}) \vee \dots \vee
(\overline{S_{t 1}} \wedge \dots \wedge \overline{S_{t s_t}})$ associated with a
`ConnectiveSchema n` and formula arguments `args`. -/
@[expose] def schemaDefiningFormula {n : ℕ} (sch : ConnectiveSchema n)
    (args : Fin n → Formula L α) : Formula L α :=
  foldDisjNE
    (mapBranches (fun b hb ↦ branchFormula b hb args) sch.branches sch.premises_ne_nil)
    (mapBranches_ne_nil _ sch.branches_ne_nil _)

/-- Definitional equation for `schemaDefiningFormula`. -/
theorem schemaDefiningFormula_eq {n : ℕ} (sch : ConnectiveSchema n)
    (args : Fin n → Formula L α) :
    schemaDefiningFormula sch args =
      foldDisjNE
        (mapBranches (fun b hb ↦ branchFormula b hb args) sch.branches sch.premises_ne_nil)
        (mapBranches_ne_nil _ sch.branches_ne_nil _) :=
  rfl

/-- Explicit $\mathtt{C}$-fragment defining formula for an arbitrary $n$-ary connective `c` of
`L` applied to `args`. -/
@[expose] def connDefiningFormula {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    Formula L α :=
  schemaDefiningFormula (L.schema c) args

/-- Definitional expansion of `connDefiningFormula`. -/
lemma connDefiningFormula_def {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    connDefiningFormula c args = schemaDefiningFormula (L.schema c) args := rfl

private theorem foldConjNE_isCFragment :
    ∀ (l : List (Formula L α)) (hl : l ≠ []),
      (∀ x ∈ l, x.IsCFragment) → (foldConjNE l hl).IsCFragment
  | [], hl, _ => absurd rfl hl
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: rest, _, hx =>
      .conj (hx x List.mem_cons_self)
        (foldConjNE_isCFragment (y :: rest) (List.cons_ne_nil y rest)
          (fun z hz ↦ hx z (List.mem_cons_of_mem x hz)))

private theorem foldDisjNE_isCFragment :
    ∀ (l : List (Formula L α)) (hl : l ≠ []),
      (∀ x ∈ l, x.IsCFragment) → (foldDisjNE l hl).IsCFragment
  | [], hl, _ => absurd rfl hl
  | [x], _, hx => hx x List.mem_cons_self
  | x :: y :: rest, _, hx =>
      .disj (hx x List.mem_cons_self)
        (foldDisjNE_isCFragment (y :: rest) (List.cons_ne_nil y rest)
          (fun z hz ↦ hx z (List.mem_cons_of_mem x hz)))

/-- For any nonempty branch `b` and $\mathtt{C}$-fragment arguments `args`,
`branchFormula b hb args` lies in the $\mathtt{C}$-fragment. -/
theorem branchFormula_isCFragment {n : ℕ} (b : List (RExpr (Fin n))) (hb : b ≠ [])
    (args : Fin n → Formula L α) (hArgs : ∀ i, (args i).IsCFragment) :
    (branchFormula b hb args).IsCFragment := by
  refine foldConjNE_isCFragment _ _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
  exact rexprToFormula_map_isCFragment args hArgs S

/-- For any schema `sch` and $\mathtt{C}$-fragment arguments `args`,
`schemaDefiningFormula sch args` lies in the $\mathtt{C}$-fragment. -/
theorem schemaDefiningFormula_isCFragment {n : ℕ} (sch : ConnectiveSchema n)
    (args : Fin n → Formula L α) (hArgs : ∀ i, (args i).IsCFragment) :
    (schemaDefiningFormula sch args).IsCFragment := by
  refine foldDisjNE_isCFragment _ _ fun x hx ↦ ?_
  rcases (mem_mapBranches _ sch.premises_ne_nil).mp hx with ⟨b, _, hne, rfl⟩
  exact branchFormula_isCFragment b hne args hArgs

/-- For any connective `c` of `L` and $\mathtt{C}$-fragment arguments `args`,
`connDefiningFormula c args` lies in the $\mathtt{C}$-fragment. -/
theorem connDefiningFormula_isCFragment {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α)
    (hArgs : ∀ i, (args i).IsCFragment) :
    (connDefiningFormula c args).IsCFragment :=
  schemaDefiningFormula_isCFragment (L.schema c) args hArgs

/-- A formula over `L` lies in `Formula.IsCFragment` iff it is the image of some `CFormula α`. -/
theorem isCFragment_iff_exists_cFormula (A : Formula L α) :
    A.IsCFragment ↔ ∃ C : CFormula α, C.toFormula (L := L) = A := by
  constructor
  · intro h
    induction h with
    | atom p => exact ⟨.atom p, rfl⟩
    | neg _ ih =>
        rcases ih with ⟨C, rfl⟩
        exact ⟨.neg C, rfl⟩
    | conj _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨C₁, rfl⟩
        rcases ih₂ with ⟨C₂, rfl⟩
        exact ⟨.conj C₁ C₂, rfl⟩
    | disj _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨C₁, rfl⟩
        rcases ih₂ with ⟨C₂, rfl⟩
        exact ⟨.disj C₁ C₂, rfl⟩
    | imp _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨C₁, rfl⟩
        rcases ih₂ with ⟨C₂, rfl⟩
        exact ⟨.imp C₁ C₂, rfl⟩
  · rintro ⟨C, rfl⟩
    exact C.isCFragment_toFormula

end RExprTranslation

/-! ### Elimination of Higher-Order Structural Symbols -/

section Substitution4

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

omit [HasConnexiveBase L] in
private theorem strictEquiv_nil_seq (S : RExpr (Formula L α)) :
    StrictEquiv L S (.seq .pos [] S) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact SCInfProves.riPos (by simpa using SCInfProves.refl S)
  · exact SCInfProves.mp_neg_nil_seq (SCInfProves.refl (.seq .neg [] S))
  · exact SCInfProves.liPos (fun _ h ↦ nomatch h) (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.riNeg (by simpa using SCInfProves.refl S.refute)

private theorem foldConj1_to_list :
    ∀ (u : RExpr (Formula L α)) (us : List (RExpr (Formula L α))),
      (∀ V ∈ u :: us, StrictEquiv L (.form .pos (rexprToFormula V)) V) →
      ∀ V ∈ u :: us,
        SCInfProves L
          [.form .pos (Formula.foldConj1 (rexprToFormula u) (us.map rexprToFormula))] V
  | u, [], ih => fun V hV ↦ by
      rcases List.mem_singleton.mp hV with rfl
      exact (ih V List.mem_cons_self).1.1
  | u, w :: ws, ih => fun V hV ↦ by
      simp only [List.map_cons, Formula.foldConj1]
      apply SCInfProves.conjL
      rcases List.mem_cons.mp hV with rfl | hV'
      · exact SCInfProves.weaken
          (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
          (ih V List.mem_cons_self).1.1
      · have ihRest := foldConj1_to_list w ws
          (fun X hX ↦ ih X (List.mem_cons_of_mem u hX)) V hV'
        exact SCInfProves.weaken
          (fun _ hx ↦ by
            rcases List.mem_singleton.mp hx with rfl
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          ihRest

private theorem list_to_foldConj1 :
    ∀ (u : RExpr (Formula L α)) (us : List (RExpr (Formula L α))),
      (∀ V ∈ u :: us, StrictEquiv L (.form .pos (rexprToFormula V)) V) →
      SCInfProves L (u :: us)
        (.form .pos (Formula.foldConj1 (rexprToFormula u) (us.map rexprToFormula)))
  | u, [], ih => by
      simpa using (ih u List.mem_cons_self).2.1
  | u, w :: ws, ih => by
      simp only [List.map_cons, Formula.foldConj1]
      refine SCInfProves.conjR ?_ ?_
      · exact SCInfProves.weaken
          (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
          (ih u List.mem_cons_self).2.1
      · exact SCInfProves.weaken (fun _ hx ↦ List.mem_cons_of_mem u hx)
          (list_to_foldConj1 w ws (fun X hX ↦ ih X (List.mem_cons_of_mem u hX)))

private theorem strictEquiv_seqPos_cons (u : RExpr (Formula L α))
    (us : List (RExpr (Formula L α))) (succ : RExpr (Formula L α))
    (ihAnte : ∀ V ∈ u :: us, StrictEquiv L (.form .pos (rexprToFormula V)) V)
    (ihSucc : StrictEquiv L (.form .pos (rexprToFormula succ)) succ) :
    StrictEquiv L
      (.seq .pos [.form .pos (Formula.foldConj1 (rexprToFormula u) (us.map rexprToFormula))]
        (.form .pos (rexprToFormula succ)))
      (.seq .pos (u :: us) succ) := by
  let C : Formula L α := Formula.foldConj1 (rexprToFormula u) (us.map rexprToFormula)
  let D : Formula L α := rexprToFormula succ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply SCInfProves.riPos
    apply SCInfProves.liPos
    · intro V hV
      rcases List.mem_singleton.mp hV with rfl
      exact list_to_foldConj1 u us ihAnte
    · exact SCInfProves.weaken
        (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        ihSucc.1.1
  · change SCInfProves L [.seq .neg (u :: us) succ] (.seq .neg [.form .pos C] (.form .pos D))
    apply SCInfProves.riNeg
    apply SCInfProves.liNeg
    · intro V hV
      exact foldConj1_to_list u us ihAnte V hV
    · exact SCInfProves.weaken
        (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        ihSucc.1.2
  · apply SCInfProves.riPos
    apply SCInfProves.liPos
    · intro V hV
      exact foldConj1_to_list u us ihAnte V hV
    · exact SCInfProves.weaken
        (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        ihSucc.2.1
  · change SCInfProves L [.seq .neg [.form .pos C] (.form .pos D)] (.seq .neg (u :: us) succ)
    apply SCInfProves.riNeg
    apply SCInfProves.liNeg
    · intro V hV
      rcases List.mem_singleton.mp hV with rfl
      exact list_to_foldConj1 u us ihAnte
    · exact SCInfProves.weaken
        (fun _ hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        ihSucc.2.2

private theorem strictEquiv_rexprToFormula_seqPos :
    ∀ (ante : List (RExpr (Formula L α))) (succ : RExpr (Formula L α)),
      (∀ V ∈ ante, StrictEquiv L (.form .pos (rexprToFormula V)) V) →
      StrictEquiv L (.form .pos (rexprToFormula succ)) succ →
      StrictEquiv L (.form .pos (rexprToFormula (.seq .pos ante succ))) (.seq .pos ante succ)
  | [], succ, _, ihSucc => by
      rw [rexprToFormula_seq_pos_nil]
      exact ihSucc.trans (strictEquiv_nil_seq succ)
  | u :: us, succ, ihAnte, ihSucc => by
      rw [rexprToFormula_seq_pos_cons]
      exact (strictEquiv_imp _ _).trans (strictEquiv_seqPos_cons u us succ ihAnte ihSucc)

/-- Every $R$-expression $S$ is strictly equivalent in $\texttt{SC}_\infty$ to its formula
translation $\overline{S}$: $\vdash \overline{S} \Leftrightarrow^s S$. -/
theorem theorem_substitution4 (S : RExpr (Formula L α)) :
    StrictEquiv L (.form .pos (rexprToFormula S)) S := by
  match S with
  | .form .pos A => exact StrictEquivIn.refl [] (.form .pos A)
  | .form .neg A => exact strictEquiv_neg A
  | .seq .pos ante succ =>
      exact strictEquiv_rexprToFormula_seqPos ante succ
        (fun V hV ↦ theorem_substitution4 V) (theorem_substitution4 succ)
  | .seq .neg ante succ =>
      have hPos := strictEquiv_rexprToFormula_seqPos ante succ
        (fun V hV ↦ theorem_substitution4 V) (theorem_substitution4 succ)
      rw [rexprToFormula_seq_neg]
      exact (strictEquiv_neg (rexprToFormula (.seq .pos ante succ))).trans hPos.refute
termination_by S.rDegree
decreasing_by
  all_goals simp [RExpr.rDegree]
  · have hDeg := RExpr.rDegree_le_rDegreeList hV
    omega
  · omega
  · have hDeg := RExpr.rDegree_le_rDegreeList hV
    omega
  · omega

end Substitution4

/-! ### Proof-Theoretic Functional Completeness -/

section Substitution5

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

private theorem foldConjNE_eq_foldConj1 {l : List (Formula L α)} (hl : l ≠ []) :
    ∃ x xs, l = x :: xs ∧ foldConjNE l hl = Formula.foldConj1 x xs := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact ⟨x, xs, rfl, foldConjNE_cons x xs hl⟩

private theorem foldDisjNE_eq_foldDisj1 {l : List (Formula L α)} (hl : l ≠ []) :
    ∃ x xs, l = x :: xs ∧ foldDisjNE l hl = Formula.foldDisj1 x xs := by
  rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
  exact ⟨x, xs, rfl, foldDisjNE_cons x xs hl⟩

private theorem foldDisj1_right_of_mem {Δ : List (RExpr (Formula L α))}
    {D x : Formula L α} {xs : List (Formula L α)}
    (hMem : D ∈ x :: xs) (hD : SCInfProves L Δ (.form .pos D)) :
    SCInfProves L Δ (.form .pos (Formula.foldDisj1 x xs)) := by
  induction xs generalizing x with
  | nil =>
      rw [List.mem_singleton] at hMem
      subst hMem
      exact hD
  | cons y ys ih =>
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · exact SCInfProves.disjR1 _ hD
      · exact SCInfProves.disjR2 x (ih hMem')

private theorem foldDisj1_left {Δ : List (RExpr (Formula L α))} {T : RExpr (Formula L α)}
    {x : Formula L α} {xs : List (Formula L α)}
    (hAll : ∀ y ∈ x :: xs, SCInfProves L (.form .pos y :: Δ) T) :
    SCInfProves L (.form .pos (Formula.foldDisj1 x xs) :: Δ) T := by
  induction xs generalizing x with
  | nil => exact hAll x List.mem_cons_self
  | cons y ys ih =>
      apply SCInfProves.disjL
      · exact hAll x List.mem_cons_self
      · exact ih (fun z hz ↦ hAll z (List.mem_cons_of_mem x hz))

private theorem neg_foldDisj1_right {Δ : List (RExpr (Formula L α))}
    {x : Formula L α} {xs : List (Formula L α)}
    (hAll : ∀ y ∈ x :: xs, SCInfProves L Δ (.form .neg y)) :
    SCInfProves L Δ (.form .neg (Formula.foldDisj1 x xs)) := by
  induction xs generalizing x with
  | nil => exact hAll x List.mem_cons_self
  | cons y ys ih =>
      exact SCInfProves.negDisjR (hAll x List.mem_cons_self)
        (ih (fun z hz ↦ hAll z (List.mem_cons_of_mem x hz)))

private theorem neg_foldDisj1_left {Δ : List (RExpr (Formula L α))} {T : RExpr (Formula L α)}
    (x : Formula L α) (xs : List (Formula L α))
    (hPrem : SCInfProves L (.form .neg x :: xs.map (.form .neg) ++ Δ) T) :
    SCInfProves L (.form .neg (Formula.foldDisj1 x xs) :: Δ) T := by
  induction xs generalizing x Δ with
  | nil => exact hPrem
  | cons y ys ih =>
      apply SCInfProves.negDisjL
      have ih' := ih (Δ := .form .neg x :: Δ) y
        (SCInfProves.weaken (fun _ hx ↦ by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto) hPrem)
      exact SCInfProves.perm (List.Perm.swap (.form .neg x) (.form .neg (y.foldDisj1 ys)) Δ) ih'

private theorem foldConj1_right {Δ : List (RExpr (Formula L α))}
    {x : Formula L α} {xs : List (Formula L α)}
    (hAll : ∀ y ∈ x :: xs, SCInfProves L Δ (.form .pos y)) :
    SCInfProves L Δ (.form .pos (Formula.foldConj1 x xs)) := by
  induction xs generalizing x with
  | nil => exact hAll x List.mem_cons_self
  | cons y ys ih =>
      exact SCInfProves.conjR (hAll x List.mem_cons_self)
        (ih (fun z hz ↦ hAll z (List.mem_cons_of_mem x hz)))

private theorem foldConj1_left_of_mem {y x : Formula L α} {xs : List (Formula L α)}
    (hMem : y ∈ x :: xs) :
    SCInfProves L [.form .pos (Formula.foldConj1 x xs)] (.form .pos y) := by
  induction xs generalizing x with
  | nil =>
      rw [List.mem_singleton] at hMem
      subst hMem
      exact SCInfProves.mem_ctx List.mem_cons_self
  | cons z zs ih =>
      apply SCInfProves.conjL
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · exact SCInfProves.mem_ctx List.mem_cons_self
      · exact SCInfProves.weaken
          (fun _ hx ↦ by
            rw [List.mem_singleton] at hx; subst hx
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          (ih hMem')

private theorem neg_foldConj1_right_of_mem {Δ : List (RExpr (Formula L α))}
    {y x : Formula L α} {xs : List (Formula L α)}
    (hMem : y ∈ x :: xs) (hY : SCInfProves L Δ (.form .neg y)) :
    SCInfProves L Δ (.form .neg (Formula.foldConj1 x xs)) := by
  induction xs generalizing x with
  | nil =>
      rw [List.mem_singleton] at hMem
      subst hMem
      exact hY
  | cons z zs ih =>
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · exact SCInfProves.negConjR1 _ hY
      · exact SCInfProves.negConjR2 x (ih hMem')

private theorem substitution5_pos_left {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    SCInfProves L [.form .pos (.conn c args)] (.form .pos (connDefiningFormula c args)) := by
  rw [connDefiningFormula_def, schemaDefiningFormula_eq]
  obtain ⟨d, ds, hL, hFoldD⟩ := foldDisjNE_eq_foldDisj1
    (mapBranches_ne_nil (fun b hb ↦ branchFormula b hb args)
      (L.schema c).branches_ne_nil (L.schema c).premises_ne_nil)
  rw [hFoldD]
  refine SCInfProves.introPosL c args fun b hb ↦ ?_
  have hbMem : branchFormula b ((L.schema c).premises_ne_nil b hb) args ∈ d :: ds := by
    rw [← hL, mem_mapBranches]
    exact ⟨b, hb, (L.schema c).premises_ne_nil b hb, rfl⟩
  refine foldDisj1_right_of_mem hbMem ?_
  rw [branchFormula_eq]
  obtain ⟨k, ks, hB, hFoldK⟩ := foldConjNE_eq_foldConj1 (L := L)
    (mt List.map_eq_nil_iff.mp ((L.schema c).premises_ne_nil b hb))
  rw [hFoldK]
  refine foldConj1_right fun y hy ↦ ?_
  have hyMap : y ∈ b.map (fun S ↦ rexprToFormula (S.map args)) := hB ▸ hy
  rcases List.mem_map.mp hyMap with ⟨S, hS, rfl⟩
  exact SCInfProves.weaken
    (fun _ hx ↦ by
      rw [List.mem_singleton] at hx; subst hx
      exact List.mem_append_left [] (List.mem_map.mpr ⟨S, hS, rfl⟩))
    (theorem_substitution4 (S.map args)).2.1

private theorem substitution5_pos_right {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    SCInfProves L [.form .pos (connDefiningFormula c args)] (.form .pos (.conn c args)) := by
  rw [connDefiningFormula_def, schemaDefiningFormula_eq]
  obtain ⟨d, ds, hL, hFoldD⟩ := foldDisjNE_eq_foldDisj1
    (mapBranches_ne_nil (fun b hb ↦ branchFormula b hb args)
      (L.schema c).branches_ne_nil (L.schema c).premises_ne_nil)
  rw [hFoldD]
  refine foldDisj1_left fun y hy ↦ ?_
  have hyMap :
      y ∈ mapBranches (fun b hb ↦ branchFormula b hb args) (L.schema c).branches
        (L.schema c).premises_ne_nil := hL ▸ hy
  rcases (mem_mapBranches _ (L.schema c).premises_ne_nil).mp hyMap with ⟨b, hb, hne, rfl⟩
  refine SCInfProves.introPosR c args b hb fun S hS ↦ ?_
  rw [branchFormula_eq]
  obtain ⟨k, ks, hB, hFoldK⟩ := foldConjNE_eq_foldConj1 (L := L) (mt List.map_eq_nil_iff.mp hne)
  rw [hFoldK]
  have hMemK : rexprToFormula (S.map args) ∈ k :: ks := hB ▸ List.mem_map.mpr ⟨S, hS, rfl⟩
  exact SCInfProves.cut (foldConj1_left_of_mem hMemK)
    (SCInfProves.weaken
      (fun _ hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
      (theorem_substitution4 (S.map args)).1.1)

private theorem substitution5_neg_right {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    SCInfProves L [.form .neg (.conn c args)] (.form .neg (connDefiningFormula c args)) := by
  rw [connDefiningFormula_def, schemaDefiningFormula_eq]
  obtain ⟨d, ds, hL, hFoldD⟩ := foldDisjNE_eq_foldDisj1
    (mapBranches_ne_nil (fun b hb ↦ branchFormula b hb args)
      (L.schema c).branches_ne_nil (L.schema c).premises_ne_nil)
  rw [hFoldD]
  refine SCInfProves.introNegL c args fun choice hc ↦ ?_
  refine neg_foldDisj1_right fun y hy ↦ ?_
  have hyMap :
      y ∈ mapBranches (fun b hb ↦ branchFormula b hb args) (L.schema c).branches
        (L.schema c).premises_ne_nil := hL ▸ hy
  rcases (mem_mapBranches _ (L.schema c).premises_ne_nil).mp hyMap with ⟨b, hb, hne, rfl⟩
  have hbNeg : b.map (fun S ↦ (S.map args).refute) ∈ negSchemaBranches c args :=
    List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨U, hUb, hUc⟩ := exists_mem_of_mem_branchChoices hc hbNeg
  rcases List.mem_map.mp hUb with ⟨S, hS, rfl⟩
  rw [branchFormula_eq]
  obtain ⟨k, ks, hB, hFoldK⟩ := foldConjNE_eq_foldConj1 (L := L) (mt List.map_eq_nil_iff.mp hne)
  rw [hFoldK]
  have hMemK : rexprToFormula (S.map args) ∈ k :: ks := hB ▸ List.mem_map.mpr ⟨S, hS, rfl⟩
  refine neg_foldConj1_right_of_mem hMemK ?_
  exact SCInfProves.weaken
    (fun _ hx ↦ by
      rw [List.mem_singleton] at hx; subst hx
      exact List.mem_append_left [] hUc)
    (theorem_substitution4 (S.map args)).1.2

private theorem substitution5_neg_left_single {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) :
    ∀ (b : List (RExpr (Fin n))) (hb : b ≠ []) (Γ : List (RExpr (Formula L α))),
      .form .neg (branchFormula b hb args) ∈ Γ →
      (∀ U ∈ b.map (fun S ↦ (S.map args).refute),
        SCInfProves L (U :: Γ) (.form .neg (.conn c args))) →
      SCInfProves L Γ (.form .neg (.conn c args))
  | [], hb, _, _, _ => absurd rfl hb
  | [S], hb, Γ, hMem, hLeaf => by
      have hEq : branchFormula [S] hb args = rexprToFormula (S.map args) := rfl
      rw [hEq] at hMem
      have hRef : SCInfProves L Γ (S.map args).refute :=
        SCInfProves.weaken
          (fun _ hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact hMem)
          (theorem_substitution4 (S.map args)).2.2
      exact SCInfProves.cut hRef (hLeaf (S.map args).refute List.mem_cons_self)
  | S₁ :: S₂ :: rest, hb, Γ, hMem, hLeaf => by
      have hEq : branchFormula (S₁ :: S₂ :: rest) hb args =
          (rexprToFormula (S₁.map args)).conj
            (branchFormula (S₂ :: rest) (List.cons_ne_nil S₂ rest) args) := rfl
      rw [hEq] at hMem
      refine SCInfProves.contract_mem hMem (SCInfProves.negConjL ?_ ?_)
      · have hRef : SCInfProves L (.form .neg (rexprToFormula (S₁.map args)) :: Γ)
            (S₁.map args).refute :=
          SCInfProves.weaken
            (fun _ hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
            (theorem_substitution4 (S₁.map args)).2.2
        exact SCInfProves.cut hRef (SCInfProves.weaken
          (fun _ hx ↦ (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ List.mem_cons_self)
            (fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
          (hLeaf (S₁.map args).refute List.mem_cons_self))
      · exact substitution5_neg_left_single c args (S₂ :: rest) (List.cons_ne_nil S₂ rest)
          (.form .neg (branchFormula (S₂ :: rest) (List.cons_ne_nil S₂ rest) args) :: Γ)
          List.mem_cons_self fun U hU ↦ SCInfProves.weaken
            (fun _ hx ↦ (List.mem_cons.mp hx).elim
              (fun h ↦ h ▸ List.mem_cons_self)
              (fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            (hLeaf U (List.mem_cons_of_mem _ hU))

private theorem substitution5_neg_left_branches {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) :
    ∀ (bs : List (List (RExpr (Fin n)))) (hNe : ∀ b ∈ bs, b ≠ [])
      (acc : List (RExpr (Formula L α))) (Γ : List (RExpr (Formula L α))),
      (∀ (b : List (RExpr (Fin n))) (hb : b ∈ bs),
        .form .neg (branchFormula b (hNe b hb) args) ∈ Γ) →
      (∀ c₀ ∈ branchChoices (bs.map (List.map fun S ↦ (S.map args).refute)),
        acc ++ c₀ ∈ branchChoices (negSchemaBranches c args)) →
      (∀ U ∈ acc, SCInfProves L Γ U) →
      SCInfProves L Γ (.form .neg (.conn c args))
  | [], _, acc, Γ, _, hMem, hAcc =>
      SCInfProves.introNegR c args acc (by simpa using hMem [] List.mem_cons_self) hAcc
  | b :: rest, hNe, acc, Γ, hBs, hMem, hAcc => by
      have hbNe : b ≠ [] := hNe b List.mem_cons_self
      refine substitution5_neg_left_single c args b hbNe Γ (hBs b List.mem_cons_self) fun U hU ↦ ?_
      refine substitution5_neg_left_branches c args rest
        (fun b' hb' ↦ hNe b' (List.mem_cons_of_mem b hb')) (acc ++ [U]) (U :: Γ)
        (fun b' hb' ↦ List.mem_cons_of_mem U (hBs b' (List.mem_cons_of_mem b hb')))
        (fun c₀ hc₀ ↦ ?_) (fun V hV ↦ ?_)
      · simpa only [List.append_assoc, List.singleton_append] using
          hMem (U :: c₀) (mem_branchChoices_cons.mpr ⟨U, hU, c₀, hc₀, rfl⟩)
      · rcases List.mem_append.mp hV with hV' | hV'
        · exact SCInfProves.wl U (hAcc V hV')
        · rw [List.mem_singleton] at hV'
          subst hV'
          exact SCInfProves.mem_ctx List.mem_cons_self

private theorem substitution5_neg_left {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    SCInfProves L [.form .neg (connDefiningFormula c args)] (.form .neg (.conn c args)) := by
  rw [connDefiningFormula_def, schemaDefiningFormula_eq]
  obtain ⟨d, ds, hL, hFoldD⟩ := foldDisjNE_eq_foldDisj1
    (mapBranches_ne_nil (fun b hb ↦ branchFormula b hb args)
      (L.schema c).branches_ne_nil (L.schema c).premises_ne_nil)
  rw [hFoldD]
  refine neg_foldDisj1_left d ds ?_
  refine substitution5_neg_left_branches c args (L.schema c).branches
    (L.schema c).premises_ne_nil [] _ (fun b hb ↦ ?_) (fun c₀ hc₀ ↦ hc₀)
    (fun _ h ↦ nomatch h)
  have hMemPmap : branchFormula b ((L.schema c).premises_ne_nil b hb) args ∈ d :: ds := by
    rw [← hL, mem_mapBranches]
    exact ⟨b, hb, (L.schema c).premises_ne_nil b hb, rfl⟩
  rcases List.mem_cons.mp hMemPmap with hEq | hInDs
  · rw [hEq]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left [] (List.mem_map_of_mem hInDs))

/-- Functional completeness schema equivalence in $\texttt{SC}_\infty$: every $n$-ary connective
`c` applied to `args` is strictly equivalent to its explicit $\{{\sim}, \wedge, \vee,
\rightarrow\}$-defining formula `connDefiningFormula c args`. -/
theorem theorem_substitution5 {n : ℕ} (c : L.Conn n) (args : Fin n → Formula L α) :
    StrictEquiv L (.form .pos (.conn c args)) (.form .pos (connDefiningFormula c args)) :=
  ⟨⟨substitution5_pos_left c args, substitution5_neg_left c args⟩,
   ⟨substitution5_pos_right c args, substitution5_neg_right c args⟩⟩

/-- Contextual replacement of any connective application `.conn c args` by its explicit
$\mathtt{C}$-fragment defining formula inside an arbitrary single-hole formula context `C`. -/
theorem theorem_substitution5_ctx (C : FormulaCtx L α) {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) :
    StrictEquiv L (.form .pos (C.plug (.conn c args)))
      (.form .pos (C.plug (connDefiningFormula c args))) :=
  StrictEquivIn.formulaCtx C (theorem_substitution5 c args)

/-- Contextual replacement of any connective application `.conn c args` by its explicit
$\mathtt{C}$-fragment defining formula inside an arbitrary single-hole formula-in-$R$-expression
context `C`. -/
theorem theorem_substitution5_rexprCtx (C : RExprFormulaCtx L α) {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) :
    StrictEquiv L (C.plug (.conn c args)) (C.plug (connDefiningFormula c args)) :=
  StrictEquivIn.rexprFormulaCtx C (theorem_substitution5 c args)

end Substitution5

end Papers.arxiv_2507_06854
