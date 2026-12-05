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

public import Papers.arxiv_2507_06854.RExpr

/-!
# Higher-Order Sequent Calculus $\texttt{SC}_\infty$ and Substitution Theorems

Bilateral higher-order sequent calculus $\texttt{SC}_\infty$ over arbitrary Kutschera languages,
strict entailment $\Rightarrow^s$ and strict equivalence $\Leftrightarrow^s$, the three general
substitution theorems (`theorem_substitution`, `theorem_substitution2`, `theorem_substitution3`),
and derived left/right introduction rules for the connexive base $\{{\sim}, \wedge, \vee,
\rightarrow\}$.

## Main declarations

- `SCInfDerives`, `SCInfProves`, `SCInfProvesList`: higher-order sequent calculus
  $\texttt{SC}_\infty$ with structural rules ($RF, WL, PL, CL, Cut$), higher-order implication
  introduction rules ($RI^+, LI^+, RI^-, LI^-$), and generalized connective schemata (I)–(IV).
- `SCInfProves.weaken`: full structural admissibility (weakening, permutation, contraction).
- `strictEquivExprs`, `StrictEquivIn`, `StrictEquiv`: strict equivalence $\Leftrightarrow^s$ on
  $R$-expressions.
- `theorem_substitution`: replacement of an $R$-subformula occurrence $U_S \mapsto U_T$ under
  $S \Leftrightarrow^s T$.
- `theorem_substitution2`: replacement of a subformula occurrence $C_A \mapsto C_B$ under
  $A \Leftrightarrow^s B$.
- `theorem_substitution3`: replacement of a formula occurrence inside an arbitrary $R$-expression
  $S_A \mapsto S_B$ under $A \Leftrightarrow^s B$.
- Derived operator rules for $\{{\sim}, \wedge, \vee, \rightarrow\}$, equivalence with the
  standard rules $\rightarrow L^*, \rightarrow R^*, \rightarrow L^*_-, \rightarrow R^*_-$, and
  strict equivalences `strictEquiv_imp`
  ($\vdash A \rightarrow B \Leftrightarrow^s (A \Rightarrow B)$) and `strictEquiv_neg`
  ($\vdash {\sim} A \Leftrightarrow^s -A$).

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`:
  - Section 4: higher-order calculus (`SCInfDerives`).
  - Section 5: schemata (I)–(IV), strict equivalence (`StrictEquiv`), Theorems 5.1–5.3
    (`theorem_substitution`, `theorem_substitution2`, `theorem_substitution3`), and operator rules
    for $\{{\sim}, \wedge, \vee, \rightarrow\}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u v

/-! ### Higher-Order Sequent Calculus $\texttt{SC}_\infty$ -/

/-- Negated introduction premises for schema (III)–(IV), replacing each premise $S_{i k}$ with its
meta-refutation $-S_{i k}$ (respecting the convention $--S = S$). -/
@[expose, simp] def negSchemaBranches {L : KutscheraLanguage.{u}} {α : Type v} {n : ℕ}
    (c : L.Conn n) (args : Fin n → Formula L α) : List (List (RExpr (Formula L α))) :=
  (L.schema c).branches.map (List.map (fun S ↦ (S.map args).refute))

/-- Derivation trees in the bilateral higher-order sequent calculus $\texttt{SC}_\infty$ over
Kutschera language `L`. -/
inductive SCInfDerives (L : KutscheraLanguage.{u}) {α : Type v} :
    List (RExpr (Formula L α)) → RExpr (Formula L α) → Type (max u v)
  /-- Axiom of reflexivity $RF$: $S \Rightarrow S$. -/
  | rf (S : RExpr (Formula L α)) : SCInfDerives L [S] S
  /-- Weakening left $WL$: $\Delta, T \Rightarrow S$ from $\Delta \Rightarrow S$. -/
  | wl {Δ : List (RExpr (Formula L α))} (T : RExpr (Formula L α)) {S : RExpr (Formula L α)} :
      SCInfDerives L Δ S → SCInfDerives L (T :: Δ) S
  /-- Permutation left $PL$: exchanging two adjacent antecedent $R$-expressions. -/
  | pl (Δ₁ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α))
      (Δ₂ : List (RExpr (Formula L α))) {U : RExpr (Formula L α)} :
      SCInfDerives L (Δ₁ ++ S :: T :: Δ₂) U → SCInfDerives L (Δ₁ ++ T :: S :: Δ₂) U
  /-- Contraction left $CL$: contracting duplicate antecedent $R$-expressions. -/
  | cl (S : RExpr (Formula L α)) {Δ : List (RExpr (Formula L α))} {T : RExpr (Formula L α)} :
      SCInfDerives L (S :: S :: Δ) T → SCInfDerives L (S :: Δ) T
  /-- Cut rule $Cut$: eliminating an intermediate $R$-expression $S$. -/
  | cut {Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)} :
      SCInfDerives L Δ S → SCInfDerives L (S :: Δ) T → SCInfDerives L Δ T
  /-- Right positive sequent introduction $RI^+$. -/
  | riPos {Γ Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
      SCInfDerives L (Γ ++ Δ) S → SCInfDerives L Γ (.seq .pos Δ S)
  /-- Left positive sequent introduction $LI^+$. -/
  | liPos {Γ Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)} :
      (∀ U ∈ Δ, SCInfDerives L Γ U) →
      SCInfDerives L (S :: Γ) T →
      SCInfDerives L (.seq .pos Δ S :: Γ) T
  /-- Right negative sequent introduction $RI^-$ (with $--S = S$). -/
  | riNeg {Δ Γ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
      SCInfDerives L (Δ ++ Γ) S.refute → SCInfDerives L Δ (.seq .neg Γ S)
  /-- Left negative sequent introduction $LI^-$ (with $--S = S$). -/
  | liNeg {Δ Γ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)} :
      (∀ U ∈ Γ, SCInfDerives L Δ U) →
      SCInfDerives L (S.refute :: Δ) T →
      SCInfDerives L (.seq .neg Γ S :: Δ) T
  /-- Generalized schema (I) introducing a positive $n$-ary connective on the right. -/
  | introPosR {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
      (args : Fin n → Formula L α) (b : List (RExpr (Fin n)))
      (hb : b ∈ (L.schema c).branches) :
      (∀ S ∈ b, SCInfDerives L Δ (S.map args)) →
      SCInfDerives L Δ (.form .pos (.conn c args))
  /-- Generalized schema (II) introducing a positive $n$-ary connective on the left. -/
  | introPosL {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
      (args : Fin n → Formula L α) {T : RExpr (Formula L α)} :
      (∀ b ∈ (L.schema c).branches, SCInfDerives L (b.map (RExpr.map args) ++ Δ) T) →
      SCInfDerives L (.form .pos (.conn c args) :: Δ) T
  /-- Generalized schema (III) introducing a negated $n$-ary connective on the right. -/
  | introNegR {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
      (args : Fin n → Formula L α) (choice : List (RExpr (Formula L α)))
      (hc : choice ∈ branchChoices (negSchemaBranches c args)) :
      (∀ U ∈ choice, SCInfDerives L Δ U) →
      SCInfDerives L Δ (.form .neg (.conn c args))
  /-- Generalized schema (IV) introducing a negated $n$-ary connective on the left. -/
  | introNegL {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
      (args : Fin n → Formula L α) {T : RExpr (Formula L α)} :
      (∀ choice ∈ branchChoices (negSchemaBranches c args), SCInfDerives L (choice ++ Δ) T) →
      SCInfDerives L (.form .neg (.conn c args) :: Δ) T

/-- Provability $\Delta \vdash S$ in $\texttt{SC}_\infty$. -/
@[expose] def SCInfProves (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S : RExpr (Formula L α)) : Prop :=
  Nonempty (SCInfDerives L Δ S)

/-- Definitional expansion of `SCInfProves`. -/
lemma scInfProves_def (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S : RExpr (Formula L α)) :
    SCInfProves L Δ S = Nonempty (SCInfDerives L Δ S) := rfl

/-- Characterization of `SCInfProves`. -/
@[simp, grind =] theorem scInfProves_iff (L : KutscheraLanguage.{u}) {α : Type v}
    {Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
    SCInfProves L Δ S ↔ Nonempty (SCInfDerives L Δ S) := Iff.rfl

/-- List provability $\Delta \vdash \Gamma$ in $\texttt{SC}_\infty$ ($\Delta \vdash S$ for every
$S \in \Gamma$). -/
@[expose] def SCInfProvesList (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ Γ : List (RExpr (Formula L α))) : Prop :=
  ∀ S ∈ Γ, SCInfProves L Δ S

/-- Definitional expansion of `SCInfProvesList`. -/
lemma scInfProvesList_def (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ Γ : List (RExpr (Formula L α))) :
    SCInfProvesList L Δ Γ = (∀ S ∈ Γ, SCInfProves L Δ S) := rfl

namespace SCInfProves

section Structural

variable {L : KutscheraLanguage.{u}} {α : Type v}

/-- Reflexivity $S \vdash S$ in $\texttt{SC}_\infty$. -/
theorem refl (S : RExpr (Formula L α)) : SCInfProves L [S] S :=
  ⟨.rf S⟩

/-- Left weakening $T, \Delta \vdash S$ from $\Delta \vdash S$. -/
theorem wl {Δ : List (RExpr (Formula L α))} (T : RExpr (Formula L α))
    {S : RExpr (Formula L α)} : SCInfProves L Δ S → SCInfProves L (T :: Δ) S
  | ⟨d⟩ => ⟨.wl T d⟩

/-- Prepending an arbitrary context $\Gamma$ on the left of $\Delta \vdash S$. -/
theorem append_left (Γ : List (RExpr (Formula L α))) {Δ : List (RExpr (Formula L α))}
    {S : RExpr (Formula L α)} (h : SCInfProves L Δ S) : SCInfProves L (Γ ++ Δ) S := by
  induction Γ with
  | nil => exact h
  | cons U rest ih => exact wl U ih

private theorem perm_append_left (Δ₁ : List (RExpr (Formula L α)))
    {Δ Δ' : List (RExpr (Formula L α))} (hp : Δ.Perm Δ') {S : RExpr (Formula L α)}
    (h : SCInfProves L (Δ₁ ++ Δ) S) : SCInfProves L (Δ₁ ++ Δ') S := by
  induction hp generalizing Δ₁ with
  | nil => exact h
  | cons x _ ih =>
      simpa only [List.append_assoc, List.singleton_append] using
        ih (Δ₁ ++ [x]) (by simpa only [List.append_assoc, List.singleton_append] using h)
  | swap y x l =>
      rcases h with ⟨d⟩
      exact ⟨.pl Δ₁ x y l d⟩
  | trans _ _ ih₁ ih₂ =>
      exact ih₂ Δ₁ (ih₁ Δ₁ h)

/-- Admissibility of antecedent permutation in `SCInfProves`. -/
theorem perm {Δ Δ' : List (RExpr (Formula L α))} {S : RExpr (Formula L α)}
    (hp : Δ.Perm Δ') (h : SCInfProves L Δ S) : SCInfProves L Δ' S :=
  perm_append_left [] hp h

/-- Left contraction $S, \Delta \vdash T$ from $S, S, \Delta \vdash T$. -/
theorem cl (S : RExpr (Formula L α)) {Δ : List (RExpr (Formula L α))} {T : RExpr (Formula L α)} :
    SCInfProves L (S :: S :: Δ) T → SCInfProves L (S :: Δ) T
  | ⟨d⟩ => ⟨.cl S d⟩

/-- Cut rule: from $\Delta \vdash S$ and $S, \Delta \vdash T$ infer $\Delta \vdash T$. -/
theorem cut {Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)} :
    SCInfProves L Δ S → SCInfProves L (S :: Δ) T → SCInfProves L Δ T
  | ⟨d₁⟩, ⟨d₂⟩ => ⟨.cut d₁ d₂⟩

/-- Cut with arbitrary context order on the second premise ($\Delta \vdash S$ and
$\Gamma_1, S, \Gamma_2 \vdash T$ where $\Gamma_1 ++ \Gamma_2 = \Delta$). -/
theorem cut_middle (Γ₁ : List (RExpr (Formula L α))) (S : RExpr (Formula L α))
    (Γ₂ : List (RExpr (Formula L α))) {T : RExpr (Formula L α)}
    (h₁ : SCInfProves L (Γ₁ ++ Γ₂) S) (h₂ : SCInfProves L (Γ₁ ++ S :: Γ₂) T) :
    SCInfProves L (Γ₁ ++ Γ₂) T :=
  cut h₁ (perm List.perm_middle h₂)

/-- Right positive sequent introduction $RI^+$. -/
theorem riPos {Γ Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
    SCInfProves L (Γ ++ Δ) S → SCInfProves L Γ (.seq .pos Δ S)
  | ⟨d⟩ => ⟨.riPos d⟩

/-- Left positive sequent introduction $LI^+$. -/
theorem liPos {Γ Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)}
    (hΔ : SCInfProvesList L Γ Δ) (hS : SCInfProves L (S :: Γ) T) :
    SCInfProves L (.seq .pos Δ S :: Γ) T :=
  ⟨.liPos (fun U hU ↦ (hΔ U hU).some) hS.some⟩

/-- Right negative sequent introduction $RI^-$. -/
theorem riNeg {Δ Γ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
    SCInfProves L (Δ ++ Γ) S.refute → SCInfProves L Δ (.seq .neg Γ S)
  | ⟨d⟩ => ⟨.riNeg d⟩

/-- Left negative sequent introduction $LI^-$. -/
theorem liNeg {Δ Γ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)}
    (hΓ : SCInfProvesList L Δ Γ) (hS : SCInfProves L (S.refute :: Δ) T) :
    SCInfProves L (.seq .neg Γ S :: Δ) T :=
  ⟨.liNeg (fun U hU ↦ (hΓ U hU).some) hS.some⟩

/-- Generalized schema (I) introducing a positive $n$-ary connective on the right. -/
theorem introPosR {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) (b : List (RExpr (Fin n)))
    (hb : b ∈ (L.schema c).branches)
    (hPrem : ∀ S ∈ b, SCInfProves L Δ (S.map args)) :
    SCInfProves L Δ (.form .pos (.conn c args)) :=
  ⟨.introPosR c args b hb fun S hS ↦ (hPrem S hS).some⟩

/-- Generalized schema (II) introducing a positive $n$-ary connective on the left. -/
theorem introPosL {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) {T : RExpr (Formula L α)}
    (hBranches : ∀ b ∈ (L.schema c).branches, SCInfProves L (b.map (RExpr.map args) ++ Δ) T) :
    SCInfProves L (.form .pos (.conn c args) :: Δ) T :=
  ⟨.introPosL c args fun b hb ↦ (hBranches b hb).some⟩

/-- Generalized schema (III) introducing a negated $n$-ary connective on the right. -/
theorem introNegR {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) (choice : List (RExpr (Formula L α)))
    (hc : choice ∈ branchChoices (negSchemaBranches c args))
    (hChoice : ∀ U ∈ choice, SCInfProves L Δ U) :
    SCInfProves L Δ (.form .neg (.conn c args)) :=
  ⟨.introNegR c args choice hc fun U hU ↦ (hChoice U hU).some⟩

/-- Generalized schema (IV) introducing a negated $n$-ary connective on the left. -/
theorem introNegL {Δ : List (RExpr (Formula L α))} {n : ℕ} (c : L.Conn n)
    (args : Fin n → Formula L α) {T : RExpr (Formula L α)}
    (hChoices : ∀ choice ∈ branchChoices (negSchemaBranches c args),
      SCInfProves L (choice ++ Δ) T) :
    SCInfProves L (.form .neg (.conn c args) :: Δ) T :=
  ⟨.introNegL c args fun choice hc ↦ (hChoices choice hc).some⟩

/-- Identity from membership: if $U \in \Delta$, then $\Delta \vdash U$. -/
theorem mem_ctx {Δ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)} (h : U ∈ Δ) :
    SCInfProves L Δ U := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem h
  have h1 : SCInfProves L ((before ++ after) ++ [U]) U := append_left (before ++ after) (refl U)
  have h2 : SCInfProves L (U :: (before ++ after)) U :=
    perm (List.perm_append_singleton U (before ++ after)) h1
  exact perm List.perm_middle.symm h2

/-- Contracting a duplicate occurrence of `X` already present in `Δ`. -/
theorem contract_mem {Δ : List (RExpr (Formula L α))} {X S : RExpr (Formula L α)}
    (hX : X ∈ Δ) (h : SCInfProves L (X :: Δ) S) : SCInfProves L Δ S := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hX
  have h1 : SCInfProves L (X :: X :: (before ++ after)) S :=
    perm (List.Perm.cons X List.perm_middle) h
  exact perm List.perm_middle.symm (cl X h1)

/-- Full structural admissibility (weakening, permutation, contraction) in `SCInfProves`. -/
theorem weaken {Δ Δ' : List (RExpr (Formula L α))} {S : RExpr (Formula L α)}
    (hSub : ∀ U ∈ Δ, U ∈ Δ') (h : SCInfProves L Δ S) : SCInfProves L Δ' S := by
  induction Δ generalizing Δ' S with
  | nil => simpa using append_left Δ' h
  | cons X rest ih =>
      have hX : X ∈ Δ' := hSub X List.mem_cons_self
      have hRest : ∀ U ∈ rest, U ∈ Δ' := fun U hU ↦ hSub U (List.mem_cons_of_mem X hU)
      have hSeq : SCInfProves L Δ' (.seq .pos [X] S) :=
        ih hRest (riPos (perm (List.perm_append_singleton X rest).symm h))
      have hCut : SCInfProves L (X :: Δ') S :=
        cut (wl X hSeq) (liPos (fun U hU ↦ by
          rw [List.mem_singleton] at hU; subst hU; exact mem_ctx List.mem_cons_self)
          (mem_ctx List.mem_cons_self))
      exact contract_mem hX hCut

/-- Appending extra premises on the right of an antecedent list. -/
theorem append_right {Δ : List (RExpr (Formula L α))} (Γ : List (RExpr (Formula L α)))
    {S : RExpr (Formula L α)} (h : SCInfProves L Δ S) : SCInfProves L (Δ ++ Γ) S :=
  weaken (fun _ hx ↦ List.mem_append_left Γ hx) h

/-- Multi-cut: eliminating an entire prefix `Γ` of premises from `Γ ++ Δ ⊢ T` using
`Δ ⊢ Γ`. -/
theorem cut_list {Δ Γ : List (RExpr (Formula L α))} {T : RExpr (Formula L α)}
    (hΓ : SCInfProvesList L Δ Γ) (hT : SCInfProves L (Γ ++ Δ) T) : SCInfProves L Δ T := by
  induction Γ generalizing Δ with
  | nil => exact hT
  | cons U rest ih =>
      have hU : SCInfProves L (rest ++ Δ) U :=
        append_left rest (hΓ U List.mem_cons_self)
      have hCut : SCInfProves L (rest ++ Δ) T := cut hU hT
      exact ih (fun V hV ↦ hΓ V (List.mem_cons_of_mem U hV)) hCut

/-- Deriving $S, \Delta \vdash T$ from $\Delta \vdash (S \Rightarrow T)$. -/
theorem mp_seq {Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)}
    (h : SCInfProves L Δ (.seq .pos [S] T)) : SCInfProves L (S :: Δ) T :=
  cut (wl S h) (liPos (fun U hU ↦ by
    rw [List.mem_singleton] at hU; subst hU; exact mem_ctx List.mem_cons_self)
    (mem_ctx List.mem_cons_self))

/-- Deriving $\Delta \vdash (S \Rightarrow T)$ from $S, \Delta \vdash T$. -/
theorem seq_of_mp {Δ : List (RExpr (Formula L α))} {S T : RExpr (Formula L α)}
    (h : SCInfProves L (S :: Δ) T) : SCInfProves L Δ (.seq .pos [S] T) :=
  riPos (perm (List.perm_append_singleton S Δ).symm h)

/-- Deriving $\Delta \vdash -S$ from $\Delta \vdash -([] \Rightarrow S)$. -/
theorem mp_neg_nil_seq {Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)}
    (h : SCInfProves L Δ (.seq .neg [] S)) : SCInfProves L Δ S.refute :=
  cut h (liNeg (fun _ hU ↦ nomatch hU) (mem_ctx List.mem_cons_self))

/-- Bidirectional equivalence for $RI^+$:
$\Gamma \vdash (\Delta \Rightarrow S) \iff \Gamma, \Delta \vdash S$. -/
theorem riPos_iff {Γ Δ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
    SCInfProves L Γ (.seq .pos Δ S) ↔ SCInfProves L (Γ ++ Δ) S := by
  refine ⟨fun h ↦ ?_, riPos⟩
  exact cut (append_right Δ h)
    (liPos (fun U hU ↦ mem_ctx (List.mem_append_right Γ hU)) (mem_ctx List.mem_cons_self))

/-- Bidirectional equivalence for $RI^-$ (including the reverse rule from Section 4):
$\Delta \vdash -(\Gamma \Rightarrow S) \iff \Delta, \Gamma \vdash -S$. -/
theorem riNeg_iff {Δ Γ : List (RExpr (Formula L α))} {S : RExpr (Formula L α)} :
    SCInfProves L Δ (.seq .neg Γ S) ↔ SCInfProves L (Δ ++ Γ) S.refute := by
  refine ⟨fun h ↦ ?_, riNeg⟩
  exact cut (append_right Γ h)
    (liNeg (fun U hU ↦ mem_ctx (List.mem_append_right Δ hU)) (mem_ctx List.mem_cons_self))

end Structural

end SCInfProves

/-! ### Strict Entailment ($\Rightarrow^s$), Strict Equivalence ($\Leftrightarrow^s$), and
Substitution Theorems -/

/-- List of the two sequents expressing strict entailment $S \Rightarrow^s T$:
$(S \Rightarrow T)$ and $(-T \Rightarrow -S)$. -/
@[expose] def strictEntailsExprs {F : Type u} (S T : RExpr F) : List (RExpr F) :=
  [.seq .pos [S] T, .seq .pos [T.refute] S.refute]

/-- List of the four sequents expressing strict equivalence $S \Leftrightarrow^s T$:
$S \Rightarrow^s T$ and $T \Rightarrow^s S$. -/
@[expose] def strictEquivExprs {F : Type u} (S T : RExpr F) : List (RExpr F) :=
  strictEntailsExprs S T ++ strictEntailsExprs T S

/-- Strict entailment $S \Rightarrow^s T$ relative to context $\Delta$:
$S, \Delta \vdash T$ and $-T, \Delta \vdash -S$. -/
@[expose] def StrictEntailsIn (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) : Prop :=
  SCInfProves L (S :: Δ) T ∧ SCInfProves L (T.refute :: Δ) S.refute

/-- Definitional expansion of `StrictEntailsIn`. -/
lemma strictEntailsIn_def (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) :
    StrictEntailsIn L Δ S T =
      (SCInfProves L (S :: Δ) T ∧ SCInfProves L (T.refute :: Δ) S.refute) := rfl

/-- Strict equivalence $S \Leftrightarrow^s T$ relative to context $\Delta$:
$S \Rightarrow^s T$ and $T \Rightarrow^s S$. -/
@[expose] def StrictEquivIn (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) : Prop :=
  StrictEntailsIn L Δ S T ∧ StrictEntailsIn L Δ T S

/-- Definitional expansion of `StrictEquivIn`. -/
lemma strictEquivIn_def (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) :
    StrictEquivIn L Δ S T = (StrictEntailsIn L Δ S T ∧ StrictEntailsIn L Δ T S) := rfl

/-- Unconditional strict equivalence $\vdash S \Leftrightarrow^s T$ in $\texttt{SC}_\infty$. -/
abbrev StrictEquiv (L : KutscheraLanguage.{u}) {α : Type v}
    (S T : RExpr (Formula L α)) : Prop :=
  StrictEquivIn L [] S T

/-- Equivalence between `StrictEntailsIn L Δ S T` and list provability of
`strictEntailsExprs S T`. -/
theorem strictEntailsIn_iff_provesList (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) :
    StrictEntailsIn L Δ S T ↔ SCInfProvesList L Δ (strictEntailsExprs S T) := by
  simp only [StrictEntailsIn, SCInfProvesList, strictEntailsExprs, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨SCInfProves.seq_of_mp h1, SCInfProves.seq_of_mp h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨SCInfProves.mp_seq h1, SCInfProves.mp_seq h2⟩⟩

/-- Equivalence between `StrictEquivIn L Δ S T` and list provability of
`strictEquivExprs S T`. -/
theorem strictEquivIn_iff_provesList (L : KutscheraLanguage.{u}) {α : Type v}
    (Δ : List (RExpr (Formula L α))) (S T : RExpr (Formula L α)) :
    StrictEquivIn L Δ S T ↔ SCInfProvesList L Δ (strictEquivExprs S T) := by
  simp only [StrictEquivIn, strictEntailsIn_iff_provesList, SCInfProvesList,
    strictEquivExprs, List.mem_append]
  constructor
  · rintro ⟨hST, hTS⟩ U (h | h)
    · exact hST U h
    · exact hTS U h
  · intro h
    exact ⟨fun U hU ↦ h U (Or.inl hU), fun U hU ↦ h U (Or.inr hU)⟩

/-- Any $R$-expression `S` and `T` satisfy `StrictEquivIn L (strictEquivExprs S T) S T`. -/
theorem strictEquivIn_self_exprs (L : KutscheraLanguage.{u}) {α : Type v}
    (S T : RExpr (Formula L α)) : StrictEquivIn L (strictEquivExprs S T) S T :=
  (strictEquivIn_iff_provesList L (strictEquivExprs S T) S T).mpr
    (fun _ h ↦ SCInfProves.mem_ctx h)

namespace StrictEntailsIn

variable {L : KutscheraLanguage.{u}} {α : Type v} {Δ Δ' : List (RExpr (Formula L α))}

/-- Reflexivity of strict entailment $S \Rightarrow^s S$. -/
theorem refl (Δ : List (RExpr (Formula L α))) (S : RExpr (Formula L α)) :
    StrictEntailsIn L Δ S S :=
  ⟨SCInfProves.mem_ctx List.mem_cons_self, SCInfProves.mem_ctx List.mem_cons_self⟩

/-- Weakening of context in `StrictEntailsIn`. -/
theorem weaken (hSub : ∀ U ∈ Δ, U ∈ Δ') {S T : RExpr (Formula L α)} :
    StrictEntailsIn L Δ S T → StrictEntailsIn L Δ' S T
  | ⟨h1, h2⟩ =>
      ⟨SCInfProves.weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hSub _)))
        h1,
       SCInfProves.weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hSub _)))
        h2⟩

/-- Transitivity of strict entailment: $R \Rightarrow^s S$ and $S \Rightarrow^s T$ imply
$R \Rightarrow^s T$. -/
theorem trans {R S T : RExpr (Formula L α)}
    (h1 : StrictEntailsIn L Δ R S) (h2 : StrictEntailsIn L Δ S T) :
    StrictEntailsIn L Δ R T :=
  ⟨SCInfProves.cut h1.1 (SCInfProves.weaken (fun _ hx ↦
      List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (List.mem_cons_of_mem R))) h2.1),
   SCInfProves.cut h2.2 (SCInfProves.weaken (fun _ hx ↦
      List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (List.mem_cons_of_mem T.refute))) h1.2)⟩

end StrictEntailsIn

namespace StrictEquivIn

variable {L : KutscheraLanguage.{u}} {α : Type v} {Δ Δ' : List (RExpr (Formula L α))}

/-- Reflexivity of strict equivalence $S \Leftrightarrow^s S$. -/
theorem refl (Δ : List (RExpr (Formula L α))) (S : RExpr (Formula L α)) :
    StrictEquivIn L Δ S S :=
  ⟨StrictEntailsIn.refl Δ S, StrictEntailsIn.refl Δ S⟩

/-- Symmetry of strict equivalence. -/
theorem symm {S T : RExpr (Formula L α)} :
    StrictEquivIn L Δ S T → StrictEquivIn L Δ T S
  | ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- Weakening of context in `StrictEquivIn`. -/
theorem weaken (hSub : ∀ U ∈ Δ, U ∈ Δ') {S T : RExpr (Formula L α)} :
    StrictEquivIn L Δ S T → StrictEquivIn L Δ' S T
  | ⟨h1, h2⟩ => ⟨h1.weaken hSub, h2.weaken hSub⟩

/-- Transitivity of strict equivalence. -/
theorem trans {R S T : RExpr (Formula L α)}
    (h1 : StrictEquivIn L Δ R S) (h2 : StrictEquivIn L Δ S T) :
    StrictEquivIn L Δ R T :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Congruence of strict equivalence under meta-refutation `-S` (using `--S = S`). -/
theorem refute {S T : RExpr (Formula L α)} (h : StrictEquivIn L Δ S T) :
    StrictEquivIn L Δ S.refute T.refute := by
  rcases h with ⟨⟨hST, hTSn⟩, ⟨hTS, hSTn⟩⟩
  refine ⟨⟨hSTn, ?_⟩, ⟨hTSn, ?_⟩⟩
  · simpa only [RExpr.refute_refute] using hTS
  · simpa only [RExpr.refute_refute] using hST

private theorem mem_of_forall₂ {U : RExpr (Formula L α)} :
    ∀ {l₁ l₂ : List (RExpr (Formula L α))},
      List.Forall₂ (StrictEquivIn L Δ) l₁ l₂ →
      U ∈ l₁ → SCInfProves L (Δ ++ l₂) U
  | [], [], .nil, h => nomatch h
  | _ :: r₁, a₂ :: r₂, .cons ha hRest, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact SCInfProves.weaken (fun _ hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_append_right Δ List.mem_cons_self
          · exact List.mem_append_left (a₂ :: r₂) hx) ha.2.1
      · exact SCInfProves.weaken (fun _ hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left (a₂ :: r₂) hx
          · exact List.mem_append_right Δ (List.mem_cons_of_mem a₂ hx))
          (mem_of_forall₂ hRest h')

private theorem forall₂_symm {l₁ l₂ : List (RExpr (Formula L α))}
    (h : List.Forall₂ (StrictEquivIn L Δ) l₁ l₂) :
    List.Forall₂ (StrictEquivIn L Δ) l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha.symm ih

private theorem entails_seq {ante₁ ante₂ : List (RExpr (Formula L α))}
    {succ₁ succ₂ : RExpr (Formula L α)}
    (hAnte : List.Forall₂ (StrictEquivIn L Δ) ante₁ ante₂)
    (hSucc : StrictEquivIn L Δ succ₁ succ₂) :
    StrictEntailsIn L Δ (.seq .pos ante₁ succ₁) (.seq .pos ante₂ succ₂) := by
  constructor
  · apply SCInfProves.riPos
    apply SCInfProves.liPos
    · intro U hU
      exact mem_of_forall₂ hAnte hU
    · exact SCInfProves.weaken (fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem succ₁ (List.mem_append_left ante₂ hx)) hSucc.1.1
  · change SCInfProves L (.seq .neg ante₂ succ₂ :: Δ) (.seq .neg ante₁ succ₁)
    apply SCInfProves.riNeg
    apply SCInfProves.liNeg
    · intro U hU
      exact mem_of_forall₂ (forall₂_symm hAnte) hU
    · exact SCInfProves.weaken (fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem succ₂.refute (List.mem_append_left ante₁ hx)) hSucc.1.2

/-- Congruence of strict equivalence under positive sequent formation `Δ ⇒ T`. -/
theorem seq {ante₁ ante₂ : List (RExpr (Formula L α))}
    {succ₁ succ₂ : RExpr (Formula L α)}
    (hAnte : List.Forall₂ (StrictEquivIn L Δ) ante₁ ante₂)
    (hSucc : StrictEquivIn L Δ succ₁ succ₂) :
    StrictEquivIn L Δ (.seq .pos ante₁ succ₁) (.seq .pos ante₂ succ₂) :=
  ⟨entails_seq hAnte hSucc, entails_seq (forall₂_symm hAnte) hSucc.symm⟩

private theorem forall₂_refl {l : List (RExpr (Formula L α))} :
    List.Forall₂ (StrictEquivIn L Δ) l l := by
  induction l with
  | nil => exact .nil
  | cons u us ih => exact .cons (refl Δ u) ih

private theorem forall₂_replace {before after : List (RExpr (Formula L α))}
    {U₁ U₂ : RExpr (Formula L α)} (hU : StrictEquivIn L Δ U₁ U₂) :
    List.Forall₂ (StrictEquivIn L Δ) (before ++ U₁ :: after) (before ++ U₂ :: after) := by
  induction before with
  | nil => exact .cons hU forall₂_refl
  | cons x xs ih => exact .cons (refl Δ x) ih

/-- Congruence of strict equivalence under arbitrary single-hole $R$-expression contexts
`RExprCtx`. -/
theorem rexprCtx (C : RExprCtx (Formula L α)) {S T : RExpr (Formula L α)}
    (h : StrictEquivIn L Δ S T) : StrictEquivIn L Δ (C.plug S) (C.plug T) := by
  induction C with
  | hole => exact h
  | neg _ ih => exact ih.refute
  | seqLeft before _ after succ ih => exact seq (forall₂_replace ih) (refl Δ succ)
  | seqRight ante _ ih => exact seq forall₂_refl ih

mutual
  /-- Congruence of `RExpr.map` under pointwise strict equivalence of formula arguments. -/
  theorem map {n : ℕ} {f g : Fin n → Formula L α}
      (hArgs : ∀ i, StrictEquivIn L Δ (.form .pos (f i)) (.form .pos (g i)))
      (S : RExpr (Fin n)) : StrictEquivIn L Δ (S.map f) (S.map g) :=
    match S with
    | .form .pos i => hArgs i
    | .form .neg i => (hArgs i).refute
    | .seq .pos ante succ => by
        rw [RExpr.map_seq, RExpr.map_seq]
        exact seq (mapList hArgs ante) (map hArgs succ)
    | .seq .neg ante succ => by
        rw [RExpr.map_seq, RExpr.map_seq]
        exact (seq (mapList hArgs ante) (map hArgs succ)).refute

  private theorem mapList {n : ℕ} {f g : Fin n → Formula L α}
      (hArgs : ∀ i, StrictEquivIn L Δ (.form .pos (f i)) (.form .pos (g i))) :
      ∀ l : List (RExpr (Fin n)),
        List.Forall₂ (StrictEquivIn L Δ) (l.map (RExpr.map f)) (l.map (RExpr.map g))
    | [] => .nil
    | u :: us => .cons (map hArgs u) (mapList hArgs us)
end

private theorem entails_conn {n : ℕ} (c : L.Conn n) {f g : Fin n → Formula L α}
    (hArgs : ∀ i, StrictEquivIn L Δ (.form .pos (f i)) (.form .pos (g i))) :
    StrictEntailsIn L Δ (.form .pos (.conn c f)) (.form .pos (.conn c g)) := by
  constructor
  · refine SCInfProves.introPosL c f fun b hb ↦ SCInfProves.introPosR c g b hb fun S hS ↦ ?_
    have hSub : ∀ U ∈ S.map f :: Δ, U ∈ b.map (RExpr.map f) ++ Δ := fun _ hx ↦
      (List.mem_cons.mp hx).elim
        (fun hEq ↦ hEq ▸ List.mem_append_left Δ (List.mem_map.mpr ⟨S, hS, rfl⟩))
        (fun hΔ ↦ List.mem_append_right _ hΔ)
    exact SCInfProves.weaken hSub (map hArgs S).1.1
  · refine SCInfProves.introNegL c g fun choice hc ↦ ?_
    rw [negSchemaBranches, branchChoices_map, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    have hcA : c₀.map (fun S ↦ (S.map f).refute) ∈ branchChoices (negSchemaBranches c f) := by
      rw [negSchemaBranches, branchChoices_map, List.mem_map]
      exact ⟨c₀, hc₀, rfl⟩
    refine SCInfProves.introNegR c f _ hcA fun U hU ↦ ?_
    rw [List.mem_map] at hU
    rcases hU with ⟨S, hS, rfl⟩
    have hSub : ∀ V ∈ (S.map g).refute :: Δ, V ∈ c₀.map (fun S ↦ (S.map g).refute) ++ Δ :=
      fun _ hx ↦ (List.mem_cons.mp hx).elim
        (fun hEq ↦ hEq ▸ List.mem_append_left Δ (List.mem_map.mpr ⟨S, hS, rfl⟩))
        (fun hΔ ↦ List.mem_append_right _ hΔ)
    exact SCInfProves.weaken hSub (map hArgs S).1.2

/-- Congruence of strict equivalence under applying an arbitrary $n$-ary connective `c`. -/
theorem conn {n : ℕ} (c : L.Conn n) {f g : Fin n → Formula L α}
    (hArgs : ∀ i, StrictEquivIn L Δ (.form .pos (f i)) (.form .pos (g i))) :
    StrictEquivIn L Δ (.form .pos (.conn c f)) (.form .pos (.conn c g)) :=
  ⟨entails_conn c hArgs, entails_conn c (fun i ↦ (hArgs i).symm)⟩

/-- Congruence of strict equivalence under single-hole formula contexts `FormulaCtx`. -/
theorem formulaCtx (C : FormulaCtx L α) {A B : Formula L α}
    (h : StrictEquivIn L Δ (.form .pos A) (.form .pos B)) :
    StrictEquivIn L Δ (.form .pos (C.plug A)) (.form .pos (C.plug B)) := by
  induction C with
  | hole => exact h
  | conn c idx ctx args ih =>
      refine conn c fun i ↦ ?_
      by_cases hi : i = idx
      · subst hi; simp [ih]
      · simp [hi, refl]

/-- Congruence of strict equivalence under single-hole formula-in-$R$-expression contexts
`RExprFormulaCtx`. -/
theorem rexprFormulaCtx (C : RExprFormulaCtx L α) {A B : Formula L α}
    (h : StrictEquivIn L Δ (.form .pos A) (.form .pos B)) :
    StrictEquivIn L Δ (C.plug A) (C.plug B) := by
  induction C with
  | form pol ctx =>
      cases pol with
      | pos => exact formulaCtx ctx h
      | neg => exact (formulaCtx ctx h).refute
  | neg _ ih => exact ih.refute
  | seqLeft before _ after succ ih => exact seq (forall₂_replace ih) (refl Δ succ)
  | seqRight ante _ ih => exact seq forall₂_refl ih

end StrictEquivIn

/-- $R$-expression substitution theorem: $S \Leftrightarrow^s T \vdash U_S \Leftrightarrow^s U_T$
for any single-hole $R$-expression context $U[\bullet]$. -/
theorem theorem_substitution {L : KutscheraLanguage.{u}} {α : Type v}
    (C : RExprCtx (Formula L α)) (S T : RExpr (Formula L α)) :
    SCInfProvesList L (strictEquivExprs S T) (strictEquivExprs (C.plug S) (C.plug T)) :=
  (strictEquivIn_iff_provesList L (strictEquivExprs S T) (C.plug S) (C.plug T)).mp
    ((strictEquivIn_self_exprs L S T).rexprCtx C)

/-- $R$-subformula form of the $R$-expression substitution theorem: whenever $S$ occurs as an
$R$-subformula of $U$, replacing that occurrence by $T$ yields $U_T$ with
$S \Leftrightarrow^s T \vdash U \Leftrightarrow^s U_T$. -/
theorem theorem_substitution_of_isRSubformula {L : KutscheraLanguage.{u}} {α : Type v}
    {S U : RExpr (Formula L α)} (hSub : RExpr.IsRSubformula S U) (T : RExpr (Formula L α)) :
    ∃ C : RExprCtx (Formula L α), C.plug S = U ∧ C.IsPositiveAt S ∧
      SCInfProvesList L (strictEquivExprs S T) (strictEquivExprs U (C.plug T)) := by
  obtain ⟨C, rfl, hPos⟩ := (RExprCtx.isRSubformula_iff_exists_ctx S U).mp hSub
  exact ⟨C, rfl, hPos, theorem_substitution C S T⟩

/-- Formula substitution theorem: $A \Leftrightarrow^s B \vdash C_A \Leftrightarrow^s C_B$
for any single-hole formula context $C[\bullet]$. -/
theorem theorem_substitution2 {L : KutscheraLanguage.{u}} {α : Type v}
    (C : FormulaCtx L α) (A B : Formula L α) :
    SCInfProvesList L (strictEquivExprs (.form .pos A) (.form .pos B))
      (strictEquivExprs (.form .pos (C.plug A)) (.form .pos (C.plug B))) :=
  (strictEquivIn_iff_provesList L _ _ _).mp
    ((strictEquivIn_self_exprs L (.form .pos A) (.form .pos B)).formulaCtx C)

/-- Generalized formula-in-$R$-expression substitution theorem:
$A \Leftrightarrow^s B \vdash S_A \Leftrightarrow^s S_B$ for any single-hole
formula-in-$R$-expression context $S[\bullet]$. -/
theorem theorem_substitution3 {L : KutscheraLanguage.{u}} {α : Type v}
    (C : RExprFormulaCtx L α) (A B : Formula L α) :
    SCInfProvesList L (strictEquivExprs (.form .pos A) (.form .pos B))
      (strictEquivExprs (C.plug A) (C.plug B)) :=
  (strictEquivIn_iff_provesList L _ _ _).mp
    ((strictEquivIn_self_exprs L (.form .pos A) (.form .pos B)).rexprFormulaCtx C)

/-! ### Derived Rules for the Connexive Connectives $\{{\sim}, \wedge, \vee, \rightarrow\}$ -/

namespace SCInfProves

section ConnexiveOperators

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

/-- Derived right introduction rule ${\sim} R$: from $\Delta \vdash -A$ infer
$\Delta \vdash {\sim} A$. -/
theorem negR {Δ : List (RExpr (Formula L α))} {A : Formula L α}
    (h : SCInfProves L Δ (.form .neg A)) : SCInfProves L Δ (.form .pos A.neg) := by
  refine introPosR HasConnexiveBase.neg ![A] [.form .neg 0] ?_ fun S hS ↦ ?_
  · rw [HasConnexiveBase.schema_neg]; exact List.mem_cons_self
  · rw [List.mem_singleton] at hS; subst hS; exact h

/-- Derived left introduction rule ${\sim} L$: from $\Delta, -A \vdash T$ infer
$\Delta, {\sim} A \vdash T$. -/
theorem negL {Δ : List (RExpr (Formula L α))} {A : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.form .neg A :: Δ) T) : SCInfProves L (.form .pos A.neg :: Δ) T := by
  refine introPosL HasConnexiveBase.neg ![A] fun b hb ↦ ?_
  rw [HasConnexiveBase.schema_neg, negSchema_branches, List.mem_singleton] at hb
  subst hb
  exact h

/-- Derived negated right introduction rule ${\sim} R_-$: from $\Delta \vdash A$ infer
$\Delta \vdash -{\sim} A$. -/
theorem negNegR' {Δ : List (RExpr (Formula L α))} {A : Formula L α}
    (h : SCInfProves L Δ (.form .pos A)) : SCInfProves L Δ (.form .neg A.neg) := by
  refine introNegR HasConnexiveBase.neg ![A] [.form .pos A] ?_ fun U hU ↦ ?_
  · simp [negSchemaBranches, HasConnexiveBase.schema_neg]
  · rw [List.mem_singleton] at hU; subst hU; exact h

/-- Derived negated left introduction rule ${\sim} L_-$: from $\Delta, A \vdash T$ infer
$\Delta, -{\sim} A \vdash T$. -/
theorem negNegL' {Δ : List (RExpr (Formula L α))} {A : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.form .pos A :: Δ) T) : SCInfProves L (.form .neg A.neg :: Δ) T := by
  refine introNegL HasConnexiveBase.neg ![A] fun choice hc ↦ ?_
  simp only [negSchemaBranches, HasConnexiveBase.schema_neg, negSchema_branches, List.map_cons,
    List.map_nil, RExpr.map_form, Matrix.cons_val_zero, RExpr.refute_form, Polarity.flip_neg,
    branchChoices_cons, branchChoices_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_singleton] at hc
  subst hc
  exact h

/-- Derived right conjunction introduction $\wedge R$. -/
theorem conjR {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (hA : SCInfProves L Δ (.form .pos A)) (hB : SCInfProves L Δ (.form .pos B)) :
    SCInfProves L Δ (.form .pos (A.conj B)) := by
  refine introPosR HasConnexiveBase.conj ![A, B] [.form .pos 0, .form .pos 1] ?_ fun S hS ↦ ?_
  · rw [HasConnexiveBase.schema_conj]; exact List.mem_cons_self
  · rcases List.mem_cons.mp hS with rfl | hS'
    · exact hA
    · rw [List.mem_singleton] at hS'; subst hS'; exact hB

/-- Derived left conjunction introduction $\wedge L$. -/
theorem conjL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.form .pos A :: .form .pos B :: Δ) T) :
    SCInfProves L (.form .pos (A.conj B) :: Δ) T := by
  refine introPosL HasConnexiveBase.conj ![A, B] fun b hb ↦ ?_
  rw [HasConnexiveBase.schema_conj, andSchema_branches, List.mem_singleton] at hb
  subst hb
  exact h

/-- Derived first negated conjunction right rule $\wedge R_-$. -/
theorem negConjR1 {Δ : List (RExpr (Formula L α))} {A : Formula L α} (B : Formula L α)
    (h : SCInfProves L Δ (.form .neg A)) : SCInfProves L Δ (.form .neg (A.conj B)) := by
  refine introNegR HasConnexiveBase.conj ![A, B] [.form .neg A] ?_ fun U hU ↦ ?_
  · simp [negSchemaBranches, HasConnexiveBase.schema_conj]
  · rw [List.mem_singleton] at hU; subst hU; exact h

/-- Derived second negated conjunction right rule $\wedge R_-$. -/
theorem negConjR2 {Δ : List (RExpr (Formula L α))} (A : Formula L α) {B : Formula L α}
    (h : SCInfProves L Δ (.form .neg B)) : SCInfProves L Δ (.form .neg (A.conj B)) := by
  refine introNegR HasConnexiveBase.conj ![A, B] [.form .neg B] ?_ fun U hU ↦ ?_
  · simp [negSchemaBranches, HasConnexiveBase.schema_conj]
  · rw [List.mem_singleton] at hU; subst hU; exact h

/-- Derived negated conjunction left rule $\wedge L_-$. -/
theorem negConjL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (hA : SCInfProves L (.form .neg A :: Δ) T)
    (hB : SCInfProves L (.form .neg B :: Δ) T) :
    SCInfProves L (.form .neg (A.conj B) :: Δ) T := by
  refine introNegL HasConnexiveBase.conj ![A, B] fun choice hc ↦ ?_
  have hc' : choice = [.form .neg A] ∨ choice = [.form .neg B] := by
    simpa [negSchemaBranches, HasConnexiveBase.schema_conj] using hc
  rcases hc' with rfl | rfl
  · exact hA
  · exact hB

/-- Derived first right disjunction introduction $\vee R_1$. -/
theorem disjR1 {Δ : List (RExpr (Formula L α))} {A : Formula L α} (B : Formula L α)
    (h : SCInfProves L Δ (.form .pos A)) : SCInfProves L Δ (.form .pos (A.disj B)) := by
  refine introPosR HasConnexiveBase.disj ![A, B] [.form .pos 0] ?_ fun S hS ↦ ?_
  · rw [HasConnexiveBase.schema_disj]; exact List.mem_cons_self
  · rw [List.mem_singleton] at hS; subst hS; exact h

/-- Derived second right disjunction introduction $\vee R_2$. -/
theorem disjR2 {Δ : List (RExpr (Formula L α))} (A : Formula L α) {B : Formula L α}
    (h : SCInfProves L Δ (.form .pos B)) : SCInfProves L Δ (.form .pos (A.disj B)) := by
  refine introPosR HasConnexiveBase.disj ![A, B] [.form .pos 1] ?_ fun S hS ↦ ?_
  · rw [HasConnexiveBase.schema_disj]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [List.mem_singleton] at hS; subst hS; exact h

/-- Derived left disjunction introduction $\vee L$. -/
theorem disjL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (hA : SCInfProves L (.form .pos A :: Δ) T)
    (hB : SCInfProves L (.form .pos B :: Δ) T) :
    SCInfProves L (.form .pos (A.disj B) :: Δ) T := by
  refine introPosL HasConnexiveBase.disj ![A, B] fun b hb ↦ ?_
  rw [HasConnexiveBase.schema_disj, orSchema_branches, List.mem_cons, List.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact hA
  · exact hB

/-- Derived negated right disjunction introduction $\vee R_-$. -/
theorem negDisjR {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (hA : SCInfProves L Δ (.form .neg A)) (hB : SCInfProves L Δ (.form .neg B)) :
    SCInfProves L Δ (.form .neg (A.disj B)) := by
  refine introNegR HasConnexiveBase.disj ![A, B] [.form .neg A, .form .neg B]
    ?_ fun U hU ↦ ?_
  · simp [negSchemaBranches, HasConnexiveBase.schema_disj]
  · rcases List.mem_cons.mp hU with rfl | hU'
    · exact hA
    · rw [List.mem_singleton] at hU'; subst hU'; exact hB

/-- Derived negated left disjunction introduction $\vee L_-$. -/
theorem negDisjL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.form .neg A :: .form .neg B :: Δ) T) :
    SCInfProves L (.form .neg (A.disj B) :: Δ) T := by
  refine introNegL HasConnexiveBase.disj ![A, B] fun choice hc ↦ ?_
  simp only [negSchemaBranches, HasConnexiveBase.schema_disj, orSchema_branches, List.map_cons,
    List.map_nil, RExpr.map_form, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RExpr.refute_form, Polarity.flip_pos, branchChoices_cons,
    branchChoices_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_singleton] at hc
  subst hc
  exact h

/-- Schema rule $\rightarrow R$: from $\Delta \vdash (A \Rightarrow B)$ infer
$\Delta \vdash A \rightarrow B$. -/
theorem impR {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (h : SCInfProves L Δ (.seq .pos [.form .pos A] (.form .pos B))) :
    SCInfProves L Δ (.form .pos (A.imp B)) := by
  refine introPosR HasConnexiveBase.imp ![A, B] [.seq .pos [.form .pos 0] (.form .pos 1)]
    ?_ fun S hS ↦ ?_
  · rw [HasConnexiveBase.schema_imp]; exact List.mem_cons_self
  · rw [List.mem_singleton] at hS; subst hS; exact h

/-- Schema rule $\rightarrow L$: from $\Delta, (A \Rightarrow B) \vdash T$ infer
$\Delta, A \rightarrow B \vdash T$. -/
theorem impL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.seq .pos [.form .pos A] (.form .pos B) :: Δ) T) :
    SCInfProves L (.form .pos (A.imp B) :: Δ) T := by
  refine introPosL HasConnexiveBase.imp ![A, B] fun b hb ↦ ?_
  rw [HasConnexiveBase.schema_imp, impSchema_branches, List.mem_singleton] at hb
  subst hb
  exact h

/-- Schema rule $\rightarrow R_-$: from $\Delta \vdash -(A \Rightarrow B)$ infer
$\Delta \vdash -(A \rightarrow B)$. -/
theorem negImpR {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (h : SCInfProves L Δ (.seq .neg [.form .pos A] (.form .pos B))) :
    SCInfProves L Δ (.form .neg (A.imp B)) := by
  refine introNegR HasConnexiveBase.imp ![A, B] [.seq .neg [.form .pos A] (.form .pos B)]
    ?_ fun U hU ↦ ?_
  · simp [negSchemaBranches, HasConnexiveBase.schema_imp]
  · rw [List.mem_singleton] at hU; subst hU; exact h

/-- Schema rule $\rightarrow L_-$: from $\Delta, -(A \Rightarrow B) \vdash T$ infer
$\Delta, -(A \rightarrow B) \vdash T$. -/
theorem negImpL {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (h : SCInfProves L (.seq .neg [.form .pos A] (.form .pos B) :: Δ) T) :
    SCInfProves L (.form .neg (A.imp B) :: Δ) T := by
  refine introNegL HasConnexiveBase.imp ![A, B] fun choice hc ↦ ?_
  simp only [negSchemaBranches, HasConnexiveBase.schema_imp, impSchema_branches, List.map_cons,
    List.map_nil, RExpr.map_seq, RExpr.map_form, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RExpr.refute_seq, Polarity.flip_pos, branchChoices_cons,
    branchChoices_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_singleton] at hc
  subst hc
  exact h

/-- Standard rule $\rightarrow R^*$: from $\Delta, A \vdash B$ infer
$\Delta \vdash A \rightarrow B$. -/
theorem impRStar {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (h : SCInfProves L (.form .pos A :: Δ) (.form .pos B)) :
    SCInfProves L Δ (.form .pos (A.imp B)) :=
  impR (seq_of_mp h)

/-- Standard rule $\rightarrow L^*$: from $\Delta \vdash A$ and $\Delta, B \vdash T$ infer
$\Delta, A \rightarrow B \vdash T$. -/
theorem impLStar {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (hA : SCInfProves L Δ (.form .pos A)) (hB : SCInfProves L (.form .pos B :: Δ) T) :
    SCInfProves L (.form .pos (A.imp B) :: Δ) T :=
  impL (liPos (fun U hU ↦ by rw [List.mem_singleton] at hU; subst hU; exact hA) hB)

/-- Equivalence between $\rightarrow R$ and $\rightarrow R^*$:
$\Delta, A \vdash B \iff \Delta \vdash A \rightarrow B$. -/
theorem impRStar_iff {Δ : List (RExpr (Formula L α))} {A B : Formula L α} :
    SCInfProves L (.form .pos A :: Δ) (.form .pos B) ↔
      SCInfProves L Δ (.form .pos (A.imp B)) := by
  refine ⟨impRStar, fun h ↦ ?_⟩
  exact cut (wl (.form .pos A) h)
    (impLStar (mem_ctx List.mem_cons_self) (mem_ctx List.mem_cons_self))

/- Deriving $\rightarrow R$ from $\rightarrow R^*$ is handled in `RuleAdmissibilityEquivalences`
below without assuming `HasConnexiveBase`. -/

/-- Equivalence in $\texttt{SC}_\infty$ between $\Delta, (A \Rightarrow B) \vdash T$ and
$\Delta, A \rightarrow B \vdash T$. -/
theorem impL_iff {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)} :
    SCInfProves L (.seq .pos [.form .pos A] (.form .pos B) :: Δ) T ↔
      SCInfProves L (.form .pos (A.imp B) :: Δ) T := by
  refine ⟨impL, fun hImp ↦ ?_⟩
  have hToImp : SCInfProves L (.seq .pos [.form .pos A] (.form .pos B) :: Δ)
      (.form .pos (A.imp B)) :=
    impR (mem_ctx List.mem_cons_self)
  exact cut hToImp (weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right
    (List.mem_cons_of_mem (RExpr.seq .pos [.form .pos A] (.form .pos B))))) hImp)

/-- Standard rule $\rightarrow R^*_-$: from $\Delta, A \vdash -B$ infer
$\Delta \vdash -(A \rightarrow B)$. -/
theorem negImpRStar {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    (h : SCInfProves L (.form .pos A :: Δ) (.form .neg B)) :
    SCInfProves L Δ (.form .neg (A.imp B)) :=
  negImpR (riNeg (perm (List.perm_append_singleton (.form .pos A) Δ).symm h))

/-- Standard rule $\rightarrow L^*_-$: from $\Delta \vdash A$ and $\Delta, -B \vdash T$ infer
$\Delta, -(A \rightarrow B) \vdash T$. -/
theorem negImpLStar {Δ : List (RExpr (Formula L α))} {A B : Formula L α} {T : RExpr (Formula L α)}
    (hA : SCInfProves L Δ (.form .pos A)) (hB : SCInfProves L (.form .neg B :: Δ) T) :
    SCInfProves L (.form .neg (A.imp B) :: Δ) T :=
  negImpL (liNeg (fun U hU ↦ by rw [List.mem_singleton] at hU; subst hU; exact hA) hB)

/-- Equivalence between $\rightarrow R_-$ and $\rightarrow R^*_-$:
$\Delta, A \vdash -B \iff \Delta \vdash -(A \rightarrow B)$. -/
theorem negImpRStar_iff {Δ : List (RExpr (Formula L α))} {A B : Formula L α} :
    SCInfProves L (.form .pos A :: Δ) (.form .neg B) ↔
      SCInfProves L Δ (.form .neg (A.imp B)) := by
  refine ⟨negImpRStar, fun h ↦ ?_⟩
  exact cut (wl (.form .pos A) h)
    (negImpLStar (mem_ctx List.mem_cons_self) (mem_ctx List.mem_cons_self))

/-- Equivalence in $\texttt{SC}_\infty$ between $\Delta, -(A \Rightarrow B) \vdash T$ and
$\Delta, -(A \rightarrow B) \vdash T$. -/
theorem negImpL_iff {Δ : List (RExpr (Formula L α))} {A B : Formula L α}
    {T : RExpr (Formula L α)} :
    SCInfProves L (.seq .neg [.form .pos A] (.form .pos B) :: Δ) T ↔
      SCInfProves L (.form .neg (A.imp B) :: Δ) T := by
  refine ⟨negImpL, fun hImp ↦ ?_⟩
  have hToImp : SCInfProves L (.seq .neg [.form .pos A] (.form .pos B) :: Δ)
      (.form .neg (A.imp B)) :=
    negImpR (mem_ctx List.mem_cons_self)
  exact cut hToImp (weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right
    (List.mem_cons_of_mem (RExpr.seq .neg [.form .pos A] (.form .pos B))))) hImp)

end ConnexiveOperators

section RuleAdmissibilityEquivalences

variable {L : KutscheraLanguage.{u}} {α : Type v}

/-- Deriving schema rule $\rightarrow R$ from standard rule $\rightarrow R^*$ for any formula `C`
over an arbitrary Kutschera language `L` (without assuming `HasConnexiveBase L`). -/
theorem impR_of_impRStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α}
    (hStar : SCInfProves L (.form .pos A :: Δ) (.form .pos B) →
      SCInfProves L Δ (.form .pos C))
    (hSeq : SCInfProves L Δ (.seq .pos [.form .pos A] (.form .pos B))) :
    SCInfProves L Δ (.form .pos C) :=
  hStar (mp_seq hSeq)

/-- Admissibility equivalence between schema rule $\rightarrow R$ and standard rule
$\rightarrow R^*$ for an arbitrary formula `C` over any Kutschera language `L`. -/
theorem impR_iff_impRStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α} :
    (SCInfProves L Δ (.seq .pos [.form .pos A] (.form .pos B)) →
      SCInfProves L Δ (.form .pos C)) ↔
    (SCInfProves L (.form .pos A :: Δ) (.form .pos B) →
      SCInfProves L Δ (.form .pos C)) :=
  ⟨fun hSchema hPrem ↦ hSchema (seq_of_mp hPrem), impR_of_impRStar⟩

/-- Deriving schema rule $\rightarrow L$ from standard rule $\rightarrow L^*$ for any formula `C`
over an arbitrary Kutschera language `L` (without assuming `HasConnexiveBase L`). -/
theorem impL_of_impLStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α}
    {T : RExpr (Formula L α)}
    (hStar : ∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L Γ (.form .pos A) → SCInfProves L (.form .pos B :: Γ) U →
      SCInfProves L (.form .pos C :: Γ) U)
    (hSeq : SCInfProves L (.seq .pos [.form .pos A] (.form .pos B) :: Δ) T) :
    SCInfProves L (.form .pos C :: Δ) T := by
  have hDerivB : SCInfProves L (.form .pos C :: .form .pos A :: Δ) (.form .pos B) :=
    hStar (mem_ctx List.mem_cons_self) (mem_ctx List.mem_cons_self)
  have hToSeq : SCInfProves L (.form .pos C :: Δ)
      (.seq .pos [.form .pos A] (.form .pos B)) :=
    riPos (perm (List.perm_append_singleton (.form .pos A) (.form .pos C :: Δ)).symm
      (perm (List.Perm.swap (.form .pos A) (.form .pos C) Δ) hDerivB))
  exact cut hToSeq (weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right
    (List.mem_cons_of_mem (RExpr.form .pos C)))) hSeq)

/-- Admissibility equivalence between schema rule $\rightarrow L$ and standard rule
$\rightarrow L^*$ for an arbitrary formula `C` over any Kutschera language `L`. -/
theorem impL_iff_impLStar {A B C : Formula L α} :
    (∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L (.seq .pos [.form .pos A] (.form .pos B) :: Γ) U →
      SCInfProves L (.form .pos C :: Γ) U) ↔
    (∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L Γ (.form .pos A) → SCInfProves L (.form .pos B :: Γ) U →
      SCInfProves L (.form .pos C :: Γ) U) :=
  ⟨fun hSchema _ _ hA hB ↦ hSchema (liPos (fun _ hU ↦ by
      rw [List.mem_singleton] at hU; subst hU; exact hA) hB),
   fun hStar _ _ hSeq ↦ impL_of_impLStar hStar hSeq⟩

/-- Deriving schema rule $\rightarrow R_-$ from standard rule $\rightarrow R^*_-$ for any
formula `C` over an arbitrary Kutschera language `L` (without assuming `HasConnexiveBase L`). -/
theorem negImpR_of_negImpRStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α}
    (hStar : SCInfProves L (.form .pos A :: Δ) (.form .neg B) →
      SCInfProves L Δ (.form .neg C))
    (hSeq : SCInfProves L Δ (.seq .neg [.form .pos A] (.form .pos B))) :
    SCInfProves L Δ (.form .neg C) :=
  hStar (perm (List.perm_append_singleton (.form .pos A) Δ) (riNeg_iff.mp hSeq))

/-- Admissibility equivalence between schema rule $\rightarrow R_-$ and standard rule
$\rightarrow R^*_-$ for an arbitrary formula `C` over any Kutschera language `L`. -/
theorem negImpR_iff_negImpRStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α} :
    (SCInfProves L Δ (.seq .neg [.form .pos A] (.form .pos B)) →
      SCInfProves L Δ (.form .neg C)) ↔
    (SCInfProves L (.form .pos A :: Δ) (.form .neg B) →
      SCInfProves L Δ (.form .neg C)) :=
  ⟨fun hSchema hPrem ↦
    hSchema (riNeg (perm (List.perm_append_singleton (.form .pos A) Δ).symm hPrem)),
   negImpR_of_negImpRStar⟩

/-- Deriving schema rule $\rightarrow L_-$ from standard rule $\rightarrow L^*_-$ for any
formula `C` over an arbitrary Kutschera language `L` (without assuming `HasConnexiveBase L`). -/
theorem negImpL_of_negImpLStar {Δ : List (RExpr (Formula L α))} {A B C : Formula L α}
    {T : RExpr (Formula L α)}
    (hStar : ∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L Γ (.form .pos A) → SCInfProves L (.form .neg B :: Γ) U →
      SCInfProves L (.form .neg C :: Γ) U)
    (hSeq : SCInfProves L (.seq .neg [.form .pos A] (.form .pos B) :: Δ) T) :
    SCInfProves L (.form .neg C :: Δ) T := by
  have hDerivB : SCInfProves L (.form .neg C :: .form .pos A :: Δ) (.form .neg B) :=
    hStar (mem_ctx List.mem_cons_self) (mem_ctx List.mem_cons_self)
  have hToSeq : SCInfProves L (.form .neg C :: Δ)
      (.seq .neg [.form .pos A] (.form .pos B)) :=
    riNeg (perm (List.perm_append_singleton (.form .pos A) (.form .neg C :: Δ)).symm
      (perm (List.Perm.swap (.form .pos A) (.form .neg C) Δ) hDerivB))
  exact cut hToSeq (weaken (fun _ hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right
    (List.mem_cons_of_mem (RExpr.form .neg C)))) hSeq)

/-- Admissibility equivalence between schema rule $\rightarrow L_-$ and standard rule
$\rightarrow L^*_-$ for an arbitrary formula `C` over any Kutschera language `L`. -/
theorem negImpL_iff_negImpLStar {A B C : Formula L α} :
    (∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L (.seq .neg [.form .pos A] (.form .pos B) :: Γ) U →
      SCInfProves L (.form .neg C :: Γ) U) ↔
    (∀ {Γ : List (RExpr (Formula L α))} {U : RExpr (Formula L α)},
      SCInfProves L Γ (.form .pos A) → SCInfProves L (.form .neg B :: Γ) U →
      SCInfProves L (.form .neg C :: Γ) U) :=
  ⟨fun hSchema _ _ hA hB ↦ hSchema (liNeg (fun _ hU ↦ by
      rw [List.mem_singleton] at hU; subst hU; exact hA) hB),
   fun hStar _ _ hSeq ↦ negImpL_of_negImpLStar hStar hSeq⟩

end RuleAdmissibilityEquivalences

end SCInfProves

section BaseEquivalences

variable {L : KutscheraLanguage.{u}} [HasConnexiveBase L] {α : Type v}

/-- Strict equivalence $\vdash (A \rightarrow B) \Leftrightarrow^s (A \Rightarrow B)$ in
$\texttt{SC}_\infty$. -/
theorem strictEquiv_imp (A B : Formula L α) :
    StrictEquiv L (.form .pos (A.imp B)) (.seq .pos [.form .pos A] (.form .pos B)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact SCInfProves.impL (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.negImpR (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.impR (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.negImpL (SCInfProves.mem_ctx List.mem_cons_self)

/-- Strict equivalence $\vdash {\sim} A \Leftrightarrow^s -A$ in $\texttt{SC}_\infty$. -/
theorem strictEquiv_neg (A : Formula L α) :
    StrictEquiv L (.form .pos A.neg) (.form .neg A) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact SCInfProves.negL (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.negNegR' (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.negR (SCInfProves.mem_ctx List.mem_cons_self)
  · exact SCInfProves.negNegL' (SCInfProves.mem_ctx List.mem_cons_self)

/-- Strict equivalence $\vdash A \Leftrightarrow^s {\sim}{\sim} A$ in $\texttt{SC}_\infty$. -/
theorem strictEquiv_doubleNeg (A : Formula L α) :
    StrictEquiv L (.form .pos A) (.form .pos A.neg.neg) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact SCInfProves.negR (SCInfProves.negNegR' (SCInfProves.mem_ctx List.mem_cons_self))
  · exact SCInfProves.negNegL' (SCInfProves.negL (SCInfProves.mem_ctx List.mem_cons_self))
  · exact SCInfProves.negL (SCInfProves.negNegL' (SCInfProves.mem_ctx List.mem_cons_self))
  · exact SCInfProves.negNegR' (SCInfProves.negR (SCInfProves.mem_ctx List.mem_cons_self))

end BaseEquivalences

end Papers.arxiv_2507_06854
