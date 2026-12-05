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
import Mathlib.Tactic.Tauto

/-!
# Sequent Calculus `G3C`: Definition and Structural Admissibility

Exact literal formalization of the structural-free sequent calculus $\mathtt{G3C}$ for Wansing's
connexive logic $\mathtt{C}$ from the Appendix (after Omori and Wansing, 2020), with multiset
antecedents represented via `List.Perm`. Establishes height-preserving permutation, weakening,
left-rule inversion, and contraction admissibility; cut elimination, soundness, and equivalence with
$\mathtt{NC}$ are proved in `G3CCut.lean`.

## Main declarations

- `G3CDeriv`, `G3CProves`: exact Appendix sequent calculus $\mathtt{G3C}$ and provability.
- `G3CDeriv.perm`, `G3CDeriv.weaken_cons`, `G3CProves.perm`, `G3CProves.weaken_cons`,
  `G3CProves.contract`, `G3CProves.weaken`: admissibility of permutation, weakening, and contraction
  in $\mathtt{G3C}$.

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`
  (`arXiv:2507.06854v1`):
  - Appendix: calculus $\mathtt{G3C}$ (`G3CDeriv`).
  - Section 6: admissibility of structural rules in $\mathtt{G3C}$ (`G3CProves.weaken`,
    `G3CProves.contract`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u

/-! ### Exact Appendix Sequent Calculus `G3C` -/

/-- Derivation trees in the structural-free sequent calculus $\mathtt{G3C}$ for $\mathtt{C}$,
following the Appendix rules verbatim with multiset antecedents represented by `List.Perm`. -/
inductive G3CDeriv {α : Type u} : List (CFormula α) → CFormula α → Type u
  /-- Atomic identity axiom $Rf$: $\Gamma, p \Rightarrow p$. -/
  | rf (p : α) {Γ Γ' : List (CFormula α)} (h : Γ.Perm (.atom p :: Γ')) :
      G3CDeriv Γ (.atom p)
  /-- Negated atomic identity axiom $Rf^{\sim}$: $\Gamma, {\sim} p \Rightarrow {\sim} p$. -/
  | rfNeg (p : α) {Γ Γ' : List (CFormula α)} (h : Γ.Perm (.neg (.atom p) :: Γ')) :
      G3CDeriv Γ (.neg (.atom p))
  /-- Right conjunction rule $R\wedge$. -/
  | andR {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ A → G3CDeriv Γ B → G3CDeriv Γ (.conj A B)
  /-- Left conjunction rule $L\wedge$: $\Gamma, A, B \Rightarrow C / \Gamma, A \wedge B
  \Rightarrow C$. -/
  | andL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.conj A B :: Γ')) :
      G3CDeriv (A :: B :: Γ') C → G3CDeriv Γ C
  /-- First right disjunction rule $R\vee_1$. -/
  | orR1 {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ A → G3CDeriv Γ (.disj A B)
  /-- Second right disjunction rule $R\vee_2$. -/
  | orR2 {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ B → G3CDeriv Γ (.disj A B)
  /-- Left disjunction rule $L\vee$: $\Gamma, A \Rightarrow C$ and $\Gamma, B \Rightarrow C$
  yield $\Gamma, A \vee B \Rightarrow C$. -/
  | orL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.disj A B :: Γ')) :
      G3CDeriv (A :: Γ') C → G3CDeriv (B :: Γ') C → G3CDeriv Γ C
  /-- Right implication rule $R\rightarrow$. -/
  | impR {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv (A :: Γ) B → G3CDeriv Γ (.imp A B)
  /-- Left implication rule $L\rightarrow$: $\Gamma, A \rightarrow B \Rightarrow A$ and
  $\Gamma, B \Rightarrow C$ yield $\Gamma, A \rightarrow B \Rightarrow C$. -/
  | impL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.imp A B :: Γ')) :
      G3CDeriv (.imp A B :: Γ') A → G3CDeriv (B :: Γ') C → G3CDeriv Γ C
  /-- Right double negation rule $R{\sim}{\sim}$. -/
  | negNegR {Γ : List (CFormula α)} {A : CFormula α} :
      G3CDeriv Γ A → G3CDeriv Γ (.neg (.neg A))
  /-- Left double negation rule $L{\sim}{\sim}$: $\Gamma, A \Rightarrow C / \Gamma,
  {\sim}{\sim} A \Rightarrow C$. -/
  | negNegL (A : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.neg (.neg A) :: Γ')) :
      G3CDeriv (A :: Γ') C → G3CDeriv Γ C
  /-- First right negated conjunction rule $R{\sim}\wedge_1$. -/
  | negAndR1 {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ (.neg A) → G3CDeriv Γ (.neg (.conj A B))
  /-- Second right negated conjunction rule $R{\sim}\wedge_2$. -/
  | negAndR2 {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ (.neg B) → G3CDeriv Γ (.neg (.conj A B))
  /-- Left negated conjunction rule $L{\sim}\wedge$: $\Gamma, {\sim} A \Rightarrow C$ and
  $\Gamma, {\sim} B \Rightarrow C$ yield $\Gamma, {\sim}(A \wedge B) \Rightarrow C$. -/
  | negAndL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.neg (.conj A B) :: Γ')) :
      G3CDeriv (.neg A :: Γ') C → G3CDeriv (.neg B :: Γ') C → G3CDeriv Γ C
  /-- Right negated disjunction rule $R{\sim}\vee$. -/
  | negOrR {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv Γ (.neg A) → G3CDeriv Γ (.neg B) → G3CDeriv Γ (.neg (.disj A B))
  /-- Left negated disjunction rule $L{\sim}\vee$: $\Gamma, {\sim} A, {\sim} B \Rightarrow C /
  \Gamma, {\sim}(A \vee B) \Rightarrow C$. -/
  | negOrL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.neg (.disj A B) :: Γ')) :
      G3CDeriv (.neg A :: .neg B :: Γ') C → G3CDeriv Γ C
  /-- Right negated implication rule $R{\sim}\rightarrow$. -/
  | negImpR {Γ : List (CFormula α)} {A B : CFormula α} :
      G3CDeriv (A :: Γ) (.neg B) → G3CDeriv Γ (.neg (.imp A B))
  /-- Left negated implication rule $L{\sim}\rightarrow$:
  $\Gamma, {\sim}(A \rightarrow B) \Rightarrow A$ and $\Gamma, {\sim} B \Rightarrow C$ yield
  $\Gamma, {\sim}(A \rightarrow B) \Rightarrow C$. -/
  | negImpL (A B : CFormula α) {Γ Γ' : List (CFormula α)} {C : CFormula α}
      (h : Γ.Perm (.neg (.imp A B) :: Γ')) :
      G3CDeriv (.neg (.imp A B) :: Γ') A → G3CDeriv (.neg B :: Γ') C → G3CDeriv Γ C

/-- Sequent provability in $\mathtt{G3C}$. -/
@[expose] def G3CProves {α : Type u} (Γ : List (CFormula α)) (C : CFormula α) : Prop :=
  Nonempty (G3CDeriv Γ C)

/-- Definitional expansion of `G3CProves`. -/
lemma g3cProves_def {α : Type u} (Γ : List (CFormula α)) (C : CFormula α) :
    G3CProves Γ C = Nonempty (G3CDeriv Γ C) := rfl

/-- Characterization of `G3CProves` as nonemptiness of `G3CDeriv`. -/
@[simp, grind =] theorem g3cProves_iff {α : Type u} {Γ : List (CFormula α)} {C : CFormula α} :
    G3CProves Γ C ↔ Nonempty (G3CDeriv Γ C) := Iff.rfl

/-! ### Height-Preserving Permutation, Weakening, Inversion, and Contraction -/

private lemma perm_of_mem {β : Type*} {x : β} {l : List β} (hx : x ∈ l) :
    ∃ l', l.Perm (x :: l') := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  exact ⟨l₁ ++ l₂, List.perm_middle⟩

private lemma perm_split {β : Type*} {a b : β} {l l₁ l₂ : List β}
    (h₁ : l.Perm (a :: l₁)) (h₂ : l.Perm (b :: l₂)) (hne : a ≠ b) :
    ∃ l', l₁.Perm (b :: l') ∧ l₂.Perm (a :: l') := by
  have h12 : (a :: l₁).Perm (b :: l₂) := h₁.symm.trans h₂
  have hb : b ∈ l₁ := by
    have : b ∈ a :: l₁ := h12.mem_iff.mpr List.mem_cons_self
    exact (List.mem_cons.mp this).resolve_left hne.symm
  obtain ⟨l', hl'⟩ := perm_of_mem hb
  refine ⟨l', hl', ?_⟩
  have hswap : (b :: a :: l').Perm (b :: l₂) :=
    (List.Perm.swap a b l').trans ((hl'.symm.cons a).trans h12)
  exact (List.Perm.cons_inv hswap).symm

namespace G3CDeriv

variable {α : Type u}

private def height : {Γ : List (CFormula α)} → {C : CFormula α} → G3CDeriv Γ C → ℕ
  | _, _, .rf _ _ => 0
  | _, _, .rfNeg _ _ => 0
  | _, _, .andR d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .andL _ _ _ d => d.height + 1
  | _, _, .orR1 d => d.height + 1
  | _, _, .orR2 d => d.height + 1
  | _, _, .orL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .impR d => d.height + 1
  | _, _, .impL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .negNegR d => d.height + 1
  | _, _, .negNegL _ _ d => d.height + 1
  | _, _, .negAndR1 d => d.height + 1
  | _, _, .negAndR2 d => d.height + 1
  | _, _, .negAndL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .negOrR d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .negOrL _ _ _ d => d.height + 1
  | _, _, .negImpR d => d.height + 1
  | _, _, .negImpL _ _ _ d₁ d₂ => max d₁.height d₂.height + 1

/-- Height-preserving antecedent permutation admissibility in $\mathtt{G3C}$. -/
def perm {Γ Δ : List (CFormula α)} {C : CFormula α} (h : Γ.Perm Δ) :
    G3CDeriv Γ C → G3CDeriv Δ C
  | .rf p h' => .rf p (h.symm.trans h')
  | .rfNeg p h' => .rfNeg p (h.symm.trans h')
  | .andR d₁ d₂ => .andR (d₁.perm h) (d₂.perm h)
  | .andL A B h' d => .andL A B (h.symm.trans h') d
  | .orR1 d => .orR1 (d.perm h)
  | .orR2 d => .orR2 (d.perm h)
  | .orL A B h' d₁ d₂ => .orL A B (h.symm.trans h') d₁ d₂
  | .impR d => .impR (d.perm (h.cons _))
  | .impL A B h' d₁ d₂ => .impL A B (h.symm.trans h') d₁ d₂
  | .negNegR d => .negNegR (d.perm h)
  | .negNegL A h' d => .negNegL A (h.symm.trans h') d
  | .negAndR1 d => .negAndR1 (d.perm h)
  | .negAndR2 d => .negAndR2 (d.perm h)
  | .negAndL A B h' d₁ d₂ => .negAndL A B (h.symm.trans h') d₁ d₂
  | .negOrR d₁ d₂ => .negOrR (d₁.perm h) (d₂.perm h)
  | .negOrL A B h' d => .negOrL A B (h.symm.trans h') d
  | .negImpR d => .negImpR (d.perm (h.cons _))
  | .negImpL A B h' d₁ d₂ => .negImpL A B (h.symm.trans h') d₁ d₂

private theorem height_perm {Γ Δ : List (CFormula α)} {C : CFormula α}
    (h : Γ.Perm Δ) (d : G3CDeriv Γ C) : (d.perm h).height = d.height := by
  induction d generalizing Δ with
  | rf => rfl
  | rfNeg => rfl
  | andR _ _ ih₁ ih₂ => simp [perm, height, ih₁, ih₂]
  | andL => rfl
  | orR1 _ ih => simp [perm, height, ih]
  | orR2 _ ih => simp [perm, height, ih]
  | orL => rfl
  | impR _ ih => simp [perm, height, ih]
  | impL => rfl
  | negNegR _ ih => simp [perm, height, ih]
  | negNegL => rfl
  | negAndR1 _ ih => simp [perm, height, ih]
  | negAndR2 _ ih => simp [perm, height, ih]
  | negAndL => rfl
  | negOrR _ _ ih₁ ih₂ => simp [perm, height, ih₁, ih₂]
  | negOrL => rfl
  | negImpR _ ih => simp [perm, height, ih]
  | negImpL => rfl

/-- Height-preserving single-formula weakening admissibility in $\mathtt{G3C}$. -/
def weaken_cons (X : CFormula α) {Γ : List (CFormula α)} {C : CFormula α} :
    G3CDeriv Γ C → G3CDeriv (X :: Γ) C
  | .rf p h => .rf p ((h.cons X).trans (List.Perm.swap _ _ _))
  | .rfNeg p h => .rfNeg p ((h.cons X).trans (List.Perm.swap _ _ _))
  | .andR d₁ d₂ => .andR (d₁.weaken_cons X) (d₂.weaken_cons X)
  | .andL A B h d =>
      .andL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d.weaken_cons X).perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons A)))
  | .orR1 d => .orR1 (d.weaken_cons X)
  | .orR2 d => .orR2 (d.weaken_cons X)
  | .orL A B h d₁ d₂ =>
      .orL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d₁.weaken_cons X).perm (List.Perm.swap _ _ _))
        ((d₂.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .impR d => .impR ((d.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .impL A B h d₁ d₂ =>
      .impL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d₁.weaken_cons X).perm (List.Perm.swap _ _ _))
        ((d₂.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .negNegR d => .negNegR (d.weaken_cons X)
  | .negNegL A h d =>
      .negNegL A ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .negAndR1 d => .negAndR1 (d.weaken_cons X)
  | .negAndR2 d => .negAndR2 (d.weaken_cons X)
  | .negAndL A B h d₁ d₂ =>
      .negAndL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d₁.weaken_cons X).perm (List.Perm.swap _ _ _))
        ((d₂.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .negOrR d₁ d₂ => .negOrR (d₁.weaken_cons X) (d₂.weaken_cons X)
  | .negOrL A B h d =>
      .negOrL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d.weaken_cons X).perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons A.neg)))
  | .negImpR d => .negImpR ((d.weaken_cons X).perm (List.Perm.swap _ _ _))
  | .negImpL A B h d₁ d₂ =>
      .negImpL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        ((d₁.weaken_cons X).perm (List.Perm.swap _ _ _))
        ((d₂.weaken_cons X).perm (List.Perm.swap _ _ _))

private theorem height_weaken_cons (X : CFormula α) {Γ : List (CFormula α)} {C : CFormula α}
    (d : G3CDeriv Γ C) : (d.weaken_cons X).height = d.height := by
  induction d with
  | rf => rfl
  | rfNeg => rfl
  | andR _ _ ih₁ ih₂ => simp [weaken_cons, height, ih₁, ih₂]
  | andL _ _ _ _ ih => simp [weaken_cons, height, height_perm, ih]
  | orR1 _ ih => simp [weaken_cons, height, ih]
  | orR2 _ ih => simp [weaken_cons, height, ih]
  | orL _ _ _ _ _ ih₁ ih₂ => simp [weaken_cons, height, height_perm, ih₁, ih₂]
  | impR _ ih => simp [weaken_cons, height, height_perm, ih]
  | impL _ _ _ _ _ ih₁ ih₂ => simp [weaken_cons, height, height_perm, ih₁, ih₂]
  | negNegR _ ih => simp [weaken_cons, height, ih]
  | negNegL _ _ _ ih => simp [weaken_cons, height, height_perm, ih]
  | negAndR1 _ ih => simp [weaken_cons, height, ih]
  | negAndR2 _ ih => simp [weaken_cons, height, ih]
  | negAndL _ _ _ _ _ ih₁ ih₂ => simp [weaken_cons, height, height_perm, ih₁, ih₂]
  | negOrR _ _ ih₁ ih₂ => simp [weaken_cons, height, ih₁, ih₂]
  | negOrL _ _ _ _ ih => simp [weaken_cons, height, height_perm, ih]
  | negImpR _ ih => simp [weaken_cons, height, height_perm, ih]
  | negImpL _ _ _ _ _ ih₁ ih₂ => simp [weaken_cons, height, height_perm, ih₁, ih₂]

/-- Height-bounded provability in $\mathtt{G3C}$. -/
private def ProvesH (n : ℕ) (Γ : List (CFormula α)) (C : CFormula α) : Prop :=
  ∃ d : G3CDeriv Γ C, d.height ≤ n

private lemma ProvesH.perm {n : ℕ} {Γ Δ : List (CFormula α)} {C : CFormula α}
    (h : Γ.Perm Δ) (hd : ProvesH n Γ C) : ProvesH n Δ C :=
  let ⟨d, hn⟩ := hd; ⟨d.perm h, by rwa [height_perm]⟩

private lemma ProvesH.mono {m n : ℕ} {Γ : List (CFormula α)} {C : CFormula α}
    (hmn : m ≤ n) (hd : ProvesH m Γ C) : ProvesH n Γ C :=
  let ⟨d, hm⟩ := hd; ⟨d, hm.trans hmn⟩

private lemma inv_generic (P : CFormula α) (R : List (CFormula α))
    (hNonAtom : ∀ p, P ≠ .atom p ∧ P ≠ .neg (.atom p))
    (hAndL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .conj A B → ProvesH k (A :: B :: Γ') C → ProvesH k (R ++ Γ') C)
    (hOrL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .disj A B → ProvesH k (A :: Γ') C → ProvesH k (B :: Γ') C → ProvesH k (R ++ Γ') C)
    (hImpL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .imp A B → ProvesH k (.imp A B :: Γ') A → ProvesH k (B :: Γ') C →
        ProvesH k (R ++ Γ') C)
    (hNegNegL : ∀ {A C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .neg (.neg A) → ProvesH k (A :: Γ') C → ProvesH k (R ++ Γ') C)
    (hNegAndL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .neg (.conj A B) → ProvesH k (.neg A :: Γ') C → ProvesH k (.neg B :: Γ') C →
        ProvesH k (R ++ Γ') C)
    (hNegOrL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .neg (.disj A B) → ProvesH k (.neg A :: .neg B :: Γ') C → ProvesH k (R ++ Γ') C)
    (hNegImpL : ∀ {A B C : CFormula α} {Γ' : List (CFormula α)} {k : ℕ},
      P = .neg (.imp A B) → ProvesH k (.neg (.imp A B) :: Γ') A →
        ProvesH k (.neg B :: Γ') C → ProvesH k (R ++ Γ') C) :
    ∀ (n : ℕ) {Γ Γ' : List (CFormula α)} {C : CFormula α},
      ProvesH n Γ C → Γ.Perm (P :: Γ') → ProvesH n (R ++ Γ') C := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Γ' C ⟨d, hn⟩ hΓ
    cases d with
    | rf p h' =>
      obtain ⟨Γ'', _, h2⟩ := perm_split h' hΓ (hNonAtom p).1.symm
      exact ⟨.rf p ((h2.append_left R).trans List.perm_middle), Nat.zero_le _⟩
    | rfNeg p h' =>
      obtain ⟨Γ'', _, h2⟩ := perm_split h' hΓ (hNonAtom p).2.symm
      exact ⟨.rfNeg p ((h2.append_left R).trans List.perm_middle), Nat.zero_le _⟩
    | andR d₁ d₂ =>
      simp only [height] at hn
      obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩ hΓ
      exact ⟨.andR e₁ e₂, by simp only [height]; omega⟩
    | @andL A B _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : P = .conj A B
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hAndL hEq ⟨d₁.perm (hPerm.cons B |>.cons A), by rw [height_perm]⟩).mono (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        have hSub : (A :: B :: Γ₁).Perm (P :: A :: B :: Γ'') :=
          ((h1.cons B).cons A).trans
            (((List.Perm.swap P B Γ'').cons A).trans (List.Perm.swap P A _))
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hSub
        have hPrem : (R ++ A :: B :: Γ'').Perm (A :: B :: (R ++ Γ'')) :=
          List.perm_middle.trans ((List.perm_middle).cons A)
        exact ⟨.andL A B ((h2.append_left R).trans List.perm_middle) (e.perm hPrem),
          by simp only [height, height_perm]; omega⟩
    | orR1 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.orR1 e, by simp only [height]; omega⟩
    | orR2 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.orR2 e, by simp only [height]; omega⟩
    | @orL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : P = .disj A B
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hOrL (k := max d₁.height d₂.height) hEq
          ⟨d₁.perm (hPerm.cons A), by rw [height_perm]; exact le_max_left _ _⟩
          ⟨d₂.perm (hPerm.cons B), by rw [height_perm]; exact le_max_right _ _⟩).mono (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons A).trans (List.Perm.swap P A Γ''))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons B).trans (List.Perm.swap P B Γ''))
        exact ⟨.orL A B ((h2.append_left R).trans List.perm_middle)
            (e₁.perm List.perm_middle) (e₂.perm List.perm_middle),
          by simp only [height, height_perm]; omega⟩
    | @impR _ A _ d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
        ((hΓ.cons A).trans (List.Perm.swap P A Γ'))
      exact ⟨.impR (e.perm List.perm_middle), by simp only [height, height_perm]; omega⟩
    | @impL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : P = .imp A B
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hImpL (k := max d₁.height d₂.height) hEq
          ⟨d₁.perm (hPerm.cons _), by rw [height_perm]; exact le_max_left _ _⟩
          ⟨d₂.perm (hPerm.cons B), by rw [height_perm]; exact le_max_right _ _⟩).mono (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons _).trans (List.Perm.swap P _ Γ''))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons B).trans (List.Perm.swap P B Γ''))
        exact ⟨.impL A B ((h2.append_left R).trans List.perm_middle)
            (e₁.perm List.perm_middle) (e₂.perm List.perm_middle),
          by simp only [height, height_perm]; omega⟩
    | negNegR d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negNegR e, by simp only [height]; omega⟩
    | @negNegL A _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : P = .neg (.neg A)
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hNegNegL hEq ⟨d₁.perm (hPerm.cons A), by rw [height_perm]⟩).mono (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons A).trans (List.Perm.swap P A Γ''))
        exact ⟨.negNegL A ((h2.append_left R).trans List.perm_middle) (e.perm List.perm_middle),
          by simp only [height, height_perm]; omega⟩
    | negAndR1 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negAndR1 e, by simp only [height]; omega⟩
    | negAndR2 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negAndR2 e, by simp only [height]; omega⟩
    | @negAndL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : P = .neg (.conj A B)
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hNegAndL (k := max d₁.height d₂.height) hEq
          ⟨d₁.perm (hPerm.cons (.neg A)), by rw [height_perm]; exact le_max_left _ _⟩
          ⟨d₂.perm (hPerm.cons (.neg B)), by rw [height_perm]; exact le_max_right _ _⟩).mono
            (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons (.neg A)).trans (List.Perm.swap P (.neg A) Γ''))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans (List.Perm.swap P (.neg B) Γ''))
        exact ⟨.negAndL A B ((h2.append_left R).trans List.perm_middle)
            (e₁.perm List.perm_middle) (e₂.perm List.perm_middle),
          by simp only [height, height_perm]; omega⟩
    | negOrR d₁ d₂ =>
      simp only [height] at hn
      obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩ hΓ
      exact ⟨.negOrR e₁ e₂, by simp only [height]; omega⟩
    | @negOrL A B _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : P = .neg (.disj A B)
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hNegOrL hEq
          ⟨d₁.perm (hPerm.cons (.neg B) |>.cons (.neg A)), by rw [height_perm]⟩).mono (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        have hSub : (.neg A :: .neg B :: Γ₁).Perm (P :: .neg A :: .neg B :: Γ'') :=
          ((h1.cons (.neg B)).cons (.neg A)).trans
            (((List.Perm.swap P (.neg B) Γ'').cons (.neg A)).trans (List.Perm.swap P (.neg A) _))
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hSub
        have hPrem : (R ++ .neg A :: .neg B :: Γ'').Perm (.neg A :: .neg B :: (R ++ Γ'')) :=
          List.perm_middle.trans ((List.perm_middle).cons A.neg)
        exact ⟨.negOrL A B ((h2.append_left R).trans List.perm_middle) (e.perm hPrem),
          by simp only [height, height_perm]; omega⟩
    | @negImpR _ A _ d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
        ((hΓ.cons A).trans (List.Perm.swap P A Γ'))
      exact ⟨.negImpR (e.perm List.perm_middle), by simp only [height, height_perm]; omega⟩
    | @negImpL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : P = .neg (.imp A B)
      · have hPerm : Γ₁.Perm Γ' := List.Perm.cons_inv (h'.symm.trans (hΓ.trans (hEq ▸ .refl _)))
        exact (hNegImpL (k := max d₁.height d₂.height) hEq
          ⟨d₁.perm (hPerm.cons _), by rw [height_perm]; exact le_max_left _ _⟩
          ⟨d₂.perm (hPerm.cons (.neg B)), by rw [height_perm]; exact le_max_right _ _⟩).mono
            (by omega)
      · obtain ⟨Γ'', h1, h2⟩ := perm_split h' hΓ (Ne.symm hEq)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons _).trans (List.Perm.swap P _ Γ''))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans (List.Perm.swap P (.neg B) Γ''))
        exact ⟨.negImpL A B ((h2.append_left R).trans List.perm_middle)
            (e₁.perm List.perm_middle) (e₂.perm List.perm_middle),
          by simp only [height, height_perm]; omega⟩

private lemma inv_andL {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.conj A B :: Γ')) : ProvesH n (A :: B :: Γ') C :=
  inv_generic (.conj A B) [A, B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq h ↦ by rcases CFormula.conj.inj hEq with ⟨rfl, rfl⟩; exact h)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_orL_left {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.disj A B :: Γ')) : ProvesH n (A :: Γ') C :=
  inv_generic (.disj A B) [A] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq)
    (fun hEq h₁ _ ↦ by rcases CFormula.disj.inj hEq with ⟨rfl, rfl⟩; exact h₁)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_orL_right {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.disj A B :: Γ')) : ProvesH n (B :: Γ') C :=
  inv_generic (.disj A B) [B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq)
    (fun hEq _ h₂ ↦ by rcases CFormula.disj.inj hEq with ⟨rfl, rfl⟩; exact h₂)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_impL_right {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.imp A B :: Γ')) : ProvesH n (B :: Γ') C :=
  inv_generic (.imp A B) [B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq _ h₂ ↦ by rcases CFormula.imp.inj hEq with ⟨rfl, rfl⟩; exact h₂)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_negNegL {n : ℕ} {A C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.neg (.neg A) :: Γ')) : ProvesH n (A :: Γ') C :=
  inv_generic (.neg (.neg A)) [A] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq h ↦ by rcases CFormula.neg.inj (CFormula.neg.inj hEq) with rfl; exact h)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_negAndL_left {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.neg (.conj A B) :: Γ')) : ProvesH n (.neg A :: Γ') C :=
  inv_generic (.neg (.conj A B)) [.neg A] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq h₁ _ ↦ by rcases CFormula.conj.inj (CFormula.neg.inj hEq) with ⟨rfl, rfl⟩; exact h₁)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_negAndL_right {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.neg (.conj A B) :: Γ')) : ProvesH n (.neg B :: Γ') C :=
  inv_generic (.neg (.conj A B)) [.neg B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq _ h₂ ↦ by rcases CFormula.conj.inj (CFormula.neg.inj hEq) with ⟨rfl, rfl⟩; exact h₂)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_negOrL {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.neg (.disj A B) :: Γ')) :
    ProvesH n (.neg A :: .neg B :: Γ') C :=
  inv_generic (.neg (.disj A B)) [.neg A, .neg B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq h ↦ by rcases CFormula.disj.inj (CFormula.neg.inj hEq) with ⟨rfl, rfl⟩; exact h)
    (fun hEq ↦ nomatch hEq) n hd hΓ

private lemma inv_negImpL_right {n : ℕ} {A B C : CFormula α} {Γ Γ' : List (CFormula α)}
    (hd : ProvesH n Γ C) (hΓ : Γ.Perm (.neg (.imp A B) :: Γ')) : ProvesH n (.neg B :: Γ') C :=
  inv_generic (.neg (.imp A B)) [.neg B] (fun _ ↦ ⟨nofun, nofun⟩)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq) (fun hEq ↦ nomatch hEq)
    (fun hEq _ h₂ ↦ by rcases CFormula.imp.inj (CFormula.neg.inj hEq) with ⟨rfl, rfl⟩; exact h₂)
    n hd hΓ

private lemma perm_split_dup {β : Type*} {a x : β} {l l₁ l₂ : List β}
    (h₁ : l.Perm (a :: l₁)) (h₂ : l.Perm (x :: x :: l₂)) (hne : a ≠ x) :
    ∃ l', l₁.Perm (x :: x :: l') ∧ l₂.Perm (a :: l') := by
  obtain ⟨m, hm1, hm2⟩ := perm_split h₁ h₂ hne
  obtain ⟨l', hl1, hl2⟩ := perm_split hm2 (.refl _) hne
  exact ⟨l', hm1.trans (hl1.cons x), hl2⟩

private lemma contractH : ∀ (n : ℕ) {X C : CFormula α} {Γ Γ' : List (CFormula α)},
    ProvesH n Γ C → Γ.Perm (X :: X :: Γ') → ProvesH n (X :: Γ') C := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X C Γ Γ' ⟨d, hn⟩ hΓ
    cases d with
    | rf p h' =>
      by_cases hEq : CFormula.atom p = X
      · subst hEq; exact ⟨.rf p (.refl _), Nat.zero_le _⟩
      · obtain ⟨Γ'', _, h2⟩ := perm_split_dup h' hΓ hEq
        exact ⟨.rf p ((h2.cons X).trans (List.Perm.swap _ _ _)), Nat.zero_le _⟩
    | rfNeg p h' =>
      by_cases hEq : CFormula.neg (.atom p) = X
      · subst hEq; exact ⟨.rfNeg p (.refl _), Nat.zero_le _⟩
      · obtain ⟨Γ'', _, h2⟩ := perm_split_dup h' hΓ hEq
        exact ⟨.rfNeg p ((h2.cons X).trans (List.Perm.swap _ _ _)), Nat.zero_le _⟩
    | andR d₁ d₂ =>
      simp only [height] at hn
      obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩ hΓ
      exact ⟨.andR e₁ e₂, by simp only [height]; omega⟩
    | @andL A B _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : CFormula.conj A B = X
      · subst hEq
        have h1 : Γ₁.Perm (.conj A B :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        have hInv := inv_andL ⟨d₁, le_rfl⟩
          (((h1.cons B).cons A).trans
            (((List.Perm.swap _ B Γ').cons A).trans (List.Perm.swap _ A _)))
        have hC1 := ih d₁.height (by omega) hInv ((List.Perm.swap A B (B :: Γ')).cons A)
        have hC2 := ih d₁.height (by omega) hC1
          ((List.Perm.swap B A (B :: Γ')).trans ((List.Perm.swap B A Γ').cons B))
        obtain ⟨e, he⟩ := hC2.perm (List.Perm.swap A B Γ')
        exact ⟨.andL A B (.refl _) e, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        have hSub : (A :: B :: Γ₁).Perm (X :: X :: A :: B :: Γ'') :=
          ((h1.cons B).cons A).trans
            ((((List.Perm.swap X B _).trans ((List.Perm.swap X B Γ'').cons X)).cons A).trans
              ((List.Perm.swap X A _).trans ((List.Perm.swap X A _).cons X)))
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hSub
        have hPrem : (X :: A :: B :: Γ'').Perm (A :: B :: X :: Γ'') :=
          (List.Perm.swap A X _).trans ((List.Perm.swap B X Γ'').cons A)
        exact ⟨.andL A B ((h2.cons X).trans (List.Perm.swap _ _ _)) (e.perm hPrem),
          by simp only [height, height_perm]; omega⟩
    | orR1 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.orR1 e, by simp only [height]; omega⟩
    | orR2 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.orR2 e, by simp only [height]; omega⟩
    | @orL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : CFormula.disj A B = X
      · subst hEq
        have h1 : Γ₁.Perm (.disj A B :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        have hInv1 := inv_orL_left ⟨d₁, le_rfl⟩ ((h1.cons A).trans (List.Perm.swap _ A Γ'))
        have hInv2 := inv_orL_right ⟨d₂, le_rfl⟩ ((h1.cons B).trans (List.Perm.swap _ B Γ'))
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) hInv1 (.refl _)
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) hInv2 (.refl _)
        exact ⟨.orL A B (.refl _) e₁ e₂, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons A).trans ((List.Perm.swap X A _).trans ((List.Perm.swap X A Γ'').cons X)))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons B).trans ((List.Perm.swap X B _).trans ((List.Perm.swap X B Γ'').cons X)))
        exact ⟨.orL A B ((h2.cons X).trans (List.Perm.swap _ _ _))
            (e₁.perm (List.Perm.swap _ _ _)) (e₂.perm (List.Perm.swap _ _ _)),
          by simp only [height, height_perm]; omega⟩
    | @impR _ A _ d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
        ((hΓ.cons A).trans ((List.Perm.swap X A _).trans ((List.Perm.swap X A Γ').cons X)))
      exact ⟨.impR (e.perm (List.Perm.swap _ _ _)), by simp only [height, height_perm]; omega⟩
    | @impL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : CFormula.imp A B = X
      · subst hEq
        have h1 : Γ₁.Perm (.imp A B :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ (h1.cons _)
        have hInv2 := inv_impL_right ⟨d₂, le_rfl⟩ ((h1.cons B).trans (List.Perm.swap _ B Γ'))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) hInv2 (.refl _)
        exact ⟨.impL A B (.refl _) e₁ e₂, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons _).trans ((List.Perm.swap X _ _).trans ((List.Perm.swap X _ Γ'').cons X)))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons B).trans ((List.Perm.swap X B _).trans ((List.Perm.swap X B Γ'').cons X)))
        exact ⟨.impL A B ((h2.cons X).trans (List.Perm.swap _ _ _))
            (e₁.perm (List.Perm.swap _ _ _)) (e₂.perm (List.Perm.swap _ _ _)),
          by simp only [height, height_perm]; omega⟩
    | negNegR d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negNegR e, by simp only [height]; omega⟩
    | @negNegL A _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : CFormula.neg (.neg A) = X
      · subst hEq
        have h1 : Γ₁.Perm (.neg (.neg A) :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        have hInv := inv_negNegL ⟨d₁, le_rfl⟩ ((h1.cons A).trans (List.Perm.swap _ A Γ'))
        obtain ⟨e, he⟩ := ih d₁.height (by omega) hInv (.refl _)
        exact ⟨.negNegL A (.refl _) e, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons A).trans ((List.Perm.swap X A _).trans ((List.Perm.swap X A Γ'').cons X)))
        exact ⟨.negNegL A ((h2.cons X).trans (List.Perm.swap _ _ _))
            (e.perm (List.Perm.swap _ _ _)),
          by simp only [height, height_perm]; omega⟩
    | negAndR1 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negAndR1 e, by simp only [height]; omega⟩
    | negAndR2 d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      exact ⟨.negAndR2 e, by simp only [height]; omega⟩
    | @negAndL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : CFormula.neg (.conj A B) = X
      · subst hEq
        have h1 : Γ₁.Perm (.neg (.conj A B) :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        have hInv1 := inv_negAndL_left ⟨d₁, le_rfl⟩
          ((h1.cons (.neg A)).trans (List.Perm.swap _ (.neg A) Γ'))
        have hInv2 := inv_negAndL_right ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans (List.Perm.swap _ (.neg B) Γ'))
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) hInv1 (.refl _)
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) hInv2 (.refl _)
        exact ⟨.negAndL A B (.refl _) e₁ e₂, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons (.neg A)).trans
            ((List.Perm.swap X (.neg A) _).trans ((List.Perm.swap X (.neg A) Γ'').cons X)))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans
            ((List.Perm.swap X (.neg B) _).trans ((List.Perm.swap X (.neg B) Γ'').cons X)))
        exact ⟨.negAndL A B ((h2.cons X).trans (List.Perm.swap _ _ _))
            (e₁.perm (List.Perm.swap _ _ _)) (e₂.perm (List.Perm.swap _ _ _)),
          by simp only [height, height_perm]; omega⟩
    | negOrR d₁ d₂ =>
      simp only [height] at hn
      obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hΓ
      obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩ hΓ
      exact ⟨.negOrR e₁ e₂, by simp only [height]; omega⟩
    | @negOrL A B _ Γ₁ _ h' d₁ =>
      simp only [height] at hn
      by_cases hEq : CFormula.neg (.disj A B) = X
      · subst hEq
        have h1 : Γ₁.Perm (.neg (.disj A B) :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        have hInv := inv_negOrL ⟨d₁, le_rfl⟩
          (((h1.cons B.neg).cons A.neg).trans
            (((List.Perm.swap _ B.neg Γ').cons A.neg).trans (List.Perm.swap _ A.neg _)))
        have hC1 := ih d₁.height (by omega) hInv
          ((List.Perm.swap A.neg B.neg (B.neg :: Γ')).cons A.neg)
        have hC2 := ih d₁.height (by omega) hC1
          ((List.Perm.swap B.neg A.neg (B.neg :: Γ')).trans
            ((List.Perm.swap B.neg A.neg Γ').cons B.neg))
        obtain ⟨e, he⟩ := hC2.perm (List.Perm.swap A.neg B.neg Γ')
        exact ⟨.negOrL A B (.refl _) e, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        have hSub : (.neg A :: .neg B :: Γ₁).Perm (X :: X :: .neg A :: .neg B :: Γ'') :=
          ((h1.cons (.neg B)).cons (.neg A)).trans
            ((((List.Perm.swap X (.neg B) _).trans
              ((List.Perm.swap X (.neg B) Γ'').cons X)).cons (.neg A)).trans
              ((List.Perm.swap X (.neg A) _).trans ((List.Perm.swap X (.neg A) _).cons X)))
        obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ hSub
        have hPrem : (X :: .neg A :: .neg B :: Γ'').Perm (.neg A :: .neg B :: X :: Γ'') :=
          (List.Perm.swap (.neg A) X _).trans ((List.Perm.swap (.neg B) X Γ'').cons A.neg)
        exact ⟨.negOrL A B ((h2.cons X).trans (List.Perm.swap _ _ _)) (e.perm hPrem),
          by simp only [height, height_perm]; omega⟩
    | @negImpR _ A _ d₁ =>
      simp only [height] at hn
      obtain ⟨e, he⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
        ((hΓ.cons A).trans ((List.Perm.swap X A _).trans ((List.Perm.swap X A Γ').cons X)))
      exact ⟨.negImpR (e.perm (List.Perm.swap _ _ _)), by simp only [height, height_perm]; omega⟩
    | @negImpL A B _ Γ₁ _ h' d₁ d₂ =>
      simp only [height] at hn
      by_cases hEq : CFormula.neg (.imp A B) = X
      · subst hEq
        have h1 : Γ₁.Perm (.neg (.imp A B) :: Γ') := List.Perm.cons_inv (h'.symm.trans hΓ)
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩ (h1.cons _)
        have hInv2 := inv_negImpL_right ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans (List.Perm.swap _ (.neg B) Γ'))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) hInv2 (.refl _)
        exact ⟨.negImpL A B (.refl _) e₁ e₂, by simp only [height]; omega⟩
      · obtain ⟨Γ'', h1, h2⟩ := perm_split_dup h' hΓ hEq
        obtain ⟨e₁, he₁⟩ := ih d₁.height (by omega) ⟨d₁, le_rfl⟩
          ((h1.cons _).trans ((List.Perm.swap X _ _).trans ((List.Perm.swap X _ Γ'').cons X)))
        obtain ⟨e₂, he₂⟩ := ih d₂.height (by omega) ⟨d₂, le_rfl⟩
          ((h1.cons (.neg B)).trans
            ((List.Perm.swap X (.neg B) _).trans ((List.Perm.swap X (.neg B) Γ'').cons X)))
        exact ⟨.negImpL A B ((h2.cons X).trans (List.Perm.swap _ _ _))
            (e₁.perm (List.Perm.swap _ _ _)) (e₂.perm (List.Perm.swap _ _ _)),
          by simp only [height, height_perm]; omega⟩

end G3CDeriv

namespace G3CProves

variable {α : Type u}

/-- Admissibility of antecedent permutation for `G3CProves`. -/
theorem perm {Γ Δ : List (CFormula α)} {C : CFormula α} (h : Γ.Perm Δ) :
    G3CProves Γ C → G3CProves Δ C
  | ⟨d⟩ => ⟨d.perm h⟩

/-- Admissibility of single-formula weakening for `G3CProves`. -/
theorem weaken_cons (X : CFormula α) {Γ : List (CFormula α)} {C : CFormula α} :
    G3CProves Γ C → G3CProves (X :: Γ) C
  | ⟨d⟩ => ⟨d.weaken_cons X⟩

/-- Admissibility of left contraction for `G3CProves`. -/
theorem contract {X C : CFormula α} {Γ : List (CFormula α)} :
    G3CProves (X :: X :: Γ) C → G3CProves (X :: Γ) C
  | ⟨d⟩ =>
      let ⟨e, _⟩ := G3CDeriv.contractH d.height ⟨d, le_rfl⟩ (.refl _)
      ⟨e⟩

/-- Admissibility of contracting an element already present in the context. -/
theorem contract_mem {X C : CFormula α} {Γ : List (CFormula α)} (hX : X ∈ Γ)
    (hd : G3CProves (X :: Γ) C) : G3CProves Γ C := by
  obtain ⟨Γ', hΓ'⟩ := perm_of_mem hX
  exact perm hΓ'.symm (contract (perm (hΓ'.cons X) hd))

/-- Admissibility of weakening on the right of an antecedent list. -/
theorem weaken_append_right (Δ : List (CFormula α)) {Γ : List (CFormula α)} {C : CFormula α}
    (hd : G3CProves Γ C) : G3CProves (Γ ++ Δ) C := by
  induction Δ with
  | nil => simpa using hd
  | cons y ys ih =>
      exact perm List.perm_middle.symm (weaken_cons y ih)

/-- Full structural admissibility (weakening, permutation, contraction) for `G3CProves`. -/
theorem weaken {Γ Γ' : List (CFormula α)} {C : CFormula α} (h : ∀ x ∈ Γ, x ∈ Γ')
    (hd : G3CProves Γ C) : G3CProves Γ' C := by
  have hApp : G3CProves (Γ ++ Γ') C := weaken_append_right Γ' hd
  clear hd
  induction Γ with
  | nil => exact hApp
  | cons x xs ih =>
      have hx : x ∈ xs ++ Γ' := List.mem_append_right xs (h x List.mem_cons_self)
      exact ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) (contract_mem hx hApp)

end G3CProves

end Papers.arxiv_2507_06854
