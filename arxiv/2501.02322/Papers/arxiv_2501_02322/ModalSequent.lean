module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Sequent
   calculus for the subintuitionistic logic ${\sf WF_{N_{2}}} $", arXiv:2501.02322,
   https://arxiv.org/abs/2501.02322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02322.ModalSyntax
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# Gentzen Sequent Calculus $\mathsf{G3M_{Nec}}$ and Cut Admissibility

This module formalizes the Gentzen-style sequent calculus $\mathsf{G3M_{Nec}}$ for the classical
modal logic $\mathsf{M_{Nec}} = \mathrm{EM} + \square\top$, establishing generalized identity,
height-preserving weakening, height-preserving rule invertibility, height-preserving contraction,
cut admissibility, and singleton box inversion under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02322.G3MNecDeriv`, `Papers.arxiv_2501_02322.G3MNecProvesAt`,
  `Papers.arxiv_2501_02322.G3MNecProves`: proof trees, bounded-height derivability, and
  unrestricted derivability in $\mathsf{G3M_{Nec}}$.
- `Papers.arxiv_2501_02322.G3MNecDeriv.idGeneral`, `weakenL`, `weakenR`, `weakenLMultiset`,
  `weakenRMultiset`: generalized identity and height-preserving weakening.
- `Papers.arxiv_2501_02322.G3MNecDeriv.invAndL`, `invAndR_left`, `invAndR_right`,
  `invOrL_left`, `invOrL_right`, `invOrR`, `invImpL_left`, `invImpL_right`, `invImpR`:
  height-preserving invertibility of all propositional rules.
- `Papers.arxiv_2501_02322.G3MNecDeriv.contrL`, `contrR`, `contrLMultiset`, `contrRMultiset`:
  height-preserving left and right contraction.
- `Papers.arxiv_2501_02322.G3MNecDeriv.cut`, `G3MNecProves.cut`,
  `g3mNecProves_of_g3mNecProves_boxList_singleton`,
  `g3mNecProves_of_g3mNecProves_singleton_box`,
  `g3mNecProves_of_g3mNecProves_box_box`: cut admissibility and singleton box inversion.
- `Papers.arxiv_2501_02322.G3MNecDerivPrinted`,
  `Papers.arxiv_2501_02322.not_nonempty_g3mNecDerivPrinted_or_id`,
  `Papers.arxiv_2501_02322.not_nonempty_g3mNecDerivPrinted_or_id_nat`: counterexample showing
  that the literally printed two-premise $(R_{\lor_\square})$ rule in `\label{G3MN}` does not
  derive $p \lor q \Rightarrow p \lor q$ for distinct atoms $p \neq q$.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Gentzen rules of $\mathsf{G3M_{Nec}}$: `G3MNecDeriv`, `G3MNecProvesAt`, `G3MNecProves`.
  - Structural admissibility: `G3MNecDeriv.idGeneral`, `G3MNecDeriv.weakenL`,
    `G3MNecDeriv.weakenR`, height-preserving invertibility, `G3MNecDeriv.contrL`,
    `G3MNecDeriv.contrR`, `G3MNecDeriv.cut`.
  - Modal box inversion: `g3mNecProves_of_g3mNecProves_boxList_singleton`,
    `g3mNecProves_of_g3mNecProves_singleton_box`, `g3mNecProves_of_g3mNecProves_box_box`.

## Formalization Notes

- In `Gentzen-style_for_WFN2.tex` (`\label{G3MN}`, lines 558–561),
  the right disjunction rule $(R_{\lor_\square})$ is printed with two premises
  $\Gamma \Rightarrow \Delta, A$ and $\Gamma \Rightarrow \Delta, B$ instead of Orlandelli's
  single-premise G3 rule $\Gamma \Rightarrow \Delta, A, B$ (`arXiv:1903.11342v4`, Table 1). Under
  the printed two-premise rule (`G3MNecDerivPrinted`), generalized identity fails on
  $p \lor q \Rightarrow p \lor q$ (`not_nonempty_g3mNecDerivPrinted_or_id`). `G3MNecDeriv` uses
  the single-premise rule $\Gamma \Rightarrow \Delta, A, B \vdash \Gamma \Rightarrow \Delta,
  A \lor B$.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### The Sequent Calculus $\mathsf{G3M_{Nec}}$ -/

/-- Proof trees of the Gentzen-style sequent calculus $\mathsf{G3M_{Nec}}$ deriving sequents
$\Gamma \Rightarrow \Delta$ of finite multisets of $\mathcal{L}_{\square}$ formulas. -/
inductive G3MNecDeriv {V : Type u} :
    Multiset (ModalBoxForm V) → Multiset (ModalBoxForm V) → Type u
  /-- Identity axiom $p, \Gamma \Rightarrow \Delta, p$ for atomic variable $p$. -/
  | id (p : V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (.var p ::ₘ Γ) (.var p ::ₘ Δ)
  /-- Left falsum axiom $\bot, \Gamma \Rightarrow \Delta$. -/
  | botL (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (.bot ::ₘ Γ) Δ
  /-- Left conjunction rule $(L_{\wedge_\square})$ from $A, B, \Gamma \Rightarrow \Delta$ to
  $A \wedge B, \Gamma \Rightarrow \Delta$. -/
  | andL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (A ::ₘ B ::ₘ Γ) Δ → G3MNecDeriv (A.and B ::ₘ Γ) Δ
  /-- Right conjunction rule $(R_{\wedge_\square})$ from $\Gamma \Rightarrow \Delta, A$ and
  $\Gamma \Rightarrow \Delta, B$ to $\Gamma \Rightarrow \Delta, A \wedge B$. -/
  | andR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv Γ (A ::ₘ Δ) → G3MNecDeriv Γ (B ::ₘ Δ) →
      G3MNecDeriv Γ (A.and B ::ₘ Δ)
  /-- Left disjunction rule $(L_{\vee_\square})$ from $A, \Gamma \Rightarrow \Delta$ and
  $B, \Gamma \Rightarrow \Delta$ to $A \vee B, \Gamma \Rightarrow \Delta$. -/
  | orL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (A ::ₘ Γ) Δ → G3MNecDeriv (B ::ₘ Γ) Δ →
      G3MNecDeriv (A.or B ::ₘ Γ) Δ
  /-- Right disjunction rule $(R_{\vee_\square})$ from $\Gamma \Rightarrow \Delta, A, B$ to
  $\Gamma \Rightarrow \Delta, A \vee B$. -/
  | orR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv Γ (A ::ₘ B ::ₘ Δ) → G3MNecDeriv Γ (A.or B ::ₘ Δ)
  /-- Left implication rule $(L_{\supset_\square})$ from $\Gamma \Rightarrow \Delta, A$ and
  $B, \Gamma \Rightarrow \Delta$ to $A \supset B, \Gamma \Rightarrow \Delta$. -/
  | impL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv Γ (A ::ₘ Δ) → G3MNecDeriv (B ::ₘ Γ) Δ →
      G3MNecDeriv (A.imp B ::ₘ Γ) Δ
  /-- Right implication rule $(R_{\supset_\square})$ from $A, \Gamma \Rightarrow \Delta, B$
  to $\Gamma \Rightarrow \Delta, A \supset B$. -/
  | impR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (A ::ₘ Γ) (B ::ₘ Δ) → G3MNecDeriv Γ (A.imp B ::ₘ Δ)
  /-- Modal monotonicity rule $(LR_{M_\square})$ from $A \Rightarrow B$ to
  $\square A, \Gamma \Rightarrow \Delta, \square B$. -/
  | boxLR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv (A ::ₘ ∅) (B ::ₘ ∅) →
      G3MNecDeriv (A.box ::ₘ Γ) (B.box ::ₘ Δ)
  /-- Modal necessitation rule $(R_{N_\square})$ from $\Rightarrow B$ to
  $\Gamma \Rightarrow \Delta, \square B$. -/
  | boxR (B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDeriv ∅ (B ::ₘ ∅) → G3MNecDeriv Γ (B.box ::ₘ Δ)

namespace G3MNecDeriv

variable {V : Type u}

/-- Transport a `G3MNecDeriv` proof tree along multiset equalities on the antecedent and
succedent. -/
def cast {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (d : G3MNecDeriv Γ Δ) : G3MNecDeriv Γ' Δ' :=
  hΓ ▸ hΔ ▸ d

/-- Casting along reflexive equalities is the identity. -/
@[simp] theorem cast_rfl {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) :
    d.cast rfl rfl = d := rfl

/-- Composing two `G3MNecDeriv.cast` transports yields a single `G3MNecDeriv.cast`. -/
@[simp] theorem cast_cast {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ Δ₃ : Multiset (ModalBoxForm V)}
    (hΓ₁ : Γ₁ = Γ₂) (hΔ₁ : Δ₁ = Δ₂) (hΓ₂ : Γ₂ = Γ₃) (hΔ₂ : Δ₂ = Δ₃)
    (d : G3MNecDeriv Γ₁ Δ₁) :
    (d.cast hΓ₁ hΔ₁).cast hΓ₂ hΔ₂ = d.cast (hΓ₁.trans hΓ₂) (hΔ₁.trans hΔ₂) := by
  cases hΓ₁; cases hΔ₁; rfl

/-- Height of a `G3MNecDeriv` proof tree, with initial sequents having height `0`. -/
def height : {Γ Δ : Multiset (ModalBoxForm V)} → G3MNecDeriv Γ Δ → ℕ
  | _, _, .id _ _ _ => 0
  | _, _, .botL _ _ => 0
  | _, _, .andL _ _ _ _ d => d.height + 1
  | _, _, .andR _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orR _ _ _ _ d => d.height + 1
  | _, _, .impL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .impR _ _ _ _ d => d.height + 1
  | _, _, .boxLR _ _ _ _ d => d.height + 1
  | _, _, .boxR _ _ _ d => d.height + 1

/-- Height of `G3MNecDeriv.id` is `0`. -/
@[simp] theorem height_id (p : V) (Γ Δ : Multiset (ModalBoxForm V)) : (id p Γ Δ).height = 0 := rfl

/-- Height of `G3MNecDeriv.botL` is `0`. -/
@[simp] theorem height_botL (Γ Δ : Multiset (ModalBoxForm V)) : (botL Γ Δ).height = 0 := rfl

/-- Height of `G3MNecDeriv.andL` is `d.height + 1`. -/
@[simp] theorem height_andL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d : G3MNecDeriv (A ::ₘ B ::ₘ Γ) Δ) : (andL A B Γ Δ d).height = d.height + 1 := rfl

/-- Height of `G3MNecDeriv.andR` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_andR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d₁ : G3MNecDeriv Γ (A ::ₘ Δ)) (d₂ : G3MNecDeriv Γ (B ::ₘ Δ)) :
    (andR A B Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of `G3MNecDeriv.orL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_orL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d₁ : G3MNecDeriv (A ::ₘ Γ) Δ) (d₂ : G3MNecDeriv (B ::ₘ Γ) Δ) :
    (orL A B Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of `G3MNecDeriv.orR` is `d.height + 1`. -/
@[simp] theorem height_orR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d : G3MNecDeriv Γ (A ::ₘ B ::ₘ Δ)) : (orR A B Γ Δ d).height = d.height + 1 := rfl

/-- Height of `G3MNecDeriv.impL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_impL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d₁ : G3MNecDeriv Γ (A ::ₘ Δ)) (d₂ : G3MNecDeriv (B ::ₘ Γ) Δ) :
    (impL A B Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl

/-- Height of `G3MNecDeriv.impR` is `d.height + 1`. -/
@[simp] theorem height_impR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d : G3MNecDeriv (A ::ₘ Γ) (B ::ₘ Δ)) : (impR A B Γ Δ d).height = d.height + 1 := rfl

/-- Height of `G3MNecDeriv.boxLR` is `d.height + 1`. -/
@[simp] theorem height_boxLR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d : G3MNecDeriv (A ::ₘ ∅) (B ::ₘ ∅)) : (boxLR A B Γ Δ d).height = d.height + 1 := rfl

/-- Height of `G3MNecDeriv.boxR` is `d.height + 1`. -/
@[simp] theorem height_boxR (B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V))
    (d : G3MNecDeriv ∅ (B ::ₘ ∅)) : (boxR B Γ Δ d).height = d.height + 1 := rfl

/-- `G3MNecDeriv.cast` preserves proof-tree height. -/
@[simp] theorem height_cast {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)} (hΓ : Γ = Γ')
    (hΔ : Δ = Δ') (d : G3MNecDeriv Γ Δ) : (d.cast hΓ hΔ).height = d.height := by
  cases hΓ; cases hΔ; rfl

end G3MNecDeriv

/-- Bounded-height derivability $\vdash_n \Gamma \Rightarrow \Delta$ in $\mathsf{G3M_{Nec}}$:
existence of a derivation of height at most `n`. -/
def G3MNecProvesAt {V : Type u} (n : ℕ) (Γ Δ : Multiset (ModalBoxForm V)) : Prop :=
  ∃ d : G3MNecDeriv Γ Δ, d.height ≤ n

/-- Definitional expansion of `G3MNecProvesAt`. -/
lemma g3mNecProvesAt_def {V : Type u} (n : ℕ) (Γ Δ : Multiset (ModalBoxForm V)) :
    G3MNecProvesAt n Γ Δ = ∃ d : G3MNecDeriv Γ Δ, d.height ≤ n := rfl

/-- Characterization of `G3MNecProvesAt`. -/
@[simp, grind =] theorem g3mNecProvesAt_iff {V : Type u} {n : ℕ} {Γ Δ : Multiset (ModalBoxForm V)} :
    G3MNecProvesAt n Γ Δ ↔ ∃ d : G3MNecDeriv Γ Δ, d.height ≤ n := Iff.rfl

/-- Derivability $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{G3M_{Nec}}$. -/
def G3MNecProves {V : Type u} (Γ Δ : Multiset (ModalBoxForm V)) : Prop :=
  Nonempty (G3MNecDeriv Γ Δ)

/-- Definitional expansion of `G3MNecProves`. -/
lemma g3mNecProves_def {V : Type u} (Γ Δ : Multiset (ModalBoxForm V)) :
    G3MNecProves Γ Δ = Nonempty (G3MNecDeriv Γ Δ) := rfl

/-- Characterization of `G3MNecProves`. -/
@[simp, grind =] theorem g3mNecProves_iff {V : Type u} {Γ Δ : Multiset (ModalBoxForm V)} :
    G3MNecProves Γ Δ ↔ Nonempty (G3MNecDeriv Γ Δ) := Iff.rfl

/-- Monotonicity of bounded-height derivability in the height bound `n`. -/
theorem G3MNecProvesAt.mono {V : Type u} {m n : ℕ} (hmn : m ≤ n)
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt m Γ Δ) :
    G3MNecProvesAt n Γ Δ := let ⟨d, hd⟩ := h; ⟨d, hd.trans hmn⟩

/-- Bounded-height derivability implies unrestricted derivability. -/
theorem G3MNecProvesAt.toG3MNecProves {V : Type u} {n : ℕ}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt n Γ Δ) :
    G3MNecProves Γ Δ := ⟨h.choose⟩

/-- Unrestricted derivability is equivalent to bounded-height derivability for some `n`. -/
theorem g3mNecProves_iff_exists_provesAt {V : Type u} {Γ Δ : Multiset (ModalBoxForm V)} :
    G3MNecProves Γ Δ ↔ ∃ n : ℕ, G3MNecProvesAt n Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, h⟩ ↦ h.toG3MNecProves⟩

namespace G3MNecDeriv

variable {V : Type u}

/-! ### Generalized Identity and Height-Preserving Weakening -/

/-- Generalized identity $A, \Gamma \Rightarrow \Delta, A$ is derivable in $\mathsf{G3M_{Nec}}$
for every formula $A \in \mathcal{L}_{\square}$ and arbitrary side multisets $\Gamma, \Delta$. -/
def idGeneral : (A : ModalBoxForm V) → (Γ Δ : Multiset (ModalBoxForm V)) →
    G3MNecDeriv (A ::ₘ Γ) (A ::ₘ Δ)
  | .var p, Γ, Δ => id p Γ Δ
  | .bot, Γ, Δ => botL Γ (.bot ::ₘ Δ)
  | .and B C, Γ, Δ =>
    andL B C Γ (B.and C ::ₘ Δ) (andR B C (B ::ₘ C ::ₘ Γ) Δ
      (idGeneral B (C ::ₘ Γ) Δ) (cast (Multiset.cons_swap C B Γ) rfl (idGeneral C (B ::ₘ Γ) Δ)))
  | .or B C, Γ, Δ =>
    orR B C (B.or C ::ₘ Γ) Δ (orL B C Γ (B ::ₘ C ::ₘ Δ)
      (idGeneral B Γ (C ::ₘ Δ)) (cast rfl (Multiset.cons_swap C B Δ) (idGeneral C Γ (B ::ₘ Δ))))
  | .imp B C, Γ, Δ =>
    impR B C (B.imp C ::ₘ Γ) Δ (cast (Multiset.cons_swap (B.imp C) B Γ) rfl
      (impL B C (B ::ₘ Γ) (C ::ₘ Δ) (idGeneral B Γ (C ::ₘ Δ)) (idGeneral C (B ::ₘ Γ) Δ)))
  | .box B, Γ, Δ => boxLR B B Γ Δ (idGeneral B ∅ ∅)

/-- Height-preserving left weakening: from $\Gamma \Rightarrow \Delta$ derive
$D, \Gamma \Rightarrow \Delta$. -/
def weakenL (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)} :
    G3MNecDeriv Γ Δ → G3MNecDeriv (D ::ₘ Γ) Δ
  | .id p Γ' Δ' => (id p (D ::ₘ Γ') Δ').cast (Multiset.cons_swap (.var p) D Γ') rfl
  | .botL Γ' Δ' => (botL (D ::ₘ Γ') Δ').cast (Multiset.cons_swap .bot D Γ') rfl
  | .andL A B Γ' Δ' d => (andL A B (D ::ₘ Γ') Δ'
      ((d.weakenL D).cast (by rw [Multiset.cons_swap D A, Multiset.cons_swap D B]) rfl)).cast
      (Multiset.cons_swap (A.and B) D Γ') rfl
  | .andR A B Γ' Δ' d₁ d₂ => andR A B (D ::ₘ Γ') Δ' (d₁.weakenL D) (d₂.weakenL D)
  | .orL A B Γ' Δ' d₁ d₂ => (orL A B (D ::ₘ Γ') Δ'
      ((d₁.weakenL D).cast (Multiset.cons_swap D A Γ') rfl)
      ((d₂.weakenL D).cast (Multiset.cons_swap D B Γ') rfl)).cast
      (Multiset.cons_swap (A.or B) D Γ') rfl
  | .orR A B Γ' Δ' d => orR A B (D ::ₘ Γ') Δ' (d.weakenL D)
  | .impL A B Γ' Δ' d₁ d₂ => (impL A B (D ::ₘ Γ') Δ' (d₁.weakenL D)
      ((d₂.weakenL D).cast (Multiset.cons_swap D B Γ') rfl)).cast
      (Multiset.cons_swap (A.imp B) D Γ') rfl
  | .impR A B Γ' Δ' d =>
    impR A B (D ::ₘ Γ') Δ' ((d.weakenL D).cast (Multiset.cons_swap D A Γ') rfl)
  | .boxLR A B Γ' Δ' d => (boxLR A B (D ::ₘ Γ') Δ' d).cast (Multiset.cons_swap A.box D Γ') rfl
  | .boxR B Γ' Δ' d => boxR B (D ::ₘ Γ') Δ' d

/-- `G3MNecDeriv.weakenL` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenL (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ Δ) : (d.weakenL D).height = d.height := by induction d <;> simp [weakenL, *]

/-- Height-preserving right weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Gamma \Rightarrow \Delta, D$. -/
def weakenR (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)} :
    G3MNecDeriv Γ Δ → G3MNecDeriv Γ (D ::ₘ Δ)
  | .id p Γ' Δ' => (id p Γ' (D ::ₘ Δ')).cast rfl (Multiset.cons_swap (.var p) D Δ')
  | .botL Γ' Δ' => botL Γ' (D ::ₘ Δ')
  | .andL A B Γ' Δ' d => andL A B Γ' (D ::ₘ Δ') (d.weakenR D)
  | .andR A B Γ' Δ' d₁ d₂ => (andR A B Γ' (D ::ₘ Δ')
      ((d₁.weakenR D).cast rfl (Multiset.cons_swap D A Δ'))
      ((d₂.weakenR D).cast rfl (Multiset.cons_swap D B Δ'))).cast
      rfl (Multiset.cons_swap (A.and B) D Δ')
  | .orL A B Γ' Δ' d₁ d₂ => orL A B Γ' (D ::ₘ Δ') (d₁.weakenR D) (d₂.weakenR D)
  | .orR A B Γ' Δ' d => (orR A B Γ' (D ::ₘ Δ')
      ((d.weakenR D).cast rfl (by rw [Multiset.cons_swap D A, Multiset.cons_swap D B]))).cast
      rfl (Multiset.cons_swap (A.or B) D Δ')
  | .impL A B Γ' Δ' d₁ d₂ =>
    impL A B Γ' (D ::ₘ Δ') ((d₁.weakenR D).cast rfl (Multiset.cons_swap D A Δ')) (d₂.weakenR D)
  | .impR A B Γ' Δ' d => (impR A B Γ' (D ::ₘ Δ')
      ((d.weakenR D).cast rfl (Multiset.cons_swap D B Δ'))).cast
      rfl (Multiset.cons_swap (A.imp B) D Δ')
  | .boxLR A B Γ' Δ' d => (boxLR A B Γ' (D ::ₘ Δ') d).cast rfl (Multiset.cons_swap B.box D Δ')
  | .boxR B Γ' Δ' d => (boxR B Γ' (D ::ₘ Δ') d).cast rfl (Multiset.cons_swap B.box D Δ')

/-- `G3MNecDeriv.weakenR` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenR (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ Δ) : (d.weakenR D).height = d.height := by induction d <;> simp [weakenR, *]

end G3MNecDeriv

end Papers.arxiv_2501_02322

end

public section

universe u

namespace Papers.arxiv_2501_02322

namespace G3MNecDeriv

variable {V : Type u}

private lemma nil_coe_add {α : Type u} (s : Multiset α) :
    (([] : List α) : Multiset α) + s = s := zero_add s

private lemma cons_coe_add {α : Type u} (a : α) (l : List α) (s : Multiset α) :
    ((a :: l : List α) : Multiset α) + s = a ::ₘ ((l : Multiset α) + s) :=
  Multiset.cons_add a (l : Multiset α) s

private def weakenLList : (l : List (ModalBoxForm V)) →
    {Γ Δ : Multiset (ModalBoxForm V)} → G3MNecDeriv Γ Δ →
    G3MNecDeriv ((l : Multiset (ModalBoxForm V)) + Γ) Δ
  | [], _, _, d => d.cast (nil_coe_add _).symm rfl
  | D :: l, _, _, d => ((weakenLList l d).weakenL D).cast (cons_coe_add D l _).symm rfl

private theorem height_weakenLList (l : List (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) :
    (weakenLList l d).height = d.height := by
  induction l with
  | nil => unfold weakenLList; rw [height_cast]
  | cons D l ih => unfold weakenLList; rw [height_cast, height_weakenL, ih]

/-- Height-preserving multiset left weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Xi, \Gamma \Rightarrow \Delta$. -/
noncomputable def weakenLMultiset (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) : G3MNecDeriv (Ξ + Γ) Δ :=
  (weakenLList Ξ.toList d).cast (by simp) rfl

/-- `G3MNecDeriv.weakenLMultiset` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenLMultiset (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) :
    (d.weakenLMultiset Ξ).height = d.height := by simp [weakenLMultiset, height_weakenLList]

private def weakenRList : (l : List (ModalBoxForm V)) →
    {Γ Δ : Multiset (ModalBoxForm V)} → G3MNecDeriv Γ Δ →
    G3MNecDeriv Γ ((l : Multiset (ModalBoxForm V)) + Δ)
  | [], _, _, d => d.cast rfl (nil_coe_add _).symm
  | D :: l, _, _, d => ((weakenRList l d).weakenR D).cast rfl (cons_coe_add D l _).symm

private theorem height_weakenRList (l : List (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) :
    (weakenRList l d).height = d.height := by
  induction l with
  | nil => unfold weakenRList; rw [height_cast]
  | cons D l ih => unfold weakenRList; rw [height_cast, height_weakenR, ih]

/-- Height-preserving multiset right weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Gamma \Rightarrow \Xi, \Delta$. -/
noncomputable def weakenRMultiset (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) : G3MNecDeriv Γ (Ξ + Δ) :=
  (weakenRList Ξ.toList d).cast rfl (by simp)

/-- `G3MNecDeriv.weakenRMultiset` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenRMultiset (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ Δ) :
    (d.weakenRMultiset Ξ).height = d.height := by simp [weakenRMultiset, height_weakenRList]

end G3MNecDeriv

/-- Generalized identity $A, \Gamma \Rightarrow \Delta, A$ for `G3MNecProves`. -/
theorem g3mNecProves_idGeneral {V : Type u} (A : ModalBoxForm V)
    (Γ Δ : Multiset (ModalBoxForm V)) : G3MNecProves (A ::ₘ Γ) (A ::ₘ Δ) :=
  ⟨G3MNecDeriv.idGeneral A Γ Δ⟩

/-- Height-preserving left weakening for `G3MNecProvesAt`. -/
theorem G3MNecProvesAt.weakenL {V : Type u} (D : ModalBoxForm V) {n : ℕ}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt n Γ Δ) :
    G3MNecProvesAt n (D ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; ⟨d.weakenL D, (d.height_weakenL D).trans_le hd⟩

/-- Height-preserving right weakening for `G3MNecProvesAt`. -/
theorem G3MNecProvesAt.weakenR {V : Type u} (D : ModalBoxForm V) {n : ℕ}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt n Γ Δ) :
    G3MNecProvesAt n Γ (D ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; ⟨d.weakenR D, (d.height_weakenR D).trans_le hd⟩

/-- Left weakening for `G3MNecProves`. -/
theorem G3MNecProves.weakenL {V : Type u} (D : ModalBoxForm V)
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ Δ) : G3MNecProves (D ::ₘ Γ) Δ :=
  h.elim fun d ↦ ⟨d.weakenL D⟩

/-- Right weakening for `G3MNecProves`. -/
theorem G3MNecProves.weakenR {V : Type u} (D : ModalBoxForm V)
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ Δ) : G3MNecProves Γ (D ::ₘ Δ) :=
  h.elim fun d ↦ ⟨d.weakenR D⟩

/-- Multiset left weakening for `G3MNecProves`. -/
theorem G3MNecProves.weakenLMultiset {V : Type u} (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ Δ) : G3MNecProves (Ξ + Γ) Δ :=
  h.elim fun d ↦ ⟨d.weakenLMultiset Ξ⟩

/-- Multiset right weakening for `G3MNecProves`. -/
theorem G3MNecProves.weakenRMultiset {V : Type u} (Ξ : Multiset (ModalBoxForm V))
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ Δ) : G3MNecProves Γ (Ξ + Δ) :=
  h.elim fun d ↦ ⟨d.weakenRMultiset Ξ⟩

/-! ### Height-Preserving Invertibility -/

private lemma add_cons' {α : Type u} (a : α) (s t : Multiset α) :
    s + (a ::ₘ t) = a ::ₘ (s + t) := Multiset.add_cons a s t

private lemma add_cons2' {α : Type u} (a b : α) (s t : Multiset α) :
    s + (a ::ₘ b ::ₘ t) = a ::ₘ b ::ₘ (s + t) := by rw [Multiset.add_cons, Multiset.add_cons]

private lemma cons_cons_swap {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private lemma cons_cons2_swap {α : Type u} (a b : α) (s : Multiset α) :
    a ::ₘ b ::ₘ b ::ₘ s = b ::ₘ b ::ₘ a ::ₘ s := by
  rw [Multiset.cons_swap a b]; exact congrArg (b ::ₘ ·) (Multiset.cons_swap a b s)

private lemma cons2_cons2_swap {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ c ::ₘ s = c ::ₘ c ::ₘ a ::ₘ b ::ₘ s := by
  rw [cons_cons_swap a b c, cons_cons_swap a b c]

private lemma cons_eq_cons_cases {α : Type u} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) : (a = b ∧ s = t) ∨ (∃ u, s = b ::ₘ u ∧ t = a ::ₘ u) :=
  (Multiset.cons_eq_cons.mp h).imp_right fun ⟨_, h'⟩ ↦ h'

private lemma cons_eq_cons_of_ne {α : Type u} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) : ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u :=
  (cons_eq_cons_cases h).resolve_left fun ⟨hab, _⟩ ↦ hne hab

private lemma cons_eq_cons_cons {α : Type u} {P D : α} {s t : Multiset α}
    (h : P ::ₘ s = D ::ₘ D ::ₘ t) :
    (D = P ∧ s = P ::ₘ t) ∨ (∃ v, t = P ::ₘ v ∧ s = D ::ₘ D ::ₘ v) := by
  rcases cons_eq_cons_cases h with ⟨rfl, rfl⟩ | ⟨u, rfl, hu⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases cons_eq_cons_cases hu with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨v, rfl, rfl⟩

namespace G3MNecDeriv

variable {V : Type u}

private theorem invLeft_aux {P : ModalBoxForm V} {ΞL ΞR : Multiset (ModalBoxForm V)}
    (hnotVar : ∀ p : V, P ≠ .var p) (hnotBot : P ≠ .bot)
    (hnotBox : ∀ C : ModalBoxForm V, P ≠ C.box)
    (hAnd : ∀ A B Γ Δ (d : G3MNecDeriv (A ::ₘ B ::ₘ Γ) Δ), P = A.and B →
      ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ d.height + 1)
    (hOr : ∀ A B Γ Δ (d₁ : G3MNecDeriv (A ::ₘ Γ) Δ) (d₂ : G3MNecDeriv (B ::ₘ Γ) Δ),
      P = A.or B → ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ max d₁.height d₂.height + 1)
    (hImp : ∀ A B Γ Δ (d₁ : G3MNecDeriv Γ (A ::ₘ Δ)) (d₂ : G3MNecDeriv (B ::ₘ Γ) Δ),
      P = A.imp B → ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ max d₁.height d₂.height + 1)
    {Γ₀ Δ₀ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ₀ Δ₀) :
    ∀ {Γ : Multiset (ModalBoxForm V)}, Γ₀ = P ::ₘ Γ →
      ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ₀), d'.height ≤ d.height := by
  induction d with
  | id p _ Δ₁ =>
    intro Γ hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (hnotVar p).symm hΓ
    exact ⟨(id p _ _).cast (add_cons' _ ΞL u).symm (add_cons' _ ΞR Δ₁).symm, by simp⟩
  | botL _ _ =>
    intro Γ hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne hnotBot.symm hΓ
    exact ⟨(botL _ _).cast (add_cons' .bot ΞL u).symm rfl, by simp⟩
  | andL A B Γ₁ Δ₁ d₁ ih =>
    intro Γ hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hAnd A B Γ₁ Δ₁ d₁ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap A B P u)
      exact ⟨(andL A B _ _ (d₁'.cast (add_cons2' A B ΞL u) rfl)).cast
        (add_cons' (A.and B) ΞL u).symm rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR A B _ Δ₁ d₁ d₂ ih₁ ih₂ =>
    intro Γ hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨(andR A B _ _ (d₁'.cast rfl (add_cons' A ΞR Δ₁))
      (d₂'.cast rfl (add_cons' B ΞR Δ₁))).cast rfl (add_cons' (A.and B) ΞR Δ₁).symm, by simp; omega⟩
  | orL A B Γ₁ Δ₁ d₁ d₂ ih₁ ih₂ =>
    intro Γ hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hOr A B Γ₁ Δ₁ d₁ d₂ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A P u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B P u)
      exact ⟨(orL A B _ _ (d₁'.cast (add_cons' A ΞL u) rfl)
        (d₂'.cast (add_cons' B ΞL u) rfl)).cast (add_cons' (A.or B) ΞL u).symm rfl, by simp; omega⟩
  | orR A B _ Δ₁ d₁ ih =>
    intro Γ hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨(orR A B _ _ (d₁'.cast rfl (add_cons2' A B ΞR Δ₁))).cast
      rfl (add_cons' (A.or B) ΞR Δ₁).symm, by simpa using Nat.succ_le_succ hd₁'⟩
  | impL A B Γ₁ Δ₁ d₁ d₂ ih₁ ih₂ =>
    intro Γ hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hImp A B Γ₁ Δ₁ d₁ d₂ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih₁ rfl; obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B P u)
      exact ⟨(impL A B _ _ (d₁'.cast rfl (add_cons' A ΞR Δ₁))
        (d₂'.cast (add_cons' B ΞL u) rfl)).cast (add_cons' (A.imp B) ΞL u).symm rfl, by simp; omega⟩
  | impR A B _ Δ₁ d₁ ih =>
    intro Γ hΓ; subst hΓ; obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A P Γ)
    exact ⟨(impR A B _ _ (d₁'.cast (add_cons' A ΞL Γ) (add_cons' B ΞR Δ₁))).cast
      rfl (add_cons' (A.imp B) ΞR Δ₁).symm, by simpa using Nat.succ_le_succ hd₁'⟩
  | boxLR A B _ Δ₁ d₁ =>
    intro Γ hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (hnotBox A).symm hΓ
    exact ⟨(boxLR A B _ _ d₁).cast (add_cons' A.box ΞL u).symm (add_cons' B.box ΞR Δ₁).symm,
      by simp⟩
  | boxR B _ Δ₁ d₁ =>
    intro Γ _; exact ⟨(boxR B _ _ d₁).cast rfl (add_cons' B.box ΞR Δ₁).symm, by simp⟩

private theorem invRight_aux {P : ModalBoxForm V} {ΞL ΞR : Multiset (ModalBoxForm V)}
    (hnotVar : ∀ p : V, P ≠ .var p) (hnotBox : ∀ C : ModalBoxForm V, P ≠ C.box)
    (hAnd : ∀ A B Γ Δ (d₁ : G3MNecDeriv Γ (A ::ₘ Δ)) (d₂ : G3MNecDeriv Γ (B ::ₘ Δ)),
      P = A.and B → ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ max d₁.height d₂.height + 1)
    (hOr : ∀ A B Γ Δ (d : G3MNecDeriv Γ (A ::ₘ B ::ₘ Δ)), P = A.or B →
      ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ d.height + 1)
    (hImp : ∀ A B Γ Δ (d : G3MNecDeriv (A ::ₘ Γ) (B ::ₘ Δ)), P = A.imp B →
      ∃ d' : G3MNecDeriv (ΞL + Γ) (ΞR + Δ), d'.height ≤ d.height + 1)
    {Γ₀ Δ₀ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ₀ Δ₀) :
    ∀ {Δ : Multiset (ModalBoxForm V)}, Δ₀ = P ::ₘ Δ →
      ∃ d' : G3MNecDeriv (ΞL + Γ₀) (ΞR + Δ), d'.height ≤ d.height := by
  induction d with
  | id p Γ₁ _ =>
    intro Δ hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (hnotVar p).symm hΔ
    exact ⟨(id p _ _).cast (add_cons' _ ΞL Γ₁).symm (add_cons' _ ΞR u).symm, by simp⟩
  | botL Γ₁ _ =>
    intro Δ _; exact ⟨(botL _ _).cast (add_cons' .bot ΞL Γ₁).symm rfl, by simp⟩
  | andL A B Γ₁ _ d₁ ih =>
    intro Δ hΔ; obtain ⟨d₁', hd₁'⟩ := ih hΔ
    exact ⟨(andL A B _ _ (d₁'.cast (add_cons2' A B ΞL Γ₁) rfl)).cast
      (add_cons' (A.and B) ΞL Γ₁).symm rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR A B Γ₁ Δ₁ d₁ d₂ ih₁ ih₂ =>
    intro Δ hΔ; rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hAnd A B Γ₁ Δ₁ d₁ d₂ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A P u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B P u)
      exact ⟨(andR A B _ _ (d₁'.cast rfl (add_cons' A ΞR u))
        (d₂'.cast rfl (add_cons' B ΞR u))).cast rfl (add_cons' (A.and B) ΞR u).symm, by simp; omega⟩
  | orL A B Γ₁ _ d₁ d₂ ih₁ ih₂ =>
    intro Δ hΔ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΔ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΔ
    exact ⟨(orL A B _ _ (d₁'.cast (add_cons' A ΞL Γ₁) rfl)
      (d₂'.cast (add_cons' B ΞL Γ₁) rfl)).cast (add_cons' (A.or B) ΞL Γ₁).symm rfl, by simp; omega⟩
  | orR A B Γ₁ Δ₁ d₁ ih =>
    intro Δ hΔ; rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hOr A B Γ₁ Δ₁ d₁ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap A B P u)
      exact ⟨(orR A B _ _ (d₁'.cast rfl (add_cons2' A B ΞR u))).cast
        rfl (add_cons' (A.or B) ΞR u).symm, by simpa using Nat.succ_le_succ hd₁'⟩
  | impL A B Γ₁ _ d₁ d₂ ih₁ ih₂ =>
    intro Δ hΔ; subst hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A P Δ); obtain ⟨d₂', hd₂'⟩ := ih₂ rfl
    exact ⟨(impL A B _ _ (d₁'.cast rfl (add_cons' A ΞR Δ))
      (d₂'.cast (add_cons' B ΞL Γ₁) rfl)).cast (add_cons' (A.imp B) ΞL Γ₁).symm rfl, by simp; omega⟩
  | impR A B Γ₁ Δ₁ d₁ ih =>
    intro Δ hΔ; rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · exact hImp A B Γ₁ Δ₁ d₁ h.symm
    · obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap B P u)
      exact ⟨(impR A B _ _ (d₁'.cast (add_cons' A ΞL Γ₁) (add_cons' B ΞR u))).cast
        rfl (add_cons' (A.imp B) ΞR u).symm, by simpa using Nat.succ_le_succ hd₁'⟩
  | boxLR A B Γ₁ _ d₁ =>
    intro Δ hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (hnotBox B).symm hΔ
    exact ⟨(boxLR A B _ _ d₁).cast (add_cons' A.box ΞL Γ₁).symm (add_cons' B.box ΞR u).symm,
      by simp⟩
  | boxR B _ _ d₁ =>
    intro Δ hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (hnotBox B).symm hΔ
    exact ⟨(boxR B _ _ d₁).cast rfl (add_cons' B.box ΞR u).symm, by simp⟩

private lemma cast_le_maxL {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (d : G3MNecDeriv Γ Δ) (m : ℕ) :
    (d.cast hΓ hΔ).height ≤ max d.height m + 1 :=
  (height_cast hΓ hΔ d).trans_le (Nat.le_succ_of_le (le_max_left _ _))

private lemma cast_le_maxR {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (d : G3MNecDeriv Γ Δ) (m : ℕ) :
    (d.cast hΓ hΔ).height ≤ max m d.height + 1 :=
  (height_cast hΓ hΔ d).trans_le (Nat.le_succ_of_le (le_max_right _ _))

/-- Height-preserving invertibility of $(L_{\wedge_\square})$. -/
theorem invAndL {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (A.and B ::ₘ Γ) Δ) :
    ∃ d' : G3MNecDeriv (A ::ₘ B ::ₘ Γ) Δ, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invLeft_aux (ΞL := {A, B}) (ΞR := 0) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ ⟨⟩) (fun _ _ _ _ d₁ h ↦ by
      cases h; exact ⟨d₁.cast (by simp [Multiset.insert_eq_cons]) (zero_add _).symm, by simp⟩)
    (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (by simp [Multiset.insert_eq_cons]) (zero_add _), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving left invertibility of $(R_{\wedge_\square})$. -/
theorem invAndR_left {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ (A.and B ::ₘ Δ)) : ∃ d' : G3MNecDeriv Γ (A ::ₘ Δ), d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invRight_aux (ΞL := 0) (ΞR := {A}) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
    (fun _ _ _ _ d₁ _ h ↦ by cases h; exact ⟨_, cast_le_maxL (zero_add _).symm (by simp) d₁ _⟩)
    (fun _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (zero_add _) (by simp), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving right invertibility of $(R_{\wedge_\square})$. -/
theorem invAndR_right {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ (A.and B ::ₘ Δ)) : ∃ d' : G3MNecDeriv Γ (B ::ₘ Δ), d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invRight_aux (ΞL := 0) (ΞR := {B}) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
    (fun _ _ _ _ _ d₂ h ↦ by cases h; exact ⟨_, cast_le_maxR (zero_add _).symm (by simp) d₂ _⟩)
    (fun _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (zero_add _) (by simp), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving left invertibility of $(L_{\vee_\square})$. -/
theorem invOrL_left {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (A.or B ::ₘ Γ) Δ) : ∃ d' : G3MNecDeriv (A ::ₘ Γ) Δ, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invLeft_aux (ΞL := {A}) (ΞR := 0) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ ⟨⟩) (fun _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ d₁ _ h ↦ by cases h; exact ⟨_, cast_le_maxL (by simp) (zero_add _).symm d₁ _⟩)
    (fun _ _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (by simp) (zero_add _), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving right invertibility of $(L_{\vee_\square})$. -/
theorem invOrL_right {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (A.or B ::ₘ Γ) Δ) : ∃ d' : G3MNecDeriv (B ::ₘ Γ) Δ, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invLeft_aux (ΞL := {B}) (ΞR := 0) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ ⟨⟩) (fun _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ _ d₂ h ↦ by cases h; exact ⟨_, cast_le_maxR (by simp) (zero_add _).symm d₂ _⟩)
    (fun _ _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (by simp) (zero_add _), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving invertibility of $(R_{\vee_\square})$. -/
theorem invOrR {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ (A.or B ::ₘ Δ)) :
    ∃ d' : G3MNecDeriv Γ (A ::ₘ B ::ₘ Δ), d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invRight_aux (ΞL := 0) (ΞR := {A, B}) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
    (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ d₁ h ↦ by
      cases h; exact ⟨d₁.cast (zero_add _).symm (by simp [Multiset.insert_eq_cons]), by simp⟩)
    (fun _ _ _ _ _ h ↦ by cases h) d rfl
  exact ⟨d'.cast (zero_add _) (by simp [Multiset.insert_eq_cons]), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving left invertibility of $(L_{\supset_\square})$. -/
theorem invImpL_left {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (A.imp B ::ₘ Γ) Δ) : ∃ d' : G3MNecDeriv Γ (A ::ₘ Δ), d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invLeft_aux (ΞL := 0) (ΞR := {A}) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ ⟨⟩) (fun _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ d₁ _ h ↦ by cases h; exact ⟨_, cast_le_maxL (zero_add _).symm (by simp) d₁ _⟩)
    d rfl
  exact ⟨d'.cast (zero_add _) (by simp), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving right invertibility of $(L_{\supset_\square})$. -/
theorem invImpL_right {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (A.imp B ::ₘ Γ) Δ) : ∃ d' : G3MNecDeriv (B ::ₘ Γ) Δ, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invLeft_aux (ΞL := {B}) (ΞR := 0) (by rintro _ ⟨⟩) (by rintro ⟨⟩)
    (by rintro _ ⟨⟩) (fun _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ _ d₂ h ↦ by cases h; exact ⟨_, cast_le_maxR (by simp) (zero_add _).symm d₂ _⟩)
    d rfl
  exact ⟨d'.cast (by simp) (zero_add _), (height_cast _ _ _).trans_le hd'⟩

/-- Height-preserving invertibility of $(R_{\supset_\square})$. -/
theorem invImpR {A B : ModalBoxForm V} {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ (A.imp B ::ₘ Δ)) :
    ∃ d' : G3MNecDeriv (A ::ₘ Γ) (B ::ₘ Δ), d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := invRight_aux (ΞL := {A}) (ΞR := {B}) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩)
    (fun _ _ _ _ _ _ h ↦ by cases h) (fun _ _ _ _ _ h ↦ by cases h)
    (fun _ _ _ _ d₁ h ↦ by cases h; exact ⟨d₁.cast (by simp) (by simp), by simp⟩) d rfl
  exact ⟨d'.cast (by simp) (by simp), (height_cast _ _ _).trans_le hd'⟩

/-! ### Height-Preserving Contraction -/

private theorem contr_aux :
    ∀ (n : ℕ) {Γ₀ Δ₀ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Γ₀ Δ₀), d.height ≤ n →
      (∀ {D : ModalBoxForm V} {Γ : Multiset (ModalBoxForm V)}, Γ₀ = D ::ₘ D ::ₘ Γ →
        ∃ d' : G3MNecDeriv (D ::ₘ Γ) Δ₀, d'.height ≤ d.height) ∧
      (∀ {D : ModalBoxForm V} {Δ : Multiset (ModalBoxForm V)}, Δ₀ = D ::ₘ D ::ₘ Δ →
        ∃ d' : G3MNecDeriv Γ₀ (D ::ₘ Δ), d'.height ≤ d.height) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ₀ Δ₀ d hd
    have ihL : ∀ {Γ' Δ' : Multiset (ModalBoxForm V)} (d' : G3MNecDeriv Γ' Δ'),
        d'.height < n → ∀ {D : ModalBoxForm V} {Γ : Multiset (ModalBoxForm V)},
          Γ' = D ::ₘ D ::ₘ Γ → ∃ d'' : G3MNecDeriv (D ::ₘ Γ) Δ', d''.height ≤ d'.height :=
      fun d' hd' ↦ (ih d'.height hd' d' le_rfl).1
    have ihR : ∀ {Γ' Δ' : Multiset (ModalBoxForm V)} (d' : G3MNecDeriv Γ' Δ'),
        d'.height < n → ∀ {D : ModalBoxForm V} {Δ : Multiset (ModalBoxForm V)},
          Δ' = D ::ₘ D ::ₘ Δ → ∃ d'' : G3MNecDeriv Γ' (D ::ₘ Δ), d''.height ≤ d'.height :=
      fun d' hd' ↦ (ih d'.height hd' d' le_rfl).2
    refine ⟨?_, ?_⟩
    · intro D Γ hΓ
      cases d with
      | id p _ _ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨id p _ _, by simp⟩,
          ⟨(id p _ _).cast (Multiset.cons_swap (.var p) D v) rfl, by simp⟩]
      | botL _ _ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨botL _ _, by simp⟩, ⟨(botL _ _).cast (Multiset.cons_swap .bot D v) rfl, by simp⟩]
      | andL A B _ _ d₁ =>
        simp only [height_andL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast (cons_cons_swap A B (A.and B) Γ) rfl).invAndL
          obtain ⟨d₂, hd₂⟩ := ihL (d₁'.cast (cons_cons_swap A B A (B ::ₘ Γ)) rfl)
            (by simp only [height_cast] at hd₁' ⊢; omega) (D := A) (Γ := B ::ₘ B ::ₘ Γ) rfl
          obtain ⟨d₃, hd₃⟩ := ihL (d₂.cast (cons_cons2_swap A B Γ) rfl)
            (by simp only [height_cast] at hd₁' hd₂ ⊢; omega) (D := B) (Γ := A ::ₘ Γ) rfl
          exact ⟨andL A B Γ _ (d₃.cast (Multiset.cons_swap B A Γ) rfl),
            by simp only [height_andL, height_cast] at hd₁' hd₂ hd₃ ⊢; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihL (d₁.cast (cons2_cons2_swap A B D v) rfl)
            (by simp only [height_cast]; omega) (D := D) (Γ := A ::ₘ B ::ₘ v) rfl
          exact ⟨(andL A B (D ::ₘ v) _ (d₁'.cast (cons_cons_swap A B D v).symm rfl)).cast
            (Multiset.cons_swap (A.and B) D v) rfl,
            by simp only [height_andL, height_cast] at *; omega⟩
      | andR A B _ _ d₁ d₂ =>
        simp only [height_andR] at hd
        obtain ⟨d₁', hd₁'⟩ := ihL d₁ (by omega) hΓ; obtain ⟨d₂', hd₂'⟩ := ihL d₂ (by omega) hΓ
        exact ⟨andR A B (D ::ₘ Γ) _ d₁' d₂', by simp only [height_andR]; omega⟩
      | orL A B _ _ d₁ d₂ =>
        simp only [height_orL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast (Multiset.cons_swap A (A.or B) Γ) rfl).invOrL_left
          obtain ⟨d₂', hd₂'⟩ := (d₂.cast (Multiset.cons_swap B (A.or B) Γ) rfl).invOrL_right
          obtain ⟨d₁'', hd₁''⟩ := ihL d₁' (by simp only [height_cast] at hd₁'; omega) rfl
          obtain ⟨d₂'', hd₂''⟩ := ihL d₂' (by simp only [height_cast] at hd₂'; omega) rfl
          exact ⟨orL A B Γ _ d₁'' d₂'', by simp only [height_orL, height_cast] at *; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihL (d₁.cast (cons_cons2_swap A D v) rfl)
            (by simp only [height_cast]; omega) rfl
          obtain ⟨d₂', hd₂'⟩ := ihL (d₂.cast (cons_cons2_swap B D v) rfl)
            (by simp only [height_cast]; omega) rfl
          exact ⟨(orL A B (D ::ₘ v) _ (d₁'.cast (Multiset.cons_swap D A v) rfl)
            (d₂'.cast (Multiset.cons_swap D B v) rfl)).cast (Multiset.cons_swap (A.or B) D v) rfl,
            by simp only [height_orL, height_cast] at *; omega⟩
      | orR A B _ _ d₁ =>
        simp only [height_orR] at hd; obtain ⟨d₁', hd₁'⟩ := ihL d₁ (by omega) hΓ
        exact ⟨orR A B (D ::ₘ Γ) _ d₁', by simp only [height_orR]; omega⟩
      | impL A B _ _ d₁ d₂ =>
        simp only [height_impL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := d₁.invImpL_left
          obtain ⟨d₂', hd₂'⟩ := (d₂.cast (Multiset.cons_swap B (A.imp B) Γ) rfl).invImpL_right
          have hd₁'n : d₁'.height < n := by omega
          obtain ⟨d₁'', hd₁''⟩ := ihR (d₁'.cast rfl (Multiset.cons_swap A A _))
            (by simp only [height_cast]; exact hd₁'n) rfl
          obtain ⟨d₂'', hd₂''⟩ := ihL d₂' (by simp only [height_cast] at hd₂'; omega) rfl
          exact ⟨impL A B Γ _ d₁'' d₂'', by simp only [height_impL, height_cast] at *; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihL d₁ (by omega) rfl
          obtain ⟨d₂', hd₂'⟩ := ihL (d₂.cast (cons_cons2_swap B D v) rfl)
            (by simp only [height_cast]; omega) rfl
          exact ⟨(impL A B (D ::ₘ v) _ d₁' (d₂'.cast (Multiset.cons_swap D B v) rfl)).cast
            (Multiset.cons_swap (A.imp B) D v) rfl,
            by simp only [height_impL, height_cast] at *; omega⟩
      | impR A B _ _ d₁ =>
        simp only [height_impR] at hd; subst hΓ
        obtain ⟨d₁', hd₁'⟩ := ihL (d₁.cast (cons_cons2_swap A D Γ) rfl)
          (by simp only [height_cast]; omega) (D := D) (Γ := A ::ₘ Γ) rfl
        exact ⟨impR A B (D ::ₘ Γ) _ (d₁'.cast (Multiset.cons_swap D A Γ) rfl),
          by simp only [height_impR, height_cast] at *; omega⟩
      | boxLR A B _ _ d₁ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨boxLR A B _ _ d₁, by simp⟩,
          ⟨(boxLR A B _ _ d₁).cast (Multiset.cons_swap A.box D v) rfl, by simp⟩]
      | boxR B _ _ d₁ => exact ⟨boxR B _ _ d₁, by simp⟩
    · intro D Δ hΔ
      cases d with
      | id p _ _ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨id p _ _, by simp⟩,
          ⟨(id p _ _).cast rfl (Multiset.cons_swap (.var p) D v), by simp⟩]
      | botL _ _ => exact ⟨botL _ (D ::ₘ Δ), by simp⟩
      | andL A B _ _ d₁ =>
        simp only [height_andL] at hd; obtain ⟨d₁', hd₁'⟩ := ihR d₁ (by omega) hΔ
        exact ⟨andL A B _ (D ::ₘ Δ) d₁', by simp only [height_andL]; omega⟩
      | andR A B _ _ d₁ d₂ =>
        simp only [height_andR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast rfl (Multiset.cons_swap A (A.and B) Δ)).invAndR_left
          obtain ⟨d₂', hd₂'⟩ := (d₂.cast rfl (Multiset.cons_swap B (A.and B) Δ)).invAndR_right
          obtain ⟨d₁'', hd₁''⟩ := ihR d₁' (by simp only [height_cast] at hd₁'; omega) rfl
          obtain ⟨d₂'', hd₂''⟩ := ihR d₂' (by simp only [height_cast] at hd₂'; omega) rfl
          exact ⟨andR A B _ Δ d₁'' d₂'', by simp only [height_andR, height_cast] at *; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihR (d₁.cast rfl (cons_cons2_swap A D v))
            (by simp only [height_cast]; omega) rfl
          obtain ⟨d₂', hd₂'⟩ := ihR (d₂.cast rfl (cons_cons2_swap B D v))
            (by simp only [height_cast]; omega) rfl
          exact ⟨(andR A B _ (D ::ₘ v) (d₁'.cast rfl (Multiset.cons_swap D A v))
            (d₂'.cast rfl (Multiset.cons_swap D B v))).cast rfl (Multiset.cons_swap (A.and B) D v),
            by simp only [height_andR, height_cast] at *; omega⟩
      | orL A B _ _ d₁ d₂ =>
        simp only [height_orL] at hd
        obtain ⟨d₁', hd₁'⟩ := ihR d₁ (by omega) hΔ; obtain ⟨d₂', hd₂'⟩ := ihR d₂ (by omega) hΔ
        exact ⟨orL A B _ (D ::ₘ Δ) d₁' d₂', by simp only [height_orL]; omega⟩
      | orR A B _ _ d₁ =>
        simp only [height_orR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast rfl (cons_cons_swap A B (A.or B) Δ)).invOrR
          obtain ⟨d₂, hd₂⟩ := ihR (d₁'.cast rfl (cons_cons_swap A B A (B ::ₘ Δ)))
            (by simp only [height_cast] at hd₁' ⊢; omega) (D := A) (Δ := B ::ₘ B ::ₘ Δ) rfl
          obtain ⟨d₃, hd₃⟩ := ihR (d₂.cast rfl (cons_cons2_swap A B Δ))
            (by simp only [height_cast] at hd₁' hd₂ ⊢; omega) (D := B) (Δ := A ::ₘ Δ) rfl
          exact ⟨orR A B _ Δ (d₃.cast rfl (Multiset.cons_swap B A Δ)),
            by simp only [height_orR, height_cast] at *; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihR (d₁.cast rfl (cons2_cons2_swap A B D v))
            (by simp only [height_cast]; omega) rfl
          exact ⟨(orR A B _ (D ::ₘ v) (d₁'.cast rfl (cons_cons_swap A B D v).symm)).cast
            rfl (Multiset.cons_swap (A.or B) D v),
            by simp only [height_orR, height_cast] at *; omega⟩
      | impL A B _ _ d₁ d₂ =>
        simp only [height_impL] at hd; subst hΔ
        obtain ⟨d₁', hd₁'⟩ := ihR (d₁.cast rfl (cons_cons2_swap A D Δ))
          (by simp only [height_cast]; omega) rfl
        obtain ⟨d₂', hd₂'⟩ := ihR d₂ (by omega) rfl
        exact ⟨impL A B _ (D ::ₘ Δ) (d₁'.cast rfl (Multiset.cons_swap D A Δ)) d₂',
          by simp only [height_impL, height_cast] at *; omega⟩
      | impR A B _ _ d₁ =>
        simp only [height_impR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast rfl (Multiset.cons_swap B (A.imp B) Δ)).invImpR
          have hd₁'n : d₁'.height < n := by simp only [height_cast] at hd₁'; omega
          obtain ⟨d₂, hd₂⟩ := ihL d₁' hd₁'n rfl; obtain ⟨d₃, hd₃⟩ := ihR d₂ (by omega) rfl
          exact ⟨impR A B _ Δ d₃, by simp only [height_impR, height_cast] at *; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := ihR (d₁.cast rfl (cons_cons2_swap B D v))
            (by simp only [height_cast]; omega) rfl
          exact ⟨(impR A B _ (D ::ₘ v) (d₁'.cast rfl (Multiset.cons_swap D B v))).cast
            rfl (Multiset.cons_swap (A.imp B) D v),
            by simp only [height_impR, height_cast] at *; omega⟩
      | boxLR A B _ _ d₁ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨boxLR A B _ _ d₁, by simp⟩,
          ⟨(boxLR A B _ _ d₁).cast rfl (Multiset.cons_swap B.box D v), by simp⟩]
      | boxR B _ _ d₁ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        exacts [⟨boxR B _ _ d₁, by simp⟩,
          ⟨(boxR B _ _ d₁).cast rfl (Multiset.cons_swap B.box D v), by simp⟩]

/-- Height-preserving left contraction: from $D, D, \Gamma \Rightarrow \Delta$ obtain
$D, \Gamma \Rightarrow \Delta$ with at most the same height. -/
theorem contrL (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv (D ::ₘ D ::ₘ Γ) Δ) :
    ∃ d' : G3MNecDeriv (D ::ₘ Γ) Δ, d'.height ≤ d.height := (contr_aux d.height d le_rfl).1 rfl

/-- Height-preserving right contraction: from $\Gamma \Rightarrow \Delta, D, D$ obtain
$\Gamma \Rightarrow \Delta, D$ with at most the same height. -/
theorem contrR (D : ModalBoxForm V) {Γ Δ : Multiset (ModalBoxForm V)}
    (d : G3MNecDeriv Γ (D ::ₘ D ::ₘ Δ)) :
    ∃ d' : G3MNecDeriv Γ (D ::ₘ Δ), d'.height ≤ d.height := (contr_aux d.height d le_rfl).2 rfl

end G3MNecDeriv

/-- Height-preserving left contraction for `G3MNecProvesAt`. -/
theorem G3MNecProvesAt.contrL {V : Type u} (D : ModalBoxForm V) {n : ℕ}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt n (D ::ₘ D ::ₘ Γ) Δ) :
    G3MNecProvesAt n (D ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; ⟨(d.contrL D).choose, (d.contrL D).choose_spec.trans hd⟩

/-- Height-preserving right contraction for `G3MNecProvesAt`. -/
theorem G3MNecProvesAt.contrR {V : Type u} (D : ModalBoxForm V) {n : ℕ}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProvesAt n Γ (D ::ₘ D ::ₘ Δ)) :
    G3MNecProvesAt n Γ (D ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; ⟨(d.contrR D).choose, (d.contrR D).choose_spec.trans hd⟩

/-- Left contraction for `G3MNecProves`. -/
theorem G3MNecProves.contrL {V : Type u} (D : ModalBoxForm V)
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves (D ::ₘ D ::ₘ Γ) Δ) :
    G3MNecProves (D ::ₘ Γ) Δ := h.elim fun d ↦ ⟨(d.contrL D).choose⟩

/-- Right contraction for `G3MNecProves`. -/
theorem G3MNecProves.contrR {V : Type u} (D : ModalBoxForm V)
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ (D ::ₘ D ::ₘ Δ)) :
    G3MNecProves Γ (D ::ₘ Δ) := h.elim fun d ↦ ⟨(d.contrR D).choose⟩

private lemma G3MNecProves.cast {V : Type u} {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (h : G3MNecProves Γ Δ) : G3MNecProves Γ' Δ' :=
  hΓ ▸ hΔ ▸ h

/-- Multiset left contraction for `G3MNecProves`: from $\Xi, \Xi, \Gamma \Rightarrow \Delta$
derive $\Xi, \Gamma \Rightarrow \Delta$. -/
theorem G3MNecProves.contrLMultiset {V : Type u} (Ξ : Multiset (ModalBoxForm V)) :
    ∀ {Γ Δ : Multiset (ModalBoxForm V)},
      G3MNecProves (Ξ + (Ξ + Γ)) Δ → G3MNecProves (Ξ + Γ) Δ := by
  induction Ξ using Multiset.induction with
  | empty => intro Γ Δ h; simpa using h
  | @cons D Ξ ih =>
    intro Γ Δ h
    have h1 : G3MNecProves (D ::ₘ D ::ₘ (Ξ + (Ξ + Γ))) Δ :=
      h.cast (by rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons]) rfl
    exact (ih ((h1.contrL D).cast (by rw [Multiset.add_cons, Multiset.add_cons]) rfl)).cast
      (by rw [Multiset.add_cons, Multiset.cons_add]) rfl

/-- Multiset right contraction for `G3MNecProves`: from $\Gamma \Rightarrow \Xi, \Xi, \Delta$
derive $\Gamma \Rightarrow \Xi, \Delta$. -/
theorem G3MNecProves.contrRMultiset {V : Type u} (Ξ : Multiset (ModalBoxForm V)) :
    ∀ {Γ Δ : Multiset (ModalBoxForm V)},
      G3MNecProves Γ (Ξ + (Ξ + Δ)) → G3MNecProves Γ (Ξ + Δ) := by
  induction Ξ using Multiset.induction with
  | empty => intro Γ Δ h; simpa using h
  | @cons D Ξ ih =>
    intro Γ Δ h
    have h1 : G3MNecProves Γ (D ::ₘ D ::ₘ (Ξ + (Ξ + Δ))) :=
      h.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add, Multiset.add_cons])
    exact (ih ((h1.contrR D).cast rfl (by rw [Multiset.add_cons, Multiset.add_cons]))).cast
      rfl (by rw [Multiset.add_cons, Multiset.cons_add])

/-! ### Cut Admissibility -/

private lemma contrL_right_add {V : Type u} (Γ Ξ Δ : Multiset (ModalBoxForm V))
    (h : G3MNecProves ((Γ + Ξ) + Ξ) Δ) : G3MNecProves (Γ + Ξ) Δ := by
  have h1 : G3MNecProves (Ξ + (Ξ + Γ)) Δ :=
    h.cast (by rw [add_assoc, add_comm Γ (Ξ + Ξ), add_assoc]) rfl
  exact (h1.contrLMultiset Ξ).cast (add_comm Ξ Γ) rfl

private lemma contrR_right_add {V : Type u} (Γ Δ Ξ : Multiset (ModalBoxForm V))
    (h : G3MNecProves Γ ((Δ + Ξ) + Ξ)) : G3MNecProves Γ (Δ + Ξ) := by
  have h1 : G3MNecProves Γ (Ξ + (Ξ + Δ)) :=
    h.cast rfl (by rw [add_assoc, add_comm Δ (Ξ + Ξ), add_assoc])
  exact (h1.contrRMultiset Ξ).cast rfl (add_comm Ξ Δ)

private lemma cons_eq_cons_swap {α : Type u} {a b : α} {s u : Multiset α}
    (h : s = b ::ₘ u) : a ::ₘ s = b ::ₘ (a ::ₘ u) := by
  rw [h, Multiset.cons_swap]

private lemma cons2_eq_cons_swap {α : Type u} {a b c : α} {s u : Multiset α}
    (h : s = c ::ₘ u) : a ::ₘ b ::ₘ s = c ::ₘ (a ::ₘ b ::ₘ u) := by
  rw [h, cons_cons_swap]

private theorem cut_box_left {V : Type u} (B : ModalBoxForm V)
    (Γ₁ Δ₁ : Multiset (ModalBoxForm V))
    (hLR : ∀ C : ModalBoxForm V, G3MNecDeriv (B ::ₘ ∅) (C ::ₘ ∅) →
      G3MNecProves Γ₁ (C.box ::ₘ Δ₁)) :
    ∀ {Γ₀ Δ₂ : Multiset (ModalBoxForm V)}, G3MNecDeriv Γ₀ Δ₂ →
      ∀ {Γ₂ : Multiset (ModalBoxForm V)}, Γ₀ = B.box ::ₘ Γ₂ →
        G3MNecProves (Γ₁ + Γ₂) (Δ₁ + Δ₂) := by
  intro Γ₀ Δ₂ d₂
  induction d₂ with
  | id p Γ' Δ' =>
    intro Γ₂ hΓ
    obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(G3MNecDeriv.id p (Γ₁ + u) (Δ₁ + Δ')).cast
      (add_cons' (.var p) Γ₁ u).symm (add_cons' (.var p) Δ₁ Δ').symm⟩
  | botL Γ' Δ' =>
    intro Γ₂ hΓ
    obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(G3MNecDeriv.botL (Γ₁ + u) (Δ₁ + Δ')).cast (add_cons' .bot Γ₁ u).symm rfl⟩
  | andL C D Γ' Δ' _ ih =>
    intro Γ₂ hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, _⟩ | ⟨u, hu₁, rfl⟩
    · cases h
    · obtain ⟨d⟩ := ih (cons2_eq_cons_swap hu₁)
      exact ⟨(G3MNecDeriv.andL C D (Γ₁ + u) (Δ₁ + Δ')
        (d.cast (add_cons2' C D Γ₁ u) rfl)).cast
        (add_cons' (C.and D) Γ₁ u).symm rfl⟩
  | andR C D Γ' Δ' _ _ ih₁ ih₂ =>
    intro Γ₂ hΓ
    obtain ⟨d₁⟩ := ih₁ hΓ
    obtain ⟨d₂⟩ := ih₂ hΓ
    exact ⟨(G3MNecDeriv.andR C D (Γ₁ + Γ₂) (Δ₁ + Δ')
      (d₁.cast rfl (add_cons' C Δ₁ Δ'))
      (d₂.cast rfl (add_cons' D Δ₁ Δ'))).cast
      rfl (add_cons' (C.and D) Δ₁ Δ').symm⟩
  | orL C D Γ' Δ' _ _ ih₁ ih₂ =>
    intro Γ₂ hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, _⟩ | ⟨u, hu₁, rfl⟩
    · cases h
    · obtain ⟨d₁⟩ := ih₁ (cons_eq_cons_swap hu₁)
      obtain ⟨d₂⟩ := ih₂ (cons_eq_cons_swap hu₁)
      exact ⟨(G3MNecDeriv.orL C D (Γ₁ + u) (Δ₁ + Δ')
        (d₁.cast (add_cons' C Γ₁ u) rfl)
        (d₂.cast (add_cons' D Γ₁ u) rfl)).cast
        (add_cons' (C.or D) Γ₁ u).symm rfl⟩
  | orR C D Γ' Δ' _ ih =>
    intro Γ₂ hΓ
    obtain ⟨d⟩ := ih hΓ
    exact ⟨(G3MNecDeriv.orR C D (Γ₁ + Γ₂) (Δ₁ + Δ')
      (d.cast rfl (add_cons2' C D Δ₁ Δ'))).cast
      rfl (add_cons' (C.or D) Δ₁ Δ').symm⟩
  | impL C D Γ' Δ' _ _ ih₁ ih₂ =>
    intro Γ₂ hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, _⟩ | ⟨u, hu₁, rfl⟩
    · cases h
    · obtain ⟨d₁⟩ := ih₁ hu₁
      obtain ⟨d₂⟩ := ih₂ (cons_eq_cons_swap hu₁)
      exact ⟨(G3MNecDeriv.impL C D (Γ₁ + u) (Δ₁ + Δ')
        (d₁.cast rfl (add_cons' C Δ₁ Δ'))
        (d₂.cast (add_cons' D Γ₁ u) rfl)).cast
        (add_cons' (C.imp D) Γ₁ u).symm rfl⟩
  | impR C D Γ' Δ' _ ih =>
    intro Γ₂ hΓ
    obtain ⟨d⟩ := ih (cons_eq_cons_swap hΓ)
    exact ⟨(G3MNecDeriv.impR C D (Γ₁ + Γ₂) (Δ₁ + Δ')
      (d.cast (add_cons' C Γ₁ Γ₂) (add_cons' D Δ₁ Δ'))).cast
      rfl (add_cons' (C.imp D) Δ₁ Δ').symm⟩
  | boxLR A C Γ' Δ' d' _ =>
    intro Γ₂ hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, _, rfl⟩
    · obtain rfl := ModalBoxForm.box.inj h
      have h1 := ((hLR C d').weakenLMultiset Γ').weakenRMultiset Δ'
      exact h1.cast (add_comm Γ' Γ₁)
        (by rw [add_cons' C.box Δ' Δ₁, add_comm Δ' Δ₁, ← add_cons' C.box Δ₁ Δ'])
    · exact ⟨(G3MNecDeriv.boxLR A C (Γ₁ + u) (Δ₁ + Δ') d').cast
        (add_cons' A.box Γ₁ u).symm (add_cons' C.box Δ₁ Δ').symm⟩
  | boxR C Γ' Δ' d' _ =>
    intro Γ₂ _
    exact ⟨(G3MNecDeriv.boxR C (Γ₁ + Γ₂) (Δ₁ + Δ') d').cast rfl (add_cons' C.box Δ₁ Δ').symm⟩

private theorem cut_aux {V : Type u} :
    ∀ (w : ℕ) (n : ℕ) {M : ModalBoxForm V} {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (ModalBoxForm V)},
      M.weight ≤ w → ∀ {Γ₁₀ Δ₁₀ : Multiset (ModalBoxForm V)}
      (d₁ : G3MNecDeriv Γ₁₀ Δ₁₀), Γ₁₀ = Γ₁ → Δ₁₀ = M ::ₘ Δ₁ →
      ∀ (d₂ : G3MNecDeriv (M ::ₘ Γ₂) Δ₂), d₁.height + d₂.height ≤ n →
        G3MNecProves (Γ₁ + Γ₂) (Δ₁ + Δ₂) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ihw =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro M Γ₁ Δ₁ Γ₂ Δ₂ hMw Γ₁₀ Δ₁₀ d₁ hΓ hΔ d₂ hd
      cases d₁ with
      | id p Γ' Δ' =>
        obtain rfl := hΓ
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · exact ⟨((d₂.weakenLMultiset Γ').cast
            ((add_cons' (.var p) Γ' Γ₂).trans (Multiset.cons_add (.var p) Γ' Γ₂).symm)
            rfl).weakenRMultiset Δ'⟩
        · exact ⟨(G3MNecDeriv.id p (Γ' + Γ₂) (u + Δ₂)).cast
            (Multiset.cons_add (.var p) Γ' Γ₂).symm
            (Multiset.cons_add (.var p) u Δ₂).symm⟩
      | botL Γ' Δ' =>
        obtain rfl := hΓ; obtain rfl := hΔ
        exact ⟨(G3MNecDeriv.botL (Γ' + Γ₂) (Δ₁ + Δ₂)).cast
          (Multiset.cons_add .bot Γ' Γ₂).symm rfl⟩
      | andL A B Γ' Δ' d₁a =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_andL] at hd
        obtain ⟨d⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl hΔ d₂ le_rfl
        exact ⟨(G3MNecDeriv.andL A B (Γ' + Γ₂) (Δ₁ + Δ₂)
          (d.cast (by rw [← Multiset.cons_add, ← Multiset.cons_add]) rfl)).cast
          (Multiset.cons_add (A.and B) Γ' Γ₂).symm rfl⟩
      | andR A B Γ' Δ' d₁a d₁b =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_andR] at hd
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · obtain ⟨d₂', _⟩ := d₂.invAndL
          have hBw : B.weight < w := by rw [ModalBoxForm.weight_and] at hMw; omega
          have hAw : A.weight < w := by rw [ModalBoxForm.weight_and] at hMw; omega
          obtain ⟨db⟩ := ihw B.weight hBw (d₁b.height + _) le_rfl d₁b rfl rfl
            (d₂'.cast (Multiset.cons_swap A B Γ₂) rfl) le_rfl
          obtain ⟨dab⟩ := ihw A.weight hAw _ le_rfl d₁a rfl rfl
            (db.cast (add_cons' A Γ₁₀ Γ₂) rfl) le_rfl
          have h1 : G3MNecProves (Γ₁₀ + (Γ₁₀ + Γ₂)) (Δ' + (Δ' + Δ₂)) := ⟨dab⟩
          exact (h1.contrLMultiset Γ₁₀).contrRMultiset Δ'
        · obtain ⟨da⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl
            (Multiset.cons_swap A M u) d₂ le_rfl
          obtain ⟨db⟩ := ihn (d₁b.height + d₂.height) (by omega) hMw d₁b rfl
            (Multiset.cons_swap B M u) d₂ le_rfl
          exact ⟨(G3MNecDeriv.andR A B (Γ₁₀ + Γ₂) (u + Δ₂)
            (da.cast rfl (Multiset.cons_add A u Δ₂))
            (db.cast rfl (Multiset.cons_add B u Δ₂))).cast
            rfl (Multiset.cons_add (A.and B) u Δ₂).symm⟩
      | orL A B Γ' Δ' d₁a d₁b =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_orL] at hd
        obtain ⟨da⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl hΔ d₂ le_rfl
        obtain ⟨db⟩ := ihn (d₁b.height + d₂.height) (by omega) hMw d₁b rfl hΔ d₂ le_rfl
        exact ⟨(G3MNecDeriv.orL A B (Γ' + Γ₂) (Δ₁ + Δ₂)
          (da.cast (Multiset.cons_add A Γ' Γ₂) rfl)
          (db.cast (Multiset.cons_add B Γ' Γ₂) rfl)).cast
          (Multiset.cons_add (A.or B) Γ' Γ₂).symm rfl⟩
      | orR A B Γ' Δ' d₁a =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_orR] at hd
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · obtain ⟨d₂a, _⟩ := d₂.invOrL_left
          obtain ⟨d₂b, _⟩ := d₂.invOrL_right
          have hBw : B.weight < w := by rw [ModalBoxForm.weight_or] at hMw; omega
          have hAw : A.weight < w := by rw [ModalBoxForm.weight_or] at hMw; omega
          obtain ⟨db⟩ := ihw B.weight hBw (d₁a.height + d₂b.height) le_rfl d₁a rfl
            (Multiset.cons_swap A B Δ') d₂b le_rfl
          obtain ⟨dab⟩ := ihw A.weight hAw _ le_rfl
            (db.cast rfl (Multiset.cons_add A Δ' Δ₂)) rfl rfl d₂a le_rfl
          have h1 : G3MNecProves ((Γ₁₀ + Γ₂) + Γ₂) ((Δ' + Δ₂) + Δ₂) := ⟨dab⟩
          exact contrR_right_add (Γ₁₀ + Γ₂) Δ' Δ₂ (contrL_right_add Γ₁₀ Γ₂ _ h1)
        · obtain ⟨da⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl
            (cons_cons_swap A B M u) d₂ le_rfl
          exact ⟨(G3MNecDeriv.orR A B (Γ₁₀ + Γ₂) (u + Δ₂)
            (da.cast rfl (by rw [Multiset.cons_add, Multiset.cons_add]))).cast
            rfl (Multiset.cons_add (A.or B) u Δ₂).symm⟩
      | impL A B Γ' Δ' d₁a d₁b =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_impL] at hd
        obtain ⟨da⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl
          (cons_eq_cons_swap hΔ) d₂ le_rfl
        obtain ⟨db⟩ := ihn (d₁b.height + d₂.height) (by omega) hMw d₁b rfl hΔ d₂ le_rfl
        exact ⟨(G3MNecDeriv.impL A B (Γ' + Γ₂) (Δ₁ + Δ₂)
          (da.cast rfl (Multiset.cons_add A Δ₁ Δ₂))
          (db.cast (Multiset.cons_add B Γ' Γ₂) rfl)).cast
          (Multiset.cons_add (A.imp B) Γ' Γ₂).symm rfl⟩
      | impR A B Γ' Δ' d₁a =>
        obtain rfl := hΓ
        simp only [G3MNecDeriv.height_impR] at hd
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · obtain ⟨d₂a, _⟩ := d₂.invImpL_left
          obtain ⟨d₂b, _⟩ := d₂.invImpL_right
          have hAw : A.weight < w := by rw [ModalBoxForm.weight_imp] at hMw; omega
          have hBw : B.weight < w := by rw [ModalBoxForm.weight_imp] at hMw; omega
          obtain ⟨da⟩ := ihw A.weight hAw (d₂a.height + d₁a.height) le_rfl d₂a rfl rfl
            d₁a le_rfl
          obtain ⟨dab⟩ := ihw B.weight hBw _ le_rfl
            (da.cast rfl (add_cons' B Δ₂ Δ')) rfl rfl d₂b le_rfl
          have h1 : G3MNecProves ((Γ₁₀ + Γ₂) + Γ₂) ((Δ' + Δ₂) + Δ₂) :=
            ⟨dab.cast (by rw [Multiset.add_comm Γ₂ Γ₁₀]) (by rw [Multiset.add_comm Δ₂ Δ'])⟩
          exact contrR_right_add (Γ₁₀ + Γ₂) Δ' Δ₂ (contrL_right_add Γ₁₀ Γ₂ _ h1)
        · obtain ⟨da⟩ := ihn (d₁a.height + d₂.height) (by omega) hMw d₁a rfl
            (Multiset.cons_swap B M u) d₂ le_rfl
          exact ⟨(G3MNecDeriv.impR A B (Γ₁₀ + Γ₂) (u + Δ₂)
            (da.cast (Multiset.cons_add A Γ₁₀ Γ₂) (Multiset.cons_add B u Δ₂))).cast
            rfl (Multiset.cons_add (A.imp B) u Δ₂).symm⟩
      | boxLR A B Γ' Δ' d₁a =>
        obtain rfl := hΓ
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · have hBw : B.weight < w := by rw [ModalBoxForm.weight_box] at hMw; omega
          refine cut_box_left B (A.box ::ₘ Γ') Δ' (fun C d' ↦ ?_) d₂ rfl
          obtain ⟨d'⟩ := (ihw B.weight hBw (d₁a.height + d'.height) le_rfl
            d₁a rfl rfl d' le_rfl).cast (add_zero (A ::ₘ ∅)) (zero_add (C ::ₘ ∅))
          exact ⟨G3MNecDeriv.boxLR A C Γ' Δ' d'⟩
        · exact ⟨(G3MNecDeriv.boxLR A B (Γ' + Γ₂) (u + Δ₂) d₁a).cast
            (Multiset.cons_add A.box Γ' Γ₂).symm (Multiset.cons_add B.box u Δ₂).symm⟩
      | boxR B Ξ Δ' d₁a =>
        obtain rfl := hΓ
        rcases cons_eq_cons_cases hΔ with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩
        · have hBw : B.weight < w := by rw [ModalBoxForm.weight_box] at hMw; omega
          refine cut_box_left B Γ₁₀ Δ' (fun C d' ↦ ?_) d₂ rfl
          obtain ⟨d'⟩ := (ihw B.weight hBw (d₁a.height + d'.height) le_rfl
            d₁a rfl rfl d' le_rfl).cast (zero_add _) (zero_add _)
          exact ⟨G3MNecDeriv.boxR C Γ₁₀ Δ' d'⟩
        · exact ⟨(G3MNecDeriv.boxR B (Γ₁₀ + Γ₂) (u + Δ₂) d₁a).cast
            rfl (Multiset.cons_add B.box u Δ₂).symm⟩

/-- Admissibility of the cut rule for `G3MNecProves`: from
$\Gamma_1 \Rightarrow \Delta_1, M$ and $M, \Gamma_2 \Rightarrow \Delta_2$ derive
$\Gamma_1, \Gamma_2 \Rightarrow \Delta_1, \Delta_2$. -/
theorem G3MNecProves.cut {V : Type u} (M : ModalBoxForm V)
    {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (ModalBoxForm V)}
    (h₁ : G3MNecProves Γ₁ (M ::ₘ Δ₁)) (h₂ : G3MNecProves (M ::ₘ Γ₂) Δ₂) :
    G3MNecProves (Γ₁ + Γ₂) (Δ₁ + Δ₂) :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂
  cut_aux M.weight (d₁.height + d₂.height) le_rfl d₁ rfl rfl d₂ le_rfl

/-- Cut-tree admissibility for `G3MNecDeriv`: from derivations of $\Gamma_1 \Rightarrow \Delta_1, M$
and $M, \Gamma_2 \Rightarrow \Delta_2$ obtain a cut-free derivation of
$\Gamma_1, \Gamma_2 \Rightarrow \Delta_1, \Delta_2$. -/
noncomputable def G3MNecDeriv.cut {V : Type u} (M : ModalBoxForm V)
    {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (ModalBoxForm V)}
    (d₁ : G3MNecDeriv Γ₁ (M ::ₘ Δ₁)) (d₂ : G3MNecDeriv (M ::ₘ Γ₂) Δ₂) :
    G3MNecDeriv (Γ₁ + Γ₂) (Δ₁ + Δ₂) :=
  Classical.choice (G3MNecProves.cut M ⟨d₁⟩ ⟨d₂⟩)

/-- Single-formula cut admissibility for `G3MNecProves`: from $\Gamma \Rightarrow \Delta, M$
and $M, \Gamma \Rightarrow \Delta$ derive $\Gamma \Rightarrow \Delta$. -/
theorem G3MNecProves.cut_singleton {V : Type u} (M : ModalBoxForm V)
    {Γ Δ : Multiset (ModalBoxForm V)}
    (h₁ : G3MNecProves Γ (M ::ₘ Δ)) (h₂ : G3MNecProves (M ::ₘ Γ) Δ) :
    G3MNecProves Γ Δ := by
  have h1 : G3MNecProves (Γ + (Γ + 0)) (Δ + (Δ + 0)) :=
    (G3MNecProves.cut M h₁ h₂).cast (by simp only [add_zero]) (by simp only [add_zero])
  exact ((h1.contrLMultiset Γ).contrRMultiset Δ).cast (add_zero Γ) (add_zero Δ)

/-! ### Singleton Box Inversion -/

private lemma eq_nil_of_map_box_eq_singleton {V : Type u}
    {l : List (ModalBoxForm V)} {X : ModalBoxForm V} {u : Multiset (ModalBoxForm V)}
    (hnotBox : ∀ C : ModalBoxForm V, X ≠ C.box)
    (h : ((l.map ModalBoxForm.box : List (ModalBoxForm V)) : Multiset (ModalBoxForm V)) =
      X ::ₘ u) : False := by
  have hmem : X ∈ (l.map ModalBoxForm.box : List (ModalBoxForm V)) := by
    rw [← Multiset.mem_coe, h]; exact Multiset.mem_cons_self X u
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hmem
  exact hnotBox C rfl

/-- Box-list inversion lemma for $\mathsf{G3M_{Nec}}$: if
$\square A_1, \dots, \square A_k \Rightarrow \square B$ is derivable in $\mathsf{G3M_{Nec}}$, then
either $\Rightarrow B$ is derivable or $A_i \Rightarrow B$ is derivable for some $i$. -/
theorem g3mNecProves_of_g3mNecProves_boxList_singleton {V : Type u}
    {l : List (ModalBoxForm V)} {B : ModalBoxForm V}
    (h : G3MNecProves
      ((l.map ModalBoxForm.box : List (ModalBoxForm V)) : Multiset (ModalBoxForm V))
      (B.box ::ₘ ∅)) :
    G3MNecProves ∅ (B ::ₘ ∅) ∨ ∃ A ∈ l, G3MNecProves (A ::ₘ ∅) (B ::ₘ ∅) := by
  obtain ⟨d⟩ := h
  generalize hΓ : ((l.map ModalBoxForm.box : List (ModalBoxForm V)) : Multiset (ModalBoxForm V)) = Γ
  generalize hΔ : (B.box ::ₘ ∅ : Multiset (ModalBoxForm V)) = Δ
  rw [hΓ, hΔ] at d
  cases d with
  | id p _ _ => exact False.elim (eq_nil_of_map_box_eq_singleton (by rintro _ ⟨⟩) hΓ)
  | botL _ _ => exact False.elim (eq_nil_of_map_box_eq_singleton (by rintro _ ⟨⟩) hΓ)
  | andL C D _ _ _ => exact False.elim (eq_nil_of_map_box_eq_singleton (by rintro _ ⟨⟩) hΓ)
  | orL C D _ _ _ _ => exact False.elim (eq_nil_of_map_box_eq_singleton (by rintro _ ⟨⟩) hΓ)
  | impL C D _ _ _ _ => exact False.elim (eq_nil_of_map_box_eq_singleton (by rintro _ ⟨⟩) hΓ)
  | andR C D _ _ _ _ =>
    rcases cons_eq_cons_cases hΔ with ⟨hc, _⟩ | ⟨u, hu, _⟩
    · cases hc
    · exact False.elim (Multiset.cons_ne_zero hu.symm)
  | orR C D _ _ _ =>
    rcases cons_eq_cons_cases hΔ with ⟨hc, _⟩ | ⟨u, hu, _⟩
    · cases hc
    · exact False.elim (Multiset.cons_ne_zero hu.symm)
  | impR C D _ _ _ =>
    rcases cons_eq_cons_cases hΔ with ⟨hc, _⟩ | ⟨u, hu, _⟩
    · cases hc
    · exact False.elim (Multiset.cons_ne_zero hu.symm)
  | boxLR A C Γ' Δ' d' =>
    rcases cons_eq_cons_cases hΔ with ⟨hc, _⟩ | ⟨u, hu, _⟩
    · obtain rfl : C = B := ModalBoxForm.box.inj hc.symm
      have hmem : A.box ∈ (l.map ModalBoxForm.box : List (ModalBoxForm V)) := by
        rw [← Multiset.mem_coe, hΓ]; exact Multiset.mem_cons_self A.box Γ'
      obtain ⟨A', hA', hAA'⟩ := List.mem_map.mp hmem
      obtain rfl : A = A' := ModalBoxForm.box.inj hAA'.symm
      exact Or.inr ⟨A, hA', ⟨d'⟩⟩
    · exact False.elim (Multiset.cons_ne_zero hu.symm)
  | boxR C Γ' Δ' d' =>
    rcases cons_eq_cons_cases hΔ with ⟨hc, _⟩ | ⟨u, hu, _⟩
    · obtain rfl : C = B := ModalBoxForm.box.inj hc.symm
      exact Or.inl ⟨d'⟩
    · exact False.elim (Multiset.cons_ne_zero hu.symm)

/-- Empty-antecedent singleton box inversion for $\mathsf{G3M_{Nec}}$:
if $\vdash \Rightarrow \square B$, then $\vdash \Rightarrow B$. -/
theorem g3mNecProves_of_g3mNecProves_singleton_box {V : Type u} {B : ModalBoxForm V}
    (h : G3MNecProves ∅ (B.box ::ₘ ∅)) : G3MNecProves ∅ (B ::ₘ ∅) := by
  have h1 := g3mNecProves_of_g3mNecProves_boxList_singleton (l := [])
    (h.cast (by simp) rfl)
  rcases h1 with h0 | ⟨_, hmem, _⟩
  · exact h0
  · exact False.elim (List.not_mem_nil hmem)

/-- Box-to-box inversion for $\mathsf{G3M_{Nec}}$:
if $\vdash \square A \Rightarrow \square B$, then $\vdash A \Rightarrow B$. -/
theorem g3mNecProves_of_g3mNecProves_box_box {V : Type u} {A B : ModalBoxForm V}
    (h : G3MNecProves (A.box ::ₘ ∅) (B.box ::ₘ ∅)) :
    G3MNecProves (A ::ₘ ∅) (B ::ₘ ∅) := by
  have h1 := g3mNecProves_of_g3mNecProves_boxList_singleton (l := [A])
    (h.cast (by simp) rfl)
  rcases h1 with h0 | ⟨A', hmem, hA'⟩
  · exact h0.weakenL A
  · obtain rfl := List.mem_singleton.mp hmem
    exact hA'

/-! ### Counterexample for the Printed Two-Premise $(R_{\lor_\square})$ Rule -/

/-- Variant of $\mathsf{G3M_{Nec}}$ in which the right disjunction rule $(R_{\lor_\square})$ has
the two premises $\Gamma \Rightarrow \Delta, A$ and $\Gamma \Rightarrow \Delta, B$ instead of the
single premise $\Gamma \Rightarrow \Delta, A, B$. -/
inductive G3MNecDerivPrinted {V : Type u} :
    Multiset (ModalBoxForm V) → Multiset (ModalBoxForm V) → Type u
  /-- Identity axiom $p, \Gamma \Rightarrow \Delta, p$ for atomic variable $p$. -/
  | id (p : V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (.var p ::ₘ Γ) (.var p ::ₘ Δ)
  /-- Left falsum axiom $\bot, \Gamma \Rightarrow \Delta$. -/
  | botL (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (.bot ::ₘ Γ) Δ
  /-- Left conjunction rule $(L_{\wedge_\square})$. -/
  | andL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (A ::ₘ B ::ₘ Γ) Δ → G3MNecDerivPrinted (A.and B ::ₘ Γ) Δ
  /-- Right conjunction rule $(R_{\wedge_\square})$. -/
  | andR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted Γ (A ::ₘ Δ) → G3MNecDerivPrinted Γ (B ::ₘ Δ) →
      G3MNecDerivPrinted Γ (A.and B ::ₘ Δ)
  /-- Left disjunction rule $(L_{\vee_\square})$. -/
  | orL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (A ::ₘ Γ) Δ → G3MNecDerivPrinted (B ::ₘ Γ) Δ →
      G3MNecDerivPrinted (A.or B ::ₘ Γ) Δ
  /-- Printed two-premise right disjunction rule $(R_{\vee_\square})$ from
  $\Gamma \Rightarrow \Delta, A$ and $\Gamma \Rightarrow \Delta, B$ to
  $\Gamma \Rightarrow \Delta, A \vee B$. -/
  | orR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted Γ (A ::ₘ Δ) → G3MNecDerivPrinted Γ (B ::ₘ Δ) →
      G3MNecDerivPrinted Γ (A.or B ::ₘ Δ)
  /-- Left implication rule $(L_{\supset_\square})$. -/
  | impL (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted Γ (A ::ₘ Δ) → G3MNecDerivPrinted (B ::ₘ Γ) Δ →
      G3MNecDerivPrinted (A.imp B ::ₘ Γ) Δ
  /-- Right implication rule $(R_{\supset_\square})$. -/
  | impR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (A ::ₘ Γ) (B ::ₘ Δ) → G3MNecDerivPrinted Γ (A.imp B ::ₘ Δ)
  /-- Modal monotonicity rule $(LR_{M_\square})$. -/
  | boxLR (A B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted (A ::ₘ ∅) (B ::ₘ ∅) →
      G3MNecDerivPrinted (A.box ::ₘ Γ) (B.box ::ₘ Δ)
  /-- Modal necessitation rule $(R_{N_\square})$. -/
  | boxR (B : ModalBoxForm V) (Γ Δ : Multiset (ModalBoxForm V)) :
      G3MNecDerivPrinted ∅ (B ::ₘ ∅) → G3MNecDerivPrinted Γ (B.box ::ₘ Δ)

private lemma singleton_eq_cons_iff_printed {α : Type u} {x y : α} {s : Multiset α} :
    (x ::ₘ ∅ : Multiset α) = y ::ₘ s ↔ x = y ∧ s = ∅ := by
  rw [Multiset.cons_eq_cons]
  simp [eq_comm]

private lemma not_g3mNecDerivPrinted_var_var {V : Type u} {p q : V} (hne : p ≠ q) :
    ¬ Nonempty (G3MNecDerivPrinted (.var p ::ₘ ∅) (.var q ::ₘ ∅)) := by
  suffices ∀ {Γ Δ : Multiset (ModalBoxForm V)}, G3MNecDerivPrinted Γ Δ →
      (.var p ::ₘ ∅ : Multiset (ModalBoxForm V)) = Γ →
      (.var q ::ₘ ∅ : Multiset (ModalBoxForm V)) = Δ → False from
    fun ⟨d⟩ ↦ this d rfl rfl
  intro Γ Δ d hΓ hΔ
  cases d with
  | id r _ _ =>
    obtain rfl := ModalBoxForm.var.inj (singleton_eq_cons_iff_printed.mp hΓ).1
    obtain rfl := ModalBoxForm.var.inj (singleton_eq_cons_iff_printed.mp hΔ).1
    exact hne rfl
  | botL _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ | boxLR _ _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΓ).1
  | andR _ _ _ _ _ _ | orR _ _ _ _ _ _ | impR _ _ _ _ _ | boxR _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΔ).1

private lemma not_g3mNecDerivPrinted_var_or {V : Type u} {p q : V} (hne : p ≠ q) :
    ¬ Nonempty (G3MNecDerivPrinted (.var p ::ₘ ∅) (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅)) := by
  suffices ∀ {Γ Δ : Multiset (ModalBoxForm V)}, G3MNecDerivPrinted Γ Δ →
      (.var p ::ₘ ∅ : Multiset (ModalBoxForm V)) = Γ →
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅ : Multiset (ModalBoxForm V)) = Δ → False from
    fun ⟨d⟩ ↦ this d rfl rfl
  intro Γ Δ d hΓ hΔ
  cases d with
  | orR A B Γ' Δ' _ d₂ =>
    obtain ⟨hEq, rfl⟩ := singleton_eq_cons_iff_printed.mp hΔ
    obtain ⟨rfl, rfl⟩ := ModalBoxForm.or.inj hEq
    subst hΓ
    exact not_g3mNecDerivPrinted_var_var hne ⟨d₂⟩
  | botL _ _ | andL _ _ _ _ _ | orL _ _ _ _ _ _ | impL _ _ _ _ _ _ | boxLR _ _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΓ).1
  | id _ _ _ | andR _ _ _ _ _ _ | impR _ _ _ _ _ | boxR _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΔ).1

private lemma not_g3mNecDerivPrinted_or_var {V : Type u} {p q : V} (hne : p ≠ q) :
    ¬ Nonempty (G3MNecDerivPrinted (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅) (.var p ::ₘ ∅)) := by
  suffices ∀ {Γ Δ : Multiset (ModalBoxForm V)}, G3MNecDerivPrinted Γ Δ →
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅ : Multiset (ModalBoxForm V)) = Γ →
      (.var p ::ₘ ∅ : Multiset (ModalBoxForm V)) = Δ → False from
    fun ⟨d⟩ ↦ this d rfl rfl
  intro Γ Δ d hΓ hΔ
  cases d with
  | orL A B Γ' Δ' _ d₂ =>
    obtain ⟨hEq, rfl⟩ := singleton_eq_cons_iff_printed.mp hΓ
    obtain ⟨rfl, rfl⟩ := ModalBoxForm.or.inj hEq
    subst hΔ
    exact not_g3mNecDerivPrinted_var_var hne.symm ⟨d₂⟩
  | id _ _ _ | botL _ _ | andL _ _ _ _ _ | impL _ _ _ _ _ _ | boxLR _ _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΓ).1
  | andR _ _ _ _ _ _ | orR _ _ _ _ _ _ | impR _ _ _ _ _ | boxR _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΔ).1

/-- Under the literally printed two-premise $(R_{\lor_\square})$ rule (`G3MNecDerivPrinted`), the
identity sequent $p \lor q \Rightarrow p \lor q$ is underivable for any distinct atomic variables
$p \neq q$. -/
theorem not_nonempty_g3mNecDerivPrinted_or_id {V : Type u} {p q : V} (hne : p ≠ q) :
    ¬ Nonempty (G3MNecDerivPrinted
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅)
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅)) := by
  suffices ∀ {Γ Δ : Multiset (ModalBoxForm V)}, G3MNecDerivPrinted Γ Δ →
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅ : Multiset (ModalBoxForm V)) = Γ →
      (((ModalBoxForm.var p).or (.var q)) ::ₘ ∅ : Multiset (ModalBoxForm V)) = Δ → False from
    fun ⟨d⟩ ↦ this d rfl rfl
  intro Γ Δ d hΓ hΔ
  cases d with
  | orL A B Γ' Δ' d₁ _ =>
    obtain ⟨hEq, rfl⟩ := singleton_eq_cons_iff_printed.mp hΓ
    obtain ⟨rfl, rfl⟩ := ModalBoxForm.or.inj hEq
    subst hΔ
    exact not_g3mNecDerivPrinted_var_or hne ⟨d₁⟩
  | orR A B Γ' Δ' d₁ _ =>
    obtain ⟨hEq, rfl⟩ := singleton_eq_cons_iff_printed.mp hΔ
    obtain ⟨rfl, rfl⟩ := ModalBoxForm.or.inj hEq
    subst hΓ
    exact not_g3mNecDerivPrinted_or_var hne ⟨d₁⟩
  | id _ _ _ | botL _ _ | andL _ _ _ _ _ | impL _ _ _ _ _ _ | boxLR _ _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΓ).1
  | andR _ _ _ _ _ _ | impR _ _ _ _ _ | boxR _ _ _ _ =>
    cases (singleton_eq_cons_iff_printed.mp hΔ).1

/-- Concrete countable-variable specialization: over $\mathbb{N}$, the identity sequent
$p_0 \lor p_1 \Rightarrow p_0 \lor p_1$ is underivable in `G3MNecDerivPrinted`. -/
theorem not_nonempty_g3mNecDerivPrinted_or_id_nat :
    ¬ Nonempty (G3MNecDerivPrinted
      (((ModalBoxForm.var (0 : ℕ)).or (.var 1)) ::ₘ ∅)
      (((ModalBoxForm.var (0 : ℕ)).or (.var 1)) ::ₘ ∅)) :=
  not_nonempty_g3mNecDerivPrinted_or_id (by decide)

end Papers.arxiv_2501_02322
