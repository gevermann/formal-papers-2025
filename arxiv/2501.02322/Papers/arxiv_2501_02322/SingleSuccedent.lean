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

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2501_02322.CutAndEquivalence

/-!
# Single-Succedent Sequent Calculus $\mathsf{GWF^s_{N_2}}$ and Disjunction Property

This module formalizes the single-succedent Gentzen-style sequent calculus
$\mathsf{GWF^s_{N_2}}$ for $\mathsf{WF_{N_2}}$, its structural admissibility results
(generalized identity, height-preserving left weakening, height-preserving rule invertibility,
height-preserving left contraction, and cut admissibility), the disjunction property for
$\mathsf{GWF^s_{N_2}}$, the translation between $\mathsf{GWF^s_{N_2}}$ and $\mathsf{GWF_{N_2}}$,
and the disjunction property for the Hilbert system $\mathsf{WF_{N_2}}$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_02322.GWFsDeriv`, `Papers.arxiv_2501_02322.GWFsDeriv.height`,
  `Papers.arxiv_2501_02322.GWFsProvesAt`, `Papers.arxiv_2501_02322.GWFsProves`: proof trees,
  proof-tree height, bounded-height derivability, and derivability in $\mathsf{GWF^s_{N_2}}$.
- `Papers.arxiv_2501_02322.GWFsDeriv.idGeneral`,
  `Papers.arxiv_2501_02322.gwfsProves_idGeneral`: generalized identity $X, \Gamma \Rightarrow X$.
- `Papers.arxiv_2501_02322.GWFsDeriv.weakenL`,
  `Papers.arxiv_2501_02322.GWFsDeriv.weakenLMultiset`: height-preserving left weakening.
- `Papers.arxiv_2501_02322.GWFsDeriv.invAndL`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invAndR_left`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invAndR_right`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invOrL_left`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invOrL_right`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invMatImpR`,
  `Papers.arxiv_2501_02322.GWFsDeriv.invMatImpL_right`: height-preserving rule invertibility.
- `Papers.arxiv_2501_02322.GWFsDeriv.contrL`,
  `Papers.arxiv_2501_02322.GWFsDeriv.contrLMultiset`: height-preserving left contraction.
- `Papers.arxiv_2501_02322.GWFsDeriv.cut`, `Papers.arxiv_2501_02322.GWFsProves.cut`:
  cut admissibility in $\mathsf{GWF^s_{N_2}}$.
- `Papers.arxiv_2501_02322.gwfsProves_or_iff`: disjunction property in $\mathsf{GWF^s_{N_2}}$.
- `Papers.arxiv_2501_02322.gwfProvesAt_of_gwfsProvesAt`,
  `Papers.arxiv_2501_02322.gwfProves_of_gwfsProves`,
  `Papers.arxiv_2501_02322.gwfsProves_disjList_of_gwfProves`,
  `Papers.arxiv_2501_02322.gwfsProves_disjMultiset_of_gwfProves`: equivalence of
  $\mathsf{GWF^s_{N_2}}$ and $\mathsf{GWF_{N_2}}$.
- `Papers.arxiv_2501_02322.wfProves_gwfProves_gwfsProves_tfae`,
  `Papers.arxiv_2501_02322.wfProves_or_iff`: three-way equivalence between $\mathsf{WF_{N_2}}$,
  $\mathsf{GWF_{N_2}}$, and $\mathsf{GWF^s_{N_2}}$, and the disjunction property for
  $\mathsf{WF_{N_2}}$.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Table `\label{wfn2s}` & Definition 5.1: `GWFsDeriv`, `GWFsDeriv.height`, `GWFsProvesAt`,
    `GWFsProves`.
  - Lemma `\label{aa}`: `GWFsDeriv.idGeneral`, `gwfsProves_idGeneral`.
  - Lemma `\label{bb}`: `GWFsDeriv.weakenL`, `GWFsDeriv.weakenLMultiset`, `GWFsProvesAt.weakenL`.
  - Lemma 5.3': `GWFsDeriv.invAndL`, `GWFsDeriv.invAndR_left`, `GWFsDeriv.invAndR_right`,
    `GWFsDeriv.invOrL_left`, `GWFsDeriv.invOrL_right`, `GWFsDeriv.invMatImpR`,
    `GWFsDeriv.invMatImpL_right`.
  - Lemma `\label{1c}`: `GWFsDeriv.contrL`, `GWFsDeriv.contrLMultiset`, `GWFsProvesAt.contrL`.
  - Theorem `\label{1d}`: `GWFsDeriv.cut`, `GWFsProves.cut`.
  - Corollary 5.6: `gwfsProves_or_iff`.
  - Theorem 5.7: `gwfProvesAt_of_gwfsProvesAt`, `gwfProves_of_gwfsProves`.
  - Theorem 5.8: `gwfsProves_disjList_of_gwfProves`, `gwfsProves_disjMultiset_of_gwfProves`.
  - Corollary 5.9: `wfProves_gwfProves_gwfsProves_tfae`.
  - Corollary 5.10: `wfProves_or_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### The Single-Succedent Sequent Calculus $\mathsf{GWF^s_{N_2}}$ -/

/-- Proof trees of the single-succedent sequent calculus $\mathsf{GWF^s_{N_2}}$ deriving
single-succedent sequents $\Gamma \Rightarrow Z$ over finite multisets $\Gamma$ of
$\mathsf{Frm_2}$ formulas and $Z \in \mathsf{Frm_2}$. -/
inductive GWFsDeriv {V : Type u} : Multiset (SeqForm V) → SeqForm V → Type u
  /-- Identity axiom $p, \Gamma \Rightarrow p$ for atomic variable $p$. -/
  | id (p : V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv (.var p ::ₘ Γ) (.var p)
  /-- Left falsum axiom $\bot, \Gamma \Rightarrow Z$. -/
  | botL (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
      GWFsDeriv (.bot ::ₘ Γ) Z
  /-- Left conjunction rule $(L^s_\wedge)$ from $X, Y, \Gamma \Rightarrow Z$ to
  $X \wedge Y, \Gamma \Rightarrow Z$. -/
  | andL (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
      GWFsDeriv (X ::ₘ Y ::ₘ Γ) Z → GWFsDeriv (X.and Y ::ₘ Γ) Z
  /-- Right conjunction rule $(R^s_\wedge)$ from $\Gamma \Rightarrow X$ and
  $\Gamma \Rightarrow Y$ to $\Gamma \Rightarrow X \wedge Y$. -/
  | andR (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv Γ X → GWFsDeriv Γ Y → GWFsDeriv Γ (X.and Y)
  /-- Left disjunction rule $(L^s_\vee)$ from $X, \Gamma \Rightarrow Z$ and
  $Y, \Gamma \Rightarrow Z$ to $X \vee Y, \Gamma \Rightarrow Z$. -/
  | orL (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
      GWFsDeriv (X ::ₘ Γ) Z → GWFsDeriv (Y ::ₘ Γ) Z → GWFsDeriv (X.or Y ::ₘ Γ) Z
  /-- Left-branch right disjunction rule $(R^s_{\vee_l})$ from $\Gamma \Rightarrow X$ to
  $\Gamma \Rightarrow X \vee Y$. -/
  | orR₁ (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv Γ X → GWFsDeriv Γ (X.or Y)
  /-- Right-branch right disjunction rule $(R^s_{\vee_r})$ from $\Gamma \Rightarrow Y$ to
  $\Gamma \Rightarrow X \vee Y$. -/
  | orR₂ (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv Γ Y → GWFsDeriv Γ (X.or Y)
  /-- Left material implication rule $(L^s_\supset)$ from $A \supset B, \Gamma \Rightarrow A$
  and $B, \Gamma \Rightarrow Z$ to $A \supset B, \Gamma \Rightarrow Z$. -/
  | matImpL (A B : WFForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
      GWFsDeriv (SeqForm.matImp A B ::ₘ Γ) A.toSeqForm →
      GWFsDeriv (B.toSeqForm ::ₘ Γ) Z →
      GWFsDeriv (SeqForm.matImp A B ::ₘ Γ) Z
  /-- Right material implication rule $(R^s_\supset)$ from $A, \Gamma \Rightarrow B$ to
  $\Gamma \Rightarrow A \supset B$. -/
  | matImpR (A B : WFForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv (A.toSeqForm ::ₘ Γ) B.toSeqForm →
      GWFsDeriv Γ (SeqForm.matImp A B)
  /-- Left-right strict implication rule $(LR^s_\rightarrow)$ from $C \supset D, A \Rightarrow B$
  to $\Gamma, C \rightarrow D \Rightarrow A \rightarrow B$. -/
  | impLR (C D A B : WFForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv (SeqForm.matImp C D ::ₘ A.toSeqForm ::ₘ ∅) B.toSeqForm →
      GWFsDeriv (SeqForm.imp C D ::ₘ Γ) (SeqForm.imp A B)
  /-- Right strict implication rule $(R^s_\rightarrow)$ from $A \Rightarrow B$ to
  $\Gamma \Rightarrow A \rightarrow B$. -/
  | impR (A B : WFForm V) (Γ : Multiset (SeqForm V)) :
      GWFsDeriv (A.toSeqForm ::ₘ ∅) B.toSeqForm →
      GWFsDeriv Γ (SeqForm.imp A B)

namespace GWFsDeriv

variable {V : Type u}

/-- Transport a `GWFsDeriv` proof tree along equalities on the antecedent and succedent. -/
def cast {Γ Γ' : Multiset (SeqForm V)} {Z Z' : SeqForm V}
    (hΓ : Γ = Γ') (hZ : Z = Z') (d : GWFsDeriv Γ Z) : GWFsDeriv Γ' Z' :=
  hΓ ▸ hZ ▸ d

/-- Casting along reflexive equalities is the identity. -/
@[simp] theorem cast_rfl {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d : GWFsDeriv Γ Z) :
    d.cast rfl rfl = d := rfl

/-- Composing two `GWFsDeriv.cast` transports yields a single `GWFsDeriv.cast`. -/
@[simp] theorem cast_cast {Γ₁ Γ₂ Γ₃ : Multiset (SeqForm V)} {Z₁ Z₂ Z₃ : SeqForm V}
    (hΓ₁ : Γ₁ = Γ₂) (hZ₁ : Z₁ = Z₂) (hΓ₂ : Γ₂ = Γ₃) (hZ₂ : Z₂ = Z₃)
    (d : GWFsDeriv Γ₁ Z₁) :
    (d.cast hΓ₁ hZ₁).cast hΓ₂ hZ₂ = d.cast (hΓ₁.trans hΓ₂) (hZ₁.trans hZ₂) := by
  cases hΓ₁; cases hZ₁; rfl

/-- Height of a `GWFsDeriv` proof tree, defined as the maximum number of successive rule
applications with initial sequents having height `0`. -/
def height : {Γ : Multiset (SeqForm V)} → {Z : SeqForm V} → GWFsDeriv Γ Z → ℕ
  | _, _, .id _ _ => 0
  | _, _, .botL _ _ => 0
  | _, _, .andL _ _ _ _ d => d.height + 1
  | _, _, .andR _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orR₁ _ _ _ d => d.height + 1
  | _, _, .orR₂ _ _ _ d => d.height + 1
  | _, _, .matImpL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .matImpR _ _ _ d => d.height + 1
  | _, _, .impLR _ _ _ _ _ d => d.height + 1
  | _, _, .impR _ _ _ d => d.height + 1

/-- Height of `GWFsDeriv.id` is `0`. -/
@[simp] theorem height_id (p : V) (Γ : Multiset (SeqForm V)) : (id p Γ).height = 0 := rfl
/-- Height of `GWFsDeriv.botL` is `0`. -/
@[simp] theorem height_botL (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
    (botL Γ Z).height = 0 := rfl
/-- Height of `GWFsDeriv.andL` is `d.height + 1`. -/
@[simp] theorem height_andL (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V)
    (d : GWFsDeriv (X ::ₘ Y ::ₘ Γ) Z) : (andL X Y Γ Z d).height = d.height + 1 := rfl
/-- Height of `GWFsDeriv.andR` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_andR (X Y : SeqForm V) (Γ : Multiset (SeqForm V))
    (d₁ : GWFsDeriv Γ X) (d₂ : GWFsDeriv Γ Y) :
    (andR X Y Γ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFsDeriv.orL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_orL (X Y : SeqForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V)
    (d₁ : GWFsDeriv (X ::ₘ Γ) Z) (d₂ : GWFsDeriv (Y ::ₘ Γ) Z) :
    (orL X Y Γ Z d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFsDeriv.orR₁` is `d.height + 1`. -/
@[simp] theorem height_orR₁ (X Y : SeqForm V) (Γ : Multiset (SeqForm V))
    (d : GWFsDeriv Γ X) : (orR₁ X Y Γ d).height = d.height + 1 := rfl
/-- Height of `GWFsDeriv.orR₂` is `d.height + 1`. -/
@[simp] theorem height_orR₂ (X Y : SeqForm V) (Γ : Multiset (SeqForm V))
    (d : GWFsDeriv Γ Y) : (orR₂ X Y Γ d).height = d.height + 1 := rfl
/-- Height of `GWFsDeriv.matImpL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_matImpL (A B : WFForm V) (Γ : Multiset (SeqForm V)) (Z : SeqForm V)
    (d₁ : GWFsDeriv (SeqForm.matImp A B ::ₘ Γ) A.toSeqForm)
    (d₂ : GWFsDeriv (B.toSeqForm ::ₘ Γ) Z) :
    (matImpL A B Γ Z d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFsDeriv.matImpR` is `d.height + 1`. -/
@[simp] theorem height_matImpR (A B : WFForm V) (Γ : Multiset (SeqForm V))
    (d : GWFsDeriv (A.toSeqForm ::ₘ Γ) B.toSeqForm) :
    (matImpR A B Γ d).height = d.height + 1 := rfl
/-- Height of `GWFsDeriv.impLR` is `d.height + 1`. -/
@[simp] theorem height_impLR (C D A B : WFForm V) (Γ : Multiset (SeqForm V))
    (d : GWFsDeriv (SeqForm.matImp C D ::ₘ A.toSeqForm ::ₘ ∅) B.toSeqForm) :
    (impLR C D A B Γ d).height = d.height + 1 := rfl
/-- Height of `GWFsDeriv.impR` is `d.height + 1`. -/
@[simp] theorem height_impR (A B : WFForm V) (Γ : Multiset (SeqForm V))
    (d : GWFsDeriv (A.toSeqForm ::ₘ ∅) B.toSeqForm) :
    (impR A B Γ d).height = d.height + 1 := rfl
/-- `GWFsDeriv.cast` preserves proof-tree height. -/
@[simp] theorem height_cast {Γ Γ' : Multiset (SeqForm V)} {Z Z' : SeqForm V}
    (hΓ : Γ = Γ') (hZ : Z = Z') (d : GWFsDeriv Γ Z) :
    (d.cast hΓ hZ).height = d.height := by
  cases hΓ; cases hZ; rfl

end GWFsDeriv

/-- Bounded-height derivability $\vdash_n \Gamma \Rightarrow Z$ in $\mathsf{GWF^s_{N_2}}$:
existence of a single-succedent derivation of height at most `n`. -/
def GWFsProvesAt {V : Type u} (n : ℕ) (Γ : Multiset (SeqForm V)) (Z : SeqForm V) : Prop :=
  ∃ d : GWFsDeriv Γ Z, d.height ≤ n

/-- Definitional expansion of `GWFsProvesAt`. -/
lemma gwfsProvesAt_def {V : Type u} (n : ℕ) (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
    GWFsProvesAt n Γ Z = ∃ d : GWFsDeriv Γ Z, d.height ≤ n := rfl

/-- Characterization of `GWFsProvesAt`. -/
@[simp, grind =] theorem gwfsProvesAt_iff {V : Type u} {n : ℕ} {Γ : Multiset (SeqForm V)}
    {Z : SeqForm V} :
    GWFsProvesAt n Γ Z ↔ ∃ d : GWFsDeriv Γ Z, d.height ≤ n := Iff.rfl

/-- Derivability $\vdash \Gamma \Rightarrow Z$ in $\mathsf{GWF^s_{N_2}}$. -/
def GWFsProves {V : Type u} (Γ : Multiset (SeqForm V)) (Z : SeqForm V) : Prop :=
  Nonempty (GWFsDeriv Γ Z)

/-- Definitional expansion of `GWFsProves`. -/
lemma gwfsProves_def {V : Type u} (Γ : Multiset (SeqForm V)) (Z : SeqForm V) :
    GWFsProves Γ Z = Nonempty (GWFsDeriv Γ Z) := rfl

/-- Characterization of `GWFsProves`. -/
@[simp, grind =] theorem gwfsProves_iff {V : Type u} {Γ : Multiset (SeqForm V)} {Z : SeqForm V} :
    GWFsProves Γ Z ↔ Nonempty (GWFsDeriv Γ Z) := Iff.rfl

/-- Monotonicity of bounded-height derivability in $\mathsf{GWF^s_{N_2}}$ in the height bound
`n`. -/
theorem GWFsProvesAt.mono {V : Type u} {m n : ℕ} (hmn : m ≤ n) {Γ : Multiset (SeqForm V)}
    {Z : SeqForm V} (h : GWFsProvesAt m Γ Z) : GWFsProvesAt n Γ Z :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans hmn⟩

/-- Bounded-height derivability in $\mathsf{GWF^s_{N_2}}$ implies unrestricted derivability. -/
theorem GWFsProvesAt.toGWFsProves {V : Type u} {n : ℕ} {Γ : Multiset (SeqForm V)}
    {Z : SeqForm V} (h : GWFsProvesAt n Γ Z) : GWFsProves Γ Z :=
  ⟨h.choose⟩

/-- Unrestricted derivability in $\mathsf{GWF^s_{N_2}}$ is equivalent to bounded-height
derivability for some height bound `n`. -/
theorem gwfsProves_iff_exists_provesAt {V : Type u} {Γ : Multiset (SeqForm V)} {Z : SeqForm V} :
    GWFsProves Γ Z ↔ ∃ n : ℕ, GWFsProvesAt n Γ Z :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, h⟩ ↦ h.toGWFsProves⟩

namespace GWFsDeriv

variable {V : Type u}

/-! ### Generalized Identity and Height-Preserving Weakening -/

/-- Generalized identity $X, \Gamma \Rightarrow X$ is derivable in $\mathsf{GWF^s_{N_2}}$ for
every formula $X \in \mathsf{Frm_2}$ and arbitrary side multiset $\Gamma$. -/
def idGeneral : (X : SeqForm V) → (Γ : Multiset (SeqForm V)) → GWFsDeriv (X ::ₘ Γ) X
  | .var p, Γ => id p Γ
  | .bot, Γ => botL Γ .bot
  | .and Y Z, Γ =>
    have h₁ : GWFsDeriv (Y ::ₘ Z ::ₘ Γ) Y := idGeneral Y (Z ::ₘ Γ)
    have h₂ : GWFsDeriv (Y ::ₘ Z ::ₘ Γ) Z :=
      cast (Multiset.cons_swap Z Y Γ) rfl (idGeneral Z (Y ::ₘ Γ))
    andL Y Z Γ (Y.and Z) (andR Y Z (Y ::ₘ Z ::ₘ Γ) h₁ h₂)
  | .or Y Z, Γ =>
    have h₁ : GWFsDeriv (Y ::ₘ Γ) (Y.or Z) := orR₁ Y Z (Y ::ₘ Γ) (idGeneral Y Γ)
    have h₂ : GWFsDeriv (Z ::ₘ Γ) (Y.or Z) := orR₂ Y Z (Z ::ₘ Γ) (idGeneral Z Γ)
    orL Y Z Γ (Y.or Z) h₁ h₂
  | .matImp A B, Γ =>
    have h₁ : GWFsDeriv (SeqForm.matImp A B ::ₘ A.toSeqForm ::ₘ Γ) A.toSeqForm :=
      cast (Multiset.cons_swap A.toSeqForm (SeqForm.matImp A B) Γ) rfl
        (idGeneral A.toSeqForm (SeqForm.matImp A B ::ₘ Γ))
    have h₂ : GWFsDeriv (B.toSeqForm ::ₘ A.toSeqForm ::ₘ Γ) B.toSeqForm :=
      idGeneral B.toSeqForm (A.toSeqForm ::ₘ Γ)
    have h₃ : GWFsDeriv (A.toSeqForm ::ₘ SeqForm.matImp A B ::ₘ Γ) B.toSeqForm :=
      cast (Multiset.cons_swap (SeqForm.matImp A B) A.toSeqForm Γ) rfl
        (matImpL A B (A.toSeqForm ::ₘ Γ) B.toSeqForm h₁ h₂)
    matImpR A B (SeqForm.matImp A B ::ₘ Γ) h₃
  | .imp A B, Γ =>
    have h₁ : GWFsDeriv (SeqForm.matImp A B ::ₘ A.toSeqForm ::ₘ ∅) A.toSeqForm :=
      cast (Multiset.cons_swap A.toSeqForm (SeqForm.matImp A B) ∅) rfl
        (idGeneral A.toSeqForm (SeqForm.matImp A B ::ₘ ∅))
    have h₂ : GWFsDeriv (B.toSeqForm ::ₘ A.toSeqForm ::ₘ ∅) B.toSeqForm :=
      idGeneral B.toSeqForm (A.toSeqForm ::ₘ ∅)
    impLR A B A B Γ (matImpL A B (A.toSeqForm ::ₘ ∅) B.toSeqForm h₁ h₂)
termination_by X => X.weight
decreasing_by
  all_goals simp only [SeqForm.weight_and, SeqForm.weight_or, SeqForm.weight_matImp,
    SeqForm.weight_imp, SeqForm.weight_toSeqForm]; omega

/-- Height-preserving left weakening in $\mathsf{GWF^s_{N_2}}$: from $\Gamma \Rightarrow Z$
derive $D, \Gamma \Rightarrow Z$. -/
def weakenL (D : SeqForm V) {Γ : Multiset (SeqForm V)} {Z : SeqForm V} :
    GWFsDeriv Γ Z → GWFsDeriv (D ::ₘ Γ) Z
  | .id p Γ' => (id p (D ::ₘ Γ')).cast (Multiset.cons_swap (.var p) D Γ') rfl
  | .botL Γ' Z' => (botL (D ::ₘ Γ') Z').cast (Multiset.cons_swap .bot D Γ') rfl
  | .andL X Y Γ' Z' d =>
    (andL X Y (D ::ₘ Γ') Z' ((d.weakenL D).cast
      (by rw [Multiset.cons_swap D X, Multiset.cons_swap D Y]) rfl)).cast
      (Multiset.cons_swap (X.and Y) D Γ') rfl
  | .andR X Y Γ' d₁ d₂ => andR X Y (D ::ₘ Γ') (d₁.weakenL D) (d₂.weakenL D)
  | .orL X Y Γ' Z' d₁ d₂ =>
    (orL X Y (D ::ₘ Γ') Z' ((d₁.weakenL D).cast (Multiset.cons_swap D X Γ') rfl)
      ((d₂.weakenL D).cast (Multiset.cons_swap D Y Γ') rfl)).cast
      (Multiset.cons_swap (X.or Y) D Γ') rfl
  | .orR₁ X Y Γ' d => orR₁ X Y (D ::ₘ Γ') (d.weakenL D)
  | .orR₂ X Y Γ' d => orR₂ X Y (D ::ₘ Γ') (d.weakenL D)
  | .matImpL A B Γ' Z' d₁ d₂ =>
    (matImpL A B (D ::ₘ Γ') Z'
      ((d₁.weakenL D).cast (Multiset.cons_swap D (SeqForm.matImp A B) Γ') rfl)
      ((d₂.weakenL D).cast (Multiset.cons_swap D B.toSeqForm Γ') rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A B) D Γ') rfl
  | .matImpR A B Γ' d =>
    matImpR A B (D ::ₘ Γ') ((d.weakenL D).cast (Multiset.cons_swap D A.toSeqForm Γ') rfl)
  | .impLR C D' A B Γ' d =>
    (impLR C D' A B (D ::ₘ Γ') d).cast (Multiset.cons_swap (SeqForm.imp C D') D Γ') rfl
  | .impR A B Γ' d => impR A B (D ::ₘ Γ') d

/-- `GWFsDeriv.weakenL` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenL (D : SeqForm V) {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv Γ Z) : (d.weakenL D).height = d.height := by
  induction d <;> simp [weakenL, *]

/-- Height-preserving multiset left weakening in $\mathsf{GWF^s_{N_2}}$: from
$\Gamma \Rightarrow Z$ derive $\Xi, \Gamma \Rightarrow Z$. -/
def weakenLMultiset (Ξ : Multiset (SeqForm V)) {Γ : Multiset (SeqForm V)} {Z : SeqForm V} :
    GWFsDeriv Γ Z → GWFsDeriv (Ξ + Γ) Z
  | .id p Γ' => (id p (Ξ + Γ')).cast (Multiset.add_cons (.var p) Ξ Γ').symm rfl
  | .botL Γ' Z' => (botL (Ξ + Γ') Z').cast (Multiset.add_cons .bot Ξ Γ').symm rfl
  | .andL X Y Γ' Z' d =>
    (andL X Y (Ξ + Γ') Z' ((d.weakenLMultiset Ξ).cast
      (by rw [Multiset.add_cons, Multiset.add_cons]) rfl)).cast
      (Multiset.add_cons (X.and Y) Ξ Γ').symm rfl
  | .andR X Y Γ' d₁ d₂ =>
    andR X Y (Ξ + Γ') (d₁.weakenLMultiset Ξ) (d₂.weakenLMultiset Ξ)
  | .orL X Y Γ' Z' d₁ d₂ =>
    (orL X Y (Ξ + Γ') Z' ((d₁.weakenLMultiset Ξ).cast (Multiset.add_cons X Ξ Γ') rfl)
      ((d₂.weakenLMultiset Ξ).cast (Multiset.add_cons Y Ξ Γ') rfl)).cast
      (Multiset.add_cons (X.or Y) Ξ Γ').symm rfl
  | .orR₁ X Y Γ' d => orR₁ X Y (Ξ + Γ') (d.weakenLMultiset Ξ)
  | .orR₂ X Y Γ' d => orR₂ X Y (Ξ + Γ') (d.weakenLMultiset Ξ)
  | .matImpL A B Γ' Z' d₁ d₂ =>
    (matImpL A B (Ξ + Γ') Z'
      ((d₁.weakenLMultiset Ξ).cast (Multiset.add_cons (SeqForm.matImp A B) Ξ Γ') rfl)
      ((d₂.weakenLMultiset Ξ).cast (Multiset.add_cons B.toSeqForm Ξ Γ') rfl)).cast
      (Multiset.add_cons (SeqForm.matImp A B) Ξ Γ').symm rfl
  | .matImpR A B Γ' d =>
    matImpR A B (Ξ + Γ') ((d.weakenLMultiset Ξ).cast (Multiset.add_cons A.toSeqForm Ξ Γ') rfl)
  | .impLR C D' A B Γ' d =>
    (impLR C D' A B (Ξ + Γ') d).cast (Multiset.add_cons (SeqForm.imp C D') Ξ Γ').symm rfl
  | .impR A B Γ' d => impR A B (Ξ + Γ') d

/-- `GWFsDeriv.weakenLMultiset` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenLMultiset (Ξ : Multiset (SeqForm V))
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d : GWFsDeriv Γ Z) :
    (d.weakenLMultiset Ξ).height = d.height := by
  induction d <;> simp [weakenLMultiset, *]

end GWFsDeriv

/-- Generalized identity $X, \Gamma \Rightarrow X$ is derivable in $\mathsf{GWF^s_{N_2}}$. -/
theorem gwfsProves_idGeneral {V : Type u} (X : SeqForm V) (Γ : Multiset (SeqForm V)) :
    GWFsProves (X ::ₘ Γ) X :=
  ⟨GWFsDeriv.idGeneral X Γ⟩

/-- Height-preserving left weakening for `GWFsProvesAt`. -/
theorem GWFsProvesAt.weakenL {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n Γ Z) :
    GWFsProvesAt n (D ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; ⟨d.weakenL D, (d.height_weakenL D).trans_le hd⟩

/-- Height-preserving multiset left weakening for `GWFsProvesAt`. -/
theorem GWFsProvesAt.weakenLMultiset {V : Type u} (Ξ : Multiset (SeqForm V)) {n : ℕ}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n Γ Z) :
    GWFsProvesAt n (Ξ + Γ) Z :=
  let ⟨d, hd⟩ := h; ⟨d.weakenLMultiset Ξ, (d.height_weakenLMultiset Ξ).trans_le hd⟩

/-- Left weakening for `GWFsProves`. -/
theorem GWFsProves.weakenL {V : Type u} (D : SeqForm V)
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProves Γ Z) :
    GWFsProves (D ::ₘ Γ) Z :=
  h.elim fun d ↦ ⟨d.weakenL D⟩

/-- Multiset left weakening for `GWFsProves`. -/
theorem GWFsProves.weakenLMultiset {V : Type u} (Ξ : Multiset (SeqForm V))
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProves Γ Z) :
    GWFsProves (Ξ + Γ) Z :=
  h.elim fun d ↦ ⟨d.weakenLMultiset Ξ⟩

/-! ### Height-Preserving Invertibility in $\mathsf{GWF^s_{N_2}}$ -/

private lemma cons_cons_swap {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private lemma cons_cons_swap_symm {α : Type u} (a b c : α) (s : Multiset α) :
    c ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ c ::ₘ s :=
  (cons_cons_swap a b c s).symm

private lemma cons_eq_cons_cases {α : Type u} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ (∃ u, s = b ::ₘ u ∧ t = a ::ₘ u) :=
  (Multiset.cons_eq_cons.mp h).imp_right fun ⟨_, h'⟩ ↦ h'

private lemma cons_eq_cons_of_ne {α : Type u} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u :=
  (cons_eq_cons_cases h).resolve_left fun ⟨hab, _⟩ ↦ hne hab

namespace GWFsDeriv

variable {V : Type u}

private theorem invAndL_aux {X Y : SeqForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv Γ Z) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = X.and Y ::ₘ Γ' →
      ∃ d' : GWFsDeriv (X ::ₘ Y ::ₘ Γ') Z, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (X ::ₘ Y ::ₘ u)).cast (cons_cons_swap_symm X Y (.var p) u) rfl, by simp⟩
  | botL Γ₀ Z₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (X ::ₘ Y ::ₘ u) Z₀).cast (cons_cons_swap_symm X Y .bot u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Z₀ d₁ ih =>
    intro Γ' hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₁, Nat.le_succ _⟩
    · obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.and Y) u)
      exact ⟨(andL X₀ Y₀ (X ::ₘ Y ::ₘ u) Z₀
        (d₁'.cast (by rw [cons_cons_swap X Y X₀, cons_cons_swap X Y Y₀]) rfl)).cast
        (cons_cons_swap_symm X Y (X₀.and Y₀) u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (X ::ₘ Y ::ₘ Γ') d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Z₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.and Y) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.and Y) u)
    exact ⟨(orL X₀ Y₀ (X ::ₘ Y ::ₘ u) Z₀ (d₁'.cast (cons_cons_swap X Y X₀ u) rfl)
      (d₂'.cast (cons_cons_swap X Y Y₀ u) rfl)).cast
      (cons_cons_swap_symm X Y (X₀.or Y₀) u) rfl, by simp; omega⟩
  | orR₁ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₁ X₀ Y₀ (X ::ₘ Y ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | orR₂ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₂ X₀ Y₀ (X ::ₘ Y ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Z₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap (SeqForm.matImp A B) (X.and Y) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B.toSeqForm (X.and Y) u)
    exact ⟨(matImpL A B (X ::ₘ Y ::ₘ u) Z₀
      (d₁'.cast (cons_cons_swap X Y (SeqForm.matImp A B) u) rfl)
      (d₂'.cast (cons_cons_swap X Y B.toSeqForm u) rfl)).cast
      (cons_cons_swap_symm X Y (SeqForm.matImp A B) u) rfl, by simp; omega⟩
  | matImpR A B Γ₀ _ ih =>
    intro Γ' hΓ; subst hΓ; obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A.toSeqForm (X.and Y) Γ')
    exact ⟨matImpR A B (X ::ₘ Y ::ₘ Γ')
      (d₁'.cast (cons_cons_swap X Y A.toSeqForm Γ') rfl), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A B (X ::ₘ Y ::ₘ u) d₁).cast
      (cons_cons_swap_symm X Y (SeqForm.imp C D) u) rfl, by simp⟩
  | impR A B Γ₀ d₁ => intro Γ' _; exact ⟨impR A B (X ::ₘ Y ::ₘ Γ') d₁, by simp⟩

/-- Height-preserving invertibility of $(L^s_\wedge)$: from $X \wedge Y, \Gamma \Rightarrow Z$
obtain $X, Y, \Gamma \Rightarrow Z$ with at most the same height. -/
theorem invAndL {X Y : SeqForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (X.and Y ::ₘ Γ) Z) :
    ∃ d' : GWFsDeriv (X ::ₘ Y ::ₘ Γ) Z, d'.height ≤ d.height :=
  invAndL_aux d rfl

private theorem invAndR_aux {X Y W : SeqForm V} (hW : W = X ∨ W = Y)
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d : GWFsDeriv Γ Z) :
    Z = X.and Y → ∃ d' : GWFsDeriv Γ W, d'.height ≤ d.height := by
  induction d with
  | botL Γ₀ _ => intro _; exact ⟨botL Γ₀ W, by simp⟩
  | andL X₀ Y₀ Γ₀ _ _ ih =>
    intro hZ; obtain ⟨d₁', hd₁'⟩ := ih hZ
    exact ⟨andL X₀ Y₀ Γ₀ W d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | andR _ _ _ d₁ d₂ =>
    intro hZ; cases hZ
    rcases hW with rfl | rfl
    · exact ⟨d₁, by simp; omega⟩
    · exact ⟨d₂, by simp; omega⟩
  | orL X₀ Y₀ Γ₀ _ _ _ ih₁ ih₂ =>
    intro hZ; obtain ⟨d₁', hd₁'⟩ := ih₁ hZ; obtain ⟨d₂', hd₂'⟩ := ih₂ hZ
    exact ⟨orL X₀ Y₀ Γ₀ W d₁' d₂', by simp; omega⟩
  | matImpL A B Γ₀ _ d₁ _ _ ih₂ =>
    intro hZ; obtain ⟨d₂', hd₂'⟩ := ih₂ hZ; exact ⟨matImpL A B Γ₀ W d₁ d₂', by simp; omega⟩
  | _ => intro hZ; cases hZ

/-- Height-preserving left invertibility of $(R^s_\wedge)$: from $\Gamma \Rightarrow X \wedge Y$
obtain $\Gamma \Rightarrow X$ with at most the same height. -/
theorem invAndR_left {X Y : SeqForm V} {Γ : Multiset (SeqForm V)}
    (d : GWFsDeriv Γ (X.and Y)) : ∃ d' : GWFsDeriv Γ X, d'.height ≤ d.height :=
  invAndR_aux (Or.inl rfl) d rfl

/-- Height-preserving right invertibility of $(R^s_\wedge)$: from $\Gamma \Rightarrow X \wedge Y$
obtain $\Gamma \Rightarrow Y$ with at most the same height. -/
theorem invAndR_right {X Y : SeqForm V} {Γ : Multiset (SeqForm V)}
    (d : GWFsDeriv Γ (X.and Y)) : ∃ d' : GWFsDeriv Γ Y, d'.height ≤ d.height :=
  invAndR_aux (Or.inr rfl) d rfl

private theorem invOrL_aux {X Y W : SeqForm V} (hW : W = X ∨ W = Y)
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d : GWFsDeriv Γ Z) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = X.or Y ::ₘ Γ' →
      ∃ d' : GWFsDeriv (W ::ₘ Γ') Z, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (W ::ₘ u)).cast (Multiset.cons_swap (.var p) W u) rfl, by simp⟩
  | botL Γ₀ Z₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (W ::ₘ u) Z₀).cast (Multiset.cons_swap .bot W u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Z₀ _ ih =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.or Y) u)
    exact ⟨(andL X₀ Y₀ (W ::ₘ u) Z₀ (d₁'.cast (cons_cons_swap_symm X₀ Y₀ W u) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) W u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (W ::ₘ Γ') d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Z₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h
      rcases hW with rfl | rfl
      · exact ⟨d₁, by simp; omega⟩
      · exact ⟨d₂, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.or Y) u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.or Y) u)
      exact ⟨(orL X₀ Y₀ (W ::ₘ u) Z₀ (d₁'.cast (Multiset.cons_swap W X₀ u) rfl)
        (d₂'.cast (Multiset.cons_swap W Y₀ u) rfl)).cast
        (Multiset.cons_swap (X₀.or Y₀) W u) rfl, by simp; omega⟩
  | orR₁ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₁ X₀ Y₀ (W ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | orR₂ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₂ X₀ Y₀ (W ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Z₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap (SeqForm.matImp A B) (X.or Y) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B.toSeqForm (X.or Y) u)
    exact ⟨(matImpL A B (W ::ₘ u) Z₀
      (d₁'.cast (Multiset.cons_swap W (SeqForm.matImp A B) u) rfl)
      (d₂'.cast (Multiset.cons_swap W B.toSeqForm u) rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A B) W u) rfl, by simp; omega⟩
  | matImpR A B Γ₀ _ ih =>
    intro Γ' hΓ; subst hΓ; obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A.toSeqForm (X.or Y) Γ')
    exact ⟨matImpR A B (W ::ₘ Γ')
      (d₁'.cast (Multiset.cons_swap W A.toSeqForm Γ') rfl), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A B (W ::ₘ u) d₁).cast
      (Multiset.cons_swap (SeqForm.imp C D) W u) rfl, by simp⟩
  | impR A B Γ₀ d₁ => intro Γ' _; exact ⟨impR A B (W ::ₘ Γ') d₁, by simp⟩

/-- Height-preserving left invertibility of $(L^s_\vee)$: from $X \vee Y, \Gamma \Rightarrow Z$
obtain $X, \Gamma \Rightarrow Z$ with at most the same height. -/
theorem invOrL_left {X Y : SeqForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (X.or Y ::ₘ Γ) Z) :
    ∃ d' : GWFsDeriv (X ::ₘ Γ) Z, d'.height ≤ d.height :=
  invOrL_aux (Or.inl rfl) d rfl

/-- Height-preserving right invertibility of $(L^s_\vee)$: from $X \vee Y, \Gamma \Rightarrow Z$
obtain $Y, \Gamma \Rightarrow Z$ with at most the same height. -/
theorem invOrL_right {X Y : SeqForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (X.or Y ::ₘ Γ) Z) :
    ∃ d' : GWFsDeriv (Y ::ₘ Γ) Z, d'.height ≤ d.height :=
  invOrL_aux (Or.inr rfl) d rfl

private theorem invMatImpR_aux {A B : WFForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv Γ Z) :
    Z = SeqForm.matImp A B →
      ∃ d' : GWFsDeriv (A.toSeqForm ::ₘ Γ) B.toSeqForm, d'.height ≤ d.height := by
  induction d with
  | botL Γ₀ _ =>
    intro _; exact ⟨(botL (A.toSeqForm ::ₘ Γ₀) B.toSeqForm).cast
      (Multiset.cons_swap .bot A.toSeqForm Γ₀) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ _ _ ih =>
    intro hZ; obtain ⟨d₁', hd₁'⟩ := ih hZ
    exact ⟨(andL X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) B.toSeqForm
      (d₁'.cast (by rw [Multiset.cons_swap A.toSeqForm X₀,
        Multiset.cons_swap A.toSeqForm Y₀]) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) A.toSeqForm Γ₀) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | orL X₀ Y₀ Γ₀ _ _ _ ih₁ ih₂ =>
    intro hZ; obtain ⟨d₁', hd₁'⟩ := ih₁ hZ; obtain ⟨d₂', hd₂'⟩ := ih₂ hZ
    exact ⟨(orL X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) B.toSeqForm
      (d₁'.cast (Multiset.cons_swap A.toSeqForm X₀ Γ₀) rfl)
      (d₂'.cast (Multiset.cons_swap A.toSeqForm Y₀ Γ₀) rfl)).cast
      (Multiset.cons_swap (X₀.or Y₀) A.toSeqForm Γ₀) rfl, by simp; omega⟩
  | matImpL A₀ B₀ Γ₀ _ d₁ _ _ ih₂ =>
    intro hZ
    let d₁' : GWFsDeriv (SeqForm.matImp A₀ B₀ ::ₘ A.toSeqForm ::ₘ Γ₀) A₀.toSeqForm :=
      (d₁.weakenL A.toSeqForm).cast (Multiset.cons_swap A.toSeqForm (SeqForm.matImp A₀ B₀) Γ₀) rfl
    obtain ⟨d₂', hd₂'⟩ := ih₂ hZ; have h₁ : d₁'.height = d₁.height := by simp [d₁']
    exact ⟨(matImpL A₀ B₀ (A.toSeqForm ::ₘ Γ₀) B.toSeqForm d₁'
      (d₂'.cast (Multiset.cons_swap A.toSeqForm B₀.toSeqForm Γ₀) rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A₀ B₀) A.toSeqForm Γ₀) rfl, by simp; omega⟩
  | matImpR _ _ _ d₁ => intro hZ; cases hZ; exact ⟨d₁, Nat.le_succ _⟩
  | _ => intro hZ; cases hZ

/-- Height-preserving invertibility of $(R^s_\supset)$: from $\Gamma \Rightarrow A \supset B$
obtain $A, \Gamma \Rightarrow B$ with at most the same height. -/
theorem invMatImpR {A B : WFForm V} {Γ : Multiset (SeqForm V)}
    (d : GWFsDeriv Γ (SeqForm.matImp A B)) :
    ∃ d' : GWFsDeriv (A.toSeqForm ::ₘ Γ) B.toSeqForm, d'.height ≤ d.height :=
  invMatImpR_aux d rfl

private theorem invMatImpL_right_aux {A B : WFForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv Γ Z) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = SeqForm.matImp A B ::ₘ Γ' →
      ∃ d' : GWFsDeriv (B.toSeqForm ::ₘ Γ') Z, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (B.toSeqForm ::ₘ u)).cast (Multiset.cons_swap (.var p) B.toSeqForm u) rfl, by simp⟩
  | botL Γ₀ Z₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (B.toSeqForm ::ₘ u) Z₀).cast (Multiset.cons_swap .bot B.toSeqForm u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Z₀ _ ih =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (SeqForm.matImp A B) u)
    exact ⟨(andL X₀ Y₀ (B.toSeqForm ::ₘ u) Z₀
      (d₁'.cast (cons_cons_swap_symm X₀ Y₀ B.toSeqForm u) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) B.toSeqForm u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (B.toSeqForm ::ₘ Γ') d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Z₀ _ _ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (SeqForm.matImp A B) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (SeqForm.matImp A B) u)
    exact ⟨(orL X₀ Y₀ (B.toSeqForm ::ₘ u) Z₀
      (d₁'.cast (Multiset.cons_swap B.toSeqForm X₀ u) rfl)
      (d₂'.cast (Multiset.cons_swap B.toSeqForm Y₀ u) rfl)).cast
      (Multiset.cons_swap (X₀.or Y₀) B.toSeqForm u) rfl, by simp; omega⟩
  | orR₁ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₁ X₀ Y₀ (B.toSeqForm ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | orR₂ X₀ Y₀ Γ₀ _ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR₂ X₀ Y₀ (B.toSeqForm ::ₘ Γ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A₀ B₀ Γ₀ Z₀ _ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₂, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap (SeqForm.matImp A₀ B₀) (SeqForm.matImp A B) u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B₀.toSeqForm (SeqForm.matImp A B) u)
      exact ⟨(matImpL A₀ B₀ (B.toSeqForm ::ₘ u) Z₀
        (d₁'.cast (Multiset.cons_swap B.toSeqForm (SeqForm.matImp A₀ B₀) u) rfl)
        (d₂'.cast (Multiset.cons_swap B.toSeqForm B₀.toSeqForm u) rfl)).cast
        (Multiset.cons_swap (SeqForm.matImp A₀ B₀) B.toSeqForm u) rfl, by simp; omega⟩
  | matImpR A₀ B₀ Γ₀ _ ih =>
    intro Γ' hΓ; subst hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A₀.toSeqForm (SeqForm.matImp A B) Γ')
    exact ⟨matImpR A₀ B₀ (B.toSeqForm ::ₘ Γ')
      (d₁'.cast (Multiset.cons_swap B.toSeqForm A₀.toSeqForm Γ') rfl),
      by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A₀ B₀ Γ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A₀ B₀ (B.toSeqForm ::ₘ u) d₁).cast
      (Multiset.cons_swap (SeqForm.imp C D) B.toSeqForm u) rfl, by simp⟩
  | impR A₀ B₀ Γ₀ d₁ => intro Γ' _; exact ⟨impR A₀ B₀ (B.toSeqForm ::ₘ Γ') d₁, by simp⟩

/-- Height-preserving right invertibility of $(L^s_\supset)$: from
$A \supset B, \Gamma \Rightarrow Z$ obtain $B, \Gamma \Rightarrow Z$ with at most the same
height. -/
theorem invMatImpL_right {A B : WFForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (SeqForm.matImp A B ::ₘ Γ) Z) :
    ∃ d' : GWFsDeriv (B.toSeqForm ::ₘ Γ) Z, d'.height ≤ d.height :=
  invMatImpL_right_aux d rfl

end GWFsDeriv

/-- Height-preserving invertibility of $(L^s_\wedge)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invAndL {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n (X.and Y ::ₘ Γ) Z) :
    GWFsProvesAt n (X ::ₘ Y ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndL; ⟨d', hd'.trans hd⟩

/-- Height-preserving left invertibility of $(R^s_\wedge)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invAndR_left {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} (h : GWFsProvesAt n Γ (X.and Y)) :
    GWFsProvesAt n Γ X :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndR_left; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(R^s_\wedge)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invAndR_right {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} (h : GWFsProvesAt n Γ (X.and Y)) :
    GWFsProvesAt n Γ Y :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndR_right; ⟨d', hd'.trans hd⟩

/-- Height-preserving left invertibility of $(L^s_\vee)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invOrL_left {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n (X.or Y ::ₘ Γ) Z) :
    GWFsProvesAt n (X ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invOrL_left; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(L^s_\vee)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invOrL_right {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n (X.or Y ::ₘ Γ) Z) :
    GWFsProvesAt n (Y ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invOrL_right; ⟨d', hd'.trans hd⟩

/-- Height-preserving invertibility of $(R^s_\supset)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invMatImpR {V : Type u} {n : ℕ} {A B : WFForm V}
    {Γ : Multiset (SeqForm V)} (h : GWFsProvesAt n Γ (SeqForm.matImp A B)) :
    GWFsProvesAt n (A.toSeqForm ::ₘ Γ) B.toSeqForm :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invMatImpR; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(L^s_\supset)$ for `GWFsProvesAt`. -/
theorem GWFsProvesAt.invMatImpL_right {V : Type u} {n : ℕ} {A B : WFForm V}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (h : GWFsProvesAt n (SeqForm.matImp A B ::ₘ Γ) Z) :
    GWFsProvesAt n (B.toSeqForm ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invMatImpL_right; ⟨d', hd'.trans hd⟩

/-! ### Height-Preserving Left Contraction in $\mathsf{GWF^s_{N_2}}$ -/

private lemma cons_eq_cons_cons {α : Type u} {P D : α} {s t : Multiset α}
    (h : P ::ₘ s = D ::ₘ D ::ₘ t) :
    (D = P ∧ s = P ::ₘ t) ∨ (∃ v, t = P ::ₘ v ∧ s = D ::ₘ D ::ₘ v) := by
  rcases cons_eq_cons_cases h with ⟨rfl, rfl⟩ | ⟨u, rfl, hu⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases cons_eq_cons_cases hu with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨v, rfl, rfl⟩

namespace GWFsDeriv

variable {V : Type u}

private theorem contrL_aux : ∀ (n : ℕ) (D : SeqForm V) {Γ : Multiset (SeqForm V)}
    {Z : SeqForm V} (d : GWFsDeriv (D ::ₘ D ::ₘ Γ) Z),
    d.height ≤ n → ∃ d' : GWFsDeriv (D ::ₘ Γ) Z, d'.height ≤ d.height := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D Γ Z d hd
    suffices ∀ {Γ₀ : Multiset (SeqForm V)} (d : GWFsDeriv Γ₀ Z),
        Γ₀ = D ::ₘ D ::ₘ Γ → d.height ≤ n →
        ∃ d' : GWFsDeriv (D ::ₘ Γ) Z, d'.height ≤ d.height from this d rfl hd
    intro Γ₀ d hΓ hd; cases d with
    | id p Γ₁ =>
      rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
      · exact ⟨id p Γ, le_rfl⟩
      · exact ⟨(id p (D ::ₘ v)).cast (Multiset.cons_swap (.var p) D v) rfl, by simp⟩
    | botL Γ₁ Z =>
      rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
      · exact ⟨botL Γ Z, le_rfl⟩
      · exact ⟨(botL (D ::ₘ v) Z).cast (Multiset.cons_swap .bot D v) rfl, by simp⟩
    | andL X Y Γ₁ Z d₁ =>
      simp only [height_andL] at hd; rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · obtain ⟨d₂, hd₂⟩ := (d₁.cast (cons_cons_swap X Y (X.and Y) Γ) rfl).invAndL
        obtain ⟨d₃, hd₃⟩ := ih d₁.height (by omega) X
          (d₂.cast (congrArg (X ::ₘ ·) (Multiset.cons_swap Y X (Y ::ₘ Γ))) rfl) (by simpa using hd₂)
        simp only [height_cast] at hd₂ hd₃
        obtain ⟨d₄, hd₄⟩ := ih d₁.height (by omega) Y
          (d₃.cast (cons_cons_swap_symm Y Y X Γ) rfl) (by simpa using hd₃.trans hd₂)
        simp only [height_cast] at hd₄
        exact ⟨andL X Y Γ Z (d₄.cast (Multiset.cons_swap Y X Γ) rfl), by simp; omega⟩
      · obtain ⟨d₂, hd₂⟩ := ih d₁.height (by omega) D
          (d₁.cast (by rw [cons_cons_swap X Y D, cons_cons_swap X Y D]) rfl) (by simp)
        simp only [height_cast] at hd₂
        exact ⟨(andL X Y (D ::ₘ v) Z (d₂.cast (cons_cons_swap_symm X Y D v) rfl)).cast
          (Multiset.cons_swap (X.and Y) D v) rfl, by simp; omega⟩
    | andR X Y Γ₁ d₁ d₂ =>
      subst hΓ; simp only [height_andR] at hd
      obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D d₁ le_rfl
      obtain ⟨d₂', hd₂'⟩ := ih d₂.height (by omega) D d₂ le_rfl
      exact ⟨andR X Y (D ::ₘ Γ) d₁' d₂', by simp; omega⟩
    | orL X Y Γ₁ Z d₁ d₂ =>
      simp only [height_orL] at hd; rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · obtain ⟨d₁', hd₁'⟩ := (d₁.cast (Multiset.cons_swap X (X.or Y) Γ) rfl).invOrL_left
        obtain ⟨d₁'', hd₁''⟩ := ih d₁.height (by omega) X d₁' (by simpa using hd₁')
        obtain ⟨d₂', hd₂'⟩ := (d₂.cast (Multiset.cons_swap Y (X.or Y) Γ) rfl).invOrL_right
        obtain ⟨d₂'', hd₂''⟩ := ih d₂.height (by omega) Y d₂' (by simpa using hd₂')
        simp only [height_cast] at hd₁' hd₁'' hd₂' hd₂''
        exact ⟨orL X Y Γ Z d₁'' d₂'', by simp; omega⟩
      · obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D
          (d₁.cast (by rw [Multiset.cons_swap X D, Multiset.cons_swap X D]) rfl) (by simp)
        obtain ⟨d₂', hd₂'⟩ := ih d₂.height (by omega) D
          (d₂.cast (by rw [Multiset.cons_swap Y D, Multiset.cons_swap Y D]) rfl) (by simp)
        simp only [height_cast] at hd₁' hd₂'
        exact ⟨(orL X Y (D ::ₘ v) Z (d₁'.cast (Multiset.cons_swap D X v) rfl)
          (d₂'.cast (Multiset.cons_swap D Y v) rfl)).cast
          (Multiset.cons_swap (X.or Y) D v) rfl, by simp; omega⟩
    | orR₁ X Y Γ₁ d₁ =>
      subst hΓ; simp only [height_orR₁] at hd
      obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D d₁ le_rfl
      exact ⟨orR₁ X Y (D ::ₘ Γ) d₁', by simp; omega⟩
    | orR₂ X Y Γ₁ d₁ =>
      subst hΓ; simp only [height_orR₂] at hd
      obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D d₁ le_rfl
      exact ⟨orR₂ X Y (D ::ₘ Γ) d₁', by simp; omega⟩
    | matImpL A B Γ₁ Z d₁ d₂ =>
      simp only [height_matImpL] at hd; rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) (SeqForm.matImp A B) d₁ le_rfl
        obtain ⟨d₂', hd₂'⟩ :=
          (d₂.cast (Multiset.cons_swap B.toSeqForm (SeqForm.matImp A B) Γ) rfl).invMatImpL_right
        obtain ⟨d₂'', hd₂''⟩ := ih d₂.height (by omega) B.toSeqForm d₂' (by simpa using hd₂')
        simp only [height_cast] at hd₂' hd₂''
        exact ⟨matImpL A B Γ Z d₁' d₂'', by simp; omega⟩
      · obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D
          (d₁.cast (by rw [Multiset.cons_swap (SeqForm.matImp A B) D,
            Multiset.cons_swap (SeqForm.matImp A B) D]) rfl) (by simp)
        obtain ⟨d₂', hd₂'⟩ := ih d₂.height (by omega) D
          (d₂.cast (by rw [Multiset.cons_swap B.toSeqForm D,
            Multiset.cons_swap B.toSeqForm D]) rfl) (by simp)
        simp only [height_cast] at hd₁' hd₂'
        exact ⟨(matImpL A B (D ::ₘ v) Z
          (d₁'.cast (Multiset.cons_swap D (SeqForm.matImp A B) v) rfl)
          (d₂'.cast (Multiset.cons_swap D B.toSeqForm v) rfl)).cast
          (Multiset.cons_swap (SeqForm.matImp A B) D v) rfl, by simp; omega⟩
    | matImpR A B Γ₁ d₁ =>
      subst hΓ; simp only [height_matImpR] at hd
      obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) D
        (d₁.cast (by rw [Multiset.cons_swap A.toSeqForm D,
          Multiset.cons_swap A.toSeqForm D]) rfl) (by simp)
      simp only [height_cast] at hd₁'
      exact ⟨matImpR A B (D ::ₘ Γ) (d₁'.cast (Multiset.cons_swap D A.toSeqForm Γ) rfl),
        by simp; omega⟩
    | impLR C E A B Γ₁ d₁ =>
      rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
      · exact ⟨impLR C E A B Γ d₁, le_rfl⟩
      · exact ⟨(impLR C E A B (D ::ₘ v) d₁).cast
          (Multiset.cons_swap (SeqForm.imp C E) D v) rfl, by simp⟩
    | impR A B Γ₁ d₁ => subst hΓ; exact ⟨impR A B (D ::ₘ Γ) d₁, le_rfl⟩

/-- Height-preserving left contraction in $\mathsf{GWF^s_{N_2}}$: from
$D, D, \Gamma \Rightarrow Z$ obtain $D, \Gamma \Rightarrow Z$ with at most the same height. -/
theorem contrL (D : SeqForm V) {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (D ::ₘ D ::ₘ Γ) Z) :
    ∃ d' : GWFsDeriv (D ::ₘ Γ) Z, d'.height ≤ d.height :=
  contrL_aux d.height D d le_rfl

/-- Height-preserving multiset left contraction in $\mathsf{GWF^s_{N_2}}$: from
$\Xi, \Xi, \Gamma \Rightarrow Z$ obtain $\Xi, \Gamma \Rightarrow Z$ with at most the same height.
-/
theorem contrLMultiset (Ξ : Multiset (SeqForm V)) {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d : GWFsDeriv (Ξ + (Ξ + Γ)) Z) :
    ∃ d' : GWFsDeriv (Ξ + Γ) Z, d'.height ≤ d.height := by
  induction Ξ using Multiset.induction_on generalizing Γ with
  | empty => refine ⟨d.cast (by simp) rfl, by simp⟩
  | @cons X Ξ ih =>
    obtain ⟨d₁, hd₁⟩ := ih (d.cast (by simp only [Multiset.cons_add, Multiset.add_cons] :
      (X ::ₘ Ξ) + ((X ::ₘ Ξ) + Γ) = Ξ + (Ξ + (X ::ₘ X ::ₘ Γ))) rfl)
    obtain ⟨d₂, hd₂⟩ := (d₁.cast (by simp only [Multiset.add_cons] :
      Ξ + (X ::ₘ X ::ₘ Γ) = X ::ₘ X ::ₘ (Ξ + Γ)) rfl).contrL X
    refine ⟨d₂.cast (Multiset.cons_add X Ξ Γ).symm rfl, ?_⟩
    simp only [height_cast] at hd₁ hd₂ ⊢; exact hd₂.trans hd₁

end GWFsDeriv

/-- Height-preserving left contraction for `GWFsProvesAt`. -/
theorem GWFsProvesAt.contrL {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n (D ::ₘ D ::ₘ Γ) Z) :
    GWFsProvesAt n (D ::ₘ Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.contrL D; ⟨d', hd'.trans hd⟩

/-- Height-preserving multiset left contraction for `GWFsProvesAt`. -/
theorem GWFsProvesAt.contrLMultiset {V : Type u} (Ξ : Multiset (SeqForm V)) {n : ℕ}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProvesAt n (Ξ + (Ξ + Γ)) Z) :
    GWFsProvesAt n (Ξ + Γ) Z :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.contrLMultiset Ξ; ⟨d', hd'.trans hd⟩

/-- Left contraction for `GWFsProves`. -/
theorem GWFsProves.contrL {V : Type u} (D : SeqForm V)
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProves (D ::ₘ D ::ₘ Γ) Z) :
    GWFsProves (D ::ₘ Γ) Z :=
  h.elim fun d ↦ let ⟨d', _⟩ := d.contrL D; ⟨d'⟩

/-- Multiset left contraction for `GWFsProves`. -/
theorem GWFsProves.contrLMultiset {V : Type u} (Ξ : Multiset (SeqForm V))
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (h : GWFsProves (Ξ + (Ξ + Γ)) Z) :
    GWFsProves (Ξ + Γ) Z :=
  h.elim fun d ↦ let ⟨d', _⟩ := d.contrLMultiset Ξ; ⟨d'⟩

/-! ### Cut Admissibility in $\mathsf{GWF^s_{N_2}}$ -/

namespace GWFsDeriv

variable {V : Type u}

private theorem cut_right_aux (D : SeqForm V)
    (hnotvar : ∀ p : V, D ≠ .var p) (hnotbot : D ≠ .bot)
    (h : ℕ) {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d₁ : GWFsDeriv Γ D)
    (ih_h : ∀ h' < h, ∀ {Γ₁ Γ'₁ : Multiset (SeqForm V)} {Z₁ : SeqForm V}
      (d₁' : GWFsDeriv Γ₁ D) (d₂' : GWFsDeriv (D ::ₘ Γ'₁) Z₁),
      d₁'.height + d₂'.height ≤ h' → Nonempty (GWFsDeriv (Γ₁ + Γ'₁) Z₁)) :
    ∀ {Γ'₀ : Multiset (SeqForm V)} (d₂ : GWFsDeriv Γ'₀ Z) {Γ' : Multiset (SeqForm V)},
      Γ'₀ = D ::ₘ Γ' → d₁.height + d₂.height ≤ h →
      (∀ (X Y : SeqForm V) (Γ'₁ : Multiset (SeqForm V)) (Z₁ : SeqForm V),
        D = X.and Y → Γ' = Γ'₁ → GWFsDeriv (X ::ₘ Y ::ₘ Γ'₁) Z₁ →
        Nonempty (GWFsDeriv (Γ + Γ'₁) Z₁)) →
      (∀ (X Y : SeqForm V) (Γ'₁ : Multiset (SeqForm V)) (Z₁ : SeqForm V),
        D = X.or Y → Γ' = Γ'₁ → GWFsDeriv (X ::ₘ Γ'₁) Z₁ → GWFsDeriv (Y ::ₘ Γ'₁) Z₁ →
        Nonempty (GWFsDeriv (Γ + Γ'₁) Z₁)) →
      (∀ (A B : WFForm V) (Γ'₁ : Multiset (SeqForm V)) (Z₁ : SeqForm V)
        (d₂₁ : GWFsDeriv (SeqForm.matImp A B ::ₘ Γ'₁) A.toSeqForm),
        D = SeqForm.matImp A B → Γ' = Γ'₁ →
        (∀ h' ≤ d₁.height + d₂₁.height,
          ∀ {Γ₂ Γ'₂ : Multiset (SeqForm V)} {Z₂ : SeqForm V}
          (d₁' : GWFsDeriv Γ₂ D) (d₂' : GWFsDeriv (D ::ₘ Γ'₂) Z₂),
          d₁'.height + d₂'.height ≤ h' → Nonempty (GWFsDeriv (Γ₂ + Γ'₂) Z₂)) →
        GWFsDeriv (B.toSeqForm ::ₘ Γ'₁) Z₁ → Nonempty (GWFsDeriv (Γ + Γ'₁) Z₁)) →
      (∀ (C E A' B' : WFForm V) (Γ'₁ : Multiset (SeqForm V)),
        D = SeqForm.imp C E → Γ' = Γ'₁ →
        GWFsDeriv (SeqForm.matImp C E ::ₘ A'.toSeqForm ::ₘ ∅) B'.toSeqForm →
        Nonempty (GWFsDeriv (Γ + Γ'₁) (SeqForm.imp A' B'))) →
      Nonempty (GWFsDeriv (Γ + Γ') Z) := by
  intro Γ'₀ d₂
  cases d₂ with
  | id p Γ'₁ =>
    intro Γ' hΓ' _ _ _ _ _; obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne (hnotvar p).symm hΓ'
    exact ⟨(id p (Γ + v)).cast (Multiset.add_cons (.var p) Γ v).symm rfl⟩
  | botL Γ'₁ Z =>
    intro Γ' hΓ' _ _ _ _ _; obtain ⟨v, rfl, rfl⟩ := cons_eq_cons_of_ne hnotbot.symm hΓ'
    exact ⟨(botL (Γ + v) Z).cast (Multiset.add_cons .bot Γ v).symm rfl⟩
  | andL X Y Γ'₁ Z d₂₀ =>
    intro Γ' hΓ' hd h_and _ _ _; simp only [height_andL] at hd
    rcases cons_eq_cons_cases hΓ' with ⟨hEq, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact h_and X Y Γ'₁ Z hEq.symm rfl d₂₀
    · obtain ⟨d'⟩ := ih_h (d₁.height + d₂₀.height) (by omega)
        d₁ (d₂₀.cast (cons_cons_swap X Y D v) rfl) (by simp)
      exact ⟨(andL X Y (Γ + v) Z (d'.cast (by simp only [Multiset.add_cons]) rfl)).cast
        (Multiset.add_cons (X.and Y) Γ v).symm rfl⟩
  | andR X Y Γ'₁ d₂₁ d₂₂ =>
    intro Γ' hΓ' hd _ _ _ _; subst hΓ'; simp only [height_andR] at hd
    obtain ⟨d₁'⟩ := ih_h (d₁.height + d₂₁.height) (by omega) d₁ d₂₁ le_rfl
    obtain ⟨d₂'⟩ := ih_h (d₁.height + d₂₂.height) (by omega) d₁ d₂₂ le_rfl
    exact ⟨andR X Y (Γ + Γ') d₁' d₂'⟩
  | orL X Y Γ'₁ Z d₂₁ d₂₂ =>
    intro Γ' hΓ' hd _ h_or _ _; simp only [height_orL] at hd
    rcases cons_eq_cons_cases hΓ' with ⟨hEq, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact h_or X Y Γ'₁ Z hEq.symm rfl d₂₁ d₂₂
    · obtain ⟨d₁'⟩ := ih_h (d₁.height + d₂₁.height) (by omega)
        d₁ (d₂₁.cast (Multiset.cons_swap X D v) rfl) (by simp)
      obtain ⟨d₂'⟩ := ih_h (d₁.height + d₂₂.height) (by omega)
        d₁ (d₂₂.cast (Multiset.cons_swap Y D v) rfl) (by simp)
      exact ⟨(orL X Y (Γ + v) Z (d₁'.cast (Multiset.add_cons X Γ v) rfl)
        (d₂'.cast (Multiset.add_cons Y Γ v) rfl)).cast
        (Multiset.add_cons (X.or Y) Γ v).symm rfl⟩
  | orR₁ X Y Γ'₁ d₂₀ =>
    intro Γ' hΓ' hd _ _ _ _; subst hΓ'; simp only [height_orR₁] at hd
    obtain ⟨d'⟩ := ih_h (d₁.height + d₂₀.height) (by omega) d₁ d₂₀ le_rfl
    exact ⟨orR₁ X Y (Γ + Γ') d'⟩
  | orR₂ X Y Γ'₁ d₂₀ =>
    intro Γ' hΓ' hd _ _ _ _; subst hΓ'; simp only [height_orR₂] at hd
    obtain ⟨d'⟩ := ih_h (d₁.height + d₂₀.height) (by omega) d₁ d₂₀ le_rfl
    exact ⟨orR₂ X Y (Γ + Γ') d'⟩
  | matImpL A B Γ'₁ Z d₂₁ d₂₂ =>
    intro Γ' hΓ' hd _ _ h_matImp _; simp only [height_matImpL] at hd
    rcases cons_eq_cons_cases hΓ' with ⟨hEq, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact h_matImp A B Γ'₁ Z d₂₁ hEq.symm rfl (fun h' hh' ↦ ih_h h' (by omega)) d₂₂
    · obtain ⟨d₁'⟩ := ih_h (d₁.height + d₂₁.height) (by omega)
        d₁ (d₂₁.cast (Multiset.cons_swap (SeqForm.matImp A B) D v) rfl) (by simp)
      obtain ⟨d₂'⟩ := ih_h (d₁.height + d₂₂.height) (by omega)
        d₁ (d₂₂.cast (Multiset.cons_swap B.toSeqForm D v) rfl) (by simp)
      exact ⟨(matImpL A B (Γ + v) Z
        (d₁'.cast (Multiset.add_cons (SeqForm.matImp A B) Γ v) rfl)
        (d₂'.cast (Multiset.add_cons B.toSeqForm Γ v) rfl)).cast
        (Multiset.add_cons (SeqForm.matImp A B) Γ v).symm rfl⟩
  | matImpR A B Γ'₁ d₂₀ =>
    intro Γ' hΓ' hd _ _ _ _; subst hΓ'; simp only [height_matImpR] at hd
    obtain ⟨d'⟩ := ih_h (d₁.height + d₂₀.height) (by omega)
      d₁ (d₂₀.cast (Multiset.cons_swap A.toSeqForm D Γ') rfl) (by simp)
    exact ⟨matImpR A B (Γ + Γ') (d'.cast (Multiset.add_cons A.toSeqForm Γ Γ') rfl)⟩
  | impLR C E A' B' Γ'₁ d₂₀ =>
    intro Γ' hΓ' _ _ _ _ h_imp
    rcases cons_eq_cons_cases hΓ' with ⟨hEq, rfl⟩ | ⟨v, _, hΓ'v⟩
    · exact h_imp C E A' B' Γ'₁ hEq.symm rfl d₂₀
    · exact ⟨(impLR C E A' B' (Γ + v) d₂₀).cast
        ((Multiset.add_cons (SeqForm.imp C E) Γ v).symm.trans
          (congrArg (Γ + ·) hΓ'v).symm) rfl⟩
  | impR A' B' Γ'₁ d₂₀ => intro Γ' hΓ' _ _ _ _ _; subst hΓ'; exact ⟨impR A' B' (Γ + Γ') d₂₀⟩

private theorem cut_aux : ∀ (w : ℕ) (D : SeqForm V), D.weight ≤ w →
    ∀ (h : ℕ) {Γ Γ' : Multiset (SeqForm V)} {Z : SeqForm V}
      (d₁ : GWFsDeriv Γ D) (d₂ : GWFsDeriv (D ::ₘ Γ') Z),
      d₁.height + d₂.height ≤ h → Nonempty (GWFsDeriv (Γ + Γ') Z) := by
  intro w; induction w using Nat.strong_induction_on with
  | ind w ih_w =>
    intro D hw h; induction h using Nat.strong_induction_on with
    | ind h ih_h =>
      intro Γ Γ' Z d₁ d₂ hd; cases d₁ with
      | id p Γ₀ => exact ⟨(d₂.weakenLMultiset Γ₀).cast (by simp [add_comm]) rfl⟩
      | botL Γ₀ D₀ => exact ⟨(botL (Γ₀ + Γ') Z).cast (Multiset.cons_add .bot Γ₀ Γ').symm rfl⟩
      | andL X Y Γ₀ D₀ d₁₀ =>
        simp only [height_andL] at hd
        obtain ⟨d'⟩ := ih_h (d₁₀.height + d₂.height) (by omega) d₁₀ d₂ le_rfl
        exact ⟨(andL X Y (Γ₀ + Γ') Z (d'.cast (by simp only [Multiset.cons_add]) rfl)).cast
          (Multiset.cons_add (X.and Y) Γ₀ Γ').symm rfl⟩
      | orL X Y Γ₀ D₀ d₁₁ d₁₂ =>
        simp only [height_orL] at hd
        obtain ⟨d₁'⟩ := ih_h (d₁₁.height + d₂.height) (by omega) d₁₁ d₂ le_rfl
        obtain ⟨d₂'⟩ := ih_h (d₁₂.height + d₂.height) (by omega) d₁₂ d₂ le_rfl
        exact ⟨(orL X Y (Γ₀ + Γ') Z (d₁'.cast (Multiset.cons_add X Γ₀ Γ') rfl)
          (d₂'.cast (Multiset.cons_add Y Γ₀ Γ') rfl)).cast
          (Multiset.cons_add (X.or Y) Γ₀ Γ').symm rfl⟩
      | matImpL A B Γ₀ D₀ d₁₁ d₁₂ =>
        simp only [height_matImpL] at hd
        obtain ⟨d₂'⟩ := ih_h (d₁₂.height + d₂.height) (by omega) d₁₂ d₂ le_rfl
        exact ⟨(matImpL A B (Γ₀ + Γ') Z
          ((d₁₁.weakenLMultiset Γ').cast (by simp [add_comm]) rfl)
          (d₂'.cast (Multiset.cons_add B.toSeqForm Γ₀ Γ') rfl)).cast
          (Multiset.cons_add (SeqForm.matImp A B) Γ₀ Γ').symm rfl⟩
      | andR X Y Γ d₁₁ d₁₂ =>
        simp only [SeqForm.weight_and] at hw
        refine cut_right_aux (X.and Y) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (andR X Y Γ d₁₁ d₁₂) ih_h d₂ rfl hd ?_
          (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ _ hEq ↦ by cases hEq)
          (fun _ _ _ _ _ hEq ↦ by cases hEq)
        intro X₀ Y₀ Γ'₁ Z₁ hEq hΓ'eq d₂₀; obtain ⟨rfl, rfl⟩ := SeqForm.and.inj hEq; subst hΓ'eq
        obtain ⟨d₃⟩ := ih_w X.weight (by omega) X le_rfl (d₁₁.height + d₂₀.height) d₁₁ d₂₀ le_rfl
        obtain ⟨d₄⟩ := ih_w Y.weight (by omega) Y le_rfl
          (d₁₂.height + (d₃.cast (Multiset.add_cons Y Γ Γ') rfl).height)
          d₁₂ (d₃.cast (Multiset.add_cons Y Γ Γ') rfl) le_rfl
        obtain ⟨d₅, _⟩ := d₄.contrLMultiset Γ; exact ⟨d₅⟩
      | orR₁ X Y Γ d₁₀ =>
        simp only [SeqForm.weight_or] at hw
        refine cut_right_aux (X.or Y) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (orR₁ X Y Γ d₁₀) ih_h d₂ rfl hd (fun _ _ _ _ hEq ↦ by cases hEq) ?_
          (fun _ _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ _ hEq ↦ by cases hEq)
        intro X₀ Y₀ Γ'₁ Z₁ hEq hΓ'eq d₂₁ _; obtain ⟨rfl, rfl⟩ := SeqForm.or.inj hEq; subst hΓ'eq
        exact ih_w X.weight (by omega) X le_rfl (d₁₀.height + d₂₁.height) d₁₀ d₂₁ le_rfl
      | orR₂ X Y Γ d₁₀ =>
        simp only [SeqForm.weight_or] at hw
        refine cut_right_aux (X.or Y) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (orR₂ X Y Γ d₁₀) ih_h d₂ rfl hd (fun _ _ _ _ hEq ↦ by cases hEq) ?_
          (fun _ _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ _ hEq ↦ by cases hEq)
        intro X₀ Y₀ Γ'₁ Z₁ hEq hΓ'eq _ d₂₂; obtain ⟨rfl, rfl⟩ := SeqForm.or.inj hEq; subst hΓ'eq
        exact ih_w Y.weight (by omega) Y le_rfl (d₁₀.height + d₂₂.height) d₁₀ d₂₂ le_rfl
      | matImpR A B Γ d₁₀ =>
        simp only [SeqForm.weight_matImp] at hw
        refine cut_right_aux (SeqForm.matImp A B) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (matImpR A B Γ d₁₀) ih_h d₂ rfl hd
          (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ hEq ↦ by cases hEq) ?_
          (fun _ _ _ _ _ hEq ↦ by cases hEq)
        intro A₀ B₀ Γ'₁ Z₁ d₂₁ hEq hΓ'eq ih_sub d₂₂
        obtain ⟨rfl, rfl⟩ := SeqForm.matImp.inj hEq; subst hΓ'eq
        let d₁' := matImpR A B Γ d₁₀
        obtain ⟨d₃⟩ := ih_sub (d₁'.height + d₂₁.height) le_rfl d₁' d₂₁ le_rfl
        obtain ⟨d₄⟩ := ih_w A.toSeqForm.weight (by simp; omega) A.toSeqForm le_rfl
          (d₃.height + d₁₀.height) d₃ d₁₀ le_rfl
        obtain ⟨d₅⟩ := ih_w B.toSeqForm.weight (by simp; omega) B.toSeqForm le_rfl
          (d₄.height + d₂₂.height) d₄ d₂₂ le_rfl
        obtain ⟨d₆, _⟩ := (d₅.cast (by ac_rfl : (Γ + Γ') + Γ + Γ' =
          Γ + (Γ + (Γ' + Γ'))) rfl).contrLMultiset Γ
        obtain ⟨d₇, _⟩ := (d₆.cast (by ac_rfl : Γ + (Γ' + Γ') =
          Γ' + (Γ' + Γ)) rfl).contrLMultiset Γ'
        exact ⟨d₇.cast (Multiset.add_comm Γ' Γ) rfl⟩
      | impLR C E A B Γ₀ d₁₀ =>
        simp only [SeqForm.weight_imp] at hw
        refine cut_right_aux (SeqForm.imp A B) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (impLR C E A B Γ₀ d₁₀) ih_h d₂ rfl hd (fun _ _ _ _ hEq ↦ by cases hEq)
          (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ _ hEq ↦ by cases hEq) ?_
        intro C' E' A' B' Γ'₁ hEq hΓ'eq d₂₀; obtain ⟨rfl, rfl⟩ := SeqForm.imp.inj hEq; subst hΓ'eq
        let d_mat : GWFsDeriv (SeqForm.matImp C E ::ₘ ∅) (SeqForm.matImp A B) :=
          matImpR A B (SeqForm.matImp C E ::ₘ ∅)
            (d₁₀.cast (Multiset.cons_swap (SeqForm.matImp C E) A.toSeqForm ∅) rfl)
        obtain ⟨d₃⟩ := ih_w (SeqForm.matImp A B).weight (by simp; omega)
          (SeqForm.matImp A B) le_rfl (d_mat.height + d₂₀.height) d_mat d₂₀ le_rfl
        exact ⟨(impLR C E A' B' (Γ₀ + Γ') (d₃.cast (by simp) rfl)).cast
          (Multiset.cons_add (SeqForm.imp C E) Γ₀ Γ').symm rfl⟩
      | impR A B Γ d₁₀ =>
        simp only [SeqForm.weight_imp] at hw
        refine cut_right_aux (SeqForm.imp A B) (by rintro p ⟨⟩) (by rintro ⟨⟩)
          h (impR A B Γ d₁₀) ih_h d₂ rfl hd (fun _ _ _ _ hEq ↦ by cases hEq)
          (fun _ _ _ _ hEq ↦ by cases hEq) (fun _ _ _ _ _ hEq ↦ by cases hEq) ?_
        intro C' E' A' B' Γ'₁ hEq hΓ'eq d₂₀; obtain ⟨rfl, rfl⟩ := SeqForm.imp.inj hEq; subst hΓ'eq
        let d_mat : GWFsDeriv ∅ (SeqForm.matImp A B) := matImpR A B ∅ d₁₀
        obtain ⟨d₃⟩ := ih_w (SeqForm.matImp A B).weight (by simp; omega)
          (SeqForm.matImp A B) le_rfl (d_mat.height + d₂₀.height) d_mat d₂₀ le_rfl
        exact ⟨impR A' B' (Γ + Γ') (d₃.cast (zero_add _) rfl)⟩

/-- Admissibility of the cut rule in $\mathsf{GWF^s_{N_2}}$: from derivations of
$\Gamma \Rightarrow D$ and $D, \Gamma' \Rightarrow Z$, there exists a derivation of
$\Gamma, \Gamma' \Rightarrow Z$. -/
theorem cut (D : SeqForm V) {Γ Γ' : Multiset (SeqForm V)} {Z : SeqForm V}
    (d₁ : GWFsDeriv Γ D) (d₂ : GWFsDeriv (D ::ₘ Γ') Z) :
    Nonempty (GWFsDeriv (Γ + Γ') Z) :=
  cut_aux D.weight D le_rfl (d₁.height + d₂.height) d₁ d₂ le_rfl

/-- Admissibility of singleton-context cut in $\mathsf{GWF^s_{N_2}}$: from derivations of
$\Gamma \Rightarrow D$ and $D \Rightarrow Z$, there exists a derivation of
$\Gamma \Rightarrow Z$. -/
theorem cut_singleton (D : SeqForm V) {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (d₁ : GWFsDeriv Γ D) (d₂ : GWFsDeriv (D ::ₘ ∅) Z) :
    Nonempty (GWFsDeriv Γ Z) := by simpa using d₁.cut D d₂

end GWFsDeriv

/-- Admissibility of the cut rule for `GWFsProves`: from $\vdash \Gamma \Rightarrow D$ and
$\vdash D, \Gamma' \Rightarrow Z$, derive $\vdash \Gamma, \Gamma' \Rightarrow Z$. -/
theorem GWFsProves.cut {V : Type u} (D : SeqForm V) {Γ Γ' : Multiset (SeqForm V)}
    {Z : SeqForm V} (h₁ : GWFsProves Γ D) (h₂ : GWFsProves (D ::ₘ Γ') Z) :
    GWFsProves (Γ + Γ') Z :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ d₁.cut D d₂

/-- Admissibility of singleton-context cut for `GWFsProves`: from $\vdash \Gamma \Rightarrow D$
and $\vdash D \Rightarrow Z$, derive $\vdash \Gamma \Rightarrow Z$. -/
theorem GWFsProves.cut_singleton {V : Type u} (D : SeqForm V) {Γ : Multiset (SeqForm V)}
    {Z : SeqForm V} (h₁ : GWFsProves Γ D) (h₂ : GWFsProves (D ::ₘ ∅) Z) :
    GWFsProves Γ Z :=
  h₁.elim fun d₁ ↦ h₂.elim fun d₂ ↦ d₁.cut_singleton D d₂

/-! ### Disjunction Property in $\mathsf{GWF^s_{N_2}}$ and Equivalence with $\mathsf{GWF_{N_2}}$ -/

private theorem gwfsProves_or_empty_aux {V : Type u} {X Y : SeqForm V}
    {Γ : Multiset (SeqForm V)} {Z : SeqForm V} (d : GWFsDeriv Γ Z) :
    Γ = 0 → Z = X.or Y → GWFsProves 0 X ∨ GWFsProves 0 Y := by
  cases d with
  | orR₁ _ _ _ d₁ => intro hΓ hZ; subst hΓ; obtain ⟨rfl, _⟩ := SeqForm.or.inj hZ; exact Or.inl ⟨d₁⟩
  | orR₂ _ _ _ d₁ => intro hΓ hZ; subst hΓ; obtain ⟨_, rfl⟩ := SeqForm.or.inj hZ; exact Or.inr ⟨d₁⟩
  | _ => intro hΓ hZ; first | exact False.elim (Multiset.cons_ne_zero hΓ) | cases hZ

/-- Disjunction property for $\mathsf{GWF^s_{N_2}}$: $\vdash \Rightarrow X \vee Y$ holds if
and only if $\vdash \Rightarrow X$ or $\vdash \Rightarrow Y$. -/
theorem gwfsProves_or_iff {V : Type u} (X Y : SeqForm V) :
    GWFsProves 0 (X.or Y) ↔ GWFsProves 0 X ∨ GWFsProves 0 Y := by
  constructor
  · rintro ⟨d⟩; exact gwfsProves_or_empty_aux d rfl rfl
  · rintro (h | h)
    · obtain ⟨d⟩ := h; exact ⟨GWFsDeriv.orR₁ X Y 0 d⟩
    · obtain ⟨d⟩ := h; exact ⟨GWFsDeriv.orR₂ X Y 0 d⟩

private theorem gwfDeriv_of_gwfsDeriv {V : Type u} {Γ : Multiset (SeqForm V)} {X : SeqForm V}
    (d : GWFsDeriv Γ X) : ∃ d' : GWFDeriv Γ (X ::ₘ ∅), d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ => exact ⟨GWFDeriv.id p Γ₀ ∅, le_rfl⟩
  | botL Γ₀ X₀ => exact ⟨GWFDeriv.botL Γ₀ (X₀ ::ₘ ∅), le_rfl⟩
  | andL X₀ Y₀ Γ₀ Z₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih; exact ⟨GWFDeriv.andL X₀ Y₀ Γ₀ (Z₀ ::ₘ ∅) d₁', by simp; omega⟩
  | andR X₀ Y₀ Γ₀ _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁; obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨GWFDeriv.andR X₀ Y₀ Γ₀ ∅ d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Z₀ _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁; obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨GWFDeriv.orL X₀ Y₀ Γ₀ (Z₀ ::ₘ ∅) d₁' d₂', by simp; omega⟩
  | orR₁ X₀ Y₀ Γ₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
    exact ⟨GWFDeriv.orR X₀ Y₀ Γ₀ ∅ ((d₁'.weakenR Y₀).cast rfl (Multiset.cons_swap Y₀ X₀ ∅)),
      by simp; omega⟩
  | orR₂ X₀ Y₀ Γ₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
    have h1 : (d₁'.weakenR X₀).height = d₁'.height := GWFDeriv.height_weakenR X₀ d₁'
    exact ⟨GWFDeriv.orR X₀ Y₀ Γ₀ ∅ (d₁'.weakenR X₀), by simp; omega⟩
  | matImpL A B Γ₀ Z₀ _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁; obtain ⟨d₁'', hd₁''⟩ := d₁'.invMatImpL_left
    obtain ⟨d₁''', hd₁'''⟩ := d₁''.contrR A.toSeqForm; obtain ⟨d₂', hd₂'⟩ := ih₂
    exact ⟨GWFDeriv.matImpL A B Γ₀ (Z₀ ::ₘ ∅)
      ((d₁'''.weakenR Z₀).cast rfl (Multiset.cons_swap Z₀ A.toSeqForm ∅)) d₂', by simp; omega⟩
  | matImpR A B Γ₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih; exact ⟨GWFDeriv.matImpR A B Γ₀ ∅ d₁', by simp; omega⟩
  | impLR C D A B Γ₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih; exact ⟨GWFDeriv.impLR C D A B Γ₀ ∅ d₁', by simp; omega⟩
  | impR A B Γ₀ _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih; exact ⟨GWFDeriv.impR A B Γ₀ ∅ d₁', by simp; omega⟩

/-- Height-preserving translation from $\mathsf{GWF^s_{N_2}}$ to $\mathsf{GWF_{N_2}}$:
if $\vdash_n \Gamma \Rightarrow X$ in $\mathsf{GWF^s_{N_2}}$, then $\vdash_n \Gamma \Rightarrow X$
in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProvesAt_of_gwfsProvesAt {V : Type u} {n : ℕ} {Γ : Multiset (SeqForm V)}
    {X : SeqForm V} (h : GWFsProvesAt n Γ X) : GWFProvesAt n Γ (X ::ₘ ∅) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := gwfDeriv_of_gwfsDeriv d; ⟨d', hd'.trans hd⟩

/-- Translation from $\mathsf{GWF^s_{N_2}}$ to $\mathsf{GWF_{N_2}}$:
if $\vdash \Gamma \Rightarrow X$ in $\mathsf{GWF^s_{N_2}}$, then $\vdash \Gamma \Rightarrow X$
in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProves_of_gwfsProves {V : Type u} {Γ : Multiset (SeqForm V)} {X : SeqForm V}
    (h : GWFsProves Γ X) : GWFProves Γ (X ::ₘ ∅) :=
  h.elim fun d ↦ let ⟨d', _⟩ := gwfDeriv_of_gwfsDeriv d; ⟨d'⟩

private theorem gwfsProves_toSeqForm_disjList_of_mem {V : Type u}
    {A : WFForm V} {l : List (WFForm V)} (h : A ∈ l) :
    GWFsProves (A.toSeqForm ::ₘ ∅) (WFForm.disjList l).toSeqForm := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x tl ih =>
    cases tl with
    | nil => rcases List.mem_singleton.mp h with rfl; exact gwfsProves_idGeneral A.toSeqForm ∅
    | cons y tl' =>
      rw [WFForm.disjList_cons_cons, WFForm.toSeqForm_or]
      rcases List.mem_cons.mp h with rfl | htl
      · exact ⟨GWFsDeriv.orR₁ A.toSeqForm (WFForm.disjList (y :: tl')).toSeqForm
          (A.toSeqForm ::ₘ ∅) (GWFsDeriv.idGeneral A.toSeqForm ∅)⟩
      · obtain ⟨d⟩ := ih htl
        exact ⟨GWFsDeriv.orR₂ x.toSeqForm (WFForm.disjList (y :: tl')).toSeqForm
          (A.toSeqForm ::ₘ ∅) d⟩

private theorem gwfsProves_disjList_of_forall {V : Type u}
    {l : List (WFForm V)} {Z : SeqForm V}
    (h : ∀ A ∈ l, GWFsProves (A.toSeqForm ::ₘ ∅) Z) :
    GWFsProves ((WFForm.disjList l).toSeqForm ::ₘ ∅) Z := by
  induction l with
  | nil => exact ⟨GWFsDeriv.botL ∅ Z⟩
  | cons x tl ih =>
    cases tl with
    | nil => exact h x List.mem_cons_self
    | cons y tl' =>
      rw [WFForm.disjList_cons_cons, WFForm.toSeqForm_or]
      obtain ⟨d₁⟩ := h x List.mem_cons_self
      obtain ⟨d₂⟩ := ih (fun A hA ↦ h A (List.mem_cons_of_mem x hA))
      exact ⟨GWFsDeriv.orL x.toSeqForm (WFForm.disjList (y :: tl')).toSeqForm ∅ Z d₁ d₂⟩

private theorem gwfsProves_toSeqForm_disjMultiset_of_mem {V : Type u}
    {A : WFForm V} {Δ : Multiset (WFForm V)} (h : A ∈ Δ) :
    GWFsProves (A.toSeqForm ::ₘ ∅) (WFForm.disjMultiset Δ).toSeqForm :=
  gwfsProves_toSeqForm_disjList_of_mem (Multiset.mem_toList.mpr h)

private theorem gwfsProves_disjMultiset_of_forall {V : Type u}
    {Δ : Multiset (WFForm V)} {Z : SeqForm V}
    (h : ∀ A ∈ Δ, GWFsProves (A.toSeqForm ::ₘ ∅) Z) :
    GWFsProves ((WFForm.disjMultiset Δ).toSeqForm ::ₘ ∅) Z :=
  gwfsProves_disjList_of_forall (fun A hA ↦ h A (Multiset.mem_toList.mp hA))

private theorem gwfsProves_disjMultiset_cons_elim {V : Type u}
    (A : WFForm V) (Δ : Multiset (WFForm V)) :
    GWFsProves ((WFForm.disjMultiset (A ::ₘ Δ)).toSeqForm ::ₘ ∅)
      (A.toSeqForm.or (WFForm.disjMultiset Δ).toSeqForm) := by
  refine gwfsProves_disjMultiset_of_forall (fun C hC ↦ ?_)
  rcases Multiset.mem_cons.mp hC with rfl | hΔ
  · exact ⟨GWFsDeriv.orR₁ C.toSeqForm (WFForm.disjMultiset Δ).toSeqForm
      (C.toSeqForm ::ₘ ∅) (GWFsDeriv.idGeneral C.toSeqForm ∅)⟩
  · obtain ⟨d⟩ := gwfsProves_toSeqForm_disjMultiset_of_mem hΔ
    exact ⟨GWFsDeriv.orR₂ A.toSeqForm (WFForm.disjMultiset Δ).toSeqForm (C.toSeqForm ::ₘ ∅) d⟩

private theorem gwfsProves_or_disjMultiset_intro {V : Type u}
    (A : WFForm V) (Δ : Multiset (WFForm V)) :
    GWFsProves ((A.toSeqForm.or (WFForm.disjMultiset Δ).toSeqForm) ::ₘ ∅)
      (WFForm.disjMultiset (A ::ₘ Δ)).toSeqForm := by
  obtain ⟨d₁⟩ := gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons_self A Δ)
  obtain ⟨d₂⟩ := gwfsProves_disjMultiset_of_forall (Δ := Δ) (fun C hC ↦
    gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons.mpr (Or.inr hC)))
  exact ⟨GWFsDeriv.orL A.toSeqForm (WFForm.disjMultiset Δ).toSeqForm ∅ _ d₁ d₂⟩

private theorem gwfsProves_and_or_of_or_and_or {V : Type u}
    {Γ : Multiset (SeqForm V)} {X Y Z : SeqForm V}
    (h₁ : GWFsProves Γ (X.or Z)) (h₂ : GWFsProves Γ (Y.or Z)) :
    GWFsProves Γ ((X.and Y).or Z) := by
  have d_xy : GWFsDeriv (Y ::ₘ X ::ₘ ∅) ((X.and Y).or Z) :=
    GWFsDeriv.orR₁ (X.and Y) Z (Y ::ₘ X ::ₘ ∅) (GWFsDeriv.andR X Y (Y ::ₘ X ::ₘ ∅)
      ((GWFsDeriv.idGeneral X (Y ::ₘ ∅)).cast (Multiset.cons_swap X Y ∅) rfl)
      (GWFsDeriv.idGeneral Y (X ::ₘ ∅)))
  have d_x : GWFsDeriv (X ::ₘ (Y.or Z) ::ₘ ∅) ((X.and Y).or Z) :=
    (GWFsDeriv.orL Y Z (X ::ₘ ∅) ((X.and Y).or Z) d_xy
      (GWFsDeriv.orR₂ (X.and Y) Z (Z ::ₘ X ::ₘ ∅) (GWFsDeriv.idGeneral Z (X ::ₘ ∅)))).cast
      (Multiset.cons_swap (Y.or Z) X ∅) rfl
  have d_mid : GWFsDeriv ((X.or Z) ::ₘ (Y.or Z) ::ₘ ∅) ((X.and Y).or Z) :=
    GWFsDeriv.orL X Z ((Y.or Z) ::ₘ ∅) ((X.and Y).or Z) d_x
      (GWFsDeriv.orR₂ (X.and Y) Z (Z ::ₘ (Y.or Z) ::ₘ ∅) (GWFsDeriv.idGeneral Z ((Y.or Z) ::ₘ ∅)))
  obtain ⟨d₃⟩ := h₁.cut (X.or Z) ⟨d_mid⟩
  obtain ⟨d₄⟩ := h₂.cut (Y.or Z) ⟨d₃.cast (by rw [add_comm]; exact Multiset.singleton_add _ Γ) rfl⟩
  obtain ⟨d₅, _⟩ := (d₄.cast (by simp : Γ + Γ = Γ + (Γ + 0)) rfl).contrLMultiset Γ
  exact ⟨d₅.cast (by simp) rfl⟩

private theorem gwfsProves_matImpL_or {V : Type u}
    {A B : WFForm V} {Γ : Multiset (SeqForm V)} {Z : SeqForm V}
    (h₁ : GWFsProves Γ (A.toSeqForm.or Z)) (h₂ : GWFsProves (B.toSeqForm ::ₘ Γ) Z) :
    GWFsProves (SeqForm.matImp A B ::ₘ Γ) Z := by
  obtain ⟨d₁⟩ := h₁; obtain ⟨d₂⟩ := h₂
  have d_left : GWFsDeriv (A.toSeqForm ::ₘ SeqForm.matImp A B ::ₘ Γ) Z :=
    (GWFsDeriv.matImpL A B (A.toSeqForm ::ₘ Γ) Z
      ((GWFsDeriv.idGeneral A.toSeqForm (SeqForm.matImp A B ::ₘ Γ)).cast
        (Multiset.cons_swap A.toSeqForm (SeqForm.matImp A B) Γ) rfl)
      ((d₂.weakenL A.toSeqForm).cast (Multiset.cons_swap A.toSeqForm B.toSeqForm Γ) rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A B) A.toSeqForm Γ) rfl
  have d_mid : GWFsDeriv ((A.toSeqForm.or Z) ::ₘ SeqForm.matImp A B ::ₘ Γ) Z :=
    GWFsDeriv.orL A.toSeqForm Z (SeqForm.matImp A B ::ₘ Γ) Z
      d_left (GWFsDeriv.idGeneral Z (SeqForm.matImp A B ::ₘ Γ))
  obtain ⟨d₃⟩ := (d₁.weakenL (SeqForm.matImp A B)).cut (A.toSeqForm.or Z) d_mid
  let Ξ := SeqForm.matImp A B ::ₘ Γ
  obtain ⟨d₄, _⟩ := (d₃.cast (by simp : Ξ + Ξ = Ξ + (Ξ + 0)) rfl).contrLMultiset Ξ
  exact ⟨d₄.cast (by simp [Ξ]) rfl⟩

private lemma exists_cons_of_map_eq_cons {V : Type u} {Γ : Multiset (WFForm V)}
    {X : SeqForm V} {Γ₁ : Multiset (SeqForm V)} (h : X ::ₘ Γ₁ = Γ.map WFForm.toSeqForm) :
    ∃ A : WFForm V, ∃ Γ' : Multiset (WFForm V),
      Γ = A ::ₘ Γ' ∧ A.toSeqForm = X ∧ Γ₁ = Γ'.map WFForm.toSeqForm := by
  obtain ⟨A, hAΓ, rfl⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self X Γ₁)
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hAΓ
  rw [Multiset.map_cons, Multiset.cons_inj_right] at h; exact ⟨A, Γ', rfl, rfl, h⟩

private theorem gwfsProves_disjMultiset_singleton_elim {V : Type u} (B : WFForm V) :
    GWFsProves ((WFForm.disjMultiset (B ::ₘ ∅)).toSeqForm ::ₘ ∅) B.toSeqForm := by
  refine gwfsProves_disjMultiset_of_forall (fun Z hZ ↦ ?_)
  rcases Multiset.mem_cons.mp hZ with rfl | hfalse
  · exact gwfsProves_idGeneral Z.toSeqForm ∅
  · exact False.elim (Multiset.notMem_zero Z hfalse)

private theorem gwfsProves_disjMultiset_or_cons {V : Type u}
    (A B : WFForm V) (Δ' : Multiset (WFForm V)) :
    GWFsProves ((WFForm.disjMultiset (A ::ₘ B ::ₘ Δ')).toSeqForm ::ₘ ∅)
      (WFForm.disjMultiset (A.or B ::ₘ Δ')).toSeqForm := by
  refine gwfsProves_disjMultiset_of_forall (fun C hC ↦ ?_)
  simp only [Multiset.mem_cons] at hC
  rcases hC with rfl | rfl | hΔ'
  · exact GWFsProves.cut_singleton (C.or B).toSeqForm
      ⟨GWFsDeriv.orR₁ C.toSeqForm B.toSeqForm (C.toSeqForm ::ₘ ∅) (GWFsDeriv.idGeneral _ ∅)⟩
      (gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons_self (C.or B) Δ'))
  · exact GWFsProves.cut_singleton (A.or C).toSeqForm
      ⟨GWFsDeriv.orR₂ A.toSeqForm C.toSeqForm (C.toSeqForm ::ₘ ∅) (GWFsDeriv.idGeneral _ ∅)⟩
      (gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons_self (A.or C) Δ'))
  · exact gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons.mpr (Or.inr hΔ'))

private theorem gwfsProves_imp_disjMultiset {V : Type u} {Γ : Multiset (SeqForm V)}
    {A B : WFForm V} {Ξ Δ₁ : Multiset (SeqForm V)}
    (ih : ∀ {Δ : Multiset (WFForm V)}, B.toSeqForm ::ₘ ∅ = Δ.map WFForm.toSeqForm →
      GWFsProves Ξ (WFForm.disjMultiset Δ).toSeqForm)
    (mk : GWFsDeriv Ξ B.toSeqForm → GWFsDeriv Γ (SeqForm.imp A B))
    {Δ : Multiset (WFForm V)} (hΔ : SeqForm.imp A B ::ₘ Δ₁ = Δ.map WFForm.toSeqForm) :
    GWFsProves Γ (WFForm.disjMultiset Δ).toSeqForm := by
  obtain ⟨G, Δ', rfl, hG, _⟩ := exists_cons_of_map_eq_cons hΔ
  cases G with
  | imp A₀ B₀ =>
    obtain ⟨rfl, rfl⟩ := SeqForm.imp.inj hG
    obtain ⟨d₁'⟩ := (ih (by simp : B₀.toSeqForm ::ₘ ∅ =
      ((B₀ ::ₘ ∅ : Multiset (WFForm V)).map WFForm.toSeqForm))).cut_singleton _
      (gwfsProves_disjMultiset_singleton_elim B₀)
    exact GWFsProves.cut_singleton (SeqForm.imp A₀ B₀) ⟨mk d₁'⟩
      (gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons_self (A₀.imp B₀) Δ'))
  | _ => simp at hG

private theorem gwfsProves_disjMultiset_aux {V : Type u}
    {Γ Δ₀ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ₀) (hnot : ¬ d.UsesMatImpR) :
    ∀ {Δ : Multiset (WFForm V)}, Δ₀ = Δ.map WFForm.toSeqForm →
      GWFsProves Γ (WFForm.disjMultiset Δ).toSeqForm := by
  induction d with
  | id p Γ₁ Δ₁ =>
    intro Δ hΔ; obtain ⟨F, Δ', rfl, hF, _⟩ := exists_cons_of_map_eq_cons hΔ
    cases F with
    | var p' =>
      simp only [WFForm.toSeqForm_var, SeqForm.var.injEq] at hF; subst hF
      exact GWFsProves.cut_singleton (.var p') ⟨GWFsDeriv.id p' Γ₁⟩
        (gwfsProves_toSeqForm_disjMultiset_of_mem (Multiset.mem_cons_self (WFForm.var p') Δ'))
    | _ => simp at hF
  | botL Γ₁ Δ₁ => intro Δ _; exact ⟨GWFsDeriv.botL Γ₁ (WFForm.disjMultiset Δ).toSeqForm⟩
  | andL X Y Γ₁ Δ₁ _ ih =>
    intro Δ hΔ; obtain ⟨d₁'⟩ := ih hnot hΔ
    exact ⟨GWFsDeriv.andL X Y Γ₁ (WFForm.disjMultiset Δ).toSeqForm d₁'⟩
  | andR X Y Γ₁ Δ₁ _ _ ih₁ ih₂ =>
    intro Δ hΔ; obtain ⟨F, Δ', rfl, hF, hΔ₁⟩ := exists_cons_of_map_eq_cons hΔ
    cases F with
    | and A B =>
      obtain ⟨hA, hB⟩ := SeqForm.and.inj hF
      have h1 := (ih₁ (fun h ↦ hnot (Or.inl h)) (by rw [Multiset.map_cons, hA, hΔ₁])).cut_singleton
        _ (gwfsProves_disjMultiset_cons_elim A Δ')
      have h2 := (ih₂ (fun h ↦ hnot (Or.inr h)) (by rw [Multiset.map_cons, hB, hΔ₁])).cut_singleton
        _ (gwfsProves_disjMultiset_cons_elim B Δ')
      exact (gwfsProves_and_or_of_or_and_or h1 h2).cut_singleton _
        (gwfsProves_or_disjMultiset_intro (A.and B) Δ')
    | _ => simp at hF
  | orL X Y Γ₁ Δ₁ _ _ ih₁ ih₂ =>
    intro Δ hΔ; obtain ⟨d₁'⟩ := ih₁ (fun h ↦ hnot (Or.inl h)) hΔ
    obtain ⟨d₂'⟩ := ih₂ (fun h ↦ hnot (Or.inr h)) hΔ
    exact ⟨GWFsDeriv.orL X Y Γ₁ (WFForm.disjMultiset Δ).toSeqForm d₁' d₂'⟩
  | orR X Y Γ₁ Δ₁ _ ih =>
    intro Δ hΔ; obtain ⟨F, Δ', rfl, hF, hΔ₁⟩ := exists_cons_of_map_eq_cons hΔ
    cases F with
    | or A B =>
      obtain ⟨hA, hB⟩ := SeqForm.or.inj hF
      exact (ih hnot (Δ := A ::ₘ B ::ₘ Δ')
        (by rw [Multiset.map_cons, Multiset.map_cons, hA, hB, hΔ₁])).cut_singleton _
        (gwfsProves_disjMultiset_or_cons A B Δ')
    | _ => simp at hF
  | matImpL A B Γ₁ Δ₁ _ _ ih₁ ih₂ =>
    intro Δ hΔ
    have h1 := (ih₁ (fun h ↦ hnot (Or.inl h)) (by rw [Multiset.map_cons, hΔ])).cut_singleton _
      (gwfsProves_disjMultiset_cons_elim A Δ)
    exact gwfsProves_matImpL_or h1 (ih₂ (fun h ↦ hnot (Or.inr h)) hΔ)
  | matImpR _ _ _ _ => intro _ _; exact False.elim (hnot trivial)
  | impLR C D A B Γ₁ _ _ ih =>
    intro Δ hΔ; exact gwfsProves_imp_disjMultiset (ih hnot) (GWFsDeriv.impLR C D A B Γ₁) hΔ
  | impR A B Γ₁ _ _ ih =>
    intro Δ hΔ; exact gwfsProves_imp_disjMultiset (ih hnot) (GWFsDeriv.impR A B Γ₁) hΔ

/-- Translation from multi-succedent $\mathsf{GWF_{N_2}}$ to single-succedent
$\mathsf{GWF^s_{N_2}}$ for finite multisets of base formulas $\Delta$: if
$\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$, then
$\vdash \Gamma \Rightarrow \bigvee \Delta$ in $\mathsf{GWF^s_{N_2}}$. -/
theorem gwfsProves_disjMultiset_of_gwfProves {V : Type u}
    (Γ : Multiset (SeqForm V)) (Δ : Multiset (WFForm V))
    (h : GWFProves Γ (Δ.map WFForm.toSeqForm)) :
    GWFsProves Γ (WFForm.disjMultiset Δ).toSeqForm := by
  obtain ⟨d⟩ := h
  exact gwfsProves_disjMultiset_aux d (d.not_usesMatImpR_of_forall_isFrm fun Y hY ↦ by
    obtain ⟨A, _, rfl⟩ := Multiset.mem_map.mp hY; exact SeqForm.isFrm_toSeqForm A) rfl

/-- Translation from multi-succedent $\mathsf{GWF_{N_2}}$ to single-succedent
$\mathsf{GWF^s_{N_2}}$ for lists of base formulas $\Delta$: if
$\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$, then
$\vdash \Gamma \Rightarrow \bigvee \Delta$ in $\mathsf{GWF^s_{N_2}}$. -/
theorem gwfsProves_disjList_of_gwfProves {V : Type u}
    (Γ : Multiset (SeqForm V)) (Δ : List (WFForm V))
    (h : GWFProves Γ ((Δ : Multiset (WFForm V)).map WFForm.toSeqForm)) :
    GWFsProves Γ (WFForm.disjList Δ).toSeqForm := by
  have h1 := gwfsProves_disjMultiset_of_gwfProves Γ (Δ : Multiset (WFForm V)) h
  exact h1.cut_singleton _ (gwfsProves_disjMultiset_of_forall fun A hA ↦
    gwfsProves_toSeqForm_disjList_of_mem (Multiset.mem_coe.mp hA))

/-! ### Three-Way Equivalence and Disjunction Property for $\mathsf{WF_{N_2}}$ -/

private lemma disjMultiset_singleton_eq {V : Type u} (A : WFForm V) :
    WFForm.disjMultiset ({A} : Multiset (WFForm V)) = A := by
  rw [WFForm.disjMultiset_def, Multiset.toList_singleton, WFForm.disjList_singleton]

private lemma conjMultiset_zero_eq {V : Type u} :
    WFForm.conjMultiset (0 : Multiset (WFForm V)) = WFForm.top := by
  rw [WFForm.conjMultiset_def, Multiset.toList_zero, WFForm.conjList_nil]

/-- Three-way equivalence of Hilbert provability
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow A$, multi-succedent sequent
derivability $\vdash \Gamma \Rightarrow A$ in $\mathsf{GWF_{N_2}}$, and single-succedent
sequent derivability $\vdash \Gamma \Rightarrow A$ in $\mathsf{GWF^s_{N_2}}$ for finite
multisets $\Gamma$ of $\mathsf{Frm}$ formulas. -/
theorem wfProves_gwfProves_gwfsProves_multiset_tfae {V : Type u}
    (Γ : Multiset (WFForm V)) (A : WFForm V) :
    List.TFAE
      [ WFProves ((WFForm.conjMultiset Γ).imp A),
        GWFProves (Γ.map WFForm.toSeqForm) {A.toSeqForm},
        GWFsProves (Γ.map WFForm.toSeqForm) A.toSeqForm ] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [← disjMultiset_singleton_eq A] at h
    simpa using gwfProves_of_wfProves_conjMultiset_imp_disjMultiset Γ {A} h
  tfae_have 2 → 3 := fun h ↦ by
    have h1 := gwfsProves_disjMultiset_of_gwfProves (Γ.map WFForm.toSeqForm) {A} (by simpa using h)
    rwa [disjMultiset_singleton_eq A] at h1
  tfae_have 3 → 1 := fun h ↦ by
    have h1 := wfProves_conjMultiset_imp_disjMultiset_of_gwfProves Γ {A}
      (by simpa using gwfProves_of_gwfsProves h)
    rwa [disjMultiset_singleton_eq A] at h1
  tfae_finish

/-- Three-way equivalence of Hilbert provability
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow A$, multi-succedent sequent
derivability $\vdash \Gamma \Rightarrow A$ in $\mathsf{GWF_{N_2}}$, and single-succedent
sequent derivability $\vdash \Gamma \Rightarrow A$ in $\mathsf{GWF^s_{N_2}}$ for finite
sets $\Gamma \subseteq \mathsf{Frm}$. -/
theorem wfProves_gwfProves_gwfsProves_tfae {V : Type u}
    (Γ : Finset (WFForm V)) (A : WFForm V) :
    List.TFAE
      [ WFProves ((WFForm.conjMultiset Γ.val).imp A),
        GWFProves (Γ.val.map WFForm.toSeqForm) {A.toSeqForm},
        GWFsProves (Γ.val.map WFForm.toSeqForm) A.toSeqForm ] :=
  wfProves_gwfProves_gwfsProves_multiset_tfae Γ.val A

/-- Disjunction property for the Hilbert system $\mathsf{WF_{N_2}}$:
$\vdash_{\mathsf{WF_{N_2}}} A \vee B$ holds if and only if
$\vdash_{\mathsf{WF_{N_2}}} A$ or $\vdash_{\mathsf{WF_{N_2}}} B$. -/
theorem wfProves_or_iff {V : Type u} (A B : WFForm V) :
    WFProves (A.or B) ↔ WFProves A ∨ WFProves B := by
  constructor
  · intro h
    have htop : WFProves ((WFForm.conjMultiset (0 : Multiset (WFForm V))).imp (A.or B)) := by
      rw [conjMultiset_zero_eq]; exact WFProves.af h
    have h13 := (wfProves_gwfProves_gwfsProves_multiset_tfae (V := V) 0 (A.or B)).out 1 3
    simp only [Multiset.map_zero] at h13
    have empty_prov : ∀ C : WFForm V, GWFsProves (0 : Multiset (SeqForm V)) C.toSeqForm →
        WFProves C := fun C hC ↦ by
      have h31 := (wfProves_gwfProves_gwfsProves_multiset_tfae (V := V) 0 C).out 3 1
      simp only [Multiset.map_zero, conjMultiset_zero_eq] at h31
      exact WFProves.top.mp (h31.mp hC)
    rcases (gwfsProves_or_iff A.toSeqForm B.toSeqForm).mp (h13.mp htop) with hA | hB
    · exact Or.inl (empty_prov A hA)
    · exact Or.inr (empty_prov B hB)
  · rintro (hA | hB)
    · exact hA.mp (WFProves.or_intro_left A B)
    · exact hB.mp (WFProves.or_intro_right A B)

end Papers.arxiv_2501_02322
