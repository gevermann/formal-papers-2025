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

public import Papers.arxiv_2507_06854.G3C
import Mathlib.Tactic.Tauto

/-!
# Sequent Calculus `G3C`: Cut Elimination, Soundness, and Equivalence with `NC`

Constructive cut elimination, general identity, four-valued semantic soundness, and exact
derivability equivalence with bilateral natural deduction $\mathtt{NC}$ for Wansing's connexive
logic $\mathtt{C}$ in the structural-free sequent calculus $\mathtt{G3C}$, proved under standard
Lean axioms.

## Main declarations

- `G3CDeriv.id`: general identity $\Gamma \Rightarrow A$ whenever $A \in \Gamma$.
- `G3CProves.cut`, `G3CDeriv.cut`: constructive admissibility of the Cut rule in $\mathtt{G3C}$.
- `G3CDeriv.sound`: soundness of $\mathtt{G3C}$ under four-valued support semantics.
- `G3CDeriv.toNCDeriv`, `NCDeriv.toG3CDeriv`, `ncProves_iff_g3cProves`: exact derivability
  equivalence between $\mathtt{NC}$ and $\mathtt{G3C}$.
- `g3c_isConnexive`: verification that $\mathtt{G3C}$ is a connexive logic.

## Source correspondence

- Source file `Ayhan_Oddsson_2025_Prooftheoretic_Functional_Completeness_for_C.tex`
  (`arXiv:2507.06854v1`):
  - Section 2 & Section 6: admissibility of Cut in $\mathtt{G3C}$ (`G3CProves.cut`,
    `G3CDeriv.cut`), four-valued soundness (`G3CDeriv.sound`), and equivalence with $\mathtt{NC}$
    (`ncProves_iff_g3cProves`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_06854

universe u

/-! ### List Permutation Utilities -/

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

/-! ### General Identity in `G3C` -/

namespace G3CDeriv

variable {α : Type u}

/-- General identity admissibility in $\mathtt{G3C}$: $\Gamma \Rightarrow A$ is derivable for
every formula $A \in \Gamma$. -/
noncomputable def id (A : CFormula α) {Γ : List (CFormula α)} (h : A ∈ Γ) : G3CDeriv Γ A :=
  match A with
  | .atom p =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .rf p hΓ
  | .neg (.atom p) =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .rfNeg p hΓ
  | .conj B C =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .andL B C hΓ
        (.andR (id B List.mem_cons_self) (id C (List.mem_cons_of_mem B List.mem_cons_self)))
  | .disj B C =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .orL B C hΓ (.orR1 (id B List.mem_cons_self)) (.orR2 (id C List.mem_cons_self))
  | .imp B C =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .impR (.impL B C ((hΓ.cons B).trans (List.Perm.swap _ _ _))
        (id B (List.mem_cons_of_mem (CFormula.imp B C) List.mem_cons_self))
        (id C List.mem_cons_self))
  | .neg (.neg B) =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .negNegR (.negNegL B hΓ (id B List.mem_cons_self))
  | .neg (.conj B C) =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .negAndL B C hΓ
        (.negAndR1 (id (CFormula.neg B) List.mem_cons_self))
        (.negAndR2 (id (CFormula.neg C) List.mem_cons_self))
  | .neg (.disj B C) =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .negOrL B C hΓ
        (.negOrR (id (CFormula.neg B) List.mem_cons_self)
          (id (CFormula.neg C) (List.mem_cons_of_mem (CFormula.neg B) List.mem_cons_self)))
  | .neg (.imp B C) =>
      let ⟨_, hΓ⟩ := Classical.indefiniteDescription _ (perm_of_mem h)
      .negImpR (.negImpL B C ((hΓ.cons B).trans (List.Perm.swap _ _ _))
        (id B (List.mem_cons_of_mem (CFormula.neg (CFormula.imp B C)) List.mem_cons_self))
        (id (CFormula.neg C) List.mem_cons_self))
termination_by A.weight
decreasing_by (all_goals simp); all_goals omega

/-! ### Derivation Height for Cut Elimination -/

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

private def permAux {Γ Δ : List (CFormula α)} {C : CFormula α} (h : Γ.Perm Δ) :
    G3CDeriv Γ C → G3CDeriv Δ C
  | .rf p h' => .rf p (h.symm.trans h')
  | .rfNeg p h' => .rfNeg p (h.symm.trans h')
  | .andR d₁ d₂ => .andR (permAux h d₁) (permAux h d₂)
  | .andL A B h' d => .andL A B (h.symm.trans h') d
  | .orR1 d => .orR1 (permAux h d)
  | .orR2 d => .orR2 (permAux h d)
  | .orL A B h' d₁ d₂ => .orL A B (h.symm.trans h') d₁ d₂
  | .impR d => .impR (permAux (h.cons _) d)
  | .impL A B h' d₁ d₂ => .impL A B (h.symm.trans h') d₁ d₂
  | .negNegR d => .negNegR (permAux h d)
  | .negNegL A h' d => .negNegL A (h.symm.trans h') d
  | .negAndR1 d => .negAndR1 (permAux h d)
  | .negAndR2 d => .negAndR2 (permAux h d)
  | .negAndL A B h' d₁ d₂ => .negAndL A B (h.symm.trans h') d₁ d₂
  | .negOrR d₁ d₂ => .negOrR (permAux h d₁) (permAux h d₂)
  | .negOrL A B h' d => .negOrL A B (h.symm.trans h') d
  | .negImpR d => .negImpR (permAux (h.cons _) d)
  | .negImpL A B h' d₁ d₂ => .negImpL A B (h.symm.trans h') d₁ d₂

private theorem height_permAux {Γ Δ : List (CFormula α)} {C : CFormula α}
    (h : Γ.Perm Δ) (d : G3CDeriv Γ C) : (permAux h d).height = d.height := by
  induction d generalizing Δ with
  | rf => rfl
  | rfNeg => rfl
  | andR _ _ ih₁ ih₂ => simp only [permAux, height, ih₁, ih₂]
  | andL => rfl
  | orR1 _ ih => simp only [permAux, height, ih]
  | orR2 _ ih => simp only [permAux, height, ih]
  | orL => rfl
  | impR _ ih => simp only [permAux, height, ih]
  | impL => rfl
  | negNegR _ ih => simp only [permAux, height, ih]
  | negNegL => rfl
  | negAndR1 _ ih => simp only [permAux, height, ih]
  | negAndR2 _ ih => simp only [permAux, height, ih]
  | negAndL => rfl
  | negOrR _ _ ih₁ ih₂ => simp only [permAux, height, ih₁, ih₂]
  | negOrL => rfl
  | negImpR _ ih => simp only [permAux, height, ih]
  | negImpL => rfl

private def weakenConsAux (X : CFormula α) {Γ : List (CFormula α)} {C : CFormula α} :
    G3CDeriv Γ C → G3CDeriv (X :: Γ) C
  | .rf p h => .rf p ((h.cons X).trans (List.Perm.swap _ _ _))
  | .rfNeg p h => .rfNeg p ((h.cons X).trans (List.Perm.swap _ _ _))
  | .andR d₁ d₂ => .andR (weakenConsAux X d₁) (weakenConsAux X d₂)
  | .andL A B h d =>
      .andL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons A))
          (weakenConsAux X d))
  | .orR1 d => .orR1 (weakenConsAux X d)
  | .orR2 d => .orR2 (weakenConsAux X d)
  | .orL A B h d₁ d₂ =>
      .orL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₁))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₂))
  | .impR d => .impR (permAux (List.Perm.swap _ _ _) (weakenConsAux X d))
  | .impL A B h d₁ d₂ =>
      .impL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₁))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₂))
  | .negNegR d => .negNegR (weakenConsAux X d)
  | .negNegL A h d =>
      .negNegL A ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d))
  | .negAndR1 d => .negAndR1 (weakenConsAux X d)
  | .negAndR2 d => .negAndR2 (weakenConsAux X d)
  | .negAndL A B h d₁ d₂ =>
      .negAndL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₁))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₂))
  | .negOrR d₁ d₂ => .negOrR (weakenConsAux X d₁) (weakenConsAux X d₂)
  | .negOrL A B h d =>
      .negOrL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons A.neg))
          (weakenConsAux X d))
  | .negImpR d => .negImpR (permAux (List.Perm.swap _ _ _) (weakenConsAux X d))
  | .negImpL A B h d₁ d₂ =>
      .negImpL A B ((h.cons X).trans (List.Perm.swap _ _ _))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₁))
        (permAux (List.Perm.swap _ _ _) (weakenConsAux X d₂))

private theorem height_weakenConsAux (X : CFormula α) {Γ : List (CFormula α)} {C : CFormula α}
    (d : G3CDeriv Γ C) : (weakenConsAux X d).height = d.height := by
  induction d with
  | rf => rfl
  | rfNeg => rfl
  | andR _ _ ih₁ ih₂ => simp only [weakenConsAux, height, ih₁, ih₂]
  | andL _ _ _ _ ih => simp only [weakenConsAux, height, height_permAux, ih]
  | orR1 _ ih => simp only [weakenConsAux, height, ih]
  | orR2 _ ih => simp only [weakenConsAux, height, ih]
  | orL _ _ _ _ _ ih₁ ih₂ => simp only [weakenConsAux, height, height_permAux, ih₁, ih₂]
  | impR _ ih => simp only [weakenConsAux, height, height_permAux, ih]
  | impL _ _ _ _ _ ih₁ ih₂ => simp only [weakenConsAux, height, height_permAux, ih₁, ih₂]
  | negNegR _ ih => simp only [weakenConsAux, height, ih]
  | negNegL _ _ _ ih => simp only [weakenConsAux, height, height_permAux, ih]
  | negAndR1 _ ih => simp only [weakenConsAux, height, ih]
  | negAndR2 _ ih => simp only [weakenConsAux, height, ih]
  | negAndL _ _ _ _ _ ih₁ ih₂ => simp only [weakenConsAux, height, height_permAux, ih₁, ih₂]
  | negOrR _ _ ih₁ ih₂ => simp only [weakenConsAux, height, ih₁, ih₂]
  | negOrL _ _ _ _ ih => simp only [weakenConsAux, height, height_permAux, ih]
  | negImpR _ ih => simp only [weakenConsAux, height, height_permAux, ih]
  | negImpL _ _ _ _ _ ih₁ ih₂ => simp only [weakenConsAux, height, height_permAux, ih₁, ih₂]

end G3CDeriv

/-! ### Constructive Cut Elimination -/

private abbrev CutStep {α : Type u} (D : CFormula α) (h : ℕ) : Prop :=
  ∀ {Γ₀ Δ : List (CFormula α)} {C : CFormula α}
    (d₁ : G3CDeriv Γ₀ D) (d₂ : G3CDeriv Δ C),
    Δ.Perm (D :: Γ₀) → d₁.height + d₂.height < h → G3CProves Γ₀ C

private abbrev CutBelow {α : Type u} (w : ℕ) : Prop :=
  ∀ (D' : CFormula α), D'.weight < w →
    ∀ {Γ : List (CFormula α)} {C : CFormula α},
      G3CProves Γ D' → G3CProves (D' :: Γ) C → G3CProves Γ C

private lemma cut_on_d1_left {α : Type u} {D C : CFormula α} {Γ₀ Δ : List (CFormula α)} {h : ℕ}
    (ihH : CutStep D h) (d₂ : G3CDeriv Δ C) (hΔ : Δ.Perm (D :: Γ₀)) :
    ∀ (d₁ : G3CDeriv Γ₀ D), d₁.height + d₂.height ≤ h →
      (∀ (p : α) {Γ'}, Γ₀.Perm (.atom p :: Γ') → D = .atom p → G3CProves Γ₀ C) →
      (∀ (p : α) {Γ'}, Γ₀.Perm (.neg (.atom p) :: Γ') → D = .neg (.atom p) → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv Γ₀ A → G3CDeriv Γ₀ B → D = .conj A B → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv Γ₀ A → D = .disj A B → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv Γ₀ B → D = .disj A B → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv (A :: Γ₀) B → D = .imp A B → G3CProves Γ₀ C) →
      (∀ {A : CFormula α}, G3CDeriv Γ₀ A → D = .neg (.neg A) → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv Γ₀ (.neg A) → D = .neg (.conj A B) → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv Γ₀ (.neg B) → D = .neg (.conj A B) → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α},
        G3CDeriv Γ₀ (.neg A) → G3CDeriv Γ₀ (.neg B) → D = .neg (.disj A B) → G3CProves Γ₀ C) →
      (∀ {A B : CFormula α}, G3CDeriv (A :: Γ₀) (.neg B) → D = .neg (.imp A B) → G3CProves Γ₀ C) →
      G3CProves Γ₀ C
  | .rf p hp, _, hRf, _, _, _, _, _, _, _, _, _, _ => hRf p hp rfl
  | .rfNeg p hp, _, _, hRfNeg, _, _, _, _, _, _, _, _, _ => hRfNeg p hp rfl
  | .andR g₁ g₂, _, _, _, hAnd, _, _, _, _, _, _, _, _ => hAnd g₁ g₂ rfl
  | @G3CDeriv.andL _ X Y _ Γ₁ _ hp f, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      have hPerm : (X :: Y :: Δ).Perm (D :: .conj X Y :: X :: Y :: Γ₁) :=
        ((hΔ.cons Y).cons X).trans
          (((List.Perm.swap D Y Γ₀).cons X).trans
            ((List.Perm.swap D X _).trans
              ((((hp.cons Y).trans (List.Perm.swap (.conj X Y) Y Γ₁)).cons X |>.trans
                (List.Perm.swap (.conj X Y) X _)).cons D)))
      obtain ⟨e⟩ := ihH (f.weakenConsAux (.conj X Y)) ((d₂.weakenConsAux Y).weakenConsAux X) hPerm
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      have he := e.permAux ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons X))
      exact G3CProves.perm hp.symm (G3CProves.contract ⟨.andL X Y (.refl _) he⟩)
  | .orR1 g, _, _, _, _, hOr1, _, _, _, _, _, _, _ => hOr1 g rfl
  | .orR2 g, _, _, _, _, _, hOr2, _, _, _, _, _, _ => hOr2 g rfl
  | @G3CDeriv.orL _ X Y _ Γ₁ _ hp f₁ f₂, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      obtain ⟨e₁⟩ := ihH (f₁.weakenConsAux (.disj X Y)) (d₂.weakenConsAux X)
        ((hΔ.cons X).trans ((List.Perm.swap D X Γ₀).trans
          (((hp.cons X).trans (List.Perm.swap (.disj X Y) X Γ₁)).cons D)))
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      obtain ⟨e₂⟩ := ihH (f₂.weakenConsAux (.disj X Y)) (d₂.weakenConsAux Y)
        ((hΔ.cons Y).trans ((List.Perm.swap D Y Γ₀).trans
          (((hp.cons Y).trans (List.Perm.swap (.disj X Y) Y Γ₁)).cons D)))
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      exact G3CProves.perm hp.symm
        (G3CProves.contract ⟨.orL X Y (.refl _)
          (e₁.permAux (List.Perm.swap _ _ _)) (e₂.permAux (List.Perm.swap _ _ _))⟩)
  | .impR g, _, _, _, _, _, _, hImp, _, _, _, _, _ => hImp g rfl
  | @G3CDeriv.impL _ X Y _ Γ₁ _ hp f₁ f₂, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      have hPerm : (Y :: Δ).Perm (D :: Y :: .imp X Y :: Γ₁) :=
        (hΔ.cons Y).trans ((List.Perm.swap D Y Γ₀).trans ((hp.cons Y).cons D))
      obtain ⟨e⟩ := ihH ((f₂.weakenConsAux (.imp X Y)).permAux (List.Perm.swap _ _ _))
        (d₂.weakenConsAux Y) hPerm
        (by simp only [G3CDeriv.height_permAux, G3CDeriv.height_weakenConsAux]; omega)
      exact G3CProves.perm hp.symm
        (G3CProves.contract ⟨.impL X Y (.refl _) (f₁.weakenConsAux (.imp X Y)) e⟩)
  | .negNegR g, _, _, _, _, _, _, _, hNegNeg, _, _, _, _ => hNegNeg g rfl
  | @G3CDeriv.negNegL _ X _ Γ₁ _ hp f, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      obtain ⟨e⟩ := ihH (f.weakenConsAux (.neg (.neg X))) (d₂.weakenConsAux X)
        ((hΔ.cons X).trans ((List.Perm.swap D X Γ₀).trans
          (((hp.cons X).trans (List.Perm.swap (.neg (.neg X)) X Γ₁)).cons D)))
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      exact G3CProves.perm hp.symm
        (G3CProves.contract ⟨.negNegL X (.refl _) (e.permAux (List.Perm.swap _ _ _))⟩)
  | .negAndR1 g, _, _, _, _, _, _, _, _, hNegAnd1, _, _, _ => hNegAnd1 g rfl
  | .negAndR2 g, _, _, _, _, _, _, _, _, _, hNegAnd2, _, _ => hNegAnd2 g rfl
  | @G3CDeriv.negAndL _ X Y _ Γ₁ _ hp f₁ f₂, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      obtain ⟨e₁⟩ := ihH (f₁.weakenConsAux (.neg (.conj X Y))) (d₂.weakenConsAux (.neg X))
        ((hΔ.cons (.neg X)).trans ((List.Perm.swap D (.neg X) Γ₀).trans
          (((hp.cons (.neg X)).trans (List.Perm.swap (.neg (.conj X Y)) (.neg X) Γ₁)).cons D)))
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      obtain ⟨e₂⟩ := ihH (f₂.weakenConsAux (.neg (.conj X Y))) (d₂.weakenConsAux (.neg Y))
        ((hΔ.cons (.neg Y)).trans ((List.Perm.swap D (.neg Y) Γ₀).trans
          (((hp.cons (.neg Y)).trans (List.Perm.swap (.neg (.conj X Y)) (.neg Y) Γ₁)).cons D)))
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      exact G3CProves.perm hp.symm
        (G3CProves.contract ⟨.negAndL X Y (.refl _)
          (e₁.permAux (List.Perm.swap _ _ _)) (e₂.permAux (List.Perm.swap _ _ _))⟩)
  | .negOrR g₁ g₂, _, _, _, _, _, _, _, _, _, _, hNegOr, _ => hNegOr g₁ g₂ rfl
  | @G3CDeriv.negOrL _ X Y _ Γ₁ _ hp f, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      have hPerm :
          (.neg X :: .neg Y :: Δ).Perm (D :: .neg (.disj X Y) :: .neg X :: .neg Y :: Γ₁) :=
        ((hΔ.cons (.neg Y)).cons (.neg X)).trans
          (((List.Perm.swap D (.neg Y) Γ₀).cons (.neg X)).trans
            ((List.Perm.swap D (.neg X) _).trans
              ((((hp.cons (.neg Y)).trans (List.Perm.swap (.neg (.disj X Y)) (.neg Y) Γ₁)).cons
                (CFormula.neg X) |>.trans
                  (List.Perm.swap (CFormula.neg (CFormula.disj X Y)) (CFormula.neg X) _)).cons D)))
      obtain ⟨e⟩ := ihH (f.weakenConsAux (.neg (.disj X Y)))
        ((d₂.weakenConsAux (.neg Y)).weakenConsAux (.neg X)) hPerm
        (by simp only [G3CDeriv.height_weakenConsAux]; omega)
      have he := e.permAux
        ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons (CFormula.neg X)))
      exact G3CProves.perm hp.symm (G3CProves.contract ⟨.negOrL X Y (.refl _) he⟩)
  | .negImpR g, _, _, _, _, _, _, _, _, _, _, _, hNegImp => hNegImp g rfl
  | @G3CDeriv.negImpL _ X Y _ Γ₁ _ hp f₁ f₂, hh, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [G3CDeriv.height] at hh
      have hPerm : (.neg Y :: Δ).Perm (D :: .neg Y :: .neg (.imp X Y) :: Γ₁) :=
        (hΔ.cons (.neg Y)).trans
          ((List.Perm.swap D (.neg Y) Γ₀).trans ((hp.cons (.neg Y)).cons D))
      obtain ⟨e⟩ := ihH ((f₂.weakenConsAux (.neg (.imp X Y))).permAux (List.Perm.swap _ _ _))
        (d₂.weakenConsAux (.neg Y)) hPerm
        (by simp only [G3CDeriv.height_permAux, G3CDeriv.height_weakenConsAux]; omega)
      exact G3CProves.perm hp.symm
        (G3CProves.contract ⟨.negImpL X Y (.refl _) (f₁.weakenConsAux (.neg (.imp X Y))) e⟩)

private lemma perm_pull_d_1 {β : Type*} (P X D : β) (Γ : List β) :
    (P :: X :: D :: Γ).Perm (D :: X :: P :: Γ) :=
  ((List.Perm.swap D X Γ).cons P).trans
    ((List.Perm.swap D P (X :: Γ)).trans ((List.Perm.swap X P Γ).cons D))

private lemma perm_pull_d_2 {β : Type*} (P X Y D : β) (Γ : List β) :
    (P :: X :: Y :: D :: Γ).Perm (D :: X :: Y :: P :: Γ) :=
  (((List.Perm.swap D Y Γ).cons X).cons P).trans
    (((List.Perm.swap D X (Y :: Γ)).cons P).trans
      ((List.Perm.swap D P (X :: Y :: Γ)).trans
        (((List.Perm.swap X P (Y :: Γ)).trans ((List.Perm.swap Y P Γ).cons X)).cons D)))

private lemma cut_principal_d2 {α : Type u} {D C : CFormula α} {Γ₀ Δ : List (CFormula α)} {h : ℕ}
    (ihW : CutBelow (α := α) D.weight) (ihH : CutStep D h)
    (d₁ : G3CDeriv Γ₀ D) (d₂ : G3CDeriv Δ C)
    (hΔ : Δ.Perm (D :: Γ₀)) (hh : d₁.height + d₂.height ≤ h) :
    G3CProves Γ₀ C := by
  classical
  cases d₂ with
  | rf p h' =>
    by_cases hEq : D = .atom p
    · subst hEq; exact ⟨d₁⟩
    · obtain ⟨_, _, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      exact ⟨.rf p h2⟩
  | rfNeg p h' =>
    by_cases hEq : D = .neg (.atom p)
    · subst hEq; exact ⟨d₁⟩
    · obtain ⟨_, _, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      exact ⟨.rfNeg p h2⟩
  | andR e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f₁⟩ := ihH d₁ e₁ hΔ (by omega)
    obtain ⟨f₂⟩ := ihH d₁ e₂ hΔ (by omega)
    exact ⟨.andR f₁ f₂⟩
  | @andL A B _ Γ₁ _ h' e =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .conj A B
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.andL A B h' e) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun g₁ g₂ hD ↦ by
          rcases CFormula.conj.inj hD with ⟨rfl, rfl⟩
          have he : G3CProves (B :: A :: Γ₀) C :=
            ⟨e.perm (((hΓ₁.cons B).cons A).trans (List.Perm.swap B A Γ₀))⟩
          have hA : G3CProves (A :: Γ₀) C :=
            ihW B (by simp; omega) ⟨g₂.weakenConsAux A⟩ he
          exact ihW A (by simp; omega) ⟨g₁⟩ hA)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      have hSub : (.conj A B :: A :: B :: Γ₁).Perm (D :: A :: B :: .conj A B :: Γ₂) :=
        (((h1.cons B).cons A).cons (.conj A B)).trans (perm_pull_d_2 (.conj A B) A B D Γ₂)
      obtain ⟨f⟩ := ihH (((d₁.permAux h2).weakenConsAux B).weakenConsAux A)
        (e.weakenConsAux (.conj A B)) hSub
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.andL A B (.refl _) f⟩)
  | orR1 e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH d₁ e hΔ (by omega)
    exact ⟨.orR1 f⟩
  | orR2 e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH d₁ e hΔ (by omega)
    exact ⟨.orR2 f⟩
  | @orL A B _ Γ₁ _ h' e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .disj A B
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.orL A B h' e₁ e₂) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun g hD ↦ by
          rcases CFormula.disj.inj hD with ⟨rfl, rfl⟩
          exact ihW A (by simp; omega) ⟨g⟩ ⟨e₁.perm (hΓ₁.cons A)⟩)
        (fun g hD ↦ by
          rcases CFormula.disj.inj hD with ⟨rfl, rfl⟩
          exact ihW B (by simp; omega) ⟨g⟩ ⟨e₂.perm (hΓ₁.cons B)⟩)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      obtain ⟨f₁⟩ := ihH ((d₁.permAux h2).weakenConsAux A) (e₁.weakenConsAux (.disj A B))
        (((h1.cons A).cons (.disj A B)).trans (perm_pull_d_1 (.disj A B) A D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      obtain ⟨f₂⟩ := ihH ((d₁.permAux h2).weakenConsAux B) (e₂.weakenConsAux (.disj A B))
        (((h1.cons B).cons (.disj A B)).trans (perm_pull_d_1 (.disj A B) B D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.orL A B (.refl _) f₁ f₂⟩)
  | @impR _ A _ e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH (d₁.weakenConsAux A) e ((hΔ.cons A).trans (List.Perm.swap D A Γ₀))
      (by simp only [G3CDeriv.height_weakenConsAux]; omega)
    exact ⟨.impR f⟩
  | @impL A B _ Γ₁ _ h' e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .imp A B
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.impL A B h' e₁ e₂) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun g hD ↦ by
          rcases CFormula.imp.inj hD with ⟨rfl, rfl⟩
          have hA : G3CProves Γ₀ A :=
            ihH d₁ e₁ (hΓ₁.cons (A.imp B)) (by omega)
          have hB : G3CProves Γ₀ B :=
            ihW A (by simp; omega) hA ⟨g⟩
          exact ihW B (by simp; omega) hB ⟨e₂.perm (hΓ₁.cons B)⟩)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      obtain ⟨f₁⟩ := ihH ((d₁.permAux h2).weakenConsAux (.imp A B))
        (e₁.weakenConsAux (.imp A B))
        (((h1.cons (.imp A B)).cons (.imp A B)).trans (perm_pull_d_1 (.imp A B) (.imp A B) D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      obtain ⟨f₂⟩ := ihH ((d₁.permAux h2).weakenConsAux B) (e₂.weakenConsAux (.imp A B))
        (((h1.cons B).cons (.imp A B)).trans (perm_pull_d_1 (.imp A B) B D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.impL A B (.refl _) f₁ f₂⟩)
  | negNegR e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH d₁ e hΔ (by omega)
    exact ⟨.negNegR f⟩
  | @negNegL A _ Γ₁ _ h' e =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .neg (.neg A)
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.negNegL A h' e) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun g hD ↦ by
          rcases CFormula.neg.inj (CFormula.neg.inj hD) with rfl
          exact ihW A (by simp) ⟨g⟩ ⟨e.perm (hΓ₁.cons A)⟩)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      obtain ⟨f⟩ := ihH ((d₁.permAux h2).weakenConsAux A) (e.weakenConsAux (.neg (.neg A)))
        (((h1.cons A).cons (.neg (.neg A))).trans (perm_pull_d_1 (.neg (.neg A)) A D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.negNegL A (.refl _) f⟩)
  | negAndR1 e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH d₁ e hΔ (by omega)
    exact ⟨.negAndR1 f⟩
  | negAndR2 e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH d₁ e hΔ (by omega)
    exact ⟨.negAndR2 f⟩
  | @negAndL A B _ Γ₁ _ h' e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .neg (.conj A B)
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.negAndL A B h' e₁ e₂) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun g hD ↦ by
          rcases CFormula.conj.inj (CFormula.neg.inj hD) with ⟨rfl, rfl⟩
          exact ihW (.neg A) (by simp; omega) ⟨g⟩
            ⟨e₁.perm (hΓ₁.cons (.neg A))⟩)
        (fun g hD ↦ by
          rcases CFormula.conj.inj (CFormula.neg.inj hD) with ⟨rfl, rfl⟩
          exact ihW (.neg B) (by simp; omega) ⟨g⟩
            ⟨e₂.perm (hΓ₁.cons (.neg B))⟩)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      obtain ⟨f₁⟩ := ihH ((d₁.permAux h2).weakenConsAux (.neg A))
        (e₁.weakenConsAux (.neg (.conj A B)))
        (((h1.cons (.neg A)).cons (.neg (.conj A B))).trans
          (perm_pull_d_1 (.neg (.conj A B)) (.neg A) D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      obtain ⟨f₂⟩ := ihH ((d₁.permAux h2).weakenConsAux (.neg B))
        (e₂.weakenConsAux (.neg (.conj A B)))
        (((h1.cons (.neg B)).cons (.neg (.conj A B))).trans
          (perm_pull_d_1 (.neg (.conj A B)) (.neg B) D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.negAndL A B (.refl _) f₁ f₂⟩)
  | negOrR e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f₁⟩ := ihH d₁ e₁ hΔ (by omega)
    obtain ⟨f₂⟩ := ihH d₁ e₂ hΔ (by omega)
    exact ⟨.negOrR f₁ f₂⟩
  | @negOrL A B _ Γ₁ _ h' e =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .neg (.disj A B)
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.negOrL A B h' e) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun g₁ g₂ hD ↦ by
          rcases CFormula.disj.inj (CFormula.neg.inj hD) with ⟨rfl, rfl⟩
          have he : G3CProves (.neg B :: .neg A :: Γ₀) C :=
            ⟨e.perm (((hΓ₁.cons (.neg B)).cons (.neg A)).trans
              (List.Perm.swap (.neg B) (.neg A) Γ₀))⟩
          have hA : G3CProves (.neg A :: Γ₀) C :=
            ihW (.neg B) (by simp; omega) ⟨g₂.weakenConsAux (.neg A)⟩ he
          exact ihW (.neg A) (by simp; omega) ⟨g₁⟩ hA)
        (fun _ hD ↦ nomatch hD)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      have hSub :
          (.neg (.disj A B) :: .neg A :: .neg B :: Γ₁).Perm
            (D :: .neg A :: .neg B :: .neg (.disj A B) :: Γ₂) :=
        (((h1.cons (.neg B)).cons (.neg A)).cons (.neg (.disj A B))).trans
          (perm_pull_d_2 (.neg (.disj A B)) (.neg A) (.neg B) D Γ₂)
      obtain ⟨f⟩ := ihH (((d₁.permAux h2).weakenConsAux (.neg B)).weakenConsAux (.neg A))
        (e.weakenConsAux (.neg (.disj A B))) hSub
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.negOrL A B (.refl _) f⟩)
  | @negImpR _ A _ e =>
    simp only [G3CDeriv.height] at hh
    obtain ⟨f⟩ := ihH (d₁.weakenConsAux A) e ((hΔ.cons A).trans (List.Perm.swap D A Γ₀))
      (by simp only [G3CDeriv.height_weakenConsAux]; omega)
    exact ⟨.negImpR f⟩
  | @negImpL A B _ Γ₁ _ h' e₁ e₂ =>
    simp only [G3CDeriv.height] at hh
    by_cases hEq : D = .neg (.imp A B)
    · subst hEq
      have hΓ₁ : Γ₁.Perm Γ₀ := List.Perm.cons_inv (h'.symm.trans hΔ)
      exact cut_on_d1_left ihH (.negImpL A B h' e₁ e₂) hΔ d₁ (by simp only [G3CDeriv.height]; omega)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ hD ↦ nomatch hD)
        (fun _ _ hD ↦ nomatch hD)
        (fun g hD ↦ by
          rcases CFormula.imp.inj (CFormula.neg.inj hD) with ⟨rfl, rfl⟩
          have hA : G3CProves Γ₀ A :=
            ihH d₁ e₁ (hΓ₁.cons ((A.imp B).neg)) (by omega)
          have hNegB : G3CProves Γ₀ (.neg B) :=
            ihW A (by simp; omega) hA ⟨g⟩
          exact ihW (.neg B) (by simp; omega) hNegB
            ⟨e₂.perm (hΓ₁.cons (.neg B))⟩)
    · obtain ⟨Γ₂, h1, h2⟩ := perm_split h' hΔ (Ne.symm hEq)
      obtain ⟨f₁⟩ := ihH ((d₁.permAux h2).weakenConsAux (.neg (.imp A B)))
        (e₁.weakenConsAux (.neg (.imp A B)))
        (((h1.cons (.neg (.imp A B))).cons (.neg (.imp A B))).trans
          (perm_pull_d_1 (.neg (.imp A B)) (.neg (.imp A B)) D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      obtain ⟨f₂⟩ := ihH ((d₁.permAux h2).weakenConsAux (.neg B))
        (e₂.weakenConsAux (.neg (.imp A B)))
        (((h1.cons (.neg B)).cons (.neg (.imp A B))).trans
          (perm_pull_d_1 (.neg (.imp A B)) (.neg B) D Γ₂))
        (by simp only [G3CDeriv.height_weakenConsAux, G3CDeriv.height_permAux]; omega)
      exact G3CProves.perm h2.symm (G3CProves.contract ⟨.negImpL A B (.refl _) f₁ f₂⟩)

private theorem cut_elim_aux {α : Type u} : ∀ (w : ℕ) (D : CFormula α), D.weight ≤ w →
    ∀ {Γ : List (CFormula α)} {C : CFormula α},
      G3CProves Γ D → G3CProves (D :: Γ) C → G3CProves Γ C := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ihW =>
    intro D hDw Γ C h₁ h₂
    obtain ⟨d₁⟩ := h₁
    obtain ⟨d₂⟩ := h₂
    have ihBelow : CutBelow (α := α) D.weight := fun D' hD' {Γ' C'} g₁ g₂ ↦
      ihW D'.weight (by omega) D' le_rfl g₁ g₂
    have hMain : ∀ (h : ℕ) {Γ₀ Δ : List (CFormula α)} {C₀ : CFormula α}
        (e₁ : G3CDeriv Γ₀ D) (e₂ : G3CDeriv Δ C₀),
        Δ.Perm (D :: Γ₀) → e₁.height + e₂.height ≤ h → G3CProves Γ₀ C₀ := by
      intro h
      induction h using Nat.strong_induction_on with
      | ind h ihH =>
        intro Γ₀ Δ C₀ e₁ e₂ hΔ hh
        exact cut_principal_d2 ihBelow
          (fun f₁ f₂ hΔ' hlt ↦ ihH (f₁.height + f₂.height) (by omega) f₁ f₂ hΔ' le_rfl)
          e₁ e₂ hΔ hh
    exact hMain (d₁.height + d₂.height) d₁ d₂ (.refl _) le_rfl

namespace G3CProves

/-- Admissibility of the Cut rule in $\mathtt{G3C}$: from $\Gamma \Rightarrow D$ and
$\Gamma, D \Rightarrow C$, one obtains $\Gamma \Rightarrow C$. -/
theorem cut {α : Type u} {Γ : List (CFormula α)} {D C : CFormula α}
    (h₁ : G3CProves Γ D) (h₂ : G3CProves (D :: Γ) C) : G3CProves Γ C :=
  cut_elim_aux D.weight D le_rfl h₁ h₂

end G3CProves

/-- Constructive cut elimination on $\mathtt{G3C}$ derivation trees. -/
noncomputable def G3CDeriv.cut {α : Type u} {Γ : List (CFormula α)} {D C : CFormula α}
    (d₁ : G3CDeriv Γ D) (d₂ : G3CDeriv (D :: Γ) C) : G3CDeriv Γ C :=
  Classical.choice (G3CProves.cut ⟨d₁⟩ ⟨d₂⟩)

/-! ### Four-Valued Soundness of `G3C` -/

/-- Soundness of $\mathtt{G3C}$ derivations under four-valued support semantics: if every
formula in $\Gamma$ holds positively under `v`, so does the succedent `C`. -/
theorem G3CDeriv.sound {α : Type u} {Γ : List (CFormula α)} {C : CFormula α}
    (d : G3CDeriv Γ C) (v : CVal α) (hΓ : ∀ B ∈ Γ, B.evalPos v = true) :
    C.evalPos v = true := by
  induction d with
  | rf p h =>
    exact hΓ _ (h.mem_iff.mpr List.mem_cons_self)
  | rfNeg p h =>
    exact hΓ _ (h.mem_iff.mpr List.mem_cons_self)
  | andR _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ; have h₂ := ih₂ hΓ
    simp_all
  | andL A B h _ ih =>
    have hAB := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    simp only [CFormula.evalPos_conj, Bool.and_eq_true] at hAB
    refine ih fun x hx ↦ ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hAB.1
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hAB.2
      · exact hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  | orR1 _ ih =>
    have h := ih hΓ
    simp_all
  | orR2 _ ih =>
    have h := ih hΓ
    simp_all
  | orL A B h _ _ ih₁ ih₂ =>
    have hAB := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    simp only [CFormula.evalPos_disj, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · exact ih₁ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA)
        (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
    · exact ih₂ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hB)
        (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
  | @impR _ A _ _ ih =>
    by_cases hA : A.evalPos v = true
    · have hB := ih fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ x)
      simp_all
    · simp_all
  | impL A B h _ _ ih₁ ih₂ =>
    have hImp := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    have hA := ih₁ fun x hx ↦ hΓ x (h.mem_iff.mpr hx)
    simp only [CFormula.evalPos_imp] at hImp
    simp only [hA, Bool.not_true, Bool.false_or] at hImp
    exact ih₂ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hImp)
      (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
  | negNegR _ ih =>
    simpa using ih hΓ
  | negNegL A h _ ih =>
    have hnnA := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    simp only [CFormula.evalPos_neg, CFormula.evalNeg_neg] at hnnA
    exact ih fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hnnA)
      (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
  | negAndR1 _ ih =>
    have h := ih hΓ
    simp_all
  | negAndR2 _ ih =>
    have h := ih hΓ
    simp_all
  | negAndL A B h _ _ ih₁ ih₂ =>
    have hAB := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    simp only [CFormula.evalPos_neg, CFormula.evalNeg_conj, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · exact ih₁ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA)
        (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
    · exact ih₂ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hB)
        (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))
  | negOrR _ _ ih₁ ih₂ =>
    have h₁ := ih₁ hΓ; have h₂ := ih₂ hΓ
    simp_all
  | negOrL A B h _ ih =>
    have hAB := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    simp only [CFormula.evalPos_neg, CFormula.evalNeg_disj, Bool.and_eq_true] at hAB
    refine ih fun x hx ↦ ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hAB.1
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hAB.2
      · exact hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  | @negImpR _ A _ _ ih =>
    by_cases hA : A.evalPos v = true
    · have hB := ih fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hA) (hΓ x)
      simp_all
    · simp_all
  | negImpL A B h _ _ ih₁ ih₂ =>
    have hImp := hΓ _ (h.mem_iff.mpr List.mem_cons_self)
    have hA := ih₁ fun x hx ↦ hΓ x (h.mem_iff.mpr hx)
    simp only [CFormula.evalPos_neg, CFormula.evalNeg_imp] at hImp
    simp only [hA, Bool.not_true, Bool.false_or] at hImp
    exact ih₂ fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hImp)
      (fun hx' ↦ hΓ x (h.mem_iff.mpr (List.mem_cons_of_mem _ hx')))

/-! ### Exact Equivalence Between `G3C` and `NC` -/

private lemma perm_tail_mem {β : Type*} {P : β} {Γ Γ' : List β} (h : Γ.Perm (P :: Γ')) :
    ∀ x ∈ Γ', x ∈ Γ :=
  fun _ hx ↦ h.mem_iff.mpr (List.mem_cons_of_mem P hx)

/-- Translation of $\mathtt{G3C}$ derivations into bilateral natural deduction $\mathtt{NC}$
derivations. -/
def G3CDeriv.toNCDeriv {α : Type u} {Γ : List (CFormula α)} {C : CFormula α} :
    G3CDeriv Γ C → NCDeriv Γ C
  | .rf _ h => .ax (h.mem_iff.mpr List.mem_cons_self)
  | .rfNeg _ h => .ax (h.mem_iff.mpr List.mem_cons_self)
  | .andR d₁ d₂ => .andI d₁.toNCDeriv d₂.toNCDeriv
  | .andL A B h d =>
      let hAB : NCDeriv Γ (.conj A B) := .ax (h.mem_iff.mpr List.mem_cons_self)
      let hd := d.toNCDeriv.weaken fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_of_mem A List.mem_cons_self
          · exact List.mem_cons_of_mem A (List.mem_cons_of_mem B (perm_tail_mem h x hx))
      .impE (.andE1 hAB) (.impE (.andE2 hAB) (.impI (.impI hd)))
  | .orR1 d => .orI1 d.toNCDeriv
  | .orR2 d => .orI2 d.toNCDeriv
  | .orL A _ h d₁ d₂ =>
      let hd₁ := d₁.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem A (perm_tail_mem h x hx'))
      let hd₂ := d₂.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem _ (perm_tail_mem h x hx'))
      .orE (.ax (h.mem_iff.mpr List.mem_cons_self)) hd₁ hd₂
  | .impR d => .impI d.toNCDeriv
  | .impL _ B h d₁ d₂ =>
      let hImp : NCDeriv Γ (.imp _ B) := .ax (h.mem_iff.mpr List.mem_cons_self)
      let hB : NCDeriv Γ B := .impE (d₁.toNCDeriv.weaken fun x hx ↦ h.mem_iff.mpr hx) hImp
      let hd₂ := d₂.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem B (perm_tail_mem h x hx'))
      .impE hB (.impI hd₂)
  | .negNegR d => .negNegI d.toNCDeriv
  | .negNegL A h d =>
      let hA : NCDeriv Γ A := .negNegE (.ax (h.mem_iff.mpr List.mem_cons_self))
      let hd := d.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem A (perm_tail_mem h x hx'))
      .impE hA (.impI hd)
  | .negAndR1 d => .negAndI1 d.toNCDeriv
  | .negAndR2 d => .negAndI2 d.toNCDeriv
  | .negAndL A B h d₁ d₂ =>
      let hd₁ := d₁.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem (.neg A) (perm_tail_mem h x hx'))
      let hd₂ := d₂.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem (.neg B) (perm_tail_mem h x hx'))
      .negAndE (.ax (h.mem_iff.mpr List.mem_cons_self)) hd₁ hd₂
  | .negOrR d₁ d₂ => .negOrI d₁.toNCDeriv d₂.toNCDeriv
  | .negOrL A B h d =>
      let hNegOr : NCDeriv Γ (.neg (.disj A B)) := .ax (h.mem_iff.mpr List.mem_cons_self)
      let hd := d.toNCDeriv.weaken fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_of_mem (CFormula.neg A) List.mem_cons_self
          · exact List.mem_cons_of_mem (CFormula.neg A)
              (List.mem_cons_of_mem (CFormula.neg B) (perm_tail_mem h x hx))
      .impE (.negOrE1 hNegOr) (.impE (.negOrE2 hNegOr) (.impI (.impI hd)))
  | .negImpR d => .negImpI d.toNCDeriv
  | .negImpL _ B h d₁ d₂ =>
      let hNegImp : NCDeriv Γ (.neg (.imp _ B)) := .ax (h.mem_iff.mpr List.mem_cons_self)
      let hNegB : NCDeriv Γ (.neg B) :=
        .negImpE (d₁.toNCDeriv.weaken fun x hx ↦ h.mem_iff.mpr hx) hNegImp
      let hd₂ := d₂.toNCDeriv.weaken fun x hx ↦
        (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem (.neg B) (perm_tail_mem h x hx'))
      .impE hNegB (.impI hd₂)

private theorem ncDeriv_to_g3cProves {α : Type u} {Γ : List (CFormula α)} {A : CFormula α}
    (d : NCDeriv Γ A) : G3CProves Γ A := by
  induction d with
  | ax h => exact ⟨G3CDeriv.id _ h⟩
  | negNegI _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.negNegR g⟩
  | @negNegE _ B _ ih =>
    exact G3CProves.cut ih ⟨.negNegL B (.refl _) (G3CDeriv.id B List.mem_cons_self)⟩
  | andI _ _ ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁; obtain ⟨g₂⟩ := ih₂; exact ⟨.andR g₁ g₂⟩
  | @andE1 _ B C _ ih =>
    exact G3CProves.cut ih ⟨.andL B C (.refl _) (G3CDeriv.id B List.mem_cons_self)⟩
  | @andE2 _ B C _ ih =>
    exact G3CProves.cut ih
      ⟨.andL B C (.refl _) (G3CDeriv.id C (List.mem_cons_of_mem B List.mem_cons_self))⟩
  | negAndI1 _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.negAndR1 g⟩
  | negAndI2 _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.negAndR2 g⟩
  | @negAndE _ B C _ _ _ _ ih ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁; obtain ⟨g₂⟩ := ih₂
    exact G3CProves.cut ih ⟨.negAndL B C (.refl _) g₁ g₂⟩
  | orI1 _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.orR1 g⟩
  | orI2 _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.orR2 g⟩
  | @orE _ B C _ _ _ _ ih ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁; obtain ⟨g₂⟩ := ih₂
    exact G3CProves.cut ih ⟨.orL B C (.refl _) g₁ g₂⟩
  | negOrI _ _ ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁; obtain ⟨g₂⟩ := ih₂; exact ⟨.negOrR g₁ g₂⟩
  | @negOrE1 _ B C _ ih =>
    exact G3CProves.cut ih ⟨.negOrL B C (.refl _) (G3CDeriv.id (.neg B) List.mem_cons_self)⟩
  | @negOrE2 _ B C _ ih =>
    exact G3CProves.cut ih
      ⟨.negOrL B C (.refl _)
        (G3CDeriv.id (CFormula.neg C)
          (List.mem_cons_of_mem (CFormula.neg B) List.mem_cons_self))⟩
  | impI _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.impR g⟩
  | @impE _ B C _ _ ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁
    exact G3CProves.cut ih₂
      ⟨.impL B C (.refl _) (g₁.weaken_cons (.imp B C)) (G3CDeriv.id C List.mem_cons_self)⟩
  | negImpI _ ih =>
    obtain ⟨g⟩ := ih; exact ⟨.negImpR g⟩
  | @negImpE _ B C _ _ ih₁ ih₂ =>
    obtain ⟨g₁⟩ := ih₁
    exact G3CProves.cut ih₂
      ⟨.negImpL B C (.refl _) (g₁.weaken_cons (.neg (.imp B C)))
        (G3CDeriv.id (CFormula.neg C) List.mem_cons_self)⟩

/-- Translation of bilateral natural deduction $\mathtt{NC}$ derivations into cut-free
$\mathtt{G3C}$ derivations. -/
noncomputable def NCDeriv.toG3CDeriv {α : Type u} {Γ : List (CFormula α)} {A : CFormula α}
    (d : NCDeriv Γ A) : G3CDeriv Γ A :=
  Classical.choice (ncDeriv_to_g3cProves d)

/-- Exact derivability equivalence between bilateral natural deduction $\mathtt{NC}$ and the
cut-free sequent calculus $\mathtt{G3C}$. -/
theorem ncProves_iff_g3cProves {α : Type u} {Γ : List (CFormula α)} {A : CFormula α} :
    NCProves Γ A ↔ G3CProves Γ A :=
  ⟨fun ⟨d⟩ ↦ ⟨d.toG3CDeriv⟩, fun ⟨d⟩ ↦ ⟨d.toNCDeriv⟩⟩

/-- The sequent calculus $\mathtt{G3C}$ is a connexive logic whenever `α` has at least two
distinct atomic propositions. -/
theorem g3c_isConnexive {α : Type u} [Nontrivial α] :
    IsConnexiveLogic (G3CProves (α := α) []) := by
  simpa only [isConnexiveLogic_def, ← ncProves_iff_g3cProves] using nc_isConnexive (α := α)

end Papers.arxiv_2507_06854
