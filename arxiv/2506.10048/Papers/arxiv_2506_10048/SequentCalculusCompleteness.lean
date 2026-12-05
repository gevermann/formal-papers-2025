/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.SequentCalculusCut
public import Papers.arxiv_2506_10048.BisimulationAndGenCompleteness

/-!
# HOLMS Labelled Sequent Completeness, Adequacy, and `G3KGL` Corollaries

This module establishes Hilbert completeness and full semantic adequacy for the labelled sequent
calculi of Section 1.8 (including Fact 1.8.1 / `fact:modularity-G3K`) of Antonella Bilotta,
*"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **`G3cp` Propositional Completeness & `PaperLib` Equivalence (§1.8.1)**:
  purely propositional predicate `Form.IsPropForm`, multi-world propositional soundness
  `G3cpDeriv.sound_evalProp`, sequent completeness `g3cpDeriv_of_propValid`, tautology adequacy
  `g3cpDeriv_of_isPropTautology` / `g3cpDeriv_iff_isPropTautology`, and exact bidirectional
  equivalence `g3cpDeriv_iff_paperLib_g3Proves` with `PaperLib`'s `PropForm.G3Proves`.
* **Hilbert Completeness & Relational Adequacy (`Fact 1.8.1`)**: derivability of all `KAxiom`
  schemas, parametric Hilbert-to-sequent completeness `g3KExt_complete_hilbert`, and full
  equivalence between `G3K`/`G3KD`..`G3KS5` derivability, Hilbert provability, `CHAR` frame
  validity, and `APPR` finite-frame validity.
* **`G3KGL` Structural Corollaries**: admissibility of transitive box propagation (`L4`) and
  direct derivation of `□A → □□A` in `G3KGLDeriv`.
-/

public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Hilbert-to-Sequent Completeness & Full Semantic Adequacy (`Fact 1.8.1`) -/

/-- Every Hilbert `KAxiom` schema is derivable in `G3KDeriv`. -/
theorem g3K_derives_kAxiom {p : Form} (hp : KAxiom p) (w : ℕ) :
    G3KDeriv [] [.labelled w p] := by
  cases hp with
  | ax_k A B =>
    apply G3KDeriv.impR w A (.imp B A) List.mem_cons_self
    apply G3KDeriv.impR w B A List.mem_cons_self
    exact g3K_ax_general A w (by simp) List.mem_cons_self
  | ax_s A B C =>
    apply G3KDeriv.impR w (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)) List.mem_cons_self
    apply G3KDeriv.impR w (.imp A B) (.imp A C) List.mem_cons_self
    apply G3KDeriv.impR w A C List.mem_cons_self
    apply G3KDeriv.impL w A (.imp B C) (by simp)
    · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
    · apply G3KDeriv.impL w B C List.mem_cons_self
      · apply G3KDeriv.impL w A B (by simp)
        · exact g3K_ax_general A w (by simp) List.mem_cons_self
        · exact g3K_ax_general B w List.mem_cons_self List.mem_cons_self
      · exact g3K_ax_general C w List.mem_cons_self List.mem_cons_self
  | ax_dne A =>
    apply G3KDeriv.impR w (.imp (.imp A .bot) .bot) A List.mem_cons_self
    apply G3KDeriv.impL w (.imp A .bot) .bot List.mem_cons_self
    · apply G3KDeriv.impR w A .bot List.mem_cons_self
      exact g3K_ax_general A w List.mem_cons_self (by simp)
    · exact .botL w List.mem_cons_self
  | iff_imp1 A B =>
    apply G3KDeriv.impR w (.iff A B) (.imp A B) List.mem_cons_self
    apply G3KDeriv.impR w A B List.mem_cons_self
    apply G3KDeriv.iffL w A B (by simp)
    · exact g3K_ax_general B w (by simp) List.mem_cons_self
    · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
  | iff_imp2 A B =>
    apply G3KDeriv.impR w (.iff A B) (.imp B A) List.mem_cons_self
    apply G3KDeriv.impR w B A List.mem_cons_self
    apply G3KDeriv.iffL w A B (by simp)
    · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
    · exact g3K_ax_general B w List.mem_cons_self (by simp)
  | imp_iff A B =>
    apply G3KDeriv.impR w (.imp A B) (.imp (.imp B A) (.iff A B)) List.mem_cons_self
    apply G3KDeriv.impR w (.imp B A) (.iff A B) List.mem_cons_self
    apply G3KDeriv.iffR w A B List.mem_cons_self
    · apply G3KDeriv.impL w A B (by simp)
      · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
      · exact g3K_ax_general B w List.mem_cons_self List.mem_cons_self
    · apply G3KDeriv.impL w B A (by simp)
      · exact g3K_ax_general B w List.mem_cons_self List.mem_cons_self
      · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
  | top_def =>
    apply G3KDeriv.iffR w .top (.imp .bot .bot) List.mem_cons_self
    · apply G3KDeriv.impR w .bot .bot List.mem_cons_self
      exact .botL w List.mem_cons_self
    · exact .topR w List.mem_cons_self
  | neg_def A =>
    apply G3KDeriv.iffR w (.neg A) (.imp A .bot) List.mem_cons_self
    · apply G3KDeriv.impR w A .bot List.mem_cons_self
      apply G3KDeriv.negL w A (by simp)
      exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
    · apply G3KDeriv.negR w A List.mem_cons_self
      apply G3KDeriv.impL w A .bot (by simp)
      · exact g3K_ax_general A w List.mem_cons_self List.mem_cons_self
      · exact .botL w List.mem_cons_self
  | and_def A B =>
    apply G3KDeriv.iffR w (.and A B) (.imp (.imp A (.imp B .bot)) .bot) List.mem_cons_self
    · apply G3KDeriv.andL w A B List.mem_cons_self
      apply G3KDeriv.impR w (.imp A (.imp B .bot)) .bot List.mem_cons_self
      apply G3KDeriv.impL w A (.imp B .bot) List.mem_cons_self
      · exact g3K_ax_general A w (by simp) List.mem_cons_self
      · apply G3KDeriv.impL w B .bot List.mem_cons_self
        · exact g3K_ax_general B w (by simp) List.mem_cons_self
        · exact .botL w List.mem_cons_self
    · apply G3KDeriv.andR w A B List.mem_cons_self
      · apply G3KDeriv.impL w (.imp A (.imp B .bot)) .bot List.mem_cons_self
        · apply G3KDeriv.impR w A (.imp B .bot) List.mem_cons_self
          exact g3K_ax_general A w List.mem_cons_self (by simp)
        · exact .botL w List.mem_cons_self
      · apply G3KDeriv.impL w (.imp A (.imp B .bot)) .bot List.mem_cons_self
        · apply G3KDeriv.impR w A (.imp B .bot) List.mem_cons_self
          apply G3KDeriv.impR w B .bot List.mem_cons_self
          exact g3K_ax_general B w List.mem_cons_self (by simp)
        · exact .botL w List.mem_cons_self
  | or_def A B =>
    apply G3KDeriv.iffR w (.or A B) (.neg (.and (.neg A) (.neg B))) List.mem_cons_self
    · apply G3KDeriv.negR w (.and (.neg A) (.neg B)) List.mem_cons_self
      apply G3KDeriv.andL w (.neg A) (.neg B) List.mem_cons_self
      apply G3KDeriv.negL w A List.mem_cons_self
      apply G3KDeriv.negL w B (by simp)
      apply G3KDeriv.orL w A B (by simp)
      · exact g3K_ax_general A w List.mem_cons_self (by simp)
      · exact g3K_ax_general B w List.mem_cons_self List.mem_cons_self
    · apply G3KDeriv.orR w A B List.mem_cons_self
      apply G3KDeriv.negL w (.and (.neg A) (.neg B)) List.mem_cons_self
      apply G3KDeriv.andR w (.neg A) (.neg B) List.mem_cons_self
      · apply G3KDeriv.negR w A List.mem_cons_self
        exact g3K_ax_general A w List.mem_cons_self (by simp)
      · apply G3KDeriv.negR w B List.mem_cons_self
        exact g3K_ax_general B w List.mem_cons_self (by simp)
  | box_imp A B => exact g3K_derives_K w A B

/-- Parametric Hilbert-to-sequent completeness: if every axiom in `S` is derivable in
`G3KExtDeriv rules`, then every Hilbert theorem `Proves S p` is derivable in `G3KExtDeriv rules`. -/
theorem g3KExt_complete_hilbert {S : Form → Prop} {rules : G3Rule → Prop}
    (hax : ∀ p, S p → ∀ w, G3KExtDeriv rules [] [.labelled w p])
    {p : Form} (hp : Proves S p) (w : ℕ) :
    G3KExtDeriv rules [] [.labelled w p] := by
  have hgen : ∀ {H : Set Form} {q : Form}, ModProves S H q → H = ∅ →
      ∀ u, G3KExtDeriv rules [] [.labelled u q] := by
    intro H q hmp
    induction hmp with
    | kAxiom hk => intro _ u; exact (g3K_derives_kAxiom hk u).toExt
    | sysAxiom hs => intro _ u; exact hax _ hs u
    | hyp hmem => intro hH; subst hH; exact False.elim hmem
    | mp _ _ ih1 ih2 => intro hH u; exact g3KExt_mp_admissible (ih1 hH u) (ih2 hH u)
    | nec _ ih => intro _ u; exact g3KExt_rn_admissible (ih rfl u)
  exact hgen hp rfl w

/-- Hilbert-to-sequent completeness for all 7 modal-cube calculi (`K, D, T, K4, S4, B, S5`). -/
theorem g3K_complete_hilbert {p : Form} (hp : Proves KAx p) (w : ℕ) :
    G3KDeriv [] [.labelled w p] :=
  (g3KExt_complete_hilbert (rules := G3KRules) (fun _ h => False.elim h) hp w).toG3K

theorem g3KD_complete_hilbert {p : Form} (hp : Proves DAx p) (w : ℕ) :
    G3KExtDeriv G3KDRules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ ⟨A, hA⟩ u => hA ▸ g3KD_derives_D u A) hp w

theorem g3KT_complete_hilbert {p : Form} (hp : Proves TAx p) (w : ℕ) :
    G3KExtDeriv G3KTRules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ ⟨A, hA⟩ u => hA ▸ g3KT_derives_T u A) hp w

theorem g3KK4_complete_hilbert {p : Form} (hp : Proves K4Ax p) (w : ℕ) :
    G3KExtDeriv G3KK4Rules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ ⟨A, hA⟩ u => hA ▸ g3KK4_derives_4 u A) hp w

theorem g3KS4_complete_hilbert {p : Form} (hp : Proves S4Ax p) (w : ℕ) :
    G3KExtDeriv G3KS4Rules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ h u => by
    rcases h with ⟨A, rfl⟩ | ⟨A, rfl⟩
    · exact (g3KT_derives_T u A).mono (fun _ hr => Or.inl hr)
    · exact (g3KK4_derives_4 u A).mono (fun _ hr => Or.inr hr)) hp w

theorem g3KB_complete_hilbert {p : Form} (hp : Proves BAx p) (w : ℕ) :
    G3KExtDeriv G3KBRules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ h u => by
    rcases h with ⟨A, rfl⟩ | ⟨A, rfl⟩
    · exact (g3KT_derives_T u A).mono (fun _ hr => Or.inl hr)
    · exact g3KB_derives_B u A) hp w

theorem g3KS5_complete_hilbert {p : Form} (hp : Proves S5Ax p) (w : ℕ) :
    G3KExtDeriv G3KS5Rules [] [.labelled w p] :=
  g3KExt_complete_hilbert (fun _ h u => by
    rcases h with ⟨A, rfl⟩ | ⟨A, rfl⟩
    · exact (g3KT_derives_T u A).mono (fun _ hr => Or.inl hr)
    · exact g3KS5_derives_5 u A) hp w

/-- **Fact 1.8.1 (`fact:modularity-G3K`) — Equivalence of Labelled Sequent Calculi and Hilbert
Systems**: for all 7 systems of the modal cube, `G3K*` derivability of `[] ⇒ [w : p]` is
equivalent to Hilbert provability `Proves S p`. -/
theorem g3K_iff_proves (w : ℕ) (p : Form) :
    G3KDeriv [] [.labelled w p] ↔ Proves KAx p :=
  ⟨fun hd => K_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn hd.sound),
    fun hp => g3K_complete_hilbert hp w⟩

theorem g3KD_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KDRules [] [.labelled w p] ↔ Proves DAx p :=
  ⟨fun hd => D_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KDRules.sound hd)),
    fun hp => g3KD_complete_hilbert hp w⟩

theorem g3KT_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KTRules [] [.labelled w p] ↔ Proves TAx p :=
  ⟨fun hd => T_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KTRules.sound hd)),
    fun hp => g3KT_complete_hilbert hp w⟩

theorem g3KK4_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KK4Rules [] [.labelled w p] ↔ Proves K4Ax p :=
  ⟨fun hd => K4_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KK4Rules.sound hd)),
    fun hp => g3KK4_complete_hilbert hp w⟩

theorem g3KS4_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KS4Rules [] [.labelled w p] ↔ Proves S4Ax p :=
  ⟨fun hd => S4_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KS4Rules.sound hd)),
    fun hp => g3KS4_complete_hilbert hp w⟩

theorem g3KB_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KBRules [] [.labelled w p] ↔ Proves BAx p :=
  ⟨fun hd => B_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KBRules.sound hd)),
    fun hp => g3KB_complete_hilbert hp w⟩

theorem g3KS5_iff_proves (w : ℕ) (p : Form) :
    G3KExtDeriv G3KS5Rules [] [.labelled w p] ↔ Proves S5Ax p :=
  ⟨fun hd => S5_CHAR_COMPLETENESS_THM_GEN (α := ℕ) (valid_of_seqValidOn (G3KS5Rules.sound hd)),
    fun hp => g3KS5_complete_hilbert hp w⟩

/-- **Fact 1.8.1 (`fact:modularity-G3K`) — Full Soundness and Completeness of `G3K`..`G3KS5`**:
over any infinite carrier `α`, labelled sequent derivability is equivalent to validity over the
corresponding characteristic Kripke frame class. -/
theorem g3K_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KDeriv [] [.labelled w p] ↔ valid (FRAME : Set (Set α × (α → α → Prop))) p :=
  (g3K_iff_proves w p).trans (K_CHAR_ADEQUACY p)

theorem g3KD_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KDRules [] [.labelled w p] ↔ valid (SER : Set (Set α × (α → α → Prop))) p :=
  (g3KD_iff_proves w p).trans (D_CHAR_ADEQUACY p)

theorem g3KT_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KTRules [] [.labelled w p] ↔ valid (REFL : Set (Set α × (α → α → Prop))) p :=
  (g3KT_iff_proves w p).trans (T_CHAR_ADEQUACY p)

theorem g3KK4_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KK4Rules [] [.labelled w p] ↔ valid (TRANS : Set (Set α × (α → α → Prop))) p :=
  (g3KK4_iff_proves w p).trans (K4_CHAR_ADEQUACY p)

theorem g3KS4_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KS4Rules [] [.labelled w p] ↔
      valid (S4Frame : Set (Set α × (α → α → Prop))) p :=
  (g3KS4_iff_proves w p).trans (S4_CHAR_ADEQUACY p)

theorem g3KB_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KBRules [] [.labelled w p] ↔
      valid (BFrame : Set (Set α × (α → α → Prop))) p :=
  (g3KB_iff_proves w p).trans (B_CHAR_ADEQUACY p)

theorem g3KS5_adequacy {α : Type u} [Infinite α] (w : ℕ) (p : Form) :
    G3KExtDeriv G3KS5Rules [] [.labelled w p] ↔
      valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  (g3KS5_iff_proves w p).trans (S5_CHAR_ADEQUACY p)

/-! ## `G3KGL` Structural Corollaries -/

/-- Derived transitivity-box propagation rule in `G3KGLDeriv`: from `w R x, x R z, w : □A ∈ Γ`,
`z : A` can be introduced on the left via `trans` + `boxL`. -/
theorem G3KGLDeriv.elim_box_trans {w x z : ℕ} {A : Form} {Γ Δ : List LSFormula}
    (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) (hb : .labelled w (.box A) ∈ Γ)
    (hd : G3KGLDeriv (.labelled z A :: Γ) Δ) : G3KGLDeriv Γ Δ :=
  .trans w x z h1 h2
    (.boxL w z A List.mem_cons_self (List.mem_cons_of_mem _ hb)
      (hd.weak (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (fun _ h => h)))

/-- Direct derivation of transitivity schema `4` (`□A → □□A`) in `G3KGLDeriv`. -/
theorem g3KGL_derives_4 (w : ℕ) (A : Form) :
    G3KGLDeriv [] [.labelled w (.imp (.box A) (.box (.box A)))] := by
  apply G3KGLDeriv.impR w (.box A) (.box (.box A)) List.mem_cons_self
  refine .boxRLob w (w + 1) (.box A) List.mem_cons_self (by simp) ?_
  refine .boxRLob (w + 1) (w + 2) A List.mem_cons_self (by simp) ?_
  exact G3KGLDeriv.elim_box_trans (w := w) (x := w + 1) (z := w + 2) (by simp) (by simp) (by simp)
    (g3KGL_ax_general A (w + 2) List.mem_cons_self List.mem_cons_self)

/-! ## Section 1.8.1: `G3cp` Propositional Completeness & `PaperLib` Equivalence -/

/-- Predicate characterizing purely propositional formulas in `Form` (containing no `□`
subformula). -/
def Form.IsPropForm : Form → Prop
  | .bot => True
  | .top => True
  | .atom _ => True
  | .neg A => A.IsPropForm
  | .and A B => A.IsPropForm ∧ B.IsPropForm
  | .or A B => A.IsPropForm ∧ B.IsPropForm
  | .imp A B => A.IsPropForm ∧ B.IsPropForm
  | .iff A B => A.IsPropForm ∧ B.IsPropForm
  | .box _ => False

@[simp] theorem Form.isPropForm_bot : Form.bot.IsPropForm ↔ True := Iff.rfl
@[simp] theorem Form.isPropForm_top : Form.top.IsPropForm ↔ True := Iff.rfl
@[simp] theorem Form.isPropForm_atom (a : String) : (Form.atom a).IsPropForm ↔ True := Iff.rfl
@[simp] theorem Form.isPropForm_neg (A : Form) : (Form.neg A).IsPropForm ↔ A.IsPropForm := Iff.rfl
@[simp] theorem Form.isPropForm_and (A B : Form) :
    (Form.and A B).IsPropForm ↔ A.IsPropForm ∧ B.IsPropForm := Iff.rfl
@[simp] theorem Form.isPropForm_or (A B : Form) :
    (Form.or A B).IsPropForm ↔ A.IsPropForm ∧ B.IsPropForm := Iff.rfl
@[simp] theorem Form.isPropForm_imp (A B : Form) :
    (Form.imp A B).IsPropForm ↔ A.IsPropForm ∧ B.IsPropForm := Iff.rfl
@[simp] theorem Form.isPropForm_iff (A B : Form) :
    (Form.iff A B).IsPropForm ↔ A.IsPropForm ∧ B.IsPropForm := Iff.rfl
@[simp] theorem Form.isPropForm_box (A : Form) : (Form.box A).IsPropForm ↔ False := Iff.rfl

/-- Every formula translated from `PaperLib`'s `PropForm String` is purely propositional. -/
theorem formOfPropForm_isPropForm (p : PropForm String) : (formOfPropForm p).IsPropForm := by
  induction p with
  | var _ => trivial
  | bot => trivial
  | imp _ _ ihp ihq => exact ⟨ihp, ihq⟩

/-- Propositional soundness of `G3cpDeriv` with respect to per-world truth-table valuations
`v : ℕ → Form → Bool` (`Modal-Logic.tex`, §1.8.1). -/
theorem G3cpDeriv.sound_evalProp {Γ Δ : List LSFormula} (hd : G3cpDeriv Γ Δ)
    (v : ℕ → Form → Bool)
    (hΓ : ∀ w A, .labelled w A ∈ Γ → evalProp (v w) A = true) :
    ∃ w B, .labelled w B ∈ Δ ∧ evalProp (v w) B = true := by
  induction hd with
  | ax w a hL hR =>
    exact ⟨w, .atom a, hR, hΓ w (.atom a) hL⟩
  | botL w h =>
    have hb := hΓ w .bot h
    simp only [evalProp_bot] at hb
    exact absurd hb (by decide)
  | topR w h =>
    exact ⟨w, .top, h, rfl⟩
  | negL w A h _ ih =>
    rcases ih hΓ with ⟨u, B, hmem, hval⟩
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      have hneg := hΓ w (.neg A) h
      simp only [evalProp_neg, hval] at hneg
      exact absurd hneg (by decide)
    · exact ⟨u, B, hmem', hval⟩
  | negR w A h _ ih =>
    cases hA : evalProp (v w) A
    · exact ⟨w, .neg A, h, by simp [hA]⟩
    · refine ih fun u B hmem => ?_
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hA
      · exact hΓ u B hmem'
  | andL w A B h _ ih =>
    have hAB := hΓ w (.and A B) h
    simp only [evalProp_and, Bool.and_eq_true] at hAB
    refine ih fun u C hmem => ?_
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq; exact hAB.1
    · rcases List.mem_cons.mp hmem' with heq2 | hmem''
      · cases heq2; exact hAB.2
      · exact hΓ u C hmem''
  | andR w A B h _ _ ih1 ih2 =>
    cases hA : evalProp (v w) A
    · rcases ih1 hΓ with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; rw [hA] at hval; exact absurd hval (by decide)
      · exact ⟨u, C, hmem', hval⟩
    · cases hB : evalProp (v w) B
      · rcases ih2 hΓ with ⟨u, C, hmem, hval⟩
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; rw [hB] at hval; exact absurd hval (by decide)
        · exact ⟨u, C, hmem', hval⟩
      · exact ⟨w, .and A B, h, by simp [hA, hB]⟩
  | orL w A B h _ _ ih1 ih2 =>
    have hAB := hΓ w (.or A B) h
    simp only [evalProp_or, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · refine ih1 fun u C hmem => ?_
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hA
      · exact hΓ u C hmem'
    · refine ih2 fun u C hmem => ?_
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hB
      · exact hΓ u C hmem'
  | orR w A B h _ ih =>
    rcases ih hΓ with ⟨u, C, hmem, hval⟩
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq
      exact ⟨w, .or A B, h, by simp [hval]⟩
    · rcases List.mem_cons.mp hmem' with heq2 | hmem''
      · cases heq2
        exact ⟨w, .or A B, h, by simp [hval]⟩
      · exact ⟨u, C, hmem'', hval⟩
  | impL w A B h _ _ ih1 ih2 =>
    have hAB := hΓ w (.imp A B) h
    cases hA : evalProp (v w) A
    · rcases ih1 hΓ with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; rw [hA] at hval; exact absurd hval (by decide)
      · exact ⟨u, C, hmem', hval⟩
    · simp only [evalProp_imp, hA, Bool.not_true, Bool.false_or] at hAB
      refine ih2 fun u C hmem => ?_
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hAB
      · exact hΓ u C hmem'
  | impR w A B h _ ih =>
    cases hA : evalProp (v w) A
    · exact ⟨w, .imp A B, h, by simp [hA]⟩
    · rcases ih (fun u C hmem => by
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact hA
        · exact hΓ u C hmem') with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq
        exact ⟨w, .imp A B, h, by simp [hval]⟩
      · exact ⟨u, C, hmem', hval⟩
  | iffL w A B h _ _ ih1 ih2 =>
    have hAB := hΓ w (.iff A B) h
    simp only [evalProp_iff, beq_iff_eq] at hAB
    cases hA : evalProp (v w) A
    · have hB : evalProp (v w) B = false := hAB.symm.trans hA
      rcases ih2 hΓ with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; rw [hA] at hval; exact absurd hval (by decide)
      · rcases List.mem_cons.mp hmem' with heq2 | hmem''
        · cases heq2; rw [hB] at hval; exact absurd hval (by decide)
        · exact ⟨u, C, hmem'', hval⟩
    · have hB : evalProp (v w) B = true := hAB.symm.trans hA
      refine ih1 fun u C hmem => ?_
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact hA
      · rcases List.mem_cons.mp hmem' with heq2 | hmem''
        · cases heq2; exact hB
        · exact hΓ u C hmem''
  | iffR w A B h _ _ ih1 ih2 =>
    cases hA : evalProp (v w) A <;> cases hB : evalProp (v w) B
    · exact ⟨w, .iff A B, h, by simp [hA, hB]⟩
    · rcases ih2 (fun u C hmem => by
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact hB
        · exact hΓ u C hmem') with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; rw [hA] at hval; exact absurd hval (by decide)
      · exact ⟨u, C, hmem', hval⟩
    · rcases ih1 (fun u C hmem => by
        rcases List.mem_cons.mp hmem with heq | hmem'
        · cases heq; exact hA
        · exact hΓ u C hmem') with ⟨u, C, hmem, hval⟩
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; rw [hB] at hval; exact absurd hval (by decide)
      · exact ⟨u, C, hmem', hval⟩
    · exact ⟨w, .iff A B, h, by simp [hA, hB]⟩

private def formPropSize : Form → ℕ
  | .bot => 0
  | .top => 0
  | .atom _ => 0
  | .box _ => 0
  | .neg A => formPropSize A + 1
  | .and A B => formPropSize A + formPropSize B + 1
  | .or A B => formPropSize A + formPropSize B + 1
  | .imp A B => formPropSize A + formPropSize B + 1
  | .iff A B => formPropSize A + formPropSize B + 1

private def lsPropSize : LSFormula → ℕ
  | .labelled _ A => formPropSize A
  | .rel _ _ => 0

private def seqPropSize (Γ Δ : List LSFormula) : ℕ :=
  (Γ.map lsPropSize).sum + (Δ.map lsPropSize).sum

private theorem exists_pos_of_sum_pos {l : List LSFormula}
    (h : 0 < (l.map lsPropSize).sum) :
    ∃ l₁ φ l₂, l = l₁ ++ φ :: l₂ ∧ 0 < lsPropSize φ := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    by_cases ha : 0 < lsPropSize a
    · exact ⟨[], a, t, rfl, ha⟩
    · have ht : 0 < (t.map lsPropSize).sum := by omega
      obtain ⟨l₁, φ, l₂, rfl, hφ⟩ := ih ht
      exact ⟨a :: l₁, φ, l₂, rfl, hφ⟩

private theorem sum_map_append_cons (l₁ l₂ : List LSFormula) (φ : LSFormula) :
    ((l₁ ++ φ :: l₂).map lsPropSize).sum =
      ((l₁ ++ l₂).map lsPropSize).sum + lsPropSize φ := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem lsPropSize_eq_zero_of_sum_eq_zero {l : List LSFormula}
    (h : (l.map lsPropSize).sum = 0) {φ : LSFormula} (hmem : φ ∈ l) :
    lsPropSize φ = 0 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · omega
    · exact ih (by omega) hmem'

private theorem mem_append_cons_of_mem_append {l₁ l₂ : List LSFormula} {x y : LSFormula}
    (h : x ∈ l₁ ++ l₂) : x ∈ l₁ ++ y :: l₂ := by
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

private theorem mem_append_or_eq {l₁ l₂ : List LSFormula} {x y : LSFormula}
    (h : x ∈ l₁ ++ y :: l₂) : x = y ∨ x ∈ l₁ ++ l₂ := by
  rcases List.mem_append.mp h with h1 | h2
  · exact Or.inr (List.mem_append_left _ h1)
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ h2')

private def AllProp (l : List LSFormula) : Prop :=
  ∀ φ ∈ l, ∃ w A, φ = .labelled w A ∧ A.IsPropForm

private theorem AllProp.cons {w : ℕ} {A : Form} {l : List LSFormula}
    (hA : A.IsPropForm) (hl : AllProp l) : AllProp (.labelled w A :: l) := by
  intro φ hφ
  rcases List.mem_cons.mp hφ with rfl | hφ'
  · exact ⟨w, A, rfl, hA⟩
  · exact hl φ hφ'

private theorem mem_cons_mono {a : LSFormula} {l l' : List LSFormula}
    (hsub : ∀ x ∈ l, x ∈ l') : ∀ x ∈ a :: l, x ∈ a :: l' := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hsub x hx')

/-- Syntactic sequent completeness of `G3cpDeriv` for purely propositional labelled sequents
(`Modal-Logic.tex`, §1.8.1): any propositional sequent valid under all per-world boolean valuations
is derivable in `G3cpDeriv`. -/
theorem g3cpDeriv_of_propValid {Γ Δ : List LSFormula}
    (hΓprop : ∀ φ ∈ Γ, ∃ w A, φ = .labelled w A ∧ A.IsPropForm)
    (hΔprop : ∀ ψ ∈ Δ, ∃ w B, ψ = .labelled w B ∧ B.IsPropForm)
    (hval : ∀ v : ℕ → Form → Bool,
      (∀ w A, .labelled w A ∈ Γ → evalProp (v w) A = true) →
      ∃ w B, .labelled w B ∈ Δ ∧ evalProp (v w) B = true) :
    G3cpDeriv Γ Δ := by
  suffices hmain : ∀ n (Γ Δ : List LSFormula), seqPropSize Γ Δ = n →
      AllProp Γ → AllProp Δ →
      (∀ v : ℕ → Form → Bool,
        (∀ w A, .labelled w A ∈ Γ → evalProp (v w) A = true) →
        ∃ w B, .labelled w B ∈ Δ ∧ evalProp (v w) B = true) →
      G3cpDeriv Γ Δ from hmain (seqPropSize Γ Δ) Γ Δ rfl hΓprop hΔprop hval
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ hn hΓprop hΔprop hval
    by_cases hΓpos : 0 < (Γ.map lsPropSize).sum
    · obtain ⟨Γ₁, φ, Γ₂, rfl, hφpos⟩ := exists_pos_of_sum_pos hΓpos
      have hφmem : φ ∈ Γ₁ ++ φ :: Γ₂ := List.mem_append_right _ List.mem_cons_self
      obtain ⟨w, C, rfl, hCprop⟩ := hΓprop φ hφmem
      let Γ' : List LSFormula := Γ₁ ++ Γ₂
      have hsub : ∀ x ∈ Γ', x ∈ Γ₁ ++ .labelled w C :: Γ₂ :=
        fun _ hx => mem_append_cons_of_mem_append hx
      have hΓ'prop : AllProp Γ' := fun x hx => hΓprop x (hsub x hx)
      cases C with
      | bot => simp [lsPropSize, formPropSize] at hφpos
      | top => simp [lsPropSize, formPropSize] at hφpos
      | atom _ => simp [lsPropSize, formPropSize] at hφpos
      | box _ => simp [lsPropSize, formPropSize] at hφpos
      | neg A =>
        have hlt : seqPropSize Γ' (.labelled w A :: Δ) < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hd := ih _ hlt Γ' (.labelled w A :: Δ) rfl hΓ'prop (hΔprop.cons hCprop) fun v hv => by
          cases hA : evalProp (v w) A
          · obtain ⟨u, B, hBmem, hBval⟩ := hval v fun u D hD => by
              rcases mem_append_or_eq hD with heq | hD'
              · cases heq; simp [hA]
              · exact hv u D hD'
            exact ⟨u, B, List.mem_cons_of_mem _ hBmem, hBval⟩
          · exact ⟨w, A, List.mem_cons_self, hA⟩
        exact G3cpDeriv.negL w A hφmem (hd.weak hsub fun _ h => h)
      | and A B =>
        have hlt : seqPropSize (.labelled w A :: .labelled w B :: Γ') Δ < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hd := ih _ hlt (.labelled w A :: .labelled w B :: Γ') Δ rfl
            ((hΓ'prop.cons hCprop.2).cons hCprop.1) hΔprop fun v hv => by
          refine hval v fun u D hD => ?_
          rcases mem_append_or_eq hD with heq | hD'
          · cases heq
            simp [hv w A List.mem_cons_self, hv w B (List.mem_cons_of_mem _ List.mem_cons_self)]
          · exact hv u D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD'))
        exact G3cpDeriv.andL w A B hφmem
          (hd.weak (mem_cons_mono (mem_cons_mono hsub)) fun _ h => h)
      | or A B =>
        have hlt1 : seqPropSize (.labelled w A :: Γ') Δ < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hlt2 : seqPropSize (.labelled w B :: Γ') Δ < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hd1 := ih _ hlt1 (.labelled w A :: Γ') Δ rfl (hΓ'prop.cons hCprop.1) hΔprop
            fun v hv => hval v fun u D hD => by
              rcases mem_append_or_eq hD with heq | hD'
              · cases heq; simp [hv w A List.mem_cons_self]
              · exact hv u D (List.mem_cons_of_mem _ hD')
        have hd2 := ih _ hlt2 (.labelled w B :: Γ') Δ rfl (hΓ'prop.cons hCprop.2) hΔprop
            fun v hv => hval v fun u D hD => by
              rcases mem_append_or_eq hD with heq | hD'
              · cases heq; simp [hv w B List.mem_cons_self]
              · exact hv u D (List.mem_cons_of_mem _ hD')
        exact G3cpDeriv.orL w A B hφmem
          (hd1.weak (mem_cons_mono hsub) fun _ h => h)
          (hd2.weak (mem_cons_mono hsub) fun _ h => h)
      | imp A B =>
        have hlt1 : seqPropSize Γ' (.labelled w A :: Δ) < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hlt2 : seqPropSize (.labelled w B :: Γ') Δ < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hd1 := ih _ hlt1 Γ' (.labelled w A :: Δ) rfl hΓ'prop (hΔprop.cons hCprop.1)
            fun v hv => by
              cases hA : evalProp (v w) A
              · obtain ⟨u, E, hEmem, hEval⟩ := hval v fun u D hD => by
                  rcases mem_append_or_eq hD with heq | hD'
                  · cases heq; simp [hA]
                  · exact hv u D hD'
                exact ⟨u, E, List.mem_cons_of_mem _ hEmem, hEval⟩
              · exact ⟨w, A, List.mem_cons_self, hA⟩
        have hd2 := ih _ hlt2 (.labelled w B :: Γ') Δ rfl (hΓ'prop.cons hCprop.2) hΔprop
            fun v hv => hval v fun u D hD => by
              rcases mem_append_or_eq hD with heq | hD'
              · cases heq; simp [hv w B List.mem_cons_self]
              · exact hv u D (List.mem_cons_of_mem _ hD')
        exact G3cpDeriv.impL w A B hφmem
          (hd1.weak hsub fun _ h => h)
          (hd2.weak (mem_cons_mono hsub) fun _ h => h)
      | iff A B =>
        have hlt1 : seqPropSize (.labelled w A :: .labelled w B :: Γ') Δ < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hlt2 : seqPropSize Γ' (.labelled w A :: .labelled w B :: Δ) < n := by
          rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
            lsPropSize, formPropSize, Γ']; omega
        have hd1 := ih _ hlt1 (.labelled w A :: .labelled w B :: Γ') Δ rfl
            ((hΓ'prop.cons hCprop.2).cons hCprop.1) hΔprop fun v hv => hval v fun u D hD => by
              rcases mem_append_or_eq hD with heq | hD'
              · cases heq
                simp [hv w A List.mem_cons_self, hv w B (List.mem_cons_of_mem _ List.mem_cons_self)]
              · exact hv u D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD'))
        have hd2 := ih _ hlt2 Γ' (.labelled w A :: .labelled w B :: Δ) rfl
            hΓ'prop ((hΔprop.cons hCprop.2).cons hCprop.1) fun v hv => by
              cases hA : evalProp (v w) A
              · cases hB : evalProp (v w) B
                · obtain ⟨u, E, hEmem, hEval⟩ := hval v fun u D hD => by
                    rcases mem_append_or_eq hD with heq | hD'
                    · cases heq; simp [hA, hB]
                    · exact hv u D hD'
                  exact ⟨u, E, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hEmem), hEval⟩
                · exact ⟨w, B, List.mem_cons_of_mem _ List.mem_cons_self, hB⟩
              · exact ⟨w, A, List.mem_cons_self, hA⟩
        exact G3cpDeriv.iffL w A B hφmem
          (hd1.weak (mem_cons_mono (mem_cons_mono hsub)) fun _ h => h)
          (hd2.weak hsub fun _ h => h)
    · by_cases hΔpos : 0 < (Δ.map lsPropSize).sum
      · obtain ⟨Δ₁, ψ, Δ₂, rfl, hψpos⟩ := exists_pos_of_sum_pos hΔpos
        have hψmem : ψ ∈ Δ₁ ++ ψ :: Δ₂ := List.mem_append_right _ List.mem_cons_self
        obtain ⟨w, C, rfl, hCprop⟩ := hΔprop ψ hψmem
        let Δ' : List LSFormula := Δ₁ ++ Δ₂
        have hsub : ∀ x ∈ Δ', x ∈ Δ₁ ++ .labelled w C :: Δ₂ :=
          fun _ hx => mem_append_cons_of_mem_append hx
        have hΔ'prop : AllProp Δ' := fun x hx => hΔprop x (hsub x hx)
        cases C with
        | bot => simp [lsPropSize, formPropSize] at hψpos
        | top => simp [lsPropSize, formPropSize] at hψpos
        | atom _ => simp [lsPropSize, formPropSize] at hψpos
        | box _ => simp [lsPropSize, formPropSize] at hψpos
        | neg A =>
          have hlt : seqPropSize (.labelled w A :: Γ) Δ' < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hd := ih _ hlt (.labelled w A :: Γ) Δ' rfl (hΓprop.cons hCprop) hΔ'prop
              fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ :=
                  hval v fun u D hD => hv u D (List.mem_cons_of_mem _ hD)
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  have hA := hv w A List.mem_cons_self
                  simp only [evalProp_neg, hA] at hEval
                  exact absurd hEval (by decide)
                · exact ⟨u, E, hE', hEval⟩
          exact G3cpDeriv.negR w A hψmem (hd.weak (fun _ h => h) hsub)
        | and A B =>
          have hlt1 : seqPropSize Γ (.labelled w A :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hlt2 : seqPropSize Γ (.labelled w B :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hd1 := ih _ hlt1 Γ (.labelled w A :: Δ') rfl hΓprop (hΔ'prop.cons hCprop.1)
              fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ := hval v hv
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  simp only [evalProp_and, Bool.and_eq_true] at hEval
                  exact ⟨w, A, List.mem_cons_self, hEval.1⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ hE', hEval⟩
          have hd2 := ih _ hlt2 Γ (.labelled w B :: Δ') rfl hΓprop (hΔ'prop.cons hCprop.2)
              fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ := hval v hv
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  simp only [evalProp_and, Bool.and_eq_true] at hEval
                  exact ⟨w, B, List.mem_cons_self, hEval.2⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ hE', hEval⟩
          exact G3cpDeriv.andR w A B hψmem
            (hd1.weak (fun _ h => h) (mem_cons_mono hsub))
            (hd2.weak (fun _ h => h) (mem_cons_mono hsub))
        | or A B =>
          have hlt : seqPropSize Γ (.labelled w A :: .labelled w B :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hd := ih _ hlt Γ (.labelled w A :: .labelled w B :: Δ') rfl
              hΓprop ((hΔ'prop.cons hCprop.2).cons hCprop.1) fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ := hval v hv
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  simp only [evalProp_or, Bool.or_eq_true] at hEval
                  rcases hEval with hA | hB
                  · exact ⟨w, A, List.mem_cons_self, hA⟩
                  · exact ⟨w, B, List.mem_cons_of_mem _ List.mem_cons_self, hB⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE'), hEval⟩
          exact G3cpDeriv.orR w A B hψmem
            (hd.weak (fun _ h => h) (mem_cons_mono (mem_cons_mono hsub)))
        | imp A B =>
          have hlt : seqPropSize (.labelled w A :: Γ) (.labelled w B :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hd := ih _ hlt (.labelled w A :: Γ) (.labelled w B :: Δ') rfl
              (hΓprop.cons hCprop.1) (hΔ'prop.cons hCprop.2) fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ :=
                  hval v fun u D hD => hv u D (List.mem_cons_of_mem _ hD)
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  have hA := hv w A List.mem_cons_self
                  simp only [evalProp_imp, hA, Bool.not_true, Bool.false_or] at hEval
                  exact ⟨w, B, List.mem_cons_self, hEval⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ hE', hEval⟩
          exact G3cpDeriv.impR w A B hψmem (hd.weak (fun _ h => h) (mem_cons_mono hsub))
        | iff A B =>
          have hlt1 : seqPropSize (.labelled w A :: Γ) (.labelled w B :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hlt2 : seqPropSize (.labelled w B :: Γ) (.labelled w A :: Δ') < n := by
            rw [← hn]; simp only [seqPropSize, sum_map_append_cons, List.map_cons, List.sum_cons,
              lsPropSize, formPropSize, Δ']; omega
          have hd1 := ih _ hlt1 (.labelled w A :: Γ) (.labelled w B :: Δ') rfl
              (hΓprop.cons hCprop.1) (hΔ'prop.cons hCprop.2) fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ :=
                  hval v fun u D hD => hv u D (List.mem_cons_of_mem _ hD)
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  have hA := hv w A List.mem_cons_self
                  simp only [evalProp_iff, hA, beq_iff_eq] at hEval
                  exact ⟨w, B, List.mem_cons_self, hEval.symm⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ hE', hEval⟩
          have hd2 := ih _ hlt2 (.labelled w B :: Γ) (.labelled w A :: Δ') rfl
              (hΓprop.cons hCprop.2) (hΔ'prop.cons hCprop.1) fun v hv => by
                obtain ⟨u, E, hEmem, hEval⟩ :=
                  hval v fun u D hD => hv u D (List.mem_cons_of_mem _ hD)
                rcases mem_append_or_eq hEmem with heq | hE'
                · cases heq
                  have hB := hv w B List.mem_cons_self
                  simp only [evalProp_iff, hB, beq_iff_eq] at hEval
                  exact ⟨w, A, List.mem_cons_self, hEval⟩
                · exact ⟨u, E, List.mem_cons_of_mem _ hE', hEval⟩
          exact G3cpDeriv.iffR w A B hψmem
            (hd1.weak (fun _ h => h) (mem_cons_mono hsub))
            (hd2.weak (fun _ h => h) (mem_cons_mono hsub))
      · have hΓzero : (Γ.map lsPropSize).sum = 0 := by omega
        have hΔzero : (Δ.map lsPropSize).sum = 0 := by omega
        by_cases hbot : ∃ w, LSFormula.labelled w .bot ∈ Γ
        · obtain ⟨w, hw⟩ := hbot
          exact .botL w hw
        · by_cases htop : ∃ w, LSFormula.labelled w .top ∈ Δ
          · obtain ⟨w, hw⟩ := htop
            exact .topR w hw
          · by_cases hax : ∃ w a,
                LSFormula.labelled w (.atom a) ∈ Γ ∧ LSFormula.labelled w (.atom a) ∈ Δ
            · obtain ⟨w, a, hL, hR⟩ := hax
              exact .ax w a hL hR
            · exfalso
              let v : ℕ → Form → Bool := fun w f =>
                match f with
                | .atom a => decide (LSFormula.labelled w (.atom a) ∈ Γ)
                | _ => false
              have hv : ∀ w A, LSFormula.labelled w A ∈ Γ → evalProp (v w) A = true := by
                intro w A hmem
                obtain ⟨u, A', heq, hAprop⟩ := hΓprop _ hmem
                cases heq
                have hsz : formPropSize A = 0 :=
                  lsPropSize_eq_zero_of_sum_eq_zero hΓzero hmem
                cases A with
                | bot => exact False.elim (hbot ⟨w, hmem⟩)
                | top => rfl
                | atom a => simp [v, hmem]
                | neg _ => simp [formPropSize] at hsz
                | and _ _ => simp [formPropSize] at hsz
                | or _ _ => simp [formPropSize] at hsz
                | imp _ _ => simp [formPropSize] at hsz
                | iff _ _ => simp [formPropSize] at hsz
                | box _ => exact False.elim hAprop
              obtain ⟨w, B, hBmem, hBval⟩ := hval v hv
              obtain ⟨u, B', heq, hBprop⟩ := hΔprop _ hBmem
              cases heq
              have hsz : formPropSize B = 0 :=
                lsPropSize_eq_zero_of_sum_eq_zero hΔzero hBmem
              cases B with
              | bot => simp at hBval
              | top => exact htop ⟨w, hBmem⟩
              | atom a =>
                simp only [evalProp_atom, v, decide_eq_true_eq] at hBval
                exact hax ⟨w, a, hBval, hBmem⟩
              | neg _ => simp [formPropSize] at hsz
              | and _ _ => simp [formPropSize] at hsz
              | or _ _ => simp [formPropSize] at hsz
              | imp _ _ => simp [formPropSize] at hsz
              | iff _ _ => simp [formPropSize] at hsz
              | box _ => exact False.elim hBprop

/-- Propositional completeness of `G3cpDeriv` for classical tautologies (`Modal-Logic.tex`,
§1.8.1): every purely propositional tautology `p` is derivable as `[] ⇒ [w : p]` in `G3cpDeriv`. -/
theorem g3cpDeriv_of_isPropTautology {p : Form} (hprop : p.IsPropForm)
    (htaut : IsPropTautology p) (w : ℕ) :
    G3cpDeriv [] [.labelled w p] :=
  g3cpDeriv_of_propValid
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun ψ hψ => by
      rw [List.mem_singleton] at hψ
      exact ⟨w, p, hψ, hprop⟩)
    (fun v _ => ⟨w, p, List.mem_cons_self, htaut (v w)⟩)

/-- Full soundness and completeness of `G3cpDeriv` for purely propositional formulas
(`Modal-Logic.tex`, §1.8.1). -/
theorem g3cpDeriv_iff_isPropTautology {p : Form} (hprop : p.IsPropForm) (w : ℕ) :
    G3cpDeriv [] [.labelled w p] ↔ IsPropTautology p := by
  constructor
  · intro hd v
    obtain ⟨u, B, hmem, hval⟩ := hd.sound_evalProp (fun _ => v) (fun _ _ h => by cases h)
    rw [List.mem_singleton] at hmem
    cases hmem
    exact hval
  · intro htaut
    exact g3cpDeriv_of_isPropTautology hprop htaut w

/-- Inverse bridge from `G3cpDeriv` on translated `PropForm String` sequents back to
`PaperLib`'s `PropForm.G3Proves`. -/
theorem paperLib_g3Proves_of_g3cpDeriv {w : ℕ} {Γ Δ : List (PropForm String)}
    (hd : G3cpDeriv (Γ.map (fun p => LSFormula.labelled w (formOfPropForm p)))
      (Δ.map (fun p => LSFormula.labelled w (formOfPropForm p)))) :
    PropForm.G3Proves Γ Δ := by
  have haux : ∀ {Γ' Δ' : List LSFormula}, G3cpDeriv Γ' Δ' →
      ∀ (Γ Δ : List (PropForm String)),
        Γ' = Γ.map (fun p => LSFormula.labelled w (formOfPropForm p)) →
        Δ' = Δ.map (fun p => LSFormula.labelled w (formOfPropForm p)) →
        PropForm.G3Proves Γ Δ := by
    intro Γ' Δ' h
    induction h with
    | ax u a hL hR =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hL
      obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hR
      injection hpeq with _ hpa
      injection hqeq with _ hqa
      cases p with
      | var b =>
        simp only [formOfPropForm_var, Form.atom.injEq] at hpa
        subst hpa
        cases q with
        | var c =>
          simp only [formOfPropForm_var, Form.atom.injEq] at hqa
          subst hqa
          exact ⟨G3Deriv.ax _ hp hq⟩
        | bot => simp at hqa
        | imp _ _ => simp at hqa
      | bot => simp at hpa
      | imp _ _ => simp at hpa
    | botL u h =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpb
      cases p with
      | var _ => simp at hpb
      | bot => exact ⟨G3Deriv.botL hp⟩
      | imp _ _ => simp at hpb
    | topR u h =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpt
      cases p <;> simp at hpt
    | negL u A h _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpn
      cases p <;> simp at hpn
    | negR u A h _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpn
      cases p <;> simp at hpn
    | andL u A B h _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpa
      cases p <;> simp at hpa
    | andR u A B h _ _ _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpa
      cases p <;> simp at hpa
    | orL u A B h _ _ _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpo
      cases p <;> simp at hpo
    | orR u A B h _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpo
      cases p <;> simp at hpo
    | impL u A B h _ _ ih1 ih2 =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      injection hpeq with hu hpimp
      subst hu
      cases p with
      | var _ => simp at hpimp
      | bot => simp at hpimp
      | imp φ ψ =>
        simp only [formOfPropForm_imp, Form.imp.injEq] at hpimp
        rcases hpimp with ⟨rfl, rfl⟩
        obtain ⟨d1⟩ := ih1 Γ (φ :: Δ) rfl rfl
        obtain ⟨d2⟩ := ih2 (ψ :: Γ) Δ rfl rfl
        exact ⟨G3Deriv.impL φ ψ hp d1 d2⟩
    | impR u A B h _ ih =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      injection hpeq with hu hpimp
      subst hu
      cases p with
      | var _ => simp at hpimp
      | bot => simp at hpimp
      | imp φ ψ =>
        simp only [formOfPropForm_imp, Form.imp.injEq] at hpimp
        rcases hpimp with ⟨rfl, rfl⟩
        obtain ⟨d1⟩ := ih (φ :: Γ) (ψ :: Δ) rfl rfl
        exact ⟨G3Deriv.impR φ ψ hp d1⟩
    | iffL u A B h _ _ _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpi
      cases p <;> simp at hpi
    | iffR u A B h _ _ _ _ =>
      intro Γ Δ hΓ hΔ
      subst hΓ; subst hΔ
      obtain ⟨p, _, hpeq⟩ := List.mem_map.mp h
      injection hpeq with _ hpi
      cases p <;> simp at hpi
  exact haux hd Γ Δ rfl rfl

/-- Exact bidirectional equivalence between `PaperLib`'s `PropForm.G3Proves` and single-world
`G3cpDeriv` via `formOfPropForm`. -/
theorem g3cpDeriv_iff_paperLib_g3Proves {w : ℕ} {Γ Δ : List (PropForm String)} :
    PropForm.G3Proves Γ Δ ↔
      G3cpDeriv (Γ.map (fun p => LSFormula.labelled w (formOfPropForm p)))
        (Δ.map (fun p => LSFormula.labelled w (formOfPropForm p))) :=
  ⟨g3cpDeriv_of_paperLib_g3Proves, paperLib_g3Proves_of_g3cpDeriv⟩

end Papers.arxiv_2506_10048

end
