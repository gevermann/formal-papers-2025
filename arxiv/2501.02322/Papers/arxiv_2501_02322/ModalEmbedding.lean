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

public import Papers.arxiv_2501_02322.ModalSequent
public import Papers.arxiv_2501_02322.CutAndEquivalence

/-!
# Modal Companion Embedding of $\mathsf{WF_{N_2}}$ into $\mathsf{M_{Nec}}$ and
$\mathrm{EM} + \square\top$

This module establishes the soundness and completeness of $\mathsf{G3M_{Nec}}$ with respect to the
Hilbert-style modal logic $\mathsf{M_{Nec}}$, defines the Do\v{s}en / G\"odel--McKinsey--Tarski
$\square$-translation $A \mapsto A^{\square}$ from the subintuitionistic language $\mathcal{L}_1$
into $\mathcal{L}_{\square}$, proves the faithful sequent-calculus embedding
$\mathsf{G3WF_{N_2}} \vdash \Gamma \Rightarrow \Delta \iff
\mathsf{G3M_{Nec}} \vdash \Gamma^{\square} \Rightarrow \Delta^{\square}$, and deduces that
$\mathsf{M_{Nec}}$ (and equivalently the neighborhood modal logic $\mathrm{EM} + \square\top$)
is a syntactic modal companion of $\mathsf{WF_{N_2}}$ under standard Lean axioms.

## Main declarations

- `mNecProves_conjMultisetBox_imp_disjMultisetBox_iff_g3mNecProves` and
  `mNecProves_conjList_imp_disjList_iff_g3mNecProves`: soundness and completeness of
  $\mathsf{G3M_{Nec}}$ with respect to $\mathsf{M_{Nec}}$.
- `WFForm.boxTrans` and `SeqForm.boxTrans`: Do\v{s}en $\square$-translation into
  $\mathcal{L}_{\square}$, together with `WFForm.boxTrans_injective` and
  `SeqForm.boxTrans_injective`.
- `gwfProves_iff_g3mNecProves_map_boxTrans`: faithful sequent-calculus embedding between
  $\mathsf{G3WF_{N_2}}$ and $\mathsf{G3M_{Nec}}$.
- `IsModalCompanion`, `isModalCompanion_wfProves_mNecProves`,
  `wfProves_conjFinset_imp_disjFinset_iff_mNecProves_boxTrans`,
  `wfProves_conjMultiset_imp_disjMultiset_iff_mNecProves_boxTrans`,
  `wfProves_conjList_imp_disjList_iff_mNecProves_boxTrans`, and
  `wfProves_iff_mNecProves_boxTrans`: syntactic modal companion equivalence between
  $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$.
- `wfProves_iff_boxTrans_mem_logicEM_add_boxTop`: modal companion equivalence between
  $\mathsf{WF_{N_2}}$ and the neighborhood modal logic $\mathrm{EM} + \square\top$.
- `gwfProves_and_not_g3mNecDerivPrinted_or`: counterexample showing that the faithful embedding
  `\label{3aa}` fails on $p_0 \lor p_1 \Rightarrow p_0 \lor p_1$ under the literally printed
  two-premise $(R_{\lor_\square})$ rule in Table 3.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Soundness and completeness of $\mathsf{G3M_{Nec}}$ wrt $\mathsf{M_{Nec}}$:
    `mNecProves_conjMultisetBox_imp_disjMultisetBox_of_g3mNecProves`,
    `g3mNecProves_of_mNecProves`, `mNecProves_conjList_imp_disjList_iff_g3mNecProves`.
  - The $\square$-translation $A \mapsto A^{\square}$, injectivity, and modal companion predicate:
    `WFForm.boxTrans`, `SeqForm.boxTrans`, `WFForm.boxTrans_injective`,
    `SeqForm.boxTrans_injective`, `IsModalCompanion`.
  - Faithful sequent-calculus embedding:
    `g3mNecProves_map_boxTrans_of_gwfProves`, `gwfProves_of_g3mNecProves_map_boxTrans`,
    `gwfProves_iff_g3mNecProves_map_boxTrans`.
  - Modal companion theorem for $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$:
    `isModalCompanion_wfProves_mNecProves`,
    `wfProves_conjFinset_imp_disjFinset_iff_mNecProves_boxTrans`,
    `wfProves_conjMultiset_imp_disjMultiset_iff_mNecProves_boxTrans`,
    `wfProves_conjList_imp_disjList_iff_mNecProves_boxTrans`,
    `wfProves_iff_mNecProves_boxTrans`, `wfProves_iff_boxTrans_mem_logicEM_add_boxTop`.

## Formalization Notes

- Under the two-premise $(R_{\lor_\square})$ rule printed in Table 3, the
  right-to-left and left-to-right equivalence `\label{3aa}` fails on
  $p_0 \lor p_1 \Rightarrow p_0 \lor p_1$ (`gwfProves_and_not_g3mNecDerivPrinted_or`). With the
  standard single-premise rule (`G3MNecDeriv`), `\label{3aa}` holds unconditionally
  (`gwfProves_iff_g3mNecProves_map_boxTrans`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### Soundness and Completeness of $\mathsf{G3M_{Nec}}$ with Respect to $\mathsf{M_{Nec}}$ -/

/-- Conjunction of a finite multiset of $\mathcal{L}_{\square}$ formulas via its underlying list. -/
noncomputable def conjMultisetBox {V : Type u} (Γ : Multiset (ModalBoxForm V)) :
    ModalBoxForm V :=
  ModalBoxForm.conjList Γ.toList

/-- Definitional expansion of `conjMultisetBox`. -/
lemma conjMultisetBox_def {V : Type u} (Γ : Multiset (ModalBoxForm V)) :
    conjMultisetBox Γ = ModalBoxForm.conjList Γ.toList := rfl

/-- Disjunction of a finite multiset of $\mathcal{L}_{\square}$ formulas via its underlying list. -/
noncomputable def disjMultisetBox {V : Type u} (Δ : Multiset (ModalBoxForm V)) :
    ModalBoxForm V :=
  ModalBoxForm.disjList Δ.toList

/-- Definitional expansion of `disjMultisetBox`. -/
lemma disjMultisetBox_def {V : Type u} (Δ : Multiset (ModalBoxForm V)) :
    disjMultisetBox Δ = ModalBoxForm.disjList Δ.toList := rfl

private lemma propEval_conjList_eq_true {V : Type u} (v : V → Bool)
    (bBox : ModalBoxForm V → Bool) (l : List (ModalBoxForm V)) :
    (ModalBoxForm.conjList l).propEval v bBox = true ↔ ∀ A ∈ l, A.propEval v bBox = true := by
  induction l with
  | nil => simp
  | cons A t ih =>
    cases t with
    | nil => simp
    | cons B u =>
      rw [ModalBoxForm.conjList_cons_cons, ModalBoxForm.propEval_and, Bool.and_eq_true, ih]
      simp

private lemma propEval_disjList_eq_true {V : Type u} (v : V → Bool)
    (bBox : ModalBoxForm V → Bool) (l : List (ModalBoxForm V)) :
    (ModalBoxForm.disjList l).propEval v bBox = true ↔ ∃ B ∈ l, B.propEval v bBox = true := by
  induction l with
  | nil => simp
  | cons A t ih =>
    cases t with
    | nil => simp
    | cons B u =>
      rw [ModalBoxForm.disjList_cons_cons, ModalBoxForm.propEval_or, Bool.or_eq_true, ih]
      simp

private lemma propEval_conjMultisetBox_eq_true {V : Type u} (v : V → Bool)
    (bBox : ModalBoxForm V → Bool) (Γ : Multiset (ModalBoxForm V)) :
    (conjMultisetBox Γ).propEval v bBox = true ↔ ∀ A ∈ Γ, A.propEval v bBox = true := by
  rw [conjMultisetBox, propEval_conjList_eq_true]
  simp only [Multiset.mem_toList]

private lemma propEval_disjMultisetBox_eq_true {V : Type u} (v : V → Bool)
    (bBox : ModalBoxForm V → Bool) (Δ : Multiset (ModalBoxForm V)) :
    (disjMultisetBox Δ).propEval v bBox = true ↔ ∃ B ∈ Δ, B.propEval v bBox = true := by
  rw [disjMultisetBox, propEval_disjList_eq_true]
  simp only [Multiset.mem_toList]

private lemma bool_imp_eq_true_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private lemma mNecProves_of_taut_imp {V : Type u} {P G : ModalBoxForm V} (hp : MNecProves P)
    (h : ∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool),
      P.propEval v bBox = true → G.propEval v bBox = true) :
    MNecProves G :=
  MNecProves.mp (MNecProves.taut (A := P.imp G) fun v bBox ↦ by
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff]
    exact h v bBox) hp

private lemma mNecProves_of_taut_imp2 {V : Type u} {P₁ P₂ G : ModalBoxForm V}
    (hp₁ : MNecProves P₁) (hp₂ : MNecProves P₂)
    (h : ∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool),
      P₁.propEval v bBox = true → P₂.propEval v bBox = true → G.propEval v bBox = true) :
    MNecProves G :=
  MNecProves.mp (MNecProves.mp (MNecProves.taut (A := P₁.imp (P₂.imp G)) fun v bBox ↦ by
    rw [ModalBoxForm.propEval_imp, ModalBoxForm.propEval_imp,
      bool_imp_eq_true_iff, bool_imp_eq_true_iff]
    exact h v bBox) hp₁) hp₂

/-- Soundness of $\mathsf{G3M_{Nec}}$ with respect to $\mathsf{M_{Nec}}$:
if $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{G3M_{Nec}}$, then
$\vdash \bigwedge \Gamma \supset \bigvee \Delta$ in $\mathsf{M_{Nec}}$. -/
theorem mNecProves_conjMultisetBox_imp_disjMultisetBox_of_g3mNecProves {V : Type u}
    {Γ Δ : Multiset (ModalBoxForm V)} (h : G3MNecProves Γ Δ) :
    MNecProves ((conjMultisetBox Γ).imp (disjMultisetBox Δ)) := by
  obtain ⟨d⟩ := h
  induction d with
  | id p Γ' Δ' =>
    refine MNecProves.taut fun v bBox ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true]
    intro hmem
    exact ⟨.var p, Multiset.mem_cons_self _ _, hmem (.var p) (Multiset.mem_cons_self _ _)⟩
  | botL Γ' Δ' =>
    refine MNecProves.taut fun v bBox ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff, propEval_conjMultisetBox_eq_true]
    intro hmem
    have hbot := hmem .bot (Multiset.mem_cons_self _ _)
    simp at hbot
  | andL A B Γ' Δ' _ ih =>
    refine mNecProves_of_taut_imp ih fun v bBox h1 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 ⊢
    intro hmem
    have hAB := hmem (A.and B) (Multiset.mem_cons_self _ _)
    rw [ModalBoxForm.propEval_and, Bool.and_eq_true] at hAB
    exact h1 fun Z hZ ↦ by
      rcases Multiset.mem_cons.mp hZ with rfl | hZ
      · exact hAB.1
      · rcases Multiset.mem_cons.mp hZ with rfl | hZ
        · exact hAB.2
        · exact hmem Z (Multiset.mem_cons_of_mem hZ)
  | andR A B Γ' Δ' _ _ ih₁ ih₂ =>
    refine mNecProves_of_taut_imp2 ih₁ ih₂ fun v bBox h1 h2 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 h2 ⊢
    intro hmem
    rcases h1 hmem with ⟨Z, hZ, hZt⟩
    rcases Multiset.mem_cons.mp hZ with hZA | hZ
    · subst hZA
      rcases h2 hmem with ⟨W, hW, hWt⟩
      rcases Multiset.mem_cons.mp hW with hWB | hW
      · subst hWB
        exact ⟨Z.and W, Multiset.mem_cons_self _ _, by simp [hZt, hWt]⟩
      · exact ⟨W, Multiset.mem_cons_of_mem hW, hWt⟩
    · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
  | orL A B Γ' Δ' _ _ ih₁ ih₂ =>
    refine mNecProves_of_taut_imp2 ih₁ ih₂ fun v bBox h1 h2 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 h2 ⊢
    intro hmem
    have hAB := hmem (A.or B) (Multiset.mem_cons_self _ _)
    rw [ModalBoxForm.propEval_or, Bool.or_eq_true] at hAB
    rcases hAB with hA | hB
    · exact h1 fun Z hZ ↦
        (Multiset.mem_cons.mp hZ).elim (fun hEq ↦ hEq ▸ hA)
          (fun hZ ↦ hmem Z (Multiset.mem_cons_of_mem hZ))
    · exact h2 fun Z hZ ↦
        (Multiset.mem_cons.mp hZ).elim (fun hEq ↦ hEq ▸ hB)
          (fun hZ ↦ hmem Z (Multiset.mem_cons_of_mem hZ))
  | orR A B Γ' Δ' _ ih =>
    refine mNecProves_of_taut_imp ih fun v bBox h1 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 ⊢
    intro hmem
    obtain ⟨Z, hZ, hZt⟩ := h1 hmem
    rcases Multiset.mem_cons.mp hZ with hZA | hZ
    · subst hZA
      exact ⟨Z.or B, Multiset.mem_cons_self _ _, by simp [hZt]⟩
    · rcases Multiset.mem_cons.mp hZ with hZB | hZ
      · subst hZB
        exact ⟨A.or Z, Multiset.mem_cons_self _ _, by simp [hZt]⟩
      · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
  | impL A B Γ' Δ' _ _ ih₁ ih₂ =>
    refine mNecProves_of_taut_imp2 ih₁ ih₂ fun v bBox h1 h2 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 h2 ⊢
    intro hmem
    obtain ⟨Z, hZ, hZt⟩ := h1 fun W hW ↦ hmem W (Multiset.mem_cons_of_mem hW)
    rcases Multiset.mem_cons.mp hZ with hZA | hZ
    · subst hZA
      have hAB := hmem (Z.imp B) (Multiset.mem_cons_self _ _)
      rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff] at hAB
      exact h2 fun W hW ↦ (Multiset.mem_cons.mp hW).elim
        (fun hEq ↦ hEq ▸ hAB hZt) (fun hW ↦ hmem W (Multiset.mem_cons_of_mem hW))
    · exact ⟨Z, hZ, hZt⟩
  | impR A B Γ' Δ' _ ih =>
    refine mNecProves_of_taut_imp ih fun v bBox h1 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1 ⊢
    intro hmem
    by_cases hA : A.propEval v bBox = true
    · obtain ⟨Z, hZ, hZt⟩ := h1 fun W hW ↦ (Multiset.mem_cons.mp hW).elim
        (fun hEq ↦ hEq ▸ hA) (fun hW ↦ hmem W hW)
      rcases Multiset.mem_cons.mp hZ with hZB | hZ
      · subst hZB
        exact ⟨A.imp Z, Multiset.mem_cons_self _ _, by simp [hZt]⟩
      · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
    · exact ⟨A.imp B, Multiset.mem_cons_self _ _, by simp [hA]⟩
  | boxLR A B Γ' Δ' _ ih =>
    have hAB : MNecProves (A.imp B) := by
      refine mNecProves_of_taut_imp ih fun v bBox h1 ↦ ?_
      rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
        propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1
      rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff]
      intro hA
      obtain ⟨Z, hZ, hZt⟩ := h1 fun W hW ↦ by
        rcases Multiset.mem_singleton.mp hW with rfl; exact hA
      rcases Multiset.mem_singleton.mp hZ with rfl; exact hZt
    refine mNecProves_of_taut_imp (MNecProves.rm hAB) fun v bBox h1 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff] at h1
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
      propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true]
    intro hmem
    exact ⟨B.box, Multiset.mem_cons_self _ _, h1 (hmem A.box (Multiset.mem_cons_self _ _))⟩
  | boxR B Γ' Δ' _ ih =>
    have hB : MNecProves B := by
      refine mNecProves_of_taut_imp ih fun v bBox h1 ↦ ?_
      rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
        propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true] at h1
      obtain ⟨Z, hZ, hZt⟩ := h1 fun _ hmem ↦ False.elim (Multiset.notMem_zero _ hmem)
      rcases Multiset.mem_singleton.mp hZ with rfl; exact hZt
    refine mNecProves_of_taut_imp (MNecProves.nec hB) fun v bBox h1 ↦ ?_
    rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff, propEval_disjMultisetBox_eq_true]
    intro _; exact ⟨B.box, Multiset.mem_cons_self _ _, h1⟩

/-- List-sequents soundness of $\mathsf{G3M_{Nec}}$ with respect to $\mathsf{M_{Nec}}$. -/
theorem mNecProves_conjList_imp_disjList_of_g3mNecProves {V : Type u}
    {Γ Δ : List (ModalBoxForm V)}
    (h : G3MNecProves (Γ : Multiset (ModalBoxForm V)) (Δ : Multiset (ModalBoxForm V))) :
    MNecProves ((ModalBoxForm.conjList Γ).imp (ModalBoxForm.disjList Δ)) := by
  refine mNecProves_of_taut_imp (mNecProves_conjMultisetBox_imp_disjMultisetBox_of_g3mNecProves h)
    fun v bBox h2 ↦ ?_
  simp only [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff,
    propEval_conjMultisetBox_eq_true, propEval_disjMultisetBox_eq_true,
    propEval_conjList_eq_true, propEval_disjList_eq_true, Multiset.mem_coe] at h2 ⊢
  exact h2

private def sequentWeight {V : Type u} (Γ Δ : Multiset (ModalBoxForm V)) : ℕ :=
  2 * ((Γ.map ModalBoxForm.weight).sum + (Δ.map ModalBoxForm.weight).sum) + Γ.card + Δ.card

private def isNonAtomicProp {V : Type u} : ModalBoxForm V → Bool
  | .var _ | .box _ => false
  | .bot | .and _ _ | .or _ _ | .imp _ _ => true

private lemma exists_mem_of_nonempty_filter {V : Type u} (s : Multiset (ModalBoxForm V))
    (h : s.filter (fun X ↦ isNonAtomicProp X = true) ≠ 0) :
    ∃ X ∈ s, isNonAtomicProp X = true := by
  obtain ⟨X, hX⟩ := Multiset.exists_mem_of_ne_zero h
  rw [Multiset.mem_filter] at hX
  exact ⟨X, hX.1, hX.2⟩

private lemma sequentWeight_cons {V : Type u} (X : ModalBoxForm V)
    (Γ Δ : Multiset (ModalBoxForm V)) :
    sequentWeight (X ::ₘ Γ) Δ = sequentWeight Γ Δ + 2 * X.weight + 1 := by
  simp only [sequentWeight, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
  omega

private lemma sequentWeight_consR {V : Type u} (Γ : Multiset (ModalBoxForm V))
    (Y : ModalBoxForm V) (Δ : Multiset (ModalBoxForm V)) :
    sequentWeight Γ (Y ::ₘ Δ) = sequentWeight Γ Δ + 2 * Y.weight + 1 := by
  simp only [sequentWeight, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
  omega

private lemma g3mNecProves_of_sequentValid_aux {V : Type u} :
    ∀ n : ℕ, ∀ Γ Δ : Multiset (ModalBoxForm V), sequentWeight Γ Δ ≤ n →
      (∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool),
        (∀ A ∈ Γ, A.propEval v bBox = true) → ∃ B ∈ Δ, B.propEval v bBox = true) →
      G3MNecProves Γ Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ hw hvalid
    by_cases hΓ : Γ.filter (fun X ↦ isNonAtomicProp X = true) ≠ 0
    · obtain ⟨X, hXmem, hXprop⟩ := exists_mem_of_nonempty_filter Γ hΓ
      obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hXmem
      cases X with
      | var _ | box _ => simp [isNonAtomicProp] at hXprop
      | bot => exact ⟨G3MNecDeriv.botL Γ' Δ⟩
      | and A B =>
        have hw' : sequentWeight (A ::ₘ B ::ₘ Γ') Δ < n := by
          simp only [sequentWeight_cons, ModalBoxForm.weight_and] at *; omega
        obtain ⟨d⟩ := ih _ hw' (A ::ₘ B ::ₘ Γ') Δ le_rfl fun v bBox hmem ↦
          hvalid v bBox fun Z hZ ↦ by
            rw [Multiset.mem_cons] at hZ
            rcases hZ with rfl | hZ
            · simp [hmem A (Multiset.mem_cons_self _ _),
                hmem B (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))]
            · exact hmem Z (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hZ))
        exact ⟨G3MNecDeriv.andL A B Γ' Δ d⟩
      | or A B =>
        have hwA : sequentWeight (A ::ₘ Γ') Δ < n := by
          simp only [sequentWeight_cons, ModalBoxForm.weight_or] at *; omega
        have hwB : sequentWeight (B ::ₘ Γ') Δ < n := by
          simp only [sequentWeight_cons, ModalBoxForm.weight_or] at *; omega
        obtain ⟨dA⟩ := ih _ hwA (A ::ₘ Γ') Δ le_rfl fun v bBox hmem ↦
          hvalid v bBox fun Z hZ ↦ by
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · simp [hmem A (Multiset.mem_cons_self _ _)]
            · exact hmem Z (Multiset.mem_cons_of_mem hZ)
        obtain ⟨dB⟩ := ih _ hwB (B ::ₘ Γ') Δ le_rfl fun v bBox hmem ↦
          hvalid v bBox fun Z hZ ↦ by
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · simp [hmem B (Multiset.mem_cons_self _ _)]
            · exact hmem Z (Multiset.mem_cons_of_mem hZ)
        exact ⟨G3MNecDeriv.orL A B Γ' Δ dA dB⟩
      | imp A B =>
        have hwA : sequentWeight Γ' (A ::ₘ Δ) < n := by
          simp only [sequentWeight_consR, sequentWeight_cons, ModalBoxForm.weight_imp] at *; omega
        have hwB : sequentWeight (B ::ₘ Γ') Δ < n := by
          simp only [sequentWeight_cons, ModalBoxForm.weight_imp] at *; omega
        obtain ⟨dA⟩ := ih _ hwA Γ' (A ::ₘ Δ) le_rfl fun v bBox hmem ↦ by
          by_cases hAt : A.propEval v bBox = true
          · exact ⟨A, Multiset.mem_cons_self _ _, hAt⟩
          · obtain ⟨Y, hY, hYt⟩ := hvalid v bBox fun Z hZ ↦ by
              rcases Multiset.mem_cons.mp hZ with rfl | hZ
              · simp [hAt]
              · exact hmem Z hZ
            exact ⟨Y, Multiset.mem_cons_of_mem hY, hYt⟩
        obtain ⟨dB⟩ := ih _ hwB (B ::ₘ Γ') Δ le_rfl fun v bBox hmem ↦
          hvalid v bBox fun Z hZ ↦ by
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · simp [hmem B (Multiset.mem_cons_self _ _)]
            · exact hmem Z (Multiset.mem_cons_of_mem hZ)
        exact ⟨G3MNecDeriv.impL A B Γ' Δ dA dB⟩
    · by_cases hΔ : Δ.filter (fun X ↦ isNonAtomicProp X = true) ≠ 0
      · obtain ⟨Y, hYmem, hYprop⟩ := exists_mem_of_nonempty_filter Δ hΔ
        obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hYmem
        cases Y with
        | var _ | box _ => simp [isNonAtomicProp] at hYprop
        | bot =>
          have hw' : sequentWeight Γ Δ' < n := by
            simp only [sequentWeight_consR, ModalBoxForm.weight_bot] at *; omega
          obtain ⟨d⟩ := ih _ hw' Γ Δ' le_rfl fun v bBox hmem ↦ by
            obtain ⟨Z, hZ, hZt⟩ := hvalid v bBox hmem
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · simp at hZt
            · exact ⟨Z, hZ, hZt⟩
          exact ⟨d.weakenR .bot⟩
        | and A B =>
          have hwA : sequentWeight Γ (A ::ₘ Δ') < n := by
            simp only [sequentWeight_consR, ModalBoxForm.weight_and] at *; omega
          have hwB : sequentWeight Γ (B ::ₘ Δ') < n := by
            simp only [sequentWeight_consR, ModalBoxForm.weight_and] at *; omega
          obtain ⟨dA⟩ := ih _ hwA Γ (A ::ₘ Δ') le_rfl fun v bBox hmem ↦ by
            obtain ⟨Z, hZ, hZt⟩ := hvalid v bBox hmem
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · exact ⟨A, Multiset.mem_cons_self _ _, (by simpa using hZt :
                A.propEval v bBox = true ∧ B.propEval v bBox = true).1⟩
            · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
          obtain ⟨dB⟩ := ih _ hwB Γ (B ::ₘ Δ') le_rfl fun v bBox hmem ↦ by
            obtain ⟨Z, hZ, hZt⟩ := hvalid v bBox hmem
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · exact ⟨B, Multiset.mem_cons_self _ _, (by simpa using hZt :
                A.propEval v bBox = true ∧ B.propEval v bBox = true).2⟩
            · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
          exact ⟨G3MNecDeriv.andR A B Γ Δ' dA dB⟩
        | or A B =>
          have hw' : sequentWeight Γ (A ::ₘ B ::ₘ Δ') < n := by
            simp only [sequentWeight_consR, ModalBoxForm.weight_or] at *; omega
          obtain ⟨d⟩ := ih _ hw' Γ (A ::ₘ B ::ₘ Δ') le_rfl fun v bBox hmem ↦ by
            obtain ⟨Z, hZ, hZt⟩ := hvalid v bBox hmem
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · rcases (by simpa using hZt : A.propEval v bBox = true ∨ B.propEval v bBox = true) with
                hA | hB
              · exact ⟨A, Multiset.mem_cons_self _ _, hA⟩
              · exact ⟨B, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hB⟩
            · exact ⟨Z, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hZ), hZt⟩
          exact ⟨G3MNecDeriv.orR A B Γ Δ' d⟩
        | imp A B =>
          have hw' : sequentWeight (A ::ₘ Γ) (B ::ₘ Δ') < n := by
            simp only [sequentWeight_cons, sequentWeight_consR, ModalBoxForm.weight_imp] at *; omega
          obtain ⟨d⟩ := ih _ hw' (A ::ₘ Γ) (B ::ₘ Δ') le_rfl fun v bBox hmem ↦ by
            obtain ⟨Z, hZ, hZt⟩ := hvalid v bBox fun W hW ↦ hmem W (Multiset.mem_cons_of_mem hW)
            rcases Multiset.mem_cons.mp hZ with rfl | hZ
            · have hAt : A.propEval v bBox = true := hmem A (Multiset.mem_cons_self _ _)
              exact ⟨B, Multiset.mem_cons_self _ _, by simpa [hAt] using hZt⟩
            · exact ⟨Z, Multiset.mem_cons_of_mem hZ, hZt⟩
          exact ⟨G3MNecDeriv.impR A B Γ Δ' d⟩
      · classical
        have hΓatom : ∀ A ∈ Γ, isNonAtomicProp A = false := by
          intro A hA
          by_contra hne
          apply hΓ
          exact Multiset.ne_zero_iff_exists_mem.mpr
            ⟨A, Multiset.mem_filter.mpr ⟨hA, by cases h : isNonAtomicProp A <;> simp_all⟩⟩
        have hΔatom : ∀ B ∈ Δ, isNonAtomicProp B = false := by
          intro B hB
          by_contra hne
          apply hΔ
          exact Multiset.ne_zero_iff_exists_mem.mpr
            ⟨B, Multiset.mem_filter.mpr ⟨hB, by cases h : isNonAtomicProp B <;> simp_all⟩⟩
        let v : V → Bool := fun p ↦ decide (ModalBoxForm.var p ∈ Γ)
        let bBox : ModalBoxForm V → Bool := fun C ↦ decide (C.box ∈ Γ)
        have hΓsat : ∀ A ∈ Γ, A.propEval v bBox = true := by
          intro A hA
          have ha := hΓatom A hA
          cases A with
          | var p => simp [v, hA]
          | box C => simp [bBox, hA]
          | bot | and _ _ | or _ _ | imp _ _ => simp [isNonAtomicProp] at ha
        obtain ⟨B, hBΔ, hBsat⟩ := hvalid v bBox hΓsat
        have hb := hΔatom B hBΔ
        obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hBΔ
        cases B with
        | var p =>
          have hpΓ : ModalBoxForm.var p ∈ Γ := by simpa [v] using hBsat
          obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hpΓ
          exact ⟨G3MNecDeriv.id p Γ' Δ'⟩
        | box C =>
          have hCΓ : C.box ∈ Γ := by simpa [bBox] using hBsat
          obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hCΓ
          exact ⟨G3MNecDeriv.boxLR C C Γ' Δ' (G3MNecDeriv.idGeneral C ∅ ∅)⟩
        | bot | and _ _ | or _ _ | imp _ _ => simp [isNonAtomicProp] at hb

private theorem g3mNecProves_of_isTautology {V : Type u} {A : ModalBoxForm V}
    (h : A.IsTautology) : G3MNecProves ∅ (A ::ₘ ∅) :=
  g3mNecProves_of_sequentValid_aux (sequentWeight ∅ (A ::ₘ ∅)) ∅ (A ::ₘ ∅) le_rfl fun v bBox _ ↦
    ⟨A, Multiset.mem_cons_self _ _, h v bBox⟩

/-- Completeness of $\mathsf{G3M_{Nec}}$ with respect to Hilbert derivability in $\mathsf{M_{Nec}}$:
if $\vdash A$ in $\mathsf{M_{Nec}}$, then $\vdash \Rightarrow A$ in $\mathsf{G3M_{Nec}}$. -/
theorem g3mNecProves_of_mNecProves {V : Type u} {A : ModalBoxForm V} (h : MNecProves A) :
    G3MNecProves ∅ (A ::ₘ ∅) := by
  induction h with
  | taut ht => exact g3mNecProves_of_isTautology ht
  | axM B C =>
    exact ⟨G3MNecDeriv.impR _ _ ∅ ∅
      (G3MNecDeriv.andR _ _ ((B.and C).box ::ₘ ∅) ∅
        (G3MNecDeriv.boxLR (B.and C) B ∅ ∅
          (G3MNecDeriv.andL B C ∅ (B ::ₘ ∅) (G3MNecDeriv.idGeneral B (C ::ₘ ∅) ∅)))
        (G3MNecDeriv.boxLR (B.and C) C ∅ ∅
          (G3MNecDeriv.andL B C ∅ (C ::ₘ ∅)
            ((G3MNecDeriv.idGeneral C (B ::ₘ ∅) ∅).cast (Multiset.cons_swap C B ∅) rfl))))⟩
  | axNec =>
    exact ⟨G3MNecDeriv.boxR ModalBoxForm.top ∅ ∅
      (G3MNecDeriv.impR .bot .bot ∅ ∅ (G3MNecDeriv.botL ∅ (.bot ::ₘ ∅)))⟩
  | @mp B C _ _ ih1 ih2 =>
    obtain ⟨d1⟩ := ih1
    obtain ⟨d1', _⟩ := d1.invImpR
    exact G3MNecProves.cut B ih2 ⟨d1'⟩
  | @re B C _ ih =>
    obtain ⟨d⟩ := ih
    obtain ⟨d1, _⟩ := d.invAndR_left
    obtain ⟨d1', _⟩ := d1.invImpR
    obtain ⟨d2, _⟩ := d.invAndR_right
    obtain ⟨d2', _⟩ := d2.invImpR
    exact ⟨G3MNecDeriv.andR _ _ ∅ ∅
      (G3MNecDeriv.impR _ _ ∅ ∅ (G3MNecDeriv.boxLR B C ∅ ∅ d1'))
      (G3MNecDeriv.impR _ _ ∅ ∅ (G3MNecDeriv.boxLR C B ∅ ∅ d2'))⟩
  | @rm B C _ ih =>
    obtain ⟨d⟩ := ih
    obtain ⟨d', _⟩ := d.invImpR
    exact ⟨G3MNecDeriv.impR _ _ ∅ ∅ (G3MNecDeriv.boxLR B C ∅ ∅ d')⟩
  | @nec B _ ih =>
    obtain ⟨d⟩ := ih
    exact ⟨G3MNecDeriv.boxR B ∅ ∅ d⟩

private lemma g3mNecProves_cast {V : Type u} {Γ Γ' Δ Δ' : Multiset (ModalBoxForm V)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (h : G3MNecProves Γ Δ) : G3MNecProves Γ' Δ' :=
  hΓ ▸ hΔ ▸ h

private lemma coe_cons2_add {α : Type u} (a b : α) (t : List α) (Γ : Multiset α) :
    ((b :: t : List α) : Multiset α) + (a ::ₘ Γ) =
      ((a :: b :: t : List α) : Multiset α) + Γ := by
  change (b ::ₘ (t : Multiset α)) + (a ::ₘ Γ) = a ::ₘ b ::ₘ (t : Multiset α) + Γ
  rw [Multiset.cons_add, add_comm (t : Multiset α) (a ::ₘ Γ), Multiset.cons_add,
    add_comm Γ (t : Multiset α), ← Multiset.cons_add, ← Multiset.cons_add,
    Multiset.cons_swap a b]

private lemma g3mNecProves_of_conjList_cons {V : Type u} :
    ∀ (l : List (ModalBoxForm V)) (Γ Δ : Multiset (ModalBoxForm V)),
      G3MNecProves (ModalBoxForm.conjList l ::ₘ Γ) Δ →
      G3MNecProves ((l : Multiset (ModalBoxForm V)) + Γ) Δ
  | [], Γ, Δ, ⟨d⟩ => by
    have hbot : G3MNecDeriv (∅ : Multiset (ModalBoxForm V)) (ModalBoxForm.top ::ₘ ∅) :=
      G3MNecDeriv.impR .bot .bot ∅ ∅ (G3MNecDeriv.botL ∅ (.bot ::ₘ ∅))
    exact g3mNecProves_cast (by simp) (by simp)
      (G3MNecProves.cut (ModalBoxForm.top : ModalBoxForm V) ⟨hbot⟩ ⟨d⟩)
  | [A], Γ, Δ, h => by simpa using h
  | A :: B :: t, Γ, Δ, h => by
    obtain ⟨d⟩ := h
    obtain ⟨d1, _⟩ := d.invAndL
    have h2 : G3MNecProves (ModalBoxForm.conjList (B :: t) ::ₘ (A ::ₘ Γ)) Δ :=
      ⟨d1.cast (Multiset.cons_swap A (ModalBoxForm.conjList (B :: t)) Γ) rfl⟩
    have h3 := g3mNecProves_of_conjList_cons (B :: t) (A ::ₘ Γ) Δ h2
    exact g3mNecProves_cast (coe_cons2_add A B t Γ) rfl h3

private lemma g3mNecProves_of_disjList_cons {V : Type u} :
    ∀ (l : List (ModalBoxForm V)) (Γ Δ : Multiset (ModalBoxForm V)),
      G3MNecProves Γ (ModalBoxForm.disjList l ::ₘ Δ) →
      G3MNecProves Γ ((l : Multiset (ModalBoxForm V)) + Δ)
  | [], Γ, Δ, ⟨d⟩ =>
    g3mNecProves_cast (add_zero Γ) (by simp)
      (G3MNecProves.cut (.bot : ModalBoxForm V) ⟨d⟩ ⟨G3MNecDeriv.botL ∅ ∅⟩)
  | [A], Γ, Δ, h => by simpa using h
  | A :: B :: t, Γ, Δ, h => by
    obtain ⟨d⟩ := h
    obtain ⟨d1, _⟩ := d.invOrR
    have h2 : G3MNecProves Γ (ModalBoxForm.disjList (B :: t) ::ₘ (A ::ₘ Δ)) :=
      ⟨d1.cast rfl (Multiset.cons_swap A (ModalBoxForm.disjList (B :: t)) Δ)⟩
    have h3 := g3mNecProves_of_disjList_cons (B :: t) Γ (A ::ₘ Δ) h2
    exact g3mNecProves_cast rfl (coe_cons2_add A B t Δ) h3

/-- Completeness of $\mathsf{G3M_{Nec}}$ sequent derivability from $\mathsf{M_{Nec}}$ provability
of $\bigwedge \Gamma \supset \bigvee \Delta$. -/
theorem g3mNecProves_of_mNecProves_conjMultisetBox_imp_disjMultisetBox {V : Type u}
    {Γ Δ : Multiset (ModalBoxForm V)}
    (h : MNecProves ((conjMultisetBox Γ).imp (disjMultisetBox Δ))) : G3MNecProves Γ Δ := by
  obtain ⟨d⟩ := g3mNecProves_of_mNecProves h
  obtain ⟨d1, _⟩ := d.invImpR
  have h1 : G3MNecProves (conjMultisetBox Γ ::ₘ ∅) (disjMultisetBox Δ ::ₘ ∅) := ⟨d1⟩
  have h2 := g3mNecProves_of_conjList_cons Γ.toList ∅ (disjMultisetBox Δ ::ₘ ∅) h1
  have h3 := g3mNecProves_of_disjList_cons Δ.toList
    ((Γ.toList : Multiset (ModalBoxForm V)) + ∅) ∅ h2
  exact g3mNecProves_cast (by simp) (by simp) h3

/-- Soundness and completeness equivalence between sequent derivability in $\mathsf{G3M_{Nec}}$
and Hilbert provability in $\mathsf{M_{Nec}}$ for arbitrary finite multisets $\Gamma, \Delta$. -/
theorem mNecProves_conjMultisetBox_imp_disjMultisetBox_iff_g3mNecProves {V : Type u}
    {Γ Δ : Multiset (ModalBoxForm V)} :
    MNecProves ((conjMultisetBox Γ).imp (disjMultisetBox Δ)) ↔ G3MNecProves Γ Δ :=
  ⟨g3mNecProves_of_mNecProves_conjMultisetBox_imp_disjMultisetBox,
    mNecProves_conjMultisetBox_imp_disjMultisetBox_of_g3mNecProves⟩

/-- Soundness and completeness equivalence between list-sequent derivability in
$\mathsf{G3M_{Nec}}$ and Hilbert provability in $\mathsf{M_{Nec}}$. -/
theorem mNecProves_conjList_imp_disjList_iff_g3mNecProves {V : Type u}
    {Γ Δ : List (ModalBoxForm V)} :
    MNecProves ((ModalBoxForm.conjList Γ).imp (ModalBoxForm.disjList Δ)) ↔
      G3MNecProves (Γ : Multiset (ModalBoxForm V)) (Δ : Multiset (ModalBoxForm V)) := by
  refine ⟨fun h ↦ ?_, mNecProves_conjList_imp_disjList_of_g3mNecProves⟩
  obtain ⟨d⟩ := g3mNecProves_of_mNecProves h
  obtain ⟨d1, _⟩ := d.invImpR
  have h1 := g3mNecProves_of_conjList_cons Γ ∅ (ModalBoxForm.disjList Δ ::ₘ ∅) ⟨d1⟩
  have h2 := g3mNecProves_of_disjList_cons Δ ((Γ : Multiset (ModalBoxForm V)) + ∅) ∅ h1
  exact g3mNecProves_cast (add_zero _) (add_zero _) h2

private theorem mNecProves_iff_g3mNecProves_singleton {V : Type u} (A : ModalBoxForm V) :
    MNecProves A ↔ G3MNecProves ∅ (A ::ₘ ∅) := by
  refine ⟨g3mNecProves_of_mNecProves, fun h ↦ ?_⟩
  refine mNecProves_of_taut_imp (mNecProves_conjMultisetBox_imp_disjMultisetBox_of_g3mNecProves h)
    fun v bBox h2 ↦ ?_
  have h3 : (conjMultisetBox (∅ : Multiset (ModalBoxForm V))).propEval v bBox = true := by
    simp [conjMultisetBox]
  rw [ModalBoxForm.propEval_imp, bool_imp_eq_true_iff] at h2
  have h4 := h2 h3
  rw [propEval_disjMultisetBox_eq_true] at h4
  obtain ⟨B, hB, hBt⟩ := h4
  rcases Multiset.mem_singleton.mp hB with rfl
  exact hBt

/-! ### The $\square$-Translation into $\mathcal{L}_{\square}$ -/

namespace WFForm

variable {V : Type u}

/-- Do\v{s}en / G\"odel--McKinsey--Tarski $\square$-translation $A \mapsto A^{\square}$ on core
subintuitionistic formulas $\mathsf{Frm}$ into $\mathcal{L}_{\square}$:
- $p^{\square} = p$
- $\bot^{\square} = \bot$
- $(A \wedge B)^{\square} = A^{\square} \wedge B^{\square}$
- $(A \vee B)^{\square} = A^{\square} \vee B^{\square}$
- $(A \rightarrow B)^{\square} = \square(A^{\square} \supset B^{\square})$. -/
def boxTrans : WFForm V → ModalBoxForm V
  | .var p => .var p
  | .bot => .bot
  | .and A B => A.boxTrans.and B.boxTrans
  | .or A B => A.boxTrans.or B.boxTrans
  | .imp A B => (A.boxTrans.imp B.boxTrans).box

/-- Definitional expansion of `WFForm.boxTrans`. -/
lemma boxTrans_def (A : WFForm V) :
    A.boxTrans = match A with
      | .var p => .var p
      | .bot => .bot
      | .and X Y => X.boxTrans.and Y.boxTrans
      | .or X Y => X.boxTrans.or Y.boxTrans
      | .imp X Y => (X.boxTrans.imp Y.boxTrans).box := by
  cases A <;> rfl

/-- `WFForm.boxTrans` on an atomic variable. -/
@[simp, grind =]
theorem boxTrans_var (p : V) : (var p).boxTrans = ModalBoxForm.var p := rfl

/-- `WFForm.boxTrans` on `WFForm.bot`. -/
@[simp, grind =]
theorem boxTrans_bot : (bot : WFForm V).boxTrans = ModalBoxForm.bot := rfl

/-- `WFForm.boxTrans` on `A.and B`. -/
@[simp, grind =]
theorem boxTrans_and (A B : WFForm V) : (A.and B).boxTrans = A.boxTrans.and B.boxTrans := rfl

/-- `WFForm.boxTrans` on `A.or B`. -/
@[simp, grind =]
theorem boxTrans_or (A B : WFForm V) : (A.or B).boxTrans = A.boxTrans.or B.boxTrans := rfl

/-- `WFForm.boxTrans` on strict implication `A.imp B`. -/
@[simp, grind =]
theorem boxTrans_imp (A B : WFForm V) :
    (A.imp B).boxTrans = (A.boxTrans.imp B.boxTrans).box := rfl

/-- The $\square$-translation `WFForm.boxTrans` is injective. -/
theorem boxTrans_injective : Function.Injective (boxTrans (V := V)) := by
  intro A B h
  induction A generalizing B with
  | var p =>
    cases B
    · simp only [boxTrans_var, ModalBoxForm.var.injEq] at h; subst h; rfl
    all_goals simp at h
  | bot => cases B <;> simp at h; rfl
  | and A₁ A₂ ih₁ ih₂ =>
    cases B with
    | and B₁ B₂ =>
      simp only [boxTrans_and, ModalBoxForm.and.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | var _ | bot | or _ _ | imp _ _ => simp at h
  | or A₁ A₂ ih₁ ih₂ =>
    cases B with
    | or B₁ B₂ =>
      simp only [boxTrans_or, ModalBoxForm.or.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | var _ | bot | and _ _ | imp _ _ => simp at h
  | imp A₁ A₂ ih₁ ih₂ =>
    cases B with
    | imp B₁ B₂ =>
      simp only [boxTrans_imp, ModalBoxForm.box.injEq, ModalBoxForm.imp.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | var _ | bot | and _ _ | or _ _ => simp at h

end WFForm

namespace SeqForm

variable {V : Type u}

/-- Do\v{s}en / G\"odel--McKinsey--Tarski $\square$-translation $A \mapsto A^{\square}$ from
extended subintuitionistic formulas $\mathcal{L}_1$ into the modal language $\mathcal{L}_{\square}$:
- $p^{\square} = p$
- $\bot^{\square} = \bot$
- $(A \wedge B)^{\square} = A^{\square} \wedge B^{\square}$
- $(A \vee B)^{\square} = A^{\square} \vee B^{\square}$
- $(A \supset B)^{\square} = A^{\square} \supset B^{\square}$
- $(A \rightarrow B)^{\square} = \square(A^{\square} \supset B^{\square})$. -/
def boxTrans : SeqForm V → ModalBoxForm V
  | .var p => .var p
  | .bot => .bot
  | .and X Y => X.boxTrans.and Y.boxTrans
  | .or X Y => X.boxTrans.or Y.boxTrans
  | .matImp A B => A.boxTrans.imp B.boxTrans
  | .imp A B => (A.boxTrans.imp B.boxTrans).box

/-- Definitional expansion of `SeqForm.boxTrans`. -/
lemma boxTrans_def (X : SeqForm V) :
    X.boxTrans = match X with
      | .var p => .var p
      | .bot => .bot
      | .and A B => A.boxTrans.and B.boxTrans
      | .or A B => A.boxTrans.or B.boxTrans
      | .matImp A B => A.boxTrans.imp B.boxTrans
      | .imp A B => (A.boxTrans.imp B.boxTrans).box := by
  cases X <;> rfl

/-- `SeqForm.boxTrans` on an atomic variable. -/
@[simp, grind =]
theorem boxTrans_var (p : V) : (var p).boxTrans = ModalBoxForm.var p := rfl

/-- `SeqForm.boxTrans` on `SeqForm.bot`. -/
@[simp, grind =]
theorem boxTrans_bot : (bot : SeqForm V).boxTrans = ModalBoxForm.bot := rfl

/-- `SeqForm.boxTrans` on `X.and Y`. -/
@[simp, grind =]
theorem boxTrans_and (X Y : SeqForm V) : (X.and Y).boxTrans = X.boxTrans.and Y.boxTrans := rfl

/-- `SeqForm.boxTrans` on `X.or Y`. -/
@[simp, grind =]
theorem boxTrans_or (X Y : SeqForm V) : (X.or Y).boxTrans = X.boxTrans.or Y.boxTrans := rfl

/-- `SeqForm.boxTrans` on material implication `SeqForm.matImp A B`. -/
@[simp, grind =]
theorem boxTrans_matImp (A B : WFForm V) :
    (matImp A B).boxTrans = A.boxTrans.imp B.boxTrans := rfl

/-- `SeqForm.boxTrans` on strict implication `SeqForm.imp A B`. -/
@[simp, grind =]
theorem boxTrans_imp (A B : WFForm V) :
    (imp A B).boxTrans = (A.boxTrans.imp B.boxTrans).box := rfl

/-- Compatibility of `SeqForm.boxTrans` with the core formula embedding `WFForm.toSeqForm`. -/
@[simp, grind =]
theorem boxTrans_toSeqForm (A : WFForm V) : A.toSeqForm.boxTrans = A.boxTrans := by
  induction A with
  | var _ | bot | imp _ _ => rfl
  | and _ _ ihA ihB => exact congrArg₂ ModalBoxForm.and ihA ihB
  | or _ _ ihA ihB => exact congrArg₂ ModalBoxForm.or ihA ihB

/-- The $\square$-translation `SeqForm.boxTrans` is injective. -/
theorem boxTrans_injective : Function.Injective (boxTrans (V := V)) := by
  intro X Y h
  induction X generalizing Y with
  | var p =>
    cases Y
    · simp only [boxTrans_var, ModalBoxForm.var.injEq] at h; subst h; rfl
    all_goals simp at h
  | bot => cases Y <;> simp at h; rfl
  | and X₁ X₂ ih₁ ih₂ =>
    cases Y with
    | and Y₁ Y₂ =>
      simp only [boxTrans_and, ModalBoxForm.and.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | var _ | bot | or _ _ | matImp _ _ | imp _ _ => simp at h
  | or X₁ X₂ ih₁ ih₂ =>
    cases Y with
    | or Y₁ Y₂ =>
      simp only [boxTrans_or, ModalBoxForm.or.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | var _ | bot | and _ _ | matImp _ _ | imp _ _ => simp at h
  | matImp A₁ A₂ =>
    cases Y with
    | matImp B₁ B₂ =>
      simp only [boxTrans_matImp, ModalBoxForm.imp.injEq] at h
      rw [WFForm.boxTrans_injective h.1, WFForm.boxTrans_injective h.2]
    | var _ | bot | and _ _ | or _ _ | imp _ _ => simp at h
  | imp A₁ A₂ =>
    cases Y with
    | imp B₁ B₂ =>
      simp only [boxTrans_imp, ModalBoxForm.box.injEq, ModalBoxForm.imp.injEq] at h
      rw [WFForm.boxTrans_injective h.1, WFForm.boxTrans_injective h.2]
    | var _ | bot | and _ _ | or _ _ | matImp _ _ => simp at h

end SeqForm

/-! ### Faithful Sequent-Calculus Embedding of $\mathsf{G3WF_{N_2}}$ in $\mathsf{G3M_{Nec}}$ -/

private lemma boxTrans_eq_var_iff {V : Type u} {Z : SeqForm V} {p : V} :
    Z.boxTrans = ModalBoxForm.var p ↔ Z = SeqForm.var p := by
  cases Z <;> simp

private lemma boxTrans_eq_bot_iff {V : Type u} {Z : SeqForm V} :
    Z.boxTrans = ModalBoxForm.bot ↔ Z = SeqForm.bot := by
  cases Z <;> simp

private lemma boxTrans_eq_and_iff {V : Type u} {Z : SeqForm V} {X Y : ModalBoxForm V} :
    Z.boxTrans = X.and Y ↔
      ∃ A B : SeqForm V, Z = A.and B ∧ A.boxTrans = X ∧ B.boxTrans = Y := by
  cases Z <;> simp

private lemma boxTrans_eq_or_iff {V : Type u} {Z : SeqForm V} {X Y : ModalBoxForm V} :
    Z.boxTrans = X.or Y ↔
      ∃ A B : SeqForm V, Z = A.or B ∧ A.boxTrans = X ∧ B.boxTrans = Y := by
  cases Z <;> simp

private lemma boxTrans_eq_imp_iff {V : Type u} {Z : SeqForm V} {X Y : ModalBoxForm V} :
    Z.boxTrans = X.imp Y ↔
      ∃ A B : WFForm V, Z = SeqForm.matImp A B ∧ A.boxTrans = X ∧ B.boxTrans = Y := by
  cases Z <;> simp

private lemma boxTrans_eq_box_iff {V : Type u} {Z : SeqForm V} {X : ModalBoxForm V} :
    Z.boxTrans = X.box ↔
      ∃ A B : WFForm V, Z = SeqForm.imp A B ∧ X = A.boxTrans.imp B.boxTrans := by
  cases Z <;> simp [eq_comm]

private lemma exists_cons_of_mem_map_boxTrans {V : Type u} {Γ : Multiset (SeqForm V)}
    {Y : ModalBoxForm V} (h : Y ∈ Γ.map SeqForm.boxTrans) :
    ∃ Z Γ', Z.boxTrans = Y ∧ Γ = Z ::ₘ Γ' := by
  obtain ⟨Z, hZ, hZY⟩ := Multiset.mem_map.mp h
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hZ
  exact ⟨Z, Γ', hZY, rfl⟩

/-- Forward direction of the faithful sequent-calculus embedding: if $\Gamma \Rightarrow \Delta$
is derivable in $\mathsf{G3WF_{N_2}}$, then $\Gamma^{\square} \Rightarrow \Delta^{\square}$ is
derivable in $\mathsf{G3M_{Nec}}$. -/
theorem g3mNecProves_map_boxTrans_of_gwfProves {V : Type u}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProves Γ Δ) :
    G3MNecProves (Γ.map SeqForm.boxTrans) (Δ.map SeqForm.boxTrans) := by
  obtain ⟨d⟩ := h
  induction d with
  | id p Γ' Δ' =>
    simpa only [Multiset.map_cons, SeqForm.boxTrans_var] using
      ⟨G3MNecDeriv.id p (Γ'.map SeqForm.boxTrans) (Δ'.map SeqForm.boxTrans)⟩
  | botL Γ' Δ' =>
    simpa only [Multiset.map_cons, SeqForm.boxTrans_bot] using
      ⟨G3MNecDeriv.botL (Γ'.map SeqForm.boxTrans) (Δ'.map SeqForm.boxTrans)⟩
  | andL X Y Γ' Δ' _ ih =>
    obtain ⟨d⟩ := ih
    simp only [Multiset.map_cons, SeqForm.boxTrans_and] at d ⊢
    exact ⟨G3MNecDeriv.andL X.boxTrans Y.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d⟩
  | andR X Y Γ' Δ' _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    simp only [Multiset.map_cons, SeqForm.boxTrans_and] at d₁ d₂ ⊢
    exact ⟨G3MNecDeriv.andR X.boxTrans Y.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d₁ d₂⟩
  | orL X Y Γ' Δ' _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    simp only [Multiset.map_cons, SeqForm.boxTrans_or] at d₁ d₂ ⊢
    exact ⟨G3MNecDeriv.orL X.boxTrans Y.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d₁ d₂⟩
  | orR X Y Γ' Δ' _ ih =>
    obtain ⟨d⟩ := ih
    simp only [Multiset.map_cons, SeqForm.boxTrans_or] at d ⊢
    exact ⟨G3MNecDeriv.orR X.boxTrans Y.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d⟩
  | matImpL A B Γ' Δ' _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁; obtain ⟨d₂⟩ := ih₂
    simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, SeqForm.boxTrans_matImp] at d₁ d₂ ⊢
    exact ⟨G3MNecDeriv.impL A.boxTrans B.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d₁ d₂⟩
  | matImpR A B Γ' Δ' _ ih =>
    obtain ⟨d⟩ := ih
    simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, SeqForm.boxTrans_matImp] at d ⊢
    exact ⟨G3MNecDeriv.impR A.boxTrans B.boxTrans (Γ'.map SeqForm.boxTrans)
      (Δ'.map SeqForm.boxTrans) d⟩
  | impLR C D A B Γ' Δ' _ ih =>
    obtain ⟨d⟩ := ih
    simp only [Multiset.map_cons,
      SeqForm.boxTrans_matImp, SeqForm.boxTrans_toSeqForm, SeqForm.boxTrans_imp] at d ⊢
    exact ⟨G3MNecDeriv.boxLR (C.boxTrans.imp D.boxTrans) (A.boxTrans.imp B.boxTrans)
      (Γ'.map SeqForm.boxTrans) (Δ'.map SeqForm.boxTrans)
      (G3MNecDeriv.impR A.boxTrans B.boxTrans ((C.boxTrans.imp D.boxTrans) ::ₘ ∅) ∅
        (d.cast (Multiset.cons_swap _ _ ∅) rfl))⟩
  | impR A B Γ' Δ' _ ih =>
    obtain ⟨d⟩ := ih
    simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, SeqForm.boxTrans_imp] at d ⊢
    exact ⟨G3MNecDeriv.boxR (A.boxTrans.imp B.boxTrans)
      (Γ'.map SeqForm.boxTrans) (Δ'.map SeqForm.boxTrans)
      (G3MNecDeriv.impR A.boxTrans B.boxTrans ∅ ∅ d)⟩

private lemma gwfProves_of_g3mNecDeriv_map_boxTrans_aux {V : Type u} :
    ∀ n : ℕ, ∀ {Ξ Θ : Multiset (ModalBoxForm V)} (d : G3MNecDeriv Ξ Θ), d.height ≤ n →
      ∀ (Γ Δ : Multiset (SeqForm V)), Ξ = Γ.map SeqForm.boxTrans →
        Θ = Δ.map SeqForm.boxTrans → GWFProves Γ Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ξ Θ d hd Γ Δ hΞ hΘ
    cases d with
    | id p Ξ' Θ' =>
      obtain ⟨Z₁, Γ', hZ₁, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self (ModalBoxForm.var p) Ξ')
      obtain ⟨Z₂, Δ', hZ₂, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self (ModalBoxForm.var p) Θ')
      obtain rfl := boxTrans_eq_var_iff.mp hZ₁
      obtain rfl := boxTrans_eq_var_iff.mp hZ₂
      exact ⟨GWFDeriv.id p Γ' Δ'⟩
    | botL Ξ' _ =>
      obtain ⟨Z, Γ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self ModalBoxForm.bot Ξ')
      obtain rfl := boxTrans_eq_bot_iff.mp hZ
      exact ⟨GWFDeriv.botL Γ' Δ⟩
    | andL X Y Ξ' _ d' =>
      obtain ⟨Z, Γ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self (X.and Y) Ξ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_and_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_and, Multiset.cons_inj_right] at hΞ
      obtain ⟨g⟩ := ih d'.height (by simp only [G3MNecDeriv.height_andL] at hd; omega) d' le_rfl
        (A ::ₘ B ::ₘ Γ') Δ (by simp only [Multiset.map_cons, hΞ]) hΘ
      exact ⟨GWFDeriv.andL A B Γ' Δ g⟩
    | andR X Y _ Θ' d₁' d₂' =>
      obtain ⟨Z, Δ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self (X.and Y) Θ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_and_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_and, Multiset.cons_inj_right] at hΘ
      obtain ⟨g₁⟩ := ih d₁'.height (by simp only [G3MNecDeriv.height_andR] at hd; omega) d₁' le_rfl
        Γ (A ::ₘ Δ') hΞ (by simp only [Multiset.map_cons, hΘ])
      obtain ⟨g₂⟩ := ih d₂'.height (by simp only [G3MNecDeriv.height_andR] at hd; omega) d₂' le_rfl
        Γ (B ::ₘ Δ') hΞ (by simp only [Multiset.map_cons, hΘ])
      exact ⟨GWFDeriv.andR A B Γ Δ' g₁ g₂⟩
    | orL X Y Ξ' _ d₁' d₂' =>
      obtain ⟨Z, Γ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self (X.or Y) Ξ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_or_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_or, Multiset.cons_inj_right] at hΞ
      obtain ⟨g₁⟩ := ih d₁'.height (by simp only [G3MNecDeriv.height_orL] at hd; omega) d₁' le_rfl
        (A ::ₘ Γ') Δ (by simp only [Multiset.map_cons, hΞ]) hΘ
      obtain ⟨g₂⟩ := ih d₂'.height (by simp only [G3MNecDeriv.height_orL] at hd; omega) d₂' le_rfl
        (B ::ₘ Γ') Δ (by simp only [Multiset.map_cons, hΞ]) hΘ
      exact ⟨GWFDeriv.orL A B Γ' Δ g₁ g₂⟩
    | orR X Y _ Θ' d' =>
      obtain ⟨Z, Δ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self (X.or Y) Θ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_or_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_or, Multiset.cons_inj_right] at hΘ
      obtain ⟨g⟩ := ih d'.height (by simp only [G3MNecDeriv.height_orR] at hd; omega) d' le_rfl
        Γ (A ::ₘ B ::ₘ Δ') hΞ (by simp only [Multiset.map_cons, hΘ])
      exact ⟨GWFDeriv.orR A B Γ Δ' g⟩
    | impL X Y Ξ' _ d₁' d₂' =>
      obtain ⟨Z, Γ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self (X.imp Y) Ξ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_imp_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_matImp, Multiset.cons_inj_right] at hΞ
      obtain ⟨g₁⟩ := ih d₁'.height (by simp only [G3MNecDeriv.height_impL] at hd; omega) d₁' le_rfl
        Γ' (A.toSeqForm ::ₘ Δ) hΞ (by simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, hΘ])
      obtain ⟨g₂⟩ := ih d₂'.height (by simp only [G3MNecDeriv.height_impL] at hd; omega) d₂' le_rfl
        (B.toSeqForm ::ₘ Γ') Δ (by simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, hΞ]) hΘ
      exact ⟨GWFDeriv.matImpL A B Γ' Δ g₁ g₂⟩
    | impR X Y _ Θ' d' =>
      obtain ⟨Z, Δ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self (X.imp Y) Θ')
      obtain ⟨A, B, rfl, rfl, rfl⟩ := boxTrans_eq_imp_iff.mp hZ
      simp only [Multiset.map_cons, SeqForm.boxTrans_matImp, Multiset.cons_inj_right] at hΘ
      obtain ⟨g⟩ := ih d'.height (by simp only [G3MNecDeriv.height_impR] at hd; omega) d' le_rfl
        (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ')
        (by simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, hΞ])
        (by simp only [Multiset.map_cons, SeqForm.boxTrans_toSeqForm, hΘ])
      exact ⟨GWFDeriv.matImpR A B Γ Δ' g⟩
    | boxLR X Y Ξ' Θ' d' =>
      obtain ⟨Z₁, Γ', hZ₁, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΞ ▸ Multiset.mem_cons_self X.box Ξ')
      obtain ⟨Z₂, Δ', hZ₂, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self Y.box Θ')
      obtain ⟨C, D, rfl, rfl⟩ := boxTrans_eq_box_iff.mp hZ₁
      obtain ⟨A, B, rfl, rfl⟩ := boxTrans_eq_box_iff.mp hZ₂
      obtain ⟨d'', hle⟩ := d'.invImpR
      have hcast : (d''.cast (Multiset.cons_swap A.boxTrans (C.boxTrans.imp D.boxTrans) ∅)
          rfl).height = d''.height :=
        G3MNecDeriv.height_cast _ _ _
      have hlt : (d''.cast (Multiset.cons_swap A.boxTrans (C.boxTrans.imp D.boxTrans) ∅)
          rfl).height < n := by
        rw [hcast]
        simp only [G3MNecDeriv.height_boxLR] at hd
        omega
      obtain ⟨g⟩ := ih _ hlt
        (d''.cast (Multiset.cons_swap A.boxTrans (C.boxTrans.imp D.boxTrans) ∅) rfl) le_rfl
        (SeqForm.matImp C D ::ₘ A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅)
        (by simp) (by simp)
      exact ⟨GWFDeriv.impLR C D A B Γ' Δ' g⟩
    | boxR Y _ Θ' d' =>
      obtain ⟨Z, Δ', hZ, rfl⟩ := exists_cons_of_mem_map_boxTrans
        (hΘ ▸ Multiset.mem_cons_self Y.box Θ')
      obtain ⟨A, B, rfl, rfl⟩ := boxTrans_eq_box_iff.mp hZ
      obtain ⟨d'', hle⟩ := d'.invImpR
      have hlt : d''.height < n := by simp only [G3MNecDeriv.height_boxR] at hd; omega
      obtain ⟨g⟩ := ih d''.height hlt d'' le_rfl
        (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) (by simp) (by simp)
      exact ⟨GWFDeriv.impR A B Γ Δ' g⟩

/-- Backward direction of the faithful sequent-calculus embedding: if
$\Gamma^{\square} \Rightarrow \Delta^{\square}$ is derivable in $\mathsf{G3M_{Nec}}$, then
$\Gamma \Rightarrow \Delta$ is derivable in $\mathsf{G3WF_{N_2}}$. -/
theorem gwfProves_of_g3mNecProves_map_boxTrans {V : Type u}
    {Γ Δ : Multiset (SeqForm V)}
    (h : G3MNecProves (Γ.map SeqForm.boxTrans) (Δ.map SeqForm.boxTrans)) :
    GWFProves Γ Δ :=
  let ⟨d⟩ := h
  gwfProves_of_g3mNecDeriv_map_boxTrans_aux d.height d le_rfl Γ Δ rfl rfl

/-- Faithful sequent-calculus embedding between $\mathsf{G3WF_{N_2}}$ and $\mathsf{G3M_{Nec}}$:
$\vdash_{\mathsf{G3WF_{N_2}}} \Gamma \Rightarrow \Delta$ if and only if
$\vdash_{\mathsf{G3M_{Nec}}} \Gamma^{\square} \Rightarrow \Delta^{\square}$. -/
theorem gwfProves_iff_g3mNecProves_map_boxTrans {V : Type u}
    {Γ Δ : Multiset (SeqForm V)} :
    GWFProves Γ Δ ↔ G3MNecProves (Γ.map SeqForm.boxTrans) (Δ.map SeqForm.boxTrans) :=
  ⟨g3mNecProves_map_boxTrans_of_gwfProves, gwfProves_of_g3mNecProves_map_boxTrans⟩

/-! ### Modal Companion Theorem for $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$ -/

private lemma boxTrans_conjList_cons {V : Type u} (A : WFForm V) :
    ∀ t : List (WFForm V),
      (WFForm.conjList (A :: t)).boxTrans =
        ModalBoxForm.conjList ((A :: t).map WFForm.boxTrans)
  | [] => rfl
  | B :: u => by
    rw [WFForm.conjList_cons_cons, WFForm.boxTrans_and, boxTrans_conjList_cons B u]
    rfl

private lemma boxTrans_disjList {V : Type u} :
    ∀ l : List (WFForm V),
      (WFForm.disjList l).boxTrans = ModalBoxForm.disjList (l.map WFForm.boxTrans)
  | [] => rfl
  | [_] => rfl
  | A :: B :: t => by
    rw [WFForm.disjList_cons_cons, WFForm.boxTrans_or, boxTrans_disjList (B :: t)]
    rfl

private lemma mNecProves_imp_iff_box_imp {V : Type u} (P Q : ModalBoxForm V) :
    MNecProves (P.imp Q) ↔ MNecProves (P.imp Q).box :=
  ⟨MNecProves.nec, fun h ↦
    (mNecProves_iff_g3mNecProves_singleton (P.imp Q)).mpr
      (g3mNecProves_of_g3mNecProves_singleton_box (g3mNecProves_of_mNecProves h))⟩

private lemma mNecProves_boxTop_imp_iff_top_imp {V : Type u} (Q : ModalBoxForm V) :
    MNecProves (ModalBoxForm.top.box.imp Q) ↔ MNecProves (ModalBoxForm.top.imp Q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact mNecProves_of_taut_imp (MNecProves.mp h MNecProves.axNec) fun _ _ hq ↦ by simp [hq]
  · exact mNecProves_of_taut_imp (MNecProves.mp h (MNecProves.taut fun _ _ ↦ rfl))
      fun _ _ hq ↦ by simp [hq]

/-- A modal theoremhood predicate `LBox : ModalBoxForm V → Prop` is a *modal companion* of a
subintuitionistic theoremhood predicate `L : WFForm V → Prop` if, for every formula `A : WFForm V`,
`L A ↔ LBox A.boxTrans`. -/
def IsModalCompanion {V : Type u} (L : WFForm V → Prop) (LBox : ModalBoxForm V → Prop) : Prop :=
  ∀ A : WFForm V, L A ↔ LBox A.boxTrans

/-- Definitional expansion of `IsModalCompanion`. -/
lemma isModalCompanion_def {V : Type u} (L : WFForm V → Prop) (LBox : ModalBoxForm V → Prop) :
    IsModalCompanion L LBox = ∀ A : WFForm V, L A ↔ LBox A.boxTrans := rfl

/-- Characterization of `IsModalCompanion`. -/
@[simp, grind =] theorem isModalCompanion_iff {V : Type u} {L : WFForm V → Prop}
    {LBox : ModalBoxForm V → Prop} :
    IsModalCompanion L LBox ↔ ∀ A : WFForm V, L A ↔ LBox A.boxTrans := Iff.rfl

/-- Syntactic modal companion theorem for $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$:
for any formula $A \in \mathsf{Frm}$,
$\vdash_{\mathsf{WF_{N_2}}} A \iff \vdash_{\mathsf{M_{Nec}}} A^{\square}$. -/
theorem wfProves_iff_mNecProves_boxTrans {V : Type u} {A : WFForm V} :
    WFProves A ↔ MNecProves A.boxTrans := by
  have h1 : WFProves A ↔ GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) := by
    have hwf : GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) →
        WFProves (WFForm.top.imp A) :=
      wfProves_conjList_imp_disjList_of_gwfProves ([] : List (WFForm V)) [A]
    exact ⟨gwfProves_of_wfProves, fun h ↦ WFProves.mp WFProves.top (hwf h)⟩
  have h2 : GWFProves (∅ : Multiset (SeqForm V)) (A.toSeqForm ::ₘ ∅) ↔
      G3MNecProves (∅ : Multiset (ModalBoxForm V)) (A.boxTrans ::ₘ ∅) := by
    simpa using gwfProves_iff_g3mNecProves_map_boxTrans
      (Γ := (∅ : Multiset (SeqForm V))) (Δ := A.toSeqForm ::ₘ ∅)
  exact h1.trans (h2.trans (mNecProves_iff_g3mNecProves_singleton A.boxTrans).symm)

/-- The classical modal logic $\mathsf{M_{Nec}}$ is a modal companion of $\mathsf{WF_{N_2}}$. -/
theorem isModalCompanion_wfProves_mNecProves {V : Type u} :
    IsModalCompanion (WFProves (V := V)) (MNecProves (V := V)) :=
  fun _ ↦ wfProves_iff_mNecProves_boxTrans

/-- List-sequent modal companion equivalence between $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$:
for any finite lists $\Gamma, \Delta$ of $\mathsf{Frm}$ formulas,
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta \iff
\vdash_{\mathsf{M_{Nec}}} \left(\bigwedge \Gamma \rightarrow \bigvee \Delta\right)^{\square}$. -/
theorem wfProves_conjList_imp_disjList_iff_mNecProves_boxTrans {V : Type u}
    {Γ Δ : List (WFForm V)} :
    WFProves ((WFForm.conjList Γ).imp (WFForm.disjList Δ)) ↔
      MNecProves ((WFForm.conjList Γ).imp (WFForm.disjList Δ)).boxTrans := by
  cases Γ with
  | nil =>
    rw [WFForm.conjList_nil, WFForm.boxTrans_imp, boxTrans_disjList Δ]
    have htop : (WFForm.top : WFForm V).boxTrans = ModalBoxForm.top.box := rfl
    rw [htop, ← mNecProves_imp_iff_box_imp, mNecProves_boxTop_imp_iff_top_imp]
    have hwf : WFProves (WFForm.top.imp (WFForm.disjList Δ)) ↔ WFProves (WFForm.disjList Δ) :=
      ⟨fun h ↦ WFProves.mp WFProves.top h, fun h ↦ WFProves.af h⟩
    have hmnec : MNecProves (ModalBoxForm.top.imp (ModalBoxForm.disjList (Δ.map WFForm.boxTrans)))
        ↔ MNecProves (ModalBoxForm.disjList (Δ.map WFForm.boxTrans)) :=
      ⟨fun h ↦ MNecProves.mp h (MNecProves.taut fun _ _ ↦ rfl),
        fun h ↦ mNecProves_of_taut_imp h fun _ _ hQ ↦ by simp [hQ]⟩
    rw [hwf, hmnec, ← boxTrans_disjList Δ]
    exact wfProves_iff_mNecProves_boxTrans
  | cons A t =>
    rw [WFForm.boxTrans_imp, boxTrans_conjList_cons A t, boxTrans_disjList Δ,
      ← mNecProves_imp_iff_box_imp, mNecProves_conjList_imp_disjList_iff_g3mNecProves]
    refine Iff.trans
      ⟨gwfProves_of_wfProves_conjList_imp_disjList (A :: t) Δ,
        wfProves_conjList_imp_disjList_of_gwfProves (A :: t) Δ⟩ ?_
    rw [gwfProves_iff_g3mNecProves_map_boxTrans]
    simp only [Multiset.map_coe, List.map_map, Function.comp_def, SeqForm.boxTrans_toSeqForm]

/-- Multiset-sequent modal companion equivalence between $\mathsf{WF_{N_2}}$ and
$\mathsf{M_{Nec}}$: for any finite multisets $\Gamma, \Delta$ of $\mathsf{Frm}$ formulas,
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta \iff
\vdash_{\mathsf{M_{Nec}}} \left(\bigwedge \Gamma \rightarrow \bigvee \Delta\right)^{\square}$. -/
theorem wfProves_conjMultiset_imp_disjMultiset_iff_mNecProves_boxTrans {V : Type u}
    {Γ Δ : Multiset (WFForm V)} :
    WFProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)) ↔
      MNecProves ((WFForm.conjMultiset Γ).imp (WFForm.disjMultiset Δ)).boxTrans :=
  wfProves_conjList_imp_disjList_iff_mNecProves_boxTrans

/-- Finite-set modal companion equivalence between $\mathsf{WF_{N_2}}$ and $\mathsf{M_{Nec}}$:
for any finite subsets $\Gamma, \Delta$ of $\mathsf{Frm}$,
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge \Gamma \rightarrow \bigvee \Delta \iff
\vdash_{\mathsf{M_{Nec}}} \left(\bigwedge \Gamma \rightarrow \bigvee \Delta\right)^{\square}$. -/
theorem wfProves_conjFinset_imp_disjFinset_iff_mNecProves_boxTrans {V : Type u}
    {Γ Δ : Finset (WFForm V)} :
    WFProves ((WFForm.conjMultiset Γ.val).imp (WFForm.disjMultiset Δ.val)) ↔
      MNecProves ((WFForm.conjMultiset Γ.val).imp (WFForm.disjMultiset Δ.val)).boxTrans :=
  wfProves_conjMultiset_imp_disjMultiset_iff_mNecProves_boxTrans

/-- Neighborhood modal logic companion equivalence for $\mathsf{WF_{N_2}}$ and
$\mathrm{EM} + \square\top$: for any countable formula $A : \mathsf{WFForm}\ \mathbb{N}$,
$\vdash_{\mathsf{WF_{N_2}}} A$ if and only if
$(A^{\square})^{\circ} \in \mathrm{EM} + \square\top$. -/
theorem wfProves_iff_boxTrans_mem_logicEM_add_boxTop {A : WFForm ℕ} :
    WFProves A ↔
      A.boxTrans.toModalFormula ∈ ModalLogic.add ModalLogic.logicEM {ModalFormula.top.box} :=
  wfProves_iff_mNecProves_boxTrans.trans (mNecProves_iff_mem_logicEM_add_boxTop A.boxTrans)

/-- Under the literally printed two-premise $(R_{\lor_\square})$ rule (`G3MNecDerivPrinted`), the
faithful sequent-calculus embedding fails on the identity sequent $p \lor q \Rightarrow p \lor q$
for any distinct atomic variables $p \neq q$: $\mathsf{GWF_{N_2}}$ derives
$p \lor q \Rightarrow p \lor q$, whereas its $\square$-translation is underivable in
`G3MNecDerivPrinted`. -/
theorem gwfProves_and_not_g3mNecDerivPrinted_or {V : Type u} {p q : V} (hne : p ≠ q) :
    GWFProves (((SeqForm.var p).or (.var q)) ::ₘ ∅) (((SeqForm.var p).or (.var q)) ::ₘ ∅) ∧
      ¬ Nonempty (G3MNecDerivPrinted
        ((((SeqForm.var p).or (.var q)) ::ₘ ∅).map SeqForm.boxTrans)
        ((((SeqForm.var p).or (.var q)) ::ₘ ∅).map SeqForm.boxTrans)) :=
  ⟨gwfProves_idGeneral _ ∅ ∅, not_nonempty_g3mNecDerivPrinted_or_id hne⟩

end Papers.arxiv_2501_02322
