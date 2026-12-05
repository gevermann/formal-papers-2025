module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, "The Disjunction-Free Fragment
   of D_2 is Three-Valued", arXiv:2501.00501v1, https://arxiv.org/abs/2501.00501v1 (EPTCS 415,
   2024, pp. 257-270, doi:10.4204/EPTCS.415.22). Original paper copyright (c) 2024 H. Omori,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2501_00501.Defs

import Mathlib.Order.Zorn

/-!
# Soundness, Three-Valued Completeness, and Kripke Equivalence for $\mathbf{D}_2^-$

Soundness and strong completeness of the Hilbert system $\mathbf{D}_2^-$ with respect to the
three-valued semantics $\models_3$, together with the main equivalence between three-valued
consequence $\models_3$, four-valued consequence $\models_4^-$, discussive Kripke consequence
$\models_d$, and $\mathbf{D}_2^-$-provability $\vdash$, following Sections 3 and 4 of
Hitoshi Omori, *The Disjunction-Free Fragment of $\mathbf{D}_2$ is Three-Valued*
(`arXiv:2501.00501v1`).

## Main declarations

- `Papers.arxiv_2501_00501.D2Minus.IsAxiom.eval3_isDesignated`,
  `Papers.arxiv_2501_00501.D2Minus.Provable.semConsequence3`: soundness of $\mathbf{D}_2^-$ with
  respect to $\models_3$.
- `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.mem_iff_provable`,
  `Papers.arxiv_2501_00501.D2Minus.exists_isMaxNonTrivial_superset`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.provable_imp_iff`: Schumm's maximally
  non-trivial sets, Lindenbaum-style extension lemma via Zorn's lemma, and implication
  characterization.
- `Papers.arxiv_2501_00501.D2Minus.canonVal`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_one_iff`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_i_iff`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_zero_iff`,
  `Papers.arxiv_2501_00501.D2Minus.IsMaxNonTrivial.eval3_canonVal_iff`,
  `Papers.arxiv_2501_00501.D2Minus.provable_of_semConsequence3`,
  `Papers.arxiv_2501_00501.D2Minus.provable_iff_semConsequence3`: canonical three-valued valuation
  and strong completeness of $\mathbf{D}_2^-$ with respect to $\models_3$.
- `Papers.arxiv_2501_00501.semConsequence3_of_semConsequence4`,
  `Papers.arxiv_2501_00501.D2Minus.IsAxiom.exists_forces`,
  `Papers.arxiv_2501_00501.D2Minus.Provable.semConsequenceD`,
  `Papers.arxiv_2501_00501.semConsequence3_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.semConsequence4_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.semConsequence3_iff_semConsequence4`,
  `Papers.arxiv_2501_00501.D2Minus.provable_iff_semConsequenceD`: four-to-three reduction, Kripke
  soundness of $\mathbf{D}_2^-$, and the four-way equivalence of $\models_3$, $\models_4^-$,
  $\models_d$, and $\vdash$.
- `Papers.arxiv_2501_00501.not_semConsequenceD_explosion`,
  `Papers.arxiv_2501_00501.D2Minus.not_provable_explosion`: paraconsistency (failure of explosion)
  on a concrete two-world countermodel.

## Source correspondence

Corresponds to Sections 3 and 4 of `final_paper21_.tex`
(`arXiv:2501.00501v1`):
- Proposition 11 (`\label{prop:soundness}`, lines 234–239):
  `D2Minus.IsAxiom.eval3_isDesignated`, `D2Minus.Provable.semConsequence3`.
- Definition 12 & Remark 13 (lines 248–259): `D2Minus.IsMaxNonTrivial`,
  `D2Minus.isMaxNonTrivial_def`, `D2Minus.isMaxNonTrivial_iff`,
  `D2Minus.IsMaxNonTrivial.mem_iff_provable`.
- Lemma 14 (`\label{lem:Lindenbaum}`, lines 263–266):
  `D2Minus.exists_isMaxNonTrivial_superset`.
- Lemma 15 (`\label{lem:to-in-pdc}`, lines 270–272):
  `D2Minus.IsMaxNonTrivial.provable_imp_iff`.
- Definition 16 (lines 274–281): `D2Minus.canonVal`, `D2Minus.canonVal_def`.
- Lemma 17 (`\label{lem:canonical-valuation}`, lines 284–362):
  `D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_one_iff`,
  `D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_i_iff`,
  `D2Minus.IsMaxNonTrivial.eval3_canonVal_eq_zero_iff`,
  `D2Minus.IsMaxNonTrivial.eval3_canonVal_iff`. (Note: in Case 3, line 352 cites `(Ax10)` where
  `(Ax9)` applies; the formal proof directly invokes `(Ax9)`.)
- Theorem 1 (`\label{thm:completenesswrt3}`, lines 364–369):
  `D2Minus.provable_of_semConsequence3`, `D2Minus.provable_iff_semConsequence3`.
- Lemma 18 (`\label{lem:4implies3}`, lines 373–409): `semConsequence3_of_semConsequence4`.
- Theorem 2 (`\label{thm:3iffK}`, lines 413–419):
  `D2Minus.IsAxiom.exists_forces`, `D2Minus.Provable.semConsequenceD`,
  `semConsequence3_iff_semConsequenceD`, `semConsequence4_iff_semConsequenceD`,
  `semConsequence3_iff_semConsequence4`.
- Corollary 19 (lines 422–424): `D2Minus.provable_iff_semConsequenceD`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00501

universe u v

namespace D2Minus

/-! ### Soundness of $\mathbf{D}_2^-$ for the Three-Valued Semantics -/

section Soundness3

variable {α : Type u}

/-- Every instance of an axiom schema `(Ax1)`–`(Ax10)` takes a designated value in `ThreeVal`. -/
theorem IsAxiom.eval3_isDesignated {A : Formula α} (h : IsAxiom A) (v : α → ThreeVal) :
    (A.eval3 v).IsDesignated := by
  cases h with
  | ax1 A B =>
    simp only [Formula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax2 A B C =>
    simp only [Formula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax3 A B =>
    simp only [Formula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax4 A B =>
    simp only [Formula.eval3_imp, Formula.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax5 A B =>
    simp only [Formula.eval3_imp, Formula.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax6 A B C =>
    simp only [Formula.eval3_imp, Formula.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax7 A =>
    simp only [Formula.eval3_imp, Formula.eval3_neg]
    cases A.eval3 v <;> simp
  | ax8 A =>
    simp only [Formula.eval3_equiv, Formula.eval3_neg]
    cases A.eval3 v <;> simp
  | ax9 A B =>
    simp only [Formula.eval3_equiv, Formula.eval3_neg, Formula.eval3_andR, Formula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax10 A B =>
    simp only [Formula.eval3_equiv, Formula.eval3_neg, Formula.eval3_imp, Formula.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> simp

/-- Soundness of $\mathbf{D}_2^-$ with respect to three-valued semantics: $\Gamma \vdash A$
implies $\Gamma \models_3 A$. -/
theorem Provable.semConsequence3 {Γ : Set (Formula α)} {A : Formula α} (h : Provable Γ A) :
    SemConsequence3 Γ A := by
  rw [semConsequence3_iff]
  intro v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.eval3_isDesignated v
  | @mp B C _ _ ih₁ ih₂ =>
    rw [Formula.eval3_imp, ThreeVal.isDesignated_def] at ih₁
    rw [ThreeVal.isDesignated_def] at ih₂ ⊢
    exact ThreeVal.isDesignated_mp ih₁ ih₂

end Soundness3

/-! ### Maximally Non-Trivial Sets and Lindenbaum Extension -/

section Completeness3

variable {α : Type u}

/-- A set of formulas `S` is *maximally non-trivial* (Schumm) if some formula is unprovable
from `S` and adjoining any formula outside `S` renders every formula provable. -/
def IsMaxNonTrivial (S : Set (Formula α)) : Prop :=
  (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B

/-- Definitional expansion of `D2Minus.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_def (S : Set (Formula α)) :
    IsMaxNonTrivial S =
      ((∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B) := rfl

/-- Characterization of `D2Minus.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_iff (S : Set (Formula α)) :
    IsMaxNonTrivial S ↔
      (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B := Iff.rfl

/-- A maximally non-trivial set `S` is deductively closed: `A ∈ S ↔ S ⊢ A`. -/
theorem IsMaxNonTrivial.mem_iff_provable {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    {A : Formula α} : A ∈ S ↔ Provable S A := by
  refine ⟨Provable.hyp, fun hprov ↦ ?_⟩
  by_contra hnot
  rcases hS.1 with ⟨B, hB⟩
  have hins : Provable (insert A S) B := hS.2 A hnot B
  rw [provable_insert_iff] at hins
  exact hB (.mp hins hprov)

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type u} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact hU₁W haU₁
    · exact hU₂W (hLU₂ x hxL)

/-- Schumm / Lindenbaum extension lemma: if $\Gamma \not\vdash A$, then there exists a maximally
non-trivial superset $\Delta \supseteq \Gamma$ with $A \notin \Delta$. -/
theorem exists_isMaxNonTrivial_superset {Γ : Set (Formula α)} {A : Formula α}
    (h : ¬ Provable Γ A) : ∃ Δ, Γ ⊆ Δ ∧ IsMaxNonTrivial Δ ∧ A ∉ Δ := by
  let fam : Set (Set (Formula α)) := {T | Γ ⊆ T ∧ ¬ Provable T A}
  have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩
      exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hprov
      rcases (provable_iff_exists_list_subset (⋃₀ c) A).mp hprov with ⟨L, hLsub, hLprov⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne L hLsub with ⟨U, hUc, hLU⟩
      exact (hc hUc).2 (hLprov.mono fun x hx ↦ hLU x hx)
  rcases zorn_subset_nonempty fam hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨M, hΓM, hmax⟩
  have hM_sub : Γ ⊆ M := hmax.prop.1
  have hM_not_A : ¬ Provable M A := hmax.prop.2
  have himpA : ∀ {X : Formula α}, X ∉ M → Provable M (X.imp A) := by
    intro X hX
    rw [← provable_insert_iff]
    by_contra hnot
    have hmem : insert X M ∈ fam := ⟨hM_sub.trans (Set.subset_insert X M), hnot⟩
    have hle : insert X M ⊆ M := hmax.le_of_ge hmem (Set.subset_insert X M)
    exact hX (hle (Set.mem_insert X M))
  refine ⟨M, hΓM, ⟨⟨A, hM_not_A⟩, fun C hC B ↦ ?_⟩, fun hA ↦ hM_not_A (.hyp hA)⟩
  by_contra hnotCB
  have hnCB : ¬ Provable M (C.imp B) := fun hCB ↦ hnotCB ((provable_insert_iff M C B).mpr hCB)
  have hCB_not_mem : (C.imp B) ∉ M := fun hmem ↦ hnCB (.hyp hmem)
  have hCA : Provable M (C.imp A) := himpA hC
  have hCBA : Provable M ((C.imp B).imp A) := himpA hCB_not_mem
  have hAB_imp_A : Provable M ((A.imp B).imp A) := by
    rw [← provable_insert_iff]
    have hCA' : Provable (insert (A.imp B) M) (C.imp A) := hCA.mono (Set.subset_insert _ _)
    have hAB : Provable (insert (A.imp B) M) (A.imp B) := .hyp (Set.mem_insert _ _)
    have hCB' : Provable (insert (A.imp B) M) (C.imp B) := hCA'.imp_trans hAB
    exact .mp (hCBA.mono (Set.subset_insert _ _)) hCB'
  exact hM_not_A (.mp (.ax (.ax3 A B)) hAB_imp_A)

/-- Implication characterization in a maximally non-trivial set `S`:
$S \vdash A \to_d B$ iff $S \not\vdash A$ or $S \vdash B$. -/
theorem IsMaxNonTrivial.provable_imp_iff {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    (A B : Formula α) : Provable S (A.imp B) ↔ (¬ Provable S A ∨ Provable S B) := by
  classical
  constructor
  · intro himp
    by_cases hA : Provable S A
    · exact Or.inr (.mp himp hA)
    · exact Or.inl hA
  · rintro (hnA | hB)
    · have hnot : A ∉ S := fun hmem ↦ hnA (.hyp hmem)
      exact (provable_insert_iff S A B).mp (hS.2 A hnot B)
    · exact .mp (.ax (.ax1 B A)) hB

private lemma IsMaxNonTrivial.provable_or_provable_neg {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (A : Formula α) : Provable S A ∨ Provable S A.neg := by
  classical
  by_cases hn : Provable S A.neg
  · exact Or.inr hn
  · have himp : Provable S (A.neg.imp A) := (hS.provable_imp_iff A.neg A).mpr (Or.inl hn)
    exact Or.inl (.mp (.ax (.ax7 A)) himp)

private lemma Provable.neg_neg_iff {Γ : Set (Formula α)} (A : Formula α) :
    Provable Γ A.neg.neg ↔ Provable Γ A :=
  Provable.equiv_iff (.ax (.ax8 A))

private lemma Provable.neg_andR_iff {Γ : Set (Formula α)} (A B : Formula α) :
    Provable Γ (A.andR B).neg ↔ Provable Γ (B.imp A.neg) :=
  Provable.equiv_iff (.ax (.ax9 A B))

private lemma Provable.neg_imp_iff {Γ : Set (Formula α)} (A B : Formula α) :
    Provable Γ (A.imp B).neg ↔ Provable Γ (A.andR B.neg) :=
  Provable.equiv_iff (.ax (.ax10 A B))

/-! ### Canonical Valuation and Strong Completeness for $\mathbf{D}_2^-$ -/

/-- Canonical three-valued valuation $v_S : \alpha \to \{\mathbf{1}, \mathbf{i}, \mathbf{0}\}$
associated with a maximally non-trivial set `S`. -/
noncomputable def canonVal (S : Set (Formula α)) (p : α) : ThreeVal :=
  @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
    (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one)

/-- Definitional expansion of `D2Minus.canonVal`. -/
lemma canonVal_def (S : Set (Formula α)) (p : α) :
    canonVal S p =
      @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
        (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one) :=
  rfl

/-- Fundamental canonical valuation lemma: for maximally non-trivial `S`, the three-valued
evaluation `B.eval3 (canonVal S)` tracks provability of `B` and `~B` from `S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_iff {S : Set (Formula α)} (hS : IsMaxNonTrivial S)
    (B : Formula α) :
    (B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B) := by
  classical
  induction B with
  | var p =>
    rw [Formula.eval3_var, canonVal_def]
    have hcov := hS.provable_or_provable_neg (.var p)
    by_cases hp : Provable S (.var p) <;> by_cases hnp : Provable S (.neg (.var p)) <;>
      simp [hp, hnp] at hcov ⊢
  | neg C ih =>
    rcases ih with ⟨ih1, ihi, ih0⟩
    rw [Formula.eval3_neg, ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_i_iff,
      ThreeVal.neg_eq_zero_iff, ih0, ihi, ih1, Provable.neg_neg_iff]
    exact ⟨Iff.rfl, and_comm, Iff.rfl⟩
  | andR C D ihC ihD =>
    rcases ihC with ⟨ihC1, ihCi, ihC0⟩
    rcases ihD with ⟨_, _, ihD0⟩
    simp only [Formula.eval3_andR, ThreeVal.andR_eq_one_iff, ThreeVal.andR_eq_i_iff,
      ThreeVal.andR_eq_zero_iff, ne_eq, ihC1, ihCi, ihC0, ihD0,
      Provable.provable_andR_iff, Provable.neg_andR_iff, hS.provable_imp_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun ⟨h1, h2⟩ h ↦ h.elim h2 h1,
        fun h ↦ ⟨fun h1 ↦ h (Or.inr h1), fun h2 ↦ h (Or.inl h2)⟩⟩
    · exact ⟨fun ⟨⟨hC, hCn⟩, hD⟩ ↦ ⟨⟨hC, not_not.mp hD⟩, Or.inr hCn⟩,
        fun ⟨⟨hC, hD⟩, h⟩ ↦ ⟨⟨hC, h.resolve_left (not_not.mpr hD)⟩, not_not.mpr hD⟩⟩
    · exact not_and_or.symm
  | imp C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩
    rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [Formula.eval3_imp, ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_i_iff,
      ThreeVal.imp_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      hS.provable_imp_iff, Provable.neg_imp_iff, Provable.provable_andR_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact not_and_or.symm
    · exact ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨Or.inr hD, not_not.mp hC, hDn⟩,
        fun ⟨himp, hC, hDn⟩ ↦ ⟨not_not.mpr hC, himp.resolve_left (not_not.mpr hC), hDn⟩⟩
    · exact ⟨fun ⟨hC, hD⟩ h ↦ h.elim hC hD,
        fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩⟩

/-- Canonical valuation characterization for value $\mathbf{1}$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_one_iff {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (B : Formula α) :
    B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg :=
  (hS.eval3_canonVal_iff B).1

/-- Canonical valuation characterization for value $\mathbf{i}$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_i_iff {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (B : Formula α) :
    B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg :=
  (hS.eval3_canonVal_iff B).2.1

/-- Canonical valuation characterization for value $\mathbf{0}$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_zero_iff {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (B : Formula α) :
    B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B :=
  (hS.eval3_canonVal_iff B).2.2

/-- A formula is designated under `canonVal S` iff it is provable from `S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_isDesignated_iff {S : Set (Formula α)}
    (hS : IsMaxNonTrivial S) (B : Formula α) :
    (B.eval3 (canonVal S)).IsDesignated ↔ Provable S B := by
  rw [ThreeVal.isDesignated_def, ne_eq, hS.eval3_canonVal_eq_zero_iff, Classical.not_not]

/-- Strong completeness of $\mathbf{D}_2^-$ with respect to three-valued semantics:
$\Gamma \models_3 A$ implies $\Gamma \vdash A$. -/
theorem provable_of_semConsequence3 {Γ : Set (Formula α)} {A : Formula α}
    (h : SemConsequence3 Γ A) : Provable Γ A := by
  by_contra hnot
  rcases exists_isMaxNonTrivial_superset hnot with ⟨M, hΓM, hM, hA⟩
  rw [semConsequence3_iff] at h
  have hdes : (A.eval3 (canonVal M)).IsDesignated :=
    h (canonVal M) fun B hB ↦
      (hM.eval3_canonVal_isDesignated_iff B).mpr (.hyp (hΓM hB))
  have hprov : Provable M A := (hM.eval3_canonVal_isDesignated_iff A).mp hdes
  exact hA (hM.mem_iff_provable.mpr hprov)

/-- Soundness and completeness of $\mathbf{D}_2^-$ for the three-valued semantics:
$\Gamma \vdash A$ iff $\Gamma \models_3 A$. -/
theorem provable_iff_semConsequence3 (Γ : Set (Formula α)) (A : Formula α) :
    Provable Γ A ↔ SemConsequence3 Γ A :=
  ⟨Provable.semConsequence3, provable_of_semConsequence3⟩

end Completeness3

end D2Minus

/-! ### Four-to-Three Reduction, Kripke Soundness, and Main Equivalence -/

section MainEquivalence

variable {α : Type u}

private def embedThreeToFour : ThreeVal → FourVal
  | .one => .one
  | .i => .i
  | .zero => .zero

private lemma eval4_embedThreeToFour_iff (v₀ : α → ThreeVal) (A : Formula α) :
    (A.eval4 (embedThreeToFour ∘ v₀) = .one ↔ A.eval3 v₀ = .one) ∧
      (A.eval4 (embedThreeToFour ∘ v₀) = .zero ↔ A.eval3 v₀ = .zero) := by
  induction A with
  | var p =>
    simp only [Formula.eval4_var, Formula.eval3_var, Function.comp_apply]
    cases v₀ p <;> simp [embedThreeToFour]
  | neg B ih =>
    rcases ih with ⟨ih1, ih0⟩
    simp only [Formula.eval4_neg, Formula.eval3_neg,
      FourVal.neg_eq_one_iff, FourVal.neg_eq_zero_iff,
      ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_zero_iff]
    exact ⟨ih0, ih1⟩
  | andR B C ihB ihC =>
    rcases ihB with ⟨ihB1, ihB0⟩
    rcases ihC with ⟨_, ihC0⟩
    simp only [Formula.eval4_andR, Formula.eval3_andR,
      FourVal.andR_eq_one_iff, FourVal.andR_eq_zero_iff,
      ThreeVal.andR_eq_one_iff, ThreeVal.andR_eq_zero_iff]
    exact ⟨and_congr ihB1 (not_congr ihC0), or_congr ihB0 ihC0⟩
  | imp B C ihB ihC =>
    rcases ihB with ⟨_, ihB0⟩
    rcases ihC with ⟨ihC1, ihC0⟩
    simp only [Formula.eval4_imp, Formula.eval3_imp,
      FourVal.imp_eq_one_iff, FourVal.imp_eq_zero_iff,
      ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_zero_iff]
    exact ⟨or_congr ihB0 ihC1, and_congr (not_congr ihB0) ihC0⟩

/-- Four-valued semantic consequence implies three-valued semantic consequence:
$\Gamma \models_4^- A$ implies $\Gamma \models_3 A$. -/
theorem semConsequence3_of_semConsequence4 {Γ : Set (Formula α)} {A : Formula α}
    (h : SemConsequence4 Γ A) : SemConsequence3 Γ A := by
  rw [semConsequence3_iff]
  intro v₀ hΓ
  rw [semConsequence4_iff] at h
  have h4 : (A.eval4 (embedThreeToFour ∘ v₀)).IsDesignated := by
    refine h (embedThreeToFour ∘ v₀) fun B hB ↦ ?_
    rw [FourVal.isDesignated_def, ne_eq]
    have h3 := hΓ B hB
    rw [ThreeVal.isDesignated_def, ne_eq] at h3
    rwa [(eval4_embedThreeToFour_iff v₀ B).2]
  rw [FourVal.isDesignated_def, ne_eq] at h4
  rw [ThreeVal.isDesignated_def, ne_eq]
  rwa [← (eval4_embedThreeToFour_iff v₀ A).2]

namespace D2Minus

/-- Every axiom schema of $\mathbf{D}_2^-$ holds at some world in every $\mathbf{D}_2^-$-model. -/
theorem IsAxiom.exists_forces {A : Formula α} (M : D2Model.{u, v} α) (h : IsAxiom A) :
    ∃ w : M.W, M.forces w A := by
  cases h with
  | ax1 A B =>
    simp only [D2Model.exists_forces_imp_iff]
    intro hA _
    exact hA
  | ax2 A B C =>
    simp only [D2Model.exists_forces_imp_iff]
    intro hABC hAB hA
    exact hABC hA (hAB hA)
  | ax3 A B =>
    simp only [D2Model.exists_forces_imp_iff]
    intro hABA
    classical
    by_contra hnA
    exact hnA (hABA fun hA ↦ False.elim (hnA hA))
  | ax4 A B =>
    rw [D2Model.exists_forces_imp_iff, D2Model.exists_forces_andR_iff]
    exact And.left
  | ax5 A B =>
    rw [D2Model.exists_forces_imp_iff, D2Model.exists_forces_andR_iff]
    exact And.right
  | ax6 A B C =>
    simp only [D2Model.exists_forces_imp_iff, D2Model.exists_forces_andR_iff]
    intro hCA hCB hC
    exact ⟨hCA hC, hCB hC⟩
  | ax7 A =>
    simp only [D2Model.exists_forces_imp_iff, D2Model.forces_neg]
    intro hnAA
    classical
    by_contra hnA
    rcases M.nonempty with ⟨w₀⟩
    exact hnA (hnAA ⟨w₀, fun hw ↦ hnA ⟨w₀, hw⟩⟩)
  | ax8 A =>
    rw [D2Model.exists_forces_equiv_iff]
    simp only [D2Model.forces_neg, not_not]
  | ax9 A B =>
    rw [D2Model.exists_forces_equiv_iff, D2Model.exists_forces_imp_iff]
    simp only [D2Model.forces_neg, D2Model.forces_andR]
    constructor
    · rintro ⟨w, hw⟩ hB
      exact ⟨w, fun hwA ↦ hw ⟨hwA, hB⟩⟩
    · intro h
      classical
      by_cases hB : ∃ x : M.W, M.forces x B
      · rcases h hB with ⟨w, hwA⟩
        exact ⟨w, fun ⟨h1, _⟩ ↦ hwA h1⟩
      · rcases M.nonempty with ⟨w₀⟩
        exact ⟨w₀, fun ⟨_, h2⟩ ↦ hB h2⟩
  | ax10 A B =>
    rw [D2Model.exists_forces_equiv_iff, D2Model.exists_forces_andR_iff]
    simp only [D2Model.forces_neg, D2Model.forces_imp]
    constructor
    · rintro ⟨w, hw⟩
      push Not at hw
      exact ⟨hw.1, w, hw.2⟩
    · rintro ⟨hA, w, hwB⟩
      refine ⟨w, fun h ↦ ?_⟩
      rcases h with hnoA | hB
      · rcases hA with ⟨x, hx⟩
        exact hnoA x hx
      · exact hwB hB

/-- Soundness of $\mathbf{D}_2^-$ with respect to discussive Kripke semantics:
$\Gamma \vdash A$ implies $\Gamma \models_d A$. -/
theorem Provable.semConsequenceD {Γ : Set (Formula α)} {A : Formula α} (h : Provable Γ A) :
    SemConsequenceD.{u, v} Γ A := by
  rw [semConsequenceD_iff]
  intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.exists_forces M
  | @mp B C _ _ ih₁ ih₂ =>
    rw [D2Model.exists_forces_imp_iff] at ih₁
    exact ih₁ ih₂

end D2Minus

/-- Main theorem: three-valued consequence coincides with discussive Kripke consequence,
$\Gamma \models_3 A$ iff $\Gamma \models_d A$. -/
theorem semConsequence3_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (D2Minus.provable_of_semConsequence3 h).semConsequenceD,
    fun h ↦ semConsequence3_of_semConsequence4 (semConsequence4_of_semConsequenceD h)⟩

/-- Four-valued consequence coincides with discussive Kripke consequence:
$\Gamma \models_4^- A$ iff $\Gamma \models_d A$. -/
theorem semConsequence4_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence4 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (semConsequence3_iff_semConsequenceD.{u', v'} Γ A).mp
      (semConsequence3_of_semConsequence4 h),
    semConsequence4_of_semConsequenceD⟩

/-- Three-valued consequence coincides with four-valued consequence:
$\Gamma \models_3 A$ iff $\Gamma \models_4^- A$. -/
theorem semConsequence3_iff_semConsequence4 (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3 Γ A ↔ SemConsequence4 Γ A :=
  (semConsequence3_iff_semConsequenceD.{u, 0} Γ A).trans
    (semConsequence4_iff_semConsequenceD.{u, 0} Γ A).symm

/-- Completeness of $\mathbf{D}_2^-$ with respect to discussive Kripke semantics:
$\Gamma \vdash A$ iff $\Gamma \models_d A$. -/
theorem D2Minus.provable_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (Formula α)) (A : Formula α) :
    D2Minus.Provable Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  (D2Minus.provable_iff_semConsequence3 Γ A).trans
    (semConsequence3_iff_semConsequenceD.{u', v'} Γ A)

/-- Paraconsistency (failure of explosion) in $\mathbf{D}_2^-$:
$\{p_0, \sim p_0\} \not\models_d p_1$, witnessed directly by a two-world model. -/
theorem not_semConsequenceD_explosion.{v'} :
    ¬ SemConsequenceD.{0, v'} ({.var 0, .neg (.var 0)} : Set (Formula Nat)) (.var 1) := by
  intro h
  rw [semConsequenceD_iff] at h
  let v₄ : Nat → FourVal := fun n ↦ if n = 0 then .i else .zero
  have hsat : ∀ B ∈ ({.var 0, .neg (.var 0)} : Set (Formula Nat)),
      ∃ x, (D2Model.ofFourVal.{0, v'} v₄).forces x B := by
    intro B hB
    rw [D2Model.exists_forces_ofFourVal_iff.{0, v'}]
    rcases hB with rfl | rfl
    · simp [v₄]
    · simp [v₄]
  have hconc := h (D2Model.ofFourVal.{0, v'} v₄) hsat
  rw [D2Model.exists_forces_ofFourVal_iff.{0, v'}] at hconc
  simp [v₄] at hconc

/-- Syntactic paraconsistency (non-triviality of `{p₀, ~p₀}`): `{p₀, ~p₀} ⊬ p₁`. -/
theorem D2Minus.not_provable_explosion :
    ¬ D2Minus.Provable ({.var 0, .neg (.var 0)} : Set (Formula Nat)) (.var 1) := by
  rw [D2Minus.provable_iff_semConsequenceD.{0, 0}]
  exact not_semConsequenceD_explosion.{0}

end MainEquivalence

end Papers.arxiv_2501_00501
