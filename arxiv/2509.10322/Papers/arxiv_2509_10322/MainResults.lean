module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, German Mejia,
   "Effects of the Strict-Tolerant Approach on Intuitionistic and Minimal Logic",
   arXiv:2509.10322, https://arxiv.org/abs/2509.10322. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10322.DisjunctionReduction
public import Papers.arxiv_2509_10322.Glivenko

/-!
# Main Collapse, Trivialization, and Metainferential Separation Theorems

This module formalizes Theorems 4.4–4.8 and the unnumbered metainferential and paraconsistent
results of Section 4 of Victor Barroso-Nascimento and German Mejia, *Effects of the
Strict-Tolerant Approach on Intuitionistic and Minimal Logic* (`arXiv:2509.10322`).

## Main results

- `stIntuitionisticEntails_iff_classicalEntails`: Theorem 4.4 — `Γ ⊨_{ST}^i A ↔ Γ ⊨_c A`.
- `classicalEntails_of_stMinimalEntails`: Theorem 4.5 — `Γ ⊨_{ST}^m A → Γ ⊨_c A`.
- `exists_classicalEntails_not_stMinimalEntails`: Theorem 4.6 — `∃ Γ A, Γ ⊨_c A ∧ ¬(Γ ⊨_{ST}^m A)`.
- `not_stMinimalEntails`: Theorem 4.7 — `∀ Γ A, ¬(Γ ⊨_{ST}^m A)`.
- `metaMinimalEntails_self`, `metaMinimalEntails_empty_refl`, and
  `exists_minimal_satisfiesST_atom`: non-triviality of minimal strict-tolerant metaconsequence
  (Section 4, p. 9).
- `exists_metaIntuitionisticEntails_not_metaMinimalEntails`: separation of minimal
  metaconsequence from intuitionistic and classical metaconsequence (Section 4, p. 10).
- `metaClassicalEntails_conj_intro`, `not_metaIntuitionisticEntails_conj_intro`,
  `not_metaMinimalEntails_conj_intro`, and
  `exists_metaClassicalEntails_not_intuitionistic_not_minimal`: Theorem 4.8 — separation of
  classical metaconsequence from intuitionistic and minimal metaconsequence.
- `metaEntails_pairwise_distinct`: pairwise distinctness of `⊨_{STM}^m`, `⊨_{STM}^i`, and
  `⊨_{STM}^c`.
- `stIntuitionisticEntails_explosion`, `not_stMinimalEntails_explosion`,
  `metaMinimalEntails_falsum_elim`, `metaIntuitionisticEntails_falsum_elim`,
  `metaClassicalEntails_contradiction_elim`, `not_metaIntuitionisticEntails_contradiction_elim`,
  and `not_metaMinimalEntails_contradiction_elim`: paraconsistent explosion comparisons
  (Section 4, pp. 11–12).
-/

public section

namespace Papers.arxiv_2509_10322

open Cslib.Logic.PL

universe u

section InferentialResults

variable {Atom : Type u}

/-- Theorem 4.4: intuitionistic strict-tolerant consequence collapses into classical
consequence, `Γ ⊨_{ST}^i A ↔ Γ ⊨_c A`.
(Note: the source statement at `main.tex:468` typesets the subscript as `\vDash_{STM}^{i}` while
the proof and surrounding references use `\vDash_{ST}^{i}`.) -/
theorem stIntuitionisticEntails_iff_classicalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) :
    stIntuitionisticEntails Γ A ↔ classicalEntails Γ A := by
  constructor
  · intro h
    rw [← stClassicalEntails_iff_classicalEntails, stClassicalEntails_iff]
    rw [stIntuitionisticEntails_iff] at h
    exact fun I hI ↦ h I hI.isIntuitionistic
  · intro h
    have hDNeg : intuitionisticEntails Γ (neg (neg A)) := glivenko_generalized h
    rw [intuitionisticEntails_iff] at hDNeg
    rw [stIntuitionisticEntails_iff]
    intro I hI
    rw [Interpretation.satisfiesST_iff]
    intro hΓ hFalse
    have hTrueDNeg : I.IsTrue (neg (neg A)) := hDNeg I hI hΓ
    obtain ⟨w⟩ := I.nonempty
    have hBot : I.botVal w :=
      (I.isTrue_iff _).mp hTrueDNeg w w (I.refl w) ((I.isFalse_iff _).mp hFalse w)
    exact hI.not_botVal w hBot

/-- Theorem 4.5: minimal strict-tolerant consequence implies classical consequence,
`Γ ⊨_{ST}^m A → Γ ⊨_c A`. -/
theorem classicalEntails_of_stMinimalEntails {Γ : Set (Formula Atom)} {A : Formula Atom}
    (h : stMinimalEntails Γ A) : classicalEntails Γ A := by
  rw [← stClassicalEntails_iff_classicalEntails, stClassicalEntails_iff]
  rw [stMinimalEntails_iff] at h
  exact fun I hI ↦ h I hI.isMinimal

/-- Theorem 4.7: minimal strict-tolerant logic has no valid inferences; for every `Γ` and `A`,
`Γ ⊭_{ST}^m A`. -/
theorem not_stMinimalEntails (Γ : Set (Formula Atom)) (A : Formula Atom) :
    ¬stMinimalEntails Γ A := by
  intro h
  rw [stMinimalEntails_iff] at h
  have hSat := (Interpretation.satisfiesST_iff _ _).mp
    (h (trivialMinimalInterpretation Atom) (isMinimal_trivialMinimalInterpretation Atom))
  have hΓ : (trivialMinimalInterpretation Atom).SatisfiesSet Γ := by
    rw [Interpretation.satisfiesSet_iff]
    intro B _
    exact (Interpretation.isTrue_iff _ _).mpr fun w ↦ forces_trivialMinimalInterpretation w B
  have hFalse : (trivialMinimalInterpretation Atom).IsFalse A :=
    (Interpretation.isFalse_iff _ _).mpr fun w ↦ forces_trivialMinimalInterpretation w (neg A)
  exact hSat hΓ hFalse

/-- Theorem 4.6: there exist `Γ` and `A` such that `Γ ⊨_c A` but `Γ ⊭_{ST}^m A`.
(See also `classicalEntails_exFalso_instance` and `not_stMinimalEntails_exFalso` for the paper's
two-atom witness `¬a → (a → b)`; the source statement at `main.tex:497` typesets the subscript as
`\nvDash_{STM}^{m}` while the proof uses `\nvDash_{ST}^{m}`.) -/
theorem exists_classicalEntails_not_stMinimalEntails :
    ∃ (Γ : Set (Formula Atom)) (A : Formula Atom),
      classicalEntails Γ A ∧ ¬stMinimalEntails Γ A := by
  refine ⟨∅, neg .falsum, ?_, not_stMinimalEntails ∅ (neg .falsum)⟩
  rw [classicalEntails_iff_boolEval]
  intro _ _ hBot
  exact hBot

end InferentialResults

section MetainferentialResults

variable {Atom : Type u}

/-- Non-triviality of minimal strict-tolerant metaconsequence (Section 4, p. 9):
every reflexive single-premise metainference `S ⇒* S` is valid in minimal logic. -/
theorem metaMinimalEntails_self (S : STInference Atom) :
    metaMinimalEntails [S] S := by
  rw [metaMinimalEntails_iff]
  intro I _
  rw [Interpretation.satisfiesMetaST_iff]
  intro hPrem
  exact hPrem S List.mem_cons_self

/-- The paper's explicit valid minimal metainference `(⇒ A) ⊨_{STM}^m (⇒ A)` (Section 4, p. 9). -/
theorem metaMinimalEntails_empty_refl (A : Formula Atom) :
    metaMinimalEntails [⟨∅, A⟩] ⟨∅, A⟩ :=
  metaMinimalEntails_self ⟨∅, A⟩

/-- Non-vacuity witness for `(⇒ a) ⊨_{STM}^m (⇒ a)` (Section 4, p. 9): the one-world minimal
interpretation with `v_w(a) = 1` and `v_w(⊥) = 0` satisfies `⇒ a`. -/
theorem exists_minimal_satisfiesST_atom (a : Atom) :
    ∃ I : Interpretation Atom, I.IsMinimal ∧ I.SatisfiesST ⟨∅, .atom a⟩ := by
  let I : Interpretation Atom := Interpretation.ofBoolVal (fun p ↦ p = a)
  have hClass : I.IsClassical := Interpretation.isClassical_ofBoolVal _
  refine ⟨I, hClass.isMinimal, ?_⟩
  rw [Interpretation.satisfiesST_iff]
  intro _ hFalse
  have hNotTrue : ¬I.IsTrue (.atom a) := (hClass.isFalse_iff_not_isTrue (.atom a)).mp hFalse
  exact hNotTrue ((Interpretation.isTrue_ofBoolVal_iff _ (.atom a)).mpr rfl)

/-- Monotonicity of metaconsequence: minimal metaconsequence implies intuitionistic
metaconsequence. -/
theorem metaIntuitionisticEntails_of_metaMinimalEntails {Θ : List (STInference Atom)}
    {S : STInference Atom} (h : metaMinimalEntails Θ S) :
    metaIntuitionisticEntails Θ S := by
  rw [metaIntuitionisticEntails_iff]
  rw [metaMinimalEntails_iff] at h
  exact fun I hI ↦ h I hI.isMinimal

/-- Monotonicity of metaconsequence: intuitionistic metaconsequence implies classical
metaconsequence. -/
theorem metaClassicalEntails_of_metaIntuitionisticEntails {Θ : List (STInference Atom)}
    {S : STInference Atom} (h : metaIntuitionisticEntails Θ S) :
    metaClassicalEntails Θ S := by
  rw [metaClassicalEntails_iff]
  rw [metaIntuitionisticEntails_iff] at h
  exact fun I hI ↦ h I hI.isIntuitionistic

/-- Metainferential separation between intuitionistic (and classical) logic and minimal logic
via empty premise sequences (Section 4, p. 10). -/
theorem exists_metaIntuitionisticEntails_not_metaMinimalEntails :
    ∃ (Θ : List (STInference Atom)) (S : STInference Atom),
      metaIntuitionisticEntails Θ S ∧ ¬metaMinimalEntails Θ S := by
  refine ⟨[], ⟨∅, neg .falsum⟩, ?_, ?_⟩
  · rw [metaIntuitionisticEntails_nil_iff, stIntuitionisticEntails_iff_classicalEntails,
      classicalEntails_iff_boolEval]
    intro _ _ hBot
    exact hBot
  · rw [metaMinimalEntails_nil_iff]
    exact not_stMinimalEntails ∅ (neg .falsum)

/-- Classical validity of the conjunction-introduction metainference
`(⇒ A), (⇒ B) ⊨_{STM}^c (⇒ A ∧ B)` (used in the proof of Theorem 4.8). -/
theorem metaClassicalEntails_conj_intro (A B : Formula Atom) :
    metaClassicalEntails [⟨∅, A⟩, ⟨∅, B⟩] ⟨∅, .and A B⟩ := by
  classical
  rw [metaClassicalEntails_iff]
  intro I hI
  rw [Interpretation.satisfiesMetaST_iff]
  intro hPrem
  rw [Interpretation.satisfiesST_iff]
  intro _
  have hNotFalseA : ¬I.IsFalse A :=
    (I.satisfiesST_iff ⟨∅, A⟩).mp (hPrem ⟨∅, A⟩ List.mem_cons_self)
      (Interpretation.satisfiesSet_empty I)
  have hNotFalseB : ¬I.IsFalse B :=
    (I.satisfiesST_iff ⟨∅, B⟩).mp
      (hPrem ⟨∅, B⟩ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Interpretation.satisfiesSet_empty I)
  rw [hI.isFalse_iff_not_isTrue] at hNotFalseA hNotFalseB ⊢
  have hTrueA : I.IsTrue A := not_not.mp hNotFalseA
  have hTrueB : I.IsTrue B := not_not.mp hNotFalseB
  exact not_not.mpr ((I.isTrue_iff (.and A B)).mpr fun w ↦
    ⟨(I.isTrue_iff A).mp hTrueA w, (I.isTrue_iff B).mp hTrueB w⟩)

/-- Three-world fork Kripke interpretation (`0 R 1`, `0 R 2`, reflexive) from the proof of
Theorem 4.8 (`main.tex:565-590`): `a` holds only at world `1`, `b` holds only at world `2`, and
`⊥` holds nowhere. -/
def forkInterpretation (a b : Atom) : Interpretation Atom where
  World := ULift.{u} (Fin 3)
  nonempty := ⟨ULift.up 0⟩
  rel u v := u.down = v.down ∨ u.down = 0
  refl _ := Or.inl rfl
  trans {u v w} huv hvw := by
    rcases huv with huv | hu0
    · rw [huv]
      exact hvw
    · exact Or.inr hu0
  atomVal u p := (u.down = 1 ∧ p = a) ∨ (u.down = 2 ∧ p = b)
  botVal _ := False

/-- `forkInterpretation a b` is an intuitionistic (and hence minimal) interpretation. -/
theorem isIntuitionistic_forkInterpretation (a b : Atom) :
    (forkInterpretation a b).IsIntuitionistic := by
  rw [Interpretation.isIntuitionistic_iff_atomic]
  refine ⟨fun p u v hR hu ↦ ?_, fun _ h ↦ h⟩
  rcases hR with hEq | hu0
  · rcases hu with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · exact Or.inl ⟨hEq.symm.trans h1, rfl⟩
    · exact Or.inr ⟨hEq.symm.trans h2, rfl⟩
  · rcases hu with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd (hu0.symm.trans h1) (by decide)
    · exact absurd (hu0.symm.trans h2) (by decide)

/-- Theorem 4.8 (paper's exact conjunction-introduction counterexample, intuitionistic):
for distinct atoms `a ≠ b`, `(⇒ a), (⇒ b) ⊭_{STM}^i (⇒ a ∧ b)`. -/
theorem not_metaIntuitionisticEntails_conj_intro {a b : Atom} (hab : a ≠ b) :
    ¬metaIntuitionisticEntails [⟨∅, .atom a⟩, ⟨∅, .atom b⟩] ⟨∅, .and (.atom a) (.atom b)⟩ := by
  intro hMeta
  rw [metaIntuitionisticEntails_iff] at hMeta
  have hSat := (Interpretation.satisfiesMetaST_iff _ _ _).mp
    (hMeta (forkInterpretation a b) (isIntuitionistic_forkInterpretation a b))
  have hPrem : ∀ S' ∈ ([⟨∅, .atom a⟩, ⟨∅, .atom b⟩] : List (STInference Atom)),
      (forkInterpretation a b).SatisfiesST S' := by
    intro S' hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · rw [Interpretation.satisfiesST_iff]
      intro _ hFalseA
      exact (Interpretation.isFalse_iff _ _).mp hFalseA
        (ULift.up 1) (ULift.up 1) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
    · rw [Interpretation.satisfiesST_iff]
      intro _ hFalseB
      exact (Interpretation.isFalse_iff _ _).mp hFalseB
        (ULift.up 2) (ULift.up 2) (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
  have hNotFalseAnd : ¬(forkInterpretation a b).IsFalse (.and (.atom a) (.atom b)) :=
    (Interpretation.satisfiesST_iff _ _).mp (hSat hPrem) (Interpretation.satisfiesSet_empty _)
  apply hNotFalseAnd
  rw [(isIntuitionistic_forkInterpretation a b).isFalse_iff_forall_not_forces]
  rintro u ⟨hA, hB⟩
  rcases hA with ⟨h1, _⟩ | ⟨h2, hEq⟩
  · rcases hB with ⟨_, hEq⟩ | ⟨h2, _⟩
    · exact hab hEq.symm
    · exact absurd (h1.symm.trans h2) (by decide)
  · exact hab hEq

/-- Theorem 4.8 (paper's exact conjunction-introduction counterexample, minimal):
for distinct atoms `a ≠ b`, `(⇒ a), (⇒ b) ⊭_{STM}^m (⇒ a ∧ b)`. -/
theorem not_metaMinimalEntails_conj_intro {a b : Atom} (hab : a ≠ b) :
    ¬metaMinimalEntails [⟨∅, .atom a⟩, ⟨∅, .atom b⟩] ⟨∅, .and (.atom a) (.atom b)⟩ :=
  fun h ↦ not_metaIntuitionisticEntails_conj_intro hab
    (metaIntuitionisticEntails_of_metaMinimalEntails h)

/-- Three-world fork Kripke interpretation (`0 R 1`, `0 R 2`, reflexive) from Section 4, p. 11
(`main.tex:616`): `a` holds only at world `1`, and `⊥` and all other atoms hold nowhere. -/
def contradictionFork (a : Atom) : Interpretation Atom where
  World := ULift.{u} (Fin 3)
  nonempty := ⟨ULift.up 0⟩
  rel u v := u.down = v.down ∨ u.down = 0
  refl _ := Or.inl rfl
  trans {u v w} huv hvw := by
    rcases huv with huv | hu0
    · rw [huv]
      exact hvw
    · exact Or.inr hu0
  atomVal u p := u.down = 1 ∧ p = a
  botVal _ := False

/-- `contradictionFork a` is an intuitionistic (and hence minimal) interpretation. -/
theorem isIntuitionistic_contradictionFork (a : Atom) :
    (contradictionFork a).IsIntuitionistic := by
  rw [Interpretation.isIntuitionistic_iff_atomic]
  refine ⟨fun p u v hR ⟨h1, rfl⟩ ↦ ?_, fun _ h ↦ h⟩
  rcases hR with hEq | hu0
  · exact ⟨hEq.symm.trans h1, rfl⟩
  · exact absurd (hu0.symm.trans h1) (by decide)

private theorem contradictionFork_satisfies_premises (a : Atom) :
    ∀ S' ∈ ([⟨∅, .atom a⟩, ⟨∅, neg (.atom a)⟩] : List (STInference Atom)),
      (contradictionFork a).SatisfiesST S' := by
  intro S' hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl
  · rw [Interpretation.satisfiesST_iff]
    intro _ hFalseA
    exact (Interpretation.isFalse_iff _ _).mp hFalseA
      (ULift.up 1) (ULift.up 1) (Or.inl rfl) ⟨rfl, rfl⟩
  · rw [Interpretation.satisfiesST_iff]
    intro _ hFalseNegA
    have hNegAtTwo : (contradictionFork a).forces (ULift.up 2) (neg (.atom a)) := by
      intro w hR ⟨h1, _⟩
      rcases hR with hEq | h20
      · exact absurd (hEq.trans h1) (by decide)
      · exact absurd h20 (by decide)
    exact (Interpretation.isFalse_iff _ _).mp hFalseNegA
      (ULift.up 2) (ULift.up 2) (Or.inl rfl) hNegAtTwo

/-- Classical validity of the contradiction-elimination metainference
`(⇒ A), (⇒ ¬A) ⊨_{STM}^c (⇒ B)`. -/
theorem metaClassicalEntails_contradiction_elim (A B : Formula Atom) :
    metaClassicalEntails [⟨∅, A⟩, ⟨∅, neg A⟩] ⟨∅, B⟩ := by
  classical
  rw [metaClassicalEntails_iff]
  intro I hI
  rw [Interpretation.satisfiesMetaST_iff]
  intro hPrem
  have hNotFalseA : ¬I.IsFalse A :=
    (I.satisfiesST_iff ⟨∅, A⟩).mp (hPrem ⟨∅, A⟩ List.mem_cons_self)
      (Interpretation.satisfiesSet_empty I)
  have hNotFalseNegA : ¬I.IsFalse (neg A) :=
    (I.satisfiesST_iff ⟨∅, neg A⟩).mp
      (hPrem ⟨∅, neg A⟩ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Interpretation.satisfiesSet_empty I)
  rw [hI.isFalse_iff_not_isTrue] at hNotFalseA hNotFalseNegA
  have hTrueA : I.IsTrue A := not_not.mp hNotFalseA
  have hTrueNegA : I.IsTrue (neg A) := not_not.mp hNotFalseNegA
  obtain ⟨w⟩ := I.nonempty
  have hBot : I.botVal w :=
    (I.isTrue_iff _).mp hTrueNegA w w (I.refl w) ((I.isTrue_iff _).mp hTrueA w)
  exact False.elim (hI.isIntuitionistic.not_botVal w hBot)

/-- Section 4, pp. 11–12 (`main.tex:605-616`): the metainference `(⇒ a), (⇒ ¬a) ⇒* (⇒ b)` is
invalid in intuitionistic strict-tolerant metaconsequence whenever `a ≠ b`. -/
theorem not_metaIntuitionisticEntails_contradiction_elim {a b : Atom} (hab : a ≠ b) :
    ¬metaIntuitionisticEntails [⟨∅, .atom a⟩, ⟨∅, neg (.atom a)⟩] ⟨∅, .atom b⟩ := by
  intro hMeta
  rw [metaIntuitionisticEntails_iff] at hMeta
  have hSat := (Interpretation.satisfiesMetaST_iff _ _ _).mp
    (hMeta (contradictionFork a) (isIntuitionistic_contradictionFork a))
  have hNotFalseB : ¬(contradictionFork a).IsFalse (.atom b) :=
    (Interpretation.satisfiesST_iff _ _).mp (hSat (contradictionFork_satisfies_premises a))
      (Interpretation.satisfiesSet_empty _)
  apply hNotFalseB
  rw [(isIntuitionistic_contradictionFork a).isFalse_iff_forall_not_forces]
  rintro _ ⟨_, hEq⟩
  exact hab hEq.symm

/-- Section 4, pp. 11–12 (`main.tex:605-616`): the metainference `(⇒ a), (⇒ ¬a) ⇒* (⇒ b)` is
invalid in minimal strict-tolerant metaconsequence whenever `a ≠ b`. -/
theorem not_metaMinimalEntails_contradiction_elim {a b : Atom} (hab : a ≠ b) :
    ¬metaMinimalEntails [⟨∅, .atom a⟩, ⟨∅, neg (.atom a)⟩] ⟨∅, .atom b⟩ :=
  fun h ↦ not_metaIntuitionisticEntails_contradiction_elim hab
    (metaIntuitionisticEntails_of_metaMinimalEntails h)

/-- Single-atom instance of contradiction-elimination failure: `(⇒ a), (⇒ ¬a) ⊭_{STM}^i (⇒ ⊥)`. -/
theorem not_metaIntuitionisticEntails_contradiction_falsum (a : Atom) :
    ¬metaIntuitionisticEntails [⟨∅, .atom a⟩, ⟨∅, neg (.atom a)⟩] ⟨∅, .falsum⟩ := by
  intro hMeta
  rw [metaIntuitionisticEntails_iff] at hMeta
  have hSat := (Interpretation.satisfiesMetaST_iff _ _ _).mp
    (hMeta (contradictionFork a) (isIntuitionistic_contradictionFork a))
  have hNotFalseBot : ¬(contradictionFork a).IsFalse .falsum :=
    (Interpretation.satisfiesST_iff _ _).mp (hSat (contradictionFork_satisfies_premises a))
      (Interpretation.satisfiesSet_empty _)
  exact hNotFalseBot (Interpretation.isFalse_falsum _)

/-- Theorem 4.8: for some `Θ` and `S`, `Θ ⊨_{STM}^c S` while `Θ ⊭_{STM}^i S` and
`Θ ⊭_{STM}^m S` (valid for every nonempty atom type; see `not_metaIntuitionisticEntails_conj_intro`
for the two-atom conjunction-introduction witness). -/
theorem exists_metaClassicalEntails_not_intuitionistic_not_minimal [Nonempty Atom] :
    ∃ (Θ : List (STInference Atom)) (S : STInference Atom),
      metaClassicalEntails Θ S ∧ ¬metaIntuitionisticEntails Θ S ∧ ¬metaMinimalEntails Θ S := by
  obtain ⟨a⟩ := ‹Nonempty Atom›
  have hNotI := not_metaIntuitionisticEntails_contradiction_falsum a
  exact ⟨[⟨∅, .atom a⟩, ⟨∅, neg (.atom a)⟩], ⟨∅, .falsum⟩,
    metaClassicalEntails_contradiction_elim (.atom a) .falsum,
    hNotI,
    fun hM ↦ hNotI (metaIntuitionisticEntails_of_metaMinimalEntails hM)⟩

/-- Pairwise distinctness of the minimal, intuitionistic, and classical strict-tolerant
metaconsequence relations (Abstract and Section 4, pp. 10–11). -/
theorem metaEntails_pairwise_distinct [Nonempty Atom] :
    metaMinimalEntails (Atom := Atom) ≠ metaIntuitionisticEntails ∧
    metaIntuitionisticEntails (Atom := Atom) ≠ metaClassicalEntails ∧
    metaMinimalEntails (Atom := Atom) ≠ metaClassicalEntails := by
  obtain ⟨Θ₁, S₁, hI₁, hNotM₁⟩ :=
    exists_metaIntuitionisticEntails_not_metaMinimalEntails (Atom := Atom)
  obtain ⟨Θ₂, S₂, hC₂, hNotI₂, hNotM₂⟩ :=
    exists_metaClassicalEntails_not_intuitionistic_not_minimal (Atom := Atom)
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    exact hNotM₁ (hEq.symm ▸ hI₁)
  · intro hEq
    exact hNotI₂ (hEq.symm ▸ hC₂)
  · intro hEq
    exact hNotM₂ (hEq.symm ▸ hC₂)

/-- Section 4, p. 11 (`main.tex:595`): `{A, ¬A} ⊨_{ST}^i B` holds in strict-tolerant
intuitionistic logic. -/
theorem stIntuitionisticEntails_explosion (A B : Formula Atom) :
    stIntuitionisticEntails {A, neg A} B := by
  rw [stIntuitionisticEntails_iff_classicalEntails, classicalEntails_iff_boolEval]
  intro val hΓ
  have hA : Interpretation.boolEval val A := hΓ A (Set.mem_insert A {neg A})
  have hNegA : Interpretation.boolEval val (neg A) :=
    hΓ (neg A) (Set.mem_insert_of_mem A (Set.mem_singleton (neg A)))
  exact False.elim (hNegA hA)

/-- Section 4, p. 11 (`main.tex:595`): `{A, ¬A} ⊭_{ST}^m B` fails in strict-tolerant minimal
logic. -/
theorem not_stMinimalEntails_explosion (A B : Formula Atom) :
    ¬stMinimalEntails {A, neg A} B :=
  not_stMinimalEntails {A, neg A} B

/-- Section 4, p. 11 (`main.tex:600-616`): `(⇒ ⊥) ⊨_{STM}^m (⇒ B)` holds vacuously in minimal
strict-tolerant metaconsequence since `⊥` is false in every interpretation. -/
theorem metaMinimalEntails_falsum_elim (B : Formula Atom) :
    metaMinimalEntails [⟨∅, .falsum⟩] ⟨∅, B⟩ := by
  rw [metaMinimalEntails_iff]
  intro I _
  rw [Interpretation.satisfiesMetaST_iff]
  intro hPrem
  have hNotFalse : ¬I.IsFalse .falsum :=
    (I.satisfiesST_iff ⟨∅, .falsum⟩).mp (hPrem ⟨∅, .falsum⟩ List.mem_cons_self)
      (Interpretation.satisfiesSet_empty I)
  exact False.elim (hNotFalse (Interpretation.isFalse_falsum I))

/-- Section 4, p. 11 (`main.tex:600-616`): `(⇒ ⊥) ⊨_{STM}^i (⇒ B)` holds in intuitionistic
strict-tolerant metaconsequence. -/
theorem metaIntuitionisticEntails_falsum_elim (B : Formula Atom) :
    metaIntuitionisticEntails [⟨∅, .falsum⟩] ⟨∅, B⟩ :=
  metaIntuitionisticEntails_of_metaMinimalEntails (metaMinimalEntails_falsum_elim B)

/-- `(⇒ ⊥) ⊨_{STM}^c (⇒ B)` holds in classical strict-tolerant metaconsequence. -/
theorem metaClassicalEntails_falsum_elim (B : Formula Atom) :
    metaClassicalEntails [⟨∅, .falsum⟩] ⟨∅, B⟩ :=
  metaClassicalEntails_of_metaIntuitionisticEntails (metaIntuitionisticEntails_falsum_elim B)

end MetainferentialResults

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on `Atom = ℕ`: a genuinely non-classical
two-world intuitionistic Kripke interpretation, a nonempty premise set `Γ = {atom 0}`, and a
nontrivial conclusion `A = atom 0 ∨ atom 1` satisfying `classicalEntails`, generalized Glivenko,
and `stIntuitionisticEntails`. -/
theorem nonVacuity_witness_nat :
    ∃ (Γ : Set (Formula ℕ)) (A : Formula ℕ) (I : Interpretation ℕ),
      Γ.Nonempty ∧
      I.IsIntuitionistic ∧
      ¬I.IsClassical ∧
      I.SatisfiesSet Γ ∧
      classicalEntails Γ A ∧
      intuitionisticEntails Γ (neg (neg A)) ∧
      stIntuitionisticEntails Γ A := by
  let Γ : Set (Formula ℕ) := {.atom 0}
  let A : Formula ℕ := .or (.atom 0) (.atom 1)
  let I : Interpretation ℕ :=
    { World := Bool
      nonempty := ⟨false⟩
      rel w₁ w₂ := w₁ = false ∨ w₂ = true
      refl w := by cases w <;> simp
      trans {w₁ w₂ w₃} h₁₂ h₂₃ := by
        rcases h₁₂ with h₁ | h₂
        · exact Or.inl h₁
        · rcases h₂₃ with h₂' | h₃
          · exact absurd (h₂.symm.trans h₂') Bool.false_ne_true.symm
          · exact Or.inr h₃
      atomVal w n := n = 0 ∨ (n = 1 ∧ w = true)
      botVal _ := False }
  have hInt : I.IsIntuitionistic := by
    rw [Interpretation.isIntuitionistic_iff_atomic]
    refine ⟨fun n w₁ w₂ hR hn ↦ ?_, fun _ h ↦ h⟩
    rcases hn with rfl | ⟨rfl, hw₁⟩
    · exact Or.inl rfl
    · rcases hR with hFalse | hTrue
      · exact absurd (hw₁.symm.trans hFalse) Bool.false_ne_true.symm
      · exact Or.inr ⟨rfl, hTrue⟩
  have hNotClass : ¬I.IsClassical := by
    rw [Interpretation.isClassical_iff_atomic]
    rintro ⟨hConst, _⟩
    have hFalseAt0 : I.atomVal false 1 := (hConst 1 true false).mp (Or.inr ⟨rfl, rfl⟩)
    rcases hFalseAt0 with h10 | ⟨_, hft⟩
    · exact absurd h10 (by decide)
    · exact Bool.false_ne_true hft
  have hSatΓ : I.SatisfiesSet Γ := by
    rw [Interpretation.satisfiesSet_iff]
    intro B hB
    rw [Set.mem_singleton_iff.mp hB, Interpretation.isTrue_iff]
    intro _
    exact Or.inl rfl
  have hClass : classicalEntails Γ A := by
    rw [classicalEntails_iff_boolEval]
    intro val hΓ
    exact Or.inl (hΓ (.atom 0) (Set.mem_singleton (Proposition.atom 0)))
  exact ⟨Γ, A, I, ⟨.atom 0, Set.mem_singleton _⟩, hInt, hNotClass, hSatΓ,
    hClass, glivenko_generalized hClass,
    (stIntuitionisticEntails_iff_classicalEntails Γ A).mpr hClass⟩

end NonVacuityWitnesses

end Papers.arxiv_2509_10322
