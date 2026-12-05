module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18626.MeasureCategory
public import Mathlib.Topology.Baire.BaireMeasurable

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Topology.Baire.Lemmas

/-!
# Baire Property and Automatic Baire Property

This module formalizes Section 3 (`Baire property and Automatic Baire property`, `sec.baire`) of
Ludwig Staiger, *A note on Automatic Baire property* (`arXiv:2505.18626`).

## Main definitions

* `Papers.arxiv_2505_18626.HasBaireProperty`: Definition 2 (`def.Baire`), equivalent to
  Mathlib's `BaireMeasurableSet`.
* `Papers.arxiv_2505_18626.HasAutomaticBaireProperty` and `automaticBaireClass`: Definition 3
  (`def.ABaire`) and the class `A` of ω-languages having the Automatic Baire property.

## Main results

* `Papers.arxiv_2505_18626.hasBaireProperty_of_measurableSet`: Theorem 4 (`main.tex:226-228`),
  every Borel set of the Cantor space has the Baire property.
* `Papers.arxiv_2505_18626.isRegular_hasAutomaticBaireProperty`: Theorem 5 (`th.finkel`),
  every regular ω-language has the Automatic Baire property.
* `Papers.arxiv_2505_18626.automaticBaireBooleanAlgebra`: Lemma 6 (`l.Boole`), `A` is a Boolean
  algebra.
* `Papers.arxiv_2505_18626.measure_eq_zero_iff_isMeagre_of_symmDiff_subset`: Lemma 7 (`l.ABaire`),
  measure-category coincidence for sets with `F Δ E ⊆ F'` (`E` open, `F'` regular meagre).
* `Papers.arxiv_2505_18626.hasAutomaticBaireProperty_iff_exists_subset_isRegular_isMeagre`:
  Corollary 8 (`c.ABaire`), characterization of meagre sets in `A`.
* `Papers.arxiv_2505_18626.hasAutomaticBaireProperty_iff_no_isDisjunctive_of_finite`:
  Corollary 9 (`c.finite`), characterization of finite sets in `A`.
* `Papers.arxiv_2505_18626.not_hasAutomaticBaireProperty_of_ult_subset_regMeagreUnion`:
  Lemma 10 (`l.Ult`).
* `Papers.arxiv_2505_18626.not_closed_under_countable_iUnion_automaticBaireClass`:
  Corollary 11 (`c.Ult`), `A` is not closed under countable union.
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter MeasureTheory Set
open scoped Topology

variable {X : Type*}

/-! ### Baire property and Automatic Baire property (`def.Baire`, `def.ABaire`) -/

/-- **Definition 2 (`def.Baire`)**: A subset `F ⊆ X^ω` has the *Baire property* if there is an
open set `E ⊆ X^ω` such that their symmetric difference `F Δ E` is of first Baire category. -/
def HasBaireProperty (F : ωLanguage X) : Prop :=
  ∃ E : ωLanguage X, IsOpen E.toSet ∧ IsMeagre (symmDiff F.toSet E.toSet)

/-- `HasBaireProperty` is equivalent to Mathlib's `BaireMeasurableSet`. -/
theorem hasBaireProperty_iff_baireMeasurableSet {F : ωLanguage X} :
    HasBaireProperty F ↔ BaireMeasurableSet F.toSet := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  constructor
  · rintro ⟨E, hEopen, hmeagre⟩
    refine ⟨E.toSet, hEopen, ?_⟩
    rw [Filter.eventuallyEqSet_iff]
    have heq : { x | x ∈ F.toSet ↔ x ∈ E.toSet } = (symmDiff F.toSet E.toSet)ᶜ := by
      ext x
      simp [iff_iff_and_or_not_and_not]
    change { x | x ∈ F.toSet ↔ x ∈ E.toSet } ∈ residual (ωSequence X)
    rw [heq]
    exact hmeagre
  · rintro ⟨U, hUopen, hEq⟩
    refine ⟨ωLanguage.ofSet U, hUopen, ?_⟩
    rw [Filter.eventuallyEqSet_iff] at hEq
    have heq : { x | x ∈ F.toSet ↔ x ∈ U } = (symmDiff F.toSet U)ᶜ := by
      ext x
      simp [iff_iff_and_or_not_and_not]
    change { x | x ∈ F.toSet ↔ x ∈ U } ∈ residual (ωSequence X) at hEq
    rw [heq] at hEq
    exact hEq

/-- **Theorem 4 (`main.tex:226-228`)**: Every Borel set of the Cantor space has the Baire
property. -/
theorem hasBaireProperty_of_measurableSet (F : ωLanguage X) [MeasurableSpace (ωSequence X)]
    [BorelSpace (ωSequence X)] (hF : MeasurableSet F.toSet) :
    HasBaireProperty F :=
  hasBaireProperty_iff_baireMeasurableSet.mpr hF.baireMeasurableSet

/-- **Definition 3 (`def.ABaire`)**: A subset `F ⊆ X^ω` has the *Automatic Baire property* if
there exist a regular open ω-language `E` and a regular meagre ω-language `F'` such that
`F Δ E ⊆ F'`. -/
def HasAutomaticBaireProperty (F : ωLanguage X) : Prop :=
  ∃ E F' : ωLanguage X,
    E.IsRegular ∧ IsOpen E.toSet ∧ F'.IsRegular ∧ IsMeagre F'.toSet ∧
      symmDiff F.toSet E.toSet ⊆ F'.toSet

/-- Unfolding lemma for `HasAutomaticBaireProperty`. -/
theorem hasAutomaticBaireProperty_iff {F : ωLanguage X} :
    HasAutomaticBaireProperty F ↔
      ∃ E F' : ωLanguage X,
        E.IsRegular ∧ IsOpen E.toSet ∧ F'.IsRegular ∧ IsMeagre F'.toSet ∧
          symmDiff F.toSet E.toSet ⊆ F'.toSet :=
  Iff.rfl

/-- The family `A` of all ω-languages over `X` having the Automatic Baire property. -/
def automaticBaireClass (X : Type*) : Set (ωLanguage X) :=
  { F : ωLanguage X | HasAutomaticBaireProperty F }

/-- Every ω-language with the Automatic Baire property has the classical Baire property
(`main.tex:245-247`). -/
theorem HasAutomaticBaireProperty.hasBaireProperty {F : ωLanguage X}
    (hF : HasAutomaticBaireProperty F) : HasBaireProperty F := by
  obtain ⟨E, F', -, hEopen, -, hF'meagre, hsub⟩ := hF
  exact ⟨E, hEopen, hF'meagre.mono hsub⟩

/-! ### Theorem 5 (`th.finkel`): Every regular ω-language has the Automatic Baire property -/

/-- **Theorem 5 (`th.finkel`, Finkel 2020/2021)**: Every regular ω-language over a finite alphabet
(`|X| ≥ 2`) has the Automatic Baire property. -/
theorem isRegular_hasAutomaticBaireProperty [Finite X] [Nontrivial X]
    {F : ωLanguage X} (hF : F.IsRegular) : HasAutomaticBaireProperty F := by
  classical
  have : BaireSpace (ωSequence X) := baireSpace_omegaSequence
  let _ : MeasurableSpace (ωSequence X) := borel (ωSequence X)
  have : BorelSpace (ωSequence X) := ⟨rfl⟩
  obtain ⟨State, hfinState, na, hna⟩ := hF
  -- Construct a finite subset-DFA recognizing `W = { u | IsMeagre (wordCylinder u \ F) }`.
  let naFrom (S : Set State) : NA.Buchi State X :=
    { Tr := na.Tr, start := S, accept := na.accept }
  let da : DA.FinAcc (Set State) X := {
    tr S a := { t | ∃ s ∈ S, na.Tr s a t }
    start := na.start
    accept := { S | IsMeagre (ωAcceptor.language (naFrom S))ᶜ.toSet }
  }
  have hmtr : ∀ u : List X, da.mtr da.start u = { t | ∃ s ∈ na.start, na.MTr s u t } := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      ext t
      simp [da]
    | append_singleton u a ih =>
      rw [FLTS.mtr_concat_eq, ih]
      ext t
      simp only [da, mem_ofPred_eq]
      constructor
      · rintro ⟨r, ⟨s, hs, hmtr_su⟩, htr⟩
        exact ⟨s, hs, LTS.MTr.stepR _ hmtr_su htr⟩
      · rintro ⟨s, hs, hmtr_sua⟩
        obtain ⟨r, h1, h2⟩ := LTS.MTr.split hmtr_sua
        have hstep : na.Tr r a t := by
          cases h2 with
          | stepL htr hrest =>
            cases hrest
            exact htr
        exact ⟨r, ⟨s, hs, h1⟩, hstep⟩
  have hquot : ∀ (u : List X) (η : ωSequence X),
      η ∈ ωAcceptor.language (naFrom (da.mtr da.start u)) ↔ u ++ω η ∈ F := by
    intro u η
    rw [← hna]
    simp only [ωAcceptor.mem_language]
    constructor
    · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
      have hstart' : ss 0 ∈ { t | ∃ s ∈ na.start, na.MTr s u t } := by
        rwa [← hmtr u]
      obtain ⟨s, hs, hmtr_su⟩ := hstart'
      obtain ⟨xss, hxss_exec, hxss_start, -, hxss_drop⟩ :=
        LTS.OmegaExecution.append hmtr_su hexec rfl
      refine ⟨xss, ⟨by rwa [hxss_start], hxss_exec⟩, ?_⟩
      rw [← ωSequence.drop_frequently_iff_frequently u.length, hxss_drop]
      exact hacc
    · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
      refine ⟨ss.drop u.length, ⟨?_, ?_⟩, ?_⟩
      · rw [hmtr u]
        have hm := LTS.OmegaExecution.extract_mTr hexec (Nat.zero_le u.length)
        have hweq : (u ++ω η).extract 0 u.length = u := by
          rw [ωSequence.extract_eq_take]
          simpa using ωSequence.take_append_of_le_length u.length u η le_rfl
        rw [hweq] at hm
        exact ⟨ss 0, hstart, by simpa using hm⟩
      · intro n
        have hstep := hexec (u.length + n)
        have h1 : (u ++ω η) (u.length + n) = η n := ωSequence.get_append_right n u η
        simpa [naFrom, ωSequence.get_drop, h1, Nat.add_assoc] using hstep
      · exact (ωSequence.drop_frequently_iff_frequently u.length).mpr hacc
  let W : Language X := { u : List X | IsMeagre (wordCylinder u \ F.toSet) }
  have hW_eq : Acceptor.language da = W := by
    ext u
    change IsMeagre (ωAcceptor.language (naFrom (da.mtr da.start u)))ᶜ.toSet ↔
      IsMeagre (wordCylinder u \ F.toSet)
    have hemp : Topology.IsOpenEmbedding (fun η : ωSequence X ↦ u ++ω η) :=
      isOpenEmbedding_append u
    have himg : (fun η : ωSequence X ↦ u ++ω η) ''
        (ωAcceptor.language (naFrom (da.mtr da.start u)))ᶜ.toSet = wordCylinder u \ F.toSet := by
      ext ξ
      simp only [mem_image, ωLanguage.compl_def, ωLanguage.toSet_ofSet, mem_compl_iff,
        ← ωLanguage.mem_def, hquot u, Set.mem_sdiff, mem_wordCylinder_iff]
      constructor
      · rintro ⟨η, hnot, rfl⟩
        exact ⟨⟨η, rfl⟩, hnot⟩
      · rintro ⟨⟨η, rfl⟩, hnot⟩
        exact ⟨η, hnot, rfl⟩
    have hpre : (fun η : ωSequence X ↦ u ++ω η) ⁻¹' (wordCylinder u \ F.toSet) =
        (ωAcceptor.language (naFrom (da.mtr da.start u)))ᶜ.toSet := by
      rw [← himg, Set.preimage_image_eq _ hemp.injective]
    constructor
    · intro h
      rw [← himg]
      exact hemp.isInducing.isMeagre_image h
    · intro h
      rw [← hpre]
      exact h.preimage_of_isOpenMap hemp.continuous hemp.isOpenMap
  have hWreg : W.IsRegular := by
    rw [Language.IsRegular.iff_dfa]
    exact ⟨Set State, inferInstance, da, hW_eq⟩
  let E : ωLanguage X := W * (⊤ : ωLanguage X)
  have hEreg : E.IsRegular := ωLanguage.IsRegular.hmul hWreg ωLanguage.IsRegular.top
  have hEopen : IsOpen E.toSet := isOpen_iff_exists_language_hmul_top.mpr ⟨W, rfl⟩
  let F' : ωLanguage X := (F ⊓ Eᶜ) ⊔ (E ⊓ Fᶜ)
  have hF'eq : F'.toSet = symmDiff F.toSet E.toSet := by
    ext ξ
    simp [F', ωLanguage.sup_def, ωLanguage.inf_def, ωLanguage.compl_def, Set.mem_symmDiff]
  have hF'reg : F'.IsRegular :=
    ωLanguage.IsRegular.sup
      (ωLanguage.IsRegular.inf ⟨State, hfinState, na, hna⟩ (isRegular_compl hEreg))
      (ωLanguage.IsRegular.inf hEreg (isRegular_compl ⟨State, hfinState, na, hna⟩))
  have hE_diff_F_meagre : IsMeagre (E.toSet \ F.toSet) := by
    have heq : E.toSet \ F.toSet = ⋃ u ∈ W, (wordCylinder u \ F.toSet) := by
      ext ξ
      simp only [E, Set.mem_sdiff, ← ωLanguage.mem_def, ωLanguage.mem_hmul, ωLanguage.mem_top,
        true_and, mem_iUnion, mem_wordCylinder_iff]
      constructor
      · rintro ⟨⟨u, hu, η, rfl⟩, hnot⟩
        exact ⟨u, hu, ⟨η, rfl⟩, hnot⟩
      · rintro ⟨u, hu, ⟨η, rfl⟩, hnot⟩
        exact ⟨⟨u, hu, η, rfl⟩, hnot⟩
    rw [heq]
    exact isMeagre_biUnion (Set.to_countable W) (fun u hu ↦ hu)
  have hF'meagre : IsMeagre F'.toSet := by
    by_contra hnot
    have hdisj_ex : ∃ ζ ∈ F', IsDisjunctive ζ := by
      by_contra hnone
      push Not at hnone
      exact hnot (((measure_category_regular_tfae hF'reg).out 1 2).mp hnone)
    obtain ⟨v, hdiff_meagre, _⟩ :=
      exists_wordCylinder_diff_isMeagre_and_measure_zero hF'reg hdisj_ex
    by_cases hhit : (wordCylinder v ∩ E.toSet).Nonempty
    · obtain ⟨ξ, hξv, hξE⟩ := hhit
      have hopen_inter : IsOpen (wordCylinder v ∩ E.toSet) :=
        (isOpen_wordCylinder v).inter hEopen
      obtain ⟨ys, n, hξc, hysub⟩ :=
        ωSequence.nhds_cylinders (s := wordCylinder v ∩ E.toSet) ⟨hξv, hξE⟩ hopen_inter
      let v' : List X := ys.take n
      have hv'sub : wordCylinder v' ⊆ wordCylinder v ∩ E.toSet := by
        intro ζ hζ
        apply hysub
        rw [ωSequence.cylinder_eq_prepend_range]
        exact mem_wordCylinder_iff.mp hζ
      have hv'meagre_inter : IsMeagre (wordCylinder v' ∩ F'.toSet) := by
        refine hE_diff_F_meagre.mono ?_
        intro ζ ⟨hζv', hζF'⟩
        have hζE : ζ ∈ E.toSet := (hv'sub hζv').2
        rw [hF'eq, Set.mem_symmDiff] at hζF'
        rcases hζF' with ⟨_, hnotE⟩ | ⟨_, hnotF⟩
        · exact (hnotE hζE).elim
        · exact ⟨hζE, hnotF⟩
      have hv'meagre_diff : IsMeagre (wordCylinder v' \ F'.toSet) :=
        hdiff_meagre.mono (Set.sdiff_subset_sdiff_left (fun ζ hζ ↦ (hv'sub hζ).1))
      have hv'sub_union : wordCylinder v' ⊆
          (wordCylinder v' ∩ F'.toSet) ∪ (wordCylinder v' \ F'.toSet) := by
        intro ζ hζ
        by_cases hζF' : ζ ∈ F'.toSet
        · exact Or.inl ⟨hζ, hζF'⟩
        · exact Or.inr ⟨hζ, hζF'⟩
      exact not_isMeagre_of_isOpen (isOpen_wordCylinder v') (wordCylinder_nonempty v')
        ((hv'meagre_inter.union hv'meagre_diff).mono hv'sub_union)
    · rw [Set.not_nonempty_iff_eq_empty] at hhit
      have hv_in_W : v ∈ W := by
        refine hdiff_meagre.mono ?_
        intro ζ ⟨hζv, hζnotF⟩
        refine ⟨hζv, fun hζF' ↦ ?_⟩
        rw [hF'eq, Set.mem_symmDiff] at hζF'
        rcases hζF' with ⟨hζF, _⟩ | ⟨hζE, _⟩
        · exact hζnotF hζF
        · have : ζ ∈ wordCylinder v ∩ E.toSet := ⟨hζv, hζE⟩
          rw [hhit] at this
          exact this
      obtain ⟨ζ, hζv⟩ := wordCylinder_nonempty (X := X) v
      have hζE : ζ ∈ E.toSet := by
        obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hζv
        exact ωLanguage.mem_hmul.mpr ⟨v, hv_in_W, η, ωLanguage.mem_top _, rfl⟩
      have : ζ ∈ wordCylinder v ∩ E.toSet := ⟨hζv, hζE⟩
      rw [hhit] at this
      exact this
  exact ⟨E, F', hEreg, hEopen, hF'reg, hF'meagre, hF'eq.symm.subset⟩

/-! ### Lemma 6 (`l.Boole`): `A` is a Boolean algebra -/

/-- The empty ω-language has the Automatic Baire property. -/
theorem hasAutomaticBaireProperty_bot : HasAutomaticBaireProperty (⊥ : ωLanguage X) :=
  ⟨⊥, ⊥, ωLanguage.IsRegular.bot, isOpen_empty, ωLanguage.IsRegular.bot, IsMeagre.empty, by simp⟩

/-- The full ω-language `X^ω` has the Automatic Baire property. -/
theorem hasAutomaticBaireProperty_top : HasAutomaticBaireProperty (⊤ : ωLanguage X) :=
  ⟨⊤, ⊥, ωLanguage.IsRegular.top, isOpen_univ, ωLanguage.IsRegular.bot, IsMeagre.empty, by simp⟩

/-- The union of two ω-languages with the Automatic Baire property has the Automatic Baire
property (`l.Boole`). -/
theorem HasAutomaticBaireProperty.sup {F₁ F₂ : ωLanguage X}
    (h₁ : HasAutomaticBaireProperty F₁) (h₂ : HasAutomaticBaireProperty F₂) :
    HasAutomaticBaireProperty (F₁ ⊔ F₂) := by
  obtain ⟨E₁, F₁', hE₁reg, hE₁open, hF₁'reg, hF₁'meagre, hsub₁⟩ := h₁
  obtain ⟨E₂, F₂', hE₂reg, hE₂open, hF₂'reg, hF₂'meagre, hsub₂⟩ := h₂
  refine ⟨E₁ ⊔ E₂, F₁' ⊔ F₂', ωLanguage.IsRegular.sup hE₁reg hE₂reg,
    hE₁open.union hE₂open, ωLanguage.IsRegular.sup hF₁'reg hF₂'reg,
    hF₁'meagre.union hF₂'meagre, ?_⟩
  intro ξ hξ
  rw [ωLanguage.sup_def, ωLanguage.toSet_ofSet] at hξ ⊢
  rw [Set.mem_symmDiff] at hξ
  rcases hξ with ⟨hF₁₂, hnotE₁₂⟩ | ⟨hE₁₂, hnotF₁₂⟩
  · rcases hF₁₂ with hF₁ | hF₂
    · exact Or.inl (hsub₁ (Or.inl ⟨hF₁, fun h ↦ hnotE₁₂ (Or.inl h)⟩))
    · exact Or.inr (hsub₂ (Or.inl ⟨hF₂, fun h ↦ hnotE₁₂ (Or.inr h)⟩))
  · rcases hE₁₂ with hE₁ | hE₂
    · exact Or.inl (hsub₁ (Or.inr ⟨hE₁, fun h ↦ hnotF₁₂ (Or.inl h)⟩))
    · exact Or.inr (hsub₂ (Or.inr ⟨hE₂, fun h ↦ hnotF₁₂ (Or.inr h)⟩))

/-- The complement of an ω-language with the Automatic Baire property over a finite alphabet has
the Automatic Baire property (`l.Boole`). -/
theorem HasAutomaticBaireProperty.compl [Finite X] {F : ωLanguage X}
    (hF : HasAutomaticBaireProperty F) : HasAutomaticBaireProperty Fᶜ := by
  obtain ⟨E, F', hEreg, hEopen, hF'reg, hF'meagre, hsub⟩ := hF
  let E₁ : ωLanguage X := (E.closure)ᶜ
  let B : ωLanguage X := E.closure ⊓ Eᶜ
  have hE₁reg : E₁.IsRegular := isRegular_compl (isRegular_closure hEreg)
  have hE₁open : IsOpen E₁.toSet := isClosed_closure.isOpen_compl
  have hBreg : B.IsRegular := isRegular_closure_diff_of_isOpen hEreg
  have hBmeagre : IsMeagre B.toSet := (isNowhereDense_closure_diff_of_isOpen hEopen).isMeagre
  refine ⟨E₁, F' ⊔ B, hE₁reg, hE₁open, ωLanguage.IsRegular.sup hF'reg hBreg,
    hF'meagre.union hBmeagre, ?_⟩
  intro ξ hξ
  rw [Set.mem_symmDiff] at hξ
  rcases hξ with ⟨hnotF, hnotE₁⟩ | ⟨hE₁, hnotnotF⟩
  · have hcl : ξ ∈ E.closure.toSet := by
      by_contra hnc
      exact hnotE₁ hnc
    by_cases hξE : ξ ∈ E.toSet
    · exact Or.inl (hsub (Or.inr ⟨hξE, hnotF⟩))
    · exact Or.inr ⟨hcl, hξE⟩
  · have hξF : ξ ∈ F.toSet := by
      by_contra hnotF
      exact hnotnotF hnotF
    have hnotE : ξ ∉ E.toSet := fun hξE ↦ hE₁ (subset_closure hξE)
    exact Or.inl (hsub (Or.inl ⟨hξF, hnotE⟩))

/-- The intersection of two ω-languages with the Automatic Baire property over a finite alphabet
has the Automatic Baire property (`l.Boole`). -/
theorem HasAutomaticBaireProperty.inf [Finite X] {F₁ F₂ : ωLanguage X}
    (h₁ : HasAutomaticBaireProperty F₁) (h₂ : HasAutomaticBaireProperty F₂) :
    HasAutomaticBaireProperty (F₁ ⊓ F₂) := by
  have heq : F₁ ⊓ F₂ = (F₁ᶜ ⊔ F₂ᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
  rw [heq]
  exact (h₁.compl.sup h₂.compl).compl

/-- **Lemma 6 (`l.Boole`)**: The family `A` of ω-languages with the Automatic Baire property forms
a Boolean algebra. -/
@[instance_reducible]
noncomputable def automaticBaireBooleanAlgebra (X : Type*) [Finite X] :
    BooleanAlgebra { F : ωLanguage X // HasAutomaticBaireProperty F } where
  sup F G := ⟨F.1 ⊔ G.1, F.2.sup G.2⟩
  le F G := F.1 ≤ G.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf F G := ⟨F.1 ⊓ G.1, F.2.inf G.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  le_sup_inf F G H := le_sup_inf (x := F.1) (y := G.1) (z := H.1)
  top := ⟨⊤, hasAutomaticBaireProperty_top⟩
  le_top _ := le_top
  bot := ⟨⊥, hasAutomaticBaireProperty_bot⟩
  bot_le _ := bot_le
  compl F := ⟨F.1ᶜ, F.2.compl⟩
  sdiff F G := ⟨F.1 ⊓ G.1ᶜ, F.2.inf G.2.compl⟩
  sdiff_eq _ _ := Subtype.ext sdiff_eq
  himp F G := ⟨G.1 ⊔ F.1ᶜ, G.2.sup F.2.compl⟩
  inf_compl_le_bot F := (inf_compl_eq_bot (a := F.1)).le
  top_le_sup_compl F := (sup_compl_eq_top (x := F.1)).ge
  himp_eq F G := Subtype.ext rfl

/-! ### Lemma 7 (`l.ABaire`), Corollaries 8–9 (`c.ABaire`, `c.finite`), Lemma 10 (`l.Ult`),
and Corollary 11 (`c.Ult`) -/

/-- **Lemma 7 (`l.ABaire`)** (and Remark `main.tex:281-284`, without requiring `E` regular):
If `F Δ E ⊆ F'` with `E` open and `F'` regular and meagre, then for every finite full-support
balanced measure `μ`, `μ(F) = 0 ↔ IsMeagre F`. -/
theorem measure_eq_zero_iff_isMeagre_of_symmDiff_subset [Finite X] [Nontrivial X]
    {F E F' : ωLanguage X} (hEopen : IsOpen E.toSet)
    (hF'reg : F'.IsRegular) (hF'meagre : IsMeagre F'.toSet)
    (hsub : symmDiff F.toSet E.toSet ⊆ F'.toSet)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} [IsFiniteMeasure μ]
    (hsupp : μ.support = Set.univ) (hbal : IsBalancedMeasure μ) :
    μ F.toSet = 0 ↔ IsMeagre F.toSet := by
  have hF'all := ((measure_category_regular_tfae hF'reg).out 2 3).mp hF'meagre
  have hF'zero : μ F'.toSet = 0 := hF'all μ ‹_› hsupp hbal
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_support_eq_univ X hsupp
  constructor
  · intro hFzero
    have hEsub : E.toSet ⊆ F.toSet ∪ F'.toSet := by
      intro ξ hξE
      by_cases hξF : ξ ∈ F.toSet
      · exact Or.inl hξF
      · exact Or.inr (hsub (Or.inr ⟨hξE, hξF⟩))
    have hEzero : μ E.toSet = 0 := by
      have hle : μ E.toSet ≤ μ F.toSet + μ F'.toSet :=
        le_trans (measure_mono hEsub) (measure_union_le _ _)
      rw [hFzero, hF'zero, add_zero] at hle
      exact le_antisymm hle zero_le
    have hEempty : E.toSet = ∅ := hEopen.eq_empty_of_measure_zero hEzero
    have hFsub : F.toSet ⊆ F'.toSet := by
      intro ξ hξF
      exact hsub (Or.inl ⟨hξF, by rw [hEempty]; exact Set.notMem_empty ξ⟩)
    exact hF'meagre.mono hFsub
  · intro hFmeagre
    have hEbot : E = ⊥ :=
      eq_empty_of_isMeagre_symmDiff_isOpen hFmeagre hEopen (hF'meagre.mono hsub)
    have hFsub : F.toSet ⊆ F'.toSet := by
      intro ξ hξF
      exact hsub (Or.inl ⟨hξF, by rw [hEbot]; exact Set.notMem_empty ξ⟩)
    exact measure_mono_null hFsub hF'zero

/-- Immediate specialization of Lemma 7 (`l.ABaire`) to any `F ∈ A`. -/
theorem HasAutomaticBaireProperty.measure_eq_zero_iff_isMeagre [Finite X] [Nontrivial X]
    {F : ωLanguage X} (hF : HasAutomaticBaireProperty F)
    [MeasurableSpace (ωSequence X)] [BorelSpace (ωSequence X)]
    {μ : Measure (ωSequence X)} [IsFiniteMeasure μ]
    (hsupp : μ.support = Set.univ) (hbal : IsBalancedMeasure μ) :
    μ F.toSet = 0 ↔ IsMeagre F.toSet := by
  obtain ⟨E, F', -, hEopen, hF'reg, hF'meagre, hsub⟩ := hF
  exact measure_eq_zero_iff_isMeagre_of_symmDiff_subset hEopen hF'reg hF'meagre hsub hsupp hbal

/-- **Corollary 8 (`c.ABaire`)**: A meagre ω-language `F ⊆ X^ω` has the Automatic Baire property
iff `F ⊆ F'` for some regular meagre ω-language `F'`. -/
theorem hasAutomaticBaireProperty_iff_exists_subset_isRegular_isMeagre [Finite X]
    {F : ωLanguage X} (hFmeagre : IsMeagre F.toSet) :
    HasAutomaticBaireProperty F ↔
      ∃ F' : ωLanguage X, F'.IsRegular ∧ IsMeagre F'.toSet ∧ F ≤ F' := by
  constructor
  · rintro ⟨E, F', -, hEopen, hF'reg, hF'meagre, hsub⟩
    have hEbot : E = ⊥ :=
      eq_empty_of_isMeagre_symmDiff_isOpen hFmeagre hEopen (hF'meagre.mono hsub)
    refine ⟨F', hF'reg, hF'meagre, fun ξ hξF ↦ ?_⟩
    exact hsub (Or.inl ⟨hξF, by rw [hEbot]; exact Set.notMem_empty ξ⟩)
  · rintro ⟨F', hF'reg, hF'meagre, hle⟩
    refine ⟨⊥, F', ωLanguage.IsRegular.bot, isOpen_empty, hF'reg, hF'meagre, ?_⟩
    intro ξ hξ
    rcases hξ with ⟨hξF, _⟩ | ⟨hbot, _⟩
    · exact hle hξF
    · exact False.elim hbot

/-- **Corollary 9 (`c.finite`)**: A finite ω-language `F ⊆ X^ω` has the Automatic Baire property
iff `F` does not contain a disjunctive ω-word. -/
theorem hasAutomaticBaireProperty_iff_no_isDisjunctive_of_finite [Finite X] [Nontrivial X]
    {F : ωLanguage X} (hFfin : F.toSet.Finite) :
    HasAutomaticBaireProperty F ↔ ∀ ζ ∈ F, ¬ IsDisjunctive ζ := by
  let _ : MeasurableSpace (ωSequence X) := borel (ωSequence X)
  have : BorelSpace (ωSequence X) := ⟨rfl⟩
  have hFmeagre : IsMeagre F.toSet := isMeagre_of_countable hFfin.countable
  rw [hasAutomaticBaireProperty_iff_exists_subset_isRegular_isMeagre hFmeagre]
  constructor
  · rintro ⟨F', hF'reg, hF'meagre, hle⟩ ζ hζF
    have hnodisj := ((measure_category_regular_tfae hF'reg).out 2 1).mp hF'meagre
    exact hnodisj ζ (hle hζF)
  · intro hnodisj
    classical
    have hex : ∀ ξ : F.toSet, ∃ w : List X, ξ.1 ∉ infixLang w := by
      intro ξ
      have hnd := hnodisj ξ.1 ξ.2
      rw [isDisjunctive_iff] at hnd
      push Not at hnd
      exact hnd
    choose wOf hwOf using hex
    have : Finite F.toSet := hFfin.to_subtype
    let F' : ωLanguage X := ⨆ ξ ∈ (Set.univ : Set F.toSet), (infixLang (wOf ξ))ᶜ
    have hF'reg : F'.IsRegular :=
      ωLanguage.IsRegular.iSup (fun ξ _ ↦ isRegular_compl (isRegular_infixLang (wOf ξ)))
    have hF'nd : IsNowhereDense F'.toSet := by
      have heq : F'.toSet = ⋃ ξ : F.toSet, (infixLang (wOf ξ))ᶜ.toSet := by
        ext ζ
        simp [F', ← ωLanguage.mem_def]
      rw [heq]
      exact IsNowhereDense.iUnion (fun ξ ↦ isNowhereDense_compl_infixLang (wOf ξ))
    refine ⟨F', hF'reg, hF'nd.isMeagre, fun ξ hξF ↦ ?_⟩
    change ξ ∈ ⨆ ξ' ∈ (Set.univ : Set F.toSet), (infixLang (wOf ξ'))ᶜ
    rw [ωLanguage.mem_iSup]
    refine ⟨⟨ξ, hξF⟩, ?_⟩
    rw [ωLanguage.mem_iSup]
    exact ⟨Set.mem_univ _, hwOf ⟨ξ, hξF⟩⟩

/-- Every finite alphabet with `|X| ≥ 2` admits a disjunctive ω-word. -/
theorem exists_isDisjunctive [Finite X] [Nontrivial X] :
    ∃ ζ : ωSequence X, IsDisjunctive ζ := by
  have : BaireSpace (ωSequence X) := baireSpace_omegaSequence
  have hne : (Set.univ : Set (ωSequence X)).Nonempty := by
    obtain ⟨ξ, _⟩ := wordCylinder_nonempty (X := X) []
    exact ⟨ξ, Set.mem_univ ξ⟩
  have hnot_univ : ¬ (Set.univ : Set (ωSequence X)) ⊆ (regMeagreUnion X).toSet := fun hsub ↦
    not_isMeagre_of_isOpen isOpen_univ hne (isMeagre_regMeagreUnion.mono hsub)
  rw [Set.not_subset] at hnot_univ
  obtain ⟨ζ, -, hζnot⟩ := hnot_univ
  exact ⟨ζ, by
    by_contra hnd
    exact hζnot (mem_regMeagreUnion_iff_not_isDisjunctive.mpr hnd)⟩

/-- Not all finite subsets of Cantor space have the Automatic Baire property (abstract,
`main.tex:43-44`). -/
theorem exists_finite_not_hasAutomaticBaireProperty [Finite X] [Nontrivial X] :
    ∃ F : ωLanguage X, F.toSet.Finite ∧ ¬ HasAutomaticBaireProperty F := by
  obtain ⟨ζ, hζdisj⟩ := exists_isDisjunctive (X := X)
  refine ⟨ωLanguage.ofSet {ζ}, Set.finite_singleton ζ, fun hAB ↦ ?_⟩
  have hnodisj :=
    (hasAutomaticBaireProperty_iff_no_isDisjunctive_of_finite (Set.finite_singleton ζ)).mp hAB
  exact hnodisj ζ rfl hζdisj

/-- **Lemma 10 (`l.Ult`)**: If `Ult ⊆ F ⊆ R_0`, then `F` does not have the Automatic Baire
property. -/
theorem not_hasAutomaticBaireProperty_of_ult_subset_regMeagreUnion [Finite X] [Nontrivial X]
    {F : ωLanguage X} (hult : ultimatelyPeriodic X ≤ F) (hR0 : F ≤ regMeagreUnion X) :
    ¬ HasAutomaticBaireProperty F := by
  have : BaireSpace (ωSequence X) := baireSpace_omegaSequence
  have hFmeagre : IsMeagre F.toSet := isMeagre_regMeagreUnion.mono hR0
  rw [hasAutomaticBaireProperty_iff_exists_subset_isRegular_isMeagre hFmeagre]
  rintro ⟨F', hF'reg, hF'meagre, hFle⟩
  have hcompl_empty : (F'ᶜ).toSet = ∅ := by
    by_contra hne
    have hnonempty : (F'ᶜ).toSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨ξ, hξcompl, hξult⟩ :=
      exists_isUltimatelyPeriodic_of_isRegular_nonempty (isRegular_compl hF'reg) hnonempty
    exact hξcompl (hFle (hult (mem_ultimatelyPeriodic_iff.mpr hξult)))
  have hF'top : F'.toSet = Set.univ := by
    rw [ωLanguage.compl_def, ωLanguage.toSet_ofSet, Set.compl_empty_iff] at hcompl_empty
    exact hcompl_empty
  rw [hF'top] at hF'meagre
  have hne : (Set.univ : Set (ωSequence X)).Nonempty := by
    obtain ⟨ξ, _⟩ := wordCylinder_nonempty (X := X) []
    exact ⟨ξ, Set.mem_univ ξ⟩
  exact not_isMeagre_of_isOpen isOpen_univ hne hF'meagre

/-- **Corollary 11 (`c.Ult`)**: The family `A` of ω-languages with the Automatic Baire property is
not closed under countable union. -/
theorem not_closed_under_countable_iUnion_automaticBaireClass [Finite X] [Nontrivial X] :
    ∃ f : ℕ → ωLanguage X,
      (∀ n, f n ∈ automaticBaireClass X) ∧ (⨆ n, f n) ∉ automaticBaireClass X := by
  obtain ⟨e, he_surj⟩ := exists_surjective_nat (List X)
  refine ⟨fun n ↦ (infixLang (e n))ᶜ, fun n ↦ ?_, ?_⟩
  · exact isRegular_hasAutomaticBaireProperty (isRegular_compl (isRegular_infixLang (e n)))
  · have hsup_eq : (⨆ n : ℕ, (infixLang (e n))ᶜ) = regMeagreUnion X := by
      rw [regMeagreUnion_eq_iUnion_compl_infix]
      apply ωLanguage.mem_ext
      intro ξ
      simp only [ωLanguage.mem_iSup]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨e n, hn⟩
      · rintro ⟨w, hw⟩
        obtain ⟨n, rfl⟩ := he_surj w
        exact ⟨n, hw⟩
    rw [hsup_eq]
    exact not_hasAutomaticBaireProperty_of_ult_subset_regMeagreUnion
      ultimatelyPeriodic_le_regMeagreUnion le_rfl

end Papers.arxiv_2505_18626
