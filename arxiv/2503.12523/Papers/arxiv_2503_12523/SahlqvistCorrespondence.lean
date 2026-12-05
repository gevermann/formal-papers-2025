module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12523.LocalCorrespondent

/-!
# Main Sahlqvist--Van Benthem Correspondence Theorems (Section 4.2--4.4)

This module connects the terminating canonical reduction algorithm (`ReductionDecidability`),
the guarded second-order translation (`GuardedSecondOrder`), and minimal Galois-closed
instantiations (`LocalCorrespondent`) to construct effectively computable first-order frame
correspondents for every soundly Sahlqvist DfML sequent.

## Main declarations

- `Papers.arxiv_2503_12523.InequalitySystem.findCanonicalSys`,
  `Papers.arxiv_2503_12523.InequalitySystem.findCanonical`: computable canonical Sahlqvist
  reduction search returning a concrete canonical system and `SoundReduces` witness whenever
  `S.IsSoundSahlqvist`.
- `Papers.arxiv_2503_12523.DfMLSequent.findCanonicalRaw`,
  `Papers.arxiv_2503_12523.DfMLSequent.correspondent`,
  `Papers.arxiv_2503_12523.DfMLSequent.firstOrderCorrespondent`: computable first-order
  correspondent extractors for DfML sequents.
- `Papers.arxiv_2503_12523.sahlqvist_correspondence_full`,
  `Papers.arxiv_2503_12523.sahlqvist_correspondence_negation`,
  `Papers.arxiv_2503_12523.sahlqvist_correspondence_boxDia`,
  `Papers.arxiv_2503_12523.sahlqvist_correspondence_botTopFree`:
  Theorems `\label{Sahlqvist thm}`, and
  `\label{Sahlqvist thm with implication}`, plus the `(F0)`-free specialization for `⊥`/`⊤`-free
  sequents.

## Source correspondence

- `main.tex`: Theorem `\label{Sahlqvist thm}` (Section 4.2),
  Theorem `\label{Sahlqvist thm with negation}` (Section 4.3), and Theorem
  `\label{Sahlqvist thm with implication}` (Section 4.4).

## Formalization Notes

None in the computable reduction and correspondence theorems of this module (all reduction steps
used are restricted to `SoundReductionStep` `(R1)`--`(R7)`). See `ErrataCounterexamples.lean`
and `README.md#formalization-notes` for `(F0)` omission in Table 2 and the unsound paper rules
`(R5.6a)`, `(R5.9)`,
`(R8)`, and `(R9)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section ComputableCorrespondentExtraction

private lemma findSome?_attach {α β : Type*} (l : List α) (f : α → Option β) :
    l.attach.findSome? (fun x ↦ f x.1) = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.findSome?_cons]
    cases f a with
    | none =>
      simpa only [List.findSome?_map, Function.comp_def] using ih
    | some b => rfl

private lemma findSome?_eq_some {α β : Type*} (l : List α) (f : α → Option β) {b : β}
    (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | some b' =>
      rw [hfa] at h
      obtain rfl := Option.some.inj h
      exact ⟨a, List.mem_cons_self, hfa⟩
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private lemma findSome?_isSome_iff {α β : Type*} (l : List α) (f : α → Option β) :
    (l.findSome? f).isSome = true ↔ ∃ a ∈ l, (f a).isSome = true := by
  induction l with
  | nil => simp [List.findSome?]
  | cons a t ih =>
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some b => simp [hfa]
    | none =>
      simp only [ih, List.mem_cons, exists_eq_or_imp, hfa, Option.isSome_none,
        Bool.false_eq_true, false_or]

private lemma invImage_measure_wf_corr (s : FrameSort) :
    WellFounded (InvImage MeasureLT (@InequalitySystem.measure s)) :=
  InvImage.wf InequalitySystem.measure measureLT_wf

/-- Computably search for a canonical Sahlqvist reduction target of `S` along `canonNext`. -/
def InequalitySystem.findCanonicalSys {s : FrameSort} (S : InequalitySystem s) :
    Option (InequalitySystem s) :=
  WellFounded.fix (InvImage.wf InequalitySystem.measure measureLT_wf) (fun S rec ↦
    if S.IsCanonicalSahlqvist then some S
    else S.canonNext.attach.findSome? fun x ↦
      rec x.1 (SoundReductionStep.measure_lt (InequalitySystem.canonNext_sound x.2))) S

lemma InequalitySystem.findCanonicalSys_eq {s : FrameSort} (S : InequalitySystem s) :
    S.findCanonicalSys =
      if S.IsCanonicalSahlqvist then some S
      else S.canonNext.findSome? InequalitySystem.findCanonicalSys := by
  dsimp only [InequalitySystem.findCanonicalSys]
  rw [WellFounded.fix_eq]
  split_ifs
  · rfl
  · exact findSome?_attach S.canonNext _

/-- Soundness of `findCanonicalSys`: every returned system `S'` is in canonical Sahlqvist form
and reached from `S` via `SoundReduces`. -/
theorem InequalitySystem.findCanonicalSys_sound {s : FrameSort} (S : InequalitySystem s)
    {S' : InequalitySystem s} (h : S.findCanonicalSys = some S') :
    S'.IsCanonicalSahlqvist ∧ SoundReduces S S' := by
  induction S using (invImage_measure_wf_corr s).induction generalizing S' with
  | h S ih =>
    rw [S.findCanonicalSys_eq] at h
    split_ifs at h with hc
    · obtain rfl := Option.some.inj h
      exact ⟨hc, .refl⟩
    · obtain ⟨T, hmem, hfind⟩ := findSome?_eq_some S.canonNext _ h
      have hstep := InequalitySystem.canonNext_sound hmem
      obtain ⟨hT, hred⟩ := ih T hstep.measure_lt hfind
      exact ⟨hT, .head hstep hred⟩

/-- Completeness of `findCanonicalSys`: `S.findCanonicalSys.isSome = true ↔ S.IsSoundSahlqvist`. -/
theorem InequalitySystem.findCanonicalSys_isSome_iff {s : FrameSort} (S : InequalitySystem s) :
    S.findCanonicalSys.isSome = true ↔ S.IsSoundSahlqvist := by
  induction S using (invImage_measure_wf_corr s).induction with
  | h S ih =>
    constructor
    · intro hsome
      obtain ⟨S', hEq⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hcan, hred⟩ := S.findCanonicalSys_sound hEq
      exact ⟨S', hcan, hred⟩
    · rintro ⟨T, hT, hred⟩
      rw [S.findCanonicalSys_eq]
      split_ifs with hc
      · rfl
      · rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨S₂, hstep, hred₂⟩
        · exact absurd hT hc
        · obtain ⟨S₁', hmem, f, rfl⟩ := hstep.exists_mem_canonNext
          let g : FrameSort → ℕ ≃ ℕ := fun r ↦ (f r).symm
          have hred' : SoundReduces S₁' (T.renameVars g) := by
            have hr := SoundReduces.renameVars g hred₂
            rwa [S₁'.renameVars_symm_self f] at hr
          have hT' : (T.renameVars g).IsCanonicalSahlqvist :=
            (T.isCanonicalSahlqvist_renameVars g).mpr hT
          have hstep' := InequalitySystem.canonNext_sound hmem
          have hsome' := (ih S₁' hstep'.measure_lt).mpr ⟨T.renameVars g, hT', hred'⟩
          rw [findSome?_isSome_iff]
          exact ⟨S₁', hmem, hsome'⟩

/-- Wrapped canonical reduction witness pairing `findCanonicalSys` with its correctness proof. -/
def InequalitySystem.findCanonical {s : FrameSort} (S : InequalitySystem s) :
    Option {S' : InequalitySystem s // S'.IsCanonicalSahlqvist ∧ SoundReduces S S'} :=
  match h : S.findCanonicalSys with
  | none => none
  | some S' => some ⟨S', S.findCanonicalSys_sound h⟩

lemma InequalitySystem.findCanonical_isSome_iff {s : FrameSort} (S : InequalitySystem s) :
    S.findCanonical.isSome = true ↔ S.IsSoundSahlqvist := by
  dsimp only [InequalitySystem.findCanonical]
  rw [← S.findCanonicalSys_isSome_iff]
  split <;> simp_all

/-- Outcome of reducing either a 1-translation or a ∂-co-translation of a DfML sequent to
canonical Sahlqvist form. -/
inductive DfMLSequent.CanonicalBranch : Type
  | one (α η : SortedFormula .one) (S' : InequalitySystem .one)
  | dual (β δ : SortedFormula .dual) (S' : InequalitySystem .dual)
  deriving DecidableEq, Repr

namespace DfMLSequent

/-- Frame sort (`1` or `∂`) of the reduced canonical system. -/
def CanonicalBranch.sort : CanonicalBranch → FrameSort
  | .one _ _ _ => .one
  | .dual _ _ _ => .dual

/-- Reduced canonical inequality system carried by a `CanonicalBranch`. -/
def CanonicalBranch.system : (b : CanonicalBranch) → InequalitySystem b.sort
  | .one _ _ S' => S'
  | .dual _ _ S' => S'

/-- Well-formedness and reduction soundness invariant of `b : CanonicalBranch` wrt `seq`. -/
def CanonicalBranch.IsValidBranch (seq : DfMLSequent) : CanonicalBranch → Prop
  | .one α η S' =>
    α ∈ seq.ant.allTranslations ∧ η ∈ seq.cons.allTranslations ∧
      S'.IsCanonicalSahlqvist ∧ SoundReduces (InequalitySystem.ofSequent ⟨α, η⟩) S'
  | .dual β δ S' =>
    β ∈ seq.cons.allCotranslations ∧ δ ∈ seq.ant.allCotranslations ∧
      S'.IsCanonicalSahlqvist ∧ SoundReduces (InequalitySystem.ofSequent ⟨β, δ⟩) S'

/-- Left-biased option choice (`x <|> y`). -/
def optElse {α : Type*} : Option α → Option α → Option α
  | some b, _ => some b
  | none, y => y

private lemma optElse_isSome {α : Type*} (x y : Option α) :
    (optElse x y).isSome = true ↔ x.isSome = true ∨ y.isSome = true := by
  cases x <;> simp [optElse]

/-- Computably search across all translations and co-translations of `seq` for a canonical
Sahlqvist reduction target. -/
def findCanonicalRaw (seq : DfMLSequent) : Option CanonicalBranch :=
  optElse
    (seq.ant.allTranslations.findSome? fun α ↦
      seq.cons.allTranslations.findSome? fun η ↦
        (InequalitySystem.ofSequent ⟨α, η⟩).findCanonicalSys.map fun S' ↦
          CanonicalBranch.one α η S')
    (seq.cons.allCotranslations.findSome? fun β ↦
      seq.ant.allCotranslations.findSome? fun δ ↦
        (InequalitySystem.ofSequent ⟨β, δ⟩).findCanonicalSys.map fun S' ↦
          CanonicalBranch.dual β δ S')

theorem findCanonicalRaw_sound {seq : DfMLSequent} {b : CanonicalBranch}
    (h : seq.findCanonicalRaw = some b) : b.IsValidBranch seq := by
  dsimp only [findCanonicalRaw] at h
  cases h1 : seq.ant.allTranslations.findSome? (fun α ↦
      seq.cons.allTranslations.findSome? fun η ↦
        (InequalitySystem.ofSequent ⟨α, η⟩).findCanonicalSys.map fun S' ↦
          CanonicalBranch.one α η S') with
  | some b₁ =>
    rw [h1, optElse] at h
    cases h
    obtain ⟨α, hα, hηFind⟩ := findSome?_eq_some _ _ h1
    obtain ⟨η, hη, hmap⟩ := findSome?_eq_some _ _ hηFind
    cases hS : (InequalitySystem.ofSequent ⟨α, η⟩).findCanonicalSys with
    | none => rw [hS] at hmap; cases hmap
    | some S' =>
      rw [hS] at hmap
      obtain rfl := Option.some.inj hmap
      obtain ⟨hcan, hred⟩ := (InequalitySystem.ofSequent ⟨α, η⟩).findCanonicalSys_sound hS
      exact ⟨hα, hη, hcan, hred⟩
  | none =>
    rw [h1, optElse] at h
    obtain ⟨β, hβ, hδFind⟩ := findSome?_eq_some _ _ h
    obtain ⟨δ, hδ, hmap⟩ := findSome?_eq_some _ _ hδFind
    cases hS : (InequalitySystem.ofSequent ⟨β, δ⟩).findCanonicalSys with
    | none => rw [hS] at hmap; cases hmap
    | some S' =>
      rw [hS] at hmap
      obtain rfl := Option.some.inj hmap
      obtain ⟨hcan, hred⟩ := (InequalitySystem.ofSequent ⟨β, δ⟩).findCanonicalSys_sound hS
      exact ⟨hβ, hδ, hcan, hred⟩

theorem findCanonicalRaw_isSome_iff (seq : DfMLSequent) :
    seq.findCanonicalRaw.isSome = true ↔ seq.IsSoundSahlqvist := by
  change (optElse _ _).isSome = true ↔
    (∃ α ∈ seq.ant.allTranslations, ∃ η ∈ seq.cons.allTranslations,
      (InequalitySystem.ofSequent (SortedSequent.mk α η)).IsSoundSahlqvist) ∨
    (∃ β ∈ seq.cons.allCotranslations, ∃ δ ∈ seq.ant.allCotranslations,
      (InequalitySystem.ofSequent (SortedSequent.mk β δ)).IsSoundSahlqvist)
  rw [optElse_isSome, findSome?_isSome_iff, findSome?_isSome_iff]
  constructor
  · rintro (⟨α, hα, h1⟩ | ⟨β, hβ, h2⟩)
    · rw [findSome?_isSome_iff] at h1
      obtain ⟨η, hη, hmap⟩ := h1
      rw [Option.isSome_map, InequalitySystem.findCanonicalSys_isSome_iff] at hmap
      exact .inl ⟨α, hα, η, hη, hmap⟩
    · rw [findSome?_isSome_iff] at h2
      obtain ⟨δ, hδ, hmap⟩ := h2
      rw [Option.isSome_map, InequalitySystem.findCanonicalSys_isSome_iff] at hmap
      exact .inr ⟨β, hβ, δ, hδ, hmap⟩
  · rintro (⟨α, hα, η, hη, hs⟩ | ⟨β, hβ, δ, hδ, hs⟩)
    · refine .inl ⟨α, hα, ?_⟩
      rw [findSome?_isSome_iff]
      refine ⟨η, hη, ?_⟩
      rw [Option.isSome_map, InequalitySystem.findCanonicalSys_isSome_iff]
      exact hs
    · refine .inr ⟨β, hβ, ?_⟩
      rw [findSome?_isSome_iff]
      refine ⟨δ, hδ, ?_⟩
      rw [Option.isSome_map, InequalitySystem.findCanonicalSys_isSome_iff]
      exact hs

/-- Effectively computable local first-order correspondent `Φ(u)` (with one free variable `u` of
sort `1` or `∂`) for any soundly Sahlqvist DfML sequent. -/
def correspondent (seq : DfMLSequent) :
    Option (Σ s : FrameSort, frameLang.MSFormula (RootVar s)) :=
  seq.findCanonicalRaw.map fun b ↦ ⟨b.sort, b.system.localCorrespondent⟩

/-- Effectively computable closed first-order frame correspondent sentence `∀ u, Φ(u)` for any
soundly Sahlqvist DfML sequent. -/
def firstOrderCorrespondent (seq : DfMLSequent) : Option frameLang.MSSentence :=
  seq.findCanonicalRaw.map fun b ↦ localFormulaToSentence b.system.localCorrespondent

theorem correspondent_isSome_iff (seq : DfMLSequent) :
    seq.correspondent.isSome = true ↔ seq.IsSoundSahlqvist := by
  dsimp only [correspondent]
  rw [Option.isSome_map, seq.findCanonicalRaw_isSome_iff]

theorem firstOrderCorrespondent_isSome_iff (seq : DfMLSequent) :
    seq.firstOrderCorrespondent.isSome = true ↔ seq.IsSoundSahlqvist := by
  dsimp only [firstOrderCorrespondent]
  rw [Option.isSome_map, seq.findCanonicalRaw_isSome_iff]

/-- Operator-fragment predicate on a `CanonicalBranch`: both sides of the reduced canonical system
satisfy `onlyOps allowNeg allowImp`. -/
def CanonicalBranch.onlyOps (allowNeg allowImp : Bool) (b : CanonicalBranch) : Prop :=
  b.system.ant.onlyOps allowNeg allowImp = true ∧
  b.system.cons.onlyOps allowNeg allowImp = true

theorem findCanonicalRaw_onlyOps_of_impFree {seq : DfMLSequent}
    (hant : seq.ant.IsImpFree) (hcons : seq.cons.IsImpFree)
    {b : CanonicalBranch} (hb : seq.findCanonicalRaw = some b) :
    b.onlyOps true false := by
  have hval := seq.findCanonicalRaw_sound hb
  cases b with
  | one α η S' =>
    rcases hval with ⟨hα, hη, _, hred⟩
    exact SoundReduces.onlyOps true false hred
      (hant.onlyOps_of_mem_allTranslations hα)
      (hcons.onlyOps_of_mem_allTranslations hη)
  | dual β δ S' =>
    rcases hval with ⟨hβ, hδ, _, hred⟩
    exact SoundReduces.onlyOps true false hred
      (hcons.onlyOps_of_mem_allCotranslations hβ)
      (hant.onlyOps_of_mem_allCotranslations hδ)

theorem findCanonicalRaw_onlyOps_of_boxDia {seq : DfMLSequent}
    (hant : seq.ant.IsBoxDia) (hcons : seq.cons.IsBoxDia)
    {b : CanonicalBranch} (hb : seq.findCanonicalRaw = some b) :
    b.onlyOps false false := by
  have hval := seq.findCanonicalRaw_sound hb
  cases b with
  | one α η S' =>
    rcases hval with ⟨hα, hη, _, hred⟩
    exact SoundReduces.onlyOps false false hred
      (hant.onlyOps_of_mem_allTranslations hα)
      (hcons.onlyOps_of_mem_allTranslations hη)
  | dual β δ S' =>
    rcases hval with ⟨hβ, hδ, _, hred⟩
    exact SoundReduces.onlyOps false false hred
      (hcons.onlyOps_of_mem_allCotranslations hβ)
      (hant.onlyOps_of_mem_allCotranslations hδ)

end DfMLSequent

end ComputableCorrespondentExtraction

section MainCorrespondenceTheorems

universe u

/-- Algebraic--frame bridge: on every smooth sorted frame `F`, frame validity `seq.ValidOnFrame F`
coincides with algebraic validity of `seq` in `ComplexAlgebra F`. -/
theorem DfMLSequent.validOnFrame_iff_validInModalLattice_complexAlgebra {F : SortedFrame.{u}}
    (hF2 : F.IsSmooth) (seq : DfMLSequent) :
    seq.ValidOnFrame F ↔
      @DfMLSequent.ValidInModalLattice seq (ComplexAlgebra F)
        (ComplexAlgebra.toModalLattice hF2) := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF2
  constructor
  · intro h v
    let M : DfMLModel F := ⟨v⟩
    have hm := h M
    rw [DfMLModel.sat_eq_eval_extent hF2 M seq.ant,
      DfMLModel.sat_eq_eval_extent hF2 M seq.cons] at hm
    exact ComplexAlgebra.le_iff_extent.mpr hm
  · intro h M
    rw [DfMLModel.sat_eq_eval_extent hF2 M seq.ant,
      DfMLModel.sat_eq_eval_extent hF2 M seq.cons]
    exact ComplexAlgebra.le_iff_extent.mp (h M.val)

private theorem canonicalBranch_correspondence_aux {seq : DfMLSequent}
    {b : DfMLSequent.CanonicalBranch} (hb : b.IsValidBranch seq) {F : SortedFrame.{u}}
    (hF2 : F.IsSmooth) (hguard : (seq.ant.IsBotTopFree ∧ seq.cons.IsBotTopFree) ∨ F.IsQuasiSerial) :
    (seq.ValidOnFrame F ↔
      ∀ w : F.carrier b.sort,
        @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          b.system.localCorrespondent (RootVar.eval w)) ∧
    (seq.ValidOnFrame F ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence b.system.localCorrespondent)) := by
  cases b with
  | one α η S' =>
    rcases hb with ⟨hα, hη, hcan, hred⟩
    have hvalid : seq.ValidOnFrame F ↔
        ∀ M : SortedModel F, S'.SatisfiesConstraints M → S'.mainSequent.ValidInModel M := by
      have hseq : seq.ValidOnFrame F ↔
          ∀ M : SortedModel F, (SortedSequent.mk α η).ValidInModel M := by
        rcases hguard with ⟨hbt1, hbt2⟩ | hF0
        · exact seq.validOnFrame_iff_sortedTranslation_botTopFree hF2 hbt1 hbt2 hα hη
        · exact seq.validOnFrame_iff_sortedTranslation hF0 hF2 hα hη
      rw [hseq]
      have hfe := SoundReduces.frameEquiv hF2 hred
      exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
        fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    have hwf : S'.WellFormedCvc :=
      hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨α, η⟩)
    have hcorr := S'.localCorrespondent_correct hcan hwf F
    have hsent := hvalid.trans hcorr
    refine ⟨?_, hsent⟩
    rw [realize_localFormulaToSentence_iff] at hsent
    exact hsent
  | dual β δ S' =>
    rcases hb with ⟨hβ, hδ, hcan, hred⟩
    have hvalid : seq.ValidOnFrame F ↔
        ∀ M : SortedModel F, S'.SatisfiesConstraints M → S'.mainSequent.ValidInModel M := by
      have hseq : seq.ValidOnFrame F ↔
          ∀ M : SortedModel F, (SortedSequent.mk β δ).ValidInModel M := by
        rcases hguard with ⟨hbt1, hbt2⟩ | hF0
        · exact seq.validOnFrame_iff_sortedCotranslation_botTopFree hF2 hbt1 hbt2 hβ hδ
        · exact seq.validOnFrame_iff_sortedCotranslation hF0 hF2 hβ hδ
      rw [hseq]
      have hfe := SoundReduces.frameEquiv hF2 hred
      exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
        fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
    have hwf : S'.WellFormedCvc :=
      hred.wellFormedCvc (InequalitySystem.ofSequent_wellFormedCvc ⟨β, δ⟩)
    have hcorr := S'.localCorrespondent_correct hcan hwf F
    have hsent := hvalid.trans hcorr
    refine ⟨?_, hsent⟩
    rw [realize_localFormulaToSentence_iff] at hsent
    exact hsent

/-- Soundness of the computable correspondent extractors when `seq.findCanonicalRaw = some b`. -/
theorem DfMLSequent.findCanonicalRaw_correspondence {seq : DfMLSequent}
    {b : DfMLSequent.CanonicalBranch} (h : seq.findCanonicalRaw = some b)
    (F : SortedFrame.{u}) (hF2 : F.IsSmooth)
    (hguard : (seq.ant.IsBotTopFree ∧ seq.cons.IsBotTopFree) ∨ F.IsQuasiSerial) :
    (seq.ValidOnFrame F ↔
      ∀ w : F.carrier b.sort,
        @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
          b.system.localCorrespondent (RootVar.eval w)) ∧
    (seq.ValidOnFrame F ↔
      @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
        (localFormulaToSentence b.system.localCorrespondent)) :=
  canonicalBranch_correspondence_aux (seq.findCanonicalRaw_sound h) hF2 hguard

/-- `(F0)`-free Sahlqvist--Van Benthem correspondence for `⊥`/`⊤`-free DfML sequents:
every soundly Sahlqvist `⊥`/`⊤`-free sequent has an effectively computed local first-order
formula `Φ(u)` (and closed sentence `∀ u, Φ(u)`) characterizing frame validity across **every**
smooth sorted frame `F` without requiring quasi-seriality `(F0)`. -/
theorem sahlqvist_correspondence_botTopFree (seq : DfMLSequent)
    (hbt1 : seq.ant.IsBotTopFree) (hbt2 : seq.cons.IsBotTopFree) (hs : seq.IsSoundSahlqvist) :
    ∃ (s : FrameSort) (Φ : frameLang.MSFormula (RootVar s)),
      seq.correspondent = some ⟨s, Φ⟩ ∧
      seq.firstOrderCorrespondent = some (localFormulaToSentence Φ) ∧
      ∀ (F : SortedFrame.{u}), F.IsSmooth →
        (seq.ValidOnFrame F ↔
          ∀ w : F.carrier s,
            @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
              Φ (RootVar.eval w)) ∧
        (seq.ValidOnFrame F ↔
          @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
            (localFormulaToSentence Φ)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seq.findCanonicalRaw_isSome_iff.mpr hs)
  refine ⟨b.sort, b.system.localCorrespondent, ?_, ?_, fun F hF2 ↦ ?_⟩
  · simp [DfMLSequent.correspondent, hb]
  · simp [DfMLSequent.firstOrderCorrespondent, hb]
  · exact seq.findCanonicalRaw_correspondence hb F hF2 (.inl ⟨hbt1, hbt2⟩)

/-- Main Sahlqvist--Van Benthem Correspondence Theorem:
every soundly Sahlqvist sequent in the full language `ℒ_{□◇}^{▽→}` of DfML has an effectively
computed local first-order correspondent `Φ(u)` (witnessed by `seq.correspondent` and
`seq.firstOrderCorrespondent`) characterizing validity across every quasi-serial smooth sorted
frame `F` (and equivalently validity in `ComplexAlgebra F`). -/
theorem sahlqvist_correspondence_full (seq : DfMLSequent) (hs : seq.IsSoundSahlqvist) :
    ∃ (s : FrameSort) (Φ : frameLang.MSFormula (RootVar s)),
      seq.correspondent = some ⟨s, Φ⟩ ∧
      seq.firstOrderCorrespondent = some (localFormulaToSentence Φ) ∧
      ∀ (F : SortedFrame.{u}), F.IsQuasiSerial → ∀ (hF2 : F.IsSmooth),
        (seq.ValidOnFrame F ↔
          ∀ w : F.carrier s,
            @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
              Φ (RootVar.eval w)) ∧
        (seq.ValidOnFrame F ↔
          @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
            (localFormulaToSentence Φ)) ∧
        (@DfMLSequent.ValidInModalLattice seq (ComplexAlgebra F)
            (ComplexAlgebra.toModalLattice hF2) ↔
          @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
            (localFormulaToSentence Φ)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seq.findCanonicalRaw_isSome_iff.mpr hs)
  refine ⟨b.sort, b.system.localCorrespondent, ?_, ?_, fun F hF0 hF2 ↦ ?_⟩
  · simp [DfMLSequent.correspondent, hb]
  · simp [DfMLSequent.firstOrderCorrespondent, hb]
  · have hcorr := seq.findCanonicalRaw_correspondence hb F hF2 (.inr hF0)
    refine ⟨hcorr.1, hcorr.2, ?_⟩
    rw [← seq.validOnFrame_iff_validInModalLattice_complexAlgebra hF2]
    exact hcorr.2

/-- Sahlqvist--Van Benthem correspondence for the implication-free fragment with weak negation
(`\label{Sahlqvist thm with negation}`, Section 4.3): the computed local correspondent `Φ` omits
the ternary implication symbol `T^{∂1∂}` (`FrameRel.allows true false`). -/
theorem sahlqvist_correspondence_negation (seq : DfMLSequent)
    (hant : seq.ant.IsImpFree) (hcons : seq.cons.IsImpFree) (hs : seq.IsSoundSahlqvist) :
    ∃ (s : FrameSort) (Φ : frameLang.MSFormula (RootVar s)),
      seq.correspondent = some ⟨s, Φ⟩ ∧
      seq.firstOrderCorrespondent = some (localFormulaToSentence Φ) ∧
      FrameOnlyRels (FrameRel.allows true false) Φ ∧
      ∀ (F : SortedFrame.{u}), F.IsQuasiSerial → F.IsSmooth →
        (seq.ValidOnFrame F ↔
          ∀ w : F.carrier s,
            @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
              Φ (RootVar.eval w)) ∧
        (seq.ValidOnFrame F ↔
          @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
            (localFormulaToSentence Φ)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seq.findCanonicalRaw_isSome_iff.mpr hs)
  have hops := DfMLSequent.findCanonicalRaw_onlyOps_of_impFree hant hcons hb
  refine ⟨b.sort, b.system.localCorrespondent, ?_, ?_,
    b.system.frameOnlyRels_localCorrespondent hops.1 hops.2, fun F hF0 hF2 ↦ ?_⟩
  · simp [DfMLSequent.correspondent, hb]
  · simp [DfMLSequent.firstOrderCorrespondent, hb]
  · exact seq.findCanonicalRaw_correspondence hb F hF2 (.inr hF0)

/-- Sahlqvist--Van Benthem correspondence for the `(■, ◆)` fragment `\label{Sahlqvist thm}`
(Section 4.2): the computed local correspondent `Φ` omits both `R_▽^{∂1}` and `T^{∂1∂}`
(`FrameRel.allows false false`). -/
theorem sahlqvist_correspondence_boxDia (seq : DfMLSequent)
    (hant : seq.ant.IsBoxDia) (hcons : seq.cons.IsBoxDia) (hs : seq.IsSoundSahlqvist) :
    ∃ (s : FrameSort) (Φ : frameLang.MSFormula (RootVar s)),
      seq.correspondent = some ⟨s, Φ⟩ ∧
      seq.firstOrderCorrespondent = some (localFormulaToSentence Φ) ∧
      FrameOnlyRels (FrameRel.allows false false) Φ ∧
      ∀ (F : SortedFrame.{u}), F.IsQuasiSerial → F.IsSmooth →
        (seq.ValidOnFrame F ↔
          ∀ w : F.carrier s,
            @MSFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _
              Φ (RootVar.eval w)) ∧
        (seq.ValidOnFrame F ↔
          @MSSentence.Realize FrameSort frameLang F.carrier F.toMSStructure
            (localFormulaToSentence Φ)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seq.findCanonicalRaw_isSome_iff.mpr hs)
  have hops := DfMLSequent.findCanonicalRaw_onlyOps_of_boxDia hant hcons hb
  refine ⟨b.sort, b.system.localCorrespondent, ?_, ?_,
    b.system.frameOnlyRels_localCorrespondent hops.1 hops.2, fun F hF0 hF2 ↦ ?_⟩
  · simp [DfMLSequent.correspondent, hb]
  · simp [DfMLSequent.firstOrderCorrespondent, hb]
  · exact seq.findCanonicalRaw_correspondence hb F hF2 (.inr hF0)

end MainCorrespondenceTheorems

end Papers.arxiv_2503_12523
