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

public import Papers.arxiv_2503_12523.SortedFirstOrder

/-!
# Sahlqvist Syntactic Fragments, Inequality Systems, and Primed Substitutions

This module formalizes the syntactic fragments (positive formulas, boxed atoms, simple Sahlqvist
antecedents and sequents) and formal inequality systems with stability and change-of-variables
constraints of Section 4.1 of *Distribution-Free Modal Logics: Sahlqvist -- Van Benthem
Correspondence* (`arXiv:2503.12523v1`).

## Main declarations

- `Papers.arxiv_2503_12523.SortedFormula.IsPositive`, `SortedFormula.IsBoxedAtom`,
  `SortedFormula.IsSimpleAntecedent`, `SortedSequent.IsSimpleSahlqvist`: Section 4.1 syntactic
  predicates and monotonicity of `evalSet` on positive formulas.
- `Papers.arxiv_2503_12523.SortedFormula.substDoublePrimed`,
  `SortedFormula.substSinglePrimed`, `SortedFormula.occursUnprimedOnly`: syntactic priming checks
  and substitutions for `(R4)`, `(R6)`, and canonical Sahlqvist form.
- `Papers.arxiv_2503_12523.InequalitySystem`, `InequalitySystem.Equiv`,
  `InequalitySystem.FrameEquiv`, `InequalitySystem.IsCanonicalSahlqvist`: inequality systems
  `\eqref{set of inequalities}`, Definition `\label{equivalence of sets of inequalities}`, and
  Definition `\label{canonical Sahlqvist form}`.

## Source correspondence

- `main.tex`: Section `\label{reduction section}`, Definition
  `\label{simple sahlqvist}`, Equation `\eqref{set of inequalities}`, Definition
  `\label{equivalence of sets of inequalities}`, and Definition `\label{canonical Sahlqvist form}`.

## Formalization Notes

None in the syntactic definitions and substitution lemmas of this module; reduction-rule errata
for `(R5.6a)`, `(R5.9)`, `(R8)`, and `(R9)` are handled in `ReductionCalculus.lean` and
`ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section SyntacticFragments

universe u

/-- Whether a `SortedFormula` contains no implication operator `impPow` (`↣`). -/
def SortedFormula.isImpFree : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => true
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.isImpFree && ψ.isImpFree
  | _, .union φ ψ => φ.isImpFree && ψ.isImpFree
  | _, .prime φ => φ.isImpFree
  | _, .diaVert α => α.isImpFree
  | _, .bboxOne α => α.isImpFree
  | _, .boxMinus α => α.isImpFree
  | _, .bnegPow β => β.isImpFree
  | _, .odot α η => α.isImpFree && η.isImpFree
  | _, .impPow _ _ => false
  | _, .diaMinus β => β.isImpFree
  | _, .bboxDual β => β.isImpFree
  | _, .boxVert β => β.isImpFree
  | _, .tdown α => α.isImpFree
  | _, .tright α β => α.isImpFree && β.isImpFree

/-- `Prop` predicate asserting `φ.isImpFree = true`. -/
def SortedFormula.IsImpFree {s : FrameSort} (φ : SortedFormula s) : Prop :=
  φ.isImpFree = true

instance {s : FrameSort} (φ : SortedFormula s) : Decidable φ.IsImpFree :=
  inferInstanceAs (Decidable (φ.isImpFree = true))

/-- Polarity-tracked variable occurrence predicate (`pos = true` for positive / even primes,
`pos = false` for negative / odd primes). On `impPow`, polarity flips in the antecedent. -/
def SortedFormula.hasPolarity (pos : Bool) : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => pos
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.hasPolarity pos && ψ.hasPolarity pos
  | _, .union φ ψ => φ.hasPolarity pos && ψ.hasPolarity pos
  | _, .prime φ => φ.hasPolarity (!pos)
  | _, .diaVert α => α.hasPolarity pos
  | _, .bboxOne α => α.hasPolarity pos
  | _, .boxMinus α => α.hasPolarity pos
  | _, .bnegPow β => β.hasPolarity pos
  | _, .odot α η => α.hasPolarity pos && η.hasPolarity pos
  | _, .impPow α η => α.hasPolarity (!pos) && η.hasPolarity pos
  | _, .diaMinus β => β.hasPolarity pos
  | _, .bboxDual β => β.hasPolarity pos
  | _, .boxVert β => β.hasPolarity pos
  | _, .tdown α => α.hasPolarity pos
  | _, .tright α β => α.hasPolarity pos && β.hasPolarity pos

/-- Whether every occurrence of a specific variable `p` in `φ` has polarity `pos`. -/
def SortedFormula.varHasPolarity (p : FrameSort × ℕ) (pos : Bool) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | s, .var _ i => if (s, i) == p then pos else true
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.varHasPolarity p pos && ψ.varHasPolarity p pos
  | _, .union φ ψ => φ.varHasPolarity p pos && ψ.varHasPolarity p pos
  | _, .prime φ => φ.varHasPolarity p (!pos)
  | _, .diaVert α => α.varHasPolarity p pos
  | _, .bboxOne α => α.varHasPolarity p pos
  | _, .boxMinus α => α.varHasPolarity p pos
  | _, .bnegPow β => β.varHasPolarity p pos
  | _, .odot α η => α.varHasPolarity p pos && η.varHasPolarity p pos
  | _, .impPow α η => α.varHasPolarity p (!pos) && η.varHasPolarity p pos
  | _, .diaMinus β => β.varHasPolarity p pos
  | _, .bboxDual β => β.varHasPolarity p pos
  | _, .boxVert β => β.varHasPolarity p pos
  | _, .tdown α => α.varHasPolarity p pos
  | _, .tright α β => α.varHasPolarity p pos && β.varHasPolarity p pos

/-- Section 4.1 positivity: implication-free `SortedFormula` in which every propositional
variable occurrence lies in the scope of an even number of `.prime` operators. -/
def SortedFormula.IsPositive {s : FrameSort} (φ : SortedFormula s) : Prop :=
  φ.isImpFree = true ∧ φ.hasPolarity true = true

instance {s : FrameSort} (φ : SortedFormula s) : Decidable φ.IsPositive :=
  inferInstanceAs (Decidable (φ.isImpFree = true ∧ φ.hasPolarity true = true))

lemma SortedFormula.varHasPolarity_of_not_mem {p : FrameSort × ℕ} :
    ∀ {s : FrameSort} (pos : Bool) (φ : SortedFormula s),
      p ∉ φ.vars → φ.varHasPolarity p pos = true
  | s, pos, .var _ i, hp => by
    have hne : (s, i) ≠ p := fun h ↦ hp (by simp [vars, h])
    simp [varHasPolarity, hne]
  | _, _, .top _, _ | _, _, .bot _, _ => rfl
  | _, pos, .inter φ ψ, hp | _, pos, .union φ ψ, hp
  | _, pos, .odot φ ψ, hp | _, pos, .tright φ ψ, hp => by
    simp only [vars, Finset.mem_union, not_or] at hp
    simp [varHasPolarity, varHasPolarity_of_not_mem pos φ hp.1,
      varHasPolarity_of_not_mem pos ψ hp.2]
  | _, pos, .impPow φ ψ, hp => by
    simp only [vars, Finset.mem_union, not_or] at hp
    simp [varHasPolarity, varHasPolarity_of_not_mem (!pos) φ hp.1,
      varHasPolarity_of_not_mem pos ψ hp.2]
  | _, pos, .prime φ, hp => varHasPolarity_of_not_mem (!pos) φ hp
  | _, pos, .diaVert α, hp | _, pos, .bboxOne α, hp | _, pos, .boxMinus α, hp
  | _, pos, .bnegPow α, hp | _, pos, .diaMinus α, hp | _, pos, .bboxDual α, hp
  | _, pos, .boxVert α, hp | _, pos, .tdown α, hp => varHasPolarity_of_not_mem pos α hp

lemma SortedFormula.hasPolarity_iff_forall_var {s : FrameSort} (pos : Bool)
    (φ : SortedFormula s) :
    φ.hasPolarity pos = true ↔ ∀ p ∈ φ.vars, φ.varHasPolarity p pos = true := by
  induction φ generalizing pos with
  | @var s' i =>
    simp [hasPolarity, vars, varHasPolarity]
  | @top s' | @bot s' =>
    simp [hasPolarity, vars]
  | inter φ ψ ih₁ ih₂ | union φ ψ ih₁ ih₂ | odot φ ψ ih₁ ih₂ | tright φ ψ ih₁ ih₂ =>
    simp only [hasPolarity, Bool.and_eq_true, vars, Finset.mem_union]
    refine ⟨?_, fun h ↦ ⟨(ih₁ pos).mpr fun p hp ↦ (Bool.and_eq_true_iff.mp (h p (.inl hp))).1,
      (ih₂ pos).mpr fun p hp ↦ (Bool.and_eq_true_iff.mp (h p (.inr hp))).2⟩⟩
    rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact Bool.and_eq_true_iff.mpr ⟨(ih₁ pos).mp h₁ p hp,
        if hq : p ∈ ψ.vars then (ih₂ pos).mp h₂ p hq
        else varHasPolarity_of_not_mem pos ψ hq⟩
    · exact Bool.and_eq_true_iff.mpr ⟨
        if hq : p ∈ φ.vars then (ih₁ pos).mp h₁ p hq
        else varHasPolarity_of_not_mem pos φ hq, (ih₂ pos).mp h₂ p hp⟩
  | impPow φ ψ ih₁ ih₂ =>
    simp only [hasPolarity, Bool.and_eq_true, vars, Finset.mem_union]
    refine ⟨?_, fun h ↦ ⟨(ih₁ (!pos)).mpr fun p hp ↦ (Bool.and_eq_true_iff.mp (h p (.inl hp))).1,
      (ih₂ pos).mpr fun p hp ↦ (Bool.and_eq_true_iff.mp (h p (.inr hp))).2⟩⟩
    rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact Bool.and_eq_true_iff.mpr ⟨(ih₁ (!pos)).mp h₁ p hp,
        if hq : p ∈ ψ.vars then (ih₂ pos).mp h₂ p hq
        else varHasPolarity_of_not_mem pos ψ hq⟩
    · exact Bool.and_eq_true_iff.mpr ⟨
        if hq : p ∈ φ.vars then (ih₁ (!pos)).mp h₁ p hq
        else varHasPolarity_of_not_mem (!pos) φ hq, (ih₂ pos).mp h₂ p hp⟩
  | prime φ ih => simpa [hasPolarity, vars, varHasPolarity] using ih (!pos)
  | diaVert φ ih | bboxOne φ ih | boxMinus φ ih | bnegPow φ ih | diaMinus φ ih
    | bboxDual φ ih | boxVert φ ih | tdown φ ih =>
    simpa [hasPolarity, vars, varHasPolarity] using ih pos

/-- Componentwise inclusion relation `M₁ ≤ M₂` on `SortedModel F`. -/
def SortedModel.Le {F : SortedFrame.{u}} (M₁ M₂ : SortedModel F) : Prop :=
  ∀ (s : FrameSort) (i : ℕ), M₁.valAt s i ⊆ M₂.valAt s i

private lemma evalSet_mono_hasPolarity {F : SortedFrame.{u}} {M₁ M₂ : SortedModel F}
    (hM : M₁.Le M₂) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.hasPolarity true = true → φ.evalSet M₁ ⊆ φ.evalSet M₂) ∧
      (φ.hasPolarity false = true → φ.evalSet M₂ ⊆ φ.evalSet M₁)
  | s, .var _ i => ⟨fun _ ↦ by cases s <;> exact hM _ i,
    fun h ↦ by simp [SortedFormula.hasPolarity] at h⟩
  | s, .top _ | s, .bot _ => by cases s <;> exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | _, .inter φ ψ => by
    have ih₁ := evalSet_mono_hasPolarity hM φ; have ih₂ := evalSet_mono_hasPolarity hM ψ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [SortedFormula.hasPolarity, Bool.and_eq_true] at h
    · simpa [SortedFormula.evalSet_inter] using Set.inter_subset_inter (ih₁.1 h.1) (ih₂.1 h.2)
    · simpa [SortedFormula.evalSet_inter] using Set.inter_subset_inter (ih₁.2 h.1) (ih₂.2 h.2)
  | _, .union φ ψ => by
    have ih₁ := evalSet_mono_hasPolarity hM φ; have ih₂ := evalSet_mono_hasPolarity hM ψ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [SortedFormula.hasPolarity, Bool.and_eq_true] at h
    · simpa [SortedFormula.evalSet_union] using Set.union_subset_union (ih₁.1 h.1) (ih₂.1 h.2)
    · simpa [SortedFormula.evalSet_union] using Set.union_subset_union (ih₁.2 h.1) (ih₂.2 h.2)
  | s, .prime φ => by
    have ih := evalSet_mono_hasPolarity hM φ
    cases s
    · refine ⟨fun h ↦ polarDual_anti (ih.2 h), fun h ↦ polarDual_anti (ih.1 h)⟩
    · refine ⟨fun h ↦ polarOne_anti (ih.2 h), fun h ↦ polarOne_anti (ih.1 h)⟩
  | _, .diaVert α =>
    let ih := evalSet_mono_hasPolarity hM α
    ⟨fun h _ ⟨z, hx, hz⟩ ↦ ⟨z, hx, ih.1 h hz⟩, fun h _ ⟨z, hx, hz⟩ ↦ ⟨z, hx, ih.2 h hz⟩⟩
  | _, .bboxOne α =>
    let ih := evalSet_mono_hasPolarity hM α
    ⟨fun h _ hsub x hx ↦ ih.1 h (hsub x hx), fun h _ hsub x hx ↦ ih.2 h (hsub x hx)⟩
  | _, .boxMinus α =>
    let ih := evalSet_mono_hasPolarity hM α
    ⟨fun h _ hsub z hz ↦ ih.1 h (hsub z hz), fun h _ hsub z hz ↦ ih.2 h (hsub z hz)⟩
  | _, .bnegPow β =>
    let ih := evalSet_mono_hasPolarity hM β
    ⟨fun h _ hsub y hy ↦ ih.1 h (hsub y hy), fun h _ hsub y hy ↦ ih.2 h (hsub y hy)⟩
  | _, .odot α η => by
    have ih₁ := evalSet_mono_hasPolarity hM α; have ih₂ := evalSet_mono_hasPolarity hM η
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [SortedFormula.hasPolarity, Bool.and_eq_true] at h
    · rintro _ ⟨u, z, hu, hz, hR⟩; exact ⟨u, z, ih₁.1 h.1 hu, ih₂.1 h.2 hz, hR⟩
    · rintro _ ⟨u, z, hu, hz, hR⟩; exact ⟨u, z, ih₁.2 h.1 hu, ih₂.2 h.2 hz, hR⟩
  | _, .impPow α η => by
    have ih₁ := evalSet_mono_hasPolarity hM α; have ih₂ := evalSet_mono_hasPolarity hM η
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [SortedFormula.hasPolarity, Bool.and_eq_true] at h
    · intro _ hx z u hu hR; exact ih₂.1 h.2 (hx z u (ih₁.2 h.1 hu) hR)
    · intro _ hx z u hu hR; exact ih₂.2 h.2 (hx z u (ih₁.1 h.1 hu) hR)
  | _, .diaMinus β =>
    let ih := evalSet_mono_hasPolarity hM β
    ⟨fun h _ ⟨v, hy, hv⟩ ↦ ⟨v, hy, ih.1 h hv⟩, fun h _ ⟨v, hy, hv⟩ ↦ ⟨v, hy, ih.2 h hv⟩⟩
  | _, .bboxDual β =>
    let ih := evalSet_mono_hasPolarity hM β
    ⟨fun h _ hsub y hy ↦ ih.1 h (hsub y hy), fun h _ hsub y hy ↦ ih.2 h (hsub y hy)⟩
  | _, .boxVert β =>
    let ih := evalSet_mono_hasPolarity hM β
    ⟨fun h _ hsub v hv ↦ ih.1 h (hsub v hv), fun h _ hsub v hv ↦ ih.2 h (hsub v hv)⟩
  | _, .tdown α =>
    let ih := evalSet_mono_hasPolarity hM α
    ⟨fun h _ ⟨x, hy, hx⟩ ↦ ⟨x, hy, ih.1 h hx⟩, fun h _ ⟨x, hy, hx⟩ ↦ ⟨x, hy, ih.2 h hx⟩⟩
  | _, .tright α β => by
    have ih₁ := evalSet_mono_hasPolarity hM α; have ih₂ := evalSet_mono_hasPolarity hM β
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [SortedFormula.hasPolarity, Bool.and_eq_true] at h
    · rintro _ ⟨x, v, hx, hv, hT⟩; exact ⟨x, v, ih₁.1 h.1 hx, ih₂.1 h.2 hv, hT⟩
    · rintro _ ⟨x, v, hx, hv, hT⟩; exact ⟨x, v, ih₁.2 h.1 hx, ih₂.2 h.2 hv, hT⟩

/-- Semantic monotonicity: positive sorted formulas are monotone in the variable assignment. -/
theorem SortedFormula.evalSet_mono_of_isPositive {F : SortedFrame.{u}} {M₁ M₂ : SortedModel F}
    (hM : M₁.Le M₂) {s : FrameSort} {φ : SortedFormula s} (hpos : φ.IsPositive) :
    φ.evalSet M₁ ⊆ φ.evalSet M₂ :=
  (evalSet_mono_hasPolarity hM φ).1 hpos.2

/-- Decidable check for a boxed atom: an atomic variable of either sort wrapped in zero or more
box operators (`boxMinus`, `bnegPow`, `boxVert`, `bboxOne`, `bboxDual`). -/
def SortedFormula.isBoxedAtom : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => true
  | _, .boxMinus α => α.isBoxedAtom
  | _, .bnegPow β => β.isBoxedAtom
  | _, .boxVert β => β.isBoxedAtom
  | _, .bboxOne α => α.isBoxedAtom
  | _, .bboxDual β => β.isBoxedAtom
  | _, _ => false

/-- Boxed-atom predicate `SortedFormula.IsBoxedAtom`. -/
def SortedFormula.IsBoxedAtom {s : FrameSort} (φ : SortedFormula s) : Prop :=
  φ.isBoxedAtom = true

instance {s : FrameSort} (φ : SortedFormula s) : Decidable φ.IsBoxedAtom :=
  inferInstanceAs (Decidable (φ.isBoxedAtom = true))

/-- Strict boxed-atom check matching Section 4.1–4.3 box operators generated by reduction
(`boxMinus`, `bnegPow`, `boxVert`). -/
def SortedFormula.isStrictBoxedAtom : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => true
  | _, .boxMinus α => α.isStrictBoxedAtom
  | _, .bnegPow β => β.isStrictBoxedAtom
  | _, .boxVert β => β.isStrictBoxedAtom
  | _, _ => false

lemma SortedFormula.isStrictBoxedAtom_imp_isBoxedAtom {s : FrameSort} (φ : SortedFormula s) :
    φ.isStrictBoxedAtom = true → φ.isBoxedAtom = true := by
  induction φ with
  | var => intro _; rfl
  | boxMinus _ ih | bnegPow _ ih | boxVert _ ih => exact ih
  | top | bot | inter | union | prime | diaVert | bboxOne | odot | impPow | diaMinus
    | bboxDual | tdown | tright => intro h; simp [isStrictBoxedAtom] at h

/-- Decidable check for simple Sahlqvist antecedents (Definition `\label{simple sahlqvist}`):
built from `⊤`, `⊥`, and boxed atoms under conjunction and the additive operators `◇|`, `⊙`
(sort `1`) and `◇-`, `▽`, `▷` (sort `∂`). -/
def SortedFormula.isSimpleAntecedent : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.isSimpleAntecedent && ψ.isSimpleAntecedent
  | _, .diaVert α => α.isSimpleAntecedent
  | _, .odot α η => α.isSimpleAntecedent && η.isSimpleAntecedent
  | _, .diaMinus β => β.isSimpleAntecedent
  | _, .tdown α => α.isSimpleAntecedent
  | _, .tright α β => α.isSimpleAntecedent && β.isSimpleAntecedent
  | _, φ => φ.isBoxedAtom

/-- Simple Sahlqvist antecedent predicate (Definition `\label{simple sahlqvist}`). -/
def SortedFormula.IsSimpleAntecedent {s : FrameSort} (φ : SortedFormula s) : Prop :=
  φ.isSimpleAntecedent = true

instance {s : FrameSort} (φ : SortedFormula s) : Decidable φ.IsSimpleAntecedent :=
  inferInstanceAs (Decidable (φ.isSimpleAntecedent = true))

lemma SortedFormula.isBoxedAtom_imp_isSimpleAntecedent {s : FrameSort} (φ : SortedFormula s) :
    φ.isBoxedAtom = true → φ.isSimpleAntecedent = true := by
  cases φ <;> simp [isBoxedAtom, isSimpleAntecedent]

/-- Simple Sahlqvist sequent (`Def \label{simple sahlqvist}`): simple antecedent and positive
consequent. -/
def SortedSequent.IsSimpleSahlqvist {s : FrameSort} (seq : SortedSequent s) : Prop :=
  seq.ant.IsSimpleAntecedent ∧ seq.cons.IsPositive

instance {s : FrameSort} (seq : SortedSequent s) : Decidable seq.IsSimpleSahlqvist :=
  inferInstanceAs (Decidable (seq.ant.IsSimpleAntecedent ∧ seq.cons.IsPositive))

/-- Right-hand side form `θ₁' ∩ ⋯ ∩ θₙ'` (`n ≥ 1`) used in `(R2)` and `(R9)`. -/
def SortedFormula.isPrimedInter : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .prime _ => true
  | _, .inter φ ψ => φ.isPrimedInter && ψ.isPrimedInter
  | _, _ => false

theorem SortedFormula.isGaloisAt_of_isPrimedInter {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {s : FrameSort} {φ : SortedFormula s},
      φ.isPrimedInter = true → IsGaloisAt F.I s (φ.evalSet M)
  | .one, .prime ψ, _ => by
    change IsGaloisOne F.I (polarDual F.I (ψ.evalSet M)); exact isGaloisOne_polarDual _
  | .dual, .prime ψ, _ => by
    change IsGaloisDual F.I (polarOne F.I (ψ.evalSet M)); exact isGaloisDual_polarOne _
  | s, .inter φ₁ φ₂, h => by
    simp only [SortedFormula.isPrimedInter, Bool.and_eq_true] at h
    have h₁ := isGaloisAt_of_isPrimedInter M h.1
    have h₂ := isGaloisAt_of_isPrimedInter M h.2
    cases s
    · simpa [SortedFormula.evalSet_inter] using IsGaloisOne.inter h₁ h₂
    · simpa [SortedFormula.evalSet_inter] using IsGaloisDual.inter h₁ h₂

end SyntacticFragments

section InequalitySystemsAndSubstitutions

universe u

/-- Syntactic predicate asserting every occurrence of `p` in `φ` is double-primed (`P''`). -/
def SortedFormula.occursOnlyDoublePrimed (p : FrameSort × ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | s, .var _ i => (s, i) != p
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.occursOnlyDoublePrimed p && ψ.occursOnlyDoublePrimed p
  | _, .union φ ψ => φ.occursOnlyDoublePrimed p && ψ.occursOnlyDoublePrimed p
  | .one, .prime (.prime (.var .one _)) => true
  | .dual, .prime (.prime (.var .dual _)) => true
  | _, .prime φ => φ.occursOnlyDoublePrimed p
  | _, .diaVert α => α.occursOnlyDoublePrimed p
  | _, .bboxOne α => α.occursOnlyDoublePrimed p
  | _, .boxMinus α => α.occursOnlyDoublePrimed p
  | _, .bnegPow β => β.occursOnlyDoublePrimed p
  | _, .odot α η => α.occursOnlyDoublePrimed p && η.occursOnlyDoublePrimed p
  | _, .impPow α η => α.occursOnlyDoublePrimed p && η.occursOnlyDoublePrimed p
  | _, .diaMinus β => β.occursOnlyDoublePrimed p
  | _, .bboxDual β => β.occursOnlyDoublePrimed p
  | _, .boxVert β => β.occursOnlyDoublePrimed p
  | _, .tdown α => α.occursOnlyDoublePrimed p
  | _, .tright α β => α.occursOnlyDoublePrimed p && β.occursOnlyDoublePrimed p

/-- Uniformly replace each occurrence of `P''` for `p = (s_P, i)` with unprimed `P`. -/
def SortedFormula.substDoublePrimed (p : FrameSort × ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → SortedFormula s
  | _, .var s' i => .var s' i
  | _, .top s' => .top s'
  | _, .bot s' => .bot s'
  | _, .inter φ ψ => .inter (φ.substDoublePrimed p) (ψ.substDoublePrimed p)
  | _, .union φ ψ => .union (φ.substDoublePrimed p) (ψ.substDoublePrimed p)
  | .one, .prime (.prime (.var .one j)) =>
    if (.one, j) = p then .var .one j else .prime (.prime (.var .one j))
  | .dual, .prime (.prime (.var .dual j)) =>
    if (.dual, j) = p then .var .dual j else .prime (.prime (.var .dual j))
  | _, .prime φ => .prime (φ.substDoublePrimed p)
  | _, .diaVert α => .diaVert (α.substDoublePrimed p)
  | _, .bboxOne α => .bboxOne (α.substDoublePrimed p)
  | _, .boxMinus α => .boxMinus (α.substDoublePrimed p)
  | _, .bnegPow β => .bnegPow (β.substDoublePrimed p)
  | _, .odot α η => .odot (α.substDoublePrimed p) (η.substDoublePrimed p)
  | _, .impPow α η => .impPow (α.substDoublePrimed p) (η.substDoublePrimed p)
  | _, .diaMinus β => .diaMinus (β.substDoublePrimed p)
  | _, .bboxDual β => .bboxDual (β.substDoublePrimed p)
  | _, .boxVert β => .boxVert (β.substDoublePrimed p)
  | _, .tdown α => .tdown (α.substDoublePrimed p)
  | _, .tright α β => .tright (α.substDoublePrimed p) (β.substDoublePrimed p)

/-- Syntactic predicate asserting every occurrence of `p` in `φ` is single-primed (`P'`). -/
def SortedFormula.occursOnlySinglePrimed (p : FrameSort × ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | s, .var _ i => (s, i) != p
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.occursOnlySinglePrimed p && ψ.occursOnlySinglePrimed p
  | _, .union φ ψ => φ.occursOnlySinglePrimed p && ψ.occursOnlySinglePrimed p
  | .one, .prime (.prime (.var .one j)) => (.one, j) != p
  | .dual, .prime (.prime (.var .dual j)) => (.dual, j) != p
  | .one, .prime (.var .dual _) => true
  | .dual, .prime (.var .one _) => true
  | _, .prime φ => φ.occursOnlySinglePrimed p
  | _, .diaVert α => α.occursOnlySinglePrimed p
  | _, .bboxOne α => α.occursOnlySinglePrimed p
  | _, .boxMinus α => α.occursOnlySinglePrimed p
  | _, .bnegPow β => β.occursOnlySinglePrimed p
  | _, .odot α η => α.occursOnlySinglePrimed p && η.occursOnlySinglePrimed p
  | _, .impPow α η => α.occursOnlySinglePrimed p && η.occursOnlySinglePrimed p
  | _, .diaMinus β => β.occursOnlySinglePrimed p
  | _, .bboxDual β => β.occursOnlySinglePrimed p
  | _, .boxVert β => β.occursOnlySinglePrimed p
  | _, .tdown α => α.occursOnlySinglePrimed p
  | _, .tright α β => α.occursOnlySinglePrimed p && β.occursOnlySinglePrimed p

/-- Uniformly replace each bare `P'` for `p = (s_P, i)` with `Q = (s_P.flip, qIdx)`. -/
def SortedFormula.substSinglePrimed (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → SortedFormula s
  | _, .var s' i => .var s' i
  | _, .top s' => .top s'
  | _, .bot s' => .bot s'
  | _, .inter φ ψ => .inter (φ.substSinglePrimed p qIdx) (ψ.substSinglePrimed p qIdx)
  | _, .union φ ψ => .union (φ.substSinglePrimed p qIdx) (ψ.substSinglePrimed p qIdx)
  | .one, .prime (.prime (.var .one j)) => .prime (.prime (.var .one j))
  | .dual, .prime (.prime (.var .dual j)) => .prime (.prime (.var .dual j))
  | .one, .prime (.var .dual j) =>
    if (.dual, j) = p then .var .one qIdx else .prime (.var .dual j)
  | .dual, .prime (.var .one j) =>
    if (.one, j) = p then .var .dual qIdx else .prime (.var .one j)
  | _, .prime φ => .prime (φ.substSinglePrimed p qIdx)
  | _, .diaVert α => .diaVert (α.substSinglePrimed p qIdx)
  | _, .bboxOne α => .bboxOne (α.substSinglePrimed p qIdx)
  | _, .boxMinus α => .boxMinus (α.substSinglePrimed p qIdx)
  | _, .bnegPow β => .bnegPow (β.substSinglePrimed p qIdx)
  | _, .odot α η => .odot (α.substSinglePrimed p qIdx) (η.substSinglePrimed p qIdx)
  | _, .impPow α η => .impPow (α.substSinglePrimed p qIdx) (η.substSinglePrimed p qIdx)
  | _, .diaMinus β => .diaMinus (β.substSinglePrimed p qIdx)
  | _, .bboxDual β => .bboxDual (β.substSinglePrimed p qIdx)
  | _, .boxVert β => .boxVert (β.substSinglePrimed p qIdx)
  | _, .tdown α => .tdown (α.substSinglePrimed p qIdx)
  | _, .tright α β => .tright (α.substSinglePrimed p qIdx) (β.substSinglePrimed p qIdx)

/-- Syntactic predicate asserting `p` does not occur directly under `.prime` (`P'` or `P''`);
note that `(◇| P)''` has `.var P` inside `.diaVert`, so `occursUnprimedOnly` returns `true`
(Remark after Definition `\label{canonical Sahlqvist form}`). -/
def SortedFormula.occursUnprimedOnly (p : FrameSort × ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => true
  | _, .top _ => true
  | _, .bot _ => true
  | _, .inter φ ψ => φ.occursUnprimedOnly p && ψ.occursUnprimedOnly p
  | _, .union φ ψ => φ.occursUnprimedOnly p && ψ.occursUnprimedOnly p
  | .one, .prime (.var .dual j) => (.dual, j) != p
  | .dual, .prime (.var .one j) => (.one, j) != p
  | _, .prime φ => φ.occursUnprimedOnly p
  | _, .diaVert α => α.occursUnprimedOnly p
  | _, .bboxOne α => α.occursUnprimedOnly p
  | _, .boxMinus α => α.occursUnprimedOnly p
  | _, .bnegPow β => β.occursUnprimedOnly p
  | _, .odot α η => α.occursUnprimedOnly p && η.occursUnprimedOnly p
  | _, .impPow α η => α.occursUnprimedOnly p && η.occursUnprimedOnly p
  | _, .diaMinus β => β.occursUnprimedOnly p
  | _, .bboxDual β => β.occursUnprimedOnly p
  | _, .boxVert β => β.occursUnprimedOnly p
  | _, .tdown α => α.occursUnprimedOnly p
  | _, .tright α β => α.occursUnprimedOnly p && β.occursUnprimedOnly p

/-- Update a `SortedModel` at one variable `p = (s, i)`. -/
def SortedModel.updateAt {F : SortedFrame.{u}} (M : SortedModel F) (s : FrameSort) (i : ℕ)
    (A : Set (F.carrier s)) : SortedModel F where
  valOne j := match s with
    | .one => if j = i then A else M.valOne j
    | .dual => M.valOne j
  valDual j := match s with
    | .one => M.valDual j
    | .dual => if j = i then A else M.valDual j

@[simp] lemma SortedModel.valAt_updateAt_self {F : SortedFrame.{u}} (M : SortedModel F)
    (s : FrameSort) (i : ℕ) (A : Set (F.carrier s)) :
    (M.updateAt s i A).valAt s i = A := by
  cases s <;> simp [SortedModel.updateAt]

lemma SortedModel.valAt_updateAt_ne {F : SortedFrame.{u}} (M : SortedModel F)
    {s₁ s₂ : FrameSort} {i₁ i₂ : ℕ} (hne : (s₁, i₁) ≠ (s₂, i₂)) (A : Set (F.carrier s₁)) :
    (M.updateAt s₁ i₁ A).valAt s₂ i₂ = M.valAt s₂ i₂ := by
  cases s₁ <;> cases s₂
  · have h : i₂ ≠ i₁ := fun heq ↦ hne (congrArg (FrameSort.one, ·) heq.symm)
    change (if i₂ = i₁ then A else M.valOne i₂) = M.valOne i₂; simp [h]
  · rfl
  · rfl
  · have h : i₂ ≠ i₁ := fun heq ↦ hne (congrArg (FrameSort.dual, ·) heq.symm)
    change (if i₂ = i₁ then A else M.valDual i₂) = M.valDual i₂; simp [h]

private lemma substDoublePrimed_prime_one (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).substDoublePrimed p =
        .prime (φ.substDoublePrimed p)
  | .prime (.var .one j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaMinus _, _ | .bboxDual _, _ | .boxVert _, _ | .tdown _, _ | .tright _ _, _
  | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _ | .prime (.union _ _), _
  | .prime (.prime _), _ | .prime (.diaVert _), _ | .prime (.bboxOne _), _
  | .prime (.boxMinus _), _ | .prime (.bnegPow _), _ | .prime (.odot _ _), _
  | .prime (.impPow _ _), _ => rfl

private lemma substDoublePrimed_prime_dual (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).substDoublePrimed p =
        .prime (φ.substDoublePrimed p)
  | .prime (.var .dual j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaVert _, _ | .bboxOne _, _ | .boxMinus _, _ | .bnegPow _, _ | .odot _ _, _
  | .impPow _ _, _ | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _
  | .prime (.union _ _), _ | .prime (.prime _), _ | .prime (.diaMinus _), _
  | .prime (.bboxDual _), _ | .prime (.boxVert _), _ | .prime (.tdown _), _
  | .prime (.tright _ _), _ => rfl

private lemma occursOnlyDoublePrimed_prime_one (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).occursOnlyDoublePrimed p =
        φ.occursOnlyDoublePrimed p
  | .prime (.var .one j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaMinus _, _ | .bboxDual _, _ | .boxVert _, _ | .tdown _, _ | .tright _ _, _
  | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _ | .prime (.union _ _), _
  | .prime (.prime _), _ | .prime (.diaVert _), _ | .prime (.bboxOne _), _
  | .prime (.boxMinus _), _ | .prime (.bnegPow _), _ | .prime (.odot _ _), _
  | .prime (.impPow _ _), _ => rfl

private lemma occursOnlyDoublePrimed_prime_dual (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).occursOnlyDoublePrimed p =
        φ.occursOnlyDoublePrimed p
  | .prime (.var .dual j), h => absurd rfl (h j)
  | .var _ _, _ | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _
  | .diaVert _, _ | .bboxOne _, _ | .boxMinus _, _ | .bnegPow _, _ | .odot _ _, _
  | .impPow _ _, _ | .prime (.top _), _ | .prime (.bot _), _ | .prime (.inter _ _), _
  | .prime (.union _ _), _ | .prime (.prime _), _ | .prime (.diaMinus _), _
  | .prime (.bboxDual _), _ | .prime (.boxVert _), _ | .prime (.tdown _), _
  | .prime (.tright _ _), _ => rfl

private lemma substSinglePrimed_prime_one (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) → (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).substSinglePrimed p qIdx =
        .prime (φ.substSinglePrimed p qIdx)
  | .var .dual j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .one j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaMinus _, _, _ | .bboxDual _, _, _ | .boxVert _, _, _ | .tdown _, _, _
  | .tright _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaVert _), _, _ | .prime (.bboxOne _), _, _ | .prime (.boxMinus _), _, _
  | .prime (.bnegPow _), _, _ | .prime (.odot _ _), _, _ | .prime (.impPow _ _), _, _ => rfl

private lemma substSinglePrimed_prime_dual (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) → (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).substSinglePrimed p qIdx =
        .prime (φ.substSinglePrimed p qIdx)
  | .var .one j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .dual j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaVert _, _, _ | .bboxOne _, _, _ | .boxMinus _, _, _ | .bnegPow _, _, _
  | .odot _ _, _, _ | .impPow _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaMinus _), _, _ | .prime (.bboxDual _), _, _ | .prime (.boxVert _), _, _
  | .prime (.tdown _), _, _ | .prime (.tright _ _), _, _ => rfl

theorem SortedFormula.evalSet_substDoublePrimed_of_closed {F : SortedFrame.{u}}
    (M : SortedModel F) (p : FrameSort × ℕ) (hp : IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substDoublePrimed p).evalSet M = φ.evalSet M
  | s', .var _ _ | s', .top _ | s', .bot _ => by cases s' <;> rfl
  | _, .inter φ ψ => by
    simp only [substDoublePrimed, evalSet_inter]
    rw [evalSet_substDoublePrimed_of_closed M p hp φ,
      evalSet_substDoublePrimed_of_closed M p hp ψ]
  | _, .union φ ψ => by
    simp only [substDoublePrimed, evalSet_union]
    rw [evalSet_substDoublePrimed_of_closed M p hp φ,
      evalSet_substDoublePrimed_of_closed M p hp ψ]
  | .one, .prime φ => by
    by_cases hφ : ∃ j, φ = .prime (.var .one j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs with heq
      · cases heq; change M.valOne j = closureOne F.I (M.valOne j)
        exact (isGaloisOne_iff.mp hp).symm
      · rfl
    · rw [substDoublePrimed_prime_one p φ (fun j h ↦ hφ ⟨j, h⟩)]
      exact congrArg (polarDual F.I) (evalSet_substDoublePrimed_of_closed M p hp φ)
  | .dual, .prime φ => by
    by_cases hφ : ∃ j, φ = .prime (.var .dual j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs with heq
      · cases heq; change M.valDual j = closureDual F.I (M.valDual j)
        exact (isGaloisDual_iff.mp hp).symm
      · rfl
    · rw [substDoublePrimed_prime_dual p φ (fun j h ↦ hφ ⟨j, h⟩)]
      exact congrArg (polarOne F.I) (evalSet_substDoublePrimed_of_closed M p hp φ)
  | _, .diaVert α => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α]
  | _, .bboxOne α => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α]
  | _, .boxMinus α => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α]
  | _, .bnegPow β => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp β]
  | _, .odot α η => by
    simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α,
      evalSet_substDoublePrimed_of_closed M p hp η]
  | _, .impPow α η => by
    simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α,
      evalSet_substDoublePrimed_of_closed M p hp η]
  | _, .diaMinus β => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp β]
  | _, .bboxDual β => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp β]
  | _, .boxVert β => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp β]
  | _, .tdown α => by simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α]
  | _, .tright α β => by
    simp [substDoublePrimed, evalSet_substDoublePrimed_of_closed M p hp α,
      evalSet_substDoublePrimed_of_closed M p hp β]

theorem SortedFormula.evalSet_substDoublePrimed_update {F : SortedFrame.{u}}
    (M : SortedModel F) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.occursOnlyDoublePrimed p = true →
      (φ.substDoublePrimed p).evalSet
          (M.updateAt p.1 p.2 (closureAt F.I p.1 (M.valAt p.1 p.2))) =
        φ.evalSet M
  | s', .var _ i, h => by
    have hne : p ≠ (s', i) := fun heq ↦ by simp [occursOnlyDoublePrimed, heq.symm] at h
    have hv := M.valAt_updateAt_ne hne (closureAt F.I p.1 (M.valAt p.1 p.2))
    cases s' <;> simpa [substDoublePrimed] using hv
  | s', .top _, _ | s', .bot _, _ => by cases s' <;> rfl
  | _, .inter φ ψ, h => by
    simp only [occursOnlyDoublePrimed, Bool.and_eq_true] at h
    simp only [substDoublePrimed, evalSet_inter]
    rw [evalSet_substDoublePrimed_update M p φ h.1, evalSet_substDoublePrimed_update M p ψ h.2]
  | _, .union φ ψ, h => by
    simp only [occursOnlyDoublePrimed, Bool.and_eq_true] at h
    simp only [substDoublePrimed, evalSet_union]
    rw [evalSet_substDoublePrimed_update M p φ h.1, evalSet_substDoublePrimed_update M p ψ h.2]
  | .one, .prime φ, h => by
    by_cases hφ : ∃ j, φ = .prime (.var .one j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs with heq
      · cases heq
        change (M.updateAt .one j (closureOne F.I (M.valOne j))).valOne j =
          closureOne F.I (M.valOne j)
        exact M.valAt_updateAt_self .one j (closureOne F.I (M.valOne j))
      · have hv := M.valAt_updateAt_ne (Ne.symm heq) (closureAt F.I p.1 (M.valAt p.1 p.2))
        change closureOne F.I ((M.updateAt p.1 p.2 _).valOne j) = closureOne F.I (M.valOne j)
        rw [show (M.updateAt p.1 p.2 _).valOne j = M.valOne j from hv]
    · have hne : ∀ j, φ ≠ .prime (.var .one j) := fun j heq ↦ hφ ⟨j, heq⟩
      rw [occursOnlyDoublePrimed_prime_one p φ hne] at h
      rw [substDoublePrimed_prime_one p φ hne]
      exact congrArg (polarDual F.I) (evalSet_substDoublePrimed_update M p φ h)
  | .dual, .prime φ, h => by
    by_cases hφ : ∃ j, φ = .prime (.var .dual j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs with heq
      · cases heq
        change (M.updateAt .dual j (closureDual F.I (M.valDual j))).valDual j =
          closureDual F.I (M.valDual j)
        exact M.valAt_updateAt_self .dual j (closureDual F.I (M.valDual j))
      · have hv := M.valAt_updateAt_ne (Ne.symm heq) (closureAt F.I p.1 (M.valAt p.1 p.2))
        change closureDual F.I ((M.updateAt p.1 p.2 _).valDual j) = closureDual F.I (M.valDual j)
        rw [show (M.updateAt p.1 p.2 _).valDual j = M.valDual j from hv]
    · have hne : ∀ j, φ ≠ .prime (.var .dual j) := fun j heq ↦ hφ ⟨j, heq⟩
      rw [occursOnlyDoublePrimed_prime_dual p φ hne] at h
      rw [substDoublePrimed_prime_dual p φ hne]
      exact congrArg (polarOne F.I) (evalSet_substDoublePrimed_update M p φ h)
  | _, .diaVert α, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h]
  | _, .bboxOne α, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h]
  | _, .boxMinus α, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h]
  | _, .bnegPow β, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p β h]
  | _, .odot α η, h => by
    simp only [occursOnlyDoublePrimed, Bool.and_eq_true] at h
    simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h.1,
      evalSet_substDoublePrimed_update M p η h.2]
  | _, .impPow α η, h => by
    simp only [occursOnlyDoublePrimed, Bool.and_eq_true] at h
    simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h.1,
      evalSet_substDoublePrimed_update M p η h.2]
  | _, .diaMinus β, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p β h]
  | _, .bboxDual β, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p β h]
  | _, .boxVert β, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p β h]
  | _, .tdown α, h => by simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h]
  | _, .tright α β, h => by
    simp only [occursOnlyDoublePrimed, Bool.and_eq_true] at h
    simp [substDoublePrimed, evalSet_substDoublePrimed_update M p α h.1,
      evalSet_substDoublePrimed_update M p β h.2]

theorem SortedFormula.evalSet_substSinglePrimed {F : SortedFrame.{u}} (M : SortedModel F)
    (p : FrameSort × ℕ) (qIdx : ℕ)
    (hq : M.valAt p.1.flip qIdx = galoisAt F.I p.1 (M.valAt p.1 p.2)) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substSinglePrimed p qIdx).evalSet M = φ.evalSet M
  | s', .var _ _ | s', .top _ | s', .bot _ => by cases s' <;> rfl
  | _, .inter φ ψ => by
    simp only [substSinglePrimed, evalSet_inter]
    rw [evalSet_substSinglePrimed M p qIdx hq φ, evalSet_substSinglePrimed M p qIdx hq ψ]
  | _, .union φ ψ => by
    simp only [substSinglePrimed, evalSet_union]
    rw [evalSet_substSinglePrimed M p qIdx hq φ, evalSet_substSinglePrimed M p qIdx hq ψ]
  | .one, .prime φ => by
    by_cases h₁ : ∃ j, φ = .var .dual j
    · rcases h₁ with ⟨j, rfl⟩
      dsimp only [substSinglePrimed]
      split_ifs with heq
      · cases heq; exact hq
      · rfl
    · by_cases h₂ : ∃ j, φ = .prime (.var .one j)
      · rcases h₂ with ⟨j, rfl⟩; rfl
      · rw [substSinglePrimed_prime_one p qIdx φ (fun j h ↦ h₁ ⟨j, h⟩) (fun j h ↦ h₂ ⟨j, h⟩)]
        exact congrArg (polarDual F.I) (evalSet_substSinglePrimed M p qIdx hq φ)
  | .dual, .prime φ => by
    by_cases h₁ : ∃ j, φ = .var .one j
    · rcases h₁ with ⟨j, rfl⟩
      dsimp only [substSinglePrimed]
      split_ifs with heq
      · cases heq; exact hq
      · rfl
    · by_cases h₂ : ∃ j, φ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, rfl⟩; rfl
      · rw [substSinglePrimed_prime_dual p qIdx φ (fun j h ↦ h₁ ⟨j, h⟩) (fun j h ↦ h₂ ⟨j, h⟩)]
        exact congrArg (polarOne F.I) (evalSet_substSinglePrimed M p qIdx hq φ)
  | _, .diaVert α => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α]
  | _, .bboxOne α => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α]
  | _, .boxMinus α => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α]
  | _, .bnegPow β => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq β]
  | _, .odot α η => by
    simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α,
      evalSet_substSinglePrimed M p qIdx hq η]
  | _, .impPow α η => by
    simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α,
      evalSet_substSinglePrimed M p qIdx hq η]
  | _, .diaMinus β => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq β]
  | _, .bboxDual β => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq β]
  | _, .boxVert β => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq β]
  | _, .tdown α => by simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α]
  | _, .tright α β => by
    simp [substSinglePrimed, evalSet_substSinglePrimed M p qIdx hq α,
      evalSet_substSinglePrimed M p qIdx hq β]

/-- Change-of-variables constraint `Q =_{s} P'` identifying variable `(s, lhsIdx)` with the polar
of `(s.flip, rhsIdx)` (`Q` has sort `s`, `P` has sort `s.flip`). -/
@[ext] structure ChangeVarConstraint : Type where
  /-- Sort of `Q` (`= s`, while `P` has sort `s.flip`). -/
  sort : FrameSort
  /-- Index of `Q`. -/
  lhsIdx : ℕ
  /-- Index of `P`. -/
  rhsIdx : ℕ
  deriving DecidableEq, Repr

/-- Left-hand variable `(sort, lhsIdx)` of a change-of-variables constraint. -/
def ChangeVarConstraint.lhsVar (c : ChangeVarConstraint) : FrameSort × ℕ :=
  (c.sort, c.lhsIdx)

/-- Right-hand variable `(sort.flip, rhsIdx)` of a change-of-variables constraint. -/
def ChangeVarConstraint.rhsVar (c : ChangeVarConstraint) : FrameSort × ℕ :=
  (c.sort.flip, c.rhsIdx)

/-- Variables occurring in a `ChangeVarConstraint`. -/
def ChangeVarConstraint.vars (c : ChangeVarConstraint) : Finset (FrameSort × ℕ) :=
  {c.lhsVar, c.rhsVar}

/-- Semantic satisfaction of a change-of-variables constraint `Q =_{sort} P'` in `M`. -/
def ChangeVarConstraint.Holds (c : ChangeVarConstraint) {F : SortedFrame.{u}}
    (M : SortedModel F) : Prop :=
  match c.sort with
  | .one => M.valOne c.lhsIdx = polarDual F.I (M.valDual c.rhsIdx)
  | .dual => M.valDual c.lhsIdx = polarOne F.I (M.valOne c.rhsIdx)

lemma ChangeVarConstraint.holds_one {c : ChangeVarConstraint} (hs : c.sort = .one)
    {F : SortedFrame.{u}} (M : SortedModel F) :
    c.Holds M ↔ M.valOne c.lhsIdx = polarDual F.I (M.valDual c.rhsIdx) := by
  simp [ChangeVarConstraint.Holds, hs]

lemma ChangeVarConstraint.holds_dual {c : ChangeVarConstraint} (hs : c.sort = .dual)
    {F : SortedFrame.{u}} (M : SortedModel F) :
    c.Holds M ↔ M.valDual c.lhsIdx = polarOne F.I (M.valOne c.rhsIdx) := by
  simp [ChangeVarConstraint.Holds, hs]

lemma ChangeVarConstraint.isGaloisAt_lhs (c : ChangeVarConstraint) {F : SortedFrame.{u}}
    {M : SortedModel F} (hc : c.Holds M) :
    IsGaloisAt F.I c.sort (M.valAt c.sort c.lhsIdx) := by
  cases hs : c.sort with
  | one => simp [(c.holds_one hs M).mp hc]
  | dual => simp [(c.holds_dual hs M).mp hc]

/-- Formal system of inequalities `{STB, CVC | ζ ≤_# ξ}` (Equation `\eqref{set of inequalities}`):
`stb` lists variables `(s, i)` constrained by `P'' ≤_s P`, `cvc` lists change-of-variables
equations `Q =_s P'`, and `main` is the main inequality `ζ ≤_sort ξ`. -/
@[ext] structure InequalitySystem (s : FrameSort) : Type where
  /-- Stability constraints `P'' ≤_{s_P} P`. -/
  stb : List (FrameSort × ℕ)
  /-- Change-of-variables constraints `Q =_{s_Q} P'`. -/
  cvc : List ChangeVarConstraint
  /-- Main antecedent formula `ζ`. -/
  ant : SortedFormula s
  /-- Main consequent formula `ξ`. -/
  cons : SortedFormula s
  deriving DecidableEq, Repr

namespace InequalitySystem

/-- Main inequality of `S` viewed as a `SortedSequent`. -/
def mainSequent {s : FrameSort} (S : InequalitySystem s) : SortedSequent s :=
  ⟨S.ant, S.cons⟩

/-- Initial system `{∅, ∅ | φ ≤_s ψ}` built from a `SortedSequent`. -/
def ofSequent {s : FrameSort} (seq : SortedSequent s) : InequalitySystem s :=
  ⟨[], [], seq.ant, seq.cons⟩

/-- Variables occurring in `S.stb`, `S.cvc`, `S.ant`, and `S.cons`. -/
def vars {s : FrameSort} (S : InequalitySystem s) : Finset (FrameSort × ℕ) :=
  S.stb.toFinset ∪ (S.cvc.foldr (fun c acc ↦ c.vars ∪ acc) ∅) ∪ S.ant.vars ∪ S.cons.vars

lemma vars_def {s : FrameSort} (S : InequalitySystem s) :
    S.vars = S.stb.toFinset ∪ (S.cvc.foldr (fun c acc ↦ c.vars ∪ acc) ∅) ∪ S.ant.vars ∪
      S.cons.vars := rfl

lemma mem_vars_stb {s : FrameSort} {S : InequalitySystem s} {p : FrameSort × ℕ}
    (hp : p ∈ S.stb) : p ∈ S.vars := by
  rw [vars_def]
  exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inl (List.mem_toFinset.mpr hp))))))

lemma mem_vars_ant {s : FrameSort} {S : InequalitySystem s} {p : FrameSort × ℕ}
    (hp : p ∈ S.ant.vars) : p ∈ S.vars := by
  rw [vars_def]
  exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hp)))

lemma mem_vars_cons {s : FrameSort} {S : InequalitySystem s} {p : FrameSort × ℕ}
    (hp : p ∈ S.cons.vars) : p ∈ S.vars := by
  rw [vars_def]
  exact Finset.mem_union.mpr (.inr hp)

@[simp] lemma ofSequent_stb {s : FrameSort} (seq : SortedSequent s) :
    (ofSequent seq).stb = [] := rfl

@[simp] lemma ofSequent_cvc {s : FrameSort} (seq : SortedSequent s) :
    (ofSequent seq).cvc = [] := rfl

@[simp] lemma ofSequent_ant {s : FrameSort} (seq : SortedSequent s) :
    (ofSequent seq).ant = seq.ant := rfl

@[simp] lemma ofSequent_cons {s : FrameSort} (seq : SortedSequent s) :
    (ofSequent seq).cons = seq.cons := rfl

lemma mem_cvc_vars {s : FrameSort} {S : InequalitySystem s} {c : ChangeVarConstraint}
    (hc : c ∈ S.cvc) : c.lhsVar ∈ S.vars ∧ c.rhsVar ∈ S.vars := by
  have hfold : ∀ l : List ChangeVarConstraint, c ∈ l →
      c.vars ⊆ l.foldr (fun d acc ↦ d.vars ∪ acc) ∅ := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons d t ih =>
      rcases List.mem_cons.mp hl with rfl | ht
      · exact Finset.subset_union_left
      · exact (ih ht).trans Finset.subset_union_right
  have hmem : c.vars ⊆ S.cvc.foldr (fun d acc ↦ d.vars ∪ acc) ∅ := hfold S.cvc hc
  simp only [vars, Finset.mem_union]
  exact ⟨.inl (.inl (.inr (hmem (by simp [ChangeVarConstraint.vars])))),
    .inl (.inl (.inr (hmem (by simp [ChangeVarConstraint.vars]))))⟩

/-- Variables constrained to be Galois-closed in `S` (occurring in `S.stb` or as the LHS of an
entry in `S.cvc`). -/
def isConstrained {s : FrameSort} (S : InequalitySystem s) (p : FrameSort × ℕ) : Bool :=
  p ∈ S.stb || S.cvc.any (fun c ↦ c.lhsVar == p)

lemma isConstrained_def {s : FrameSort} (S : InequalitySystem s) (p : FrameSort × ℕ) :
    S.isConstrained p = (p ∈ S.stb || S.cvc.any (fun c ↦ c.lhsVar == p)) := rfl

/-- Semantics of `S`'s constraints in `M`: `closureAt ≤ valAt` for `stb`, and `c.Holds M` for
`cvc`. -/
def SatisfiesConstraints {s : FrameSort} (S : InequalitySystem s)
    {F : SortedFrame.{u}} (M : SortedModel F) : Prop :=
  (∀ p ∈ S.stb, closureAt F.I p.1 (M.valAt p.1 p.2) ⊆ M.valAt p.1 p.2) ∧
  (∀ c ∈ S.cvc, c.Holds M)

lemma satisfiesConstraints_iff {s : FrameSort} (S : InequalitySystem s)
    {F : SortedFrame.{u}} (M : SortedModel F) :
    S.SatisfiesConstraints M ↔
      (∀ p ∈ S.stb, closureAt F.I p.1 (M.valAt p.1 p.2) ⊆ M.valAt p.1 p.2) ∧
      (∀ c ∈ S.cvc, c.Holds M) := Iff.rfl

lemma isGaloisAt_of_isConstrained {s : FrameSort} {S : InequalitySystem s}
    {F : SortedFrame.{u}} {M : SortedModel F} (hM : S.SatisfiesConstraints M)
    {p : FrameSort × ℕ} (hp : S.isConstrained p = true) :
    IsGaloisAt F.I p.1 (M.valAt p.1 p.2) := by
  simp only [isConstrained, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hp
  rcases hp with hstb | ⟨c, hc, hcv⟩
  · exact (isGaloisAt_iff).mpr (Set.Subset.antisymm (hM.1 p hstb) (subset_closureAt _))
  · rw [← hcv, ChangeVarConstraint.lhsVar]; exact c.isGaloisAt_lhs (hM.2 c hc)

lemma satisfiesConstraints_update_fresh {s : FrameSort}
    (S : InequalitySystem s) {F : SortedFrame.{u}} (M : SortedModel F)
    {q : FrameSort × ℕ} (hq : q ∉ S.vars) (A : Set (F.carrier q.1)) :
    S.SatisfiesConstraints (M.updateAt q.1 q.2 A) ↔ S.SatisfiesConstraints M := by
  have hstb_ne : ∀ r ∈ S.stb, q ≠ r := fun r hr heq ↦ hq (by simp [vars, heq, hr])
  have hcvc_ne : ∀ c ∈ S.cvc, q ≠ c.lhsVar ∧ q ≠ c.rhsVar := fun c hc ↦
    ⟨fun heq ↦ hq (heq ▸ (mem_cvc_vars hc).1), fun heq ↦ hq (heq ▸ (mem_cvc_vars hc).2)⟩
  have hholds : ∀ c ∈ S.cvc,
      c.Holds (M.updateAt q.1 q.2 A) ↔ c.Holds M := fun c hc ↦ by
    have hne := hcvc_ne c hc
    cases hs : c.sort with
    | one =>
      have hl1 : q ≠ (.one, c.lhsIdx) := by simpa [ChangeVarConstraint.lhsVar, hs] using hne.1
      have hr1 : q ≠ (.dual, c.rhsIdx) := by simpa [ChangeVarConstraint.rhsVar, hs] using hne.2
      have hl : (M.updateAt q.1 q.2 A).valOne c.lhsIdx = M.valOne c.lhsIdx :=
        M.valAt_updateAt_ne hl1 A
      have hr : (M.updateAt q.1 q.2 A).valDual c.rhsIdx = M.valDual c.rhsIdx :=
        M.valAt_updateAt_ne hr1 A
      simp [ChangeVarConstraint.Holds, hs, hl, hr]
    | dual =>
      have hl1 : q ≠ (.dual, c.lhsIdx) := by simpa [ChangeVarConstraint.lhsVar, hs] using hne.1
      have hr1 : q ≠ (.one, c.rhsIdx) := by simpa [ChangeVarConstraint.rhsVar, hs] using hne.2
      have hl : (M.updateAt q.1 q.2 A).valDual c.lhsIdx = M.valDual c.lhsIdx :=
        M.valAt_updateAt_ne hl1 A
      have hr : (M.updateAt q.1 q.2 A).valOne c.rhsIdx = M.valOne c.rhsIdx :=
        M.valAt_updateAt_ne hr1 A
      simp [ChangeVarConstraint.Holds, hs, hl, hr]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun r hr ↦ ?_, fun c hc ↦ (hholds c hc).mp (h₂ c hc)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun r hr ↦ ?_, fun c hc ↦ (hholds c hc).mpr (h₂ c hc)⟩⟩
  · have h0 := h₁ r hr; rwa [M.valAt_updateAt_ne (hstb_ne r hr)] at h0
  · rw [M.valAt_updateAt_ne (hstb_ne r hr)]; exact h₁ r hr

/-- Pointwise equivalence of inequality systems on a frame `F`
(Definition `\label{equivalence of sets of inequalities}`): every model satisfying the constraints
of both `S₁` and `S₂` validates `S₁.mainSequent` iff it validates `S₂.mainSequent`. -/
def Equiv {s : FrameSort} (F : SortedFrame.{u}) (S₁ S₂ : InequalitySystem s) : Prop :=
  ∀ M : SortedModel F,
    S₁.SatisfiesConstraints M → S₂.SatisfiesConstraints M →
      (S₁.mainSequent.ValidInModel M ↔ S₂.mainSequent.ValidInModel M)

lemma equiv_iff {s : FrameSort} (F : SortedFrame.{u}) (S₁ S₂ : InequalitySystem s) :
    Equiv F S₁ S₂ ↔
      ∀ M : SortedModel F,
        S₁.SatisfiesConstraints M → S₂.SatisfiesConstraints M →
          (S₁.mainSequent.ValidInModel M ↔ S₂.mainSequent.ValidInModel M) := Iff.rfl

/-- Frame-validity equivalence of inequality systems on `F`: `S₁` is valid across all
constraint-satisfying models on `F` iff `S₂` is. -/
def FrameEquiv {s : FrameSort} (F : SortedFrame.{u}) (S₁ S₂ : InequalitySystem s) : Prop :=
  (∀ M : SortedModel F, S₁.SatisfiesConstraints M → S₁.mainSequent.ValidInModel M) ↔
  (∀ M : SortedModel F, S₂.SatisfiesConstraints M → S₂.mainSequent.ValidInModel M)

lemma frameEquiv_iff {s : FrameSort} (F : SortedFrame.{u}) (S₁ S₂ : InequalitySystem s) :
    FrameEquiv F S₁ S₂ ↔
      ((∀ M : SortedModel F, S₁.SatisfiesConstraints M → S₁.mainSequent.ValidInModel M) ↔
       (∀ M : SortedModel F, S₂.SatisfiesConstraints M → S₂.mainSequent.ValidInModel M)) := Iff.rfl

/-- Canonical Sahlqvist form (Definition `\label{canonical Sahlqvist form}`): the main inequality
is simple Sahlqvist and every variable constrained in `STB` or as the LHS of `CVC` occurs only
unprimed in `ant` and `cons`. -/
def IsCanonicalSahlqvist {s : FrameSort} (S : InequalitySystem s) : Prop :=
  S.mainSequent.IsSimpleSahlqvist ∧
  (∀ p ∈ S.stb, S.ant.occursUnprimedOnly p = true ∧ S.cons.occursUnprimedOnly p = true) ∧
  (∀ c ∈ S.cvc, S.ant.occursUnprimedOnly c.lhsVar = true ∧
    S.cons.occursUnprimedOnly c.lhsVar = true)

lemma isCanonicalSahlqvist_iff {s : FrameSort} (S : InequalitySystem s) :
    S.IsCanonicalSahlqvist ↔
      S.mainSequent.IsSimpleSahlqvist ∧
      (∀ p ∈ S.stb, S.ant.occursUnprimedOnly p = true ∧ S.cons.occursUnprimedOnly p = true) ∧
      (∀ c ∈ S.cvc, S.ant.occursUnprimedOnly c.lhsVar = true ∧
        S.cons.occursUnprimedOnly c.lhsVar = true) := Iff.rfl

instance {s : FrameSort} (S : InequalitySystem s) : Decidable S.IsCanonicalSahlqvist :=
  inferInstanceAs (Decidable (S.mainSequent.IsSimpleSahlqvist ∧
    (∀ p ∈ S.stb, S.ant.occursUnprimedOnly p = true ∧ S.cons.occursUnprimedOnly p = true) ∧
    (∀ c ∈ S.cvc, S.ant.occursUnprimedOnly c.lhsVar = true ∧
      S.cons.occursUnprimedOnly c.lhsVar = true)))

end InequalitySystem

theorem SortedFormula.onlyOps_substDoublePrimed (allowNeg allowImp : Bool) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substDoublePrimed p).onlyOps allowNeg allowImp = φ.onlyOps allowNeg allowImp
  | s', .var _ _ | s', .top _ | s', .bot _ => by cases s' <;> rfl
  | _, .inter φ ψ => by
    simp only [substDoublePrimed, onlyOps_inter, onlyOps_substDoublePrimed allowNeg allowImp p φ,
      onlyOps_substDoublePrimed allowNeg allowImp p ψ]
  | _, .union φ ψ => by
    simp only [substDoublePrimed, onlyOps_union, onlyOps_substDoublePrimed allowNeg allowImp p φ,
      onlyOps_substDoublePrimed allowNeg allowImp p ψ]
  | .one, .prime φ => by
    by_cases hφ : ∃ j, φ = .prime (.var .one j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs <;> rfl
    · rw [substDoublePrimed_prime_one p φ (fun j h ↦ hφ ⟨j, h⟩)]
      exact (onlyOps_prime allowNeg allowImp (s := .one) _).trans
        ((onlyOps_substDoublePrimed allowNeg allowImp p φ).trans
          (onlyOps_prime allowNeg allowImp (s := .one) φ).symm)
  | .dual, .prime φ => by
    by_cases hφ : ∃ j, φ = .prime (.var .dual j)
    · rcases hφ with ⟨j, rfl⟩
      dsimp only [substDoublePrimed]
      split_ifs <;> rfl
    · rw [substDoublePrimed_prime_dual p φ (fun j h ↦ hφ ⟨j, h⟩)]
      exact (onlyOps_prime allowNeg allowImp (s := .dual) _).trans
        ((onlyOps_substDoublePrimed allowNeg allowImp p φ).trans
          (onlyOps_prime allowNeg allowImp (s := .dual) φ).symm)
  | _, .diaVert α => by
    simp only [substDoublePrimed, onlyOps_diaVert, onlyOps_substDoublePrimed allowNeg allowImp p α]
  | _, .bboxOne α => by
    simp only [substDoublePrimed, onlyOps_bboxOne, onlyOps_substDoublePrimed allowNeg allowImp p α]
  | _, .boxMinus α => by
    simp only [substDoublePrimed, onlyOps_boxMinus,
      onlyOps_substDoublePrimed allowNeg allowImp p α]
  | _, .bnegPow β => by
    simp only [substDoublePrimed, onlyOps_bnegPow, onlyOps_substDoublePrimed allowNeg allowImp p β]
  | _, .odot α η => by
    simp only [substDoublePrimed, onlyOps_odot, onlyOps_substDoublePrimed allowNeg allowImp p α,
      onlyOps_substDoublePrimed allowNeg allowImp p η]
  | _, .impPow α η => by
    simp only [substDoublePrimed, onlyOps_impPow, onlyOps_substDoublePrimed allowNeg allowImp p α,
      onlyOps_substDoublePrimed allowNeg allowImp p η]
  | _, .diaMinus β => by
    simp only [substDoublePrimed, onlyOps_diaMinus,
      onlyOps_substDoublePrimed allowNeg allowImp p β]
  | _, .bboxDual β => by
    simp only [substDoublePrimed, onlyOps_bboxDual,
      onlyOps_substDoublePrimed allowNeg allowImp p β]
  | _, .boxVert β => by
    simp only [substDoublePrimed, onlyOps_boxVert, onlyOps_substDoublePrimed allowNeg allowImp p β]
  | _, .tdown α => by
    simp only [substDoublePrimed, onlyOps_tdown, onlyOps_substDoublePrimed allowNeg allowImp p α]
  | _, .tright α β => by
    simp only [substDoublePrimed, onlyOps_tright, onlyOps_substDoublePrimed allowNeg allowImp p α,
      onlyOps_substDoublePrimed allowNeg allowImp p β]

theorem SortedFormula.onlyOps_substSinglePrimed (allowNeg allowImp : Bool) (p : FrameSort × ℕ)
    (qIdx : ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substSinglePrimed p qIdx).onlyOps allowNeg allowImp = φ.onlyOps allowNeg allowImp
  | s', .var _ _ | s', .top _ | s', .bot _ => by cases s' <;> rfl
  | _, .inter φ ψ => by
    simp only [substSinglePrimed, onlyOps_inter,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx φ,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx ψ]
  | _, .union φ ψ => by
    simp only [substSinglePrimed, onlyOps_union,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx φ,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx ψ]
  | .one, .prime φ => by
    by_cases h₁ : ∃ j, φ = .var .dual j
    · rcases h₁ with ⟨j, rfl⟩
      dsimp only [substSinglePrimed]
      split_ifs <;> rfl
    · by_cases h₂ : ∃ j, φ = .prime (.var .one j)
      · rcases h₂ with ⟨j, rfl⟩; rfl
      · rw [substSinglePrimed_prime_one p qIdx φ (fun j h ↦ h₁ ⟨j, h⟩) (fun j h ↦ h₂ ⟨j, h⟩)]
        exact (onlyOps_prime allowNeg allowImp (s := .one) _).trans
          ((onlyOps_substSinglePrimed allowNeg allowImp p qIdx φ).trans
            (onlyOps_prime allowNeg allowImp (s := .one) φ).symm)
  | .dual, .prime φ => by
    by_cases h₁ : ∃ j, φ = .var .one j
    · rcases h₁ with ⟨j, rfl⟩
      dsimp only [substSinglePrimed]
      split_ifs <;> rfl
    · by_cases h₂ : ∃ j, φ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, rfl⟩; rfl
      · rw [substSinglePrimed_prime_dual p qIdx φ (fun j h ↦ h₁ ⟨j, h⟩) (fun j h ↦ h₂ ⟨j, h⟩)]
        exact (onlyOps_prime allowNeg allowImp (s := .dual) _).trans
          ((onlyOps_substSinglePrimed allowNeg allowImp p qIdx φ).trans
            (onlyOps_prime allowNeg allowImp (s := .dual) φ).symm)
  | _, .diaVert α => by
    simp only [substSinglePrimed, onlyOps_diaVert,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α]
  | _, .bboxOne α => by
    simp only [substSinglePrimed, onlyOps_bboxOne,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α]
  | _, .boxMinus α => by
    simp only [substSinglePrimed, onlyOps_boxMinus,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α]
  | _, .bnegPow β => by
    simp only [substSinglePrimed, onlyOps_bnegPow,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx β]
  | _, .odot α η => by
    simp only [substSinglePrimed, onlyOps_odot,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx η]
  | _, .impPow α η => by
    simp only [substSinglePrimed, onlyOps_impPow,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx η]
  | _, .diaMinus β => by
    simp only [substSinglePrimed, onlyOps_diaMinus,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx β]
  | _, .bboxDual β => by
    simp only [substSinglePrimed, onlyOps_bboxDual,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx β]
  | _, .boxVert β => by
    simp only [substSinglePrimed, onlyOps_boxVert,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx β]
  | _, .tdown α => by
    simp only [substSinglePrimed, onlyOps_tdown,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α]
  | _, .tright α β => by
    simp only [substSinglePrimed, onlyOps_tright,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx α,
      onlyOps_substSinglePrimed allowNeg allowImp p qIdx β]

end InequalitySystemsAndSubstitutions

end Papers.arxiv_2503_12523
