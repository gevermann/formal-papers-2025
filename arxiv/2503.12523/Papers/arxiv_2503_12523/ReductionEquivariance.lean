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

public import Papers.arxiv_2503_12523.ReductionCalculus

/-!
# Alpha-Renaming Equivariance for Sahlqvist Reduction (Section 4.1)

This module proves equivariance of syntactic predicates, rewrites, substitutions, canonical
Sahlqvist form, and `SoundReductionStep` under sort-respecting variable permutations
`f : FrameSort → ℕ ≃ ℕ`. Together with `ReductionTermination.lean`, this supports decidability of
`IsSoundSahlqvist` in `ReductionDecidability.lean` (Lemma `\label{decidable sahlqvist}`) when
fresh-variable choices in `(R6)` are canonicalized.

## Main declarations

- `Papers.arxiv_2503_12523.SortedFormula.renameVars`,
  `Papers.arxiv_2503_12523.ChangeVarConstraint.renameVars`,
  `Papers.arxiv_2503_12523.InequalitySystem.renameVars`:
  sort-respecting variable renaming along `f : FrameSort → ℕ ≃ ℕ`.
- `Papers.arxiv_2503_12523.SortedFormula.mem_vars_renameVars`,
  `Papers.arxiv_2503_12523.InequalitySystem.mem_vars_renameVars`,
  `Papers.arxiv_2503_12523.SortedFormula.renameVars_eq_self`,
  `Papers.arxiv_2503_12523.InequalitySystem.renameVars_eq_self`:
  variable-support equivariance and pointwise identity criteria.
- `Papers.arxiv_2503_12523.InequalitySystem.isCanonicalSahlqvist_renameVars`,
  `Papers.arxiv_2503_12523.SoundReductionStep.renameVars`:
  invariance of `IsCanonicalSahlqvist` and equivariance of `SoundReductionStep`.

## Source correspondence

- `main.tex`: Section 4.1 (`\label{decidable sahlqvist}`,
  fresh-variable invariance for rule `(R6)`).

## Formalization Notes

None in the equivariance results of this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section Equivariance

/-- Sort-respecting variable renaming of a `SortedFormula`. -/
def SortedFormula.renameVars (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort}, SortedFormula s → SortedFormula s
  | _, .var s' i => .var s' (f s' i)
  | _, .top s' => .top s'
  | _, .bot s' => .bot s'
  | _, .inter a b => .inter (a.renameVars f) (b.renameVars f)
  | _, .union a b => .union (a.renameVars f) (b.renameVars f)
  | _, .prime a => .prime (a.renameVars f)
  | _, .diaVert a => .diaVert (a.renameVars f)
  | _, .bboxOne a => .bboxOne (a.renameVars f)
  | _, .boxMinus a => .boxMinus (a.renameVars f)
  | _, .bnegPow a => .bnegPow (a.renameVars f)
  | _, .odot a b => .odot (a.renameVars f) (b.renameVars f)
  | _, .impPow a b => .impPow (a.renameVars f) (b.renameVars f)
  | _, .diaMinus a => .diaMinus (a.renameVars f)
  | _, .bboxDual a => .bboxDual (a.renameVars f)
  | _, .boxVert a => .boxVert (a.renameVars f)
  | _, .tdown a => .tdown (a.renameVars f)
  | _, .tright a b => .tright (a.renameVars f) (b.renameVars f)

/-- Sort-respecting variable renaming of a `ChangeVarConstraint`. -/
def ChangeVarConstraint.renameVars (f : FrameSort → ℕ ≃ ℕ) (c : ChangeVarConstraint) :
    ChangeVarConstraint :=
  ⟨c.sort, f c.sort c.lhsIdx, f c.sort.flip c.rhsIdx⟩

/-- Sort-respecting variable renaming of an `InequalitySystem`. -/
def InequalitySystem.renameVars (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    (S : InequalitySystem s) : InequalitySystem s where
  stb := S.stb.map fun p ↦ (p.1, f p.1 p.2)
  cvc := S.cvc.map (·.renameVars f)
  ant := S.ant.renameVars f
  cons := S.cons.renameVars f

lemma SortedFormula.mem_vars_renameVars (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (p.1, f p.1 p.2) ∈ (φ.renameVars f).vars ↔ p ∈ φ.vars
  | s', .var _ i => by
    rcases p with ⟨sp, ip⟩
    simp only [renameVars, vars, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, (f _).injective h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, congrArg (f _) h2⟩
  | _, .top _ | _, .bot _ => by simp [renameVars]
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b => by
    simp [renameVars, Finset.mem_union, mem_vars_renameVars f p a, mem_vars_renameVars f p b]
  | _, .prime a | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a => mem_vars_renameVars f p a

private lemma pair_inj_renameVars (f : FrameSort → ℕ ≃ ℕ) (p q : FrameSort × ℕ) :
    (p.1, f p.1 p.2) = (q.1, f q.1 q.2) ↔ p = q := by
  rcases p with ⟨sp, ip⟩; rcases q with ⟨sq, iq⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; cases h1; exact ⟨rfl, (f _).injective h2⟩
  · rintro ⟨h1, h2⟩; cases h1; exact ⟨rfl, congrArg (f _) h2⟩

private lemma cvc_mem_vars_renameVars (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ)
    (c : ChangeVarConstraint) :
    (p.1, f p.1 p.2) ∈ (c.renameVars f).vars ↔ p ∈ c.vars := by
  change (p.1, f p.1 p.2) ∈ ({(c.lhsVar.1, f c.lhsVar.1 c.lhsVar.2),
      (c.rhsVar.1, f c.rhsVar.1 c.rhsVar.2)} : Finset (FrameSort × ℕ)) ↔
    p ∈ ({c.lhsVar, c.rhsVar} : Finset (FrameSort × ℕ))
  simp only [Finset.mem_insert, Finset.mem_singleton, pair_inj_renameVars]

lemma InequalitySystem.mem_vars_renameVars (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    (S : InequalitySystem s) (p : FrameSort × ℕ) :
    (p.1, f p.1 p.2) ∈ (S.renameVars f).vars ↔ p ∈ S.vars := by
  rw [InequalitySystem.vars_def, InequalitySystem.vars_def]
  change (p.1, f p.1 p.2) ∈ (S.stb.map fun q ↦ (q.1, f q.1 q.2)).toFinset ∪
      ((S.cvc.map (·.renameVars f)).foldr (fun c acc ↦ c.vars ∪ acc) ∅) ∪
      (S.ant.renameVars f).vars ∪ (S.cons.renameVars f).vars ↔ _
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_map,
    SortedFormula.mem_vars_renameVars, pair_inj_renameVars]
  have hstb : (∃ q ∈ S.stb, q = p) ↔ p ∈ S.stb :=
    ⟨fun ⟨_, hq, h⟩ ↦ h ▸ hq, fun h ↦ ⟨p, h, rfl⟩⟩
  have hcvc : (p.1, f p.1 p.2) ∈
        (S.cvc.map (·.renameVars f)).foldr (fun c acc ↦ c.vars ∪ acc) ∅ ↔
      p ∈ S.cvc.foldr (fun c acc ↦ c.vars ∪ acc) ∅ := by
    induction S.cvc with
    | nil => simp
    | cons d t ih =>
      simp only [List.map_cons, List.foldr_cons, Finset.mem_union, cvc_mem_vars_renameVars, ih]
  rw [hstb, hcvc]

lemma SortedFormula.renameVars_eq_self {f : FrameSort → ℕ ≃ ℕ} :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (∀ p ∈ φ.vars, f p.1 p.2 = p.2) → φ.renameVars f = φ
  | s', .var _ i, h => by
    have h0 := h (s', i) (by simp)
    change SortedFormula.var s' (f s' i) = .var s' i
    rw [h0]
  | _, .top _, _ | _, .bot _, _ => rfl
  | _, .inter a b, h => congrArg₂ SortedFormula.inter
      (a.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inl hp)))
      (b.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inr hp)))
  | _, .union a b, h => congrArg₂ SortedFormula.union
      (a.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inl hp)))
      (b.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inr hp)))
  | _, .odot a b, h => congrArg₂ SortedFormula.odot
      (a.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inl hp)))
      (b.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inr hp)))
  | _, .impPow a b, h => congrArg₂ SortedFormula.impPow
      (a.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inl hp)))
      (b.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inr hp)))
  | _, .tright a b, h => congrArg₂ SortedFormula.tright
      (a.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inl hp)))
      (b.renameVars_eq_self fun p hp ↦ h p (Finset.mem_union.mpr (.inr hp)))
  | _, .prime a, h => congrArg SortedFormula.prime (a.renameVars_eq_self h)
  | _, .diaVert a, h => congrArg SortedFormula.diaVert (a.renameVars_eq_self h)
  | _, .bboxOne a, h => congrArg SortedFormula.bboxOne (a.renameVars_eq_self h)
  | _, .boxMinus a, h => congrArg SortedFormula.boxMinus (a.renameVars_eq_self h)
  | _, .bnegPow a, h => congrArg SortedFormula.bnegPow (a.renameVars_eq_self h)
  | _, .diaMinus a, h => congrArg SortedFormula.diaMinus (a.renameVars_eq_self h)
  | _, .bboxDual a, h => congrArg SortedFormula.bboxDual (a.renameVars_eq_self h)
  | _, .boxVert a, h => congrArg SortedFormula.boxVert (a.renameVars_eq_self h)
  | _, .tdown a, h => congrArg SortedFormula.tdown (a.renameVars_eq_self h)

private lemma list_map_eq_self {α : Type*} (g : α → α) (l : List α)
    (h : ∀ x ∈ l, g x = x) : l.map g = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons]
    exact congrArg₂ List.cons (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

lemma InequalitySystem.renameVars_eq_self {f : FrameSort → ℕ ≃ ℕ} {s : FrameSort}
    (S : InequalitySystem s) (h : ∀ p ∈ S.vars, f p.1 p.2 = p.2) :
    S.renameVars f = S := by
  ext1
  · exact list_map_eq_self _ S.stb fun p hp ↦
      Prod.ext rfl (h p (InequalitySystem.mem_vars_stb hp))
  · exact list_map_eq_self _ S.cvc fun c hc ↦ by
      have hcv := InequalitySystem.mem_cvc_vars (S := S) hc
      have hl : f c.sort c.lhsIdx = c.lhsIdx := h c.lhsVar hcv.1
      have hr : f c.sort.flip c.rhsIdx = c.rhsIdx := h c.rhsVar hcv.2
      dsimp only [ChangeVarConstraint.renameVars]
      rw [hl, hr]
  · exact S.ant.renameVars_eq_self fun p hp ↦ h p (InequalitySystem.mem_vars_ant hp)
  · exact S.cons.renameVars_eq_self fun p hp ↦ h p (InequalitySystem.mem_vars_cons hp)

private lemma renameVars_isImpFree (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s), (φ.renameVars f).isImpFree = φ.isImpFree
  | _, .var _ _ | _, .top _ | _, .bot _ | _, .impPow _ _ => rfl
  | _, .inter a b | _, .union a b | _, .odot a b | _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_isImpFree f a) (renameVars_isImpFree f b)
  | _, .prime a | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a => renameVars_isImpFree f a

private lemma renameVars_hasPolarity (f : FrameSort → ℕ ≃ ℕ) :
    ∀ (pos : Bool) {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).hasPolarity pos = φ.hasPolarity pos
  | _, _, .var _ _ | _, _, .top _ | _, _, .bot _ => rfl
  | pos, _, .inter a b | pos, _, .union a b | pos, _, .odot a b | pos, _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_hasPolarity f pos a) (renameVars_hasPolarity f pos b)
  | pos, _, .impPow a b =>
    congrArg₂ (· && ·) (renameVars_hasPolarity f (!pos) a) (renameVars_hasPolarity f pos b)
  | pos, _, .prime a => renameVars_hasPolarity f (!pos) a
  | pos, _, .diaVert a | pos, _, .bboxOne a | pos, _, .boxMinus a | pos, _, .bnegPow a
  | pos, _, .diaMinus a | pos, _, .bboxDual a | pos, _, .boxVert a | pos, _, .tdown a =>
    renameVars_hasPolarity f pos a

private lemma renameVars_isBoxedAtom (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s), (φ.renameVars f).isBoxedAtom = φ.isBoxedAtom
  | _, .var _ _ | _, .top _ | _, .bot _ | _, .inter _ _ | _, .union _ _
  | _, .prime _ | _, .diaVert _ | _, .odot _ _ | _, .impPow _ _
  | _, .diaMinus _ | _, .tdown _ | _, .tright _ _ => rfl
  | _, .boxMinus a | _, .bnegPow a | _, .boxVert a | _, .bboxOne a | _, .bboxDual a =>
    renameVars_isBoxedAtom f a

private lemma renameVars_isSimpleAntecedent (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).isSimpleAntecedent = φ.isSimpleAntecedent
  | _, .var _ _ | _, .top _ | _, .bot _ | _, .union _ _ | _, .prime _ | _, .impPow _ _ => rfl
  | _, .inter a b | _, .odot a b | _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_isSimpleAntecedent f a) (renameVars_isSimpleAntecedent f b)
  | _, .diaVert a | _, .diaMinus a | _, .tdown a => renameVars_isSimpleAntecedent f a
  | _, .boxMinus a | _, .bnegPow a | _, .boxVert a | _, .bboxOne a | _, .bboxDual a =>
    renameVars_isBoxedAtom f a

private lemma renameVars_isPrimedInter (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s), (φ.renameVars f).isPrimedInter = φ.isPrimedInter
  | _, .prime _ => rfl
  | _, .inter a b =>
    congrArg₂ (· && ·) (renameVars_isPrimedInter f a) (renameVars_isPrimedInter f b)
  | _, .var _ _ | _, .top _ | _, .bot _ | _, .union _ _ | _, .diaVert _ | _, .bboxOne _
  | _, .boxMinus _ | _, .bnegPow _ | _, .odot _ _ | _, .impPow _ _
  | _, .diaMinus _ | _, .bboxDual _ | _, .boxVert _ | _, .tdown _ | _, .tright _ _ => rfl

private lemma bne_renameVars (f : FrameSort → ℕ ≃ ℕ) (s' : FrameSort) (i : ℕ)
    (p : FrameSort × ℕ) :
    ((s', f s' i) != (p.1, f p.1 p.2)) = ((s', i) != p) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, show ((s', f s' i) = (p.1, f p.1 p.2)) ↔ ((s', i) = p) from
    pair_inj_renameVars f (s', i) p]

private lemma renameVars_ne_var_one (f : FrameSort → ℕ ≃ ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) → ∀ j, φ.renameVars f ≠ .var .one j
  | .var .one k, h, _ => absurd rfl (h k)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .prime _, _, _ | .diaVert _, _, _ | .bboxOne _, _, _ | .boxMinus _, _, _
  | .bnegPow _, _, _ | .odot _ _, _, _ | .impPow _ _, _, _ => fun h' ↦ by cases h'

private lemma renameVars_ne_var_dual (f : FrameSort → ℕ ≃ ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) → ∀ j, φ.renameVars f ≠ .var .dual j
  | .var .dual k, h, _ => absurd rfl (h k)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .prime _, _, _ | .diaMinus _, _, _ | .bboxDual _, _, _ | .boxVert _, _, _
  | .tdown _, _, _ | .tright _ _, _, _ => fun h' ↦ by cases h'

private lemma renameVars_ne_prime_var_one (f : FrameSort → ℕ ≃ ℕ) :
    ∀ (φ : SortedFormula .dual),
      (∀ j, φ ≠ .prime (.var .one j)) → ∀ j, φ.renameVars f ≠ .prime (.var .one j)
  | .prime (.var .one k), h, _ => absurd rfl (h k)
  | .var _ _, _, _ | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _
  | .union _ _, _, _ | .diaMinus _, _, _ | .bboxDual _, _, _
  | .boxVert _, _, _ | .tdown _, _, _ | .tright _ _, _, _
  | .prime (.top _), _, _ | .prime (.bot _), _, _ | .prime (.inter _ _), _, _
  | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaVert _), _, _ | .prime (.bboxOne _), _, _
  | .prime (.boxMinus _), _, _ | .prime (.bnegPow _), _, _
  | .prime (.odot _ _), _, _ | .prime (.impPow _ _), _, _ => fun h' ↦ by cases h'

private lemma renameVars_ne_prime_var_dual (f : FrameSort → ℕ ≃ ℕ) :
    ∀ (φ : SortedFormula .one),
      (∀ j, φ ≠ .prime (.var .dual j)) → ∀ j, φ.renameVars f ≠ .prime (.var .dual j)
  | .prime (.var .dual k), h, _ => absurd rfl (h k)
  | .var _ _, _, _ | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _
  | .union _ _, _, _ | .diaVert _, _, _ | .bboxOne _, _, _
  | .boxMinus _, _, _ | .bnegPow _, _, _ | .odot _ _, _, _
  | .impPow _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaMinus _), _, _ | .prime (.bboxDual _), _, _
  | .prime (.boxVert _), _, _ | .prime (.tdown _), _, _
  | .prime (.tright _ _), _, _ => fun h' ↦ by cases h'

private lemma substDoublePrimed_prime_one_aux (p : FrameSort × ℕ) :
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

private lemma substDoublePrimed_prime_dual_aux (p : FrameSort × ℕ) :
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

private lemma occursOnlyDoublePrimed_prime_one_aux (p : FrameSort × ℕ) :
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

private lemma occursOnlyDoublePrimed_prime_dual_aux (p : FrameSort × ℕ) :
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

private lemma substSinglePrimed_prime_one_aux (p : FrameSort × ℕ) (qIdx : ℕ) :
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

private lemma substSinglePrimed_prime_dual_aux (p : FrameSort × ℕ) (qIdx : ℕ) :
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

private lemma occursOnlySinglePrimed_prime_one_aux (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) → (∀ j, φ ≠ .prime (.var .one j)) →
      (SortedFormula.prime (s := .one) φ).occursOnlySinglePrimed p =
        φ.occursOnlySinglePrimed p
  | .var .dual j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .one j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaMinus _, _, _ | .bboxDual _, _, _ | .boxVert _, _, _ | .tdown _, _, _
  | .tright _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaVert _), _, _ | .prime (.bboxOne _), _, _ | .prime (.boxMinus _), _, _
  | .prime (.bnegPow _), _, _ | .prime (.odot _ _), _, _ | .prime (.impPow _ _), _, _ => rfl

private lemma occursOnlySinglePrimed_prime_dual_aux (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) → (∀ j, φ ≠ .prime (.var .dual j)) →
      (SortedFormula.prime (s := .dual) φ).occursOnlySinglePrimed p =
        φ.occursOnlySinglePrimed p
  | .var .one j, h₁, _ => absurd rfl (h₁ j)
  | .prime (.var .dual j), _, h₂ => absurd rfl (h₂ j)
  | .top _, _, _ | .bot _, _, _ | .inter _ _, _, _ | .union _ _, _, _
  | .diaVert _, _, _ | .bboxOne _, _, _ | .boxMinus _, _, _ | .bnegPow _, _, _
  | .odot _ _, _, _ | .impPow _ _, _, _ | .prime (.top _), _, _ | .prime (.bot _), _, _
  | .prime (.inter _ _), _, _ | .prime (.union _ _), _, _ | .prime (.prime _), _, _
  | .prime (.diaMinus _), _, _ | .prime (.bboxDual _), _, _ | .prime (.boxVert _), _, _
  | .prime (.tdown _), _, _ | .prime (.tright _ _), _, _ => rfl

private lemma occursUnprimedOnly_prime_one_aux (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .dual), (∀ j, φ ≠ .var .dual j) →
      (SortedFormula.prime (s := .one) φ).occursUnprimedOnly p = φ.occursUnprimedOnly p
  | .var .dual j, h => absurd rfl (h j)
  | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _ | .prime _, _
  | .diaMinus _, _ | .bboxDual _, _ | .boxVert _, _ | .tdown _, _ | .tright _ _, _ => rfl

private lemma occursUnprimedOnly_prime_dual_aux (p : FrameSort × ℕ) :
    ∀ (φ : SortedFormula .one), (∀ j, φ ≠ .var .one j) →
      (SortedFormula.prime (s := .dual) φ).occursUnprimedOnly p = φ.occursUnprimedOnly p
  | .var .one j, h => absurd rfl (h j)
  | .top _, _ | .bot _, _ | .inter _ _, _ | .union _ _, _ | .prime _, _
  | .diaVert _, _ | .bboxOne _, _ | .boxMinus _, _ | .bnegPow _, _
  | .odot _ _, _ | .impPow _ _, _ => rfl

private lemma renameVars_occursOnlyDoublePrimed (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).occursOnlyDoublePrimed (p.1, f p.1 p.2) =
        φ.occursOnlyDoublePrimed p
  | s', .var _ i => bne_renameVars f s' i p
  | _, .top _ | _, .bot _ => rfl
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_occursOnlyDoublePrimed f p a)
      (renameVars_occursOnlyDoublePrimed f p b)
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases ha : ∃ j, a₀ = .prime (.var .one j)
    · rcases ha with ⟨j, hj⟩; have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq; rfl
    · have hne : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ ha ⟨j, h⟩
      have hne' := renameVars_ne_prime_var_one f a₀ hne
      change (SortedFormula.prime (s := .one) (a₀.renameVars f)).occursOnlyDoublePrimed
          (p.1, f p.1 p.2) =
        (SortedFormula.prime (s := .one) a₀).occursOnlyDoublePrimed p
      rw [occursOnlyDoublePrimed_prime_one_aux _ _ hne',
        occursOnlyDoublePrimed_prime_one_aux _ _ hne]
      exact renameVars_occursOnlyDoublePrimed f p a₀
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases hb : ∃ j, b₀ = .prime (.var .dual j)
    · rcases hb with ⟨j, hj⟩; have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq; rfl
    · have hne : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ hb ⟨j, h⟩
      have hne' := renameVars_ne_prime_var_dual f b₀ hne
      change (SortedFormula.prime (s := .dual) (b₀.renameVars f)).occursOnlyDoublePrimed
          (p.1, f p.1 p.2) =
        (SortedFormula.prime (s := .dual) b₀).occursOnlyDoublePrimed p
      rw [occursOnlyDoublePrimed_prime_dual_aux _ _ hne',
        occursOnlyDoublePrimed_prime_dual_aux _ _ hne]
      exact renameVars_occursOnlyDoublePrimed f p b₀
  | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a =>
    renameVars_occursOnlyDoublePrimed f p a

private lemma renameVars_substDoublePrimed (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substDoublePrimed p).renameVars f =
        (φ.renameVars f).substDoublePrimed (p.1, f p.1 p.2)
  | _, .var _ _ | _, .top _ | _, .bot _ => rfl
  | _, .inter a b => congrArg₂ SortedFormula.inter (renameVars_substDoublePrimed f p a)
      (renameVars_substDoublePrimed f p b)
  | _, .union a b => congrArg₂ SortedFormula.union (renameVars_substDoublePrimed f p a)
      (renameVars_substDoublePrimed f p b)
  | _, .odot a b => congrArg₂ SortedFormula.odot (renameVars_substDoublePrimed f p a)
      (renameVars_substDoublePrimed f p b)
  | _, .impPow a b => congrArg₂ SortedFormula.impPow (renameVars_substDoublePrimed f p a)
      (renameVars_substDoublePrimed f p b)
  | _, .tright a b => congrArg₂ SortedFormula.tright (renameVars_substDoublePrimed f p a)
      (renameVars_substDoublePrimed f p b)
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases ha : ∃ j, a₀ = .prime (.var .one j)
    · rcases ha with ⟨j, hj⟩
      have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq
      change (if (.one, j) = p then SortedFormula.var .one j
          else .prime (s := .one) (.prime (.var .one j))).renameVars f =
        if (.one, f .one j) = (p.1, f p.1 p.2) then .var .one (f .one j)
        else .prime (s := .one) (.prime (.var .one (f .one j)))
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd ((pair_inj_renameVars f (.one, j) p).mpr h1) h2
      · exact absurd ((pair_inj_renameVars f (.one, j) p).mp h3) h1
      · rfl
    · have hne : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ ha ⟨j, h⟩
      have hne' := renameVars_ne_prime_var_one f a₀ hne
      change ((SortedFormula.prime (s := .one) a₀).substDoublePrimed p).renameVars f =
        (SortedFormula.prime (s := .one) (a₀.renameVars f)).substDoublePrimed (p.1, f p.1 p.2)
      rw [substDoublePrimed_prime_one_aux _ _ hne, substDoublePrimed_prime_one_aux _ _ hne']
      exact congrArg SortedFormula.prime (renameVars_substDoublePrimed f p a₀)
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases hb : ∃ j, b₀ = .prime (.var .dual j)
    · rcases hb with ⟨j, hj⟩
      have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq
      change (if (.dual, j) = p then SortedFormula.var .dual j
          else .prime (s := .dual) (.prime (.var .dual j))).renameVars f =
        if (.dual, f .dual j) = (p.1, f p.1 p.2) then .var .dual (f .dual j)
        else .prime (s := .dual) (.prime (.var .dual (f .dual j)))
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd ((pair_inj_renameVars f (.dual, j) p).mpr h1) h2
      · exact absurd ((pair_inj_renameVars f (.dual, j) p).mp h3) h1
      · rfl
    · have hne : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ hb ⟨j, h⟩
      have hne' := renameVars_ne_prime_var_dual f b₀ hne
      change ((SortedFormula.prime (s := .dual) b₀).substDoublePrimed p).renameVars f =
        (SortedFormula.prime (s := .dual) (b₀.renameVars f)).substDoublePrimed (p.1, f p.1 p.2)
      rw [substDoublePrimed_prime_dual_aux _ _ hne, substDoublePrimed_prime_dual_aux _ _ hne']
      exact congrArg SortedFormula.prime (renameVars_substDoublePrimed f p b₀)
  | _, .diaVert a => congrArg SortedFormula.diaVert (renameVars_substDoublePrimed f p a)
  | _, .bboxOne a => congrArg SortedFormula.bboxOne (renameVars_substDoublePrimed f p a)
  | _, .boxMinus a => congrArg SortedFormula.boxMinus (renameVars_substDoublePrimed f p a)
  | _, .bnegPow a => congrArg SortedFormula.bnegPow (renameVars_substDoublePrimed f p a)
  | _, .diaMinus a => congrArg SortedFormula.diaMinus (renameVars_substDoublePrimed f p a)
  | _, .bboxDual a => congrArg SortedFormula.bboxDual (renameVars_substDoublePrimed f p a)
  | _, .boxVert a => congrArg SortedFormula.boxVert (renameVars_substDoublePrimed f p a)
  | _, .tdown a => congrArg SortedFormula.tdown (renameVars_substDoublePrimed f p a)

private lemma renameVars_occursOnlySinglePrimed (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).occursOnlySinglePrimed (p.1, f p.1 p.2) =
        φ.occursOnlySinglePrimed p
  | s', .var _ i => bne_renameVars f s' i p
  | _, .top _ | _, .bot _ => rfl
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_occursOnlySinglePrimed f p a)
      (renameVars_occursOnlySinglePrimed f p b)
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases h₁ : ∃ j, a₀ = .var .dual j
    · rcases h₁ with ⟨j, hj⟩; have ha_eq : a = .var .dual j := hj; subst ha_eq; rfl
    · by_cases h₂ : ∃ j, a₀ = .prime (.var .one j)
      · rcases h₂ with ⟨j, hj⟩; have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq
        exact bne_renameVars f .one j p
      · have hn₁ : ∀ j, a₀ ≠ .var .dual j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ h₂ ⟨j, h⟩
        have hn₁' := renameVars_ne_var_dual f a₀ hn₁
        have hn₂' := renameVars_ne_prime_var_one f a₀ hn₂
        change (SortedFormula.prime (s := .one) (a₀.renameVars f)).occursOnlySinglePrimed
            (p.1, f p.1 p.2) =
          (SortedFormula.prime (s := .one) a₀).occursOnlySinglePrimed p
        rw [occursOnlySinglePrimed_prime_one_aux _ _ hn₁' hn₂',
          occursOnlySinglePrimed_prime_one_aux _ _ hn₁ hn₂]
        exact renameVars_occursOnlySinglePrimed f p a₀
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases h₁ : ∃ j, b₀ = .var .one j
    · rcases h₁ with ⟨j, hj⟩; have hb_eq : b = .var .one j := hj; subst hb_eq; rfl
    · by_cases h₂ : ∃ j, b₀ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, hj⟩; have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq
        exact bne_renameVars f .dual j p
      · have hn₁ : ∀ j, b₀ ≠ .var .one j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ h₂ ⟨j, h⟩
        have hn₁' := renameVars_ne_var_one f b₀ hn₁
        have hn₂' := renameVars_ne_prime_var_dual f b₀ hn₂
        change (SortedFormula.prime (s := .dual) (b₀.renameVars f)).occursOnlySinglePrimed
            (p.1, f p.1 p.2) =
          (SortedFormula.prime (s := .dual) b₀).occursOnlySinglePrimed p
        rw [occursOnlySinglePrimed_prime_dual_aux _ _ hn₁' hn₂',
          occursOnlySinglePrimed_prime_dual_aux _ _ hn₁ hn₂]
        exact renameVars_occursOnlySinglePrimed f p b₀
  | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a =>
    renameVars_occursOnlySinglePrimed f p a

lemma SortedFormula.renameVars_substSinglePrimed (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ)
    (qIdx : ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substSinglePrimed p qIdx).renameVars f =
        (φ.renameVars f).substSinglePrimed (p.1, f p.1 p.2) (f p.1.flip qIdx)
  | _, .var _ _ | _, .top _ | _, .bot _ => rfl
  | _, .inter a b => congrArg₂ SortedFormula.inter
      (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
      (SortedFormula.renameVars_substSinglePrimed f p qIdx b)
  | _, .union a b => congrArg₂ SortedFormula.union
      (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
      (SortedFormula.renameVars_substSinglePrimed f p qIdx b)
  | _, .odot a b => congrArg₂ SortedFormula.odot
      (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
      (SortedFormula.renameVars_substSinglePrimed f p qIdx b)
  | _, .impPow a b => congrArg₂ SortedFormula.impPow
      (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
      (SortedFormula.renameVars_substSinglePrimed f p qIdx b)
  | _, .tright a b => congrArg₂ SortedFormula.tright
      (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
      (SortedFormula.renameVars_substSinglePrimed f p qIdx b)
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases h₁ : ∃ j, a₀ = .var .dual j
    · rcases h₁ with ⟨j, hj⟩; have ha_eq : a = .var .dual j := hj; subst ha_eq
      change (if (.dual, j) = p then SortedFormula.var .one qIdx
          else .prime (.var .dual j)).renameVars f =
        if (.dual, f .dual j) = (p.1, f p.1 p.2) then .var .one (f p.1.flip qIdx)
        else .prime (.var .dual (f .dual j))
      split_ifs with heq1 heq2 heq3
      · have hp1 : p.1 = .dual := (congrArg Prod.fst heq1).symm
        change SortedFormula.var .one (f .one qIdx) = SortedFormula.var .one (f p.1.flip qIdx)
        rw [hp1]; rfl
      · exact absurd ((pair_inj_renameVars f (.dual, j) p).mpr heq1) heq2
      · exact absurd ((pair_inj_renameVars f (.dual, j) p).mp heq3) heq1
      · rfl
    · by_cases h₂ : ∃ j, a₀ = .prime (.var .one j)
      · rcases h₂ with ⟨j, hj⟩; have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq; rfl
      · have hn₁ : ∀ j, a₀ ≠ .var .dual j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ h₂ ⟨j, h⟩
        have hn₁' := renameVars_ne_var_dual f a₀ hn₁
        have hn₂' := renameVars_ne_prime_var_one f a₀ hn₂
        change ((SortedFormula.prime (s := .one) a₀).substSinglePrimed p qIdx).renameVars f =
          (SortedFormula.prime (s := .one) (a₀.renameVars f)).substSinglePrimed
            (p.1, f p.1 p.2) (f p.1.flip qIdx)
        rw [substSinglePrimed_prime_one_aux _ _ _ hn₁ hn₂,
          substSinglePrimed_prime_one_aux _ _ _ hn₁' hn₂']
        exact congrArg SortedFormula.prime (SortedFormula.renameVars_substSinglePrimed f p qIdx a₀)
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases h₁ : ∃ j, b₀ = .var .one j
    · rcases h₁ with ⟨j, hj⟩; have hb_eq : b = .var .one j := hj; subst hb_eq
      change (if (.one, j) = p then SortedFormula.var .dual qIdx
          else .prime (.var .one j)).renameVars f =
        if (.one, f .one j) = (p.1, f p.1 p.2) then .var .dual (f p.1.flip qIdx)
        else .prime (.var .one (f .one j))
      split_ifs with heq1 heq2 heq3
      · have hp1 : p.1 = .one := (congrArg Prod.fst heq1).symm
        change SortedFormula.var .dual (f .dual qIdx) = SortedFormula.var .dual (f p.1.flip qIdx)
        rw [hp1]; rfl
      · exact absurd ((pair_inj_renameVars f (.one, j) p).mpr heq1) heq2
      · exact absurd ((pair_inj_renameVars f (.one, j) p).mp heq3) heq1
      · rfl
    · by_cases h₂ : ∃ j, b₀ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, hj⟩; have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq; rfl
      · have hn₁ : ∀ j, b₀ ≠ .var .one j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ h₂ ⟨j, h⟩
        have hn₁' := renameVars_ne_var_one f b₀ hn₁
        have hn₂' := renameVars_ne_prime_var_dual f b₀ hn₂
        change ((SortedFormula.prime (s := .dual) b₀).substSinglePrimed p qIdx).renameVars f =
          (SortedFormula.prime (s := .dual) (b₀.renameVars f)).substSinglePrimed
            (p.1, f p.1 p.2) (f p.1.flip qIdx)
        rw [substSinglePrimed_prime_dual_aux _ _ _ hn₁ hn₂,
          substSinglePrimed_prime_dual_aux _ _ _ hn₁' hn₂']
        exact congrArg SortedFormula.prime (SortedFormula.renameVars_substSinglePrimed f p qIdx b₀)
  | _, .diaVert a =>
    congrArg SortedFormula.diaVert (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .bboxOne a =>
    congrArg SortedFormula.bboxOne (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .boxMinus a =>
    congrArg SortedFormula.boxMinus (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .bnegPow a =>
    congrArg SortedFormula.bnegPow (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .diaMinus a =>
    congrArg SortedFormula.diaMinus (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .bboxDual a =>
    congrArg SortedFormula.bboxDual (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .boxVert a =>
    congrArg SortedFormula.boxVert (SortedFormula.renameVars_substSinglePrimed f p qIdx a)
  | _, .tdown a =>
    congrArg SortedFormula.tdown (SortedFormula.renameVars_substSinglePrimed f p qIdx a)

private lemma renameVars_occursUnprimedOnly (f : FrameSort → ℕ ≃ ℕ) (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).occursUnprimedOnly (p.1, f p.1 p.2) = φ.occursUnprimedOnly p
  | _, .var _ _ | _, .top _ | _, .bot _ => rfl
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b =>
    congrArg₂ (· && ·) (renameVars_occursUnprimedOnly f p a) (renameVars_occursUnprimedOnly f p b)
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases h : ∃ j, a₀ = .var .dual j
    · rcases h with ⟨j, hj⟩; have ha_eq : a = .var .dual j := hj; subst ha_eq
      exact bne_renameVars f .dual j p
    · have hn : ∀ j, a₀ ≠ .var .dual j := fun j h0 ↦ h ⟨j, h0⟩
      have hn' := renameVars_ne_var_dual f a₀ hn
      change (SortedFormula.prime (s := .one) (a₀.renameVars f)).occursUnprimedOnly
          (p.1, f p.1 p.2) =
        (SortedFormula.prime (s := .one) a₀).occursUnprimedOnly p
      rw [occursUnprimedOnly_prime_one_aux _ _ hn', occursUnprimedOnly_prime_one_aux _ _ hn]
      exact renameVars_occursUnprimedOnly f p a₀
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases h : ∃ j, b₀ = .var .one j
    · rcases h with ⟨j, hj⟩; have hb_eq : b = .var .one j := hj; subst hb_eq
      exact bne_renameVars f .one j p
    · have hn : ∀ j, b₀ ≠ .var .one j := fun j h0 ↦ h ⟨j, h0⟩
      have hn' := renameVars_ne_var_one f b₀ hn
      change (SortedFormula.prime (s := .dual) (b₀.renameVars f)).occursUnprimedOnly
          (p.1, f p.1 p.2) =
        (SortedFormula.prime (s := .dual) b₀).occursUnprimedOnly p
      rw [occursUnprimedOnly_prime_dual_aux _ _ hn', occursUnprimedOnly_prime_dual_aux _ _ hn]
      exact renameVars_occursUnprimedOnly f p b₀
  | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a =>
    renameVars_occursUnprimedOnly f p a

lemma InequalitySystem.isConstrained_renameVars (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    (S : InequalitySystem s) :
    (S.renameVars f).isConstrained = fun q ↦ S.isConstrained (q.1, (f q.1).symm q.2) := by
  funext q
  rw [InequalitySystem.isConstrained_def, InequalitySystem.isConstrained_def]
  change (decide (q ∈ S.stb.map (fun p ↦ (p.1, f p.1 p.2))) ||
      (S.cvc.map (·.renameVars f)).any (fun c ↦ c.lhsVar == q)) =
    (decide ((q.1, (f q.1).symm q.2) ∈ S.stb) ||
      S.cvc.any (fun c ↦ c.lhsVar == (q.1, (f q.1).symm q.2)))
  have h1 : decide (q ∈ S.stb.map (fun p ↦ (p.1, f p.1 p.2))) =
      decide ((q.1, (f q.1).symm q.2) ∈ S.stb) := by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩; simp only [Equiv.symm_apply_apply, Prod.mk.eta]; exact hp
    · intro hq; exact ⟨(q.1, (f q.1).symm q.2), hq, Prod.ext rfl ((f q.1).apply_symm_apply q.2)⟩
  have h2 : (S.cvc.map (·.renameVars f)).any (fun c ↦ c.lhsVar == q) =
      S.cvc.any (fun c ↦ c.lhsVar == (q.1, (f q.1).symm q.2)) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      change (c.sort, c.lhsIdx) = (c.sort, (f c.sort).symm (f c.sort c.lhsIdx))
      simp [(f _).symm_apply_apply]
    · rintro ⟨c, hc, hq⟩
      refine ⟨c.renameVars f, ⟨c, hc, rfl⟩, ?_⟩
      have hs : c.sort = q.1 := congrArg Prod.fst hq
      have hi : c.lhsIdx = (f q.1).symm q.2 := congrArg Prod.snd hq
      change (c.sort, f c.sort c.lhsIdx) = q
      rw [hs, hi, (f q.1).apply_symm_apply]
  rw [h1, h2]

private lemma closure_renameVars (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s), φ.closure.renameVars f = (φ.renameVars f).closure
  | .one, _ | .dual, _ => rfl

private lemma unwrapDoublePrime_renameVars (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.unwrapDoublePrime).map (.renameVars f) = (φ.renameVars f).unwrapDoublePrime
  | .one, φ => by
    cases φ with
    | prime a => cases a with | prime _ => rfl | _ => rfl
    | _ => rfl
  | .dual, φ => by
    cases φ with
    | prime a => cases a with | prime _ => rfl | _ => rfl
    | _ => rfl

private lemma rewriteDoublePrimeInter_renameVars (f : FrameSort → ℕ ≃ ℕ) (pA : Bool)
    {s : FrameSort} (η ζ : SortedFormula s) :
    (SortedFormula.rewriteDoublePrimeInter pA η ζ).map (.renameVars f) =
      SortedFormula.rewriteDoublePrimeInter pA (η.renameVars f) (ζ.renameVars f) := by
  have h1 := unwrapDoublePrime_renameVars f η
  have h2 := unwrapDoublePrime_renameVars f ζ
  change (match η.unwrapDoublePrime, ζ.unwrapDoublePrime with
      | some η₀, some ζ₀ => [SortedFormula.inter η₀.closure ζ₀.closure]
      | _, _ => if pA then [SortedFormula.inter η.closure ζ.closure] else []).map (.renameVars f) =
    match (η.renameVars f).unwrapDoublePrime, (ζ.renameVars f).unwrapDoublePrime with
      | some η₀, some ζ₀ => [SortedFormula.inter η₀.closure ζ₀.closure]
      | _, _ =>
        if pA then [SortedFormula.inter (η.renameVars f).closure (ζ.renameVars f).closure] else []
  rw [← h1, ← h2]
  cases η.unwrapDoublePrime <;> cases ζ.unwrapDoublePrime <;> cases pA <;>
    dsimp only [Option.map] <;>
    (try rfl) <;>
    exact congrArg (fun x ↦ [x]) (congrArg₂ SortedFormula.inter
      (closure_renameVars f _) (closure_renameVars f _))

private lemma headRewrites_renameVars_prime_prime_one (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) (d : SortedFormula .one) :
    ((SortedFormula.prime (s := .one) (.prime d)).headRewrites c pA).map
        (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .one) (.prime (d.renameVars f))).headRewrites
        (fun q ↦ c (q.1, (f q.1).symm q.2)) pA := by
  cases d with
  | boxMinus e =>
    cases e with
    | var _ i =>
      have hs : c (.one, (f .one).symm (f .one i)) = c (.one, i) := by
        rw [(f .one).symm_apply_apply]
      change (if c (.one, i) then [SortedFormula.boxMinus (.var .one i)] else []).map
          (SortedFormula.renameVars f) =
        if c (.one, (f .one).symm (f .one i)) then
          [SortedFormula.boxMinus (.var .one (f .one i))] else []
      rw [hs]; cases c (.one, i) <;> rfl
    | _ => rfl
  | prime e =>
    cases e with
    | var _ _ => rfl
    | _ => rfl
  | inter η ζ => exact rewriteDoublePrimeInter_renameVars f pA η ζ
  | _ => rfl

private lemma headRewrites_renameVars_prime_prime_dual (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) (d : SortedFormula .dual) :
    ((SortedFormula.prime (s := .dual) (.prime d)).headRewrites c pA).map
        (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .dual) (.prime (d.renameVars f))).headRewrites
        (fun q ↦ c (q.1, (f q.1).symm q.2)) pA := by
  cases d with
  | boxVert e =>
    cases e with
    | var _ i =>
      have hs : c (.dual, (f .dual).symm (f .dual i)) = c (.dual, i) := by
        rw [(f .dual).symm_apply_apply]
      change (if c (.dual, i) then [SortedFormula.boxVert (.var .dual i)] else []).map
          (SortedFormula.renameVars f) =
        if c (.dual, (f .dual).symm (f .dual i)) then
          [SortedFormula.boxVert (.var .dual (f .dual i))] else []
      rw [hs]; cases c (.dual, i) <;> rfl
    | _ => rfl
  | prime e =>
    cases e with
    | var _ _ => rfl
    | _ => rfl
  | inter η ζ => exact rewriteDoublePrimeInter_renameVars f pA η ζ
  | _ => rfl

private lemma headRewrites_renameVars_prime_tdown (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) (d : SortedFormula .one) :
    ((SortedFormula.prime (s := .one) (.tdown d)).headRewrites c pA).map
        (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .one) (.tdown (d.renameVars f))).headRewrites
        (fun q ↦ c (q.1, (f q.1).symm q.2)) pA := by
  cases d with
  | prime e => cases e with | prime _ => rfl | _ => rfl
  | var _ i =>
    have hs : c (.one, (f .one).symm (f .one i)) = c (.one, i) := by
      rw [(f .one).symm_apply_apply]
    change (if c (.one, i) then [SortedFormula.bnegPow (.prime (.var .one i))] else []).map
        (SortedFormula.renameVars f) =
      if c (.one, (f .one).symm (f .one i)) then
        [SortedFormula.bnegPow (.prime (.var .one (f .one i)))] else []
    rw [hs]; cases c (.one, i) <;> rfl
  | _ => rfl

private lemma headRewrites_renameVars_prime_one (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) (a : SortedFormula .dual) :
    ((SortedFormula.prime (s := .one) a).headRewrites c pA).map (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .one) (a.renameVars f)).headRewrites
        (fun q ↦ c (q.1, (f q.1).symm q.2)) pA := by
  cases a with
  | diaMinus d =>
    cases d with
    | prime _ => rfl
    | var _ i =>
      have hs : c (.dual, (f .dual).symm (f .dual i)) = c (.dual, i) := by
        rw [(f .dual).symm_apply_apply]
      change (if c (.dual, i) then [SortedFormula.boxMinus (.prime (.var .dual i))] else []).map
          (SortedFormula.renameVars f) =
        if c (.dual, (f .dual).symm (f .dual i)) then
          [SortedFormula.boxMinus (.prime (.var .dual (f .dual i)))] else []
      rw [hs]; cases c (.dual, i) <;> rfl
    | _ => rfl
  | prime d => exact headRewrites_renameVars_prime_prime_one f c pA d
  | union _ _ => rfl
  | tdown d => exact headRewrites_renameVars_prime_tdown f c pA d
  | _ => rfl

private lemma headRewrites_renameVars_prime_dual (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) (b : SortedFormula .one) :
    ((SortedFormula.prime (s := .dual) b).headRewrites c pA).map (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .dual) (b.renameVars f)).headRewrites
        (fun q ↦ c (q.1, (f q.1).symm q.2)) pA := by
  cases b with
  | diaVert d =>
    cases d with
    | prime _ => rfl
    | var _ i =>
      have hs : c (.one, (f .one).symm (f .one i)) = c (.one, i) := by
        rw [(f .one).symm_apply_apply]
      change (if c (.one, i) then [SortedFormula.boxVert (.prime (.var .one i))] else []).map
          (SortedFormula.renameVars f) =
        if c (.one, (f .one).symm (f .one i)) then
          [SortedFormula.boxVert (.prime (.var .one (f .one i)))] else []
      rw [hs]; cases c (.one, i) <;> rfl
    | _ => rfl
  | prime d => exact headRewrites_renameVars_prime_prime_dual f c pA d
  | union _ _ => rfl
  | _ => rfl

private lemma headRewrites_renameVars (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.headRewrites c pA).map (SortedFormula.renameVars f) =
        (φ.renameVars f).headRewrites (fun q ↦ c (q.1, (f q.1).symm q.2)) pA
  | .one, φ => by
    cases φ with
    | prime a => exact headRewrites_renameVars_prime_one f c pA a
    | boxMinus a => cases a with | inter _ _ => rfl | _ => rfl
    | impPow a b =>
      cases a with
      | var _ p =>
        cases b with
        | var _ q =>
          have h1 : c (.one, (f .one).symm (f .one p)) = c (.one, p) := by
            rw [(f .one).symm_apply_apply]
          have h2 : c (.one, (f .one).symm (f .one q)) = c (.one, q) := by
            rw [(f .one).symm_apply_apply]
          change (if c (.one, p) && c (.one, q) then
              [SortedFormula.prime (s := .one)
                (.tright (.var .one p) (.prime (.var .one q)))] else []).map
              (SortedFormula.renameVars f) =
            if c (.one, (f .one).symm (f .one p)) && c (.one, (f .one).symm (f .one q)) then
              [SortedFormula.prime (s := .one)
                (.tright (.var .one (f .one p)) (.prime (.var .one (f .one q))))] else []
          rw [h1, h2]; cases c (.one, p) <;> cases c (.one, q) <;> rfl
        | impPow d e =>
          cases d with
          | var _ _ => cases e with | var _ _ => (cases pA <;> rfl) | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | .dual, φ => by
    cases φ with
    | prime b => exact headRewrites_renameVars_prime_dual f c pA b
    | boxVert a => cases a with | inter _ _ => rfl | _ => rfl
    | _ => rfl

private lemma subRewrites_renameVars (f : FrameSort → ℕ ≃ ℕ)
    (c : FrameSort × ℕ → Bool) (pA : Bool) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.subRewrites c pA).map (SortedFormula.renameVars f) =
        (φ.renameVars f).subRewrites (fun q ↦ c (q.1, (f q.1).symm q.2)) pA
  | _, .var _ _ | _, .top _ | _, .bot _ => headRewrites_renameVars f c pA _
  | _, .inter a b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.inter a b).headRewrites c pA ++
      ((a.subRewrites c pA).map (fun a' ↦ SortedFormula.inter a' b) ++
       (b.subRewrites c pA).map (fun b' ↦ SortedFormula.inter a b'))).map
        (SortedFormula.renameVars f) =
      (SortedFormula.inter (a.renameVars f) (b.renameVars f)).headRewrites c' pA ++
        (((a.renameVars f).subRewrites c' pA).map
            (fun a' ↦ SortedFormula.inter a' (b.renameVars f)) ++
         ((b.renameVars f).subRewrites c' pA).map
            (fun b' ↦ SortedFormula.inter (a.renameVars f) b'))
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a, ← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | _, .union a b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.union a b).headRewrites c pA ++
      ((a.subRewrites c pA).map (fun a' ↦ SortedFormula.union a' b) ++
       (b.subRewrites c pA).map (fun b' ↦ SortedFormula.union a b'))).map
        (SortedFormula.renameVars f) =
      (SortedFormula.union (a.renameVars f) (b.renameVars f)).headRewrites c' pA ++
        (((a.renameVars f).subRewrites c' pA).map
            (fun a' ↦ SortedFormula.union a' (b.renameVars f)) ++
         ((b.renameVars f).subRewrites c' pA).map
            (fun b' ↦ SortedFormula.union (a.renameVars f) b'))
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a, ← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | _, .odot a b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.odot a b).headRewrites c pA ++
      ((a.subRewrites c pA).map (fun a' ↦ SortedFormula.odot a' b) ++
       (b.subRewrites c pA).map (fun b' ↦ SortedFormula.odot a b'))).map
        (SortedFormula.renameVars f) =
      (SortedFormula.odot (a.renameVars f) (b.renameVars f)).headRewrites c' pA ++
        (((a.renameVars f).subRewrites c' pA).map
            (fun a' ↦ SortedFormula.odot a' (b.renameVars f)) ++
         ((b.renameVars f).subRewrites c' pA).map
            (fun b' ↦ SortedFormula.odot (a.renameVars f) b'))
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a, ← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | _, .impPow a b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.impPow a b).headRewrites c pA ++
      ((a.subRewrites c pA).map (fun a' ↦ SortedFormula.impPow a' b) ++
       (b.subRewrites c pA).map (fun b' ↦ SortedFormula.impPow a b'))).map
        (SortedFormula.renameVars f) =
      (SortedFormula.impPow (a.renameVars f) (b.renameVars f)).headRewrites c' pA ++
        (((a.renameVars f).subRewrites c' pA).map
            (fun a' ↦ SortedFormula.impPow a' (b.renameVars f)) ++
         ((b.renameVars f).subRewrites c' pA).map
            (fun b' ↦ SortedFormula.impPow (a.renameVars f) b'))
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a, ← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | _, .tright a b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.tright a b).headRewrites c pA ++
      ((a.subRewrites c pA).map (fun a' ↦ SortedFormula.tright a' b) ++
       (b.subRewrites c pA).map (fun b' ↦ SortedFormula.tright a b'))).map
        (SortedFormula.renameVars f) =
      (SortedFormula.tright (a.renameVars f) (b.renameVars f)).headRewrites c' pA ++
        (((a.renameVars f).subRewrites c' pA).map
            (fun a' ↦ SortedFormula.tright a' (b.renameVars f)) ++
         ((b.renameVars f).subRewrites c' pA).map
            (fun b' ↦ SortedFormula.tright (a.renameVars f) b'))
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a, ← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | .one, .prime a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.prime (s := .one) a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.prime).map (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .one) (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.prime
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]
    simp only [List.map_map]; rfl
  | .dual, .prime b => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.prime (s := .dual) b).headRewrites c pA ++
      (b.subRewrites c pA).map SortedFormula.prime).map (SortedFormula.renameVars f) =
      (SortedFormula.prime (s := .dual) (b.renameVars f)).headRewrites c' pA ++
        ((b.renameVars f).subRewrites c' pA).map SortedFormula.prime
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA b]
    simp only [List.map_map]; rfl
  | _, .diaVert a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.diaVert a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.diaVert).map (SortedFormula.renameVars f) =
      (SortedFormula.diaVert (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.diaVert
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .bboxOne a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.bboxOne a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.bboxOne).map (SortedFormula.renameVars f) =
      (SortedFormula.bboxOne (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.bboxOne
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .boxMinus a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.boxMinus a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.boxMinus).map (SortedFormula.renameVars f) =
      (SortedFormula.boxMinus (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.boxMinus
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .bnegPow a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.bnegPow a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.bnegPow).map (SortedFormula.renameVars f) =
      (SortedFormula.bnegPow (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.bnegPow
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .diaMinus a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.diaMinus a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.diaMinus).map (SortedFormula.renameVars f) =
      (SortedFormula.diaMinus (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.diaMinus
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .bboxDual a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.bboxDual a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.bboxDual).map (SortedFormula.renameVars f) =
      (SortedFormula.bboxDual (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.bboxDual
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .boxVert a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.boxVert a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.boxVert).map (SortedFormula.renameVars f) =
      (SortedFormula.boxVert (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.boxVert
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl
  | _, .tdown a => by
    let c' : FrameSort × ℕ → Bool := fun q ↦ c (q.1, (f q.1).symm q.2)
    change ((SortedFormula.tdown a).headRewrites c pA ++
      (a.subRewrites c pA).map SortedFormula.tdown).map (SortedFormula.renameVars f) =
      (SortedFormula.tdown (a.renameVars f)).headRewrites c' pA ++
        ((a.renameVars f).subRewrites c' pA).map SortedFormula.tdown
    simp only [List.map_append, List.map_map, headRewrites_renameVars]
    rw [← subRewrites_renameVars f c pA a]; simp only [List.map_map]; rfl

theorem InequalitySystem.isCanonicalSahlqvist_renameVars (f : FrameSort → ℕ ≃ ℕ)
    {s : FrameSort} (S : InequalitySystem s) :
    (S.renameVars f).IsCanonicalSahlqvist ↔ S.IsCanonicalSahlqvist := by
  rw [InequalitySystem.isCanonicalSahlqvist_iff, InequalitySystem.isCanonicalSahlqvist_iff]
  have h1 : (S.renameVars f).mainSequent.IsSimpleSahlqvist ↔ S.mainSequent.IsSimpleSahlqvist := by
    change ((S.ant.renameVars f).isSimpleAntecedent = true ∧
        ((S.cons.renameVars f).isImpFree = true ∧
          (S.cons.renameVars f).hasPolarity true = true)) ↔
      (S.ant.isSimpleAntecedent = true ∧
        (S.cons.isImpFree = true ∧ S.cons.hasPolarity true = true))
    rw [renameVars_isSimpleAntecedent, renameVars_isImpFree, renameVars_hasPolarity]
  have h2 : (∀ p ∈ (S.renameVars f).stb,
      (S.renameVars f).ant.occursUnprimedOnly p = true ∧
      (S.renameVars f).cons.occursUnprimedOnly p = true) ↔
      (∀ p ∈ S.stb, S.ant.occursUnprimedOnly p = true ∧ S.cons.occursUnprimedOnly p = true) := by
    change (∀ p ∈ S.stb.map fun q ↦ (q.1, f q.1 q.2), _) ↔ _
    simp only [List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h p hp
      have h0 := h (p.1, f p.1 p.2) p hp rfl
      change (S.ant.renameVars f).occursUnprimedOnly (p.1, f p.1 p.2) = true ∧
        (S.cons.renameVars f).occursUnprimedOnly (p.1, f p.1 p.2) = true at h0
      rwa [renameVars_occursUnprimedOnly, renameVars_occursUnprimedOnly] at h0
    · rintro h _ p hp rfl
      change (S.ant.renameVars f).occursUnprimedOnly (p.1, f p.1 p.2) = true ∧
        (S.cons.renameVars f).occursUnprimedOnly (p.1, f p.1 p.2) = true
      rw [renameVars_occursUnprimedOnly, renameVars_occursUnprimedOnly]
      exact h p hp
  have h3 : (∀ c ∈ (S.renameVars f).cvc,
      (S.renameVars f).ant.occursUnprimedOnly c.lhsVar = true ∧
      (S.renameVars f).cons.occursUnprimedOnly c.lhsVar = true) ↔
      (∀ c ∈ S.cvc, S.ant.occursUnprimedOnly c.lhsVar = true ∧
        S.cons.occursUnprimedOnly c.lhsVar = true) := by
    change (∀ c ∈ S.cvc.map (·.renameVars f), _) ↔ _
    simp only [List.mem_map, forall_exists_index, and_imp]
    constructor
    · intro h c hc
      have h0 := h (c.renameVars f) c hc rfl
      change (S.ant.renameVars f).occursUnprimedOnly (c.lhsVar.1, f c.lhsVar.1 c.lhsVar.2) = true ∧
        (S.cons.renameVars f).occursUnprimedOnly (c.lhsVar.1, f c.lhsVar.1 c.lhsVar.2) = true at h0
      rwa [renameVars_occursUnprimedOnly f c.lhsVar, renameVars_occursUnprimedOnly f c.lhsVar] at h0
    · rintro h _ c hc rfl
      change (S.ant.renameVars f).occursUnprimedOnly (c.lhsVar.1, f c.lhsVar.1 c.lhsVar.2) = true ∧
        (S.cons.renameVars f).occursUnprimedOnly (c.lhsVar.1, f c.lhsVar.1 c.lhsVar.2) = true
      rw [renameVars_occursUnprimedOnly f c.lhsVar, renameVars_occursUnprimedOnly f c.lhsVar]
      exact h c hc
  rw [h1, h2, h3]

theorem SoundReductionStep.renameVars (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    {S₁ S₂ : InequalitySystem s} (hstep : SoundReductionStep S₁ S₂) :
    SoundReductionStep (S₁.renameVars f) (S₂.renameVars f) := by
  cases hstep with
  | r1 stb₁ stb₂ p cvc ant cons hnot =>
    change SoundReductionStep
      ⟨(stb₁ ++ p :: stb₂).map (fun q ↦ (q.1, f q.1 q.2)), cvc.map (·.renameVars f),
        ant.renameVars f, cons.renameVars f⟩
      ⟨(stb₁ ++ stb₂).map (fun q ↦ (q.1, f q.1 q.2)), cvc.map (·.renameVars f),
        ant.renameVars f, cons.renameVars f⟩
    simp only [List.map_append, List.map_cons]
    refine .r1 _ _ (p.1, f p.1 p.2) _ _ _ ⟨?_, ?_⟩
    · intro hp; exact hnot.1 ((SortedFormula.mem_vars_renameVars f p ant).mp hp)
    · intro hp; exact hnot.2 ((SortedFormula.mem_vars_renameVars f p cons).mp hp)
  | r2 stb cvc ζ cons hprimed =>
    dsimp only [InequalitySystem.renameVars]
    rw [closure_renameVars]
    refine .r2 _ _ (ζ.renameVars f) (cons.renameVars f) ?_
    rwa [renameVars_isPrimedInter]
  | r4 stb cvc ant cons p hoccurs hdp =>
    change SoundReductionStep (InequalitySystem.renameVars f ⟨stb, cvc, ant, cons⟩)
      ⟨(stb ++ [p]).map (fun q ↦ (q.1, f q.1 q.2)), cvc.map (·.renameVars f),
        (ant.substDoublePrimed p).renameVars f, (cons.substDoublePrimed p).renameVars f⟩
    rw [List.map_append, List.map_singleton, renameVars_substDoublePrimed,
      renameVars_substDoublePrimed]
    refine .r4 _ _ _ _ (p.1, f p.1 p.2) ?_ ⟨?_, ?_⟩
    · rcases hoccurs with h | h
      · exact .inl ((SortedFormula.mem_vars_renameVars f p ant).mpr h)
      · exact .inr ((SortedFormula.mem_vars_renameVars f p cons).mpr h)
    · change (ant.renameVars f).occursOnlyDoublePrimed (p.1, f p.1 p.2) = true
      rw [renameVars_occursOnlyDoublePrimed]; exact hdp.1
    · change (cons.renameVars f).occursOnlyDoublePrimed (p.1, f p.1 p.2) = true
      rw [renameVars_occursOnlyDoublePrimed]; exact hdp.2
  | r5_ant stb cvc ant ant' cons hrew =>
    have hmap : ant'.renameVars f ∈
        (ant.subRewrites (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) false).map
          (SortedFormula.renameVars f) := List.mem_map_of_mem hrew
    rw [subRewrites_renameVars, ← InequalitySystem.isConstrained_renameVars f ⟨stb, cvc, ant, cons⟩]
      at hmap
    exact SoundReductionStep.r5_ant _ _ _ _ _ hmap
  | r5_cons stb cvc ant cons cons' hrew =>
    have hmap : cons'.renameVars f ∈
        (cons.subRewrites (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) false).map
          (SortedFormula.renameVars f) := List.mem_map_of_mem hrew
    rw [subRewrites_renameVars, ← InequalitySystem.isConstrained_renameVars f ⟨stb, cvc, ant, cons⟩]
      at hmap
    exact SoundReductionStep.r5_cons _ _ _ _ _ hmap
  | r6 stb cvc ant cons p qIdx hoccurs hsp hfresh =>
    change SoundReductionStep (InequalitySystem.renameVars f ⟨stb, cvc, ant, cons⟩)
      ⟨stb.map (fun q ↦ (q.1, f q.1 q.2)),
        (cvc ++ [ChangeVarConstraint.mk p.1.flip qIdx p.2]).map (ChangeVarConstraint.renameVars f),
        (ant.substSinglePrimed p qIdx).renameVars f,
        (cons.substSinglePrimed p qIdx).renameVars f⟩
    rw [List.map_append, List.map_singleton, SortedFormula.renameVars_substSinglePrimed,
      SortedFormula.renameVars_substSinglePrimed]
    have hcvc : ChangeVarConstraint.renameVars f ⟨p.1.flip, qIdx, p.2⟩ =
        ⟨(p.1, f p.1 p.2).1.flip, f p.1.flip qIdx, f p.1 p.2⟩ := by
      simp only [ChangeVarConstraint.renameVars, FrameSort.flip_flip]
    rw [hcvc]
    refine .r6 _ _ _ _ (p.1, f p.1 p.2) (f p.1.flip qIdx) ?_ ⟨?_, ?_⟩ ?_
    · rcases hoccurs with h | h
      · exact .inl ((SortedFormula.mem_vars_renameVars f p ant).mpr h)
      · exact .inr ((SortedFormula.mem_vars_renameVars f p cons).mpr h)
    · change (ant.renameVars f).occursOnlySinglePrimed (p.1, f p.1 p.2) = true
      rw [renameVars_occursOnlySinglePrimed]; exact hsp.1
    · change (cons.renameVars f).occursOnlySinglePrimed (p.1, f p.1 p.2) = true
      rw [renameVars_occursOnlySinglePrimed]; exact hsp.2
    · intro hmem
      exact hfresh ((InequalitySystem.mem_vars_renameVars f ⟨stb, cvc, ant, cons⟩
        (p.1.flip, qIdx)).mp hmem)
  | r7_imp => exact .r7_imp _ _ _ _ _
  | r7_diaVert stb cvc α η =>
    dsimp only [InequalitySystem.renameVars]
    rw [closure_renameVars]; exact .r7_diaVert _ _ _ _
  | r7_diaMinus stb cvc β δ =>
    dsimp only [InequalitySystem.renameVars]
    rw [closure_renameVars]; exact .r7_diaMinus _ _ _ _

lemma SortedFormula.renameVars_symm_self (f : FrameSort → ℕ ≃ ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.renameVars f).renameVars (fun r ↦ (f r).symm) = φ
  | _, .var s' i => congrArg (SortedFormula.var s') ((f s').symm_apply_apply i)
  | _, .top _ | _, .bot _ => rfl
  | _, .inter a b => congrArg₂ SortedFormula.inter (a.renameVars_symm_self f)
      (b.renameVars_symm_self f)
  | _, .union a b => congrArg₂ SortedFormula.union (a.renameVars_symm_self f)
      (b.renameVars_symm_self f)
  | _, .odot a b => congrArg₂ SortedFormula.odot (a.renameVars_symm_self f)
      (b.renameVars_symm_self f)
  | _, .impPow a b => congrArg₂ SortedFormula.impPow (a.renameVars_symm_self f)
      (b.renameVars_symm_self f)
  | _, .tright a b => congrArg₂ SortedFormula.tright (a.renameVars_symm_self f)
      (b.renameVars_symm_self f)
  | _, .prime a => congrArg SortedFormula.prime (a.renameVars_symm_self f)
  | _, .diaVert a => congrArg SortedFormula.diaVert (a.renameVars_symm_self f)
  | _, .bboxOne a => congrArg SortedFormula.bboxOne (a.renameVars_symm_self f)
  | _, .boxMinus a => congrArg SortedFormula.boxMinus (a.renameVars_symm_self f)
  | _, .bnegPow a => congrArg SortedFormula.bnegPow (a.renameVars_symm_self f)
  | _, .diaMinus a => congrArg SortedFormula.diaMinus (a.renameVars_symm_self f)
  | _, .bboxDual a => congrArg SortedFormula.bboxDual (a.renameVars_symm_self f)
  | _, .boxVert a => congrArg SortedFormula.boxVert (a.renameVars_symm_self f)
  | _, .tdown a => congrArg SortedFormula.tdown (a.renameVars_symm_self f)

lemma InequalitySystem.renameVars_symm_self (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    (S : InequalitySystem s) :
    (S.renameVars f).renameVars (fun r ↦ (f r).symm) = S := by
  ext1
  · change (S.stb.map fun q ↦ (q.1, f q.1 q.2)).map (fun q ↦ (q.1, (f q.1).symm q.2)) = S.stb
    rw [List.map_map]
    exact list_map_eq_self _ S.stb fun p _ ↦ Prod.ext rfl ((f p.1).symm_apply_apply p.2)
  · change (S.cvc.map (·.renameVars f)).map (·.renameVars (fun r ↦ (f r).symm)) = S.cvc
    rw [List.map_map]
    exact list_map_eq_self _ S.cvc fun c _ ↦ by
      dsimp only [Function.comp_apply, ChangeVarConstraint.renameVars]
      rw [(f c.sort).symm_apply_apply, (f c.sort.flip).symm_apply_apply]
  · exact S.ant.renameVars_symm_self f
  · exact S.cons.renameVars_symm_self f

theorem SoundReduces.renameVars (f : FrameSort → ℕ ≃ ℕ) {s : FrameSort}
    {S₁ S₂ : InequalitySystem s} (hred : SoundReduces S₁ S₂) :
    SoundReduces (S₁.renameVars f) (S₂.renameVars f) := by
  induction hred with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.renameVars f)

end Equivariance

end Papers.arxiv_2503_12523
