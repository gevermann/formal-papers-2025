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

public import Papers.arxiv_2503_12523.GuardedSecondOrder

/-!
# Boxed-Atom Chains, Bottom-Elimination, and Closed Prefix Helpers (Section 4.2--4.3)

This module formalizes boxed-atom normal forms (`□* P`), bottom-occurrence emptiness for simple
Sahlqvist antecedents (Special/Trivial Cases in Section `\label{box and diamond section}`), and
closed-context quantifier prefix utilities used by `SimpleAntecedentNF.lean` and
`SahlqvistCorrespondence.lean`.

## Main declarations

- `Papers.arxiv_2503_12523.SortedFormula.containsBot`,
  `SortedFormula.evalSet_eq_empty_of_isSimpleAntecedent_containsBot`:
  syntactic `⊥` detection and proof that any simple antecedent containing `⊥` denotes `∅`.
- `Papers.arxiv_2503_12523.BoxStep`, `NonemptyBoxChain`, `decomposeBoxedAtom`:
  typed nonempty chains of sort-compatible box operators (`bboxOne`, `boxMinus`, `bnegPow`,
  `bboxDual`, `boxVert`) with relational `frameLang` formulas (`R''_*`) and adequacy lemmas.
- `Papers.arxiv_2503_12523.allsClosed`, `exsClosed`, `liftClosed`:
  closed-context multi-sorted quantifier prefix combinators and realization equivalences.

## Source correspondence

- `main.tex`: Section `\label{box and diamond section}`
  (Special/Trivial Cases and `BOXED` conjuncts), Section `\label{negation section}`
  (composite box chains `R''_*`).

## Formalization Notes

None in the definitions and results of this module.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

section ContainsBotAndBoxChains

universe u

/-- Whether a `SortedFormula` contains the bottom constant `.bot` anywhere syntactically. -/
def SortedFormula.containsBot : ∀ {s : FrameSort}, SortedFormula s → Bool
  | _, .var _ _ => false
  | _, .top _ => false
  | _, .bot _ => true
  | _, .inter a b => a.containsBot || b.containsBot
  | _, .union a b => a.containsBot || b.containsBot
  | _, .prime a => a.containsBot
  | _, .diaVert a => a.containsBot
  | _, .bboxOne a => a.containsBot
  | _, .boxMinus a => a.containsBot
  | _, .bnegPow a => a.containsBot
  | _, .odot a b => a.containsBot || b.containsBot
  | _, .impPow a b => a.containsBot || b.containsBot
  | _, .diaMinus b => b.containsBot
  | _, .bboxDual b => b.containsBot
  | _, .boxVert b => b.containsBot
  | _, .tdown a => a.containsBot
  | _, .tright a b => a.containsBot || b.containsBot

lemma SortedFormula.containsBot_eq_false_of_isBoxedAtom :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.isBoxedAtom = true → φ.containsBot = false
  | _, .var _ _, _ => rfl
  | _, .boxMinus a, h => containsBot_eq_false_of_isBoxedAtom a h
  | _, .bnegPow b, h => containsBot_eq_false_of_isBoxedAtom b h
  | _, .boxVert b, h => containsBot_eq_false_of_isBoxedAtom b h
  | _, .bboxOne a, h => containsBot_eq_false_of_isBoxedAtom a h
  | _, .bboxDual b, h => containsBot_eq_false_of_isBoxedAtom b h
  | _, .top _, h | _, .bot _, h | _, .inter _ _, h | _, .union _ _, h | _, .prime _, h
  | _, .diaVert _, h | _, .odot _ _, h | _, .impPow _ _, h | _, .diaMinus _, h
  | _, .tdown _, h | _, .tright _ _, h => by
    cases h

lemma SortedFormula.evalSet_eq_empty_of_isSimpleAntecedent_containsBot
    {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.isSimpleAntecedent = true → φ.containsBot = true → φ.evalSet M = ∅
  | s, .bot _, _, _ => by cases s <;> rfl
  | s, .top _, _, hb => by cases hb
  | _, .inter a b, hs, hb => by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp hs
    rcases Bool.or_eq_true_iff.mp hb with hba | hbb
    · rw [evalSet_inter, evalSet_eq_empty_of_isSimpleAntecedent_containsBot M a ha hba,
        Set.empty_inter]
    · rw [evalSet_inter, evalSet_eq_empty_of_isSimpleAntecedent_containsBot M b hb' hbb,
        Set.inter_empty]
  | _, .diaVert a, hs, hb => by
    have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M a hs hb
    ext x; simp only [evalSet_diaVert, SortedFrame.mem_diaVert_iff, he, Set.mem_empty_iff_false,
      and_false, exists_false]
  | _, .odot a b, hs, hb => by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp hs
    rcases Bool.or_eq_true_iff.mp hb with hba | hbb
    · have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M a ha hba
      ext x; simp only [evalSet_odot, SortedFrame.mem_odot_iff, he, Set.mem_empty_iff_false,
        false_and, exists_false]
    · have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M b hb' hbb
      ext x; simp only [evalSet_odot, SortedFrame.mem_odot_iff, he, Set.mem_empty_iff_false,
        false_and, and_false, exists_false]
  | _, .diaMinus b, hs, hb => by
    have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M b hs hb
    ext y; simp only [evalSet_diaMinus, SortedFrame.mem_diaMinus_iff, he, Set.mem_empty_iff_false,
      and_false, exists_false]
  | _, .tdown a, hs, hb => by
    have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M a hs hb
    ext y; simp only [evalSet_tdown, SortedFrame.mem_tdown_iff, he, Set.mem_empty_iff_false,
      and_false, exists_false]
  | _, .tright a b, hs, hb => by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp hs
    rcases Bool.or_eq_true_iff.mp hb with hba | hbb
    · have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M a ha hba
      ext y; simp only [evalSet_tright, SortedFrame.mem_tright_iff, he, Set.mem_empty_iff_false,
        false_and, exists_false]
    · have he := evalSet_eq_empty_of_isSimpleAntecedent_containsBot M b hb' hbb
      ext y; simp only [evalSet_tright, SortedFrame.mem_tright_iff, he, Set.mem_empty_iff_false,
        false_and, and_false, exists_false]
  | _, .var _ _, hs, hb | _, .union _ _, hs, hb | _, .prime _, hs, hb
  | _, .bboxOne _, hs, hb | _, .boxMinus _, hs, hb | _, .bnegPow _, hs, hb
  | _, .impPow _ _, hs, hb | _, .bboxDual _, hs, hb | _, .boxVert _, hs, hb =>
    absurd (SortedFormula.containsBot_eq_false_of_isBoxedAtom _ hs) (by rw [hb]; decide)

/-- Single box constructor appearing in a `SortedFormula.IsBoxedAtom`. -/
inductive BoxStep : FrameSort → FrameSort → Type
  | bboxOne : BoxStep .one .one
  | boxMinus : BoxStep .one .one
  | bnegPow : BoxStep .one .dual
  | bboxDual : BoxStep .dual .dual
  | boxVert : BoxStep .dual .dual

/-- Apply a single `BoxStep` constructor to a `SortedFormula`. -/
def BoxStep.apply : ∀ {s₁ s₂ : FrameSort}, BoxStep s₁ s₂ → SortedFormula s₂ → SortedFormula s₁
  | .one, .one, .bboxOne, φ => .bboxOne φ
  | .one, .one, .boxMinus, φ => .boxMinus φ
  | .one, .dual, .bnegPow, φ => .bnegPow φ
  | .dual, .dual, .bboxDual, φ => .bboxDual φ
  | .dual, .dual, .boxVert, φ => .boxVert φ

/-- Relational step in a `SortedFrame` corresponding to a `BoxStep`. -/
def BoxStep.Rel {F : SortedFrame.{u}} :
    ∀ {s₁ s₂ : FrameSort}, BoxStep s₁ s₂ → F.carrier s₁ → F.carrier s₂ → Prop
  | .one, .one, .bboxOne, x, z => F.RDia z x
  | .one, .one, .boxMinus, x, z => F.RBox'' x z
  | .one, .dual, .bnegPow, x, y => F.RNeg'' x y
  | .dual, .dual, .bboxDual, y, v => F.RBox v y
  | .dual, .dual, .boxVert, y, v => F.RDia'' y v

/-- Pure `frameLang` formula expressing `BoxStep.Rel F`. -/
def BoxStep.relFormula {αVar : FrameSort → Type*} {Γ : List FrameSort} :
    ∀ {s₁ s₂ : FrameSort}, BoxStep s₁ s₂ →
      frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁ →
      frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂ →
      frameLang.MSBoundedFormula αVar Γ
  | .one, .one, .bboxOne, t₁, t₂ => relRDiaFormula t₂ t₁
  | .one, .one, .boxMinus, t₁, t₂ => rBoxDoubleFormula t₁ t₂
  | .one, .dual, .bnegPow, t₁, t₂ => rNegDoubleFormula t₁ t₂
  | .dual, .dual, .bboxDual, t₁, t₂ => relRBoxFormula t₂ t₁
  | .dual, .dual, .boxVert, t₁, t₂ => rDiaDoubleFormula t₁ t₂

lemma BoxStep.realize_relFormula {F : SortedFrame.{u}} {αVar : FrameSort → Type*}
    {Γ : List FrameSort} (v : ∀ s, αVar s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s) :
    ∀ {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂)
      (t₁ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁)
      (t₂ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂),
      @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
          (st.relFormula t₁ t₂) v xs ↔
        st.Rel
          (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₁)
          (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₂)
  | .one, .one, .bboxOne, t₁, t₂ => realize_relRDiaFormula t₂ t₁
  | .one, .one, .boxMinus, t₁, t₂ => realize_rBoxDoubleFormula t₁ t₂
  | .one, .dual, .bnegPow, t₁, t₂ => realize_rNegDoubleFormula t₁ t₂
  | .dual, .dual, .bboxDual, t₁, t₂ => realize_relRBoxFormula t₂ t₁
  | .dual, .dual, .boxVert, t₁, t₂ => realize_rDiaDoubleFormula t₁ t₂

lemma BoxStep.mem_apply_evalSet {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂) (ψ : SortedFormula s₂) (w : F.carrier s₁),
      w ∈ (st.apply ψ).evalSet M ↔ ∀ z : F.carrier s₂, st.Rel w z → z ∈ ψ.evalSet M
  | .one, .one, .bboxOne, _, _ => Iff.rfl
  | .one, .one, .boxMinus, _, _ => Iff.rfl
  | .one, .dual, .bnegPow, _, _ => Iff.rfl
  | .dual, .dual, .bboxDual, _, _ => Iff.rfl
  | .dual, .dual, .boxVert, _, _ => Iff.rfl

/-- Nonempty chain of box steps `□*` (for boxed atoms with at least one box). -/
inductive NonemptyBoxChain : FrameSort → FrameSort → Type
  | single {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂) : NonemptyBoxChain s₁ s₂
  | cons {s₁ s₂ s₃ : FrameSort} (st : BoxStep s₁ s₂) (rest : NonemptyBoxChain s₂ s₃) :
      NonemptyBoxChain s₁ s₃

/-- Apply a `NonemptyBoxChain` to a `SortedFormula`. -/
def NonemptyBoxChain.apply :
    ∀ {s₁ s₂ : FrameSort}, NonemptyBoxChain s₁ s₂ → SortedFormula s₂ → SortedFormula s₁
  | _, _, .single st, ψ => st.apply ψ
  | _, _, .cons st rest, ψ => st.apply (rest.apply ψ)

/-- Construct the boxed atom `□* P_i` (or `□* P^i`) corresponding to a `NonemptyBoxChain`. -/
def NonemptyBoxChain.toFormula {s₁ s₂ : FrameSort} (c : NonemptyBoxChain s₁ s₂) (i : ℕ) :
    SortedFormula s₁ :=
  c.apply (.var s₂ i)

/-- Composite frame accessibility relation `R''_*` generated by a `NonemptyBoxChain`. -/
def NonemptyBoxChain.Rel {F : SortedFrame.{u}} :
    ∀ {s₁ s₂ : FrameSort}, NonemptyBoxChain s₁ s₂ → F.carrier s₁ → F.carrier s₂ → Prop
  | _, _, .single st, u, w => st.Rel u w
  | _, _, .cons st rest, u, w => ∃ m, st.Rel u m ∧ rest.Rel m w

/-- Pure `frameLang` formula expressing `c.Rel F t₁ t₂`. -/
def NonemptyBoxChain.relFormula {αVar : FrameSort → Type*} {Γ : List FrameSort} :
    ∀ {s₁ s₂ : FrameSort}, NonemptyBoxChain s₁ s₂ →
      frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁ →
      frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂ →
      frameLang.MSBoundedFormula αVar Γ
  | _, _, .single st, t₁, t₂ => st.relFormula t₁ t₂
  | _, _, .cons (s₂ := sMid) st rest, t₁, t₂ =>
    (st.relFormula (shiftTerm t₁) (bvar0 sMid) ⊓
      rest.relFormula (bvar0 sMid) (shiftTerm t₂)).ex sMid

lemma NonemptyBoxChain.realize_relFormula {F : SortedFrame.{u}} {αVar : FrameSort → Type*} :
    ∀ {Γ : List FrameSort} (v : ∀ s, αVar s → F.carrier s) (xs : ∀ ⦃s⦄, BVar Γ s → F.carrier s)
      {s₁ s₂ : FrameSort} (c : NonemptyBoxChain s₁ s₂)
      (t₁ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁)
      (t₂ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂),
      @MSBoundedFormula.Realize FrameSort frameLang F.carrier F.toMSStructure _ _
          (c.relFormula t₁ t₂) v xs ↔
        c.Rel
          (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₁)
          (@MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₂)
  | _, v, xs, _, _, .single st, t₁, t₂ => st.realize_relFormula v xs t₁ t₂
  | _, v, xs, _, _, .cons (s₂ := sMid) st rest, t₁, t₂ => by
    let _ : frameLang.MSStructure F.carrier := F.toMSStructure
    rw [NonemptyBoxChain.relFormula, MSBoundedFormula.realize_ex]
    change (∃ m : F.carrier sMid, _) ↔ _
    refine exists_congr fun m ↦ ?_
    rw [MSBoundedFormula.realize_inf, st.realize_relFormula, rest.realize_relFormula]
    have h₁ :
        @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (fun u ↦ BVar.cons m xs u)) _ (shiftTerm t₁) =
          @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₁ := by
      change @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun t ↦ Sum.elim (v t) (fun u ↦ BVar.cons m xs u)) _
          (t₁.relabel fun _ ↦ Sum.map id BVar.succ) = _
      rw [MSTerm.realize_relabel]
      congr 1; funext t x; cases x <;> rfl
    have h₂ :
        @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (fun u ↦ BVar.cons m xs u)) _ (shiftTerm t₂) =
          @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
            (fun t ↦ Sum.elim (v t) (@xs t)) _ t₂ := by
      change @MSTerm.realize FrameSort frameLang F.carrier F.toMSStructure _
          (fun t ↦ Sum.elim (v t) (fun u ↦ BVar.cons m xs u)) _
          (t₂.relabel fun _ ↦ Sum.map id BVar.succ) = _
      rw [MSTerm.realize_relabel]
      congr 1; funext t x; cases x <;> rfl
    rw [h₁, h₂]
    rfl

lemma NonemptyBoxChain.mem_toFormula_evalSet {F : SortedFrame.{u}} (M : SortedModel F) :
    ∀ {s₁ s₂ : FrameSort} (c : NonemptyBoxChain s₁ s₂) (i : ℕ) (w : F.carrier s₁),
      w ∈ (c.toFormula i).evalSet M ↔ ∀ z : F.carrier s₂, c.Rel w z → z ∈ M.valAt s₂ i
  | _, s₂, .single st, i, w => by
    rw [toFormula, apply, st.mem_apply_evalSet]
    exact forall_congr' fun z ↦ imp_congr_right fun _ ↦ by cases s₂ <;> rfl
  | _, _, .cons st rest, i, w => by
    rw [toFormula, apply, st.mem_apply_evalSet]
    constructor
    · intro h z ⟨m, hm1, hm2⟩
      exact (rest.mem_toFormula_evalSet M i m).mp (h m hm1) z hm2
    · intro h m hm1
      exact (rest.mem_toFormula_evalSet M i m).mpr fun z hm2 ↦ h z ⟨m, hm1, hm2⟩

/-- Prepend a single `BoxStep` to an optional decomposed boxed atom. -/
def prependBoxStep {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂) :
    Option (Sum ℕ (Σ s_end, NonemptyBoxChain s₂ s_end × ℕ)) →
      Option (Sum ℕ (Σ s_end, NonemptyBoxChain s₁ s_end × ℕ))
  | some (.inl i) => some (.inr ⟨s₂, .single st, i⟩)
  | some (.inr ⟨s_end, c, i⟩) => some (.inr ⟨s_end, .cons st c, i⟩)
  | none => none

/-- Decompose a boxed atom `SortedFormula s` into either a bare atom `inl i` (`P_i`/`P^i`) or
a nonempty box chain `inr ⟨s_end, c, i⟩` (`□* P_i`). -/
def decomposeBoxedAtom :
    ∀ {s : FrameSort}, SortedFormula s → Option (Sum ℕ (Σ s_end, NonemptyBoxChain s s_end × ℕ))
  | _, .var _ i => some (.inl i)
  | .one, .bboxOne a => prependBoxStep .bboxOne (decomposeBoxedAtom a)
  | .one, .boxMinus a => prependBoxStep .boxMinus (decomposeBoxedAtom a)
  | .one, .bnegPow b => prependBoxStep .bnegPow (decomposeBoxedAtom b)
  | .dual, .bboxDual b => prependBoxStep .bboxDual (decomposeBoxedAtom b)
  | .dual, .boxVert b => prependBoxStep .boxVert (decomposeBoxedAtom b)
  | .one, .top _ | .dual, .top _ | .one, .bot _ | .dual, .bot _
  | .one, .inter _ _ | .dual, .inter _ _ | .one, .union _ _ | .dual, .union _ _
  | .one, .prime _ | .dual, .prime _ | .one, .diaVert _ | .one, .odot _ _
  | .one, .impPow _ _ | .dual, .diaMinus _ | .dual, .tdown _ | .dual, .tright _ _ => none

private lemma prependBoxStep_sound
    {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂) (a : SortedFormula s₂)
    (iha₁ : ∀ i, decomposeBoxedAtom a = some (.inl i) → a = .var s₂ i)
    (iha₂ : ∀ s_end c i, decomposeBoxedAtom a = some (.inr ⟨s_end, c, i⟩) → a = c.toFormula i) :
    (∀ i, prependBoxStep st (decomposeBoxedAtom a) = some (.inl i) →
      st.apply a = .var s₁ i) ∧
    (∀ s_end c i, prependBoxStep st (decomposeBoxedAtom a) = some (.inr ⟨s_end, c, i⟩) →
      st.apply a = c.toFormula i) := by
  constructor
  · intro i h
    cases hdec : decomposeBoxedAtom a with
    | none => rw [hdec] at h; cases h
    | some r => cases r <;> rw [hdec] at h <;> cases h
  · intro s_end c i h
    cases hdec : decomposeBoxedAtom a with
    | none => rw [hdec] at h; cases h
    | some r =>
      cases r with
      | inl j =>
        rw [hdec] at h
        have heq := Sum.inr.inj (Option.some.inj h)
        cases heq
        rw [iha₁ i hdec]
        rfl
      | inr p =>
        rw [hdec] at h
        rcases p with ⟨s_end', c', j⟩
        have heq := Sum.inr.inj (Option.some.inj h)
        cases heq
        rw [iha₂ s_end c' i hdec]
        rfl

lemma decomposeBoxedAtom_formula_eq {s : FrameSort} (φ : SortedFormula s) :
    (∀ i, decomposeBoxedAtom φ = some (.inl i) → φ = .var s i) ∧
    (∀ s_end c i, decomposeBoxedAtom φ = some (.inr ⟨s_end, c, i⟩) →
      φ = c.toFormula i) := by
  induction φ with
  | @var s' j =>
    exact ⟨fun i h ↦ by obtain rfl := Sum.inl.inj (Option.some.inj h); rfl,
      fun _ _ _ h ↦ by cases h⟩
  | bboxOne a ih => exact prependBoxStep_sound .bboxOne a ih.1 ih.2
  | boxMinus a ih => exact prependBoxStep_sound .boxMinus a ih.1 ih.2
  | bnegPow b ih => exact prependBoxStep_sound .bnegPow b ih.1 ih.2
  | bboxDual b ih => exact prependBoxStep_sound .bboxDual b ih.1 ih.2
  | boxVert b ih => exact prependBoxStep_sound .boxVert b ih.1 ih.2
  | @top s' => cases s' <;> exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | @bot s' => cases s' <;> exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | @inter s' _ _ _ _ => cases s' <;> exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | @union s' _ _ _ _ => cases s' <;> exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | @prime s' _ _ => cases s' <;> exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | diaVert | odot | impPow | diaMinus | tdown | tright =>
    exact ⟨fun _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩

lemma decomposeBoxedAtom_evalSet {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} (φ : SortedFormula s) :
    (∀ i, decomposeBoxedAtom φ = some (.inl i) → φ.evalSet M = M.valAt s i) ∧
    (∀ s_end c i, decomposeBoxedAtom φ = some (.inr ⟨s_end, c, i⟩) →
      φ = c.toFormula i) :=
  ⟨fun i h ↦ by
    rw [(decomposeBoxedAtom_formula_eq φ).1 i h]
    cases s <;> rfl,
   (decomposeBoxedAtom_formula_eq φ).2⟩

lemma decomposeBoxedAtom_some_of_isBoxedAtom :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.isBoxedAtom = true → ∃ r, decomposeBoxedAtom φ = some r
  | _, .var _ i, _ => ⟨.inl i, rfl⟩
  | .one, .bboxOne a, h => by
    rcases decomposeBoxedAtom_some_of_isBoxedAtom a h with ⟨r, hr⟩
    cases r with
    | inl i => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
    | inr p => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
  | .one, .boxMinus a, h => by
    rcases decomposeBoxedAtom_some_of_isBoxedAtom a h with ⟨r, hr⟩
    cases r with
    | inl i => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
    | inr p => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
  | .one, .bnegPow b, h => by
    rcases decomposeBoxedAtom_some_of_isBoxedAtom b h with ⟨r, hr⟩
    cases r with
    | inl i => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
    | inr p => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
  | .dual, .bboxDual b, h => by
    rcases decomposeBoxedAtom_some_of_isBoxedAtom b h with ⟨r, hr⟩
    cases r with
    | inl i => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
    | inr p => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
  | .dual, .boxVert b, h => by
    rcases decomposeBoxedAtom_some_of_isBoxedAtom b h with ⟨r, hr⟩
    cases r with
    | inl i => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
    | inr p => exact ⟨_, by dsimp only [decomposeBoxedAtom]; rw [hr]; rfl⟩
  | _, .top _, h | _, .bot _, h | _, .inter _ _, h | _, .union _ _, h | _, .prime _, h
  | _, .diaVert _, h | _, .odot _ _, h | _, .impPow _ _, h | _, .diaMinus _, h
  | _, .tdown _, h | _, .tright _ _, h => by
    cases h

/-- Fragment filter on `BoxStep`: only `.bnegPow` requires `allowNeg = true`. -/
def BoxStep.onlyOps (allowNeg : Bool) : ∀ {s₁ s₂ : FrameSort}, BoxStep s₁ s₂ → Bool
  | _, _, .bboxOne => true
  | _, _, .boxMinus => true
  | _, _, .bnegPow => allowNeg
  | _, _, .bboxDual => true
  | _, _, .boxVert => true

private lemma BoxStep.onlyOps_apply (allowNeg allowImp : Bool) :
    ∀ {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂) (ψ : SortedFormula s₂),
      (st.apply ψ).onlyOps allowNeg allowImp =
        (st.onlyOps allowNeg && ψ.onlyOps allowNeg allowImp)
  | .one, .one, .bboxOne, ψ => by
    rw [BoxStep.apply, SortedFormula.onlyOps_bboxOne, BoxStep.onlyOps, Bool.true_and]
  | .one, .one, .boxMinus, ψ => by
    rw [BoxStep.apply, SortedFormula.onlyOps_boxMinus, BoxStep.onlyOps, Bool.true_and]
  | .one, .dual, .bnegPow, ψ => by
    rw [BoxStep.apply, SortedFormula.onlyOps_bnegPow, BoxStep.onlyOps]
  | .dual, .dual, .bboxDual, ψ => by
    rw [BoxStep.apply, SortedFormula.onlyOps_bboxDual, BoxStep.onlyOps, Bool.true_and]
  | .dual, .dual, .boxVert, ψ => by
    rw [BoxStep.apply, SortedFormula.onlyOps_boxVert, BoxStep.onlyOps, Bool.true_and]

lemma BoxStep.frameOnlyRels_relFormula (allowNeg allowImp : Bool) {αVar : FrameSort → Type*}
    {Γ : List FrameSort} :
    ∀ {s₁ s₂ : FrameSort} (st : BoxStep s₁ s₂)
      (t₁ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁)
      (t₂ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂),
      st.onlyOps allowNeg = true →
      FrameOnlyRels (FrameRel.allows allowNeg allowImp) (st.relFormula t₁ t₂)
  | .one, .one, .bboxOne, t₁, t₂, _ => frameOnlyRels_relRDiaFormula t₂ t₁
  | .one, .one, .boxMinus, t₁, t₂, _ => frameOnlyRels_rBoxDoubleFormula t₁ t₂
  | .one, .dual, .bnegPow, t₁, t₂, h => (frameOnlyRels_rNegDoubleFormula t₁ t₂).mpr h
  | .dual, .dual, .bboxDual, t₁, t₂, _ => frameOnlyRels_relRBoxFormula t₂ t₁
  | .dual, .dual, .boxVert, t₁, t₂, _ => frameOnlyRels_rDiaDoubleFormula t₁ t₂

/-- Fragment filter on `NonemptyBoxChain`: every `BoxStep` in the chain satisfies `onlyOps`. -/
def NonemptyBoxChain.onlyOps (allowNeg : Bool) :
    ∀ {s₁ s₂ : FrameSort}, NonemptyBoxChain s₁ s₂ → Bool
  | _, _, .single st => st.onlyOps allowNeg
  | _, _, .cons st rest => st.onlyOps allowNeg && rest.onlyOps allowNeg

lemma NonemptyBoxChain.onlyOps_toFormula (allowNeg allowImp : Bool) :
    ∀ {s₁ s₂ : FrameSort} (c : NonemptyBoxChain s₁ s₂) (i : ℕ),
      (c.toFormula i).onlyOps allowNeg allowImp = c.onlyOps allowNeg
  | _, _, .single st, i => by
    rw [toFormula, apply, st.onlyOps_apply, SortedFormula.onlyOps_var, Bool.and_true]
    rfl
  | _, _, .cons st rest, i => by
    change (st.apply (rest.toFormula i)).onlyOps allowNeg allowImp =
      (st.onlyOps allowNeg && rest.onlyOps allowNeg)
    rw [st.onlyOps_apply, rest.onlyOps_toFormula allowNeg allowImp i]

lemma NonemptyBoxChain.frameOnlyRels_relFormula (allowNeg allowImp : Bool)
    {αVar : FrameSort → Type*} :
    ∀ {Γ : List FrameSort} {s₁ s₂ : FrameSort} (c : NonemptyBoxChain s₁ s₂)
      (t₁ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₁)
      (t₂ : frameLang.MSTerm (fun t ↦ αVar t ⊕ BVar Γ t) s₂),
      c.onlyOps allowNeg = true →
      FrameOnlyRels (FrameRel.allows allowNeg allowImp) (c.relFormula t₁ t₂)
  | _, _, _, .single st, t₁, t₂, h => st.frameOnlyRels_relFormula allowNeg allowImp t₁ t₂ h
  | _, _, _, .cons (s₂ := sMid) st rest, t₁, t₂, h => by
    obtain ⟨hst, hrest⟩ := Bool.and_eq_true_iff.mp h
    change FrameOnlyRels (FrameRel.allows allowNeg allowImp)
      ((st.relFormula (shiftTerm t₁) (bvar0 sMid) ⊓
        rest.relFormula (bvar0 sMid) (shiftTerm t₂)).ex sMid)
    rw [frameOnlyRels_ex, frameOnlyRels_inf]
    exact ⟨st.frameOnlyRels_relFormula allowNeg allowImp _ _ hst,
      rest.frameOnlyRels_relFormula allowNeg allowImp _ _ hrest⟩

end ContainsBotAndBoxChains

section ClosedPrefixHelpers

/-- Close a bounded formula over `Δ` by existential quantifiers down to `[]` without casting
`Δ ++ []`. -/
def exsClosed {S : Type*} {L : MSLanguage S} {α : S → Type*} :
    ∀ Δ : List S, L.MSBoundedFormula α Δ → L.MSFormula α
  | [], φ => φ
  | s :: Δ, φ => exsClosed Δ (φ.ex s)

/-- Close a bounded formula over `Δ` by universal quantifiers down to `[]` without casting
`Δ ++ []`. -/
def allsClosed {S : Type*} {L : MSLanguage S} {α : S → Type*} :
    ∀ Δ : List S, L.MSBoundedFormula α Δ → L.MSFormula α
  | [], φ => φ
  | s :: Δ, φ => allsClosed Δ (φ.all s)

/-- Variable embedding from empty bound-variable context `[]` into `Δ`. -/
def liftClosedMap {S : Type*} {α : S → Type*} {Δ : List S} :
    ∀ ⦃s : S⦄, α s ⊕ BVar ([] : List S) s → α s ⊕ BVar Δ s
  | _, .inl a => .inl a
  | _, .inr v => nomatch v

/-- Lift an open formula `L.MSFormula α` into bound-variable context `Δ`. -/
def liftClosed {S : Type*} {L : MSLanguage S} {α : S → Type*} (Δ : List S)
    (φ : L.MSFormula α) : L.MSBoundedFormula α Δ :=
  φ.mapVars liftClosedMap

lemma realize_liftClosed {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} (Δ : List S) (φ : L.MSFormula α) (v : ∀ s, α s → M s)
    (ds : ∀ ⦃s⦄, BVar Δ s → M s) :
    (liftClosed Δ φ).Realize v ds ↔ φ.Realize v := by
  rw [liftClosed, MSBoundedFormula.realize_mapVars, MSFormula.realize_iff]
  have hv : (fun s a ↦ Sum.elim (v s) (@ds s) (liftClosedMap (.inl a))) = v :=
    funext fun _ ↦ funext fun _ ↦ rfl
  have hxs : (fun ⦃s⦄ u ↦ Sum.elim (v s) (@ds s) (liftClosedMap (.inr u))) = BVar.elimNil :=
    funext fun _ ↦ funext fun u ↦ nomatch u
  rw [hv, hxs]

lemma realize_exsClosed_iff {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} :
    ∀ (Δ : List S) (φ : L.MSBoundedFormula α Δ) (v : ∀ s, α s → M s),
      (exsClosed Δ φ).Realize v ↔ ∃ ds : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v ds
  | [], φ, v => by
    change φ.Realize v BVar.elimNil ↔ ∃ ds : (∀ ⦃s⦄, BVar [] s → M s), φ.Realize v ds
    exact ⟨fun h ↦ ⟨BVar.elimNil, h⟩, fun ⟨ds, h⟩ ↦ by rwa [BVar.eq_elimNil ds] at h⟩
  | s₀ :: Δ, φ, v => by
    change (exsClosed Δ (φ.ex s₀)).Realize v ↔ _
    rw [realize_exsClosed_iff Δ (φ.ex s₀) v]
    constructor
    · rintro ⟨ds, hds⟩
      rw [MSBoundedFormula.realize_ex] at hds
      rcases hds with ⟨a, ha⟩
      exact ⟨BVar.cons a ds, ha⟩
    · rintro ⟨ds, hds⟩
      refine ⟨fun _ w ↦ ds (.succ w), ?_⟩
      rw [MSBoundedFormula.realize_ex]
      refine ⟨ds .zero, ?_⟩
      have heq : BVar.cons (ds .zero) (fun ⦃s⦄ w ↦ ds (.succ w)) = ds := by
        funext s w; cases w <;> rfl
      rwa [heq]

lemma realize_allsClosed_iff {S : Type*} {L : MSLanguage S} {M : S → Type*} [L.MSStructure M]
    {α : S → Type*} :
    ∀ (Δ : List S) (φ : L.MSBoundedFormula α Δ) (v : ∀ s, α s → M s),
      (allsClosed Δ φ).Realize v ↔ ∀ ds : (∀ ⦃s⦄, BVar Δ s → M s), φ.Realize v ds
  | [], φ, v => by
    change φ.Realize v BVar.elimNil ↔ ∀ ds : (∀ ⦃s⦄, BVar [] s → M s), φ.Realize v ds
    exact ⟨fun h ds ↦ by rwa [BVar.eq_elimNil ds], fun h ↦ h BVar.elimNil⟩
  | s₀ :: Δ, φ, v => by
    change (allsClosed Δ (φ.all s₀)).Realize v ↔ _
    rw [realize_allsClosed_iff Δ (φ.all s₀) v]
    constructor
    · intro h ds
      have hds := h (fun _ w ↦ ds (.succ w))
      rw [MSBoundedFormula.realize_all] at hds
      have heq : BVar.cons (ds .zero) (fun ⦃s⦄ w ↦ ds (.succ w)) = ds := by
        funext s w; cases w <;> rfl
      rw [← heq]
      exact hds (ds .zero)
    · intro h ds
      rw [MSBoundedFormula.realize_all]
      intro a
      exact h (BVar.cons a ds)

lemma frameOnlyRels_listInf {p : ∀ {n σ}, FrameRel n σ → Bool} {αVar : FrameSort → Type*}
    {Γ : List FrameSort} (l : List (frameLang.MSBoundedFormula αVar Γ)) :
    FrameOnlyRels p (MSBoundedFormula.listInf l) ↔ ∀ φ ∈ l, FrameOnlyRels p φ := by
  induction l with
  | nil =>
    change FrameOnlyRels p ⊤ ↔ _
    simp only [frameOnlyRels_top, List.not_mem_nil, false_implies, implies_true]
  | cons φ l ih =>
    change FrameOnlyRels p (φ ⊓ MSBoundedFormula.listInf l) ↔ _
    simp only [frameOnlyRels_inf, ih, List.mem_cons, forall_eq_or_imp]

lemma frameOnlyRels_listSup {p : ∀ {n σ}, FrameRel n σ → Bool} {αVar : FrameSort → Type*}
    {Γ : List FrameSort} (l : List (frameLang.MSBoundedFormula αVar Γ)) :
    FrameOnlyRels p (MSBoundedFormula.listSup l) ↔ ∀ φ ∈ l, FrameOnlyRels p φ := by
  induction l with
  | nil =>
    change FrameOnlyRels p ⊥ ↔ _
    simp only [frameOnlyRels_bot, List.not_mem_nil, false_implies, implies_true]
  | cons φ l ih =>
    change FrameOnlyRels p (φ ⊔ MSBoundedFormula.listSup l) ↔ _
    simp only [frameOnlyRels_sup, ih, List.mem_cons, forall_eq_or_imp]

@[simp] lemma frameOnlyRels_exsClosed {p : ∀ {n σ}, FrameRel n σ → Bool}
    {αVar : FrameSort → Type*} :
    ∀ (Δ : List FrameSort) (φ : frameLang.MSBoundedFormula αVar Δ),
      FrameOnlyRels p (exsClosed Δ φ) ↔ FrameOnlyRels p φ
  | [], _ => Iff.rfl
  | s :: Δ, φ => by
    change FrameOnlyRels p (exsClosed Δ (φ.ex s)) ↔ _
    rw [frameOnlyRels_exsClosed Δ (φ.ex s), frameOnlyRels_ex]

@[simp] lemma frameOnlyRels_allsClosed {p : ∀ {n σ}, FrameRel n σ → Bool}
    {αVar : FrameSort → Type*} :
    ∀ (Δ : List FrameSort) (φ : frameLang.MSBoundedFormula αVar Δ),
      FrameOnlyRels p (allsClosed Δ φ) ↔ FrameOnlyRels p φ
  | [], _ => Iff.rfl
  | s :: Δ, φ => by
    change FrameOnlyRels p (allsClosed Δ (φ.all s)) ↔ _
    rw [frameOnlyRels_allsClosed Δ (φ.all s), frameOnlyRels_all]

@[simp] lemma frameOnlyRels_liftClosed {p : ∀ {n σ}, FrameRel n σ → Bool}
    {αVar : FrameSort → Type*} (Δ : List FrameSort) (φ : frameLang.MSFormula αVar) :
    FrameOnlyRels p (liftClosed Δ φ) ↔ FrameOnlyRels p φ :=
  frameOnlyRels_mapVars liftClosedMap φ

end ClosedPrefixHelpers

end Papers.arxiv_2503_12523
