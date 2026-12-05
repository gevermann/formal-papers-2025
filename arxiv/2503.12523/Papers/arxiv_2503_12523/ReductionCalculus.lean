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

public import Papers.arxiv_2503_12523.ReductionSyntax

/-!
# Sahlqvist Reduction Calculus and Soundness (Section 4.1)

This module formalizes the reduction rules `(R1)`--`(R9)` and rewrite rules `(R5.1)`--`(R5.9)`
of Section 4.1 of *Distribution-Free Modal Logics: Sahlqvist -- Van Benthem Correspondence*
(`arXiv:2503.12523v1`), together with soundness proofs (Lemma `\label{R1-R6}`) and exact repairs
for `(R5.6a)`, `(R5.9)`, `(R8)`, and `(R9)`.

## Main declarations

- `Papers.arxiv_2503_12523.SortedFormula.headRewrites`,
  `Papers.arxiv_2503_12523.SortedFormula.subRewrites`,
  `Papers.arxiv_2503_12523.SortedFormula.evalSet_subRewrites_sound`:
  rewrite rules (Table `\label{rewrite rules table}`) and semantic soundness.
- `Papers.arxiv_2503_12523.SoundReductionStep`,
  `Papers.arxiv_2503_12523.PaperReductionStep`,
  `Papers.arxiv_2503_12523.SoundReductionStep.equiv`,
  `Papers.arxiv_2503_12523.SoundReductionStep.frameEquiv`,
  `Papers.arxiv_2503_12523.SoundReduces.frameEquiv`:
  reduction relations (Table `\label{reduction rules}`) and Lemma `\label{R1-R6}`.
- `Papers.arxiv_2503_12523.InequalitySystem.IsSoundSahlqvist`,
  `Papers.arxiv_2503_12523.DfMLSequent.IsSoundSahlqvist`,
  `Papers.arxiv_2503_12523.DfMLSequent.isSoundSahlqvist_exists_canonical`:
  Sahlqvist definitions (Definition `\label{sahlqvist sequents and inequality systems}`) and
  canonical reduction theorem.

## Source correspondence

- `main.tex`: Tables `\label{reduction rules}` and
  `\label{rewrite rules table}`, Lemma `\label{R1-R6}`, and Definition
  `\label{sahlqvist sequents and inequality systems}`.

## Formalization Notes

Four rules in Section 4.1 fail full equivalence on general smooth frames and are separated from
`SoundReductionStep`: `(R5.6a)` (`(η ∩ ζ)'' ↦ η'' ∩ ζ''`, repaired to `(η'' ∩ ζ'')'' ↦ η'' ∩ ζ''`),
`(R5.9)` (holds under associativity of `R111`), `(R8)` (requires freshness, Galois-closed `ζ`,
`∀ u, ∃ x, R111 u u x`, and `∀ z u x, R111 z u x → u ⪯₁ z`), and `(R9)` (forward entailment holds
unconditionally; equivalence holds when `ζ` is Galois-closed). Counterexamples live in
`ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section ReductionRulesAndSoundness

universe u

/-- Unwraps two outer `.prime` constructors (`φ'' ↦ some φ`). -/
def SortedFormula.unwrapDoublePrime :
    ∀ {s : FrameSort}, SortedFormula s → Option (SortedFormula s)
  | .one, .prime (.prime α) => some α
  | .dual, .prime (.prime β) => some β
  | _, _ => none

private lemma unwrapDoublePrime_evalSet {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} {η η₀ : SortedFormula s}
    (h : SortedFormula.unwrapDoublePrime η = some η₀) :
    η₀.closure.evalSet M = η.evalSet M := by
  cases s <;> cases η with
  | prime a =>
    cases a with
    | prime a₀ =>
      simp only [SortedFormula.unwrapDoublePrime] at h
      have heq : η₀ = a₀ := Option.some.inj h.symm
      subst heq
      rfl
    | _ => simp [SortedFormula.unwrapDoublePrime] at h
  | _ => simp [SortedFormula.unwrapDoublePrime] at h

/-- Rewrite helper for `(η ∩ ζ)''`: when `paperAll = false`, only triggers when `η` and `ζ` are
already double-primed (repaired `(R5.6a)`); when `paperAll = true`, triggers unconditionally. -/
def SortedFormula.rewriteDoublePrimeInter (paperAll : Bool) {s : FrameSort}
    (η ζ : SortedFormula s) : List (SortedFormula s) :=
  match η.unwrapDoublePrime, ζ.unwrapDoublePrime with
  | some η₀, some ζ₀ => [.inter η₀.closure ζ₀.closure]
  | _, _ => if paperAll then [.inter η.closure ζ.closure] else []

private lemma evalSet_rewriteDoublePrimeInter {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} (η ζ φ' : SortedFormula s)
    (h : φ' ∈ SortedFormula.rewriteDoublePrimeInter false η ζ) :
    φ'.evalSet M = (SortedFormula.inter η ζ).closure.evalSet M := by
  dsimp only [SortedFormula.rewriteDoublePrimeInter] at h
  cases hη : η.unwrapDoublePrime with
  | none => simp [hη] at h
  | some η₀ =>
    cases hζ : ζ.unwrapDoublePrime with
    | none => simp [hη, hζ] at h
    | some ζ₀ =>
      simp only [hη, hζ, List.mem_singleton] at h
      subst h
      have e₁ := unwrapDoublePrime_evalSet M hη
      have e₂ := unwrapDoublePrime_evalSet M hζ
      cases s
      · rw [SortedFormula.evalSet_inter, e₁, e₂]
        have he : η.evalSet M = closureOne F.I (η₀.evalSet M) := by
          simpa [SortedFormula.evalSet_closure_one] using e₁.symm
        have hz : ζ.evalSet M = closureOne F.I (ζ₀.evalSet M) := by
          simpa [SortedFormula.evalSet_closure_one] using e₂.symm
        change η.evalSet M ∩ ζ.evalSet M = closureOne F.I (η.evalSet M ∩ ζ.evalSet M)
        rw [he, hz]
        exact (isGaloisOne_iff.mp (IsGaloisOne.inter (isGaloisOne_closureOne _)
          (isGaloisOne_closureOne _))).symm
      · rw [SortedFormula.evalSet_inter, e₁, e₂]
        have he : η.evalSet M = closureDual F.I (η₀.evalSet M) := by
          simpa [SortedFormula.evalSet_closure_dual] using e₁.symm
        have hz : ζ.evalSet M = closureDual F.I (ζ₀.evalSet M) := by
          simpa [SortedFormula.evalSet_closure_dual] using e₂.symm
        change η.evalSet M ∩ ζ.evalSet M = closureDual F.I (η.evalSet M ∩ ζ.evalSet M)
        rw [he, hz]
        exact (isGaloisDual_iff.mp (IsGaloisDual.inter (isGaloisDual_closureDual _)
          (isGaloisDual_closureDual _))).symm

/-- Head rewrite rules from Table `\label{rewrite rules table}`. If `paperAll = false`, only
unconditionally sound rules (including repaired `(R5.6a)`) are enabled; if `paperAll = true`, the
un-repaired paper rules `(R5.6a)` and `(R5.9)` are also enabled. -/
def SortedFormula.headRewrites (constrained : FrameSort × ℕ → Bool) (paperAll : Bool) :
    ∀ {s : FrameSort}, SortedFormula s → List (SortedFormula s)
  | .one, .prime (.diaMinus (.prime α)) => [.boxMinus (α : SortedFormula .one).closure]
  | .dual, .prime (.diaVert (.prime β)) => [.boxVert (β : SortedFormula .dual).closure]
  | .one, .prime (.diaMinus (.var .dual i)) =>
    if constrained (.dual, i) then [.boxMinus (.prime (.var .dual i))] else []
  | .dual, .prime (.diaVert (.var .one i)) =>
    if constrained (.one, i) then [.boxVert (.prime (.var .one i))] else []
  | .one, .prime (.prime (.boxMinus (.var .one i))) =>
    if constrained (.one, i) then [.boxMinus (.var .one i)] else []
  | .dual, .prime (.prime (.boxVert (.var .dual i))) =>
    if constrained (.dual, i) then [.boxVert (.var .dual i)] else []
  | .one, .prime (.prime (.prime (.var .dual i))) => [.prime (.var .dual i)]
  | .dual, .prime (.prime (.prime (.var .one i))) => [.prime (.var .one i)]
  | .one, .boxMinus (.inter ζ₁ ζ₂) => [.inter (.boxMinus ζ₁) (.boxMinus ζ₂)]
  | .dual, .boxVert (.inter ζ₁ ζ₂) => [.inter (.boxVert ζ₁) (.boxVert ζ₂)]
  | .one, .prime (.prime (.inter η ζ)) =>
    SortedFormula.rewriteDoublePrimeInter paperAll (η : SortedFormula .one) (ζ : SortedFormula .one)
  | .dual, .prime (.prime (.inter η ζ)) =>
    SortedFormula.rewriteDoublePrimeInter paperAll
      (η : SortedFormula .dual) (ζ : SortedFormula .dual)
  | .one, .prime (.union η ζ) =>
    [.inter (.prime (η : SortedFormula .dual)) (.prime (ζ : SortedFormula .dual))]
  | .dual, .prime (.union η ζ) =>
    [.inter (.prime (η : SortedFormula .one)) (.prime (ζ : SortedFormula .one))]
  | .one, .prime (.tdown (.prime (.prime α))) => [.bnegPow (.prime (α : SortedFormula .one))]
  | .one, .prime (.tdown (.var .one i)) =>
    if constrained (.one, i) then [.bnegPow (.prime (.var .one i))] else []
  | .one, .impPow (.var .one p) (.var .one q) =>
    if constrained (.one, p) && constrained (.one, q) then
      [.prime (.tright (.var .one p) (.prime (.var .one q)))]
    else []
  | .one, .impPow (.var .one p₂) (.impPow (.var .one p₁) (.var .one q)) =>
    if paperAll then [.impPow (.odot (.var .one p₁) (.var .one p₂)) (.var .one q)] else []
  | _, _ => []

/-- Congruence closure of `headRewrites` over all syntactic subformulas. -/
def SortedFormula.subRewrites (constrained : FrameSort × ℕ → Bool) (paperAll : Bool) :
    ∀ {s : FrameSort}, SortedFormula s → List (SortedFormula s)
  | _, .var s i => (SortedFormula.var s i).headRewrites constrained paperAll
  | _, .top s => (SortedFormula.top s).headRewrites constrained paperAll
  | _, .bot s => (SortedFormula.bot s).headRewrites constrained paperAll
  | _, .inter a b => (SortedFormula.inter a b).headRewrites constrained paperAll ++
    ((a.subRewrites constrained paperAll).map (fun a' ↦ .inter a' b) ++
     (b.subRewrites constrained paperAll).map (fun b' ↦ .inter a b'))
  | _, .union a b => (SortedFormula.union a b).headRewrites constrained paperAll ++
    ((a.subRewrites constrained paperAll).map (fun a' ↦ .union a' b) ++
     (b.subRewrites constrained paperAll).map (fun b' ↦ .union a b'))
  | _, .prime a => (SortedFormula.prime a).headRewrites constrained paperAll ++
    (a.subRewrites constrained paperAll).map .prime
  | _, .diaVert a => (SortedFormula.diaVert a).headRewrites constrained paperAll ++
    (a.subRewrites constrained paperAll).map .diaVert
  | _, .bboxOne a => (SortedFormula.bboxOne a).headRewrites constrained paperAll ++
    (a.subRewrites constrained paperAll).map .bboxOne
  | _, .boxMinus a => (SortedFormula.boxMinus a).headRewrites constrained paperAll ++
    (a.subRewrites constrained paperAll).map .boxMinus
  | _, .bnegPow b => (SortedFormula.bnegPow b).headRewrites constrained paperAll ++
    (b.subRewrites constrained paperAll).map .bnegPow
  | _, .odot a b => (SortedFormula.odot a b).headRewrites constrained paperAll ++
    ((a.subRewrites constrained paperAll).map (fun a' ↦ .odot a' b) ++
     (b.subRewrites constrained paperAll).map (fun b' ↦ .odot a b'))
  | _, .impPow a b => (SortedFormula.impPow a b).headRewrites constrained paperAll ++
    ((a.subRewrites constrained paperAll).map (fun a' ↦ .impPow a' b) ++
     (b.subRewrites constrained paperAll).map (fun b' ↦ .impPow a b'))
  | _, .diaMinus b => (SortedFormula.diaMinus b).headRewrites constrained paperAll ++
    (b.subRewrites constrained paperAll).map .diaMinus
  | _, .bboxDual b => (SortedFormula.bboxDual b).headRewrites constrained paperAll ++
    (b.subRewrites constrained paperAll).map .bboxDual
  | _, .boxVert b => (SortedFormula.boxVert b).headRewrites constrained paperAll ++
    (b.subRewrites constrained paperAll).map .boxVert
  | _, .tdown a => (SortedFormula.tdown a).headRewrites constrained paperAll ++
    (a.subRewrites constrained paperAll).map .tdown
  | _, .tright a b => (SortedFormula.tright a b).headRewrites constrained paperAll ++
    ((a.subRewrites constrained paperAll).map (fun a' ↦ .tright a' b) ++
     (b.subRewrites constrained paperAll).map (fun b' ↦ .tright a b'))

private theorem evalSet_headRewrites_sound {F : SortedFrame.{u}} (hF : F.IsSmooth)
    (M : SortedModel F) (constrained : FrameSort × ℕ → Bool)
    (hC : ∀ p, constrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.headRewrites constrained false → φ'.evalSet M = φ.evalSet M
  | .one, .prime (.diaMinus (.prime α)), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    let A : Set F.Z₁ := α.evalSet M
    change F.boxMinus (closureOne F.I A) = polarDual F.I (F.diaMinus (polarOne F.I A))
    rw [← polarOne_closureOne (I := F.I) A]
    exact (F.cBox_eq_boxMinus hF.2.1 (isGaloisOne_closureOne A)).symm
  | .dual, .prime (.diaVert (.prime β)), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    let B : Set F.Z₂ := β.evalSet M
    change F.boxVert (closureDual F.I B) = polarOne F.I (F.diaVert (polarDual F.I B))
    rw [← polarDual_closureDual (I := F.I) B]
    exact (F.polarOne_diaVert_polarDual_eq_boxVert hF.1 (isGaloisDual_closureDual B)).symm
  | .one, .prime (.diaMinus (.var .dual i)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      have hgal : IsGaloisDual F.I (M.valDual i) := hC (.dual, i) hc
      change F.boxMinus (polarDual F.I (M.valDual i)) =
        polarDual F.I (F.diaMinus (M.valDual i))
      rw [← F.cBox_eq_boxMinus hF.2.1 (isGaloisOne_polarDual _)]
      change polarDual F.I (F.diaMinus (closureDual F.I (M.valDual i))) =
        polarDual F.I (F.diaMinus (M.valDual i))
      rw [isGaloisDual_iff.mp hgal]
    · simp at h
  | .dual, .prime (.diaVert (.var .one i)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      have hgal : IsGaloisOne F.I (M.valOne i) := hC (.one, i) hc
      change F.boxVert (polarOne F.I (M.valOne i)) = polarOne F.I (F.diaVert (M.valOne i))
      rw [← F.polarOne_diaVert_polarDual_eq_boxVert hF.1 (isGaloisDual_polarOne _)]
      change polarOne F.I (F.diaVert (closureOne F.I (M.valOne i))) =
        polarOne F.I (F.diaVert (M.valOne i))
      rw [isGaloisOne_iff.mp hgal]
    · simp at h
  | .one, .prime (.prime (.boxMinus (.var .one i))), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      have hgal : IsGaloisOne F.I (M.valOne i) := hC (.one, i) hc
      change F.boxMinus (M.valOne i) = closureOne F.I (F.boxMinus (M.valOne i))
      rw [← F.cBox_eq_boxMinus hF.2.1 hgal]
      exact (isGaloisOne_iff.mp (isGaloisOne_polarDual _)).symm
    · simp at h
  | .dual, .prime (.prime (.boxVert (.var .dual i))), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      have hgal : IsGaloisDual F.I (M.valDual i) := hC (.dual, i) hc
      change F.boxVert (M.valDual i) = closureDual F.I (F.boxVert (M.valDual i))
      rw [← F.polarOne_diaVert_polarDual_eq_boxVert hF.1 hgal]
      exact (isGaloisDual_iff.mp (isGaloisDual_polarOne _)).symm
    · simp at h
  | .one, .prime (.prime (.prime (.var .dual i))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    change polarDual F.I (M.valDual i) = polarDual F.I (closureDual F.I (M.valDual i))
    exact (polarDual_closureDual (I := F.I) (M.valDual i)).symm
  | .dual, .prime (.prime (.prime (.var .one i))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    change polarOne F.I (M.valOne i) = polarOne F.I (closureOne F.I (M.valOne i))
    exact (polarOne_closureOne (I := F.I) (M.valOne i)).symm
  | .one, .boxMinus (.inter ζ₁ ζ₂), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    ext x; simp only [SortedFormula.evalSet_inter, SortedFormula.evalSet_boxMinus,
      SortedFrame.mem_boxMinus_iff, Set.mem_inter_iff]
    exact ⟨fun h z hz ↦ ⟨h.1 z hz, h.2 z hz⟩,
      fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩⟩
  | .dual, .boxVert (.inter ζ₁ ζ₂), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    ext y; simp only [SortedFormula.evalSet_inter, SortedFormula.evalSet_boxVert,
      SortedFrame.mem_boxVert_iff, Set.mem_inter_iff]
    exact ⟨fun h v hv ↦ ⟨h.1 v hv, h.2 v hv⟩,
      fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩⟩
  | .one, .prime (.prime (.inter η ζ)), φ', h => by
    let η₀ : SortedFormula .one := η
    let ζ₀ : SortedFormula .one := ζ
    change φ' ∈ SortedFormula.rewriteDoublePrimeInter false η₀ ζ₀ at h
    exact evalSet_rewriteDoublePrimeInter M η₀ ζ₀ φ' h
  | .dual, .prime (.prime (.inter η ζ)), φ', h => by
    let η₀ : SortedFormula .dual := η
    let ζ₀ : SortedFormula .dual := ζ
    change φ' ∈ SortedFormula.rewriteDoublePrimeInter false η₀ ζ₀ at h
    exact evalSet_rewriteDoublePrimeInter M η₀ ζ₀ φ' h
  | .one, .prime (.union η ζ), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    change polarDual F.I (η.evalSet M) ∩ polarDual F.I (ζ.evalSet M) =
      polarDual F.I (η.evalSet M ∪ ζ.evalSet M)
    exact (polarDual_union (I := F.I) (η.evalSet M) (ζ.evalSet M)).symm
  | .dual, .prime (.union η ζ), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    change polarOne F.I (η.evalSet M) ∩ polarOne F.I (ζ.evalSet M) =
      polarOne F.I (η.evalSet M ∪ ζ.evalSet M)
    exact (polarOne_union (I := F.I) (η.evalSet M) (ζ.evalSet M)).symm
  | .one, .prime (.tdown (.prime (.prime α))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h
    let A : Set F.Z₁ := α.evalSet M
    change F.bnegPow (polarOne F.I A) = polarDual F.I (F.tdown (closureOne F.I A))
    rw [← polarOne_closureOne (I := F.I) A]
    have hc := F.cWN_eq_bnegPow hF.2.2.1 (closureOne F.I A)
    change polarDual F.I (F.tdown (closureOne F.I A)) =
      F.bnegPow (polarOne F.I (closureOne F.I A)) at hc
    exact hc.symm
  | .one, .prime (.tdown (.var .one i)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      change F.bnegPow (polarOne F.I (M.valOne i)) = polarDual F.I (F.tdown (M.valOne i))
      exact (F.cWN_eq_bnegPow hF.2.2.1 (M.valOne i)).symm
    · simp at h
  | .one, .impPow (.var .one p) (.var .one q), φ', h => by
    simp only [SortedFormula.headRewrites, Bool.and_eq_true] at h
    split_ifs at h with hc
    · simp only [List.mem_singleton] at h; subst h
      have hgal : IsGaloisOne F.I (M.valOne q) := hC (.one, q) hc.2
      change polarDual F.I (F.tright (M.valOne p) (polarOne F.I (M.valOne q))) =
        F.impPow (M.valOne p) (M.valOne q)
      exact F.cImp_eq_impPow hF.2.2.2 (M.valOne p) hgal
    · simp at h
  | .one, .impPow (.var .one _) (.impPow (.var .one _) (.var .one _)), _, h => by
    simp [SortedFormula.headRewrites] at h

theorem SortedFormula.evalSet_subRewrites_sound {F : SortedFrame.{u}} (hF : F.IsSmooth)
    (M : SortedModel F) (constrained : FrameSort × ℕ → Bool)
    (hC : ∀ p, constrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.subRewrites constrained false → φ'.evalSet M = φ.evalSet M
  | s, .var _ _, φ', h | s, .top _, φ', h | s, .bot _, φ', h => by
    simp only [subRewrites] at h
    exact evalSet_headRewrites_sound hF M constrained hC h
  | _, .inter a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp only [evalSet_inter]; rw [evalSet_subRewrites_sound hF M constrained hC ha']
    · simp only [evalSet_inter]; rw [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .union a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp only [evalSet_union]; rw [evalSet_subRewrites_sound hF M constrained hC ha']
    · simp only [evalSet_union]; rw [evalSet_subRewrites_sound hF M constrained hC hb']
  | .one, .prime a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · let a₀ : SortedFormula .dual := a
      let a'₀ : SortedFormula .dual := a'
      have ih : a'₀.evalSet M = a₀.evalSet M :=
        evalSet_subRewrites_sound hF M constrained hC ha'
      change polarDual F.I (a'₀.evalSet M) = polarDual F.I (a₀.evalSet M)
      exact congrArg (polarDual F.I) ih
  | .dual, .prime a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · let a₀ : SortedFormula .one := a
      let a'₀ : SortedFormula .one := a'
      have ih : a'₀.evalSet M = a₀.evalSet M :=
        evalSet_subRewrites_sound hF M constrained hC ha'
      change polarOne F.I (a'₀.evalSet M) = polarOne F.I (a₀.evalSet M)
      exact congrArg (polarOne F.I) ih
  | _, .diaVert a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC ha']
  | _, .bboxOne a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC ha']
  | _, .boxMinus a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC ha']
  | _, .bnegPow b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .odot a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp only [evalSet_odot]; rw [evalSet_subRewrites_sound hF M constrained hC ha']
    · simp only [evalSet_odot]; rw [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .impPow a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp only [evalSet_impPow]; rw [evalSet_subRewrites_sound hF M constrained hC ha']
    · simp only [evalSet_impPow]; rw [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .diaMinus b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .bboxDual b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .boxVert b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC hb']
  | _, .tdown a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp [evalSet_subRewrites_sound hF M constrained hC ha']
  | _, .tright a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact evalSet_headRewrites_sound hF M constrained hC htop
    · simp only [evalSet_tright]; rw [evalSet_subRewrites_sound hF M constrained hC ha']
    · simp only [evalSet_tright]; rw [evalSet_subRewrites_sound hF M constrained hC hb']

/-- Sound single-step reduction relation on `InequalitySystem s` using only unconditionally sound
rules from Table `\label{reduction rules}` (with `(R5.6a)` repaired to `(η'' ∩ ζ'')'' ↦ η'' ∩ ζ''`,
and excluding `(R5.9)`, `(R8)`, `(R9)`). -/
inductive SoundReductionStep : ∀ {s : FrameSort}, InequalitySystem s → InequalitySystem s → Prop
  | r1 {s : FrameSort} (stb₁ stb₂ : List (FrameSort × ℕ)) (p : FrameSort × ℕ)
      (cvc : List ChangeVarConstraint) (ant cons : SortedFormula s)
      (hnot : p ∉ ant.vars ∧ p ∉ cons.vars) :
      SoundReductionStep ⟨stb₁ ++ p :: stb₂, cvc, ant, cons⟩
        ⟨stb₁ ++ stb₂, cvc, ant, cons⟩
  | r2 {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ cons : SortedFormula s) (hprimed : cons.isPrimedInter = true) :
      SoundReductionStep ⟨stb, cvc, ζ.closure, cons⟩ ⟨stb, cvc, ζ, cons⟩
  | r4 {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant cons : SortedFormula s) (p : FrameSort × ℕ)
      (hoccurs : p ∈ ant.vars ∨ p ∈ cons.vars)
      (hdp : ant.occursOnlyDoublePrimed p = true ∧ cons.occursOnlyDoublePrimed p = true) :
      SoundReductionStep ⟨stb, cvc, ant, cons⟩
        ⟨stb ++ [p], cvc, ant.substDoublePrimed p, cons.substDoublePrimed p⟩
  | r5_ant {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant ant' cons : SortedFormula s)
      (hrew : ant' ∈ ant.subRewrites (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) false) :
      SoundReductionStep ⟨stb, cvc, ant, cons⟩ ⟨stb, cvc, ant', cons⟩
  | r5_cons {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant cons cons' : SortedFormula s)
      (hrew : cons' ∈ cons.subRewrites
        (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) false) :
      SoundReductionStep ⟨stb, cvc, ant, cons⟩ ⟨stb, cvc, ant, cons'⟩
  | r6 {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant cons : SortedFormula s) (p : FrameSort × ℕ) (qIdx : ℕ)
      (hoccurs : p ∈ ant.vars ∨ p ∈ cons.vars)
      (hsp : ant.occursOnlySinglePrimed p = true ∧ cons.occursOnlySinglePrimed p = true)
      (hfresh : (p.1.flip, qIdx) ∉ (⟨stb, cvc, ant, cons⟩ : InequalitySystem s).vars) :
      SoundReductionStep ⟨stb, cvc, ant, cons⟩
        ⟨stb, cvc ++ [⟨p.1.flip, qIdx, p.2⟩],
          ant.substSinglePrimed p qIdx, cons.substSinglePrimed p qIdx⟩
  | r7_imp (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (α η ζ : SortedFormula .one) :
      SoundReductionStep ⟨stb, cvc, α, .impPow η ζ⟩ ⟨stb, cvc, .odot η α, ζ⟩
  | r7_diaVert (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (α η : SortedFormula .one) :
      SoundReductionStep ⟨stb, cvc, .diaVert α.closure, η⟩ ⟨stb, cvc, α.closure, .bboxOne η⟩
  | r7_diaMinus (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (β δ : SortedFormula .dual) :
      SoundReductionStep ⟨stb, cvc, .diaMinus β.closure, δ⟩ ⟨stb, cvc, β.closure, .bboxDual δ⟩

/-- Special case `(R3)` of `(R2)`: `ζ'' ≤_s ξ'' ↦ ζ ≤_s ξ''`. -/
lemma SoundReductionStep.r3 {s : FrameSort} (stb : List (FrameSort × ℕ))
    (cvc : List ChangeVarConstraint) (ζ ξ : SortedFormula s) :
    SoundReductionStep ⟨stb, cvc, ζ.closure, ξ.closure⟩ ⟨stb, cvc, ζ, ξ.closure⟩ :=
  SoundReductionStep.r2 stb cvc ζ ξ.closure (by cases s <;> rfl)

/-- Full paper reduction relation of Table `\label{reduction rules}` (additionally permitting
the un-repaired `(R5.6a)`, `(R5.9)`, `(R8)`, and `(R9)`). -/
inductive PaperReductionStep : ∀ {s : FrameSort}, InequalitySystem s → InequalitySystem s → Prop
  | of_sound {s : FrameSort} {S₁ S₂ : InequalitySystem s} :
      SoundReductionStep S₁ S₂ → PaperReductionStep S₁ S₂
  | r5_paper_ant {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant ant' cons : SortedFormula s)
      (hrew : ant' ∈ ant.subRewrites (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) true) :
      PaperReductionStep ⟨stb, cvc, ant, cons⟩ ⟨stb, cvc, ant', cons⟩
  | r5_paper_cons {s : FrameSort} (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ant cons cons' : SortedFormula s)
      (hrew : cons' ∈ cons.subRewrites
        (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩) true) :
      PaperReductionStep ⟨stb, cvc, ant, cons⟩ ⟨stb, cvc, ant, cons'⟩
  | r8 (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ ξ : SortedFormula .one) (pIdx : ℕ) :
      PaperReductionStep ⟨stb, cvc, .impPow ζ (.var .one pIdx), .impPow ξ (.var .one pIdx)⟩
        ⟨stb, cvc, ξ, ζ⟩
  | r9_one (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ cons : SortedFormula .one) (pIdx : ℕ) (hcons : cons.isPrimedInter = true)
      (hc : (⟨stb, cvc, .inter ζ.closure (.boxMinus (.var .one pIdx)), cons⟩ :
        InequalitySystem .one).isConstrained (.one, pIdx) = true) :
      PaperReductionStep ⟨stb, cvc, .inter ζ.closure (.boxMinus (.var .one pIdx)), cons⟩
        ⟨stb, cvc, .inter ζ (.boxMinus (.var .one pIdx)), cons⟩
  | r9_dual (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ cons : SortedFormula .dual) (pIdx : ℕ) (hcons : cons.isPrimedInter = true)
      (hc : (⟨stb, cvc, .inter ζ.closure (.boxVert (.var .dual pIdx)), cons⟩ :
        InequalitySystem .dual).isConstrained (.dual, pIdx) = true) :
      PaperReductionStep ⟨stb, cvc, .inter ζ.closure (.boxVert (.var .dual pIdx)), cons⟩
        ⟨stb, cvc, .inter ζ (.boxVert (.var .dual pIdx)), cons⟩
  | r9_one_left (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ cons : SortedFormula .one) (pIdx : ℕ) (hcons : cons.isPrimedInter = true)
      (hc : (⟨stb, cvc, .inter (.boxMinus (.var .one pIdx)) ζ.closure, cons⟩ :
        InequalitySystem .one).isConstrained (.one, pIdx) = true) :
      PaperReductionStep ⟨stb, cvc, .inter (.boxMinus (.var .one pIdx)) ζ.closure, cons⟩
        ⟨stb, cvc, .inter (.boxMinus (.var .one pIdx)) ζ, cons⟩
  | r9_dual_left (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
      (ζ cons : SortedFormula .dual) (pIdx : ℕ) (hcons : cons.isPrimedInter = true)
      (hc : (⟨stb, cvc, .inter (.boxVert (.var .dual pIdx)) ζ.closure, cons⟩ :
        InequalitySystem .dual).isConstrained (.dual, pIdx) = true) :
      PaperReductionStep ⟨stb, cvc, .inter (.boxVert (.var .dual pIdx)) ζ.closure, cons⟩
        ⟨stb, cvc, .inter (.boxVert (.var .dual pIdx)) ζ, cons⟩

private lemma holds_updateAt_closure {F : SortedFrame.{u}} (M : SortedModel F)
    (p : FrameSort × ℕ) (c : ChangeVarConstraint) (hc : c.Holds M) :
    c.Holds (M.updateAt p.1 p.2 (closureAt F.I p.1 (M.valAt p.1 p.2))) := by
  let A := closureAt F.I p.1 (M.valAt p.1 p.2)
  let M' := M.updateAt p.1 p.2 A
  cases hs : c.sort with
  | one =>
    rw [c.holds_one hs M']
    have hco := (c.holds_one hs M).mp hc
    have hr : M'.valDual c.rhsIdx =
        if p = (.dual, c.rhsIdx) then closureDual F.I (M.valDual c.rhsIdx)
        else M.valDual c.rhsIdx := by
      split_ifs with hp
      · obtain rfl := hp; exact M.valAt_updateAt_self .dual c.rhsIdx _
      · exact M.valAt_updateAt_ne hp A
    have hpol : polarDual F.I (M'.valDual c.rhsIdx) = polarDual F.I (M.valDual c.rhsIdx) := by
      rw [hr]; split_ifs
      · exact polarDual_closureDual _
      · rfl
    rw [hpol]
    by_cases h1 : p = (.one, c.lhsIdx)
    · have hl : M'.valOne c.lhsIdx = closureOne F.I (M.valOne c.lhsIdx) := by
        cases h1; exact M.valAt_updateAt_self .one c.lhsIdx _
      rw [hl, hco, isGaloisOne_iff.mp (isGaloisOne_polarDual _)]
    · rw [show M'.valOne c.lhsIdx = M.valOne c.lhsIdx from M.valAt_updateAt_ne h1 A, hco]
  | dual =>
    rw [c.holds_dual hs M']
    have hco := (c.holds_dual hs M).mp hc
    have hr : M'.valOne c.rhsIdx =
        if p = (.one, c.rhsIdx) then closureOne F.I (M.valOne c.rhsIdx)
        else M.valOne c.rhsIdx := by
      split_ifs with hp
      · obtain rfl := hp; exact M.valAt_updateAt_self .one c.rhsIdx _
      · exact M.valAt_updateAt_ne hp A
    have hpol : polarOne F.I (M'.valOne c.rhsIdx) = polarOne F.I (M.valOne c.rhsIdx) := by
      rw [hr]; split_ifs
      · exact polarOne_closureOne _
      · rfl
    rw [hpol]
    by_cases h1 : p = (.dual, c.lhsIdx)
    · have hl : M'.valDual c.lhsIdx = closureDual F.I (M.valDual c.lhsIdx) := by
        cases h1; exact M.valAt_updateAt_self .dual c.lhsIdx _
      rw [hl, hco, isGaloisDual_iff.mp (isGaloisDual_polarOne _)]
    · rw [show M'.valDual c.lhsIdx = M.valDual c.lhsIdx from M.valAt_updateAt_ne h1 A, hco]

/-- Lemma `\label{R1-R6}` (pointwise model equivalence): every `SoundReductionStep` preserves
`InequalitySystem.Equiv F` on any smooth frame `F`. -/
theorem SoundReductionStep.equiv {F : SortedFrame.{u}} (hF : F.IsSmooth)
    {s : FrameSort} {S₁ S₂ : InequalitySystem s} (hstep : SoundReductionStep S₁ S₂) :
    InequalitySystem.Equiv F S₁ S₂ := by
  intro M hM₁ hM₂
  cases hstep with
  | r1 => exact Iff.rfl
  | r2 _ _ ζ cons hprimed =>
    have hgal := SortedFormula.isGaloisAt_of_isPrimedInter M hprimed
    have hev : ζ.closure.evalSet M = closureAt F.I s (ζ.evalSet M) :=
      SortedFormula.evalSet_closure_eq_closureAt M ζ
    change ζ.closure.evalSet M ⊆ cons.evalSet M ↔ ζ.evalSet M ⊆ cons.evalSet M
    rw [hev]; exact closureAt_subset_iff (W := ζ.evalSet M) hgal
  | r4 _ _ ant cons p _ _ =>
    have hp : IsGaloisAt F.I p.1 (M.valAt p.1 p.2) :=
      (isGaloisAt_iff).mpr
        (Set.Subset.antisymm (hM₂.1 p (List.mem_append_right _ (List.mem_singleton_self p)))
          (subset_closureAt _))
    change ant.evalSet M ⊆ cons.evalSet M ↔
      (ant.substDoublePrimed p).evalSet M ⊆ (cons.substDoublePrimed p).evalSet M
    rw [SortedFormula.evalSet_substDoublePrimed_of_closed M p hp ant,
      SortedFormula.evalSet_substDoublePrimed_of_closed M p hp cons]
  | r5_ant stb cvc ant ant' cons hrew =>
    have hC : ∀ p, (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩ p) = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) :=
      fun _ hp ↦ InequalitySystem.isGaloisAt_of_isConstrained hM₁ hp
    have heq := SortedFormula.evalSet_subRewrites_sound hF M _ hC hrew
    change ant.evalSet M ⊆ cons.evalSet M ↔ ant'.evalSet M ⊆ cons.evalSet M
    rw [heq]
  | r5_cons stb cvc ant cons cons' hrew =>
    have hC : ∀ p, (InequalitySystem.isConstrained ⟨stb, cvc, ant, cons⟩ p) = true →
        IsGaloisAt F.I p.1 (M.valAt p.1 p.2) :=
      fun _ hp ↦ InequalitySystem.isGaloisAt_of_isConstrained hM₁ hp
    have heq := SortedFormula.evalSet_subRewrites_sound hF M _ hC hrew
    change ant.evalSet M ⊆ cons.evalSet M ↔ ant.evalSet M ⊆ cons'.evalSet M
    rw [heq]
  | r6 _ cvc ant cons p qIdx _ _ _ =>
    have hq : M.valAt p.1.flip qIdx = galoisAt F.I p.1 (M.valAt p.1 p.2) := by
      let c : ChangeVarConstraint := ⟨p.1.flip, qIdx, p.2⟩
      have hc := hM₂.2 c (List.mem_append_right _ (List.mem_singleton_self _))
      cases hp : p.1 with
      | one => exact (c.holds_dual (by simp [c, hp]) M).mp hc
      | dual => exact (c.holds_one (by simp [c, hp]) M).mp hc
    change ant.evalSet M ⊆ cons.evalSet M ↔
      (ant.substSinglePrimed p qIdx).evalSet M ⊆ (cons.substSinglePrimed p qIdx).evalSet M
    rw [SortedFormula.evalSet_substSinglePrimed M p qIdx hq ant,
      SortedFormula.evalSet_substSinglePrimed M p qIdx hq cons]
  | r7_imp =>
    change _ ⊆ F.impPow _ _ ↔ F.odot _ _ ⊆ _; exact (F.odot_subset_iff_subset_impPow _ _ _).symm
  | r7_diaVert =>
    change F.diaVert _ ⊆ _ ↔ _ ⊆ F.bboxOne _; exact F.diaVert_subset_iff_subset_bboxOne _ _
  | r7_diaMinus =>
    change F.diaMinus _ ⊆ _ ↔ _ ⊆ F.bboxDual _; exact F.diaMinus_subset_iff_subset_bboxDual _ _

/-- Lemma `\label{R1-R6}` (frame-validity equivalence): every `SoundReductionStep` preserves
frame-wide validity across constraint-satisfying models on any smooth frame `F` (including
`(R1)`, `(R4)`, and `(R6)` where constraint sets differ). -/
theorem SoundReductionStep.frameEquiv {F : SortedFrame.{u}} (hF : F.IsSmooth)
    {s : FrameSort} {S₁ S₂ : InequalitySystem s} (hstep : SoundReductionStep S₁ S₂) :
    InequalitySystem.FrameEquiv F S₁ S₂ := by
  have heq := hstep.equiv hF
  cases hstep with
  | r1 stb₁ stb₂ p cvc ant cons hnot =>
    refine ⟨fun h M hM₂ ↦ ?_, fun h M hM₁ ↦ h M ⟨fun r hr ↦ hM₁.1 r ?_, hM₁.2⟩⟩
    · let M' := M.updateAt p.1 p.2 (closureAt F.I p.1 (M.valAt p.1 p.2))
      have hM'₁ :
          (InequalitySystem.mk (stb₁ ++ p :: stb₂) cvc ant cons).SatisfiesConstraints M' := by
        refine ⟨fun r hr ↦ ?_, fun c hc ↦ holds_updateAt_closure M p c (hM₂.2 c hc)⟩
        by_cases heqr : r = p
        · subst heqr; rw [M.valAt_updateAt_self]
          exact subset_of_eq (isGaloisAt_iff.mp (isGaloisAt_closureAt _))
        · rw [M.valAt_updateAt_ne (Ne.symm heqr)]
          rcases List.mem_append.mp hr with hl | hr'
          · exact hM₂.1 r (List.mem_append_left _ hl)
          · rcases List.mem_cons.mp hr' with rfl | ht
            · exact absurd rfl heqr
            · exact hM₂.1 r (List.mem_append_right _ ht)
      have hM'₂ : (InequalitySystem.mk (stb₁ ++ stb₂) cvc ant cons).SatisfiesConstraints M' :=
        ⟨fun r hr ↦ hM'₁.1 r (by
          rcases List.mem_append.mp hr with hl | hr'
          · exact List.mem_append_left _ hl
          · exact List.mem_append_right _ (List.mem_cons_of_mem p hr')), hM'₁.2⟩
      have hv := (heq M' hM'₁ hM'₂).mp (h M' hM'₁)
      have ha : ant.evalSet M' = ant.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ant
        fun r hr ↦ M.valAt_updateAt_ne (fun heqr ↦ hnot.1 (by
          have hp : p = r := Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)
          exact hp ▸ hr)) _
      have hc : cons.evalSet M' = cons.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M cons
        fun r hr ↦ M.valAt_updateAt_ne (fun heqr ↦ hnot.2 (by
          have hp : p = r := Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)
          exact hp ▸ hr)) _
      change ant.evalSet M ⊆ cons.evalSet M; rw [← ha, ← hc]; exact hv
    · rcases List.mem_append.mp hr with hl | hr'
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_cons_of_mem p hr')
  | r2 | r5_ant | r5_cons | r7_imp | r7_diaVert | r7_diaMinus =>
    exact ⟨fun h M hM ↦ (heq M hM hM).mp (h M hM), fun h M hM ↦ (heq M hM hM).mpr (h M hM)⟩
  | r4 stb cvc ant cons p _ hdp =>
    refine ⟨fun h M hM₂ ↦ ?_, fun h M hM₁ ↦ ?_⟩
    · have hM₁ : (InequalitySystem.mk stb cvc ant cons).SatisfiesConstraints M :=
        ⟨fun r hr ↦ hM₂.1 r (List.mem_append_left _ hr), hM₂.2⟩
      exact (heq M hM₁ hM₂).mp (h M hM₁)
    · let M' := M.updateAt p.1 p.2 (closureAt F.I p.1 (M.valAt p.1 p.2))
      have hM'₁ : (InequalitySystem.mk stb cvc ant cons).SatisfiesConstraints M' := by
        refine ⟨fun r hr ↦ ?_, fun c hc ↦ holds_updateAt_closure M p c (hM₁.2 c hc)⟩
        by_cases heqr : r = p
        · subst heqr; rw [M.valAt_updateAt_self]
          exact subset_of_eq (isGaloisAt_iff.mp (isGaloisAt_closureAt _))
        · rw [M.valAt_updateAt_ne (Ne.symm heqr)]; exact hM₁.1 r hr
      have hM'₂ : (InequalitySystem.mk (stb ++ [p]) cvc
          (ant.substDoublePrimed p) (cons.substDoublePrimed p)).SatisfiesConstraints M' := by
        refine ⟨fun r hr ↦ ?_, hM'₁.2⟩
        rcases List.mem_append.mp hr with hl | hr'
        · exact hM'₁.1 r hl
        · rcases List.mem_singleton.mp hr' with rfl; rw [M.valAt_updateAt_self]
          exact subset_of_eq (isGaloisAt_iff.mp (isGaloisAt_closureAt _))
      have hv := h M' hM'₂
      change ant.evalSet M ⊆ cons.evalSet M
      rw [← SortedFormula.evalSet_substDoublePrimed_update M p ant hdp.1,
        ← SortedFormula.evalSet_substDoublePrimed_update M p cons hdp.2]
      exact hv
  | r6 stb cvc ant cons p qIdx _ _ hfresh =>
    refine ⟨fun h M hM₂ ↦ ?_, fun h M hM₁ ↦ ?_⟩
    · have hM₁ : (InequalitySystem.mk stb cvc ant cons).SatisfiesConstraints M :=
        ⟨hM₂.1, fun c hc ↦ hM₂.2 c (List.mem_append_left _ hc)⟩
      exact (heq M hM₁ hM₂).mp (h M hM₁)
    · let qVal : Set (F.carrier p.1.flip) := galoisAt F.I p.1 (M.valAt p.1 p.2)
      let M' := M.updateAt p.1.flip qIdx qVal
      have hM'₁ : (InequalitySystem.mk stb cvc ant cons).SatisfiesConstraints M' :=
        (InequalitySystem.satisfiesConstraints_update_fresh ⟨stb, cvc, ant, cons⟩
          M hfresh qVal).mpr hM₁
      have hM'₂ : (InequalitySystem.mk stb (cvc ++ [⟨p.1.flip, qIdx, p.2⟩])
          (ant.substSinglePrimed p qIdx) (cons.substSinglePrimed p qIdx)).SatisfiesConstraints
            M' := by
        refine ⟨hM'₁.1, fun c hc ↦ ?_⟩
        rcases List.mem_append.mp hc with hl | hr
        · exact hM'₁.2 c hl
        · rcases List.mem_singleton.mp hr with rfl
          have hne : (p.1.flip, qIdx) ≠ p := fun h0 ↦
            by have := congrArg Prod.fst h0; cases hp : p.1 <;> simp [hp] at this
          rcases p with ⟨sp, pIdx⟩
          cases sp with
          | one =>
            rw [ChangeVarConstraint.holds_dual rfl M']
            have hs1 : M'.valDual qIdx = polarOne F.I (M.valOne pIdx) :=
              M.valAt_updateAt_self .dual qIdx qVal
            have hv1 : M'.valOne pIdx = M.valOne pIdx := M.valAt_updateAt_ne hne qVal
            rw [hs1, hv1]
          | dual =>
            rw [ChangeVarConstraint.holds_one rfl M']
            have hs1 : M'.valOne qIdx = polarDual F.I (M.valDual pIdx) :=
              M.valAt_updateAt_self .one qIdx qVal
            have hv1 : M'.valDual pIdx = M.valDual pIdx := M.valAt_updateAt_ne hne qVal
            rw [hs1, hv1]
      have hv := (heq M' hM'₁ hM'₂).mpr (h M' hM'₂)
      have ha : ant.evalSet M' = ant.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ant
        fun r hr ↦ M.valAt_updateAt_ne (s₁ := p.1.flip) (i₁ := qIdx) (fun heqr ↦ hfresh
          (InequalitySystem.mem_vars_ant (S := ⟨stb, cvc, ant, cons⟩) (by
            rwa [Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)]))) qVal
      have hc : cons.evalSet M' = cons.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M cons
        fun r hr ↦ M.valAt_updateAt_ne (s₁ := p.1.flip) (i₁ := qIdx) (fun heqr ↦ hfresh
          (InequalitySystem.mem_vars_cons (S := ⟨stb, cvc, ant, cons⟩) (by
            rwa [Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)]))) qVal
      change ant.evalSet M ⊆ cons.evalSet M; rw [← ha, ← hc]; exact hv

/-- Repaired `(R5.9)`: holds when `R111` satisfies the associativity law. -/
theorem impPow_impPow_eq_odot_impPow_of_assoc {F : SortedFrame.{u}}
    (hassoc : ∀ w x u₁ u₂ : F.Z₁,
      (∃ z : F.Z₁, F.R111 z u₂ x ∧ F.R111 w u₁ z) ↔
      (∃ r : F.Z₁, F.R111 r u₁ u₂ ∧ F.R111 w r x))
    (U₁ U₂ W : Set F.Z₁) :
    F.impPow U₂ (F.impPow U₁ W) = F.impPow (F.odot U₁ U₂) W := by
  ext x
  simp only [SortedFrame.mem_impPow_iff, SortedFrame.mem_odot_iff]
  constructor
  · intro h w r ⟨u₁, u₂, hu₁, hu₂, hR⟩ hRw
    obtain ⟨z, hRz, hRwz⟩ := (hassoc w x u₁ u₂).mpr ⟨r, hR, hRw⟩
    exact h z u₂ hu₂ hRz w u₁ hu₁ hRwz
  · intro h z u₂ hu₂ hRz w u₁ hu₁ hRw
    obtain ⟨r, hRr, hRwr⟩ := (hassoc w x u₁ u₂).mp ⟨z, hRz, hRw⟩
    exact h w r ⟨u₁, u₂, hu₁, hu₂, hRr⟩ hRwr

/-- Repaired `(R8)` backward direction: `ξ ≤₁ ζ` always entails `ζ ↣ P ≤₁ ξ ↣ P`. -/
theorem r8_backward {F : SortedFrame.{u}} (M : SortedModel F)
    (ζ ξ : SortedFormula .one) (pIdx : ℕ) :
    ζ.evalSet M ⊇ ξ.evalSet M →
      (SortedFormula.impPow ζ (.var .one pIdx)).evalSet M ⊆
        (SortedFormula.impPow ξ (.var .one pIdx)).evalSet M := by
  intro hsub x hx z u hu hR; exact hx z u (hsub hu) hR

/-- Repaired `(R8)` full frame-validity equivalence under explicit freshness, Galois stability of
`ζ`, and `R111` reflexivity/monotonicity hypotheses. -/
theorem r8_frameEquiv_repaired {F : SortedFrame.{u}}
    (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
    (ζ ξ : SortedFormula .one) (pIdx : ℕ)
    (hfresh : (.one, pIdx) ∉ (InequalitySystem.mk stb cvc ξ ζ).vars)
    (hgal : ∀ M : SortedModel F,
      (InequalitySystem.mk stb cvc ξ ζ).SatisfiesConstraints M →
      IsGaloisOne F.I (ζ.evalSet M))
    (hrefl : ∀ u : F.Z₁, ∃ x : F.Z₁, F.R111 u u x)
    (hup : ∀ z u x : F.Z₁, F.R111 z u x → preceqOne F.I u z) :
    InequalitySystem.FrameEquiv F
      ⟨stb, cvc, .impPow ζ (.var .one pIdx), .impPow ξ (.var .one pIdx)⟩
      ⟨stb, cvc, ξ, ζ⟩ := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ r8_backward M ζ ξ pIdx (h M hM)⟩
  let S₀ := InequalitySystem.mk stb cvc ξ ζ
  let M' := M.updateAt .one pIdx (ζ.evalSet M)
  have hM' : S₀.SatisfiesConstraints M' :=
    (InequalitySystem.satisfiesConstraints_update_fresh S₀ M hfresh (ζ.evalSet M)).mpr hM
  have hv := h M' hM'
  have hζ_eq : ζ.evalSet M' = ζ.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ζ
    fun r hr ↦ M.valAt_updateAt_ne (s₁ := .one) (i₁ := pIdx) (fun heqr ↦ hfresh
      (InequalitySystem.mem_vars_cons (S := S₀) (by
        rwa [Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)]))) (ζ.evalSet M)
  have hξ_eq : ξ.evalSet M' = ξ.evalSet M := SortedFormula.evalSet_eq_of_agreeOn M' M ξ
    fun r hr ↦ M.valAt_updateAt_ne (s₁ := .one) (i₁ := pIdx) (fun heqr ↦ hfresh
      (InequalitySystem.mem_vars_ant (S := S₀) (by
        rwa [Prod.ext (congrArg Prod.fst heqr) (congrArg Prod.snd heqr)]))) (ζ.evalSet M)
  have hp_eq : M'.valOne pIdx = ζ.evalSet M := M.valAt_updateAt_self .one pIdx (ζ.evalSet M)
  have hgalζ : IsGaloisOne F.I (ζ.evalSet M) := hgal M hM
  intro u hu
  obtain ⟨x, hxR⟩ := hrefl u
  have hx_lhs : x ∈ (SortedFormula.impPow ζ (.var .one pIdx)).evalSet M' := by
    simp only [SortedFormula.evalSet_impPow, SortedFrame.mem_impPow_iff,
      SortedFormula.evalSet_var_one, hζ_eq, hp_eq]
    intro z w hw hRzw; exact gammaOne_subset_of_mem hgalζ hw (hup z w x hRzw)
  have hx_rhs : x ∈ (SortedFormula.impPow ξ (.var .one pIdx)).evalSet M' := hv hx_lhs
  simp only [SortedFormula.evalSet_impPow, SortedFrame.mem_impPow_iff,
    SortedFormula.evalSet_var_one, hξ_eq, hp_eq] at hx_rhs
  exact hx_rhs u u hu hxR

/-- Repaired `(R9)` forward entailment: `ζ'' ∩ ⊞ P ≤ ξ` always entails `ζ ∩ ⊞ P ≤ ξ`. -/
theorem r9_forward {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} (ζ boxP cons : SortedFormula s) :
    (SortedFormula.inter ζ.closure boxP).evalSet M ⊆ cons.evalSet M →
      (SortedFormula.inter ζ boxP).evalSet M ⊆ cons.evalSet M := by
  intro hsub x hx
  apply hsub
  simp only [SortedFormula.evalSet_inter, Set.mem_inter_iff] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [SortedFormula.evalSet_closure_eq_closureAt]
  exact subset_closureAt _ hx.1

/-- Repaired `(R9)` full equivalence when `ζ` evaluates to a Galois-closed set. -/
theorem r9_equiv_of_isGalois {F : SortedFrame.{u}} (M : SortedModel F)
    {s : FrameSort} (ζ boxP cons : SortedFormula s) (hζ : IsGaloisAt F.I s (ζ.evalSet M)) :
    (SortedFormula.inter ζ.closure boxP).evalSet M ⊆ cons.evalSet M ↔
      (SortedFormula.inter ζ boxP).evalSet M ⊆ cons.evalSet M := by
  have heq : ζ.closure.evalSet M = ζ.evalSet M := by
    rw [SortedFormula.evalSet_closure_eq_closureAt, isGaloisAt_iff.mp hζ]
  rw [SortedFormula.evalSet_inter, SortedFormula.evalSet_inter, heq]

/-- Multi-step sound reduction `S₁ ⟶* S₂`. -/
abbrev SoundReduces {s : FrameSort} (S₁ S₂ : InequalitySystem s) : Prop :=
  Relation.ReflTransGen SoundReductionStep S₁ S₂

/-- Multi-step paper reduction `S₁ ⟶*_P S₂`. -/
abbrev PaperReduces {s : FrameSort} (S₁ S₂ : InequalitySystem s) : Prop :=
  Relation.ReflTransGen PaperReductionStep S₁ S₂

/-- Multi-step sound reduction preserves frame validity (`InequalitySystem.FrameEquiv`) on every
smooth frame `F`. -/
theorem SoundReduces.frameEquiv {F : SortedFrame.{u}} (hF : F.IsSmooth)
    {s : FrameSort} {S₁ S₂ : InequalitySystem s} (hred : SoundReduces S₁ S₂) :
    InequalitySystem.FrameEquiv F S₁ S₂ := by
  induction hred with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (hstep.frameEquiv hF)

private lemma onlyOps_rewriteDoublePrimeInter (allowNeg allowImp : Bool) {s : FrameSort}
    (η ζ φ' : SortedFormula s) (h : φ' ∈ SortedFormula.rewriteDoublePrimeInter false η ζ) :
    φ'.onlyOps allowNeg allowImp = (SortedFormula.inter η ζ).closure.onlyOps allowNeg allowImp := by
  dsimp only [SortedFormula.rewriteDoublePrimeInter] at h
  cases hη : η.unwrapDoublePrime with
  | none => simp [hη] at h
  | some η₀ =>
    cases hζ : ζ.unwrapDoublePrime with
    | none => simp [hη, hζ] at h
    | some ζ₀ =>
      simp only [hη, hζ, List.mem_singleton] at h
      subst h
      have e₁ : η₀.closure.onlyOps allowNeg allowImp = η.onlyOps allowNeg allowImp := by
        cases s <;> cases η with
        | prime a =>
          cases a with
          | prime a₀ =>
            simp only [SortedFormula.unwrapDoublePrime] at hη
            obtain rfl := Option.some.inj hη.symm
            rfl
          | _ => simp [SortedFormula.unwrapDoublePrime] at hη
        | _ => simp [SortedFormula.unwrapDoublePrime] at hη
      have e₂ : ζ₀.closure.onlyOps allowNeg allowImp = ζ.onlyOps allowNeg allowImp := by
        cases s <;> cases ζ with
        | prime a =>
          cases a with
          | prime a₀ =>
            simp only [SortedFormula.unwrapDoublePrime] at hζ
            obtain rfl := Option.some.inj hζ.symm
            rfl
          | _ => simp [SortedFormula.unwrapDoublePrime] at hζ
        | _ => simp [SortedFormula.unwrapDoublePrime] at hζ
      rw [SortedFormula.onlyOps_inter, e₁, e₂, SortedFormula.onlyOps_closure,
        SortedFormula.onlyOps_inter]

private lemma onlyOps_headRewrites (allowNeg allowImp : Bool)
    (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.headRewrites constrained false →
      φ'.onlyOps allowNeg allowImp = φ.onlyOps allowNeg allowImp
  | .one, .prime (.diaMinus (.prime α)), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .dual, .prime (.diaVert (.prime β)), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .one, .prime (.diaMinus (.var .dual _)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .dual, .prime (.diaVert (.var .one _)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .one, .prime (.prime (.boxMinus (.var .one _))), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .dual, .prime (.prime (.boxVert (.var .dual _))), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .one, .prime (.prime (.prime (.var .dual _))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .dual, .prime (.prime (.prime (.var .one _))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .one, .boxMinus (.inter ζ₁ ζ₂), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .dual, .boxVert (.inter ζ₁ ζ₂), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .one, .prime (.prime (.inter η ζ)), φ', h => by
    let η₀ : SortedFormula .one := η
    let ζ₀ : SortedFormula .one := ζ
    change φ' ∈ SortedFormula.rewriteDoublePrimeInter false η₀ ζ₀ at h
    exact onlyOps_rewriteDoublePrimeInter allowNeg allowImp η₀ ζ₀ φ' h
  | .dual, .prime (.prime (.inter η ζ)), φ', h => by
    let η₀ : SortedFormula .dual := η
    let ζ₀ : SortedFormula .dual := ζ
    change φ' ∈ SortedFormula.rewriteDoublePrimeInter false η₀ ζ₀ at h
    exact onlyOps_rewriteDoublePrimeInter allowNeg allowImp η₀ ζ₀ φ' h
  | .one, .prime (.union η ζ), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .dual, .prime (.union η ζ), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .one, .prime (.tdown (.prime (.prime α))), φ', h => by
    simp only [SortedFormula.headRewrites, List.mem_singleton] at h; subst h; rfl
  | .one, .prime (.tdown (.var .one _)), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .one, .impPow (.var .one _) (.var .one _), φ', h => by
    simp only [SortedFormula.headRewrites] at h
    split_ifs at h
    · simp only [List.mem_singleton] at h; subst h; rfl
    · cases h
  | .one, .impPow (.var .one _) (.impPow (.var .one _) (.var .one _)), _, h => by
    simp [SortedFormula.headRewrites] at h

/-- Every subformula rewrite preserves the operator fragment filter `SortedFormula.onlyOps`. -/
theorem SortedFormula.onlyOps_subRewrites (allowNeg allowImp : Bool)
    (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.subRewrites constrained false →
      φ'.onlyOps allowNeg allowImp = φ.onlyOps allowNeg allowImp
  | _, .var _ _, φ', h | _, .top _, φ', h | _, .bot _, φ', h => by
    simp only [subRewrites] at h
    exact onlyOps_headRewrites allowNeg allowImp constrained h
  | _, .inter a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_inter, onlyOps_inter, onlyOps_subRewrites allowNeg allowImp constrained ha']
    · rw [onlyOps_inter, onlyOps_inter, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .union a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_union, onlyOps_union, onlyOps_subRewrites allowNeg allowImp constrained ha']
    · rw [onlyOps_union, onlyOps_union, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | .one, .prime a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_prime, onlyOps_prime]
      exact onlyOps_subRewrites allowNeg allowImp constrained ha'
  | .dual, .prime a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_prime, onlyOps_prime]
      exact onlyOps_subRewrites allowNeg allowImp constrained ha'
  | _, .diaVert a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_diaVert, onlyOps_diaVert, onlyOps_subRewrites allowNeg allowImp constrained ha']
  | _, .bboxOne a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_bboxOne, onlyOps_bboxOne, onlyOps_subRewrites allowNeg allowImp constrained ha']
  | _, .boxMinus a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_boxMinus, onlyOps_boxMinus, onlyOps_subRewrites allowNeg allowImp constrained ha']
  | _, .bnegPow b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_bnegPow, onlyOps_bnegPow, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .odot a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_odot, onlyOps_odot, onlyOps_subRewrites allowNeg allowImp constrained ha']
    · rw [onlyOps_odot, onlyOps_odot, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .impPow a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_impPow, onlyOps_impPow, onlyOps_subRewrites allowNeg allowImp constrained ha']
    · rw [onlyOps_impPow, onlyOps_impPow, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .diaMinus b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_diaMinus, onlyOps_diaMinus, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .bboxDual b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_bboxDual, onlyOps_bboxDual, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .boxVert b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_boxVert, onlyOps_boxVert, onlyOps_subRewrites allowNeg allowImp constrained hb']
  | _, .tdown a, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_tdown, onlyOps_tdown, onlyOps_subRewrites allowNeg allowImp constrained ha']
  | _, .tright a b, φ', h => by
    simp only [subRewrites, List.mem_append, List.mem_map] at h
    rcases h with htop | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · exact onlyOps_headRewrites allowNeg allowImp constrained htop
    · rw [onlyOps_tright, onlyOps_tright, onlyOps_subRewrites allowNeg allowImp constrained ha']
    · rw [onlyOps_tright, onlyOps_tright, onlyOps_subRewrites allowNeg allowImp constrained hb']

/-- Each sound reduction step preserves `S.ant.onlyOps && S.cons.onlyOps`. -/
theorem SoundReductionStep.onlyOps_and (allowNeg allowImp : Bool)
    {s : FrameSort} {S₁ S₂ : InequalitySystem s} (hstep : SoundReductionStep S₁ S₂) :
    (S₂.ant.onlyOps allowNeg allowImp && S₂.cons.onlyOps allowNeg allowImp) =
      (S₁.ant.onlyOps allowNeg allowImp && S₁.cons.onlyOps allowNeg allowImp) := by
  cases hstep with
  | r1 => rfl
  | r2 => rw [SortedFormula.onlyOps_closure]
  | r4 _ _ ant cons p =>
    rw [SortedFormula.onlyOps_substDoublePrimed, SortedFormula.onlyOps_substDoublePrimed]
  | r5_ant _ _ _ _ _ hrew => rw [SortedFormula.onlyOps_subRewrites allowNeg allowImp _ hrew]
  | r5_cons _ _ _ _ _ hrew => rw [SortedFormula.onlyOps_subRewrites allowNeg allowImp _ hrew]
  | r6 _ _ ant cons p qIdx =>
    rw [SortedFormula.onlyOps_substSinglePrimed, SortedFormula.onlyOps_substSinglePrimed]
  | r7_imp _ _ α η ζ =>
    rw [SortedFormula.onlyOps_odot, SortedFormula.onlyOps_impPow, Bool.and_assoc,
      Bool.and_left_comm]
  | r7_diaVert _ _ α η =>
    rw [SortedFormula.onlyOps_diaVert, SortedFormula.onlyOps_bboxOne,
      SortedFormula.onlyOps_closure]
  | r7_diaMinus _ _ β δ =>
    rw [SortedFormula.onlyOps_diaMinus, SortedFormula.onlyOps_bboxDual,
      SortedFormula.onlyOps_closure]

/-- Multi-step sound reduction preserves the operator fragment filter `onlyOps`. -/
theorem SoundReduces.onlyOps (allowNeg allowImp : Bool)
    {s : FrameSort} {S₁ S₂ : InequalitySystem s} (hred : SoundReduces S₁ S₂)
    (hant : S₁.ant.onlyOps allowNeg allowImp = true)
    (hcons : S₁.cons.onlyOps allowNeg allowImp = true) :
    S₂.ant.onlyOps allowNeg allowImp = true ∧ S₂.cons.onlyOps allowNeg allowImp = true := by
  have h : (S₁.ant.onlyOps allowNeg allowImp && S₁.cons.onlyOps allowNeg allowImp) = true :=
    Bool.and_eq_true_iff.mpr ⟨hant, hcons⟩
  have h' : (S₂.ant.onlyOps allowNeg allowImp && S₂.cons.onlyOps allowNeg allowImp) = true := by
    induction hred with
    | refl => exact h
    | tail _ hstep ih => rw [hstep.onlyOps_and]; exact ih
  exact Bool.and_eq_true_iff.mp h'

end ReductionRulesAndSoundness

section SahlqvistDefinitions

universe u

/-- An inequality system is soundly Sahlqvist if it reduces via `SoundReductionStep` to a system
in canonical Sahlqvist form (Definition `\label{sahlqvist sequents and inequality systems}`). -/
def InequalitySystem.IsSoundSahlqvist {s : FrameSort} (S : InequalitySystem s) : Prop :=
  ∃ S' : InequalitySystem s, S'.IsCanonicalSahlqvist ∧ SoundReduces S S'

/-- An inequality system is Sahlqvist in the paper's full rule set `(R1)`--`(R9)` if it reduces
via `PaperReductionStep` to canonical Sahlqvist form. -/
def InequalitySystem.IsPaperSahlqvist {s : FrameSort} (S : InequalitySystem s) : Prop :=
  ∃ S' : InequalitySystem s, S'.IsCanonicalSahlqvist ∧ PaperReduces S S'

/-- A sorted sequent `ζ ≤_s ξ` is soundly Sahlqvist iff `InequalitySystem.ofSequent seq` is
soundly Sahlqvist. -/
def SortedSequent.IsSoundSahlqvist {s : FrameSort} (seq : SortedSequent s) : Prop :=
  (InequalitySystem.ofSequent seq).IsSoundSahlqvist

/-- A sorted sequent `ζ ≤_s ξ` is paper-Sahlqvist iff `InequalitySystem.ofSequent seq` reduces
under `PaperReductionStep` to canonical Sahlqvist form. -/
def SortedSequent.IsPaperSahlqvist {s : FrameSort} (seq : SortedSequent s) : Prop :=
  (InequalitySystem.ofSequent seq).IsPaperSahlqvist

/-- A DfML sequent `φ ⊢ ψ` is soundly Sahlqvist iff some translation `α ≤₁ η` or some
co-translation `β ≤_∂ δ` from Table `\label{syntactic translation into sorted}` is soundly
Sahlqvist (Definition `\label{sahlqvist sequents and inequality systems}`). -/
def DfMLSequent.IsSoundSahlqvist (seq : DfMLSequent) : Prop :=
  (∃ α ∈ seq.ant.allTranslations, ∃ η ∈ seq.cons.allTranslations,
    (SortedSequent.mk α η).IsSoundSahlqvist) ∨
  (∃ β ∈ seq.cons.allCotranslations, ∃ δ ∈ seq.ant.allCotranslations,
    (SortedSequent.mk β δ).IsSoundSahlqvist)

/-- Paper-level Sahlqvist predicate for DfML sequents using `(R1)`--`(R9)`. -/
def DfMLSequent.IsPaperSahlqvist (seq : DfMLSequent) : Prop :=
  (∃ α ∈ seq.ant.allTranslations, ∃ η ∈ seq.cons.allTranslations,
    (SortedSequent.mk α η).IsPaperSahlqvist) ∨
  (∃ β ∈ seq.cons.allCotranslations, ∃ δ ∈ seq.ant.allCotranslations,
    (SortedSequent.mk β δ).IsPaperSahlqvist)

theorem InequalitySystem.IsSoundSahlqvist.to_isPaperSahlqvist {s : FrameSort}
    {S : InequalitySystem s} (h : S.IsSoundSahlqvist) : S.IsPaperSahlqvist := by
  obtain ⟨S', hcan, hred⟩ := h
  refine ⟨S', hcan, ?_⟩
  clear hcan
  induction hred with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (PaperReductionStep.of_sound hs)

theorem DfMLSequent.IsSoundSahlqvist.to_isPaperSahlqvist {seq : DfMLSequent}
    (h : seq.IsSoundSahlqvist) : seq.IsPaperSahlqvist := by
  rcases h with ⟨α, hα, η, hη, hs⟩ | ⟨β, hβ, δ, hδ, hs⟩
  · exact .inl ⟨α, hα, η, hη, hs.to_isPaperSahlqvist⟩
  · exact .inr ⟨β, hβ, δ, hδ, hs.to_isPaperSahlqvist⟩

theorem SortedSequent.ofSequent_satisfiesConstraints {s : FrameSort} (seq : SortedSequent s)
    {F : SortedFrame.{u}} (M : SortedModel F) :
    (InequalitySystem.ofSequent seq).SatisfiesConstraints M := by
  rw [InequalitySystem.satisfiesConstraints_iff, InequalitySystem.ofSequent_stb,
    InequalitySystem.ofSequent_cvc]
  refine ⟨fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;> cases h

theorem DfMLSequent.validOnFrame_iff_sortedTranslation {F : SortedFrame.{u}}
    (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth) (seq : DfMLSequent)
    {α η : SortedFormula .one} (hα : α ∈ seq.ant.allTranslations)
    (hη : η ∈ seq.cons.allTranslations) :
    seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, (SortedSequent.mk α η).ValidInModel M := by
  constructor
  · intro h M
    have hfa := DfMLFormula.fullAbstraction_sequent hF0 hF2 M
      hα hη seq.cons.circ_mem_allCotranslations seq.ant.circ_mem_allCotranslations
    exact hfa.1.mpr (h M.toDfMLModel)
  · intro h N
    obtain ⟨M, rfl⟩ := DfMLFormula.exists_sortedModel_toDfMLModel N
    have hfa := DfMLFormula.fullAbstraction_sequent hF0 hF2 M
      hα hη seq.cons.circ_mem_allCotranslations seq.ant.circ_mem_allCotranslations
    exact hfa.1.mp (h M)

theorem DfMLSequent.validOnFrame_iff_sortedCotranslation {F : SortedFrame.{u}}
    (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth) (seq : DfMLSequent)
    {β δ : SortedFormula .dual} (hβ : β ∈ seq.cons.allCotranslations)
    (hδ : δ ∈ seq.ant.allCotranslations) :
    seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, (SortedSequent.mk β δ).ValidInModel M := by
  constructor
  · intro h M
    have hfa := DfMLFormula.fullAbstraction_sequent hF0 hF2 M
      seq.ant.bullet_mem_allTranslations seq.cons.bullet_mem_allTranslations hβ hδ
    exact hfa.2.mp (h M.toDfMLModel)
  · intro h N
    obtain ⟨M, rfl⟩ := DfMLFormula.exists_sortedModel_toDfMLModel N
    have hfa := DfMLFormula.fullAbstraction_sequent hF0 hF2 M
      seq.ant.bullet_mem_allTranslations seq.cons.bullet_mem_allTranslations hβ hδ
    exact hfa.2.mpr (h M)

theorem DfMLSequent.validOnFrame_iff_sortedTranslation_botTopFree {F : SortedFrame.{u}}
    (hF2 : F.IsSmooth) (seq : DfMLSequent)
    (hbt1 : seq.ant.IsBotTopFree) (hbt2 : seq.cons.IsBotTopFree)
    {α η : SortedFormula .one} (hα : α ∈ seq.ant.allTranslations)
    (hη : η ∈ seq.cons.allTranslations) :
    seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, (SortedSequent.mk α η).ValidInModel M := by
  constructor
  · intro h M
    have h1 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt1).1 α hα
    have h2 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt2).1 η hη
    change α.evalSet M ⊆ η.evalSet M
    rw [h1, h2]
    exact h M.toDfMLModel
  · intro h N
    obtain ⟨M, rfl⟩ := DfMLFormula.exists_sortedModel_toDfMLModel N
    have h1 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt1).1 α hα
    have h2 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt2).1 η hη
    have hM := h M
    change α.evalSet M ⊆ η.evalSet M at hM
    rwa [h1, h2] at hM

theorem DfMLSequent.validOnFrame_iff_sortedCotranslation_botTopFree {F : SortedFrame.{u}}
    (hF2 : F.IsSmooth) (seq : DfMLSequent)
    (hbt1 : seq.ant.IsBotTopFree) (hbt2 : seq.cons.IsBotTopFree)
    {β δ : SortedFormula .dual} (hβ : β ∈ seq.cons.allCotranslations)
    (hδ : δ ∈ seq.ant.allCotranslations) :
    seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, (SortedSequent.mk β δ).ValidInModel M := by
  let _ : ModalLattice (ComplexAlgebra F) := ComplexAlgebra.toModalLattice hF2
  constructor
  · intro h M
    have h1 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt1).2 δ hδ
    have h2 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt2).2 β hβ
    change β.evalSet M ⊆ δ.evalSet M
    rw [h1, h2, M.toDfMLModel.cosat_eq_eval_intent hF2 seq.ant,
      M.toDfMLModel.cosat_eq_eval_intent hF2 seq.cons]
    have hsub : (seq.ant.eval M.toDfMLModel.val).toConcept.extent ⊆
        (seq.cons.eval M.toDfMLModel.val).toConcept.extent := by
      change (seq.ant.eval M.toDfMLModel.val).extent ⊆ (seq.cons.eval M.toDfMLModel.val).extent
      rw [← M.toDfMLModel.sat_eq_eval_extent hF2 seq.ant,
        ← M.toDfMLModel.sat_eq_eval_extent hF2 seq.cons]
      exact h M.toDfMLModel
    exact Concept.intent_subset_intent_iff.mpr hsub
  · intro h N
    obtain ⟨M, rfl⟩ := DfMLFormula.exists_sortedModel_toDfMLModel N
    have h1 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt1).2 δ hδ
    have h2 := (DfMLFormula.allTranslations_sound_of_isSmooth_botTopFree hF2 M hbt2).2 β hβ
    have hM := h M
    change β.evalSet M ⊆ δ.evalSet M at hM
    rw [h1, h2, M.toDfMLModel.cosat_eq_eval_intent hF2 seq.ant,
      M.toDfMLModel.cosat_eq_eval_intent hF2 seq.cons] at hM
    have hsub : (seq.ant.eval M.toDfMLModel.val).toConcept.extent ⊆
        (seq.cons.eval M.toDfMLModel.val).toConcept.extent :=
      Concept.intent_subset_intent_iff.mp hM
    change (seq.ant.eval M.toDfMLModel.val).extent ⊆ (seq.cons.eval M.toDfMLModel.val).extent
      at hsub
    rwa [← M.toDfMLModel.sat_eq_eval_extent hF2 seq.ant,
      ← M.toDfMLModel.sat_eq_eval_extent hF2 seq.cons] at hsub

/-- Sound reduction theorem: any `DfMLSequent` satisfying `IsSoundSahlqvist` reduces to a
canonical Sahlqvist system `(s, S')` whose constrained validity on any quasi-serial smooth frame `F`
is equivalent to `seq.ValidOnFrame F`. -/
theorem DfMLSequent.isSoundSahlqvist_exists_canonical {F : SortedFrame.{u}}
    (hF0 : F.IsQuasiSerial) (hF2 : F.IsSmooth) {seq : DfMLSequent} (hs : seq.IsSoundSahlqvist) :
    ∃ (s : FrameSort) (S' : InequalitySystem s),
      S'.IsCanonicalSahlqvist ∧
      (seq.ValidOnFrame F ↔
        ∀ M : SortedModel F, S'.SatisfiesConstraints M → S'.mainSequent.ValidInModel M) := by
  rcases hs with ⟨α, hα, η, hη, S', hcan, hred⟩ | ⟨β, hβ, δ, hδ, S', hcan, hred⟩
  · refine ⟨.one, S', hcan, ?_⟩
    rw [seq.validOnFrame_iff_sortedTranslation hF0 hF2 hα hη]
    have hfe := SoundReduces.frameEquiv hF2 hred
    exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
      fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩
  · refine ⟨.dual, S', hcan, ?_⟩
    rw [seq.validOnFrame_iff_sortedCotranslation hF0 hF2 hβ hδ]
    have hfe := SoundReduces.frameEquiv hF2 hred
    exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
      fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩

end SahlqvistDefinitions

end Papers.arxiv_2503_12523
