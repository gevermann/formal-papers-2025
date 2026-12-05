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

public import Papers.arxiv_2503_12523.ReductionTermination
public import Papers.arxiv_2503_12523.ReductionEquivariance

/-!
# Decidability of Sahlqvist Reduction and Section 4 Examples

This module proves decidability of `IsSoundSahlqvist` (Lemma `\label{decidable sahlqvist}`) by
constructing a computable single-step canonical reduction enumerator `InequalitySystem.canonNext`,
proving its soundness and equivariant completeness with respect to `SoundReductionStep` (using
`(R6)` fresh-variable swaps), and combining it with the termination measure from
`ReductionTermination.lean`. It also formalizes the Section 4 examples and non-examples.

## Main declarations

- `Papers.arxiv_2503_12523.InequalitySystem.canonNext`,
  `Papers.arxiv_2503_12523.InequalitySystem.canonNext_sound`,
  `Papers.arxiv_2503_12523.SoundReductionStep.exists_mem_canonNext`:
  computable canonical single-step reduction enumerator and equivariant completeness.
- `Papers.arxiv_2503_12523.InequalitySystem.hasCanonical`,
  `Papers.arxiv_2503_12523.InequalitySystem.hasCanonical_iff_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.DfMLSequent.decidable_isSoundSahlqvist`:
  well-founded decision procedure for `IsSoundSahlqvist` (Lemma `\label{decidable sahlqvist}`).
- `Papers.arxiv_2503_12523.ex_box_p_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_p_dia_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_dia_dia_co_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_dia_dia_one_not_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_k1_isPaperSahlqvist`,
  `Papers.arxiv_2503_12523.ex_k2_isPaperSahlqvist`,
  `Papers.arxiv_2503_12523.ex_contraction_co_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_weakening_isSoundSahlqvist`,
  `Papers.arxiv_2503_12523.ex_exchange_isPaperSahlqvist`,
  `Papers.arxiv_2503_12523.ex_fischer_servi_1_frameEquiv`,
  `Papers.arxiv_2503_12523.ex_fischer_servi_2_frameEquiv`:
  Section 4 examples and non-examples.

## Source correspondence

- `main.tex`: Section 4.1 (Lemma `\label{decidable sahlqvist}`,
  Examples `\label{cvc example}`),
  Section 4.2, Section 4.3 (`p ⊢ ▽▽p`, `▽▽p ⊢ p`, Kleene and intuitionistic
  non-examples), Section 4.4 (contraction, weakening, exchange, Fischer--Servi axioms).

## Formalization Notes

See `ReductionCalculus.lean` and `ErrataCounterexamples.lean` for `(R5.6a)`, `(R5.9)`, `(R8)`,
and `(R9)`. In Example `(K2)` (`main.tex` line 1438), the paper writes `(R5.3)` where `(R5.1)`
applies. In the second Fischer--Servi example (`main.tex` line 1629), dropping `''` before `⊞`
uses Galois co-stability preservation of `⊞` (`r2_galoisClosed_frameEquiv`) rather than syntactic
`(R2)`.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section CanonicalEnumerator

/-- All ways to split `l` into `(prefix, element, suffix)`. -/
def dropEach {α : Type*} : List α → List (List α × α × List α)
  | [] => []
  | a :: t => ([], a, t) :: (dropEach t).map fun x ↦ (a :: x.1, x.2.1, x.2.2)

lemma mem_dropEach_iff {α : Type*} :
    ∀ (l l₁ : List α) (a : α) (l₂ : List α),
      (l₁, a, l₂) ∈ dropEach l ↔ l = l₁ ++ a :: l₂
  | [], l₁, a, l₂ => by
    simp only [dropEach, List.not_mem_nil, false_iff]
    intro h; cases l₁ <;> cases h
  | b :: t, [], a, l₂ => by
    simp only [dropEach, List.mem_cons, List.mem_map, Prod.mk.injEq, List.nil_append,
      List.cons.injEq]
    constructor
    · rintro (⟨_, rfl, rfl⟩ | ⟨x, _, h1, _⟩)
      · exact ⟨rfl, rfl⟩
      · cases h1
    · rintro ⟨rfl, rfl⟩; exact .inl ⟨trivial, rfl, rfl⟩
  | b :: t, c :: l₁, a, l₂ => by
    simp only [dropEach, List.mem_cons, List.mem_map, Prod.mk.injEq, List.cons_append,
      List.cons.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨⟨x₁, x₂, x₃⟩, hx, ⟨h1, h2⟩, h3, h4⟩)
      · cases h1
      · have hx' := (mem_dropEach_iff t x₁ x₂ x₃).mp hx
        subst h1 h2 h3 h4
        exact ⟨rfl, hx'⟩
    · rintro ⟨rfl, ht⟩
      exact .inr ⟨(l₁, a, l₂), (mem_dropEach_iff t l₁ a l₂).mpr ht, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Canonical `(R1)` single-step successors. -/
def r1Next {s : FrameSort} (S : InequalitySystem s) : List (InequalitySystem s) :=
  (dropEach S.stb).filterMap fun ⟨stb₁, p, stb₂⟩ ↦
    if !decide (p ∈ S.ant.varList) && !decide (p ∈ S.cons.varList) then
      some ⟨stb₁ ++ stb₂, S.cvc, S.ant, S.cons⟩
    else none

/-- Canonical `(R2)` single-step successors. -/
def r2Next : ∀ {s : FrameSort}, InequalitySystem s → List (InequalitySystem s)
  | .one, S => match S.ant with
    | .prime (.prime ζ) => if S.cons.isPrimedInter then [⟨S.stb, S.cvc, ζ, S.cons⟩] else []
    | _ => []
  | .dual, S => match S.ant with
    | .prime (.prime ζ) => if S.cons.isPrimedInter then [⟨S.stb, S.cvc, ζ, S.cons⟩] else []
    | _ => []

/-- Canonical `(R4)` single-step successors. -/
def r4Next {s : FrameSort} (S : InequalitySystem s) : List (InequalitySystem s) :=
  (S.ant.varList ++ S.cons.varList).dedup.filterMap fun p ↦
    if S.ant.occursOnlyDoublePrimed p && S.cons.occursOnlyDoublePrimed p then
      some ⟨S.stb ++ [p], S.cvc, S.ant.substDoublePrimed p, S.cons.substDoublePrimed p⟩
    else none

/-- Canonical `(R5)` single-step successors (`subRewrites`). -/
def r5Next {s : FrameSort} (S : InequalitySystem s) : List (InequalitySystem s) :=
  (S.ant.subRewrites S.isConstrained false).map (fun ant' ↦ ⟨S.stb, S.cvc, ant', S.cons⟩) ++
  (S.cons.subRewrites S.isConstrained false).map (fun cons' ↦ ⟨S.stb, S.cvc, S.ant, cons'⟩)

/-- Canonical `(R6)` single-step successors choosing fresh index `S.freshIdx`. -/
def r6Next {s : FrameSort} (S : InequalitySystem s) : List (InequalitySystem s) :=
  (S.ant.varList ++ S.cons.varList).dedup.filterMap fun p ↦
    if S.ant.occursOnlySinglePrimed p && S.cons.occursOnlySinglePrimed p then
      some ⟨S.stb, S.cvc ++ [⟨p.1.flip, S.freshIdx, p.2⟩],
        S.ant.substSinglePrimed p S.freshIdx, S.cons.substSinglePrimed p S.freshIdx⟩
    else none

/-- Canonical `(R7)` single-step successors. -/
def r7Next : ∀ {s : FrameSort}, InequalitySystem s → List (InequalitySystem s)
  | .one, S =>
    (match S.cons with
      | .impPow η ζ => [⟨S.stb, S.cvc, .odot η S.ant, ζ⟩]
      | _ => []) ++
    (match S.ant with
      | .diaVert (.prime (.prime α)) =>
        [⟨S.stb, S.cvc, .prime (.prime α), .bboxOne S.cons⟩]
      | _ => [])
  | .dual, S =>
    match S.ant with
    | .diaMinus (.prime (.prime β)) =>
      [⟨S.stb, S.cvc, .prime (.prime β), .bboxDual S.cons⟩]
    | _ => []

/-- Computable canonical single-step successors for `SoundReductionStep`, canonicalizing `(R6)`
fresh variables via `S.freshIdx`. -/
def InequalitySystem.canonNext {s : FrameSort} (S : InequalitySystem s) :
    List (InequalitySystem s) :=
  r1Next S ++ r2Next S ++ r4Next S ++ r5Next S ++ r6Next S ++ r7Next S

private lemma r1Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r1Next S) : SoundReductionStep S S' := by
  dsimp only [r1Next] at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨stb₁, p, stb₂⟩, hdrop, hsome⟩
  have hstb := (mem_dropEach_iff S.stb stb₁ p stb₂).mp hdrop
  split_ifs at hsome with hcond
  obtain rfl := Option.some.inj hsome
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond
  rw [Bool.not_eq_true', decide_eq_false_iff_not, SortedFormula.mem_varList_iff] at h1 h2
  rcases S with ⟨stb, cvc, ant, cons⟩
  dsimp only at hstb h1 h2
  subst hstb
  exact .r1 stb₁ stb₂ p cvc ant cons ⟨h1, h2⟩

private lemma r2Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r2Next S) : SoundReductionStep S S' := by
  rcases S with ⟨stb, cvc, ant, cons⟩
  cases s with
  | one =>
    dsimp only [r2Next] at h
    cases ant with
    | prime a =>
      cases a with
      | prime ζ =>
        dsimp only at h
        split_ifs at h with hpi
        · obtain rfl := List.mem_singleton.mp h
          exact .r2 stb cvc ζ cons hpi
        · cases h
      | _ => cases h
    | _ => cases h
  | dual =>
    dsimp only [r2Next] at h
    cases ant with
    | prime a =>
      cases a with
      | prime ζ =>
        dsimp only at h
        split_ifs at h with hpi
        · obtain rfl := List.mem_singleton.mp h
          exact .r2 stb cvc ζ cons hpi
        · cases h
      | _ => cases h
    | _ => cases h

private lemma r4Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r4Next S) : SoundReductionStep S S' := by
  dsimp only [r4Next] at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨p, hp, hsome⟩
  rw [List.mem_dedup, List.mem_append, SortedFormula.mem_varList_iff,
    SortedFormula.mem_varList_iff] at hp
  split_ifs at hsome with hdp
  obtain rfl := Option.some.inj hsome
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hdp
  exact .r4 S.stb S.cvc S.ant S.cons p hp ⟨h1, h2⟩

private lemma r5Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r5Next S) : SoundReductionStep S S' := by
  dsimp only [r5Next] at h
  rcases List.mem_append.mp h with ha | hc
  · rcases List.mem_map.mp ha with ⟨ant', hant', rfl⟩
    exact .r5_ant S.stb S.cvc S.ant ant' S.cons hant'
  · rcases List.mem_map.mp hc with ⟨cons', hcons', rfl⟩
    exact .r5_cons S.stb S.cvc S.ant S.cons cons' hcons'

private lemma r6Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r6Next S) : SoundReductionStep S S' := by
  dsimp only [r6Next] at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨p, hp, hsome⟩
  rw [List.mem_dedup, List.mem_append, SortedFormula.mem_varList_iff,
    SortedFormula.mem_varList_iff] at hp
  split_ifs at hsome with hsp
  obtain rfl := Option.some.inj hsome
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hsp
  exact .r6 S.stb S.cvc S.ant S.cons p S.freshIdx hp ⟨h1, h2⟩ (S.freshIdx_not_mem p.1.flip)

private lemma r7Next_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ r7Next S) : SoundReductionStep S S' := by
  rcases S with ⟨stb, cvc, ant, cons⟩
  cases s with
  | one =>
    dsimp only [r7Next] at h
    rcases List.mem_append.mp h with hi | hd
    · cases cons with
      | impPow η ζ =>
        obtain rfl := List.mem_singleton.mp hi
        exact .r7_imp stb cvc ant η ζ
      | _ => cases hi
    · cases ant with
      | diaVert a =>
        cases a with
        | prime a₁ =>
          cases a₁ with
          | prime α =>
            obtain rfl := List.mem_singleton.mp hd
            exact .r7_diaVert stb cvc α cons
          | _ => cases hd
        | _ => cases hd
      | _ => cases hd
  | dual =>
    dsimp only [r7Next] at h
    cases ant with
    | diaMinus b =>
      cases b with
      | prime b₁ =>
        cases b₁ with
        | prime β =>
          obtain rfl := List.mem_singleton.mp h
          exact .r7_diaMinus stb cvc β cons
        | _ => cases h
      | _ => cases h
    | _ => cases h

/-- Soundness of `InequalitySystem.canonNext`: every candidate successor is a valid
`SoundReductionStep`. -/
theorem InequalitySystem.canonNext_sound {s : FrameSort} {S S' : InequalitySystem s}
    (h : S' ∈ S.canonNext) : SoundReductionStep S S' := by
  change S' ∈ r1Next S ++ r2Next S ++ r4Next S ++ r5Next S ++ r6Next S ++ r7Next S at h
  simp only [List.mem_append] at h
  rcases h with (((((h1 | h2) | h4) | h5) | h6) | h7)
  · exact r1Next_sound h1
  · exact r2Next_sound h2
  · exact r4Next_sound h4
  · exact r5Next_sound h5
  · exact r6Next_sound h6
  · exact r7Next_sound h7

private lemma inequalitySystem_renameVars_refl {s : FrameSort} (S : InequalitySystem s) :
    S.renameVars (fun _ ↦ Equiv.refl ℕ) = S :=
  S.renameVars_eq_self fun _ _ ↦ rfl

private lemma r6_canon_rename_eq {s : FrameSort}
    (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint)
    (ant cons : SortedFormula s) (p : FrameSort × ℕ) (qIdx : ℕ)
    (hoccurs : p ∈ ant.vars ∨ p ∈ cons.vars)
    (hfresh : (p.1.flip, qIdx) ∉ (⟨stb, cvc, ant, cons⟩ : InequalitySystem s).vars) :
    let S₁ : InequalitySystem s := ⟨stb, cvc, ant, cons⟩
    let qCanon := S₁.freshIdx
    let f : FrameSort → ℕ ≃ ℕ := fun r ↦ if r = p.1.flip then Equiv.swap qCanon qIdx else
      Equiv.refl ℕ
    ⟨stb, cvc ++ [⟨p.1.flip, qIdx, p.2⟩],
        ant.substSinglePrimed p qIdx, cons.substSinglePrimed p qIdx⟩ =
      (⟨stb, cvc ++ [⟨p.1.flip, qCanon, p.2⟩],
        ant.substSinglePrimed p qCanon, cons.substSinglePrimed p qCanon⟩ :
          InequalitySystem s).renameVars f := by
  intro S₁ qCanon f
  have hf_mem : ∀ r ∈ S₁.vars, f r.1 r.2 = r.2 := by
    intro ⟨rs, ri⟩ hr
    dsimp only [f]
    split_ifs with hrs
    · subst hrs
      have hne1 : ri ≠ qCanon := by
        intro heq; subst heq; exact S₁.freshIdx_not_mem p.1.flip hr
      have hne2 : ri ≠ qIdx := by
        intro heq; subst heq; exact hfresh hr
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · rfl
  have hp_mem : p ∈ S₁.vars := by
    rcases hoccurs with ha | hc
    · exact InequalitySystem.mem_vars_ant ha
    · exact InequalitySystem.mem_vars_cons hc
  have hfp : f p.1 p.2 = p.2 := hf_mem p hp_mem
  have hfq : f p.1.flip qCanon = qIdx := by
    change (if p.1.flip = p.1.flip then Equiv.swap qCanon qIdx else Equiv.refl ℕ) qCanon = qIdx
    simp only [ite_true, Equiv.swap_apply_left]
  have hstb : stb.map (fun q ↦ (q.1, f q.1 q.2)) = stb := by
    have hmap : stb.map (fun q ↦ (q.1, f q.1 q.2)) = stb.map id :=
      List.map_congr_left fun q hq ↦
        Prod.ext rfl (hf_mem q (InequalitySystem.mem_vars_stb (S := S₁) hq))
    exact hmap.trans (List.map_id stb)
  have hcvc0 : cvc.map (·.renameVars f) = cvc := by
    have hmap : cvc.map (·.renameVars f) = cvc.map id :=
      List.map_congr_left fun c hc ↦ by
        have hcv := InequalitySystem.mem_cvc_vars (S := S₁) hc
        exact ChangeVarConstraint.ext rfl (hf_mem c.lhsVar hcv.1) (hf_mem c.rhsVar hcv.2)
    exact hmap.trans (List.map_id cvc)
  have hant : (ant.substSinglePrimed p qCanon).renameVars f = ant.substSinglePrimed p qIdx := by
    rw [SortedFormula.renameVars_substSinglePrimed f p qCanon ant,
      ant.renameVars_eq_self fun r hr ↦ hf_mem r (InequalitySystem.mem_vars_ant (S := S₁) hr)]
    rw [hfp, hfq]
  have hcons : (cons.substSinglePrimed p qCanon).renameVars f = cons.substSinglePrimed p qIdx := by
    rw [SortedFormula.renameVars_substSinglePrimed f p qCanon cons,
      cons.renameVars_eq_self fun r hr ↦ hf_mem r (InequalitySystem.mem_vars_cons (S := S₁) hr)]
    rw [hfp, hfq]
  have hlast : (ChangeVarConstraint.mk p.1.flip qCanon p.2).renameVars f =
      ChangeVarConstraint.mk p.1.flip qIdx p.2 :=
    ChangeVarConstraint.ext rfl hfq (by
      change f p.1.flip.flip p.2 = p.2
      rw [FrameSort.flip_flip]; exact hfp)
  ext1
  · change stb = stb.map (fun q ↦ (q.1, f q.1 q.2))
    exact hstb.symm
  · change cvc ++ [ChangeVarConstraint.mk p.1.flip qIdx p.2] =
      (cvc ++ [ChangeVarConstraint.mk p.1.flip qCanon p.2]).map (ChangeVarConstraint.renameVars f)
    rw [List.map_append, List.map_singleton, hcvc0, hlast]
  · exact hant.symm
  · exact hcons.symm

/-- Equivariant completeness of `InequalitySystem.canonNext`: every `SoundReductionStep` agrees,
up to a sort-respecting variable permutation, with a member of `S₁.canonNext`. -/
theorem SoundReductionStep.exists_mem_canonNext {s : FrameSort} {S₁ S₂ : InequalitySystem s}
    (hstep : SoundReductionStep S₁ S₂) :
    ∃ S₁' ∈ S₁.canonNext, ∃ f : FrameSort → ℕ ≃ ℕ, S₂ = S₁'.renameVars f := by
  have mem_cat : ∀ {x : InequalitySystem s},
      (x ∈ r1Next S₁ ∨ x ∈ r2Next S₁ ∨ x ∈ r4Next S₁ ∨ x ∈ r5Next S₁ ∨
        x ∈ r6Next S₁ ∨ x ∈ r7Next S₁) → x ∈ S₁.canonNext := by
    intro x hx
    change x ∈ r1Next S₁ ++ r2Next S₁ ++ r4Next S₁ ++ r5Next S₁ ++ r6Next S₁ ++ r7Next S₁
    simp only [List.mem_append]
    rcases hx with h | h | h | h | h | h
    · exact .inl (.inl (.inl (.inl (.inl h))))
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
  cases hstep with
  | r1 stb₁ stb₂ p cvc ant cons hnot =>
    refine ⟨_, mem_cat (.inl ?_), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    dsimp only [r1Next]
    rw [List.mem_filterMap]
    refine ⟨(stb₁, p, stb₂), (mem_dropEach_iff (stb₁ ++ p :: stb₂) stb₁ p stb₂).mpr rfl, ?_⟩
    have h1 : p ∉ ant.varList := fun hm ↦ hnot.1 ((SortedFormula.mem_varList_iff ant).mp hm)
    have h2 : p ∉ cons.varList := fun hm ↦ hnot.2 ((SortedFormula.mem_varList_iff cons).mp hm)
    simp [h1, h2]
  | r2 stb cvc ζ cons hprimed =>
    refine ⟨_, mem_cat (.inr (.inl ?_)), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    cases s
    · rw [SortedFormula.closure_one]
      simp [r2Next, hprimed]
    · rw [SortedFormula.closure_dual]
      simp [r2Next, hprimed]
  | r4 stb cvc ant cons p hoccurs hdp =>
    refine ⟨_, mem_cat (.inr (.inr (.inl ?_))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    dsimp only [r4Next]
    rw [List.mem_filterMap]
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_dedup, List.mem_append, SortedFormula.mem_varList_iff,
        SortedFormula.mem_varList_iff]
      exact hoccurs
    · have hb : (ant.occursOnlyDoublePrimed p && cons.occursOnlyDoublePrimed p) = true :=
        Bool.and_eq_true_iff.mpr hdp
      simp [hb]
  | r5_ant stb cvc ant ant' cons hrew =>
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inl ?_)))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    exact List.mem_append_left _ (List.mem_map_of_mem hrew)
  | r5_cons stb cvc ant cons cons' hrew =>
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inl ?_)))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    exact List.mem_append_right _ (List.mem_map_of_mem hrew)
  | r6 stb cvc ant cons p qIdx hoccurs hsp hfresh =>
    let qCanon := (⟨stb, cvc, ant, cons⟩ : InequalitySystem s).freshIdx
    let f : FrameSort → ℕ ≃ ℕ := fun r ↦ if r = p.1.flip then Equiv.swap qCanon qIdx else
      Equiv.refl ℕ
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inr (.inl ?_))))), f,
      r6_canon_rename_eq stb cvc ant cons p qIdx hoccurs hfresh⟩
    dsimp only [r6Next]
    rw [List.mem_filterMap]
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_dedup, List.mem_append, SortedFormula.mem_varList_iff,
        SortedFormula.mem_varList_iff]
      exact hoccurs
    · have hb : (ant.occursOnlySinglePrimed p && cons.occursOnlySinglePrimed p) = true :=
        Bool.and_eq_true_iff.mpr hsp
      simp [hb]
  | r7_imp stb cvc α η ζ =>
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inr (.inr ?_))))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | r7_diaVert stb cvc α η =>
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inr (.inr ?_))))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | r7_diaMinus stb cvc β δ =>
    refine ⟨_, mem_cat (.inr (.inr (.inr (.inr (.inr ?_))))), fun _ ↦ Equiv.refl ℕ,
      (inequalitySystem_renameVars_refl _).symm⟩
    exact List.mem_singleton_self _

end CanonicalEnumerator

section DecidabilityProcedure

private lemma invImage_measure_wf (s : FrameSort) :
    WellFounded (InvImage MeasureLT (@InequalitySystem.measure s)) :=
  InvImage.wf InequalitySystem.measure measureLT_wf

/-- Well-founded Boolean decision procedure checking whether `S` reduces via `SoundReductionStep`
to canonical Sahlqvist form. -/
def InequalitySystem.hasCanonical {s : FrameSort} (S : InequalitySystem s) : Bool :=
  WellFounded.fix (InvImage.wf InequalitySystem.measure measureLT_wf) (fun S rec ↦
    decide S.IsCanonicalSahlqvist ||
      S.canonNext.attach.any fun x ↦
        rec x.1 (SoundReductionStep.measure_lt (InequalitySystem.canonNext_sound x.2))) S

lemma InequalitySystem.hasCanonical_eq {s : FrameSort} (S : InequalitySystem s) :
    S.hasCanonical =
      (decide S.IsCanonicalSahlqvist || S.canonNext.any InequalitySystem.hasCanonical) := by
  dsimp only [InequalitySystem.hasCanonical]
  rw [WellFounded.fix_eq]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨S', hmem⟩, _, htrue⟩
    exact ⟨S', hmem, htrue⟩
  · rintro ⟨S', hmem, htrue⟩
    exact ⟨⟨S', hmem⟩, List.mem_attach _ _, htrue⟩

/-- Soundness and completeness of `InequalitySystem.hasCanonical` wrt `IsSoundSahlqvist`. -/
theorem InequalitySystem.hasCanonical_iff_isSoundSahlqvist {s : FrameSort}
    (S : InequalitySystem s) :
    S.hasCanonical = true ↔ S.IsSoundSahlqvist := by
  induction S using (invImage_measure_wf s).induction with
  | h S ih =>
    constructor
    · intro hcan
      rw [S.hasCanonical_eq, Bool.or_eq_true] at hcan
      rcases hcan with hc | hany
      · exact ⟨S, of_decide_eq_true hc, .refl⟩
      · obtain ⟨S', hmem, htrue⟩ := List.any_eq_true.mp hany
        have hstep := InequalitySystem.canonNext_sound hmem
        obtain ⟨T, hT, hred⟩ := (ih S' hstep.measure_lt).mp htrue
        exact ⟨T, hT, .head hstep hred⟩
    · rintro ⟨T, hT, hred⟩
      rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨S₂, hstep, hred₂⟩
      · rw [S.hasCanonical_eq, Bool.or_eq_true]
        exact .inl (decide_eq_true hT)
      · obtain ⟨S₁', hmem, f, rfl⟩ := hstep.exists_mem_canonNext
        let g : FrameSort → ℕ ≃ ℕ := fun r ↦ (f r).symm
        have hred' : SoundReduces S₁' (T.renameVars g) := by
          have hr := SoundReduces.renameVars g hred₂
          rwa [S₁'.renameVars_symm_self f] at hr
        have hT' : (T.renameVars g).IsCanonicalSahlqvist :=
          (T.isCanonicalSahlqvist_renameVars g).mpr hT
        have hstep' := InequalitySystem.canonNext_sound hmem
        have htrue := (ih S₁' hstep'.measure_lt).mpr ⟨T.renameVars g, hT', hred'⟩
        rw [S.hasCanonical_eq, Bool.or_eq_true]
        exact .inr (List.any_eq_true.mpr ⟨S₁', hmem, htrue⟩)

instance {s : FrameSort} (S : InequalitySystem s) : Decidable S.IsSoundSahlqvist :=
  decidable_of_iff (S.hasCanonical = true) S.hasCanonical_iff_isSoundSahlqvist

instance {s : FrameSort} (seq : SortedSequent s) : Decidable seq.IsSoundSahlqvist :=
  inferInstanceAs (Decidable (InequalitySystem.ofSequent seq).IsSoundSahlqvist)

/-- Computable decidability witness for `DfMLSequent.IsSoundSahlqvist`. -/
def DfMLSequent.hasCanonical (seq : DfMLSequent) : Bool :=
  (seq.ant.allTranslations.any fun α ↦
    seq.cons.allTranslations.any fun η ↦
      (InequalitySystem.ofSequent (SortedSequent.mk α η)).hasCanonical) ||
  (seq.cons.allCotranslations.any fun β ↦
    seq.ant.allCotranslations.any fun δ ↦
      (InequalitySystem.ofSequent (SortedSequent.mk β δ)).hasCanonical)

theorem DfMLSequent.hasCanonical_iff_isSoundSahlqvist (seq : DfMLSequent) :
    seq.hasCanonical = true ↔ seq.IsSoundSahlqvist := by
  change ((seq.ant.allTranslations.any fun α ↦
      seq.cons.allTranslations.any fun η ↦
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).hasCanonical) ||
    (seq.cons.allCotranslations.any fun β ↦
      seq.ant.allCotranslations.any fun δ ↦
        (InequalitySystem.ofSequent (SortedSequent.mk β δ)).hasCanonical)) = true ↔
    ((∃ α ∈ seq.ant.allTranslations, ∃ η ∈ seq.cons.allTranslations,
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).IsSoundSahlqvist) ∨
     (∃ β ∈ seq.cons.allCotranslations, ∃ δ ∈ seq.ant.allCotranslations,
        (InequalitySystem.ofSequent (SortedSequent.mk β δ)).IsSoundSahlqvist))
  simp only [Bool.or_eq_true, List.any_eq_true,
    InequalitySystem.hasCanonical_iff_isSoundSahlqvist]

/-- Lemma `\label{decidable sahlqvist}`: whether a DfML sequent is soundly Sahlqvist is
decidable. -/
instance DfMLSequent.decidable_isSoundSahlqvist (seq : DfMLSequent) :
    Decidable seq.IsSoundSahlqvist :=
  decidable_of_iff (seq.hasCanonical = true) seq.hasCanonical_iff_isSoundSahlqvist

/-- Bounded-fuel witness check for `InequalitySystem.hasCanonical = true` (kernel-reducible). -/
def InequalitySystem.witnessHasCanonical {s : FrameSort} : ℕ → InequalitySystem s → Bool
  | 0, _ => false
  | n + 1, S => decide S.IsCanonicalSahlqvist || S.canonNext.any (witnessHasCanonical n)

/-- Bounded-fuel refutation check for `InequalitySystem.hasCanonical = false` (kernel-reducible). -/
def InequalitySystem.refuteHasCanonical {s : FrameSort} : ℕ → InequalitySystem s → Bool
  | 0, _ => false
  | n + 1, S => !decide S.IsCanonicalSahlqvist && S.canonNext.all (refuteHasCanonical n)

lemma InequalitySystem.hasCanonical_eq_true_of_witness {s : FrameSort} :
    ∀ (n : ℕ) (S : InequalitySystem s),
      S.witnessHasCanonical n = true → S.hasCanonical = true
  | 0, _, h => by cases h
  | n + 1, S, h => by
    dsimp only [witnessHasCanonical] at h
    rw [S.hasCanonical_eq, Bool.or_eq_true]
    rcases Bool.or_eq_true_iff.mp h with hc | hany
    · exact .inl hc
    · obtain ⟨S', hmem, hw⟩ := List.any_eq_true.mp hany
      exact .inr (List.any_eq_true.mpr ⟨S', hmem, hasCanonical_eq_true_of_witness n S' hw⟩)

lemma InequalitySystem.hasCanonical_eq_false_of_refute {s : FrameSort} :
    ∀ (n : ℕ) (S : InequalitySystem s),
      S.refuteHasCanonical n = true → S.hasCanonical = false
  | 0, _, h => by cases h
  | n + 1, S, h => by
    dsimp only [refuteHasCanonical] at h
    obtain ⟨hnc, hall⟩ := Bool.and_eq_true_iff.mp h
    rw [S.hasCanonical_eq]
    have hdec : decide S.IsCanonicalSahlqvist = false := Bool.not_eq_true' _ |>.mp hnc
    rw [hdec, Bool.false_or, Bool.eq_false_iff]
    intro hany
    obtain ⟨S', hmem, hcan'⟩ := List.any_eq_true.mp hany
    have hfalse := hasCanonical_eq_false_of_refute n S' (List.all_eq_true.mp hall S' hmem)
    rw [hfalse] at hcan'
    cases hcan'

lemma DfMLSequent.not_isSoundSahlqvist_of_refute (n : ℕ) (seq : DfMLSequent)
    (h1 : seq.ant.allTranslations.all fun α ↦
      seq.cons.allTranslations.all fun η ↦
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).refuteHasCanonical n)
    (h2 : seq.cons.allCotranslations.all fun β ↦
      seq.ant.allCotranslations.all fun δ ↦
        (InequalitySystem.ofSequent (SortedSequent.mk β δ)).refuteHasCanonical n) :
    ¬ seq.IsSoundSahlqvist := by
  intro hs
  change (∃ α ∈ seq.ant.allTranslations, ∃ η ∈ seq.cons.allTranslations,
      (InequalitySystem.ofSequent (SortedSequent.mk α η)).IsSoundSahlqvist) ∨
    (∃ β ∈ seq.cons.allCotranslations, ∃ δ ∈ seq.ant.allCotranslations,
      (InequalitySystem.ofSequent (SortedSequent.mk β δ)).IsSoundSahlqvist) at hs
  rcases hs with ⟨α, hα, η, hη, hs1⟩ | ⟨β, hβ, δ, hδ, hs2⟩
  · have href := List.all_eq_true.mp (List.all_eq_true.mp h1 α hα) η hη
    have hfalse := InequalitySystem.hasCanonical_eq_false_of_refute n _ href
    have htrue :=
      (InequalitySystem.ofSequent (SortedSequent.mk α η)).hasCanonical_iff_isSoundSahlqvist.mpr hs1
    rw [hfalse] at htrue; cases htrue
  · have href := List.all_eq_true.mp (List.all_eq_true.mp h2 β hβ) δ hδ
    have hfalse := InequalitySystem.hasCanonical_eq_false_of_refute n _ href
    have htrue :=
      (InequalitySystem.ofSequent (SortedSequent.mk β δ)).hasCanonical_iff_isSoundSahlqvist.mpr hs2
    rw [hfalse] at htrue; cases htrue

end DecidabilityProcedure

section Section4Examples

universe u

/-- Example `\label{cvc example}`: `{P'' ≤₁ P | (◇| P)' ≤_∂ P'}` reduces via `(R5.2)`, `(R6)`,
`(R1)` to the canonical Sahlqvist system `{Q =_∂ P' | ■ Q ≤_∂ Q}`. -/
theorem ex_cvc_reduction :
    SoundReduces (s := .dual)
      ⟨[(.one, 0)], [],
        .prime (.diaVert (.var .one 0)), .prime (.var .one 0)⟩
      ⟨[], [⟨.dual, 1, 0⟩],
        .boxVert (.var .dual 1), .var .dual 1⟩ ∧
    (⟨[], [⟨.dual, 1, 0⟩],
      .boxVert (.var .dual 1), .var .dual 1⟩ : InequalitySystem .dual).IsCanonicalSahlqvist := by
  refine ⟨?_, by decide⟩
  have s1 : SoundReductionStep (s := .dual)
      ⟨[(.one, 0)], [], .prime (.diaVert (.var .one 0)), .prime (.var .one 0)⟩
      ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩ :=
    .r5_ant _ _ _ _ _ (by decide)
  have s2 : SoundReductionStep (s := .dual)
      ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩
      ⟨[(.one, 0)], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩ :=
    .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
  have s3 : SoundReductionStep (s := .dual)
      ⟨[(.one, 0)], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩
      ⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩ :=
    .r1 [] [] (.one, 0) [⟨.dual, 1, 0⟩] _ _ ⟨by decide, by decide⟩
  exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3

/-- Example `\label{both}` (part 1): `□p ⊢ p` has both translation and co-translation soundly
Sahlqvist, so `□p ⊢ p` is `IsSoundSahlqvist`. -/
theorem ex_box_p_isSoundSahlqvist :
    (DfMLSequent.mk (.box (.var 0)) (.var 0)).IsSoundSahlqvist ∧
    (SortedSequent.mk (.boxMinus (.closure (.var .one 0)))
      (.closure (.var .one 0))).IsSoundSahlqvist ∧
    (SortedSequent.mk (.prime (s := .dual) (.var .one 0))
      (DfMLFormula.box (.var 0)).circ).IsSoundSahlqvist := by
  have h1 : (SortedSequent.mk (.boxMinus (.closure (.var .one 0)))
      (.closure (.var .one 0))).IsSoundSahlqvist := by
    refine ⟨⟨[(.one, 0)], [], .boxMinus (.var .one 0), .var .one 0⟩, by decide, ?_⟩
    exact Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))
  have h2 : (SortedSequent.mk (.prime (s := .dual) (.var .one 0))
      (DfMLFormula.box (.var 0)).circ).IsSoundSahlqvist := by
    refine ⟨⟨[], [⟨.dual, 1, 0⟩], .var .dual 1, .closure (.diaMinus (.var .dual 1))⟩,
      by decide, ?_⟩
    exact Relation.ReflTransGen.single
      (.r6 [] [] _ _ (.one, 0) 1 (by decide) (by decide) (by decide))
  exact ⟨.inl ⟨_, by decide, _, by decide, h1⟩, h1, h2⟩

/-- Example `\label{both}` (part 2): `p ⊢ ◇p` has both translation and co-translation soundly
Sahlqvist. -/
theorem ex_p_dia_isSoundSahlqvist :
    (DfMLSequent.mk (.var 0) (.dia (.var 0))).IsSoundSahlqvist ∧
    (SortedSequent.mk (DfMLFormula.var 0).bullet (DfMLFormula.dia (.var 0)).bullet).IsSoundSahlqvist
    ∧
    (SortedSequent.mk (DfMLFormula.dia (.var 0)).circ (DfMLFormula.var 0).circ).IsSoundSahlqvist :=
by
  let pVar : DfMLFormula := .var 0
  have h1 : (SortedSequent.mk pVar.bullet (DfMLFormula.dia pVar).bullet).IsSoundSahlqvist := by
    refine ⟨⟨[(.one, 0)], [], .var .one 0, .closure (.diaVert (.var .one 0))⟩, by decide, ?_⟩
    exact Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))
  have h2 : (SortedSequent.mk (DfMLFormula.dia pVar).circ pVar.circ).IsSoundSahlqvist := by
    refine ⟨⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩, by decide, ?_⟩
    have s1 : SoundReductionStep (s := .dual)
        (InequalitySystem.ofSequent (SortedSequent.mk (DfMLFormula.dia pVar).circ pVar.circ))
        ⟨[], [], .boxVert (.closure (.prime (.var .one 0))), .prime (.var .one 0)⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s2 : SoundReductionStep (s := .dual)
        ⟨[], [], .boxVert (.closure (.prime (.var .one 0))), .prime (.var .one 0)⟩
        ⟨[], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s3 : SoundReductionStep (s := .dual)
        ⟨[], [], .boxVert (.prime (.var .one 0)), .prime (.var .one 0)⟩
        ⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1), .var .dual 1⟩ :=
      .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3
  exact ⟨.inl ⟨pVar.bullet, pVar.bullet_mem_allTranslations, (DfMLFormula.dia pVar).bullet,
    (DfMLFormula.dia pVar).bullet_mem_allTranslations, h1⟩, h1, h2⟩

/-- Example `\label{only one is sahlqvist}` (positive co-translation half): `◇◇p ⊢ ◇p` has a
soundly Sahlqvist co-translation reducing to `{Q =_∂ P' | ■ Q ≤_∂ (◇| (■ Q)')'}`. -/
theorem ex_dia_dia_co_isSoundSahlqvist :
    (DfMLSequent.mk (.dia (.dia (.var 0))) (.dia (.var 0))).IsSoundSahlqvist ∧
    (SortedSequent.mk (DfMLFormula.dia (.var 0)).circ
      (DfMLFormula.dia (.dia (.var 0))).circ).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  have hco : (SortedSequent.mk (DfMLFormula.dia pVar).circ
      (DfMLFormula.dia (.dia pVar)).circ).IsSoundSahlqvist := by
    refine ⟨⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1),
      .prime (.diaVert (.prime (.boxVert (.var .dual 1))))⟩, by decide, ?_⟩
    have s1 : SoundReductionStep (s := .dual)
        (InequalitySystem.ofSequent
          (SortedSequent.mk (DfMLFormula.dia pVar).circ (DfMLFormula.dia (.dia pVar)).circ))
        ⟨[(.one, 0)], [], .prime (.diaVert (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩ :=
      .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
    have s2 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .prime (.diaVert (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩ :=
      .r5_ant _ _ _ _ _ (by decide)
    have s3 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.closure (.diaVert (.var .one 0))))⟩
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.prime (.boxVert (.prime (.var .one 0)))))⟩ :=
      .r5_cons _ _ _ _ _ (by decide)
    have s4 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [], .boxVert (.prime (.var .one 0)),
          .prime (.diaVert (.prime (.boxVert (.prime (.var .one 0)))))⟩
        ⟨[(.one, 0)], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1),
          .prime (.diaVert (.prime (.boxVert (.var .dual 1))))⟩ :=
      .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
    have s5 : SoundReductionStep (s := .dual)
        ⟨[(.one, 0)], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1),
          .prime (.diaVert (.prime (.boxVert (.var .dual 1))))⟩
        ⟨[], [⟨.dual, 1, 0⟩], .boxVert (.var .dual 1),
          .prime (.diaVert (.prime (.boxVert (.var .dual 1))))⟩ :=
      .r1 [] _ (.one, 0) _ _ _ ⟨by decide, by decide⟩
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4 |>.tail s5
  exact ⟨.inr ⟨(DfMLFormula.dia pVar).circ, (DfMLFormula.dia pVar).circ_mem_allCotranslations,
    (DfMLFormula.dia (.dia pVar)).circ,
    (DfMLFormula.dia (.dia pVar)).circ_mem_allCotranslations, hco⟩, hco⟩

/-- Example `\label{only one is sahlqvist}` (negative 1-translation half): no 1-translation of
`◇◇p ⊢ ◇p` reduces under `SoundReductionStep` to canonical Sahlqvist form. -/
theorem ex_dia_dia_one_not_isSoundSahlqvist :
    ∀ α ∈ (DfMLFormula.dia (.dia (.var 0))).allTranslations,
      ∀ η ∈ (DfMLFormula.dia (.var 0)).allTranslations,
        ¬ (SortedSequent.mk α η).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  have href : ((DfMLFormula.dia (.dia pVar)).allTranslations.all fun α ↦
      (DfMLFormula.dia pVar).allTranslations.all fun η ↦
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).refuteHasCanonical 8) = true := by
    decide
  intro α hα η hη hs
  have hfalse := InequalitySystem.hasCanonical_eq_false_of_refute 8 _
    (List.all_eq_true.mp (List.all_eq_true.mp href α hα) η hη)
  have htrue :=
    (InequalitySystem.ofSequent (SortedSequent.mk α η)).hasCanonical_iff_isSoundSahlqvist.mpr hs
  rw [hfalse] at htrue; cases htrue

/-- Example `\label{K1-K2}` (part 1): `(K1)` (`◇p ∧ □q ⊢ ◇(p ∧ q)`) reduces under
`PaperReductionStep` (using `(R9)`) to canonical Sahlqvist form. -/
theorem ex_k1_isPaperSahlqvist :
    (DfMLSequent.mk (.and (.dia (.var 0)) (.box (.var 1)))
      (.dia (.and (.var 0) (.var 1)))).IsPaperSahlqvist := by
  let α0 : SortedFormula .one :=
    .inter (.closure (.diaVert (.closure (.var .one 0))))
      (.prime (.diaMinus (.prime (.var .one 1))))
  let η0 : SortedFormula .one :=
    .closure (.diaVert (.inter (.closure (.var .one 0)) (.closure (.var .one 1))))
  have hs : (SortedSequent.mk α0 η0).IsPaperSahlqvist := by
    refine ⟨⟨[(.one, 0), (.one, 1)], [],
        .inter (.diaVert (.var .one 0)) (.boxMinus (.var .one 1)),
        .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩, by decide, ?_⟩
    have s1 : PaperReductionStep
        (InequalitySystem.ofSequent (SortedSequent.mk α0 η0))
        ⟨[], [],
          .inter (.closure (.diaVert (.closure (.var .one 0))))
            (.boxMinus (.closure (.var .one 1))),
          η0⟩ :=
      .of_sound (.r5_ant _ _ _ _ _ (by decide))
    have s2 : PaperReductionStep
        ⟨[], [],
          .inter (.closure (.diaVert (.closure (.var .one 0))))
            (.boxMinus (.closure (.var .one 1))),
          η0⟩
        ⟨[(.one, 0)], [],
          .inter (.closure (.diaVert (.var .one 0)))
            (.boxMinus (.closure (.var .one 1))),
          .closure (.diaVert (.inter (.var .one 0) (.closure (.var .one 1))))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 0) (by decide) (by decide))
    have s3 : PaperReductionStep
        ⟨[(.one, 0)], [],
          .inter (.closure (.diaVert (.var .one 0)))
            (.boxMinus (.closure (.var .one 1))),
          .closure (.diaVert (.inter (.var .one 0) (.closure (.var .one 1))))⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.var .one 1)),
          .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 1) (by decide) (by decide))
    have s4 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1)], [],
          .inter (.closure (.diaVert (.var .one 0))) (.boxMinus (.var .one 1)),
          .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .inter (.diaVert (.var .one 0)) (.boxMinus (.var .one 1)),
          .closure (.diaVert (.inter (.var .one 0) (.var .one 1)))⟩ :=
      .r9_one _ _ _ _ 1 (by decide) (by decide)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4
  exact .inl ⟨α0, by decide, η0, by decide, hs⟩

/-- Example `\label{K1-K2}` (part 2): `(K2)` (`□(p ∨ q) ⊢ ◇p ∨ □q`) reduces under
`PaperReductionStep` (using `(R5.1)`, `(R5.4)`, `(R6)`, and `(R9)`) to canonical Sahlqvist
form. -/
theorem ex_k2_isPaperSahlqvist :
    (DfMLSequent.mk (.box (.or (.var 0) (.var 1)))
      (.or (.dia (.var 0)) (.box (.var 1)))).IsPaperSahlqvist := by
  let β0 : SortedFormula .dual :=
    .inter (.prime (.diaVert (.closure (.var .one 0))))
      (.closure (.diaMinus (.prime (.var .one 1))))
  let δ0 : SortedFormula .dual :=
    .closure (.diaMinus (.inter (.prime (.var .one 0)) (.prime (.var .one 1))))
  have hs : (SortedSequent.mk β0 δ0).IsPaperSahlqvist := by
    refine ⟨⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
        .inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3)),
        .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩, by decide, ?_⟩
    have s1 : PaperReductionStep
        (InequalitySystem.ofSequent (SortedSequent.mk β0 δ0))
        ⟨[], [],
          .inter (.boxVert (.closure (.prime (.var .one 0))))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          δ0⟩ :=
      .of_sound (.r5_ant _ _ _ _ _ (by decide))
    have s2 : PaperReductionStep
        ⟨[], [],
          .inter (.boxVert (.closure (.prime (.var .one 0))))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          δ0⟩
        ⟨[], [],
          .inter (.boxVert (.prime (.var .one 0)))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          δ0⟩ :=
      .of_sound (.r5_ant _ _ _ _ _ (by decide))
    have s3 : PaperReductionStep
        ⟨[], [],
          .inter (.boxVert (.prime (.var .one 0)))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          δ0⟩
        ⟨[], [⟨.dual, 2, 0⟩],
          .inter (.boxVert (.var .dual 2))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          .closure (.diaMinus (.inter (.var .dual 2) (.prime (.var .one 1))))⟩ :=
      .of_sound (.r6 _ _ _ _ (.one, 0) 2 (by decide) (by decide) (by decide))
    have s4 : PaperReductionStep
        ⟨[], [⟨.dual, 2, 0⟩],
          .inter (.boxVert (.var .dual 2))
            (.closure (.diaMinus (.prime (.var .one 1)))),
          .closure (.diaMinus (.inter (.var .dual 2) (.prime (.var .one 1))))⟩
        ⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
          .inter (.boxVert (.var .dual 2))
            (.closure (.diaMinus (.var .dual 3))),
          .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩ :=
      .of_sound (.r6 _ _ _ _ (.one, 1) 3 (by decide) (by decide) (by decide))
    have s5 : PaperReductionStep
        ⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
          .inter (.boxVert (.var .dual 2)) (.closure (.diaMinus (.var .dual 3))),
          .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩
        ⟨[], [⟨.dual, 2, 0⟩, ⟨.dual, 3, 1⟩],
          .inter (.boxVert (.var .dual 2)) (.diaMinus (.var .dual 3)),
          .closure (.diaMinus (.inter (.var .dual 2) (.var .dual 3)))⟩ :=
      .r9_dual_left _ _ _ _ 2 (by decide) (by decide)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4 |>.tail s5
  exact .inr ⟨β0, by decide, δ0, by decide, hs⟩

/-- Galois-closedness check extending `.prime` and `.inter` with all five box operators
(`boxMinus`, `boxVert`, `bnegPow`, `bboxOne`, `bboxDual`) over constrained variables. -/
def SortedFormula.isGaloisClosed (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort}, SortedFormula s → Bool
  | s, .var _ i => constrained (s, i)
  | _, .prime _ => true
  | _, .inter a b => a.isGaloisClosed constrained && b.isGaloisClosed constrained
  | _, .boxMinus a => a.isGaloisClosed constrained
  | _, .boxVert b => b.isGaloisClosed constrained
  | _, .bnegPow b => b.isGaloisClosed constrained
  | _, .bboxOne a => a.isGaloisClosed constrained
  | _, .bboxDual b => b.isGaloisClosed constrained
  | _, _ => false

private lemma bboxOne_eq_sortedPowersetResidual {F : SortedFrame.{u}} (A : Set F.Z₁) :
    F.bboxOne A = sortedPowersetResidual F.rDiaSorted 0 (fun _ : Fin 1 ↦ (∅ : Set F.Z₁)) A := by
  ext x
  rw [SortedFrame.mem_bboxOne_iff, mem_sortedPowersetResidual_iff]
  constructor
  · rintro hx z ⟨u, hz, hu⟩
    have hu0 : u 0 ∈ ({x} : Set F.Z₁) := by simpa using hu 0
    rw [Set.mem_singleton_iff] at hu0
    exact hx z (hu0 ▸ hz)
  · intro hx z hzx
    apply hx
    refine ⟨fun _ ↦ x, hzx, fun k ↦ ?_⟩
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp

private lemma bboxDual_eq_sortedPowersetResidual {F : SortedFrame.{u}} (B : Set F.Z₂) :
    F.bboxDual B = sortedPowersetResidual F.rBoxSorted 0 (fun _ : Fin 1 ↦ (∅ : Set F.Z₂)) B := by
  ext y
  rw [SortedFrame.mem_bboxDual_iff, mem_sortedPowersetResidual_iff]
  constructor
  · rintro hy v ⟨u, hv, hu⟩
    have hu0 : u 0 ∈ ({y} : Set F.Z₂) := by simpa using hu 0
    rw [Set.mem_singleton_iff] at hu0
    exact hy v (hu0 ▸ hv)
  · intro hy v hvy
    apply hy
    refine ⟨fun _ ↦ y, hvy, fun k ↦ ?_⟩
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp

/-- On every smooth frame, any formula passing `isGaloisClosed` evaluates to a Galois-closed set
under models satisfying its constrained variables. -/
theorem SortedFormula.isGaloisAt_of_isGaloisClosed {F : SortedFrame.{u}} (hF : F.IsSmooth)
    (M : SortedModel F) (constrained : FrameSort × ℕ → Bool)
    (hC : ∀ p, constrained p = true → IsGaloisAt F.I p.1 (M.valAt p.1 p.2)) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      φ.isGaloisClosed constrained = true → IsGaloisAt F.I s (φ.evalSet M)
  | .one, .var .one i, h => hC (.one, i) h
  | .dual, .var .dual i, h => hC (.dual, i) h
  | .one, .prime ψ, _ => by
    change IsGaloisOne F.I (polarDual F.I (ψ.evalSet M))
    exact isGaloisOne_polarDual _
  | .dual, .prime ψ, _ => by
    change IsGaloisDual F.I (polarOne F.I (ψ.evalSet M))
    exact isGaloisDual_polarOne _
  | s, .inter a b, h => by
    simp only [isGaloisClosed, Bool.and_eq_true] at h
    have ha := isGaloisAt_of_isGaloisClosed hF M constrained hC a h.1
    have hb := isGaloisAt_of_isGaloisClosed hF M constrained hC b h.2
    cases s
    · simpa [evalSet_inter] using IsGaloisOne.inter ha hb
    · simpa [evalSet_inter] using IsGaloisDual.inter ha hb
  | .one, .boxMinus a, h => by
    have ha := isGaloisAt_of_isGaloisClosed hF M constrained hC a h
    change IsGaloisOne F.I (F.boxMinus (a.evalSet M))
    rw [← F.cBox_eq_boxMinus hF.2.1 ha]
    exact isGaloisOne_polarDual _
  | .dual, .boxVert b, h => by
    have hb := isGaloisAt_of_isGaloisClosed hF M constrained hC b h
    change IsGaloisDual F.I (F.boxVert (b.evalSet M))
    rw [← F.polarOne_diaVert_polarDual_eq_boxVert hF.1 hb]
    exact isGaloisDual_polarOne _
  | .one, .bnegPow b, h => by
    have hb := isGaloisAt_of_isGaloisClosed hF M constrained hC b h
    change IsGaloisOne F.I (F.bnegPow (b.evalSet M))
    rw [F.bnegPow_eq_cWN_polarDual hF.2.2.1 hb]
    exact isGaloisOne_polarDual _
  | .one, .bboxOne a, h => by
    have ha := isGaloisAt_of_isGaloisClosed hF M constrained hC a h
    change IsGaloisOne F.I (F.bboxOne (a.evalSet M))
    rw [bboxOne_eq_sortedPowersetResidual]
    exact isGaloisAt_sortedPowersetResidual ((F.smoothRDia_iff_isSmoothRel).mp hF.1) 0 _ ha
  | .dual, .bboxDual b, h => by
    have hb := isGaloisAt_of_isGaloisClosed hF M constrained hC b h
    change IsGaloisDual F.I (F.bboxDual (b.evalSet M))
    rw [bboxDual_eq_sortedPowersetResidual]
    exact isGaloisAt_sortedPowersetResidual ((F.smoothRBox_iff_isSmoothRel).mp hF.2.1) 0 _ hb

/-- Generalized `(R2)` equivalence on smooth frames when the consequent passes `isGaloisClosed`
(including `■(...)` and `⊞(...)` in the Fischer--Servi derivations). -/
theorem r2_galoisClosed_frameEquiv {F : SortedFrame.{u}} (hF : F.IsSmooth) {s : FrameSort}
    (stb : List (FrameSort × ℕ)) (cvc : List ChangeVarConstraint) (ζ cons : SortedFormula s)
    (hclosed : cons.isGaloisClosed
      (InequalitySystem.isConstrained ⟨stb, cvc, ζ.closure, cons⟩) = true) :
    InequalitySystem.FrameEquiv F ⟨stb, cvc, ζ.closure, cons⟩ ⟨stb, cvc, ζ, cons⟩ := by
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · have heqv : ζ.closure.evalSet M = closureAt F.I s (ζ.evalSet M) :=
      SortedFormula.evalSet_closure_eq_closureAt M ζ
    have hgal : IsGaloisAt F.I s (cons.evalSet M) :=
      SortedFormula.isGaloisAt_of_isGaloisClosed hF M _
        (fun _ hp ↦ InequalitySystem.isGaloisAt_of_isConstrained hM hp) cons hclosed
    have hm := h M hM
    change ζ.closure.evalSet M ⊆ cons.evalSet M at hm
    rw [heqv, closureAt_subset_iff hgal] at hm
    exact hm
  · have heqv : ζ.closure.evalSet M = closureAt F.I s (ζ.evalSet M) :=
      SortedFormula.evalSet_closure_eq_closureAt M ζ
    have hgal : IsGaloisAt F.I s (cons.evalSet M) :=
      SortedFormula.isGaloisAt_of_isGaloisClosed hF M _
        (fun _ hp ↦ InequalitySystem.isGaloisAt_of_isConstrained hM hp) cons hclosed
    have hm := h M hM
    change ζ.evalSet M ⊆ cons.evalSet M at hm
    change ζ.closure.evalSet M ⊆ cons.evalSet M
    rw [heqv, closureAt_subset_iff hgal]
    exact hm

/-- Section 4.3 example: `p ⊢ ▽▽p` reduces via `(R4)` to canonical Sahlqvist form. -/
theorem ex_p_wn_wn_isSoundSahlqvist :
    (DfMLSequent.mk (.var 0) (.wn (.wn (.var 0)))).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  refine .inl ⟨pVar.bullet, pVar.bullet_mem_allTranslations,
    (DfMLFormula.wn (.wn pVar)).bullet, (DfMLFormula.wn (.wn pVar)).bullet_mem_allTranslations, ?_⟩
  refine ⟨⟨[(.one, 0)], [], .var .one 0, .prime (.tdown (.prime (.tdown (.var .one 0))))⟩,
    by decide, ?_⟩
  exact Relation.ReflTransGen.single (.r4 [] [] _ _ (.one, 0) (by decide) (by decide))

/-- Section 4.3 example: `▽▽p ⊢ p` reduces via co-translation `(R5.7)` + `(R6)` to canonical
Sahlqvist form. -/
theorem ex_wn_wn_p_isSoundSahlqvist :
    (DfMLSequent.mk (.wn (.wn (.var 0))) (.var 0)).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  refine .inr ⟨pVar.circ, pVar.circ_mem_allCotranslations,
    (DfMLFormula.wn (.wn pVar)).circ, (DfMLFormula.wn (.wn pVar)).circ_mem_allCotranslations, ?_⟩
  refine ⟨⟨[], [⟨.dual, 1, 0⟩], .var .dual 1,
      .closure (.tdown (.bnegPow (.var .dual 1)))⟩, by decide, ?_⟩
  have s1 : SoundReductionStep (s := .dual)
      (InequalitySystem.ofSequent (SortedSequent.mk pVar.circ (DfMLFormula.wn (.wn pVar)).circ))
      ⟨[], [], .prime (.var .one 0),
        .closure (.tdown (.bnegPow (.prime (.var .one 0))))⟩ :=
    .r5_cons _ _ _ _ _ (by decide)
  have s2 : SoundReductionStep (s := .dual)
      ⟨[], [], .prime (.var .one 0),
        .closure (.tdown (.bnegPow (.prime (.var .one 0))))⟩
      ⟨[], [⟨.dual, 1, 0⟩], .var .dual 1,
        .closure (.tdown (.bnegPow (.var .dual 1)))⟩ :=
    .r6 _ _ _ _ (.one, 0) 1 (by decide) (by decide) (by decide)
  exact Relation.ReflTransGen.single s1 |>.tail s2

/-- Section 4.3 non-example: the intuitionistic contradiction principle `p ∧ ▽p ⊢ ⊥` is not
soundly Sahlqvist. -/
theorem ex_intuitionistic_not_isSoundSahlqvist :
    ¬ (DfMLSequent.mk (.and (.var 0) (.wn (.var 0))) .bot).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  have h1 : ((DfMLFormula.and pVar (.wn pVar)).allTranslations.all fun α ↦
      (DfMLFormula.bot).allTranslations.all fun η ↦
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).refuteHasCanonical 8) = true := by
    decide
  have h2 : ((DfMLFormula.bot).allCotranslations.all fun β ↦
      (DfMLFormula.and pVar (.wn pVar)).allCotranslations.all fun δ ↦
        (InequalitySystem.ofSequent (SortedSequent.mk β δ)).refuteHasCanonical 8) = true := by
    decide
  exact DfMLSequent.not_isSoundSahlqvist_of_refute 8 _ h1 h2

/-- Section 4.3 non-example: the Kleene negation axiom `p ∧ ▽p ⊢ q ∨ ▽q` is not soundly
Sahlqvist. -/
theorem ex_kleene_not_isSoundSahlqvist :
    ¬ (DfMLSequent.mk (.and (.var 0) (.wn (.var 0)))
        (.or (.var 1) (.wn (.var 1)))).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  let qVar : DfMLFormula := .var 1
  have h1 : ((DfMLFormula.and pVar (.wn pVar)).allTranslations.all fun α ↦
      (DfMLFormula.or qVar (.wn qVar)).allTranslations.all fun η ↦
        (InequalitySystem.ofSequent (SortedSequent.mk α η)).refuteHasCanonical 8) = true := by
    decide
  have h2 : ((DfMLFormula.or qVar (.wn qVar)).allCotranslations.all fun β ↦
      (DfMLFormula.and pVar (.wn pVar)).allCotranslations.all fun δ ↦
        (InequalitySystem.ofSequent (SortedSequent.mk β δ)).refuteHasCanonical 8) = true := by
    decide
  exact DfMLSequent.not_isSoundSahlqvist_of_refute 8 _ h1 h2

/-- Section 4.4 example (Contraction co-translation): `p → (p → q) ⊢ p → q` is soundly
Sahlqvist via its co-translation `(P'' ▷ Q')'' ≤_∂ (P'' ▷ (P'' ▷ Q')'')''`. -/
theorem ex_contraction_co_isSoundSahlqvist :
    (DfMLSequent.mk (.imp (.var 0) (.imp (.var 0) (.var 1)))
      (.imp (.var 0) (.var 1))).IsSoundSahlqvist := by
  let pVar : DfMLFormula := .var 0
  let qVar : DfMLFormula := .var 1
  refine .inr ⟨(DfMLFormula.imp pVar qVar).circ,
    (DfMLFormula.imp pVar qVar).circ_mem_allCotranslations,
    (DfMLFormula.imp pVar (.imp pVar qVar)).circ,
    (DfMLFormula.imp pVar (.imp pVar qVar)).circ_mem_allCotranslations, ?_⟩
  refine ⟨⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .tright (.var .one 0) (.var .dual 2),
      .closure (.tright (.var .one 0)
        (.closure (.tright (.var .one 0) (.var .dual 2))))⟩, by decide, ?_⟩
  have s1 : SoundReductionStep
      (InequalitySystem.ofSequent (SortedSequent.mk
        (DfMLFormula.imp pVar qVar).circ (DfMLFormula.imp pVar (.imp pVar qVar)).circ))
      ⟨[(.one, 0)], [],
        .closure (.tright (.var .one 0) (.prime (.var .one 1))),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.prime (.var .one 1)))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.tright (.var .one 0) (.prime (.var .one 1))),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.prime (.var .one 1)))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.tright (.var .one 0) (.var .dual 2)),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.var .dual 2))))⟩ :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.tright (.var .one 0) (.var .dual 2)),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.var .dual 2))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .tright (.var .one 0) (.var .dual 2),
        .closure (.tright (.var .one 0)
          (.closure (.tright (.var .one 0) (.var .dual 2))))⟩ :=
    .r3 _ _ _ _
  exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3

/-- Section 4.4 example (Contraction 1-translation): `p → (p → q) ⊢ p → q` also reduces under
`PaperReductionStep` (`(R5.9)` and `(R8)`) via its `↣`-translation to
`{P'' ≤₁ P | P ≤₁ P ⊙ P}`. -/
theorem ex_contraction_one_isPaperSahlqvist :
    (DfMLSequent.mk (.imp (.var 0) (.imp (.var 0) (.var 1)))
      (.imp (.var 0) (.var 1))).IsPaperSahlqvist := by
  let α0 : SortedFormula .one :=
    .impPow (.closure (.var .one 0)) (.impPow (.closure (.var .one 0)) (.closure (.var .one 1)))
  let η0 : SortedFormula .one := .impPow (.closure (.var .one 0)) (.closure (.var .one 1))
  have hs : (SortedSequent.mk α0 η0).IsPaperSahlqvist := by
    refine ⟨⟨[(.one, 0)], [], .var .one 0, .odot (.var .one 0) (.var .one 0)⟩, by decide, ?_⟩
    have s1 : PaperReductionStep
        (InequalitySystem.ofSequent (SortedSequent.mk α0 η0))
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.closure (.var .one 1))),
          .impPow (.var .one 0) (.closure (.var .one 1))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 0) (by decide) (by decide))
    have s2 : PaperReductionStep
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.closure (.var .one 1))),
          .impPow (.var .one 0) (.closure (.var .one 1))⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.var .one 1)),
          .impPow (.var .one 0) (.var .one 1)⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 1) (by decide) (by decide))
    have s3 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 0) (.var .one 1)),
          .impPow (.var .one 0) (.var .one 1)⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.odot (.var .one 0) (.var .one 0)) (.var .one 1),
          .impPow (.var .one 0) (.var .one 1)⟩ :=
      .r5_paper_ant _ _ _ _ _ (by decide)
    have s4 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.odot (.var .one 0) (.var .one 0)) (.var .one 1),
          .impPow (.var .one 0) (.var .one 1)⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .var .one 0, .odot (.var .one 0) (.var .one 0)⟩ :=
      .r8 _ _ _ _ 1
    have s5 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1)], [], .var .one 0, .odot (.var .one 0) (.var .one 0)⟩
        ⟨[(.one, 0)], [], .var .one 0, .odot (.var .one 0) (.var .one 0)⟩ :=
      .of_sound (.r1 [(.one, 0)] [] (.one, 1) _ _ _ ⟨by decide, by decide⟩)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4 |>.tail s5
  exact .inl ⟨α0, by decide, η0, by decide, hs⟩

/-- Section 4.4 example (Weakening): `p ⊢ q → p` reduces via `(R7)` and `(R4)` to
`{P'' ≤₁ P, Q'' ≤₁ Q | Q ⊙ P ≤₁ P}`, hence is soundly Sahlqvist. -/
theorem ex_weakening_isSoundSahlqvist :
    (DfMLSequent.mk (.var 0) (.imp (.var 1) (.var 0))).IsSoundSahlqvist := by
  let α0 : SortedFormula .one := .closure (.var .one 0)
  let η0 : SortedFormula .one := .impPow (.closure (.var .one 1)) (.closure (.var .one 0))
  have hs : (SortedSequent.mk α0 η0).IsSoundSahlqvist := by
    refine ⟨⟨[(.one, 0), (.one, 1)], [], .odot (.var .one 1) (.var .one 0), .var .one 0⟩,
      by decide, ?_⟩
    have s1 : SoundReductionStep
        (InequalitySystem.ofSequent (SortedSequent.mk α0 η0))
        ⟨[], [], .odot (.closure (.var .one 1)) (.closure (.var .one 0)), α0⟩ :=
      .r7_imp _ _ _ _ _
    have s2 : SoundReductionStep
        ⟨[], [], .odot (.closure (.var .one 1)) α0, α0⟩
        ⟨[(.one, 0)], [], .odot (.closure (.var .one 1)) (.var .one 0), .var .one 0⟩ :=
      .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
    have s3 : SoundReductionStep
        ⟨[(.one, 0)], [], .odot (.closure (.var .one 1)) (.var .one 0), .var .one 0⟩
        ⟨[(.one, 0), (.one, 1)], [], .odot (.var .one 1) (.var .one 0), .var .one 0⟩ :=
      .r4 _ _ _ _ (.one, 1) (by decide) (by decide)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3
  exact .inl ⟨α0, by decide, η0, by decide, hs⟩

/-- Section 4.4 example (Exchange): `p₁ → (p₂ → p₃) ⊢ p₂ → (p₁ → p₃)` reduces under
`PaperReductionStep` (`(R4)`, `(R5.9)`, `(R8)`, `(R1)`) to canonical Sahlqvist form. -/
theorem ex_exchange_isPaperSahlqvist :
    (DfMLSequent.mk (.imp (.var 0) (.imp (.var 1) (.var 2)))
      (.imp (.var 1) (.imp (.var 0) (.var 2)))).IsPaperSahlqvist := by
  let α0 : SortedFormula .one :=
    .impPow (.closure (.var .one 0)) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2)))
  let η0 : SortedFormula .one :=
    .impPow (.closure (.var .one 1)) (.impPow (.closure (.var .one 0)) (.closure (.var .one 2)))
  have hs : (SortedSequent.mk α0 η0).IsPaperSahlqvist := by
    refine ⟨⟨[(.one, 0), (.one, 1)], [],
        .odot (.var .one 0) (.var .one 1), .odot (.var .one 1) (.var .one 0)⟩, by decide, ?_⟩
    have s1 : PaperReductionStep
        (InequalitySystem.ofSequent (SortedSequent.mk α0 η0))
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2))),
          .impPow (.closure (.var .one 1)) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 0) (by decide) (by decide))
    have s2 : PaperReductionStep
        ⟨[(.one, 0)], [],
          .impPow (.var .one 0) (.impPow (.closure (.var .one 1)) (.closure (.var .one 2))),
          .impPow (.closure (.var .one 1)) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.closure (.var .one 2))),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 1) (by decide) (by decide))
    have s3 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.closure (.var .one 2))),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.closure (.var .one 2)))⟩
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.var .one 2)),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2))⟩ :=
      .of_sound (.r4 _ _ _ _ (.one, 2) (by decide) (by decide))
    have s4 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.var .one 0) (.impPow (.var .one 1) (.var .one 2)),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2))⟩
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.odot (.var .one 1) (.var .one 0)) (.var .one 2),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2))⟩ :=
      .r5_paper_ant _ _ _ _ _ (by decide)
    have s5 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.odot (.var .one 1) (.var .one 0)) (.var .one 2),
          .impPow (.var .one 1) (.impPow (.var .one 0) (.var .one 2))⟩
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.odot (.var .one 1) (.var .one 0)) (.var .one 2),
          .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2)⟩ :=
      .r5_paper_cons _ _ _ _ _ (by decide)
    have s6 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .impPow (.odot (.var .one 1) (.var .one 0)) (.var .one 2),
          .impPow (.odot (.var .one 0) (.var .one 1)) (.var .one 2)⟩
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .odot (.var .one 0) (.var .one 1),
          .odot (.var .one 1) (.var .one 0)⟩ :=
      .r8 _ _ _ _ 2
    have s7 : PaperReductionStep
        ⟨[(.one, 0), (.one, 1), (.one, 2)], [],
          .odot (.var .one 0) (.var .one 1), .odot (.var .one 1) (.var .one 0)⟩
        ⟨[(.one, 0), (.one, 1)], [],
          .odot (.var .one 0) (.var .one 1), .odot (.var .one 1) (.var .one 0)⟩ :=
      .of_sound (.r1 [(.one, 0), (.one, 1)] [] (.one, 2) _ _ _ ⟨by decide, by decide⟩)
    exact Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4 |>.tail s5
      |>.tail s6 |>.tail s7
  exact .inl ⟨α0, by decide, η0, by decide, hs⟩

/-- Section 4.4 example (Fischer--Servi 1): `◇(p → q) ⊢ □p → ◇q` is frame-equivalent on every
quasi-serial smooth frame to the canonical Sahlqvist system
`{P'' ≤₁ P, Q₁ =_∂ Q' | ⊟ P ▷ ■ Q₁ ≤_∂ ■ (P ▷ Q₁)''}` (combining `SoundReduces` with
`r2_galoisClosed_frameEquiv`). -/
theorem ex_fischer_servi_1_frameEquiv {F : SortedFrame.{u}} (hF0 : F.IsQuasiSerial)
    (hF2 : F.IsSmooth) :
    let seq : DfMLSequent := ⟨.dia (.imp (.var 0) (.var 1)), .imp (.box (.var 0)) (.dia (.var 1))⟩
    let S_can : InequalitySystem .dual :=
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .tright (.boxMinus (.var .one 0)) (.boxVert (.var .dual 2)),
        .boxVert (.closure (.tright (.var .one 0) (.var .dual 2)))⟩
    S_can.IsCanonicalSahlqvist ∧
    (seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, S_can.SatisfiesConstraints M → S_can.mainSequent.ValidInModel M) := by
  let seq : DfMLSequent := ⟨.dia (.imp (.var 0) (.var 1)), .imp (.box (.var 0)) (.dia (.var 1))⟩
  let β0 : SortedFormula .dual := .closure (.tright (.boxMinus (.closure (.var .one 0)))
    (.boxVert (.prime (.var .one 1))))
  let δ0 : SortedFormula .dual := .boxVert (.closure (.tright (.closure (.var .one 0))
    (.prime (.var .one 1))))
  let S_mid : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.var .dual 2))),
      .boxVert (.closure (.tright (.var .one 0) (.var .dual 2)))⟩
  let S_can : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .tright (.boxMinus (.var .one 0)) (.boxVert (.var .dual 2)),
      .boxVert (.closure (.tright (.var .one 0) (.var .dual 2)))⟩
  have hβ0 : β0 ∈ seq.cons.allCotranslations := by decide
  have hδ0 : δ0 ∈ seq.ant.allCotranslations := by decide
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨β0, δ0⟩)
      ⟨[(.one, 0)], [],
        .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.prime (.var .one 1)))),
        .boxVert (.closure (.tright (.var .one 0) (.prime (.var .one 1))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.tright (.boxMinus (.var .one 0)) (.boxVert (.prime (.var .one 1)))),
        .boxVert (.closure (.tright (.var .one 0) (.prime (.var .one 1))))⟩
      S_mid :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨β0, δ0⟩) S_mid :=
    Relation.ReflTransGen.single s1 |>.tail s2
  have hfe1 := SoundReduces.frameEquiv hF2 hred
  have hfe2 : InequalitySystem.FrameEquiv F S_mid S_can :=
    r2_galoisClosed_frameEquiv hF2 [(.one, 0)] [⟨.dual, 2, 1⟩] _ _ (by decide)
  refine ⟨by decide, ?_⟩
  rw [seq.validOnFrame_iff_sortedCotranslation hF0 hF2 hβ0 hδ0]
  have hfe := hfe1.trans hfe2
  exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
    fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩

/-- Section 4.4 example (Fischer--Servi 2): `◇p → □q ⊢ □(p → q)` is frame-equivalent on every
quasi-serial smooth frame to the canonical Sahlqvist system
`{P'' ≤₁ P, Q₁ =_∂ Q' | P ▷ Q₁ ≤_∂ ⊞ ((◇| P)'' ▷ (◇- Q₁)'')''}`. -/
theorem ex_fischer_servi_2_frameEquiv {F : SortedFrame.{u}} (hF0 : F.IsQuasiSerial)
    (hF2 : F.IsSmooth) :
    let seq : DfMLSequent := ⟨.imp (.dia (.var 0)) (.box (.var 1)), .box (.imp (.var 0) (.var 1))⟩
    let S_can : InequalitySystem .dual :=
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .tright (.var .one 0) (.var .dual 2),
        .bboxDual (.closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2)))))⟩
    S_can.IsCanonicalSahlqvist ∧
    (seq.ValidOnFrame F ↔
      ∀ M : SortedModel F, S_can.SatisfiesConstraints M → S_can.mainSequent.ValidInModel M) := by
  let pVar : DfMLFormula := .var 0
  let qVar : DfMLFormula := .var 1
  let seq : DfMLSequent := ⟨.imp (.dia pVar) (.box qVar), .box (.imp pVar qVar)⟩
  let β0 : SortedFormula .dual := (DfMLFormula.box (.imp pVar qVar)).circ
  let δ0 : SortedFormula .dual := (DfMLFormula.imp (.dia pVar) (.box qVar)).circ
  let S_mid : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .closure (.tright (.var .one 0) (.var .dual 2)),
      .bboxDual (.closure (.tright (.closure (.diaVert (.var .one 0)))
        (.closure (.diaMinus (.var .dual 2)))))⟩
  let S_can : InequalitySystem .dual :=
    ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
      .tright (.var .one 0) (.var .dual 2),
      .bboxDual (.closure (.tright (.closure (.diaVert (.var .one 0)))
        (.closure (.diaMinus (.var .dual 2)))))⟩
  have hβ0 : β0 ∈ seq.cons.allCotranslations := DfMLFormula.circ_mem_allCotranslations _
  have hδ0 : δ0 ∈ seq.ant.allCotranslations := DfMLFormula.circ_mem_allCotranslations _
  have s1 : SoundReductionStep (InequalitySystem.ofSequent ⟨β0, δ0⟩)
      ⟨[(.one, 0)], [],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.prime (.var .one 1))))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))))⟩ :=
    .r4 _ _ _ _ (.one, 0) (by decide) (by decide)
  have s2 : SoundReductionStep
      ⟨[(.one, 0)], [],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.prime (.var .one 1))))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.prime (.var .one 1)))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.var .dual 2)))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩ :=
    .r6 _ _ _ _ (.one, 1) 2 (by decide) (by decide) (by decide)
  have s3 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .closure (.diaMinus (.closure (.tright (.var .one 0) (.var .dual 2)))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .diaMinus (.closure (.tright (.var .one 0) (.var .dual 2))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩ :=
    .r3 _ _ _ _
  have s4 : SoundReductionStep
      ⟨[(.one, 0)], [⟨.dual, 2, 1⟩],
        .diaMinus (.closure (.tright (.var .one 0) (.var .dual 2))),
        .closure (.tright (.closure (.diaVert (.var .one 0)))
          (.closure (.diaMinus (.var .dual 2))))⟩
      S_mid :=
    .r7_diaMinus _ _ _ _
  have hred : SoundReduces (InequalitySystem.ofSequent ⟨β0, δ0⟩) S_mid :=
    Relation.ReflTransGen.refl.tail s1 |>.tail s2 |>.tail s3 |>.tail s4
  have hfe1 := SoundReduces.frameEquiv hF2 hred
  have hfe2 : InequalitySystem.FrameEquiv F S_mid S_can :=
    r2_galoisClosed_frameEquiv hF2 [(.one, 0)] [⟨.dual, 2, 1⟩] _ _ (by decide)
  refine ⟨by decide, ?_⟩
  rw [seq.validOnFrame_iff_sortedCotranslation hF0 hF2 hβ0 hδ0]
  have hfe := hfe1.trans hfe2
  exact ⟨fun h M hM ↦ hfe.mp (fun N _ ↦ h N) M hM,
    fun h M ↦ hfe.mpr h M (SortedSequent.ofSequent_satisfiesConstraints _ M)⟩

end Section4Examples

end Papers.arxiv_2503_12523
