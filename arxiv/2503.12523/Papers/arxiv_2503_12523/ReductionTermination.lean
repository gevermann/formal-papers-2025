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
# Termination Measure and Variable Support for Sahlqvist Reduction (Section 4.1)

This module formalizes the termination measure `InequalitySystem.measure` on `SoundReductionStep`
(a lexicographic triple `(impCount, weight, stb.length)`), proves `SoundReductionStep.measure_lt`,
and defines computable variable lists `varList` and deterministic fresh variable generation
`freshIdx` for rule `(R6)`.

## Main declarations

- `Papers.arxiv_2503_12523.SortedFormula.impCount`,
  `Papers.arxiv_2503_12523.SortedFormula.weight`,
  `Papers.arxiv_2503_12523.InequalitySystem.measure`,
  `Papers.arxiv_2503_12523.MeasureLT`,
  `Papers.arxiv_2503_12523.measureLT_wf`,
  `Papers.arxiv_2503_12523.SoundReductionStep.measure_lt`:
  strictly decreasing well-founded measure proving termination of sound reduction.
- `Papers.arxiv_2503_12523.SortedFormula.varList`,
  `Papers.arxiv_2503_12523.InequalitySystem.varList`,
  `Papers.arxiv_2503_12523.InequalitySystem.freshIdx`,
  `Papers.arxiv_2503_12523.InequalitySystem.freshIdx_not_mem`:
  computable finite variable supports and fresh variable indices for `(R6)`.

## Source correspondence

- `main.tex`: Section 4.1 (`\label{decidable sahlqvist}`,
  termination of the reduction rules `(R1)`--`(R7)`).

## Formalization Notes

None in the termination proofs of this module (which apply to `SoundReductionStep`; see
`ReductionCalculus.lean` and `ErrataCounterexamples.lean` for `(R5.6a)`, `(R5.9)`, `(R8)`, `(R9)`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section FormulaWeightsAndVars

/-- Number of `impPow` (`↣`) occurrences in a sorted formula. -/
def SortedFormula.impCount : ∀ {s : FrameSort}, SortedFormula s → ℕ
  | _, .var _ _ | _, .top _ | _, .bot _ => 0
  | _, .inter a b | _, .union a b | _, .odot a b | _, .tright a b => a.impCount + b.impCount
  | _, .impPow a b => a.impCount + b.impCount + 1
  | _, .prime a | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a => a.impCount

/-- Structural termination weight of a sorted formula for `SoundReductionStep`. -/
def SortedFormula.weight : ∀ {s : FrameSort}, SortedFormula s → ℕ
  | _, .var _ _ | _, .top _ | _, .bot _ => 1
  | _, .inter a b | _, .union a b => a.weight + b.weight + 3
  | _, .prime a | _, .boxMinus a | _, .boxVert a | _, .bnegPow a => 2 * a.weight + 2
  | _, .diaVert a | _, .diaMinus a | _, .tdown a => 3 * a.weight + 5
  | _, .bboxOne a | _, .bboxDual a => a.weight + 1
  | _, .odot a b | _, .impPow a b | _, .tright a b => a.weight + b.weight + 1

lemma SortedFormula.weight_pos : ∀ {s : FrameSort} (φ : SortedFormula s), 0 < φ.weight
  | _, .var _ _ | _, .top _ | _, .bot _ => by simp [weight]
  | _, .inter a b | _, .union a b => by simp [weight]
  | _, .prime a | _, .boxMinus a | _, .boxVert a | _, .bnegPow a => by simp [weight]
  | _, .diaVert a | _, .diaMinus a | _, .tdown a => by simp [weight]
  | _, .bboxOne a | _, .bboxDual a => by simp [weight]
  | _, .odot a b | _, .impPow a b | _, .tright a b => by simp [weight]

/-- Computable list of variables occurring in a `SortedFormula`. -/
def SortedFormula.varList : ∀ {s : FrameSort}, SortedFormula s → List (FrameSort × ℕ)
  | s, .var _ i => [(s, i)]
  | _, .top _ | _, .bot _ => []
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b =>
    a.varList ++ b.varList
  | _, .prime a | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a => a.varList

lemma SortedFormula.mem_varList_iff {p : FrameSort × ℕ} :
    ∀ {s : FrameSort} (φ : SortedFormula s), p ∈ φ.varList ↔ p ∈ φ.vars
  | s, .var _ i => by simp [varList]
  | _, .top _ | _, .bot _ => by simp [varList]
  | _, .inter a b | _, .union a b | _, .odot a b | _, .impPow a b | _, .tright a b => by
    simp [varList, List.mem_append, Finset.mem_union, mem_varList_iff a, mem_varList_iff b]
  | _, .prime a | _, .diaVert a | _, .bboxOne a | _, .boxMinus a | _, .bnegPow a
  | _, .diaMinus a | _, .bboxDual a | _, .boxVert a | _, .tdown a => mem_varList_iff a

/-- Computable list of variables occurring anywhere in an `InequalitySystem`. -/
def InequalitySystem.varList {s : FrameSort} (S : InequalitySystem s) : List (FrameSort × ℕ) :=
  S.stb ++ S.cvc.flatMap (fun c ↦ [c.lhsVar, c.rhsVar]) ++ S.ant.varList ++ S.cons.varList

private lemma mem_cvc_foldr_vars (p : FrameSort × ℕ) (l : List ChangeVarConstraint) :
    (∃ c ∈ l, p = c.lhsVar ∨ p = c.rhsVar) ↔
      p ∈ l.foldr (fun c acc ↦ c.vars ∪ acc) ∅ := by
  induction l with
  | nil => simp
  | cons d t ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.foldr_cons, Finset.mem_union, ih]
    change (p = d.lhsVar ∨ p = d.rhsVar) ∨ _ ↔ p ∈ ({d.lhsVar, d.rhsVar} : Finset _) ∨ _
    simp only [Finset.mem_insert, Finset.mem_singleton]

lemma InequalitySystem.mem_varList_iff {s : FrameSort} (S : InequalitySystem s)
    (p : FrameSort × ℕ) : p ∈ S.varList ↔ p ∈ S.vars := by
  rw [InequalitySystem.vars_def]
  change p ∈ S.stb ++ S.cvc.flatMap (fun c ↦ [c.lhsVar, c.rhsVar]) ++
    S.ant.varList ++ S.cons.varList ↔ _
  simp only [List.mem_append, List.mem_flatMap, Finset.mem_union, List.mem_toFinset,
    SortedFormula.mem_varList_iff]
  have hcvc : (∃ c ∈ S.cvc, p ∈ [c.lhsVar, c.rhsVar]) ↔
      p ∈ S.cvc.foldr (fun c acc ↦ c.vars ∪ acc) ∅ := by
    refine Iff.trans (exists_congr fun c ↦ and_congr_right fun _ ↦ ?_)
      (mem_cvc_foldr_vars p S.cvc)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hcvc]

/-- Deterministic fresh variable index strictly larger than every index in `S.varList`. -/
def InequalitySystem.freshIdx {s : FrameSort} (S : InequalitySystem s) : ℕ :=
  S.varList.foldr (fun p acc ↦ max p.2 acc) 0 + 1

private lemma mem_le_foldr_max {l : List (FrameSort × ℕ)} {p : FrameSort × ℕ} (hp : p ∈ l) :
    p.2 ≤ l.foldr (fun q acc ↦ max q.2 acc) 0 := by
  induction l with
  | nil => cases hp
  | cons q t ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

lemma InequalitySystem.freshIdx_not_mem {s : FrameSort} (S : InequalitySystem s)
    (t : FrameSort) : (t, S.freshIdx) ∉ S.vars := by
  intro h
  have hmem := (S.mem_varList_iff (t, S.freshIdx)).mpr h
  have hle := mem_le_foldr_max hmem
  dsimp only [InequalitySystem.freshIdx] at hle
  omega

end FormulaWeightsAndVars

section SubstitutionAndRewriteMeasures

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

private lemma substDoublePrimed_impCount_weight (p : FrameSort × ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substDoublePrimed p).impCount = φ.impCount ∧
      (φ.occursOnlyDoublePrimed p = true →
        (φ.substDoublePrimed p).weight ≤ φ.weight ∧
        (p ∈ φ.vars → (φ.substDoublePrimed p).weight < φ.weight))
  | s', .var _ i => by
    refine ⟨rfl, fun h ↦ ⟨le_rfl, fun hp ↦ ?_⟩⟩
    have hne : (s', i) ≠ p := bne_iff_ne.mp (h : ((s', i) != p) = true)
    change p ∈ ({(s', i)} : Finset _) at hp
    rw [Finset.mem_singleton] at hp
    exact absurd hp.symm hne
  | _, .top _ | _, .bot _ => ⟨rfl, fun _ ↦ ⟨le_rfl, fun hp ↦ by simp at hp⟩⟩
  | _, .inter a b => by
    have ⟨hca, hwa⟩ := substDoublePrimed_impCount_weight p a
    have ⟨hcb, hwb⟩ := substDoublePrimed_impCount_weight p b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlyDoublePrimed p && b.occursOnlyDoublePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 3 ≤
        a.weight + b.weight + 3; omega, fun hp ↦ ?_⟩
    change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 3 <
      a.weight + b.weight + 3
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .union a b => by
    have ⟨hca, hwa⟩ := substDoublePrimed_impCount_weight p a
    have ⟨hcb, hwb⟩ := substDoublePrimed_impCount_weight p b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlyDoublePrimed p && b.occursOnlyDoublePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 3 ≤
        a.weight + b.weight + 3; omega, fun hp ↦ ?_⟩
    change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 3 <
      a.weight + b.weight + 3
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .odot a b | _, .tright a b => by
    have ⟨hca, hwa⟩ := substDoublePrimed_impCount_weight p a
    have ⟨hcb, hwb⟩ := substDoublePrimed_impCount_weight p b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlyDoublePrimed p && b.occursOnlyDoublePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 1 ≤
        a.weight + b.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 1 <
      a.weight + b.weight + 1
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .impPow a b => by
    have ⟨hca, hwa⟩ := substDoublePrimed_impCount_weight p a
    have ⟨hcb, hwb⟩ := substDoublePrimed_impCount_weight p b
    refine ⟨congrArg (· + 1) (congrArg₂ (· + ·) hca hcb), fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlyDoublePrimed p && b.occursOnlyDoublePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 1 ≤
        a.weight + b.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substDoublePrimed p).weight + (b.substDoublePrimed p).weight + 1 <
      a.weight + b.weight + 1
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases ha : ∃ j, a₀ = .prime (.var .one j)
    · rcases ha with ⟨j, hj⟩
      have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq
      refine ⟨?_, fun _ ↦ ⟨?_, fun hp ↦ ?_⟩⟩
      · change SortedFormula.impCount (if (.one, j) = p then SortedFormula.var .one j
            else .prime (.prime (.var .one j))) = 0
        split_ifs <;> rfl
      · change SortedFormula.weight (if (.one, j) = p then SortedFormula.var .one j
            else .prime (.prime (.var .one j))) ≤ _
        split_ifs <;> simp [SortedFormula.weight]
      · change p ∈ ({(.one, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        have hp' : (.one, j) = p := hp.symm
        change SortedFormula.weight (if (.one, j) = p then SortedFormula.var .one j
            else .prime (.prime (.var .one j))) < _
        simp [hp', SortedFormula.weight]
    · have hne : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ ha ⟨j, h⟩
      have ⟨hc, hw⟩ := substDoublePrimed_impCount_weight p a₀
      have hs := substDoublePrimed_prime_one_aux p a₀ hne
      have ho := occursOnlyDoublePrimed_prime_one_aux p a₀ hne
      change SortedFormula.impCount ((SortedFormula.prime (s := .one) a₀).substDoublePrimed p) =
        a₀.impCount ∧ _
      rw [hs, ho]
      refine ⟨hc, fun h ↦ ?_⟩
      have ⟨hle, hlt⟩ := hw h
      refine ⟨by change 2 * (a₀.substDoublePrimed p).weight + 2 ≤ 2 * a₀.weight + 2; omega,
        fun hp ↦ ?_⟩
      change 2 * (a₀.substDoublePrimed p).weight + 2 < 2 * a₀.weight + 2
      have := hlt (hp : p ∈ a₀.vars); omega
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases hb : ∃ j, b₀ = .prime (.var .dual j)
    · rcases hb with ⟨j, hj⟩
      have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq
      refine ⟨?_, fun _ ↦ ⟨?_, fun hp ↦ ?_⟩⟩
      · change SortedFormula.impCount (if (.dual, j) = p then SortedFormula.var .dual j
            else .prime (.prime (.var .dual j))) = 0
        split_ifs <;> rfl
      · change SortedFormula.weight (if (.dual, j) = p then SortedFormula.var .dual j
            else .prime (.prime (.var .dual j))) ≤ _
        split_ifs <;> simp [SortedFormula.weight]
      · change p ∈ ({(.dual, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        have hp' : (.dual, j) = p := hp.symm
        change SortedFormula.weight (if (.dual, j) = p then SortedFormula.var .dual j
            else .prime (.prime (.var .dual j))) < _
        simp [hp', SortedFormula.weight]
    · have hne : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ hb ⟨j, h⟩
      have ⟨hc, hw⟩ := substDoublePrimed_impCount_weight p b₀
      have hs := substDoublePrimed_prime_dual_aux p b₀ hne
      have ho := occursOnlyDoublePrimed_prime_dual_aux p b₀ hne
      change SortedFormula.impCount ((SortedFormula.prime (s := .dual) b₀).substDoublePrimed p) =
        b₀.impCount ∧ _
      rw [hs, ho]
      refine ⟨hc, fun h ↦ ?_⟩
      have ⟨hle, hlt⟩ := hw h
      refine ⟨by change 2 * (b₀.substDoublePrimed p).weight + 2 ≤ 2 * b₀.weight + 2; omega,
        fun hp ↦ ?_⟩
      change 2 * (b₀.substDoublePrimed p).weight + 2 < 2 * b₀.weight + 2
      have := hlt (hp : p ∈ b₀.vars); omega
  | _, .diaVert a | _, .diaMinus a | _, .tdown a => by
    have ⟨hc, hw⟩ := substDoublePrimed_impCount_weight p a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change 3 * (a.substDoublePrimed p).weight + 5 ≤ 3 * a.weight + 5; omega,
      fun hp ↦ ?_⟩
    change 3 * (a.substDoublePrimed p).weight + 5 < 3 * a.weight + 5
    have := hlt hp; omega
  | _, .boxMinus a | _, .boxVert a | _, .bnegPow a => by
    have ⟨hc, hw⟩ := substDoublePrimed_impCount_weight p a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change 2 * (a.substDoublePrimed p).weight + 2 ≤ 2 * a.weight + 2; omega,
      fun hp ↦ ?_⟩
    change 2 * (a.substDoublePrimed p).weight + 2 < 2 * a.weight + 2
    have := hlt hp; omega
  | _, .bboxOne a | _, .bboxDual a => by
    have ⟨hc, hw⟩ := substDoublePrimed_impCount_weight p a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change (a.substDoublePrimed p).weight + 1 ≤ a.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substDoublePrimed p).weight + 1 < a.weight + 1
    have := hlt hp; omega

private lemma substSinglePrimed_impCount_weight (p : FrameSort × ℕ) (qIdx : ℕ) :
    ∀ {s : FrameSort} (φ : SortedFormula s),
      (φ.substSinglePrimed p qIdx).impCount = φ.impCount ∧
      (φ.occursOnlySinglePrimed p = true →
        (φ.substSinglePrimed p qIdx).weight ≤ φ.weight ∧
        (p ∈ φ.vars → (φ.substSinglePrimed p qIdx).weight < φ.weight))
  | s', .var _ i => by
    refine ⟨rfl, fun h ↦ ⟨le_rfl, fun hp ↦ ?_⟩⟩
    have hne : (s', i) ≠ p := bne_iff_ne.mp (h : ((s', i) != p) = true)
    change p ∈ ({(s', i)} : Finset _) at hp
    rw [Finset.mem_singleton] at hp
    exact absurd hp.symm hne
  | _, .top _ | _, .bot _ => ⟨rfl, fun _ ↦ ⟨le_rfl, fun hp ↦ by simp at hp⟩⟩
  | _, .inter a b => by
    have ⟨hca, hwa⟩ := substSinglePrimed_impCount_weight p qIdx a
    have ⟨hcb, hwb⟩ := substSinglePrimed_impCount_weight p qIdx b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlySinglePrimed p && b.occursOnlySinglePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substSinglePrimed p qIdx).weight +
        (b.substSinglePrimed p qIdx).weight + 3 ≤ a.weight + b.weight + 3; omega, fun hp ↦ ?_⟩
    change (a.substSinglePrimed p qIdx).weight + (b.substSinglePrimed p qIdx).weight + 3 <
      a.weight + b.weight + 3
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .union a b => by
    have ⟨hca, hwa⟩ := substSinglePrimed_impCount_weight p qIdx a
    have ⟨hcb, hwb⟩ := substSinglePrimed_impCount_weight p qIdx b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlySinglePrimed p && b.occursOnlySinglePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substSinglePrimed p qIdx).weight +
        (b.substSinglePrimed p qIdx).weight + 3 ≤ a.weight + b.weight + 3; omega, fun hp ↦ ?_⟩
    change (a.substSinglePrimed p qIdx).weight + (b.substSinglePrimed p qIdx).weight + 3 <
      a.weight + b.weight + 3
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .odot a b | _, .tright a b => by
    have ⟨hca, hwa⟩ := substSinglePrimed_impCount_weight p qIdx a
    have ⟨hcb, hwb⟩ := substSinglePrimed_impCount_weight p qIdx b
    refine ⟨congrArg₂ (· + ·) hca hcb, fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlySinglePrimed p && b.occursOnlySinglePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substSinglePrimed p qIdx).weight +
        (b.substSinglePrimed p qIdx).weight + 1 ≤ a.weight + b.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substSinglePrimed p qIdx).weight + (b.substSinglePrimed p qIdx).weight + 1 <
      a.weight + b.weight + 1
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | _, .impPow a b => by
    have ⟨hca, hwa⟩ := substSinglePrimed_impCount_weight p qIdx a
    have ⟨hcb, hwb⟩ := substSinglePrimed_impCount_weight p qIdx b
    refine ⟨congrArg (· + 1) (congrArg₂ (· + ·) hca hcb), fun h ↦ ?_⟩
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp
      (h : a.occursOnlySinglePrimed p && b.occursOnlySinglePrimed p = true)
    have ⟨hlea, hlta⟩ := hwa ha; have ⟨hleb, hltb⟩ := hwb hb
    refine ⟨by change (a.substSinglePrimed p qIdx).weight +
        (b.substSinglePrimed p qIdx).weight + 1 ≤ a.weight + b.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substSinglePrimed p qIdx).weight + (b.substSinglePrimed p qIdx).weight + 1 <
      a.weight + b.weight + 1
    change p ∈ a.vars ∪ b.vars at hp; rw [Finset.mem_union] at hp
    rcases hp with hpa | hpb <;> [have := hlta hpa; have := hltb hpb] <;> omega
  | .one, .prime a => by
    let a₀ : SortedFormula .dual := a
    by_cases h₁ : ∃ j, a₀ = .var .dual j
    · rcases h₁ with ⟨j, hj⟩
      have ha_eq : a = .var .dual j := hj; subst ha_eq
      refine ⟨?_, fun _ ↦ ⟨?_, fun hp ↦ ?_⟩⟩
      · change SortedFormula.impCount (if (.dual, j) = p then SortedFormula.var .one qIdx
            else .prime (.var .dual j)) = 0
        split_ifs <;> rfl
      · change SortedFormula.weight (if (.dual, j) = p then SortedFormula.var .one qIdx
            else .prime (.var .dual j)) ≤ _
        split_ifs <;> simp [SortedFormula.weight]
      · change p ∈ ({(.dual, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        have hp' : (.dual, j) = p := hp.symm
        change SortedFormula.weight (if (.dual, j) = p then SortedFormula.var .one qIdx
            else .prime (.var .dual j)) < _
        simp [hp', SortedFormula.weight]
    · by_cases h₂ : ∃ j, a₀ = .prime (.var .one j)
      · rcases h₂ with ⟨j, hj⟩
        have ha_eq : a = .prime (.var .one j) := hj; subst ha_eq
        refine ⟨rfl, fun h ↦ ⟨le_rfl, fun hp ↦ ?_⟩⟩
        have hne : (.one, j) ≠ p := bne_iff_ne.mp (h : ((.one, j) != p) = true)
        change p ∈ ({(.one, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        exact absurd hp.symm hne
      · have hn₁ : ∀ j, a₀ ≠ .var .dual j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, a₀ ≠ .prime (.var .one j) := fun j h ↦ h₂ ⟨j, h⟩
        have ⟨hc, hw⟩ := substSinglePrimed_impCount_weight p qIdx a₀
        have hs := substSinglePrimed_prime_one_aux p qIdx a₀ hn₁ hn₂
        have ho := occursOnlySinglePrimed_prime_one_aux p a₀ hn₁ hn₂
        change SortedFormula.impCount
          ((SortedFormula.prime (s := .one) a₀).substSinglePrimed p qIdx) = a₀.impCount ∧ _
        rw [hs, ho]
        refine ⟨hc, fun h ↦ ?_⟩
        have ⟨hle, hlt⟩ := hw h
        refine ⟨by change 2 * (a₀.substSinglePrimed p qIdx).weight + 2 ≤ 2 * a₀.weight + 2; omega,
          fun hp ↦ ?_⟩
        change 2 * (a₀.substSinglePrimed p qIdx).weight + 2 < 2 * a₀.weight + 2
        have := hlt (hp : p ∈ a₀.vars); omega
  | .dual, .prime b => by
    let b₀ : SortedFormula .one := b
    by_cases h₁ : ∃ j, b₀ = .var .one j
    · rcases h₁ with ⟨j, hj⟩
      have hb_eq : b = .var .one j := hj; subst hb_eq
      refine ⟨?_, fun _ ↦ ⟨?_, fun hp ↦ ?_⟩⟩
      · change SortedFormula.impCount (if (.one, j) = p then SortedFormula.var .dual qIdx
            else .prime (.var .one j)) = 0
        split_ifs <;> rfl
      · change SortedFormula.weight (if (.one, j) = p then SortedFormula.var .dual qIdx
            else .prime (.var .one j)) ≤ _
        split_ifs <;> simp [SortedFormula.weight]
      · change p ∈ ({(.one, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        have hp' : (.one, j) = p := hp.symm
        change SortedFormula.weight (if (.one, j) = p then SortedFormula.var .dual qIdx
            else .prime (.var .one j)) < _
        simp [hp', SortedFormula.weight]
    · by_cases h₂ : ∃ j, b₀ = .prime (.var .dual j)
      · rcases h₂ with ⟨j, hj⟩
        have hb_eq : b = .prime (.var .dual j) := hj; subst hb_eq
        refine ⟨rfl, fun h ↦ ⟨le_rfl, fun hp ↦ ?_⟩⟩
        have hne : (.dual, j) ≠ p := bne_iff_ne.mp (h : ((.dual, j) != p) = true)
        change p ∈ ({(.dual, j)} : Finset _) at hp; rw [Finset.mem_singleton] at hp
        exact absurd hp.symm hne
      · have hn₁ : ∀ j, b₀ ≠ .var .one j := fun j h ↦ h₁ ⟨j, h⟩
        have hn₂ : ∀ j, b₀ ≠ .prime (.var .dual j) := fun j h ↦ h₂ ⟨j, h⟩
        have ⟨hc, hw⟩ := substSinglePrimed_impCount_weight p qIdx b₀
        have hs := substSinglePrimed_prime_dual_aux p qIdx b₀ hn₁ hn₂
        have ho := occursOnlySinglePrimed_prime_dual_aux p b₀ hn₁ hn₂
        change SortedFormula.impCount
          ((SortedFormula.prime (s := .dual) b₀).substSinglePrimed p qIdx) = b₀.impCount ∧ _
        rw [hs, ho]
        refine ⟨hc, fun h ↦ ?_⟩
        have ⟨hle, hlt⟩ := hw h
        refine ⟨by change 2 * (b₀.substSinglePrimed p qIdx).weight + 2 ≤ 2 * b₀.weight + 2; omega,
          fun hp ↦ ?_⟩
        change 2 * (b₀.substSinglePrimed p qIdx).weight + 2 < 2 * b₀.weight + 2
        have := hlt (hp : p ∈ b₀.vars); omega
  | _, .diaVert a | _, .diaMinus a | _, .tdown a => by
    have ⟨hc, hw⟩ := substSinglePrimed_impCount_weight p qIdx a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change 3 * (a.substSinglePrimed p qIdx).weight + 5 ≤ 3 * a.weight + 5; omega,
      fun hp ↦ ?_⟩
    change 3 * (a.substSinglePrimed p qIdx).weight + 5 < 3 * a.weight + 5
    have := hlt hp; omega
  | _, .boxMinus a | _, .boxVert a | _, .bnegPow a => by
    have ⟨hc, hw⟩ := substSinglePrimed_impCount_weight p qIdx a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change 2 * (a.substSinglePrimed p qIdx).weight + 2 ≤ 2 * a.weight + 2; omega,
      fun hp ↦ ?_⟩
    change 2 * (a.substSinglePrimed p qIdx).weight + 2 < 2 * a.weight + 2
    have := hlt hp; omega
  | _, .bboxOne a | _, .bboxDual a => by
    have ⟨hc, hw⟩ := substSinglePrimed_impCount_weight p qIdx a
    refine ⟨hc, fun h ↦ ?_⟩
    have ⟨hle, hlt⟩ := hw h
    refine ⟨by change (a.substSinglePrimed p qIdx).weight + 1 ≤ a.weight + 1; omega, fun hp ↦ ?_⟩
    change (a.substSinglePrimed p qIdx).weight + 1 < a.weight + 1
    have := hlt hp; omega

private lemma mem_ite_singleton {α : Type*} {b : Bool} {x y : α}
    (h : x ∈ (if b = true then [y] else [])) : b = true ∧ x = y := by
  split_ifs at h with hb
  · exact ⟨hb, List.mem_singleton.mp h⟩
  · cases h

private lemma impCount_closure :
    ∀ {s : FrameSort} (φ : SortedFormula s), φ.closure.impCount = φ.impCount
  | .one, _ | .dual, _ => rfl

private lemma weight_closure :
    ∀ {s : FrameSort} (φ : SortedFormula s), φ.closure.weight = 4 * φ.weight + 6
  | .one, φ | .dual, φ => by
    change 2 * (2 * φ.weight + 2) + 2 = 4 * φ.weight + 6; omega

private lemma unwrapDoublePrime_measure :
    ∀ {s : FrameSort} {η η₀ : SortedFormula s},
      η.unwrapDoublePrime = some η₀ → η₀.closure = η ∧ η₀.impCount = η.impCount
  | .one, .prime (.prime α), _, h => by
    obtain rfl := Option.some.inj h.symm; exact ⟨rfl, rfl⟩
  | .dual, .prime (.prime β), _, h => by
    obtain rfl := Option.some.inj h.symm; exact ⟨rfl, rfl⟩

private lemma rewriteDoublePrimeInter_measure {s : FrameSort} {η ζ φ' : SortedFormula s}
    (h : φ' ∈ SortedFormula.rewriteDoublePrimeInter false η ζ) :
    φ'.impCount = (SortedFormula.inter η ζ).closure.impCount ∧
    φ'.weight < (SortedFormula.inter η ζ).closure.weight := by
  have hd : φ' ∈ match η.unwrapDoublePrime, ζ.unwrapDoublePrime with
      | some η₀, some ζ₀ => [SortedFormula.inter η₀.closure ζ₀.closure]
      | _, _ => [] := h
  cases hη : η.unwrapDoublePrime with
  | none => rw [hη] at hd; cases hd
  | some η₀ =>
    cases hζ : ζ.unwrapDoublePrime with
    | none => rw [hη, hζ] at hd; cases hd
    | some ζ₀ =>
      rw [hη, hζ] at hd
      obtain rfl := List.mem_singleton.mp hd
      obtain ⟨hηc, _⟩ := unwrapDoublePrime_measure hη
      obtain ⟨hζc, _⟩ := unwrapDoublePrime_measure hζ
      refine ⟨?_, ?_⟩
      · change η₀.closure.impCount + ζ₀.closure.impCount =
          (SortedFormula.inter η ζ).closure.impCount
        rw [hηc, hζc, impCount_closure]; rfl
      · change η₀.closure.weight + ζ₀.closure.weight + 3 <
          (SortedFormula.inter η ζ).closure.weight
        rw [hηc, hζc, weight_closure]
        change η.weight + ζ.weight + 3 < 4 * (η.weight + ζ.weight + 3) + 6
        omega

private lemma headRewrites_measure_prime_prime_one (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .one) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) (.prime c)).headRewrites constrained false) :
    φ'.impCount < (SortedFormula.prime (s := .one) (.prime c)).impCount ∨
    (φ'.impCount = (SortedFormula.prime (s := .one) (.prime c)).impCount ∧
      φ'.weight < (SortedFormula.prime (s := .one) (.prime c)).weight) := by
  cases c with
  | boxMinus d =>
    cases d with
    | var _ =>
      obtain ⟨_, rfl⟩ := mem_ite_singleton h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | prime d =>
    cases d with
    | var _ =>
      obtain rfl := List.mem_singleton.mp h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | inter η ζ =>
    have ⟨hc, hw⟩ := rewriteDoublePrimeInter_measure (s := .one) (η := η) (ζ := ζ) h
    exact .inr ⟨hc, hw⟩
  | _ => cases h

private lemma headRewrites_measure_prime_prime_dual (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .dual) {φ' : SortedFormula .dual}
    (h : φ' ∈ (SortedFormula.prime (s := .dual) (.prime c)).headRewrites constrained false) :
    φ'.impCount < (SortedFormula.prime (s := .dual) (.prime c)).impCount ∨
    (φ'.impCount = (SortedFormula.prime (s := .dual) (.prime c)).impCount ∧
      φ'.weight < (SortedFormula.prime (s := .dual) (.prime c)).weight) := by
  cases c with
  | boxVert d =>
    cases d with
    | var _ =>
      obtain ⟨_, rfl⟩ := mem_ite_singleton h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | prime d =>
    cases d with
    | var _ =>
      obtain rfl := List.mem_singleton.mp h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | inter η ζ =>
    have ⟨hc, hw⟩ := rewriteDoublePrimeInter_measure (s := .dual) (η := η) (ζ := ζ) h
    exact .inr ⟨hc, hw⟩
  | _ => cases h

private lemma headRewrites_measure_prime_tdown (constrained : FrameSort × ℕ → Bool)
    (c : SortedFormula .one) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) (.tdown c)).headRewrites constrained false) :
    φ'.impCount < (SortedFormula.prime (s := .one) (.tdown c)).impCount ∨
    (φ'.impCount = (SortedFormula.prime (s := .one) (.tdown c)).impCount ∧
      φ'.weight < (SortedFormula.prime (s := .one) (.tdown c)).weight) := by
  cases c with
  | prime d =>
    cases d with
    | prime α =>
      obtain rfl := List.mem_singleton.mp h
      refine .inr ⟨rfl, ?_⟩
      change 2 * (2 * α.weight + 2) + 2 <
        2 * (3 * (2 * (2 * α.weight + 2) + 2) + 5) + 2
      omega
    | _ => cases h
  | var _ =>
    obtain ⟨_, rfl⟩ := mem_ite_singleton h
    exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
  | _ => cases h

private lemma headRewrites_measure_prime_one (constrained : FrameSort × ℕ → Bool)
    (a : SortedFormula .dual) {φ' : SortedFormula .one}
    (h : φ' ∈ (SortedFormula.prime (s := .one) a).headRewrites constrained false) :
    φ'.impCount < (SortedFormula.prime (s := .one) a).impCount ∨
    (φ'.impCount = (SortedFormula.prime (s := .one) a).impCount ∧
      φ'.weight < (SortedFormula.prime (s := .one) a).weight) := by
  cases a with
  | diaMinus c =>
    cases c with
    | prime α =>
      obtain rfl := List.mem_singleton.mp h
      refine .inr ⟨impCount_closure α, ?_⟩
      change 2 * α.closure.weight + 2 < 2 * (3 * (2 * α.weight + 2) + 5) + 2
      rw [weight_closure]; omega
    | var _ =>
      obtain ⟨_, rfl⟩ := mem_ite_singleton h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | prime c => exact headRewrites_measure_prime_prime_one constrained c h
  | union η ζ =>
    obtain rfl := List.mem_singleton.mp h
    exact .inr ⟨rfl, by simp only [SortedFormula.weight]; omega⟩
  | tdown c => exact headRewrites_measure_prime_tdown constrained c h
  | _ => cases h

private lemma headRewrites_measure_prime_dual (constrained : FrameSort × ℕ → Bool)
    (b : SortedFormula .one) {φ' : SortedFormula .dual}
    (h : φ' ∈ (SortedFormula.prime (s := .dual) b).headRewrites constrained false) :
    φ'.impCount < (SortedFormula.prime (s := .dual) b).impCount ∨
    (φ'.impCount = (SortedFormula.prime (s := .dual) b).impCount ∧
      φ'.weight < (SortedFormula.prime (s := .dual) b).weight) := by
  cases b with
  | diaVert c =>
    cases c with
    | prime β =>
      obtain rfl := List.mem_singleton.mp h
      refine .inr ⟨impCount_closure β, ?_⟩
      change 2 * β.closure.weight + 2 < 2 * (3 * (2 * β.weight + 2) + 5) + 2
      rw [weight_closure]; omega
    | var _ =>
      obtain ⟨_, rfl⟩ := mem_ite_singleton h
      exact .inr ⟨rfl, by simp [SortedFormula.weight]⟩
    | _ => cases h
  | prime c => exact headRewrites_measure_prime_prime_dual constrained c h
  | union η ζ =>
    obtain rfl := List.mem_singleton.mp h
    exact .inr ⟨rfl, by simp only [SortedFormula.weight]; omega⟩
  | _ => cases h

private lemma headRewrites_measure (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.headRewrites constrained false →
        φ'.impCount < φ.impCount ∨ (φ'.impCount = φ.impCount ∧ φ'.weight < φ.weight)
  | .one, φ, _, h => by
    cases φ with
    | prime a => exact headRewrites_measure_prime_one constrained a h
    | boxMinus a =>
      cases a with
      | inter _ _ =>
        obtain rfl := List.mem_singleton.mp h
        exact .inr ⟨rfl, by simp only [SortedFormula.weight]; omega⟩
      | _ => cases h
    | impPow a b =>
      cases a with
      | var _ =>
        cases b with
        | var _ =>
          obtain ⟨_, rfl⟩ := mem_ite_singleton h
          exact .inl (by simp [SortedFormula.impCount])
        | impPow c d =>
          cases c with
          | var _ => cases d with | var _ => cases h | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | .dual, φ, _, h => by
    cases φ with
    | prime b => exact headRewrites_measure_prime_dual constrained b h
    | boxVert a =>
      cases a with
      | inter _ _ =>
        obtain rfl := List.mem_singleton.mp h
        exact .inr ⟨rfl, by simp only [SortedFormula.weight]; omega⟩
      | _ => cases h
    | _ => cases h

private lemma subRewrites_measure (constrained : FrameSort × ℕ → Bool) :
    ∀ {s : FrameSort} {φ φ' : SortedFormula s},
      φ' ∈ φ.subRewrites constrained false →
        φ'.impCount < φ.impCount ∨ (φ'.impCount = φ.impCount ∧ φ'.weight < φ.weight)
  | _, .var _ _, _, h | _, .top _, _, h | _, .bot _, _, h =>
    headRewrites_measure constrained h
  | _, .inter a b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_append.mp hsub with hl | hr
      · rcases List.mem_map.mp hl with ⟨a', ha', rfl⟩
        rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
        · left; change a'.impCount + b.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a'.impCount + b.impCount = a.impCount + b.impCount; omega,
            by change a'.weight + b.weight + 3 < a.weight + b.weight + 3; omega⟩
      · rcases List.mem_map.mp hr with ⟨b', hb', rfl⟩
        rcases subRewrites_measure constrained hb' with hc | ⟨hc, hw⟩
        · left; change a.impCount + b'.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a.impCount + b'.impCount = a.impCount + b.impCount; omega,
            by change a.weight + b'.weight + 3 < a.weight + b.weight + 3; omega⟩
  | _, .union a b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_append.mp hsub with hl | hr
      · rcases List.mem_map.mp hl with ⟨a', ha', rfl⟩
        rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
        · left; change a'.impCount + b.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a'.impCount + b.impCount = a.impCount + b.impCount; omega,
            by change a'.weight + b.weight + 3 < a.weight + b.weight + 3; omega⟩
      · rcases List.mem_map.mp hr with ⟨b', hb', rfl⟩
        rcases subRewrites_measure constrained hb' with hc | ⟨hc, hw⟩
        · left; change a.impCount + b'.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a.impCount + b'.impCount = a.impCount + b.impCount; omega,
            by change a.weight + b'.weight + 3 < a.weight + b.weight + 3; omega⟩
  | _, .odot a b, _, h | _, .tright a b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_append.mp hsub with hl | hr
      · rcases List.mem_map.mp hl with ⟨a', ha', rfl⟩
        rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
        · left; change a'.impCount + b.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a'.impCount + b.impCount = a.impCount + b.impCount; omega,
            by change a'.weight + b.weight + 1 < a.weight + b.weight + 1; omega⟩
      · rcases List.mem_map.mp hr with ⟨b', hb', rfl⟩
        rcases subRewrites_measure constrained hb' with hc | ⟨hc, hw⟩
        · left; change a.impCount + b'.impCount < a.impCount + b.impCount; omega
        · right; refine ⟨by change a.impCount + b'.impCount = a.impCount + b.impCount; omega,
            by change a.weight + b'.weight + 1 < a.weight + b.weight + 1; omega⟩
  | _, .impPow a b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_append.mp hsub with hl | hr
      · rcases List.mem_map.mp hl with ⟨a', ha', rfl⟩
        rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
        · left; change a'.impCount + b.impCount + 1 < a.impCount + b.impCount + 1; omega
        · right
          refine ⟨by change a'.impCount + b.impCount + 1 = a.impCount + b.impCount + 1; omega,
            by change a'.weight + b.weight + 1 < a.weight + b.weight + 1; omega⟩
      · rcases List.mem_map.mp hr with ⟨b', hb', rfl⟩
        rcases subRewrites_measure constrained hb' with hc | ⟨hc, hw⟩
        · left; change a.impCount + b'.impCount + 1 < a.impCount + b.impCount + 1; omega
        · right
          refine ⟨by change a.impCount + b'.impCount + 1 = a.impCount + b.impCount + 1; omega,
            by change a.weight + b'.weight + 1 < a.weight + b.weight + 1; omega⟩
  | .one, .prime a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
      · exact .inl hc
      · right; refine ⟨hc, by change 2 * a'.weight + 2 < 2 * a.weight + 2; omega⟩
  | .dual, .prime b, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_map.mp hsub with ⟨b', hb', rfl⟩
      rcases subRewrites_measure constrained hb' with hc | ⟨hc, hw⟩
      · exact .inl hc
      · right; refine ⟨hc, by change 2 * b'.weight + 2 < 2 * b.weight + 2; omega⟩
  | _, .boxMinus a, _, h | _, .boxVert a, _, h | _, .bnegPow a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
      · exact .inl hc
      · right; refine ⟨hc, by change 2 * a'.weight + 2 < 2 * a.weight + 2; omega⟩
  | _, .diaVert a, _, h | _, .diaMinus a, _, h | _, .tdown a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
      · exact .inl hc
      · right; refine ⟨hc, by change 3 * a'.weight + 5 < 3 * a.weight + 5; omega⟩
  | _, .bboxOne a, _, h | _, .bboxDual a, _, h => by
    rcases List.mem_append.mp h with htop | hsub
    · exact headRewrites_measure constrained htop
    · rcases List.mem_map.mp hsub with ⟨a', ha', rfl⟩
      rcases subRewrites_measure constrained ha' with hc | ⟨hc, hw⟩
      · exact .inl hc
      · right; refine ⟨hc, by change a'.weight + 1 < a.weight + 1; omega⟩

/-- Lexicographic termination measure `(impCount, weight, stb.length)` on `InequalitySystem s`. -/
def InequalitySystem.measure {s : FrameSort} (S : InequalitySystem s) : ℕ × ℕ × ℕ :=
  (S.ant.impCount + S.cons.impCount, S.ant.weight + S.cons.weight, S.stb.length)

/-- Strict lexicographic ordering on `ℕ × ℕ × ℕ` for termination of `SoundReductionStep`. -/
abbrev MeasureLT : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

lemma measureLT_wf : WellFounded MeasureLT :=
  WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

private lemma measureLT_of_le {a b : ℕ × ℕ × ℕ}
    (h : a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))) :
    MeasureLT a b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  rcases h with h1 | ⟨rfl, h2 | ⟨rfl, h3⟩⟩
  · exact .left _ _ h1
  · exact .right _ (.left _ _ h2)
  · exact .right _ (.right _ h3)

/-- Every `SoundReductionStep` strictly decreases `InequalitySystem.measure`. -/
theorem SoundReductionStep.measure_lt {s : FrameSort} {S₁ S₂ : InequalitySystem s}
    (hstep : SoundReductionStep S₁ S₂) : MeasureLT S₂.measure S₁.measure := by
  refine measureLT_of_le ?_
  cases hstep with
  | r1 stb₁ stb₂ p _ ant cons _ =>
    right; refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    dsimp only [InequalitySystem.measure]; simp
  | r2 _ _ ζ cons _ =>
    right; dsimp only [InequalitySystem.measure]
    refine ⟨by rw [impCount_closure], .inl ?_⟩
    rw [weight_closure]; have := ζ.weight_pos; omega
  | r4 _ _ ant cons p hoccurs hdp =>
    have ⟨hc₁, hw₁⟩ := substDoublePrimed_impCount_weight p ant
    have ⟨hc₂, hw₂⟩ := substDoublePrimed_impCount_weight p cons
    have ⟨hle₁, hlt₁⟩ := hw₁ hdp.1
    have ⟨hle₂, hlt₂⟩ := hw₂ hdp.2
    right; dsimp only [InequalitySystem.measure]
    refine ⟨by omega, .inl ?_⟩
    rcases hoccurs with ha | hc
    · have := hlt₁ ha; omega
    · have := hlt₂ hc; omega
  | r5_ant _ _ ant ant' cons hrew =>
    dsimp only [InequalitySystem.measure]
    rcases subRewrites_measure _ hrew with hc | ⟨hc, hw⟩
    · left; omega
    · right; exact ⟨by omega, .inl (by omega)⟩
  | r5_cons _ _ ant cons cons' hrew =>
    dsimp only [InequalitySystem.measure]
    rcases subRewrites_measure _ hrew with hc | ⟨hc, hw⟩
    · left; omega
    · right; exact ⟨by omega, .inl (by omega)⟩
  | r6 _ _ ant cons p qIdx hoccurs hsp _ =>
    have ⟨hc₁, hw₁⟩ := substSinglePrimed_impCount_weight p qIdx ant
    have ⟨hc₂, hw₂⟩ := substSinglePrimed_impCount_weight p qIdx cons
    have ⟨hle₁, hlt₁⟩ := hw₁ hsp.1
    have ⟨hle₂, hlt₂⟩ := hw₂ hsp.2
    right; dsimp only [InequalitySystem.measure]
    refine ⟨by omega, .inl ?_⟩
    rcases hoccurs with ha | hc
    · have := hlt₁ ha; omega
    · have := hlt₂ hc; omega
  | r7_imp _ _ α η ζ =>
    left; dsimp only [InequalitySystem.measure]
    change (η.impCount + α.impCount) + ζ.impCount < α.impCount + (η.impCount + ζ.impCount + 1)
    omega
  | r7_diaVert _ _ α η =>
    right; refine ⟨rfl, .inl ?_⟩
    dsimp only [InequalitySystem.measure]
    change α.closure.weight + (η.weight + 1) < (3 * α.closure.weight + 5) + η.weight
    have := α.closure.weight_pos; omega
  | r7_diaMinus _ _ β δ =>
    right; refine ⟨rfl, .inl ?_⟩
    dsimp only [InequalitySystem.measure]
    change β.closure.weight + (δ.weight + 1) < (3 * β.closure.weight + 5) + δ.weight
    have := β.closure.weight_pos; omega

end SubstitutionAndRewriteMeasures

end Papers.arxiv_2503_12523
