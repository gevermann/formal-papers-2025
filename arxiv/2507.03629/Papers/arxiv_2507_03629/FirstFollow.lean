module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sérgio Queiroz de Medeiros, Fabio
   Mascarenhas, "Towards Automatic Error Recovery in Parsing Expression", arXiv:2507.03629,
   https://arxiv.org/abs/2507.03629, DOI: https://doi.org/10.1145/3264637.3264638. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03629.Defs
public import Mathlib.Order.FixedPoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Common

/-!
# FIRST, FOLLOW, and `calck` Sets for Parsing Expression Grammars

This module formalizes the PEG `FIRST` and `FOLLOW` sets (`main.tex:416-420, 485-488`) and
the auxiliary function `calck` from Algorithm 1 (`alg:annotate`, `main.tex:534-540`) of
*Towards Automatic Error Recovery in Parsing Expression Grammars* (`arXiv:2507.03629`).

## Main definitions

* `Lookahead`: lookahead symbols (`ε`, end-of-input `$`, and terminals `a ∈ T`).
* `headLookahead`: leading lookahead symbol of an input string.
* `firstExpr`, `firstNT`, `first`: least fixed-point `FIRST` sets for arbitrary PEGs via
  `OrderHom.lfp`.
* `calck`: Algorithm 1's `calck(p, flw)` lookahead combination (`main.tex:534-540`).
* `followExpr`, `followNT`: least fixed-point `FOLLOW` sets for arbitrary PEGs via `OrderHom.lfp`.
* `firstNTList`, `calckList`, `followNTList`: kernel-computable list-set fixed-point
  counterparts for finite grammars.

## Main results

* `calck_seq`: associativity `calck G (p₁ p₂) flw = calck G p₁ (calck G p₂ flw)`.
* `eval_ok_same_imp_eps_mem_first`, `eval_ok_strict_suffix_imp_term_mem_first`,
  `eval_ok_consumes_of_eps_notMem_first`: unconditional soundness of `FIRST` with respect to
  PEG operational semantics.
* `eval_ok_headLookahead_mem_calck`: soundness of `calck(p, flw)` on successful derivations.
* `setOf_firstNTList_eq_firstNT`, `setOf_followNTList_eq_followNT`: exact agreement between
  the computable finite fixed-point functions and the `OrderHom.lfp` specifications.
-/

public section

namespace Papers.arxiv_2507_03629

universe u v w

/-- Lookahead symbols used by `FIRST`, `FOLLOW`, and `calck`: empty string `ε`, end-of-input
sentinel `$`, and terminals `a ∈ T`. -/
inductive Lookahead (T : Type v) : Type v where
  /-- Empty string marker `ε` (used in `FIRST`). -/
  | eps : Lookahead T
  /-- End-of-input sentinel `$` (used in `FOLLOW`). -/
  | eof : Lookahead T
  /-- Concrete terminal `a ∈ T`. -/
  | term (a : T) : Lookahead T
  deriving Repr

/-- Structural decidable equality on `Lookahead T` enabling kernel reduction across modules. -/
instance instDecidableEqLookahead {T : Type v} [DecidableEq T] :
    DecidableEq (Lookahead T)
  | .eps, .eps => isTrue rfl
  | .eof, .eof => isTrue rfl
  | .term a, .term b =>
      match decEq a b with
      | isTrue h => isTrue (congrArg Lookahead.term h)
      | isFalse h => isFalse (fun heq ↦ h (Lookahead.term.inj heq))
  | .eps, .eof => isFalse (fun h ↦ nomatch h)
  | .eps, .term _ => isFalse (fun h ↦ nomatch h)
  | .eof, .eps => isFalse (fun h ↦ nomatch h)
  | .eof, .term _ => isFalse (fun h ↦ nomatch h)
  | .term _, .eps => isFalse (fun h ↦ nomatch h)
  | .term _, .eof => isFalse (fun h ↦ nomatch h)

/-- Leading lookahead symbol of an input list: `eof` on `[]` and `term a` on `a :: rest`. -/
@[expose] def headLookahead {T : Type v} : List T → Lookahead T
  | [] => .eof
  | a :: _ => .term a

/-- `headLookahead` of the empty input is `Lookahead.eof`. -/
@[simp] theorem headLookahead_nil {T : Type v} : headLookahead ([] : List T) = .eof := rfl

/-- `headLookahead` of a non-empty input is its leading terminal. -/
@[simp] theorem headLookahead_cons {T : Type v} (a : T) (s : List T) :
    headLookahead (a :: s) = .term a := rfl

/-! ### Set-level `FIRST` via `OrderHom.lfp` -/

/-- One-step `FIRST` evaluation of a parsing expression given a non-terminal table `F`. -/
def firstExpr {V : Type u} {T : Type v} {L : Type w}
    (F : V → Set (Lookahead T)) : ParsingExpr V T L → Set (Lookahead T)
  | .eps => {.eps}
  | .term a => {.term a}
  | .nonTerm A => F A
  | .seq p₁ p₂ =>
      (firstExpr F p₁ \ {.eps}) ∪ {x | .eps ∈ firstExpr F p₁ ∧ x ∈ firstExpr F p₂}
  | .choice p₁ p₂ => firstExpr F p₁ ∪ firstExpr F p₂
  | .star p₁ => firstExpr F p₁ ∪ {.eps}
  | .notPred _ => {.eps}
  | .throw _ => ∅

/-- `firstExpr` is monotone in the non-terminal `FIRST` table. -/
theorem firstExpr_mono {V : Type u} {T : Type v} {L : Type w}
    {F₁ F₂ : V → Set (Lookahead T)} (hF : F₁ ≤ F₂) (p : ParsingExpr V T L) :
    firstExpr F₁ p ⊆ firstExpr F₂ p := by
  induction p with
  | eps | term _ | notPred _ | throw _ => exact Set.Subset.rfl
  | nonTerm A => exact hF A
  | seq p₁ p₂ ih₁ ih₂ =>
    refine Set.union_subset_union (Set.sdiff_subset_sdiff_left ih₁) ?_
    rintro x ⟨h₁, h₂⟩
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | choice _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | star _ ih => exact Set.union_subset_union ih Set.Subset.rfl

/-- Monotone operator whose least fixed point defines `FIRST(A)` for all non-terminals `A`. -/
noncomputable def firstStep {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : (V → Set (Lookahead T)) →o (V → Set (Lookahead T)) where
  toFun F A := firstExpr F (G.rules A)
  monotone' _ _ hF A := firstExpr_mono hF (G.rules A)

/-- Least fixed-point `FIRST` table for all non-terminals of `G` (`main.tex:416-420`). -/
noncomputable def firstNT {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : V → Set (Lookahead T) :=
  (firstStep G).lfp

/-- `FIRST(p)` for a parsing expression `p` with respect to grammar `G`. -/
noncomputable def first {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) : Set (Lookahead T) :=
  firstExpr (firstNT G) p

/-- Fixed-point equation `FIRST(A) = FIRST(P(A))`. -/
theorem first_nonTerm {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (A : V) :
    first G (.nonTerm A) = first G (G.rules A) := by
  have hfix : firstStep G (firstNT G) = firstNT G := (firstStep G).map_lfp
  exact (congrFun hfix A).symm

/-- `first` on `eps`. -/
@[simp] theorem first_eps {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    first G .eps = {.eps} := by rfl

/-- `first` on `term a`. -/
@[simp] theorem first_term {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (a : T) :
    first G (.term a) = {.term a} := by rfl

/-- `first` on `choice p₁ p₂`. -/
@[simp] theorem first_choice {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) :
    first G (.choice p₁ p₂) = first G p₁ ∪ first G p₂ := by rfl

/-- `first` on `star p₁`. -/
@[simp] theorem first_star {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ : ParsingExpr V T L) :
    first G (.star p₁) = first G p₁ ∪ {.eps} := by rfl

/-- `first` on `notPred p₁`. -/
@[simp] theorem first_notPred {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ : ParsingExpr V T L) :
    first G (.notPred p₁) = {.eps} := by rfl

/-- `first` on `throw l`. -/
@[simp] theorem first_throw {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (l : L) :
    first G (.throw l) = ∅ := by rfl

/-- Membership of `ε` in `FIRST(p₁ p₂)` characterizes nullability of both components. -/
theorem eps_mem_first_seq_iff {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) :
    Lookahead.eps ∈ first G (.seq p₁ p₂) ↔
      Lookahead.eps ∈ first G p₁ ∧ Lookahead.eps ∈ first G p₂ := by
  simp [first, firstExpr]

/-- Non-empty terminals in `FIRST(p₁)` always belong to `FIRST(p₁ p₂)`. -/
theorem term_mem_first_seq_of_left {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) {p₁ p₂ : ParsingExpr V T L} {a : T}
    (ha : Lookahead.term a ∈ first G p₁) :
    Lookahead.term a ∈ first G (.seq p₁ p₂) :=
  Or.inl ⟨ha, by simp⟩

/-- When `ε ∈ FIRST(p₁)`, every element of `FIRST(p₂)` belongs to `FIRST(p₁ p₂)`. -/
theorem first_right_subset_first_seq {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) {p₁ p₂ : ParsingExpr V T L} (h₁ : Lookahead.eps ∈ first G p₁) :
    first G p₂ ⊆ first G (.seq p₁ p₂) :=
  fun _ hx ↦ Or.inr ⟨h₁, hx⟩

private theorem eof_notMem_firstExpr {V : Type u} {T : Type v} {L : Type w}
    {F : V → Set (Lookahead T)} (hF : ∀ A, Lookahead.eof ∉ F A) (p : ParsingExpr V T L) :
    Lookahead.eof ∉ firstExpr F p := by
  induction p with
  | eps | term _ | notPred _ | throw _ => simp [firstExpr]
  | nonTerm A => exact hF A
  | seq p₁ p₂ ih₁ ih₂ =>
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact ih₁ h
    · exact ih₂ h
  | choice _ _ ih₁ ih₂ =>
    rintro (h | h)
    · exact ih₁ h
    · exact ih₂ h
  | star _ ih =>
    rintro (h | h)
    · exact ih h
    · cases h

/-- End-of-input `$` never belongs to `FIRST(p)`. -/
theorem eof_notMem_first {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) :
    Lookahead.eof ∉ first G p := by
  have hNT : ∀ A, Lookahead.eof ∉ firstNT G A := by
    let noEof : V → Set (Lookahead T) := fun _ ↦ {x | x ≠ .eof}
    have hpre : firstStep G noEof ≤ noEof := by
      intro A x hx
      have hne : Lookahead.eof ∉ firstExpr noEof (G.rules A) :=
        eof_notMem_firstExpr (F := noEof) (fun _ h ↦ h rfl) (G.rules A)
      rintro rfl
      exact hne hx
    have hle : firstNT G ≤ noEof := (firstStep G).lfp_le hpre
    intro A h
    exact hle A h rfl
  exact eof_notMem_firstExpr hNT p

/-! ### `calck` and Set-level `FOLLOW` via `OrderHom.lfp` -/

/-- Auxiliary function `calck(p, flw)` from Algorithm 1 (`main.tex:534-540`):
if `ε ∈ FIRST(p)` then `(FIRST(p) \ {ε}) ∪ flw`, else `FIRST(p)`. -/
noncomputable def calck {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    Set (Lookahead T) :=
  (first G p \ {.eps}) ∪ {x | .eps ∈ first G p ∧ x ∈ flw}

/-- `calck` is monotone in its follow-set argument `flw`. -/
theorem calck_mono {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L)
    {flw₁ flw₂ : Set (Lookahead T)} (h : flw₁ ⊆ flw₂) :
    calck G p flw₁ ⊆ calck G p flw₂ := by
  refine Set.union_subset_union Set.Subset.rfl ?_
  rintro x ⟨h₁, h₂⟩
  exact ⟨h₁, h h₂⟩

/-- Associativity of `calck` over concatenation:
`calck(p₁ p₂, flw) = calck(p₁, calck(p₂, flw))`. -/
theorem calck_seq {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    calck G (.seq p₁ p₂) flw = calck G p₁ (calck G p₂ flw) := by
  ext x
  simp only [calck, first, firstExpr, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  tauto

/-- If `ε ∉ flw`, then `ε ∉ calck G p flw`. -/
theorem eps_notMem_calck {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) {flw : Set (Lookahead T)}
    (hflw : Lookahead.eps ∉ flw) :
    Lookahead.eps ∉ calck G p flw := by
  rintro (⟨_, hne⟩ | ⟨_, hmem⟩)
  · exact hne rfl
  · exact hflw hmem

/-- Collect `FOLLOW` constraints induced by expression `p` in context `flw`. -/
noncomputable def followExpr {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) :
    ParsingExpr V T L → Set (Lookahead T) → (V → Set (Lookahead T))
  | .eps, _ => ⊥
  | .term _, _ => ⊥
  | .throw _, _ => ⊥
  | .notPred _, _ => ⊥
  | .nonTerm A, flw => fun X ↦ {x | X = A ∧ x ∈ flw}
  | .seq p₁ p₂, flw => followExpr G p₁ (calck G p₂ flw) ⊔ followExpr G p₂ flw
  | .choice p₁ p₂, flw => followExpr G p₁ flw ⊔ followExpr G p₂ flw
  | .star p₁, flw => followExpr G p₁ (calck G (.star p₁) flw)

/-- `followExpr` is monotone in its context follow set `flw`. -/
theorem followExpr_mono {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L)
    {flw₁ flw₂ : Set (Lookahead T)} (h : flw₁ ⊆ flw₂) :
    followExpr G p flw₁ ≤ followExpr G p flw₂ := by
  induction p generalizing flw₁ flw₂ with
  | eps | term _ | throw _ | notPred _ => exact le_rfl
  | nonTerm A =>
    intro X x ⟨hX, hx⟩
    exact ⟨hX, h hx⟩
  | seq p₁ p₂ ih₁ ih₂ =>
    exact sup_le_sup (ih₁ (calck_mono G p₂ h)) (ih₂ h)
  | choice p₁ p₂ ih₁ ih₂ =>
    exact sup_le_sup (ih₁ h) (ih₂ h)
  | star p₁ ih =>
    exact ih (calck_mono G (.star p₁) h)

/-- Monotone operator whose least fixed point defines `FOLLOW(A)` for all non-terminals `A`. -/
noncomputable def followStep {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : (V → Set (Lookahead T)) →o (V → Set (Lookahead T)) where
  toFun FLW := followExpr G G.start {.eof} ⊔ ⨆ B : V, followExpr G (G.rules B) (FLW B)
  monotone' _ _ hFLW :=
    sup_le_sup_left (iSup_mono fun B ↦ followExpr_mono G (G.rules B) (hFLW B)) _

/-- Least fixed-point `FOLLOW` table for all non-terminals of `G` (`main.tex:416-420`). -/
noncomputable def followNT {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : V → Set (Lookahead T) :=
  (followStep G).lfp

/-- The start expression's follow constraints are contained in `followNT G`. -/
theorem followExpr_start_le_followNT {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) :
    followExpr G G.start {.eof} ≤ followNT G := by
  calc followExpr G G.start {.eof}
      ≤ followStep G (followNT G) := le_sup_left
    _ = followNT G := (followStep G).map_lfp

/-- Every production rule's follow constraints are contained in `followNT G`. -/
theorem followExpr_rules_le_followNT {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (B : V) :
    followExpr G (G.rules B) (followNT G B) ≤ followNT G := by
  calc followExpr G (G.rules B) (followNT G B)
      ≤ ⨆ C : V, followExpr G (G.rules C) (followNT G C) :=
        le_iSup (fun C ↦ followExpr G (G.rules C) (followNT G C)) B
    _ ≤ followStep G (followNT G) := le_sup_right
    _ = followNT G := (followStep G).map_lfp

/-- Follow constraint at a non-terminal reference includes its context follow set. -/
theorem followExpr_nonTerm_self {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (A : V) (flw : Set (Lookahead T)) :
    flw ⊆ followExpr G (.nonTerm A) flw A :=
  fun _ hx ↦ ⟨rfl, hx⟩

/-- Follow constraint of `p₁ p₂` dominates the follow constraint of `p₁` in context
`calck G p₂ flw`. -/
theorem followExpr_seq_left {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    followExpr G p₁ (calck G p₂ flw) ≤ followExpr G (.seq p₁ p₂) flw :=
  le_sup_left

/-- Follow constraint of `p₁ p₂` dominates the follow constraint of `p₂`. -/
theorem followExpr_seq_right {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    followExpr G p₂ flw ≤ followExpr G (.seq p₁ p₂) flw :=
  le_sup_right

/-- Follow constraint of `p₁ / p₂` dominates the follow constraint of `p₁`. -/
theorem followExpr_choice_left {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    followExpr G p₁ flw ≤ followExpr G (.choice p₁ p₂) flw :=
  le_sup_left

/-- Follow constraint of `p₁ / p₂` dominates the follow constraint of `p₂`. -/
theorem followExpr_choice_right {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ p₂ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    followExpr G p₂ flw ≤ followExpr G (.choice p₁ p₂) flw :=
  le_sup_right

/-- Follow constraint of `p₁*` equals the follow constraint of `p₁` in context
`calck G (p₁*) flw`. -/
theorem followExpr_star_le {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p₁ : ParsingExpr V T L) (flw : Set (Lookahead T)) :
    followExpr G p₁ (calck G (.star p₁) flw) ≤ followExpr G (.star p₁) flw :=
  le_rfl

private theorem eps_notMem_followExpr {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) {flw : Set (Lookahead T)}
    (hflw : Lookahead.eps ∉ flw) :
    ∀ A, Lookahead.eps ∉ followExpr G p flw A := by
  induction p generalizing flw with
  | eps | term _ | throw _ | notPred _ => intro A h; exact h
  | nonTerm B =>
    intro A ⟨_, hmem⟩
    exact hflw hmem
  | seq p₁ p₂ ih₁ ih₂ =>
    intro A h
    rcases h with h₁ | h₂
    · exact ih₁ (eps_notMem_calck G p₂ hflw) A h₁
    · exact ih₂ hflw A h₂
  | choice p₁ p₂ ih₁ ih₂ =>
    intro A h
    rcases h with h₁ | h₂
    · exact ih₁ hflw A h₁
    · exact ih₂ hflw A h₂
  | star p₁ ih =>
    intro A h
    exact ih (eps_notMem_calck G (.star p₁) hflw) A h

/-- `ε` never belongs to `FOLLOW(A)`. -/
theorem eps_notMem_followNT {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (A : V) :
    Lookahead.eps ∉ followNT G A := by
  let noEps : V → Set (Lookahead T) := fun _ ↦ {x | x ≠ .eps}
  have hpre : followStep G noEps ≤ noEps := by
    refine sup_le ?_ (iSup_le fun B ↦ ?_)
    · intro X x hx
      rintro rfl
      exact eps_notMem_followExpr G G.start (by simp) X hx
    · intro X x hx
      rintro rfl
      exact eps_notMem_followExpr G (G.rules B) (flw := noEps B) (fun h ↦ h rfl) X hx
  have hle : followNT G ≤ noEps := (followStep G).lfp_le hpre
  intro h
  exact hle A h rfl

/-! ### Operational Soundness of `FIRST` and `calck` -/

/-- Unconditional soundness of `FIRST` with respect to PEG operational semantics:
any zero-consumption success implies `ε ∈ FIRST(p)`, and any non-empty consumption starting
at terminal `a` implies `a ∈ FIRST(p)`. -/
theorem eval_ok_first_sound {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    (h : Eval G p s (.ok s')) :
    (s' = s → Lookahead.eps ∈ first G p) ∧
    (∀ a rest, s = a :: rest → s' ≠ s → Lookahead.term a ∈ first G p) := by
  generalize hres : ParseOutcome.ok s' = res at h
  induction h generalizing s' with
  | eps s =>
    cases hres
    exact ⟨fun _ ↦ by simp, fun _ _ _ hne ↦ (hne rfl).elim⟩
  | term_ok a rest =>
    cases hres
    refine ⟨fun heq ↦ ?_, fun b rest' hcons _ ↦ ?_⟩
    · have hlen := congrArg List.length heq
      simp at hlen
    · cases hcons
      simp
  | term_fail_nil | term_fail_ne | seq_fail | seq_err | choice_err | star_err
  | notPred_ok | throw =>
    cases hres
  | nonTerm A s res _ ih =>
    rw [first_nonTerm G A]
    exact ih hres
  | seq_ok p₁ p₂ s s₁ res h₁ h₂ ih₁ ih₂ =>
    have hs₁_suf : s₁ <:+ s := eval_ok_isSuffix h₁
    have hs'_suf : s' <:+ s₁ := eval_ok_isSuffix (hres ▸ h₂)
    have h₁' := ih₁ rfl
    have h₂' := ih₂ hres
    constructor
    · intro heq
      have hlen_eq : s₁.length = s.length := by
        have hle₁ : s₁.length ≤ s.length := hs₁_suf.length_le
        have hle₂ : s'.length ≤ s₁.length := hs'_suf.length_le
        rw [heq] at hle₂
        exact le_antisymm hle₁ hle₂
      have hs₁_eq : s₁ = s := hs₁_suf.eq_of_length hlen_eq
      rw [eps_mem_first_seq_iff]
      refine ⟨h₁'.1 hs₁_eq, h₂'.1 (heq.trans hs₁_eq.symm)⟩
    · intro a rest hcons hne
      by_cases hs₁_eq : s₁ = s
      · have heps : Lookahead.eps ∈ first G p₁ := h₁'.1 hs₁_eq
        have hne₂ : s' ≠ s₁ := hs₁_eq.symm ▸ hne
        exact first_right_subset_first_seq G heps (h₂'.2 a rest (hs₁_eq.trans hcons) hne₂)
      · exact term_mem_first_seq_of_left G (h₁'.2 a rest hcons hs₁_eq)
  | choice_ok p₁ p₂ s s₁ _ ih =>
    cases hres
    have h₁' := ih rfl
    exact ⟨fun heq ↦ Or.inl (h₁'.1 heq), fun a rest hcons hne ↦ Or.inl (h₁'.2 a rest hcons hne)⟩
  | choice_fail p₁ p₂ s res _ _ _ ih₂ =>
    have h₂' := ih₂ hres
    exact ⟨fun heq ↦ Or.inr (h₂'.1 heq), fun a rest hcons hne ↦ Or.inr (h₂'.2 a rest hcons hne)⟩
  | star_ok p s s₁ res h₁ h₂ ih₁ ih₂ =>
    have h₁' := ih₁ rfl
    have h₂' := ih₂ hres
    constructor
    · intro _; simp
    · intro a rest hcons hne
      by_cases hs₁_eq : s₁ = s
      · exact h₂'.2 a rest (hs₁_eq.trans hcons) (hs₁_eq.symm ▸ hne)
      · exact Or.inl (h₁'.2 a rest hcons hs₁_eq)
  | star_fail p s =>
    cases hres
    exact ⟨fun _ ↦ by simp, fun _ _ _ hne ↦ (hne rfl).elim⟩
  | notPred_fail p s =>
    cases hres
    exact ⟨fun _ ↦ by simp, fun _ _ _ hne ↦ (hne rfl).elim⟩
  | notPred_err p s =>
    cases hres
    exact ⟨fun _ ↦ by simp, fun _ _ _ hne ↦ (hne rfl).elim⟩

/-- If `p` succeeds without consuming input, then `ε ∈ FIRST(p)`. -/
theorem eval_ok_same_imp_eps_mem_first {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T}
    (h : Eval G p s (.ok s)) : Lookahead.eps ∈ first G p :=
  (eval_ok_first_sound h).1 rfl

/-- If `p` succeeds on `a :: rest` while consuming at least one terminal, then `a ∈ FIRST(p)`. -/
theorem eval_ok_strict_suffix_imp_term_mem_first {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {a : T} {rest s' : List T}
    (h : Eval G p (a :: rest) (.ok s')) (hne : s' ≠ a :: rest) :
    Lookahead.term a ∈ first G p :=
  (eval_ok_first_sound h).2 a rest rfl hne

/-- Justifying `seq` propagation in Algorithm 1 (`main.tex:572-576, 586-595`): if `ε ∉ FIRST(p)`,
then every successful match of `p` strictly consumes at least one terminal. -/
theorem eval_ok_consumes_of_eps_notMem_first {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    (heps : Lookahead.eps ∉ first G p) (h : Eval G p s (.ok s')) :
    s'.length < s.length := by
  have hsuf : s' <:+ s := eval_ok_isSuffix h
  have hne : s' ≠ s := fun heq ↦ heps (eval_ok_same_imp_eps_mem_first (heq ▸ h))
  exact lt_of_le_of_ne hsuf.length_le (fun hlen ↦ hne (hsuf.eq_of_length hlen))

/-- Soundness of `calck(p, flw)` (`main.tex:534-540`): if `p` matches a prefix of `s` leaving
suffix `s'` whose leading lookahead belongs to `flw`, then `headLookahead s ∈ calck G p flw`. -/
theorem eval_ok_headLookahead_mem_calck {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    {flw : Set (Lookahead T)}
    (h : Eval G p s (.ok s')) (hs' : headLookahead s' ∈ flw) :
    headLookahead s ∈ calck G p flw := by
  by_cases hsame : s' = s
  · exact Or.inr ⟨eval_ok_same_imp_eps_mem_first (hsame ▸ h), hsame ▸ hs'⟩
  · cases s with
    | nil =>
      have hsuf : s' <:+ [] := eval_ok_isSuffix h
      exact (hsame (List.suffix_nil.mp hsuf)).elim
    | cons a rest =>
      exact Or.inl ⟨eval_ok_strict_suffix_imp_term_mem_first h hsame, by simp⟩

/-! ### Kernel-Computable Finite Fixed-Point Computation -/

/-- Insert `x` into a deduplicated list if not already present. -/
@[expose] def listInsert {α : Type*} [DecidableEq α] (x : α) (l : List α) : List α :=
  if x ∈ l then l else x :: l

/-- Membership characterization for `listInsert`. -/
@[simp] theorem mem_listInsert {α : Type*} [DecidableEq α] (x y : α) (l : List α) :
    y ∈ listInsert x l ↔ y = x ∨ y ∈ l := by
  simp only [listInsert]
  split_ifs with hx
  · constructor
    · exact Or.inr
    · rintro (rfl | hy)
      · exact hx
      · exact hy
  · simp

/-- Union of two list-represented finite sets. -/
@[expose] def listUnion {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : List α :=
  l₁.foldr listInsert l₂

/-- Membership characterization for `listUnion`. -/
@[simp] theorem mem_listUnion {α : Type*} [DecidableEq α] (x : α) (l₁ l₂ : List α) :
    x ∈ listUnion l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => simp [listUnion]
  | cons a as ih =>
    simp only [listUnion, List.foldr_cons, mem_listInsert, List.mem_cons] at ih ⊢
    tauto

/-- Remove all occurrences of `x` from a list-represented finite set. -/
@[expose] def listErase {α : Type*} [DecidableEq α] (l : List α) (x : α) : List α :=
  l.filter (fun y ↦ decide (y ≠ x))

/-- Membership characterization for `listErase`. -/
@[simp] theorem mem_listErase {α : Type*} [DecidableEq α] (x y : α) (l : List α) :
    y ∈ listErase l x ↔ y ∈ l ∧ y ≠ x := by
  simp [listErase]

/-- Boolean subset test on list-represented finite sets. -/
@[expose] def listSubset {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : Bool :=
  l₁.all (fun x ↦ decide (x ∈ l₂))

/-- Boolean set-equality test on list-represented finite sets. -/
@[expose] def listSetEq {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : Bool :=
  listSubset l₁ l₂ && listSubset l₂ l₁

/-- Boolean disjointness test on list-represented finite sets. -/
@[expose] def listDisjoint {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : Bool :=
  l₁.all (fun x ↦ !decide (x ∈ l₂))

/-- Characterization of `listSubset = true`. -/
theorem listSubset_eq_true_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listSubset l₁ l₂ = true ↔ ∀ x, x ∈ l₁ → x ∈ l₂ := by
  simp [listSubset]

/-- Characterization of `listSetEq = true`. -/
theorem listSetEq_eq_true_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listSetEq l₁ l₂ = true ↔ ∀ x, x ∈ l₁ ↔ x ∈ l₂ := by
  simp only [listSetEq, Bool.and_eq_true, listSubset_eq_true_iff]
  exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨h₁ x, h₂ x⟩, fun h ↦ ⟨fun x hx ↦ (h x).mp hx, fun x hx ↦ (h x).mpr hx⟩⟩

/-- Characterization of `listDisjoint = true` in terms of set disjointness. -/
theorem listDisjoint_eq_true_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listDisjoint l₁ l₂ = true ↔ Disjoint {x : α | x ∈ l₁} {x : α | x ∈ l₂} := by
  simp only [listDisjoint, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Set.disjoint_left, Set.mem_ofPred_eq]

/-- Memoize a finite-domain function `f : V → List β` into an association list over `keys`
so kernel fixed-point iteration stays linear in the number of iterations. -/
@[expose] def tabulateList {V : Type u} {β : Type*} [DecidableEq V]
    (keys : List V) (f : V → List β) : V → List β :=
  let tbl := keys.map (fun k ↦ (k, f k))
  fun x ↦ match tbl.lookup x with
    | some v => v
    | none => []

private theorem tabulateList_eq {V : Type u} {β : Type*} [DecidableEq V]
    {keys : List V} (f : V → List β) {x : V} (hx : x ∈ keys) :
    tabulateList keys f x = f x := by
  induction keys with
  | nil => cases hx
  | cons k ks ih =>
    simp only [tabulateList, List.map_cons, List.lookup_cons]
    by_cases hxk : x = k
    · subst hxk; simp
    · have hne : (x == k) = false := beq_eq_false_iff_ne.mpr hxk
      rw [hne]
      have hx' : x ∈ ks := by
        rw [List.mem_cons] at hx
        exact hx.resolve_left hxk
      exact ih hx'

/-- Bounded convergent iteration for computing finite list-set least fixed points,
memoizing each iteration over `nonTerms`. -/
@[expose] def iterateListFix {V : Type u} {β : Type*} [DecidableEq V] [DecidableEq β]
    (nonTerms : List V) (step : (V → List β) → (V → List β)) :
    ℕ → (V → List β) → (V → List β)
  | 0, cur => cur
  | k + 1, cur =>
      let next := tabulateList nonTerms (step cur)
      if nonTerms.all (fun A ↦ listSetEq (next A) (cur A)) then
        cur
      else
        iterateListFix nonTerms step k next

/-- Upper bound `Finset` on all lookahead symbols over a finite terminal list. -/
def allLookaheads {T : Type v} [DecidableEq T] (terms : List T) : Finset (Lookahead T) :=
  (.eps :: .eof :: terms.map Lookahead.term).toFinset

/-- Every `Lookahead T` belongs to `allLookaheads terms` when `terms` covers all of `T`. -/
theorem mem_allLookaheads {T : Type v} [DecidableEq T] {terms : List T}
    (ht : ∀ a : T, a ∈ terms) (x : Lookahead T) :
    x ∈ allLookaheads terms := by
  cases x with
  | eps => simp [allLookaheads]
  | eof => simp [allLookaheads]
  | term a =>
    simp only [allLookaheads, List.mem_toFinset, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨a, ht a, rfl⟩)

private theorem iterateListFix_isFixed {V : Type u} {β : Type*} [DecidableEq V] [DecidableEq β]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {bound : Finset β} {step : (V → List β) → (V → List β)}
    (hmono : ∀ F₁ F₂, (∀ A x, x ∈ F₁ A → x ∈ F₂ A) → ∀ A x, x ∈ step F₁ A → x ∈ step F₂ A)
    (hbound : ∀ F A x, x ∈ step F A → x ∈ bound) :
    ∀ k (cur : V → List β),
      (∀ A x, x ∈ cur A → x ∈ step cur A) →
      (∀ A x, x ∈ cur A → x ∈ bound) →
      nonTerms.toFinset.card * bound.card - ∑ A ∈ nonTerms.toFinset, (cur A).toFinset.card ≤ k →
      ∀ A x, x ∈ step (iterateListFix nonTerms step k cur) A ↔
        x ∈ iterateListFix nonTerms step k cur A
  | 0, cur, hinc, hcb, hk => by
    have hcb' : ∀ A, (cur A).toFinset ⊆ bound :=
      fun A x hx ↦ hcb A x (List.mem_toFinset.mp hx)
    have hsum_le :
        ∑ A ∈ nonTerms.toFinset, (cur A).toFinset.card ≤ nonTerms.toFinset.card * bound.card := by
      calc ∑ A ∈ nonTerms.toFinset, (cur A).toFinset.card
          ≤ ∑ _A ∈ nonTerms.toFinset, bound.card :=
            Finset.sum_le_sum fun A _ ↦ Finset.card_le_card (hcb' A)
        _ = nonTerms.toFinset.card * bound.card := by simp
    have hsum_eq :
        ∑ A ∈ nonTerms.toFinset, (cur A).toFinset.card = nonTerms.toFinset.card * bound.card :=
      le_antisymm hsum_le (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk))
    intro A x
    have hA_mem : A ∈ nonTerms.toFinset := List.mem_toFinset.mpr (hV A)
    have hcard_eq : (cur A).toFinset.card = bound.card := by
      by_contra hne
      have hlt : (cur A).toFinset.card < bound.card :=
        lt_of_le_of_ne (Finset.card_le_card (hcb' A)) hne
      have hsum_lt :
          ∑ B ∈ nonTerms.toFinset, (cur B).toFinset.card < ∑ _B ∈ nonTerms.toFinset, bound.card :=
        Finset.sum_lt_sum (fun B _ ↦ Finset.card_le_card (hcb' B)) ⟨A, hA_mem, hlt⟩
      simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hsum_lt
      exact (ne_of_lt hsum_lt) hsum_eq
    have hcur_eq : (cur A).toFinset = bound :=
      Finset.eq_of_subset_of_card_le (hcb' A) hcard_eq.ge
    simp only [iterateListFix]
    exact ⟨fun hx ↦ List.mem_toFinset.mp (hcur_eq.symm ▸ hbound cur A x hx), hinc A x⟩
  | k + 1, cur, hinc, hcb, hk => by
    simp only [iterateListFix]
    have htab : ∀ A, tabulateList nonTerms (step cur) A = step cur A :=
      fun A ↦ tabulateList_eq (step cur) (hV A)
    have htab_fun : tabulateList nonTerms (step cur) = step cur := funext htab
    rw [htab_fun]
    split_ifs with hall
    · intro A x
      have hA := List.all_eq_true.mp hall A (hV A)
      exact (listSetEq_eq_true_iff _ _).mp hA x
    · have hex : ∃ A ∈ nonTerms, (step cur A).toFinset ≠ (cur A).toFinset := by
        by_contra hno
        push Not at hno
        refine hall (List.all_eq_true.mpr fun A hA ↦ (listSetEq_eq_true_iff _ _).mpr fun x ↦ ?_)
        have heq := hno A hA
        rw [← List.mem_toFinset, heq, List.mem_toFinset]
      obtain ⟨A₀, hA₀, hne⟩ := hex
      have hsub : ∀ A, (cur A).toFinset ⊆ (step cur A).toFinset :=
        fun A x hx ↦ List.mem_toFinset.mpr (hinc A x (List.mem_toFinset.mp hx))
      have hssub : (cur A₀).toFinset ⊂ (step cur A₀).toFinset :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub A₀, hne.symm⟩
      have hlt_card : (cur A₀).toFinset.card < (step cur A₀).toFinset.card :=
        Finset.card_lt_card hssub
      have hsum_lt :
          ∑ A ∈ nonTerms.toFinset, (cur A).toFinset.card <
            ∑ A ∈ nonTerms.toFinset, (step cur A).toFinset.card :=
        Finset.sum_lt_sum (fun A _ ↦ Finset.card_le_card (hsub A))
          ⟨A₀, List.mem_toFinset.mpr hA₀, hlt_card⟩
      have hk' :
          nonTerms.toFinset.card * bound.card -
            ∑ A ∈ nonTerms.toFinset, (step cur A).toFinset.card ≤ k := by omega
      exact iterateListFix_isFixed hV hmono hbound k (step cur)
        (hmono cur (step cur) hinc) (hbound cur) hk'

/-- Kernel-computable list-set `FIRST` on a parsing expression. -/
@[expose] def firstExprList {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (F : V → List (Lookahead T)) : ParsingExpr V T L → List (Lookahead T)
  | .eps => [.eps]
  | .term a => [.term a]
  | .nonTerm A => F A
  | .seq p₁ p₂ =>
      let s₁ := firstExprList F p₁
      if .eps ∈ s₁ then listUnion (listErase s₁ .eps) (firstExprList F p₂) else s₁
  | .choice p₁ p₂ => listUnion (firstExprList F p₁) (firstExprList F p₂)
  | .star p₁ => listInsert .eps (firstExprList F p₁)
  | .notPred _ => [.eps]
  | .throw _ => []

/-- `firstExprList` on a non-terminal looks up the table directly. -/
@[simp] theorem firstExprList_nonTerm {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (F : V → List (Lookahead T)) (A : V) :
    firstExprList F (ParsingExpr.nonTerm A : ParsingExpr V T L) = F A := rfl

/-- Set interpretation of `firstExprList` matches `firstExpr`. -/
theorem setOf_firstExprList {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (F : V → List (Lookahead T)) (p : ParsingExpr V T L) :
    {x : Lookahead T | x ∈ firstExprList F p} = firstExpr (fun A ↦ {x | x ∈ F A}) p := by
  induction p with
  | eps => ext x; simp [firstExprList, firstExpr]
  | term a => ext x; simp [firstExprList, firstExpr]
  | nonTerm A => rfl
  | notPred _ => ext x; simp [firstExprList, firstExpr]
  | throw _ => ext x; simp [firstExprList, firstExpr]
  | seq p₁ p₂ ih₁ ih₂ =>
    ext x
    simp only [firstExprList, firstExpr, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
      Set.mem_singleton_iff]
    have hmem₁ : ∀ y, y ∈ firstExprList F p₁ ↔ y ∈ firstExpr (fun A ↦ {z | z ∈ F A}) p₁ :=
      fun y ↦ by rw [← ih₁]; rfl
    have hmem₂ : ∀ y, y ∈ firstExprList F p₂ ↔ y ∈ firstExpr (fun A ↦ {z | z ∈ F A}) p₂ :=
      fun y ↦ by rw [← ih₂]; rfl
    split_ifs with h₁
    · simp only [mem_listUnion, mem_listErase, hmem₁, hmem₂, (hmem₁ .eps).mp h₁, true_and]
    · have h₁' : Lookahead.eps ∉ firstExpr (fun A ↦ {z | z ∈ F A}) p₁ :=
        fun h ↦ h₁ ((hmem₁ .eps).mpr h)
      simp only [h₁', false_and, or_false, hmem₁]
      constructor
      · intro hx; exact ⟨hx, fun hxe ↦ h₁' (hxe ▸ hx)⟩
      · exact And.left
  | choice p₁ p₂ ih₁ ih₂ =>
    ext x
    simp only [firstExprList, firstExpr, Set.mem_ofPred_eq, mem_listUnion, Set.mem_union]
    rw [← ih₁, ← ih₂]
    rfl
  | star p₁ ih =>
    ext x
    simp only [firstExprList, firstExpr, Set.mem_ofPred_eq, mem_listInsert, Set.mem_union,
      Set.mem_singleton_iff]
    rw [← ih]
    exact or_comm

private theorem firstExprList_mono {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    {F₁ F₂ : V → List (Lookahead T)} (hF : ∀ A x, x ∈ F₁ A → x ∈ F₂ A)
    (p : ParsingExpr V T L) :
    ∀ x, x ∈ firstExprList F₁ p → x ∈ firstExprList F₂ p := by
  intro x hx
  have hsub := firstExpr_mono (F₁ := fun A ↦ {y | y ∈ F₁ A}) (F₂ := fun A ↦ {y | y ∈ F₂ A})
    (fun A y hy ↦ hF A y hy) p
  rw [← setOf_firstExprList, ← setOf_firstExprList] at hsub
  exact hsub hx

/-- Kernel-computable `FIRST` table for a finite grammar. -/
@[expose] def firstNTList {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L) :
    V → List (Lookahead T) :=
  let fuel := nonTerms.length * (terms.length + 2) + 1
  iterateListFix nonTerms (fun F A ↦ firstExprList F (G.rules A)) fuel (fun _ ↦ [])

/-- Kernel-computable list-set `calck(p, flw)` (`main.tex:534-540`). -/
@[expose] def calckList {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (firstFn : V → List (Lookahead T)) (p : ParsingExpr V T L)
    (flw : List (Lookahead T)) : List (Lookahead T) :=
  let fp := firstExprList firstFn p
  if .eps ∈ fp then listUnion (listErase fp .eps) flw else fp

/-- Kernel-computable list-set `FOLLOW` constraint collector. -/
@[expose] def followExprList {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (firstFn : V → List (Lookahead T)) :
    ParsingExpr V T L → List (Lookahead T) → (V → List (Lookahead T))
  | .eps, _ => fun _ ↦ []
  | .term _, _ => fun _ ↦ []
  | .throw _, _ => fun _ ↦ []
  | .notPred _, _ => fun _ ↦ []
  | .nonTerm A, flw => fun X ↦ if X = A then flw else []
  | .seq p₁ p₂, flw =>
      let f₁ := followExprList firstFn p₁ (calckList firstFn p₂ flw)
      let f₂ := followExprList firstFn p₂ flw
      fun X ↦ listUnion (f₁ X) (f₂ X)
  | .choice p₁ p₂, flw =>
      let f₁ := followExprList firstFn p₁ flw
      let f₂ := followExprList firstFn p₂ flw
      fun X ↦ listUnion (f₁ X) (f₂ X)
  | .star p₁, flw =>
      followExprList firstFn p₁ (calckList firstFn (.star p₁) flw)

/-- Kernel-computable `FOLLOW` table for a finite grammar. -/
@[expose] def followNTList {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) (G : LabeledPEG V T L) :
    V → List (Lookahead T) :=
  let firstFn := firstNTList nonTerms terms G
  let fuel := nonTerms.length * (terms.length + 2) + 1
  let step : (V → List (Lookahead T)) → (V → List (Lookahead T)) := fun FLW X ↦
    listUnion (followExprList firstFn G.start [.eof] X)
      (nonTerms.foldl (fun acc B ↦ listUnion acc (followExprList firstFn (G.rules B) (FLW B) X)) [])
  iterateListFix nonTerms step fuel (fun _ ↦ [])

private theorem bound_card_le {V : Type u} {T : Type v} [DecidableEq V] [DecidableEq T]
    (nonTerms : List V) (terms : List T) :
    nonTerms.toFinset.card * (allLookaheads terms).card ≤
      nonTerms.length * (terms.length + 2) + 1 := by
  have h1 : nonTerms.toFinset.card ≤ nonTerms.length := List.toFinset_card_le nonTerms
  have h2 : (allLookaheads terms).card ≤ terms.length + 2 := by
    calc (allLookaheads terms).card
        ≤ (.eps :: .eof :: terms.map Lookahead.term).length := List.toFinset_card_le _
      _ = terms.length + 2 := by simp
  exact le_trans (Nat.mul_le_mul h1 h2) (Nat.le_succ _)

/-- Exact agreement between kernel-computable `firstNTList` and least-fixed-point `firstNT`. -/
theorem setOf_firstNTList_eq_firstNT {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (A : V) :
    {x : Lookahead T | x ∈ firstNTList nonTerms terms G A} = firstNT G A := by
  let stepList : (V → List (Lookahead T)) → (V → List (Lookahead T)) :=
    fun F B ↦ firstExprList F (G.rules B)
  have hmono : ∀ F₁ F₂, (∀ B x, x ∈ F₁ B → x ∈ F₂ B) →
      ∀ B x, x ∈ stepList F₁ B → x ∈ stepList F₂ B :=
    fun _ _ hF B ↦ firstExprList_mono hF (G.rules B)
  have hbound : ∀ F B x, x ∈ stepList F B → x ∈ allLookaheads terms :=
    fun _ _ x _ ↦ mem_allLookaheads hT x
  have hfix : ∀ B x, x ∈ stepList (firstNTList nonTerms terms G) B ↔
      x ∈ firstNTList nonTerms terms G B := by
    refine iterateListFix_isFixed hV hmono hbound _ (fun _ ↦ [])
      (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) ?_
    simpa using bound_card_le nonTerms terms
  have hle₁ : firstNT G ≤ fun B ↦ {x : Lookahead T | x ∈ firstNTList nonTerms terms G B} := by
    refine (firstStep G).lfp_le fun B x hx ↦ ?_
    change x ∈ firstExpr (fun X ↦ {y | y ∈ firstNTList nonTerms terms G X}) (G.rules B) at hx
    rw [← setOf_firstExprList] at hx
    exact (hfix B x).mp hx
  have hle₂ : ∀ k (cur : V → List (Lookahead T)),
      (∀ B x, x ∈ cur B → x ∈ firstNT G B) →
      ∀ B x, x ∈ (iterateListFix nonTerms stepList k cur) B → x ∈ firstNT G B := by
    intro k
    induction k with
    | zero => intro _ hcur B x hx; exact hcur B x hx
    | succ k ih =>
      intro cur hcur B x hx
      simp only [iterateListFix] at hx
      have htab_fun : tabulateList nonTerms (stepList cur) = stepList cur :=
        funext fun C ↦ tabulateList_eq (stepList cur) (hV C)
      rw [htab_fun] at hx
      split_ifs at hx
      · exact hcur B x hx
      · refine ih (stepList cur) (fun C y hy ↦ ?_) B x hx
        have hy' : y ∈ firstExpr (fun X ↦ {z | z ∈ cur X}) (G.rules C) := by
          rw [← setOf_firstExprList]
          exact hy
        have hfixG : firstStep G (firstNT G) = firstNT G := (firstStep G).map_lfp
        have hstep := firstExpr_mono (F₁ := fun X ↦ {z | z ∈ cur X}) (F₂ := firstNT G)
          (fun X z hz ↦ hcur X z hz) (G.rules C) hy'
        exact (congrFun hfixG C).le hstep
  exact Set.Subset.antisymm
    (fun x hx ↦ hle₂ _ (fun _ ↦ []) (fun _ _ h ↦ nomatch h) A x hx) (hle₁ A)

/-- Exact agreement between kernel-computable `firstExprList` and `first`. -/
theorem setOf_firstExprList_eq_first {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) :
    {x : Lookahead T | x ∈ firstExprList (firstNTList nonTerms terms G) p} = first G p := by
  rw [setOf_firstExprList]
  have hEq : (fun A ↦ {x : Lookahead T | x ∈ firstNTList nonTerms terms G A}) = firstNT G :=
    funext (setOf_firstNTList_eq_firstNT hV hT G)
  rw [hEq]
  rfl

/-- Exact agreement between kernel-computable `calckList` and `calck`. -/
theorem setOf_calckList_eq_calck {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) (flw : List (Lookahead T)) :
    {x : Lookahead T | x ∈ calckList (firstNTList nonTerms terms G) p flw} =
      calck G p {x : Lookahead T | x ∈ flw} := by
  have hf := setOf_firstExprList_eq_first hV hT G p
  ext x
  simp only [calckList, calck, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]
  rw [← hf]
  split_ifs with h₁
  · simp [h₁]
  · simp only [h₁, false_and, or_false, Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨hx, fun hxe ↦ h₁ (hxe ▸ hx)⟩
    · exact And.left

private theorem setOf_followExprList {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (p : ParsingExpr V T L) (flw : List (Lookahead T)) (X : V) :
    {x : Lookahead T | x ∈ followExprList (firstNTList nonTerms terms G) p flw X} =
      followExpr G p {x : Lookahead T | x ∈ flw} X := by
  induction p generalizing flw with
  | eps | term _ | throw _ | notPred _ =>
    ext x; simp [followExprList, followExpr]
  | nonTerm A =>
    ext x
    simp only [followExprList, followExpr, Set.mem_ofPred_eq]
    split_ifs with hX <;> simp [hX]
  | seq p₁ p₂ ih₁ ih₂ =>
    ext x
    simp only [followExprList, followExpr, Set.mem_ofPred_eq, mem_listUnion, Pi.sup_apply,
      Set.mem_union]
    rw [← setOf_calckList_eq_calck hV hT G p₂ flw, ← ih₁, ← ih₂]
    rfl
  | choice p₁ p₂ ih₁ ih₂ =>
    ext x
    simp only [followExprList, followExpr, Set.mem_ofPred_eq, mem_listUnion, Pi.sup_apply,
      Set.mem_union]
    rw [← ih₁, ← ih₂]
    rfl
  | star p₁ ih =>
    simp only [followExprList, followExpr]
    rw [← setOf_calckList_eq_calck hV hT G (.star p₁) flw, ih]

private theorem mem_foldl_listUnion {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → List β) (init : List β) (x : β) :
    x ∈ l.foldl (fun acc a ↦ listUnion acc (f a)) init ↔ x ∈ init ∨ ∃ a ∈ l, x ∈ f a := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, mem_listUnion, List.mem_cons]
    constructor
    · rintro ((hx | hx) | ⟨b, hb, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a, Or.inl rfl, hx⟩
      · exact Or.inr ⟨b, Or.inr hb, hx⟩
    · rintro (hx | ⟨b, rfl | hb, hx⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨b, hb, hx⟩

/-- Exact agreement between kernel-computable `followNTList` and least-fixed-point `followNT`. -/
theorem setOf_followNTList_eq_followNT {V : Type u} {T : Type v} {L : Type w}
    [DecidableEq V] [DecidableEq T]
    {nonTerms : List V} (hV : ∀ A : V, A ∈ nonTerms)
    {terms : List T} (hT : ∀ a : T, a ∈ terms)
    (G : LabeledPEG V T L) (A : V) :
    {x : Lookahead T | x ∈ followNTList nonTerms terms G A} = followNT G A := by
  let firstFn := firstNTList nonTerms terms G
  let stepList : (V → List (Lookahead T)) → (V → List (Lookahead T)) := fun FLW X ↦
    listUnion (followExprList firstFn G.start [.eof] X)
      (nonTerms.foldl (fun acc B ↦ listUnion acc (followExprList firstFn (G.rules B) (FLW B) X)) [])
  have hsetStep : ∀ FLW X,
      {x : Lookahead T | x ∈ stepList FLW X} =
        followStep G (fun B ↦ {x : Lookahead T | x ∈ FLW B}) X := by
    intro FLW X
    ext x
    change x ∈ stepList FLW X ↔
      x ∈ followExpr G G.start {.eof} X ∨
        x ∈ (⨆ B : V, followExpr G (G.rules B) {y : Lookahead T | y ∈ FLW B}) X
    simp only [stepList, mem_listUnion, mem_foldl_listUnion, List.not_mem_nil, false_or,
      iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion]
    have hst := setOf_followExprList hV hT G G.start [.eof] X
    have hset_eof : {y : Lookahead T | y ∈ ([Lookahead.eof] : List (Lookahead T))} = {.eof} := by
      ext y; simp
    rw [hset_eof] at hst
    have hmem_st : x ∈ followExprList firstFn G.start [.eof] X ↔
        x ∈ followExpr G G.start {.eof} X := by
      rw [← hst]; rfl
    constructor
    · rintro (hx | ⟨B, _, hx⟩)
      · exact Or.inl (hmem_st.mp hx)
      · refine Or.inr ⟨B, ?_⟩
        rw [← setOf_followExprList hV hT G (G.rules B) (FLW B) X]
        exact hx
    · rintro (hx | ⟨B, hx⟩)
      · exact Or.inl (hmem_st.mpr hx)
      · refine Or.inr ⟨B, hV B, ?_⟩
        rw [← setOf_followExprList hV hT G (G.rules B) (FLW B) X] at hx
        exact hx
  have hmono : ∀ F₁ F₂, (∀ B x, x ∈ F₁ B → x ∈ F₂ B) →
      ∀ B x, x ∈ stepList F₁ B → x ∈ stepList F₂ B := by
    intro F₁ F₂ hF X x hx
    have hsub := (followStep G).monotone
      (a := fun B ↦ {y : Lookahead T | y ∈ F₁ B})
      (b := fun B ↦ {y : Lookahead T | y ∈ F₂ B})
      (fun B y hy ↦ hF B y hy) X
    rw [← hsetStep F₁ X, ← hsetStep F₂ X] at hsub
    exact hsub hx
  have hbound : ∀ F B x, x ∈ stepList F B → x ∈ allLookaheads terms :=
    fun _ _ x _ ↦ mem_allLookaheads hT x
  have hfix : ∀ B x, x ∈ stepList (followNTList nonTerms terms G) B ↔
      x ∈ followNTList nonTerms terms G B := by
    refine iterateListFix_isFixed hV hmono hbound _ (fun _ ↦ [])
      (fun _ _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h) ?_
    simpa using bound_card_le nonTerms terms
  have hle₁ : followNT G ≤ fun B ↦ {x : Lookahead T | x ∈ followNTList nonTerms terms G B} := by
    refine (followStep G).lfp_le fun B x hx ↦ ?_
    rw [← hsetStep (followNTList nonTerms terms G) B] at hx
    exact (hfix B x).mp hx
  have hle₂ : ∀ k (cur : V → List (Lookahead T)),
      (∀ B x, x ∈ cur B → x ∈ followNT G B) →
      ∀ B x, x ∈ (iterateListFix nonTerms stepList k cur) B → x ∈ followNT G B := by
    intro k
    induction k with
    | zero => intro _ hcur B x hx; exact hcur B x hx
    | succ k ih =>
      intro cur hcur B x hx
      simp only [iterateListFix] at hx
      have htab_fun : tabulateList nonTerms (stepList cur) = stepList cur :=
        funext fun C ↦ tabulateList_eq (stepList cur) (hV C)
      rw [htab_fun] at hx
      split_ifs at hx
      · exact hcur B x hx
      · refine ih (stepList cur) (fun C y hy ↦ ?_) B x hx
        have hy' : y ∈ followStep G (fun D ↦ {z : Lookahead T | z ∈ cur D}) C := by
          rw [← hsetStep cur C]; exact hy
        have hfixG : followStep G (followNT G) = followNT G := (followStep G).map_lfp
        exact (congrFun hfixG C).le ((followStep G).monotone
          (a := fun D ↦ {z | z ∈ cur D}) (b := followNT G) (fun D z hz ↦ hcur D z hz) C hy')
  exact Set.Subset.antisymm
    (fun x hx ↦ hle₂ _ (fun _ ↦ []) (fun _ _ h ↦ nomatch h) A x hx) (hle₁ A)

end Papers.arxiv_2507_03629

end
