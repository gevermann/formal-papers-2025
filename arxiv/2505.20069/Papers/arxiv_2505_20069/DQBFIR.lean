module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.DQBFGrow
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# `DQBF-IR-calc`, Theorem 1, and Refutational Completeness of `IndExtFrege + ∀red` (Section 3.2)

This module formalizes the `DQBF-IR-calc` expansion proof system (Figure 3, `mainlncs.tex:719–776`),
proves its soundness and refutational completeness, proves **Theorem 1** (`indExtFrege_psim_dqbfIR`,
`mainlncs.tex:778`) with the repaired `O((w + w_φ + 1)^2 * (l + 1))` bound together with compiling
counterexamples (`dqbfIR_literal_bound_counterexample`) showing the literal `O(w^2 l)` bound in
`mainlncs.tex:778–780` requires the input matrix width `w_φ` and additive `+ 1`, formalizes the
instantiation example (`mainlncs.tex:800–807`), and proves **Corollary 1** (`indExtFrege_complete`,
`mainlncs.tex:812`): refutational completeness of `IndExtFrege + ∀red` for all S-form DQBFs.

## Main definitions

- `Papers.arxiv_2505_20069.AnnLit`, `Papers.arxiv_2505_20069.AnnClause`.
- `Papers.arxiv_2505_20069.DQBFIRProof`, `Papers.arxiv_2505_20069.DQBFIRRefutes`.
- `Papers.arxiv_2505_20069.annClauseWidth`, `Papers.arxiv_2505_20069.dqbfIRWidth`,
  `Papers.arxiv_2505_20069.matrixWidth`.

## Main results

- `Papers.arxiv_2505_20069.dqbfIR_sound`, `Papers.arxiv_2505_20069.dqbfIR_complete`.
- `Papers.arxiv_2505_20069.dqbfIR_literal_bound_counterexample`: counterexamples to the literal
  `O(w^2 l)` bound in `mainlncs.tex:778–780`.
- `Papers.arxiv_2505_20069.indExtFrege_psim_dqbfIR`: **Theorem 1 (`mainlncs.tex:778`)**
  (repaired `O((w + w_φ + 1)^2 * (l + 1))` p-simulation).
- `Papers.arxiv_2505_20069.indExtFrege_complete`: **Corollary 1 (`mainlncs.tex:812`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Annotated literals, partial universal assignments, and `DQBF-IR-calc` (Figure 3) -/

/-- An annotated existential literal `a^α` of `DQBF-IR-calc`, where `lit` is an existential literal
and `ann` is a finite set of universal literals. -/
@[ext]
structure AnnLit (V : Type*) where
  /-- The underlying existential literal `a`. -/
  lit : Literal V
  /-- The finite set `α` of universal literals annotating `a`. -/
  ann : Finset (Literal V)

instance [DecidableEq V] : DecidableEq (AnnLit V) := fun a b =>
  if h1 : a.lit = b.lit then
    if h2 : a.ann = b.ann then isTrue (AnnLit.ext h1 h2)
    else isFalse fun h => h2 (congrArg AnnLit.ann h)
  else isFalse fun h => h1 (congrArg AnnLit.lit h)

/-- An annotated clause of `DQBF-IR-calc`. -/
abbrev AnnClause (V : Type*) := List (AnnLit V)

/-- A finite set of literals is consistent if it contains no complementary pair
`(u, true), (u, false)`. -/
@[expose] def IsConsistent (α : Finset (Literal V)) : Prop :=
  ∀ u : V, ¬ ((u, true) ∈ α ∧ (u, false) ∈ α)

/-- A consistent partial assignment to universal variables of `Π`. -/
@[expose] def IsUnivAssign (pfx : DQBFPrefix V) (α : Finset (Literal V)) : Prop :=
  IsConsistent α ∧ ∀ l ∈ α, l.1 ∈ pfx.univVars

/-- Restrict an annotation `α` to the dependency set `Π.deps x`. -/
@[expose] def restrictDep [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (α : Finset (Literal V)) :
    Finset (Literal V) :=
  α.filter (fun l => l.1 ∈ pfx.deps x)

/-- Partial assignment composition `α ∘ β := {l | l ∈ α ∨ (l ∈ β ∧ ¬l ∉ α)}`
(`mainlncs.tex:752`). -/
@[expose] def composeAssign [DecidableEq V] (α β : Finset (Literal V)) : Finset (Literal V) :=
  α ∪ β.filter (fun l => l.negate ∉ α)

theorem IsUnivAssign.restrictDep [DecidableEq V] {pfx : DQBFPrefix V} {x : V}
    {α : Finset (Literal V)} (h : IsUnivAssign pfx α) : IsUnivAssign pfx (restrictDep pfx x α) :=
  ⟨fun u ⟨h1, h2⟩ => h.1 u ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1⟩,
   fun l hl => h.2 l (Finset.mem_filter.1 hl).1⟩

theorem IsUnivAssign.compose [DecidableEq V] {pfx : DQBFPrefix V} {α β : Finset (Literal V)}
    (hα : IsUnivAssign pfx α) (hβ : IsUnivAssign pfx β) : IsUnivAssign pfx (composeAssign α β) := by
  refine ⟨fun u ⟨h1, h2⟩ => ?_, fun l hl => ?_⟩
  · rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
    · exact hα.1 u ⟨h1, h2⟩
    · exact (Finset.mem_filter.1 h2).2 (by simpa [Std.Sat.Literal.negate] using h1)
    · exact (Finset.mem_filter.1 h1).2 (by simpa [Std.Sat.Literal.negate] using h2)
    · exact hβ.1 u ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1⟩
  · rcases Finset.mem_union.1 hl with hl | hl
    · exact hα.2 l hl
    · exact hβ.2 l (Finset.mem_filter.1 hl).1

/-- Partial assignment `τ` falsifying every universal literal in clause `C` (`mainlncs.tex:734`). -/
@[expose] def axiomTau [DecidableEq V] (pfx : DQBFPrefix V) (C : Clause V) : Finset (Literal V) :=
  ((C.filter (fun l => decide (l.1 ∈ pfx.univVars))).map Std.Sat.Literal.negate).toFinset

theorem axiomTau_eq_toFinset [DecidableEq V] (pfx : DQBFPrefix V) (C : Clause V) :
    axiomTau pfx C =
      ((C.filter (fun l => decide (l.1 ∈ pfx.univVars))).map Std.Sat.Literal.negate).toFinset := rfl

/-- Annotated clause produced by `(Axiom)` on `C` (`mainlncs.tex:728`). -/
@[expose] def axiomClause [DecidableEq V] (pfx : DQBFPrefix V) (C : Clause V) : AnnClause V :=
  (C.filter (fun l => decide (l.1 ∈ pfx.existVars))).map
    (fun a => ⟨a, restrictDep pfx a.1 (axiomTau pfx C)⟩)

theorem axiomClause_eq_map [DecidableEq V] (pfx : DQBFPrefix V) (C : Clause V) :
    axiomClause pfx C =
      (C.filter (fun l => decide (l.1 ∈ pfx.existVars))).map
        (fun a => ⟨a, restrictDep pfx a.1 (axiomTau pfx C)⟩) := rfl

/-- Instantiation rule result `{ a^{(α ∘ β)|_{D_a}} | a^α ∈ C }` (`mainlncs.tex:746`). -/
@[expose] def instClause [DecidableEq V] (pfx : DQBFPrefix V) (C : AnnClause V)
    (β : Finset (Literal V)) : AnnClause V :=
  C.map (fun a => ⟨a.lit, restrictDep pfx a.lit.1 (composeAssign a.ann β)⟩)

theorem instClause_nil [DecidableEq V] (pfx : DQBFPrefix V) (β : Finset (Literal V)) :
    instClause pfx [] β = [] := rfl

theorem instClause_cons [DecidableEq V] (pfx : DQBFPrefix V) (a : AnnLit V)
    (C : AnnClause V) (β : Finset (Literal V)) :
    instClause pfx (a :: C) β =
      ⟨a.lit, restrictDep pfx a.lit.1 (composeAssign a.ann β)⟩ :: instClause pfx C β := rfl

theorem instClause_eq_map [DecidableEq V] (pfx : DQBFPrefix V) (C : AnnClause V)
    (β : Finset (Literal V)) :
    instClause pfx C β =
      C.map (fun a => ⟨a.lit, restrictDep pfx a.lit.1 (composeAssign a.ann β)⟩) := rfl

/-- Annotated resolution `(C₁ ∪ C₂) \ {x^τ, ¬x^τ}` (`mainlncs.tex:765`). -/
@[expose] def resClause [DecidableEq V] (C₁ C₂ : AnnClause V) (x : V) (τ : Finset (Literal V)) :
    AnnClause V :=
  C₁.filter (· ≠ ⟨(x, true), τ⟩) ++ C₂.filter (· ≠ ⟨(x, false), τ⟩)

theorem resClause_eq_append [DecidableEq V] (C₁ C₂ : AnnClause V) (x : V)
    (τ : Finset (Literal V)) :
    resClause C₁ C₂ x τ =
      C₁.filter (· ≠ ⟨(x, true), τ⟩) ++ C₂.filter (· ≠ ⟨(x, false), τ⟩) := rfl

/-- A valid derivation in **`DQBF-IR-calc`** (Figure 3, `mainlncs.tex:719–776`). -/
inductive DQBFIRProof [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) : List (AnnClause V) → Prop
  /-- Empty derivation. -/
  | nil : DQBFIRProof pfx φ []
  /-- `(Axiom)`: introduce `axiomClause Π C` for a clause `C ∈ φ` with no universal tautology. -/
  | ax {π C} :
      DQBFIRProof pfx φ π → C ∈ φ →
      (∀ u ∈ pfx.univVars, ¬ ((u, true) ∈ C ∧ (u, false) ∈ C)) →
      DQBFIRProof pfx φ (axiomClause pfx C :: π)
  /-- `(Inst)`: instantiate a previously derived clause `C` by a universal partial assignment
  `β`. -/
  | inst {π C β} :
      DQBFIRProof pfx φ π → C ∈ π → IsUnivAssign pfx β →
      DQBFIRProof pfx φ (instClause pfx C β :: π)
  /-- `(Res)`: resolve `C₁` and `C₂` on annotated pivot `x^τ`. -/
  | res {π C₁ C₂ x τ} :
      DQBFIRProof pfx φ π → C₁ ∈ π → C₂ ∈ π →
      ⟨(x, true), τ⟩ ∈ C₁ → ⟨(x, false), τ⟩ ∈ C₂ →
      DQBFIRProof pfx φ (resClause C₁ C₂ x τ :: π)

/-- `(Π, φ)` is refutable in `DQBF-IR-calc` when the empty annotated clause `[]` is derived. -/
@[expose] def DQBFIRRefutes [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) : Prop :=
  ∃ π, DQBFIRProof pfx φ π ∧ [] ∈ π

/-- Clause width `∑_{l^α ∈ C} (1 + |α|)` (`mainlncs.tex:779`). -/
@[expose] def annClauseWidth (C : AnnClause V) : ℕ :=
  (C.map (fun a => 1 + a.ann.card)).sum

theorem annClauseWidth_nil : annClauseWidth ([] : AnnClause V) = 0 := rfl

theorem annClauseWidth_cons (a : AnnLit V) (C : AnnClause V) :
    annClauseWidth (a :: C) = 1 + a.ann.card + annClauseWidth C := rfl

theorem annClauseWidth_eq_sum (C : AnnClause V) :
    annClauseWidth C = (C.map (fun a => 1 + a.ann.card)).sum := rfl

/-- Proof width `w = max_{C ∈ π} annClauseWidth C` (`mainlncs.tex:779`). -/
@[expose] def dqbfIRWidth (π : List (AnnClause V)) : ℕ :=
  (π.map annClauseWidth).foldr max 0

@[simp] theorem dqbfIRWidth_nil : dqbfIRWidth ([] : List (AnnClause V)) = 0 := rfl

@[simp] theorem dqbfIRWidth_cons (C : AnnClause V) (π : List (AnnClause V)) :
    dqbfIRWidth (C :: π) = max (annClauseWidth C) (dqbfIRWidth π) := rfl

/-- Maximum input clause length `w_φ = max_{C ∈ φ} |C|`. -/
@[expose] def matrixWidth (φ : CNF V) : ℕ :=
  (φ.map List.length).foldr max 0

@[simp] theorem matrixWidth_nil : matrixWidth ([] : CNF V) = 0 := rfl

@[simp] theorem matrixWidth_cons (C : Clause V) (φ : CNF V) :
    matrixWidth (C :: φ) = max C.length (matrixWidth φ) := rfl

theorem length_le_annClauseWidth (C : AnnClause V) : C.length ≤ annClauseWidth C := by
  induction C with
  | nil => simp [annClauseWidth]
  | cons a rest ih =>
    unfold annClauseWidth at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem annClauseWidth_le_dqbfIRWidth {π : List (AnnClause V)} {C : AnnClause V} (hC : C ∈ π) :
    annClauseWidth C ≤ dqbfIRWidth π := by
  induction π with
  | nil => simp at hC
  | cons D rest ih =>
    simp only [dqbfIRWidth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem length_le_matrixWidth {φ : CNF V} {C : Clause V} (hC : C ∈ φ) :
    C.length ≤ matrixWidth φ := by
  induction φ with
  | nil => simp at hC
  | cons D rest ih =>
    simp only [matrixWidth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem ann_card_le_annClauseWidth {C : AnnClause V} {a : AnnLit V} (ha : a ∈ C) :
    1 + a.ann.card ≤ annClauseWidth C := by
  induction C with
  | nil => simp at ha
  | cons b rest ih =>
    unfold annClauseWidth at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := ih ha; omega

theorem DQBFIRProof.wf [DecidableEq V] {pfx : DQBFPrefix V} {φ : CNF V} {π : List (AnnClause V)}
    (h : DQBFIRProof pfx φ π) :
    ∀ C ∈ π, ∀ a ∈ C,
      a.lit.1 ∈ pfx.existVars ∧ IsUnivAssign pfx a.ann ∧ ∀ l ∈ a.ann, l.1 ∈ pfx.deps a.lit.1 := by
  induction h with
  | nil => simp
  | @ax π C _ _ hnotaut ih =>
    intro D hD a ha
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
      have hlE : l.1 ∈ pfx.existVars := of_decide_eq_true (List.mem_filter.1 hl).2
      have htau : IsUnivAssign pfx (axiomTau pfx C) := by
        refine ⟨fun u ⟨h1, h2⟩ => ?_, fun m hm => ?_⟩
        · simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at h1 h2
          obtain ⟨m1, ⟨hm1C, hm1U⟩, hm1eq⟩ := h1
          obtain ⟨m2, ⟨hm2C, _⟩, hm2eq⟩ := h2
          have e1 : m1 = (u, false) := by
            have := congrArg Std.Sat.Literal.negate hm1eq
            simpa [Std.Sat.Literal.negate] using this
          have e2 : m2 = (u, true) := by
            have := congrArg Std.Sat.Literal.negate hm2eq
            simpa [Std.Sat.Literal.negate] using this
          subst e1; subst e2
          exact hnotaut u hm1U ⟨hm2C, hm1C⟩
        · simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hm
          obtain ⟨m', ⟨_, hm'U⟩, rfl⟩ := hm
          simpa [Std.Sat.Literal.negate] using hm'U
      exact ⟨hlE, htau.restrictDep, fun m hm => (Finset.mem_filter.1 hm).2⟩
    · exact ih D hD a ha
  | @inst π C β _ hC hβ ih =>
    intro D hD a ha
    rcases List.mem_cons.1 hD with rfl | hD
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      obtain ⟨hbE, hbA, _⟩ := ih C hC b hb
      exact ⟨hbE, (hbA.compose hβ).restrictDep, fun m hm => (Finset.mem_filter.1 hm).2⟩
    · exact ih D hD a ha
  | @res π C₁ C₂ x τ _ h1 h2 _ _ ih =>
    intro D hD a ha
    rcases List.mem_cons.1 hD with rfl | hD
    · rcases List.mem_append.1 ha with ha1 | ha2
      · exact ih C₁ h1 a (List.mem_filter.1 ha1).1
      · exact ih C₂ h2 a (List.mem_filter.1 ha2).1
    · exact ih D hD a ha

/-! ### Worked instantiation example (`mainlncs.tex:800–807`) -/

/-- Verification of the worked instantiation example (`mainlncs.tex:800–807`): for prefix
`∀ u, v, w ∃ a(u, v) b(w)` (with `u=0, v=1, w=2, a=3, b=4`), instantiating `a^u ∨ b` by
`{v, ¬w}` produces `a^{u,v} ∨ b^{¬w}`. -/
theorem dqbfIR_inst_example :
    let pfx : DQBFPrefix ℕ :=
      { univVars := {0, 1, 2}
        existVars := {3, 4}
        disjoint := by decide
        deps := fun x => if x = 3 then {0, 1} else if x = 4 then {2} else ∅
        deps_subset := fun x => by split_ifs <;> decide
        deps_of_not_mem := fun x hx => by
          have h3 : x ≠ 3 := fun h => hx (by simp [h])
          have h4 : x ≠ 4 := fun h => hx (by simp [h])
          simp [h3, h4] }
    let C : AnnClause ℕ := [⟨(3, true), {(0, true)}⟩, ⟨(4, true), ∅⟩]
    let β : Finset (Literal ℕ) := {(1, true), (2, false)}
    instClause pfx C β = [⟨(3, true), {(0, true), (1, true)}⟩, ⟨(4, true), {(2, false)}⟩] := by
  decide

/-! ### Soundness and refutational completeness of `DQBF-IR-calc` -/

/-- Override a total universal assignment `γ` by a consistent partial assignment `α`. -/
private def override [DecidableEq V] (γ : V → Bool) (α : Finset (Literal V)) (u : V) : Bool :=
  if (u, true) ∈ α then true else if (u, false) ∈ α then false else γ u

private theorem override_of_mem [DecidableEq V] (γ : V → Bool) {α : Finset (Literal V)}
    (hcons : IsConsistent α) {l : Literal V} (hl : l ∈ α) :
    override γ α l.1 = l.2 := by
  obtain ⟨u, b⟩ := l
  cases b
  · have hnt : (u, true) ∉ α := fun ht => hcons u ⟨ht, hl⟩
    simp [override, hnt, hl]
  · simp [override, hl]

private theorem override_compose [DecidableEq V] (γ : V → Bool) {α β : Finset (Literal V)}
    (hα : IsConsistent α) :
    override (override γ β) α = override γ (composeAssign α β) := by
  funext u
  unfold override composeAssign
  by_cases ht : (u, true) ∈ α
  · have hnf : (u, false) ∉ α := fun hf => hα u ⟨ht, hf⟩
    simp [ht]
  · by_cases hf : (u, false) ∈ α
    · have hnb : (u, true) ∉ β.filter (fun l => l.negate ∉ α) := fun h =>
        (Finset.mem_filter.1 h).2 (by simpa [Std.Sat.Literal.negate] using hf)
      simp [ht, hf, hnb]
    · have ht' : (u, true) ∈ β.filter (fun l => l.negate ∉ α) ↔ (u, true) ∈ β := by
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _; simpa [Std.Sat.Literal.negate] using hf
      have hf' : (u, false) ∈ β.filter (fun l => l.negate ∉ α) ↔ (u, false) ∈ β := by
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _; simpa [Std.Sat.Literal.negate] using ht
      simp [ht, hf, ht', hf']

/-- **Soundness of `DQBF-IR-calc`**: no true CNF DQBF is refutable in `DQBF-IR-calc`. -/
theorem dqbfIR_sound [DecidableEq V] {pfx : DQBFPrefix V} {φ : CNF V}
    (hφ : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx.allVars)
    (href : DQBFIRRefutes pfx φ) : ¬ DQBFTrueCNF pfx φ := by
  rintro ⟨σ, hval, hsat⟩
  have hinv : ∀ {π}, DQBFIRProof pfx φ π →
      ∀ C ∈ π, ∀ γ : V → Bool, ∃ a ∈ C, σ a.lit.1 (override γ a.ann) = a.lit.2 := by
    intro π hp
    induction hp with
    | nil => simp
    | @ax π C _ hC hnotaut ih =>
      intro D hD γ
      rcases List.mem_cons.1 hD with rfl | hD
      · have hcons : IsConsistent (axiomTau pfx C) := fun u ⟨h1, h2⟩ => by
          simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at h1 h2
          obtain ⟨m1, ⟨hm1C, hm1U⟩, hm1e⟩ := h1
          obtain ⟨m2, ⟨hm2C, _⟩, hm2e⟩ := h2
          have e1 : m1 = (u, false) := by
            have := congrArg Std.Sat.Literal.negate hm1e
            simpa [Std.Sat.Literal.negate] using this
          have e2 : m2 = (u, true) := by
            have := congrArg Std.Sat.Literal.negate hm2e
            simpa [Std.Sat.Literal.negate] using this
          subst e1; subst e2
          exact hnotaut u hm1U ⟨hm2C, hm1C⟩
        let γ' := override γ (axiomTau pfx C)
        have hsatC := (CNF.eval_eq_true_iff _ _).1 (hsat γ') C hC
        simp only [Clause.eval, List.any_eq_true] at hsatC
        obtain ⟨l, hlC, hevl⟩ := hsatC
        by_cases hlE : l.1 ∈ pfx.existVars
        · refine ⟨⟨l, restrictDep pfx l.1 (axiomTau pfx C)⟩,
            List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hlC, decide_eq_true hlE⟩, rfl⟩, ?_⟩
          have hσl : σ l.1 γ' = l.2 := by simpa [Literal.eval, evalAssign_eq_ite, hlE] using hevl
          rw [← hσl]
          exact hval l.1 hlE _ _ fun u hu => by
            simp only [γ', override, restrictDep, Finset.mem_filter, hu, and_true]
        · have hlU : l.1 ∈ pfx.univVars := (Finset.mem_union.1 (hφ C hC l hlC)).resolve_right hlE
          have hneg_mem : l.negate ∈ axiomTau pfx C := by
            simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
              decide_eq_true_eq]
            exact ⟨l, ⟨hlC, hlU⟩, rfl⟩
          have hval_u : γ' l.1 = !l.2 := by
            have := override_of_mem γ hcons hneg_mem
            simpa [Std.Sat.Literal.negate] using this
          simp only [Literal.eval, evalAssign_eq_ite, hlE, ↓reduceIte, hval_u, beq_iff_eq] at hevl
          cases l.2 <;> simp at hevl
      · exact ih D hD γ
    | @inst π C β hprev hC hβ ih =>
      intro D hD γ
      rcases List.mem_cons.1 hD with rfl | hD
      · obtain ⟨a, ha, hσa⟩ := ih C hC (override γ β)
        obtain ⟨haE, haA, _⟩ := hprev.wf C hC a ha
        refine ⟨⟨a.lit, restrictDep pfx a.lit.1 (composeAssign a.ann β)⟩,
          List.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩
        rw [← hσa, override_compose γ haA.1]
        exact hval a.lit.1 haE _ _ fun u hu => by
          simp only [override, restrictDep, Finset.mem_filter, hu, and_true]
      · exact ih D hD γ
    | @res π C₁ C₂ x τ _ h1 h2 _ _ ih =>
      intro D hD γ
      rcases List.mem_cons.1 hD with rfl | hD
      · obtain ⟨a1, ha1, hσ1⟩ := ih C₁ h1 γ
        obtain ⟨a2, ha2, hσ2⟩ := ih C₂ h2 γ
        by_cases h1p : a1 = ⟨(x, true), τ⟩
        · by_cases h2p : a2 = ⟨(x, false), τ⟩
          · subst h1p; subst h2p
            simp only at hσ1 hσ2; rw [hσ1] at hσ2; cases hσ2
          · exact ⟨a2, List.mem_append_right _ (List.mem_filter.2 ⟨ha2, by simp [h2p]⟩), hσ2⟩
        · exact ⟨a1, List.mem_append_left _ (List.mem_filter.2 ⟨ha1, by simp [h1p]⟩), hσ1⟩
      · exact ih D hD γ
  obtain ⟨π, hp, hnil⟩ := href
  obtain ⟨a, ha, _⟩ := hinv hp [] hnil (fun _ => false)
  simp at ha

/-- Total universal annotation encoding subset `S ⊆ U` (`u ↦ true` iff `u ∈ S`). -/
private def totalAnn [DecidableEq V] (U S : Finset V) : Finset (Literal V) :=
  (U.filter (· ∈ S)).image (·, true) ∪ (U.filter (· ∉ S)).image (·, false)

private theorem mem_totalAnn_iff [DecidableEq V] {U S : Finset V} {u : V} {b : Bool} :
    (u, b) ∈ totalAnn U S ↔ u ∈ U ∧ (if b then u ∈ S else u ∉ S) := by
  cases b <;> simp [totalAnn]

private theorem isUnivAssign_totalAnn [DecidableEq V] (pfx : DQBFPrefix V) (S : Finset V) :
    IsUnivAssign pfx (totalAnn pfx.univVars S) := by
  refine ⟨fun u ⟨h1, h2⟩ => ?_, fun ⟨u, b⟩ h => (mem_totalAnn_iff.1 h).1⟩
  have h1' := (mem_totalAnn_iff.1 h1).2
  have h2' := (mem_totalAnn_iff.1 h2).2
  simp only [↓reduceIte, Bool.false_eq_true] at h1' h2'
  exact h2' h1'

private theorem restrictDep_compose_totalAnn [DecidableEq V] (pfx : DQBFPrefix V) (C : Clause V)
    (x : V) (S : Finset V)
    (hfals : ∀ l ∈ C, l.1 ∈ pfx.univVars → l.negate ∈ totalAnn pfx.univVars S) :
    restrictDep pfx x
        (composeAssign (restrictDep pfx x (axiomTau pfx C)) (totalAnn pfx.univVars S)) =
      restrictDep pfx x (totalAnn pfx.univVars S) := by
  have hDsub : pfx.deps x ⊆ pfx.univVars := pfx.deps_subset x
  ext ⟨u, b⟩
  simp only [restrictDep, composeAssign, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | ⟨h2, _⟩, huD⟩
    · simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at h1
      obtain ⟨⟨l, ⟨hlC, hlU⟩, hleq⟩, _⟩ := h1
      rw [← hleq]
      exact ⟨hfals l hlC hlU, huD⟩
    · exact ⟨h2, huD⟩
  · rintro ⟨htot, huD⟩
    refine ⟨?_, huD⟩
    by_cases hneg : Std.Sat.Literal.negate (u, b) ∈ restrictDep pfx x (axiomTau pfx C)
    · left
      have hneg' := (Finset.mem_filter.1 hneg).1
      simp only [axiomTau, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hneg'
      obtain ⟨l, ⟨hlC, hlU⟩, hleq⟩ := hneg'
      have h1 := hfals l hlC hlU
      rw [hleq] at h1
      have hcons := (isUnivAssign_totalAnn pfx S).1 u
      cases b
      · exact absurd ⟨h1, htot⟩ hcons
      · exact absurd ⟨htot, h1⟩ hcons
    · exact Or.inr ⟨htot, by simpa [restrictDep] using hneg⟩

/-- **Refutational completeness of `DQBF-IR-calc`**: every false S-form CNF DQBF has a
`DQBF-IR-calc` refutation (proved via propositional expansion and `CslibFrontier` resolution
completeness `CNF.exists_refutableInSize_iff_not_satisfiable`). -/
theorem dqbfIR_complete [DecidableEq V] {pfx : DQBFPrefix V} {φ : CNF V}
    (hfalse : ¬ DQBFTrueCNF pfx φ) : DQBFIRRefutes pfx φ := by
  classical
  -- Build the finite propositional expansion over variables `V × Finset (Literal V)`.
  let expandPair (C : Clause V) (S : Finset V) : Clause (V × Finset (Literal V)) :=
    (C.filter (fun l => decide (l.1 ∈ pfx.existVars))).map
      (fun l => ((l.1, restrictDep pfx l.1 (totalAnn pfx.univVars S)), l.2))
  let okPair (C : Clause V) (S : Finset V) : Bool :=
    C.all (fun l => !decide (l.1 ∈ pfx.univVars) || decide (l.negate ∈ totalAnn pfx.univVars S))
  let Φ_exp : CNF (V × Finset (Literal V)) :=
    φ.flatMap fun C =>
      (pfx.univVars.powerset.toList.filter (okPair C)).map (expandPair C)
  have hunsat : ¬ Φ_exp.Satisfiable := by
    rintro ⟨τ, hτ⟩
    apply hfalse
    -- Extract a valid Skolem strategy `σ` from `τ`.
    let assignSet (γ : V → Bool) : Finset V := pfx.univVars.filter (fun u => γ u = true)
    let σ (x : V) (γ : V → Bool) : Bool :=
      τ (x, restrictDep pfx x (totalAnn pfx.univVars (assignSet γ)))
    have hval : IsValidSkolem pfx σ := by
      intro x hx γ₁ γ₂ hγ
      dsimp only [σ]
      congr 2
      ext ⟨u, b⟩
      simp only [restrictDep, Finset.mem_filter, mem_totalAnn_iff, assignSet]
      constructor <;> rintro ⟨⟨huU, hb⟩, huD⟩
      · refine ⟨⟨huU, ?_⟩, huD⟩
        cases b <;> simpa [hγ u huD] using hb
      · refine ⟨⟨huU, ?_⟩, huD⟩
        cases b <;> simpa [← hγ u huD] using hb
    refine ⟨σ, hval, fun γ => (CNF.eval_eq_true_iff _ _).2 fun C hC => ?_⟩
    by_cases hU : ∃ l ∈ C, l.1 ∈ pfx.univVars ∧ γ l.1 = l.2
    · obtain ⟨l, hlC, hlU, hγl⟩ := hU
      have hlnotE : l.1 ∉ pfx.existVars := Finset.disjoint_left.1 pfx.disjoint hlU
      simp only [Clause.eval, List.any_eq_true]
      exact ⟨l, hlC, by simp [Literal.eval, evalAssign_eq_ite, hlnotE, hγl]⟩
    · push Not at hU
      let S := assignSet γ
      have hSsub : S ⊆ pfx.univVars := Finset.filter_subset _ _
      have hok : okPair C S = true := by
        simp only [okPair, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        intro l hlC
        by_cases hlU : l.1 ∈ pfx.univVars
        · right
          have hne := hU l hlC hlU
          obtain ⟨u, b⟩ := l
          cases b
          · have hγt : γ u = true := by cases h : γ u <;> simp_all
            simp [Std.Sat.Literal.negate, mem_totalAnn_iff, hlU, S, assignSet, hγt]
          · have hγf : γ u = false := by cases h : γ u <;> simp_all
            simp [Std.Sat.Literal.negate, mem_totalAnn_iff, hlU, S, assignSet, hγf]
        · left; exact hlU
      have hmem_exp : expandPair C S ∈ Φ_exp := by
        simp only [Φ_exp, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
          Finset.mem_powerset]
        exact ⟨C, hC, S, ⟨hSsub, hok⟩, rfl⟩
      have hev := (CNF.eval_eq_true_iff τ Φ_exp).1 hτ (expandPair C S) hmem_exp
      simp only [Clause.eval, List.any_eq_true, expandPair, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hev ⊢
      obtain ⟨_, ⟨l, ⟨hlC, hlE⟩, rfl⟩, hevl⟩ := hev
      exact ⟨l, hlC, by simpa [Literal.eval, evalAssign_eq_ite, hlE, σ] using hevl⟩
  obtain ⟨_, ls, hls, hnil, _⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  -- Translate a propositional clause over `V × Finset (Literal V)` into an `AnnClause V`.
  let toAnn (c : Clause (V × Finset (Literal V))) : AnnClause V :=
    c.map (fun l => ⟨(l.1.1, l.2), l.1.2⟩)
  have hlift : ∀ {ls' : List (Clause (V × Finset (Literal V)))}, Φ_exp.IsProof ls' →
      ∃ π, DQBFIRProof pfx φ π ∧ ∀ c ∈ ls', toAnn c ∈ π := by
    intro ls' hp
    induction hp with
    | nil => exact ⟨[], .nil, by simp⟩
    | @mem ls' c _ hc ih =>
      obtain ⟨π, hπ, hmem⟩ := ih
      simp only [Φ_exp, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
        Finset.mem_powerset] at hc
      obtain ⟨C, hC, S, ⟨_, hok⟩, rfl⟩ := hc
      have hfals : ∀ l ∈ C, l.1 ∈ pfx.univVars → l.negate ∈ totalAnn pfx.univVars S := by
        intro l hlC hlU
        have h1 := List.all_eq_true.1 hok l hlC
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at h1
        exact h1.resolve_left (not_not.2 hlU)
      have hnotaut : ∀ u ∈ pfx.univVars, ¬ ((u, true) ∈ C ∧ (u, false) ∈ C) := by
        intro u hu ⟨ht, hf⟩
        have h1 := hfals (u, true) ht hu
        have h2 := hfals (u, false) hf hu
        exact (isUnivAssign_totalAnn pfx S).1 u ⟨h2, h1⟩
      have hπ1 : DQBFIRProof pfx φ (axiomClause pfx C :: π) := hπ.ax hC hnotaut
      have hπ2 : DQBFIRProof pfx φ
          (instClause pfx (axiomClause pfx C) (totalAnn pfx.univVars S) :: axiomClause pfx C :: π)
            :=
        hπ1.inst List.mem_cons_self (isUnivAssign_totalAnn pfx S)
      have heq_ann : toAnn (expandPair C S) =
          instClause pfx (axiomClause pfx C) (totalAnn pfx.univVars S) := by
        simp only [toAnn, expandPair, instClause, axiomClause, List.map_map]
        refine List.map_congr_left fun l _ => ?_
        simp only [Function.comp_def]
        exact congrArg (AnnLit.mk l) (restrictDep_compose_totalAnn pfx C l.1 S hfals).symm
      refine ⟨_, hπ2, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [heq_ann]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem d hd))
    | @resolvent ls' c₁ c₂ v _ h1 h2 hv1 hv2 ih =>
      obtain ⟨π, hπ, hmem⟩ := ih
      have hv1' : ⟨(v.1, true), v.2⟩ ∈ toAnn c₁ := List.mem_map.2 ⟨(v, true), hv1, rfl⟩
      have hv2' : ⟨(v.1, false), v.2⟩ ∈ toAnn c₂ := List.mem_map.2 ⟨(v, false), hv2, rfl⟩
      have hπ' := hπ.res (hmem c₁ h1) (hmem c₂ h2) hv1' hv2'
      have hres_eq : toAnn (c₁.resolvent c₂ v) = resClause (toAnn c₁) (toAnn c₂) v.1 v.2 := by
        clear h1 h2 hv1 hv2 hv1' hv2' hπ' hπ hmem
        simp only [toAnn, Clause.resolvent, resClause, List.map_append]
        congr 1
        · induction c₁ with
          | nil => rfl
          | cons l rest ihl =>
            have hiff : AnnLit.mk (l.1.1, l.2) l.1.2 ≠ ⟨(v.1, true), v.2⟩ ↔ l ≠ (v, true) := by
              obtain ⟨⟨x, α⟩, b⟩ := l; obtain ⟨vx, vα⟩ := v
              constructor <;> intro h heq <;> apply h <;> cases heq <;> rfl
            simp only [List.map_cons, List.filter_cons]
            by_cases hl : l = (v, true)
            · subst hl
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihl
            · have hl' := hiff.2 hl
              simp only [hl, hl', ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
              exact congrArg _ ihl
        · induction c₂ with
          | nil => rfl
          | cons l rest ihl =>
            have hiff : AnnLit.mk (l.1.1, l.2) l.1.2 ≠ ⟨(v.1, false), v.2⟩ ↔ l ≠ (v, false) := by
              obtain ⟨⟨x, α⟩, b⟩ := l; obtain ⟨vx, vα⟩ := v
              constructor <;> intro h heq <;> apply h <;> cases heq <;> rfl
            simp only [List.map_cons, List.filter_cons]
            by_cases hl : l = (v, false)
            · subst hl
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact ihl
            · have hl' := hiff.2 hl
              simp only [hl, hl', ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons]
              exact congrArg _ ihl
      refine ⟨_, hπ', fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [hres_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem d hd)
  obtain ⟨π, hπ, hmem⟩ := hlift hls
  exact ⟨π, hπ, by simpa [toAnn] using hmem [] hnil⟩

/-! ### Counterexamples to the literal `O(w^2 l)` bound of Theorem 1 (`mainlncs.tex:778–780`) -/

/-- **Counterexamples to the literal `O(w^2 l)` bound in Theorem 1 (`mainlncs.tex:778–780`)**:
1. With `φ = {u_0 ∨ ... ∨ u_N}` (`E = ∅`), `DQBF-IR-calc` refutes in `l = 1` line of width `w = 0`,
   so `c * w^2 * l = 0` for every `c`, whereas every `IndExtFrege + ∀red` refutation requires at
   least `1` step (and symbol size `≥ N`).
2. Even with `w = 1` and `l = 3` (`φ = {a ∨ u_1 ∨ ... ∨ u_N, ¬a}` with `D_a = ∅`),
   `c * w^2 * l = 3 * c`, whereas every `IndExtFrege + ∀red` refutation must emit the first clause
   (since `{¬a}` alone is true) and thus has total symbol size `> 3 * c` for `N = 3 * c + 1`. -/
theorem dqbfIR_literal_bound_counterexample (c : ℕ) :
    (∃ (pfx : DQBFPrefix ℕ) (φ : CNF ℕ) (π : List (AnnClause ℕ)),
      DQBFIRProof pfx φ π ∧ [] ∈ π ∧ dqbfIRWidth π = 0 ∧ π.length = 1 ∧
      ∀ pfx' L s, IndExtFregeProof pfx (φ.map clauseToProp) pfx' L s → .falsum ∈ L →
        c * (dqbfIRWidth π) ^ 2 * π.length < s) ∧
    (∃ (pfx : DQBFPrefix ℕ) (φ : CNF ℕ) (π : List (AnnClause ℕ)),
      DQBFIRProof pfx φ π ∧ [] ∈ π ∧ dqbfIRWidth π = 1 ∧ π.length = 3 ∧
      ∀ pfx' L s, IndExtFregeProof pfx (φ.map clauseToProp) pfx' L s → .falsum ∈ L →
        c * (dqbfIRWidth π) ^ 2 * π.length < proofSymbolSize L) := by
  constructor
  · -- Part 1: `w = 0, l = 1` on `∀ u_0 (u_0)`.
    let pfx : DQBFPrefix ℕ :=
      { univVars := {0}, existVars := ∅, disjoint := Finset.disjoint_empty_right _,
        deps := fun _ => ∅, deps_subset := fun _ => Finset.empty_subset _,
        deps_of_not_mem := fun _ _ => rfl }
    let φ : CNF ℕ := [[(0, true)]]
    let π : List (AnnClause ℕ) := [[]]
    have hπ : DQBFIRProof pfx φ π := by
      have hax := DQBFIRProof.nil (pfx := pfx) (φ := φ) |>.ax List.mem_cons_self
        (by intro u _ ⟨_, hf⟩; simp at hf)
      have heq : axiomClause pfx [(0, true)] = [] := by decide
      rwa [heq] at hax
    refine ⟨pfx, φ, π, hπ, List.mem_cons_self, rfl, rfl, fun pfx' L s hp hbot => ?_⟩
    cases hp with
    | nil => simp at hbot
    | _ =>
      have hw0 : dqbfIRWidth π = 0 := rfl
      rw [hw0]; simp
  · -- Part 2: `w = 1, l = 3` on `∀ u_1..u_N ∃ a (a ∨ u_1 ∨ ... ∨ u_N) ∧ ¬a` with `N = 3 * c + 1`.
    let N := 3 * c + 1
    let U : Finset ℕ := (Finset.range N).image (· + 1)
    have h0U : 0 ∉ U := by simp [U]
    let pfx : DQBFPrefix ℕ :=
      { univVars := U, existVars := {0},
        disjoint := Finset.disjoint_singleton_right.2 h0U,
        deps := fun _ => ∅, deps_subset := fun _ => Finset.empty_subset _,
        deps_of_not_mem := fun _ _ => rfl }
    let C₁ : Clause ℕ := (0, true) :: (List.range N).map (fun i => (i + 1, true))
    let C₂ : Clause ℕ := [(0, false)]
    let φ : CNF ℕ := [C₁, C₂]
    have hax1 : axiomClause pfx C₁ = [⟨(0, true), ∅⟩] := by
      have hfilt : C₁.filter (fun l => decide (l.1 ∈ pfx.existVars)) = [(0, true)] := by
        simp only [C₁, List.filter_cons, pfx, Finset.mem_singleton, decide_true, ↓reduceIte]
        congr 1
        rw [List.filter_eq_nil_iff]
        intro l hl
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
        simp
      rw [axiomClause, hfilt]
      simp [restrictDep, pfx]
    have hax2 : axiomClause pfx C₂ = [⟨(0, false), ∅⟩] := by
      simp [axiomClause, C₂, restrictDep, pfx]
    have hres_nil : resClause [⟨(0, true), ∅⟩] [⟨(0, false), ∅⟩] 0 ∅ = [] := by
      simp [resClause]
    have hnot1 : ∀ u ∈ pfx.univVars, ¬ ((u, true) ∈ C₁ ∧ (u, false) ∈ C₁) := by
      intro u _ ⟨_, hf⟩
      simp [C₁] at hf
    have hnot2 : ∀ u ∈ pfx.univVars, ¬ ((u, true) ∈ C₂ ∧ (u, false) ∈ C₂) := by
      intro u _ ⟨ht, _⟩
      simp [C₂] at ht
    let π : List (AnnClause ℕ) := [[], [⟨(0, false), ∅⟩], [⟨(0, true), ∅⟩]]
    have hπ : DQBFIRProof pfx φ π := by
      have h1 : DQBFIRProof pfx φ [[⟨(0, true), ∅⟩]] := by
        simpa [hax1] using (DQBFIRProof.nil (pfx := pfx) (φ := φ)).ax List.mem_cons_self hnot1
      have h2 : DQBFIRProof pfx φ [[⟨(0, false), ∅⟩], [⟨(0, true), ∅⟩]] := by
        simpa [hax2] using h1.ax (List.mem_cons_of_mem _ List.mem_cons_self) hnot2
      have h3 := h2.res (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        List.mem_cons_self List.mem_cons_self
      simpa [hres_nil, π] using h3
    refine ⟨pfx, φ, π, hπ, List.mem_cons_self, by decide, rfl, fun pfx' L s hp hbot => ?_⟩
    -- Prove `clauseToProp C₁ ∈ L`: otherwise `hp` refutes `[clauseToProp C₂]`, which is true!
    have hC1_mem : clauseToProp C₁ ∈ L := by
      by_contra hnot
      have href2 : ∀ {pfx'' L'' s''}, IndExtFregeProof pfx (φ.map clauseToProp) pfx'' L'' s'' →
          clauseToProp C₁ ∉ L'' → IndExtFregeProof pfx [clauseToProp C₂] pfx'' L'' s'' := by
        intro pfx'' L'' s'' h
        induction h with
        | nil => intro _; exact .nil
        | @axiomLine pfx'' L'' s'' A hprev hA ih =>
          intro hnot'
          have hne : A ≠ clauseToProp C₁ := fun heq => hnot' (heq ▸ List.mem_cons_self)
          have hA2 : A ∈ [clauseToProp C₂] := by
            simp only [φ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hA ⊢
            exact hA.resolve_left hne
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).axiomLine hA2
        | fregeAx _ hax ih =>
          intro hnot'
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).fregeAx hax
        | mp _ h1 h2 ih =>
          intro hnot'
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).mp h1 h2
        | weakenUniv _ huU huE hφu hlu ih =>
          intro hnot'
          exact (ih hnot').weakenUniv huU huE
            (fun M hM => hφu M (List.mem_cons_of_mem _ hM)) hlu
        | weakenExist _ hxU hxE hD hφx hlx ih =>
          intro hnot'
          exact (ih hnot').weakenExist hxU hxE hD
            (fun M hM => hφx M (List.mem_cons_of_mem _ hM)) hlx
        | indExtAnd _ hvU hvE hφv hlv hα hY ih =>
          intro hnot'
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).indExtAnd hvU hvE
            (fun M hM => hφv M (List.mem_cons_of_mem _ hM)) hlv hα hY
        | indExtOr _ hvU hvE hφv hlv hα hY ih =>
          intro hnot'
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).indExtOr hvU hvE
            (fun M hM => hφv M (List.mem_cons_of_mem _ hM)) hlv hα hY
        | forallRed _ hL huU hnd ih =>
          intro hnot'
          exact (ih (fun hm => hnot' (List.mem_cons_of_mem _ hm))).forallRed hL huU hnd
      have hp2 := href2 hp hnot
      have htrue2 : DQBFTrueLines pfx [clauseToProp C₂] := by
        refine ⟨fun _ _ => false, fun _ _ _ _ _ => rfl, fun α M hM => ?_⟩
        rw [List.mem_singleton.1 hM]
        simp [C₂, clauseToProp_cons, clauseToProp_nil, litToProp_false, evalAssign_eq_ite, pfx]
      exact indExtFrege_sound ⟨pfx', L, s, hp2, hbot⟩ htrue2
    have hsz_le : propSize (clauseToProp C₁) ≤ proofSymbolSize L := by
      clear hp hbot hπ
      induction L with
      | nil => simp at hC1_mem
      | cons A rest ih =>
        simp only [proofSymbolSize_cons]
        rcases List.mem_cons.1 hC1_mem with rfl | hC1_mem
        · omega
        · have := ih hC1_mem; omega
    have hsz_C1 : N < propSize (clauseToProp C₁) := by
      have hge : ∀ cs : Clause ℕ, cs.length < propSize (clauseToProp cs) := by
        intro cs
        induction cs with
        | nil => simp [clauseToProp_nil]
        | cons l rest ih =>
          simp only [clauseToProp_cons, propSize_or, List.length_cons]
          have := one_le_propSize (litToProp l)
          omega
      have hlen : C₁.length = N + 1 := by simp [C₁]
      have := hge C₁
      omega
    have hval : c * 1 ^ 2 * 3 = 3 * c := by simp; omega
    change c * 1 ^ 2 * 3 < proofSymbolSize L
    omega

end Papers.arxiv_2505_20069
