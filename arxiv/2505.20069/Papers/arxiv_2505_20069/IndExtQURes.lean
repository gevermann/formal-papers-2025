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
import Mathlib.Tactic.Linarith

/-!
# Section 3.3 (`mainlncs.tex:906–965`): `IndExt QU-Res` and Theorem 3

This module formalizes the clausal resolution system `IndExt QU-Res` (Figure 5,
`mainlncs.tex:908–946`) and proves:

1. **Counterexample to the literal Figure 5 `(IndExt)` rule (`figure5_literal_indExt_unsound`)**:
   Figure 5 (`mainlncs.tex:933`) prints the second clause of `(IndExt)` as `(\bar α ∨ \bar v ∨ y₂)`
   instead of `(\bar α ∨ v ∨ y₂)`. We exhibit a 5-step refutation of the true S-form DQBF
   `∃ y₁, y₂. (¬y₁ ∧ ¬y₂)` under the literal rule.
2. **Soundness of the repaired NAND `(IndExt)` rule (`indExtQURes_sound`)**: replacing the second
   clause with `(\bar α ∨ v ∨ y₂)` (encoding `α → (v ↔ ¬y₁ ∨ ¬y₂)`, matching `mainlncs.tex:954`)
   yields a sound refutational proof system for S-form DQBFs.
3. **Theorem 3 (`indExtFrege_psim_indExtQURes` and `indExtQURes_psim_indExtFrege`,
   `mainlncs.tex:948`)**: `IndExt QU-Res` and `IndExtFrege + ∀red` are p-equivalent on CNF
   matrices.

## Main definitions

- `Papers.arxiv_2505_20069.LiteralFig5Proof`: literal Figure 5 system (`mainlncs.tex:933`).
- `Papers.arxiv_2505_20069.IndExtQUResProof`: repaired `IndExt QU-Res` system.
- `Papers.arxiv_2505_20069.IndExtQUResRefutes`: refutability in `IndExt QU-Res`.
- `Papers.arxiv_2505_20069.indExtQUResMaxWidth`: maximum clause width in a derivation.

## Main results

- `Papers.arxiv_2505_20069.figure5_literal_indExt_unsound`: counterexample to literal Figure 5.
- `Papers.arxiv_2505_20069.indExtQURes_sound`: soundness of repaired `IndExt QU-Res`.
- `Papers.arxiv_2505_20069.indExtFrege_psim_indExtQURes`: Theorem 3 (`⇐`).
- `Papers.arxiv_2505_20069.indExtQURes_psim_indExtFrege`: Theorem 3 (`⇒`).
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Counterexample to the literal Figure 5 `(IndExt)` rule (`mainlncs.tex:933`) -/

/-- Literal Figure 5 proof system (`mainlncs.tex:908–946`) with the printed second clause
`(\bar α ∨ \bar v ∨ y₂)` in `(IndExt)`. -/
inductive LiteralFig5Proof [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V) :
    DQBFPrefix V → List (Clause V) → Prop
  /-- Empty derivation. -/
  | nil : LiteralFig5Proof pfx0 φ pfx0 []
  /-- `(Ax)`: matrix clause `C ∈ φ`. -/
  | ax {pfx π C} : LiteralFig5Proof pfx0 φ pfx π → C ∈ φ → LiteralFig5Proof pfx0 φ pfx (C :: π)
  /-- `(Res)`: resolution on any variable `x` (existential or universal). -/
  | res {pfx π C₁ C₂ x} :
      LiteralFig5Proof pfx0 φ pfx π → C₁ ∈ π → C₂ ∈ π →
      (x, true) ∈ C₁ → (x, false) ∈ C₂ →
      LiteralFig5Proof pfx0 φ pfx (C₁.resolvent C₂ x :: π)
  /-- `(Red)`: universal reduction of `u` when no existential in `C` depends on `u` and
  `(u, !b) ∉ C`. -/
  | red {pfx π C u b} :
      LiteralFig5Proof pfx0 φ pfx π → C ∈ π → u ∈ pfx.univVars → (u, !b) ∉ C →
      (∀ l ∈ C, l.1 ∈ pfx.existVars → u ∉ pfx.deps l.1) →
      LiteralFig5Proof pfx0 φ pfx (C.filter (· ≠ (u, b)) :: π)
  /-- Literal Figure 5 `(IndExt)` (`mainlncs.tex:933`): emits `(\bar α ∨ v ∨ y₁)`,
  `(\bar α ∨ \bar v ∨ y₂)`, and `(\bar α ∨ \bar v ∨ \bar y₁ ∨ \bar y₂)`. -/
  | indExtLiteral {pfx π α v} {y₁ y₂ : Literal V} :
      LiteralFig5Proof pfx0 φ pfx π →
      (hvU : v ∉ pfx.univVars) → (hvE : v ∉ pfx.existVars) →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ v) → (∀ C ∈ π, ∀ l ∈ C, l.1 ≠ v) →
      (∀ l ∈ α, l.1 ∈ pfx.univVars) → y₁.1 ∈ pfx.allVars → y₂.1 ∈ pfx.allVars →
      LiteralFig5Proof pfx0 φ
        (pfx.addExist v (indExtDepSet pfx α [y₁.negate, y₂.negate]) hvU hvE
          (indExtDepSet_subset_univ pfx α [y₁.negate, y₂.negate]))
        ((α.map Std.Sat.Literal.negate ++ [(v, false), y₁.negate, y₂.negate]) ::
         (α.map Std.Sat.Literal.negate ++ [(v, false), y₂]) ::
         (α.map Std.Sat.Literal.negate ++ [(v, true), y₁]) :: π)

/-- **Counterexample to literal Figure 5 (`mainlncs.tex:933`)**: under the printed second clause
`(\bar α ∨ \bar v ∨ y₂)`, the true S-form DQBF `∃ 0, 1. (¬0 ∧ ¬1)` is refutable in 5 steps. -/
theorem figure5_literal_indExt_unsound :
    let pfx : DQBFPrefix ℕ := {
      univVars := ∅
      existVars := {0, 1}
      disjoint := Finset.disjoint_empty_left _
      deps := fun _ => ∅
      deps_subset := fun _ => Finset.empty_subset _
      deps_of_not_mem := fun _ _ => rfl
    }
    let φ : CNF ℕ := [[(0, false)], [(1, false)]]
    DQBFTrueCNF pfx φ ∧ ∃ pfx' π, LiteralFig5Proof pfx φ pfx' π ∧ [] ∈ π := by
  intro pfx φ
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ _ => false, fun _ _ _ _ _ => rfl,
      fun α => (CNF.eval_eq_true_iff _ _).2 fun C hC => ?_⟩
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp [Clause.eval, Literal.eval, evalAssign_eq_ite, pfx]
  · have h0 : LiteralFig5Proof pfx φ pfx [[(0, false)]] :=
      LiteralFig5Proof.nil.ax (by simp [φ])
    have h1 : LiteralFig5Proof pfx φ pfx [[(1, false)], [(0, false)]] :=
      h0.ax (by simp [φ])
    have h2 := h1.indExtLiteral (α := []) (v := 2) (y₁ := (0, true)) (y₂ := (1, true))
      (by simp [pfx]) (by simp [pfx])
      (by intro C hC l hl; simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> subst hl <;> decide)
      (by intro C hC l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> subst hl <;> decide)
      (by simp) (by simp [DQBFPrefix.allVars_eq_union, pfx]) (by simp [DQBFPrefix.allVars_eq_union,
        pfx])
    -- Resolve `[(2, true), (0, true)]` with `[(0, false)]` on `0` → `[(2, true)]`.
    have h3 := h2.res (C₁ := [(2, true), (0, true)]) (C₂ := [(0, false)]) (x := 0)
      (by simp) (by simp) (by simp) (by simp)
    have h3eq : Clause.resolvent [(2, true), (0, true)] [(0, false)] 0 = [(2, true)] := by
      decide
    rw [h3eq] at h3
    -- Resolve `[(2, false), (1, true)]` with `[(1, false)]` on `1` → `[(2, false)]`.
    have h4 := h3.res (C₁ := [(2, false), (1, true)]) (C₂ := [(1, false)]) (x := 1)
      (by simp) (by simp) (by simp) (by simp)
    have h4eq : Clause.resolvent [(2, false), (1, true)] [(1, false)] 1 = [(2, false)] := by
      decide
    rw [h4eq] at h4
    -- Resolve `[(2, true)]` with `[(2, false)]` on `2` → `[]`.
    have h5 := h4.res (C₁ := [(2, true)]) (C₂ := [(2, false)]) (x := 2)
      (by simp) (by simp) (by simp) (by simp)
    have h5eq : Clause.resolvent [(2, true)] [(2, false)] 2 = [] := by decide
    rw [h5eq] at h5
    exact ⟨_, _, h5, List.mem_cons_self⟩

/-! ### 2. Repaired `IndExt QU-Res` (Figure 5, `mainlncs.tex:908–954`) and Soundness -/

/-- First NAND defining clause `(\bar α ∨ v ∨ y₁)` for `α → (v ↔ ¬y₁ ∨ ¬y₂)`. -/
@[expose] def indExtNandClause1 (α : List (Literal V)) (v : V) (y₁ : Literal V) : Clause V :=
  α.map Std.Sat.Literal.negate ++ [(v, true), y₁]

/-- Second NAND defining clause `(\bar α ∨ v ∨ y₂)` for `α → (v ↔ ¬y₁ ∨ ¬y₂)`. -/
@[expose] def indExtNandClause2 (α : List (Literal V)) (v : V) (y₂ : Literal V) : Clause V :=
  α.map Std.Sat.Literal.negate ++ [(v, true), y₂]

/-- Third NAND defining clause `(\bar α ∨ \bar v ∨ \bar y₁ ∨ \bar y₂)` for
`α → (v ↔ ¬y₁ ∨ ¬y₂)`. -/
@[expose] def indExtNandClause3 (α : List (Literal V)) (v : V) (y₁ y₂ : Literal V) : Clause V :=
  α.map Std.Sat.Literal.negate ++ [(v, false), y₁.negate, y₂.negate]

theorem indExtNandClause1_eq_append (α : List (Literal V)) (v : V) (y₁ : Literal V) :
    indExtNandClause1 α v y₁ = α.map Std.Sat.Literal.negate ++ [(v, true), y₁] := rfl

theorem indExtNandClause2_eq_append (α : List (Literal V)) (v : V) (y₂ : Literal V) :
    indExtNandClause2 α v y₂ = α.map Std.Sat.Literal.negate ++ [(v, true), y₂] := rfl

theorem indExtNandClause3_eq_append (α : List (Literal V)) (v : V) (y₁ y₂ : Literal V) :
    indExtNandClause3 α v y₁ y₂ =
      α.map Std.Sat.Literal.negate ++ [(v, false), y₁.negate, y₂.negate] := rfl

/-- A valid derivation in repaired **`IndExt QU-Res`** (Figure 5 + `mainlncs.tex:954`) starting
from initial S-form DQBF `(pfx0, φ)` and reaching `(pfx, π)` in `steps` rule applications. -/
inductive IndExtQUResProof [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V) :
    DQBFPrefix V → List (Clause V) → ℕ → Prop
  /-- Empty derivation at initial prefix `pfx0`. -/
  | nil : IndExtQUResProof pfx0 φ pfx0 [] 0
  /-- `(Ax)`: matrix clause `C ∈ φ`. -/
  | ax {pfx π s C} :
      IndExtQUResProof pfx0 φ pfx π s → C ∈ φ →
      IndExtQUResProof pfx0 φ pfx (C :: π) (s + 1)
  /-- `(Res)`: resolution on any variable `x` (existential or universal). -/
  | res {pfx π s C₁ C₂ x} :
      IndExtQUResProof pfx0 φ pfx π s → C₁ ∈ π → C₂ ∈ π →
      (x, true) ∈ C₁ → (x, false) ∈ C₂ →
      IndExtQUResProof pfx0 φ pfx (C₁.resolvent C₂ x :: π) (s + 1)
  /-- `(Red)`: universal reduction of `u` when no existential in `C` depends on `u` and
  `(u, !b) ∉ C`. -/
  | red {pfx π s C u b} :
      IndExtQUResProof pfx0 φ pfx π s → C ∈ π → u ∈ pfx.univVars → (u, !b) ∉ C →
      (∀ l ∈ C, l.1 ∈ pfx.existVars → u ∉ pfx.deps l.1) →
      IndExtQUResProof pfx0 φ pfx (C.filter (· ≠ (u, b)) :: π) (s + 1)
  /-- Prefix weakening: add a fresh universal variable not occurring in `pfx`, `φ`, or `π`. -/
  | weakenUniv {pfx π s u} :
      IndExtQUResProof pfx0 φ pfx π s →
      u ∉ pfx.univVars → (huE : u ∉ pfx.existVars) →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ u) → (∀ C ∈ π, ∀ l ∈ C, l.1 ≠ u) →
      IndExtQUResProof pfx0 φ (pfx.addUniv u huE) π (s + 1)
  /-- Prefix weakening: add a fresh existential variable not occurring in `pfx`, `φ`, or `π`. -/
  | weakenExist {pfx π s x D} :
      IndExtQUResProof pfx0 φ pfx π s →
      (hxU : x ∉ pfx.univVars) → (hxE : x ∉ pfx.existVars) → (hD : D ⊆ pfx.univVars) →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ x) → (∀ C ∈ π, ∀ l ∈ C, l.1 ≠ x) →
      IndExtQUResProof pfx0 φ (pfx.addExist x D hxU hxE hD) π (s + 1)
  /-- Repaired `(IndExt)`: introduce fresh existential `v` with
  `D_v = (D_{y₁} ∪ D_{y₂}) \ var(α)` and emit the three NAND defining clauses
  `(\bar α ∨ v ∨ y₁)`, `(\bar α ∨ v ∨ y₂)`, `(\bar α ∨ \bar v ∨ \bar y₁ ∨ \bar y₂)`. -/
  | indExt {pfx π s α v y₁ y₂} :
      IndExtQUResProof pfx0 φ pfx π s →
      (hvU : v ∉ pfx.univVars) → (hvE : v ∉ pfx.existVars) →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ≠ v) → (∀ C ∈ π, ∀ l ∈ C, l.1 ≠ v) →
      (∀ l ∈ α, l.1 ∈ pfx.univVars) → y₁.1 ∈ pfx.allVars → y₂.1 ∈ pfx.allVars →
      IndExtQUResProof pfx0 φ
        (pfx.addExist v (indExtDepSet pfx α [y₁.negate, y₂.negate]) hvU hvE
          (indExtDepSet_subset_univ pfx α [y₁.negate, y₂.negate]))
        (indExtNandClause3 α v y₁ y₂ ::
         indExtNandClause2 α v y₂ ::
         indExtNandClause1 α v y₁ :: π)
        (s + 1)

/-- `(pfx0, φ)` is refutable in `IndExt QU-Res` when the empty clause `[]` is derived. -/
def IndExtQUResRefutes [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : CNF V) : Prop :=
  ∃ pfx π s, IndExtQUResProof pfx0 φ pfx π s ∧ [] ∈ π

/-- Maximum clause length in a clausal derivation `π`. -/
def indExtQUResMaxWidth (π : List (Clause V)) : ℕ :=
  π.foldr (fun C acc => max C.length acc) 0

theorem length_le_indExtQUResMaxWidth {π : List (Clause V)} {C : Clause V} (hC : C ∈ π) :
    C.length ≤ indExtQUResMaxWidth π := by
  induction π with
  | nil => simp at hC
  | cons D rest ih =>
    simp only [indExtQUResMaxWidth, List.foldr_cons]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact le_max_left _ _
    · exact (ih hC).trans (le_max_right _ _)

theorem IndExtQUResProof.prefix_extends [DecidableEq V] {pfx0 pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (Clause V)} {s : ℕ} (h : IndExtQUResProof pfx0 φ pfx π s) :
    pfx0.Extends pfx := by
  induction h with
  | nil => exact DQBFPrefix.Extends.refl _
  | ax _ _ ih | res _ _ _ _ _ ih | red _ _ _ _ _ ih => exact ih
  | weakenUniv _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addUniv _ _ _)
  | weakenExist _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)
  | indExt _ _ _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)

private theorem clause_eval_congr {C : Clause V} {τ₁ τ₂ : V → Bool}
    (h : ∀ l ∈ C, τ₁ l.1 = τ₂ l.1) : C.eval τ₁ = C.eval τ₂ := by
  classical
  rw [← eval_clauseToProp, ← eval_clauseToProp]
  refine prop_eval_congr fun v hv => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
  exact h l hl

/-- Skolem-preserving soundness of repaired `IndExt QU-Res`. -/
theorem indExtQURes_preserves_skolem [DecidableEq V] {pfx0 pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (Clause V)} {s : ℕ} {σ₀ : V → (V → Bool) → Bool}
    (hproof : IndExtQUResProof pfx0 φ pfx π s)
    (hval₀ : IsValidSkolem pfx0 σ₀)
    (hsat₀ : ∀ α : V → Bool, ∀ C ∈ φ, C.eval (evalAssign pfx0 α σ₀) = true) :
    ∃ σ', IsValidSkolem pfx σ' ∧
      (∀ x ∈ pfx0.existVars, ∀ α, σ' x α = σ₀ x α) ∧
      (∀ α : V → Bool, ∀ C ∈ π ++ φ, C.eval (evalAssign pfx α σ') = true) := by
  induction hproof with
  | nil => exact ⟨σ₀, hval₀, fun _ _ _ => rfl, hsat₀⟩
  | ax _ hC ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α D hD => ?_⟩
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hsat α _ (List.mem_append_right _ hC)
    · exact hsat α D hD
  | @res pfx π s C₁ C₂ x _ hC₁ hC₂ _ _ ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α D hD => ?_⟩
    rcases List.mem_cons.1 hD with rfl | hD
    · have h1 := hsat α C₁ (List.mem_append_left _ hC₁)
      have h2 := hsat α C₂ (List.mem_append_left _ hC₂)
      simp only [Clause.eval, List.any_eq_true] at h1 h2 ⊢
      cases hx : evalAssign pfx α σ x
      · obtain ⟨l, hl, hlv⟩ := h1
        have hne : l ≠ (x, true) := by
          rintro rfl
          rw [← eval_litToProp, litToProp_true, Proposition.eval_atom_bool] at hlv
          simp [hx] at hlv
        exact ⟨l, List.mem_append_left _ (List.mem_filter.2 ⟨hl, decide_eq_true hne⟩), hlv⟩
      · obtain ⟨l, hl, hlv⟩ := h2
        have hne : l ≠ (x, false) := by
          rintro rfl
          rw [← eval_litToProp, litToProp_false, eval_neg, Proposition.eval_atom_bool] at hlv
          simp [hx] at hlv
        exact ⟨l, List.mem_append_right _ (List.mem_filter.2 ⟨hl, decide_eq_true hne⟩), hlv⟩
    · exact hsat α D hD
  | @red pfx π s C u b _ hC hu hnot hnd ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have huE : u ∉ pfx.existVars := Finset.disjoint_left.1 pfx.disjoint hu
    refine ⟨σ, hval, hagree, fun α D hD => ?_⟩
    rcases List.mem_cons.1 hD with rfl | hD
    · have h1 := hsat (Function.update α u (!b)) C (List.mem_append_left _ hC)
      simp only [Clause.eval, List.any_eq_true] at h1 ⊢
      obtain ⟨l, hl, hlv⟩ := h1
      have hne : l ≠ (u, b) := by
        rintro rfl
        rw [← eval_litToProp] at hlv
        have heu : evalAssign pfx (Function.update α u (!b)) σ u = !b := by
          simp [evalAssign_eq_ite, huE]
        cases b
        · rw [litToProp_false, eval_neg, Proposition.eval_atom_bool, heu] at hlv; simp at hlv
        · rw [litToProp_true, Proposition.eval_atom_bool, heu] at hlv; simp at hlv
      refine ⟨l, List.mem_filter.2 ⟨hl, decide_eq_true hne⟩, ?_⟩
      have hlu : l.1 ≠ u := by
        intro h
        rcases l with ⟨v, c⟩
        dsimp only at h
        subst h
        cases b <;> cases c
        · exact hne rfl
        · exact hnot hl
        · exact hnot hl
        · exact hne rfl
      have heq : evalAssign pfx α σ l.1 = evalAssign pfx (Function.update α u (!b)) σ l.1 := by
        rw [evalAssign_eq_ite, evalAssign_eq_ite]
        split_ifs with hlE
        · exact hval l.1 hlE α (Function.update α u (!b)) fun w hw => by
            have hwu : w ≠ u := fun h => hnd l hl hlE (h ▸ hw)
            simp [Function.update_of_ne hwu]
        · simp [Function.update_of_ne hlu]
      rw [← eval_litToProp] at hlv ⊢
      rw [← hlv]
      refine prop_eval_congr fun w hw => ?_
      rw [propVars_litToProp, Finset.mem_singleton] at hw
      subst hw
      exact heq
    · exact hsat α D hD
  | @weakenUniv pfx π s u _ huU huE _ _ ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, fun x hx α β h => hval x hx α β fun w hw => h w hw, hagree, fun α D hD => ?_⟩
    have heq : evalAssign (pfx.addUniv u huE) α σ = evalAssign pfx α σ := by
      funext v; rfl
    rw [heq]
    exact hsat α D hD
  | @weakenExist pfx π s x D hprev hxU hxE hD hφx hπx ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have hext0 := hprev.prefix_extends
    let σ' := Function.update σ x (fun _ => false)
    refine ⟨σ', fun y hy α β hab => ?_, fun y hy α => ?_, fun α C hC => ?_⟩
    · simp only [DQBFPrefix.addExist_existVars, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · simp [σ']
      · have hne : y ≠ x := fun h => hxE (h ▸ hy)
        simp only [σ', Function.update_of_ne hne]
        exact hval y hy α β fun u hu => hab u (by simpa [DQBFPrefix.addExist_deps_eq, hne] using hu)
    · have hne : y ≠ x := fun h => hxE (h ▸ hext0.2.1 hy)
      simp only [σ', Function.update_of_ne hne, hagree y hy α]
    · rw [← hsat α C hC]
      refine clause_eval_congr fun l hl => ?_
      have hne : l.1 ≠ x := by
        rcases List.mem_append.1 hC with h | h
        · exact hπx C h l hl
        · exact hφx C h l hl
      simp only [evalAssign_eq_ite, DQBFPrefix.addExist_existVars, Finset.mem_insert, hne, false_or,
        σ', Function.update_of_ne hne]
  | @indExt pfx π s α v y₁ y₂ hprev hvU hvE hφv hπv hαU hy₁ hy₂ ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have hext0 := hprev.prefix_extends
    let Y : Finset V := {y₁.1, y₂.1}
    have hY : ∀ y ∈ Y, y ∈ pfx.allVars := fun y hy => by
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hD_eq : indExtDepSet pfx α [y₁.negate, y₂.negate] =
        Y.biUnion pfx.depSet \ (α.map Prod.fst).toFinset := by
      ext u
      simp only [indExtDepSet_eq_sdiff, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps,
        Finset.mem_biUnion,
        Y, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨⟨l, rfl | rfl, hu⟩, hna⟩
        · exact ⟨⟨y₁.1, Or.inl rfl, by simpa [Std.Sat.Literal.negate] using hu⟩, hna⟩
        · exact ⟨⟨y₂.1, Or.inr rfl, by simpa [Std.Sat.Literal.negate] using hu⟩, hna⟩
      · rintro ⟨⟨w, rfl | rfl, hu⟩, hna⟩
        · exact ⟨⟨y₁.negate, Or.inl rfl, by simpa [Std.Sat.Literal.negate] using hu⟩, hna⟩
        · exact ⟨⟨y₂.negate, Or.inr rfl, by simpa [Std.Sat.Literal.negate] using hu⟩, hna⟩
    have hφall : ∀ L ∈ (π ++ φ).map clauseToProp, v ∉ propVars L := fun L hL hv => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hL
      obtain ⟨l, hl, hlv⟩ :=
        List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
      rcases List.mem_append.1 hC with h | h
      · exact hπv C h l hl hlv
      · exact hφv C h l hl hlv
    have hsat_lines : ∀ γ : V → Bool, ∀ L ∈ (π ++ φ).map clauseToProp,
        L.eval (evalAssign pfx γ σ) = true := fun γ L hL => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hL
      rw [eval_clauseToProp]
      exact hsat γ C hC
    obtain ⟨σ', hval', hagree', hsat', hdef'⟩ := lem_IndExt_skolem hvU hvE hY hφall
      (fun τ => !(Literal.eval τ y₁ && Literal.eval τ y₂))
      (fun τ₁ τ₂ hτ => by
        have h1 : Literal.eval τ₁ y₁ = Literal.eval τ₂ y₁ := by
          rw [← eval_litToProp, ← eval_litToProp]
          refine prop_eval_congr fun w hw => ?_
          rw [propVars_litToProp, Finset.mem_singleton] at hw
          subst hw; exact hτ _ (by simp [Y])
        have h2 : Literal.eval τ₁ y₂ = Literal.eval τ₂ y₂ := by
          rw [← eval_litToProp, ← eval_litToProp]
          refine prop_eval_congr fun w hw => ?_
          rw [propVars_litToProp, Finset.mem_singleton] at hw
          subst hw; exact hτ _ (by simp [Y])
        rw [h1, h2])
      hval hsat_lines
    have hPfxEq : pfx.addExist v (indExtDepSet pfx α [y₁.negate, y₂.negate]) hvU hvE
        (indExtDepSet_subset_univ pfx α [y₁.negate, y₂.negate]) =
        pfx.addExist v (Y.biUnion pfx.depSet \ (α.map Prod.fst).toFinset) hvU hvE
          (Finset.sdiff_subset.trans
            (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y)) := by
      congr 1
    rw [hPfxEq]
    refine ⟨σ', hval', fun y hy γ => (hagree' y (hext0.2.1 hy) γ).trans (hagree y hy γ),
      fun γ C hC => ?_⟩
    set pfx' := pfx.addExist v (Y.biUnion pfx.depSet \ (α.map Prod.fst).toFinset) hvU hvE
      (Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y))
    have hneg_or_hold : ∀ Ctail : Clause V,
        ((∀ l ∈ α, γ l.1 = l.2) → Ctail.eval (evalAssign pfx' γ σ') = true) →
        Clause.eval (evalAssign pfx' γ σ') (α.map Std.Sat.Literal.negate ++ Ctail) = true := by
      intro Ctail htail
      by_cases hα : ∀ l ∈ α, γ l.1 = l.2
      · simp only [Clause.eval, List.any_append, Bool.or_eq_true]
        exact Or.inr (htail hα)
      · push Not at hα
        obtain ⟨l, hl, hne⟩ := hα
        simp only [Clause.eval, List.any_append, Bool.or_eq_true, List.any_map, List.any_eq_true,
          Function.comp_def]
        refine Or.inl ⟨l, hl, ?_⟩
        have hnotE : l.1 ∉ pfx'.existVars := by
          have hU := hαU l hl
          simp only [pfx', DQBFPrefix.addExist_existVars, Finset.mem_insert, not_or]
          exact ⟨fun h => hvU (h ▸ hU), Finset.disjoint_left.1 pfx.disjoint hU⟩
        have hev : evalAssign pfx' γ σ' l.1 = γ l.1 := by
          simp [evalAssign_eq_ite, hnotE]
        rw [← eval_litToProp]
        rcases l with ⟨u, b⟩
        cases b
        · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true,
            Proposition.eval_atom_bool]
          dsimp only at hev hne
          rw [hev]
          cases hγu : γ u <;> simp_all
        · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false, eval_neg,
            Proposition.eval_atom_bool]
          dsimp only at hev hne
          rw [hev]
          cases hγu : γ u <;> simp_all
    have hv_eval : evalAssign pfx' γ σ' v = σ' v γ := by
      have hvE' : v ∈ pfx'.existVars := Finset.mem_insert_self v _
      simp [evalAssign_eq_ite, hvE']
    rcases List.mem_cons.1 hC with rfl | hC
    · refine hneg_or_hold _ fun hα => ?_
      have hdef := hdef' γ hα
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      rw [← eval_litToProp, ← eval_litToProp, ← eval_litToProp, litToProp_false, eval_neg,
        Proposition.eval_atom_bool, hv_eval, hdef]
      have hn1 : (litToProp y₁.negate).eval (evalAssign pfx' γ σ') =
          !(Literal.eval (evalAssign pfx' γ σ') y₁) := by
        rw [eval_litToProp, ← eval_litToProp _ y₁]
        rcases y₁ with ⟨u, b⟩
        cases b <;> simp [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
      have hn2 : (litToProp y₂.negate).eval (evalAssign pfx' γ σ') =
          !(Literal.eval (evalAssign pfx' γ σ') y₂) := by
        rw [eval_litToProp, ← eval_litToProp _ y₂]
        rcases y₂ with ⟨u, b⟩
        cases b <;> simp [Std.Sat.Literal.negate, litToProp_true, litToProp_false]
      rw [hn1, hn2]
      cases Literal.eval (evalAssign pfx' γ σ') y₁ <;>
        cases Literal.eval (evalAssign pfx' γ σ') y₂ <;> simp
    · rcases List.mem_cons.1 hC with rfl | hC
      · refine hneg_or_hold _ fun hα => ?_
        have hdef := hdef' γ hα
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
        rw [← eval_litToProp _ (v, true), litToProp_true, Proposition.eval_atom_bool, hv_eval, hdef]
        cases Literal.eval (evalAssign pfx' γ σ') y₁ <;>
          cases Literal.eval (evalAssign pfx' γ σ') y₂ <;> simp
      · rcases List.mem_cons.1 hC with rfl | hC
        · refine hneg_or_hold _ fun hα => ?_
          have hdef := hdef' γ hα
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
          rw [← eval_litToProp _ (v, true), litToProp_true, Proposition.eval_atom_bool,
            hv_eval, hdef]
          cases Literal.eval (evalAssign pfx' γ σ') y₁ <;>
            cases Literal.eval (evalAssign pfx' γ σ') y₂ <;> simp
        · have := hsat' γ (clauseToProp C) (List.mem_map_of_mem hC)
          rwa [eval_clauseToProp] at this

/-- **Soundness of repaired `IndExt QU-Res`**: no true S-form DQBF is refutable. -/
theorem indExtQURes_sound [DecidableEq V] {pfx0 : DQBFPrefix V} {φ : CNF V}
    (href : IndExtQUResRefutes pfx0 φ) : ¬ DQBFTrueCNF pfx0 φ := by
  rintro ⟨σ₀, hval₀, hsat₀⟩
  obtain ⟨pfx, π, s, hproof, hnil⟩ := href
  obtain ⟨σ', _, _, hsat'⟩ := indExtQURes_preserves_skolem hproof hval₀
    (fun α C hC => (CNF.eval_eq_true_iff _ _).1 (hsat₀ α) C hC)
  have := hsat' (fun _ => false) [] (List.mem_append_left _ hnil)
  simp [Clause.eval] at this

/-! ### 3. Theorem 3 (`⇐`, `mainlncs.tex:954`): `IndExtFrege + ∀red` p-simulates `IndExt QU-Res` -/

private theorem sch_nand_c1 :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 4))
        (propIff (.atom 1) (.or (.atom 2) (.or (.atom 3) .falsum))))
      (.or (Proposition.neg (.atom 0))
        (.or (.atom 1) (.or (Proposition.neg (.atom 2)) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_nand_c2 :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 4))
        (propIff (.atom 1) (.or (.atom 2) (.or (.atom 3) .falsum))))
      (.or (Proposition.neg (.atom 0))
        (.or (.atom 1) (.or (Proposition.neg (.atom 3)) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_nand_c3 :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 4))
        (propIff (.atom 1) (.or (.atom 2) (.or (.atom 3) .falsum))))
      (.or (Proposition.neg (.atom 0))
        (.or (Proposition.neg (.atom 1)) (.or (.atom 2) (.or (.atom 3) .falsum))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

private theorem sch_lit_neg_neg :
    IsTautology (Proposition.imp
      (.or (.atom (0 : Fin 3))
        (.or (.atom 1) (.or (Proposition.neg (Proposition.neg (.atom 2))) .falsum)))
      (.or (.atom 0) (.or (.atom 1) (.or (.atom 2) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_neg_conj_split :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (.and (.atom (0 : Fin 3)) (.atom 1))) (.atom 2))
      (.or (Proposition.neg (.atom 0)) (.or (Proposition.neg (.atom 1)) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_or_mono_right :
    IsTautology (Proposition.imp
      (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.or (.atom 2) (.atom 0)) (.or (.atom 2) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_neg_verum_or :
    IsTautology (Proposition.imp
      (.or (Proposition.neg Proposition.verum) (.atom (0 : Fin 1))) (.atom 0)) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_or_dne_left :
    IsTautology (Proposition.imp
      (.or (Proposition.neg (Proposition.neg (.atom (0 : Fin 2)))) (.atom 1))
      (.or (.atom 0) (.atom 1))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_imp_trans :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

/-- From `¬(⋀ α) ∨ clauseToProp C`, derive `clauseToProp (α.map negate ++ C)` in `O(|α| + 1)`
Frege steps and `O(|α| + |C| + 1)` max formula size. -/
private theorem frege_neg_conj_to_clause :
    ∃ k B : ℕ, ∀ {V : Type*} (α C : List (Literal V)) (Γ : List (Proposition V)),
      FregeBounded Γ
        (.imp (.or (Proposition.neg (propConj (α.map litToProp))) (clauseToProp C))
          (clauseToProp (α.map Std.Sat.Literal.negate ++ C)))
        (k * (α.length + 1)) (B * (α.length + C.length + 1)) := by
  obtain ⟨n1, B1, h1⟩ := frege_taut3 _ sch_neg_conj_split
  obtain ⟨n2, B2, h2⟩ := frege_taut3 _ sch_or_mono_right
  obtain ⟨n3, B3, h3⟩ := frege_taut1 _ sch_neg_verum_or
  obtain ⟨n4, B4, h4⟩ := frege_taut2 _ sch_or_dne_left
  obtain ⟨nT, BT, hT⟩ := frege_taut3 _ sch_imp_trans
  refine ⟨n1 + n2 + n3 + n4 + 2 * nT + 10, 24 * (B1 + B2 + B3 + B4 + BT + 10),
    fun {V} α C Γ => ?_⟩
  induction α with
  | nil =>
    simp only [List.map_nil, List.nil_append, propConj_nil, List.length_nil]
    have hszC : propSize (clauseToProp C) ≤ 4 * C.length + 1 := propSize_clauseToProp_le C
    have hM := h3 Γ (clauseToProp C)
    change FregeBounded Γ (.imp (.or (Proposition.neg Proposition.verum) (clauseToProp C))
      (clauseToProp C)) _ _ at hM
    refine hM.mono (fun _ h => h) (by omega) (by nlinarith)
  | cons l rest ih =>
    simp only [List.map_cons, List.cons_append, propConj_cons, clauseToProp_cons, List.length_cons]
    have hszl : propSize (litToProp l) ≤ 3 := propSize_litToProp_le l
    have hszr : propSize (propConj (rest.map litToProp)) ≤ 4 * rest.length + 3 :=
      propSize_propConj_litToProp_le rest
    have hszC : propSize (clauseToProp C) ≤ 4 * C.length + 1 := propSize_clauseToProp_le C
    have hszRC : propSize (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)) ≤
        4 * (rest.length + C.length) + 1 := by
      have := propSize_clauseToProp_le (rest.map Std.Sat.Literal.negate ++ C)
      simp only [List.length_append, List.length_map] at this; exact this
    set M := 8 * (rest.length + C.length + 2)
    have hM_def : M = 8 * (rest.length + C.length + 2) := rfl
    have hs1 := h1 Γ (litToProp l) (propConj (rest.map litToProp)) (clauseToProp C)
    change FregeBounded Γ (.imp (.or (Proposition.neg (.and (litToProp l)
      (propConj (rest.map litToProp)))) (clauseToProp C))
      (.or (Proposition.neg (litToProp l))
        (.or (Proposition.neg (propConj (rest.map litToProp))) (clauseToProp C)))) _ _ at hs1
    have hs1_sz : max (propSize (litToProp l))
        (max (propSize (propConj (rest.map litToProp))) (propSize (clauseToProp C))) ≤ M :=
      max_le (by omega) (max_le (by omega) (by omega))
    have hs2a := h2 Γ (.or (Proposition.neg (propConj (rest.map litToProp))) (clauseToProp C))
      (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)) (Proposition.neg (litToProp l))
    change FregeBounded Γ (.imp
      (.imp (.or (Proposition.neg (propConj (rest.map litToProp))) (clauseToProp C))
        (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)))
      (.imp (.or (Proposition.neg (litToProp l))
          (.or (Proposition.neg (propConj (rest.map litToProp))) (clauseToProp C)))
        (.or (Proposition.neg (litToProp l))
          (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))))) _ _ at hs2a
    have hs2_sz : max (propSize (.or (Proposition.neg (propConj (rest.map litToProp)))
        (clauseToProp C))) (max (propSize (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)))
        (propSize (Proposition.neg (litToProp l)))) ≤ M := by
      refine max_le ?_ (max_le (by omega) ?_)
      · simp only [propSize_or, propSize_imp, propSize_bot]; omega
      · simp only [propSize_imp, propSize_bot]; omega
    have hs2 := hs2a.mp ih
    set A0 := Proposition.or (Proposition.neg (Proposition.and (litToProp l)
      (propConj (rest.map litToProp)))) (clauseToProp C)
    set A1 := Proposition.or (Proposition.neg (litToProp l))
      (.or (Proposition.neg (propConj (rest.map litToProp))) (clauseToProp C))
    set A2 := Proposition.or (Proposition.neg (litToProp l))
      (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))
    have hszA0 : propSize A0 ≤ 2 * M := by
      simp only [A0, propSize_or, propSize_imp, propSize_and, propSize_bot]; omega
    have hszA1 : propSize A1 ≤ 2 * M := by
      simp only [A1, propSize_or, propSize_imp, propSize_bot]; omega
    have hszA2 : propSize A2 ≤ 2 * M := by
      simp only [A2, propSize_or, propSize_imp, propSize_bot]; omega
    have hT12_raw := hT Γ A0 A1 A2
    change FregeBounded Γ (.imp (.imp A0 A1) (.imp (.imp A1 A2) (.imp A0 A2))) _ _ at hT12_raw
    have h12 := (hT12_raw.mp hs1).mp hs2
    have hT12_sz : max (propSize A0) (max (propSize A1) (propSize A2)) ≤ 2 * M :=
      max_le hszA0 (max_le hszA1 hszA2)
    set BB := 24 * (B1 + B2 + B3 + B4 + BT + 10)
    have hM_ge : 16 ≤ M := by rw [hM_def]; omega
    have h16M : 16 * M ≤ BB * (rest.length + 1 + C.length + 1) := by
      have h1 : 16 * M = 128 * (rest.length + C.length + 2) := by rw [hM_def]; omega
      rw [h1]
      exact Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
    have h12_flat : FregeBounded Γ (.imp A0 A2)
        (nT + n1 + n2 + (n1 + n2 + n3 + n4 + 2 * nT + 10) * (rest.length + 1) + 4)
        (BB * (rest.length + 1 + C.length + 1)) := by
      refine h12.mono (fun _ h => h) (by omega) ?_
      have hB1 : max (propSize (litToProp l))
          (max (propSize (propConj (rest.map litToProp))) (propSize (clauseToProp C))) * B1 ≤
          BB * (rest.length + 1 + C.length + 1) := by
        calc _ ≤ M * B1 := Nat.mul_le_mul_right B1 hs1_sz
          _ = (8 * B1) * (rest.length + C.length + 2) := by rw [hM_def, Nat.mul_right_comm]
          _ ≤ BB * (rest.length + 1 + C.length + 1) :=
              Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
      have hB2 : max (propSize (.or (Proposition.neg (propConj (rest.map litToProp)))
          (clauseToProp C))) (max (propSize (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)))
          (propSize (Proposition.neg (litToProp l)))) * B2 ≤
          BB * (rest.length + 1 + C.length + 1) := by
        calc _ ≤ M * B2 := Nat.mul_le_mul_right B2 hs2_sz
          _ = (8 * B2) * (rest.length + C.length + 2) := by rw [hM_def, Nat.mul_right_comm]
          _ ≤ BB * (rest.length + 1 + C.length + 1) :=
              Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
      have hBT : max (propSize A0) (max (propSize A1) (propSize A2)) * BT ≤
          BB * (rest.length + 1 + C.length + 1) := by
        calc _ ≤ (2 * M) * BT := Nat.mul_le_mul_right BT hT12_sz
          _ = (16 * BT) * (rest.length + C.length + 2) := by
              rw [hM_def, ← Nat.mul_assoc, show 2 * 8 = 16 from rfl, Nat.mul_right_comm]
          _ ≤ BB * (rest.length + 1 + C.length + 1) :=
              Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
      have hBB_mon : 24 * (B1 + B2 + B3 + B4 + BT + 10) * (rest.length + C.length + 1) ≤
          BB * (rest.length + 1 + C.length + 1) := Nat.mul_le_mul_left _ (by omega)
      repeat' apply max_le
      all_goals
        first
        | exact hBT
        | exact hB1
        | exact hB2
        | exact hBB_mon
        | (simp only [propSize_imp]; omega)
    rcases l with ⟨u, b⟩
    cases b
    · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true]
      have hA2_eq : A2 = Proposition.or (Proposition.neg (Proposition.neg (.atom u)))
          (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)) := by
        simp [A2, litToProp_false]
      have hA0_eq : A0 = Proposition.or (Proposition.neg (.and (Proposition.neg (.atom u))
          (propConj (rest.map litToProp)))) (clauseToProp C) := by
        simp [A0, litToProp_false]
      have hdne := h4 Γ (.atom u) (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))
      change FregeBounded Γ (.imp
        (.or (Proposition.neg (Proposition.neg (.atom u)))
          (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)))
        (.or (.atom u) (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)))) _ _ at hdne
      rw [← hA2_eq] at hdne
      have hdne_sz : max (propSize (.atom u))
          (propSize (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))) ≤ M :=
        max_le (by simp; omega) (by omega)
      set A3 := Proposition.or (.atom u) (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))
      have hszA3 : propSize A3 ≤ 2 * M := by simp only [A3, propSize_or, propSize_atom]; omega
      have hT23_raw := hT Γ A0 A2 A3
      change FregeBounded Γ (.imp (.imp A0 A2) (.imp (.imp A2 A3) (.imp A0 A3))) _ _ at hT23_raw
      have hfin := (hT23_raw.mp h12_flat).mp hdne
      have hT23_sz : max (propSize A0) (max (propSize A2) (propSize A3)) * BT ≤ 2 * M * BT :=
        Nat.mul_le_mul_right BT (max_le hszA0 (max_le hszA2 hszA3))
      have hB4 : max (propSize (.atom u))
          (propSize (clauseToProp (rest.map Std.Sat.Literal.negate ++ C))) * B4 ≤ M * B4 :=
        Nat.mul_le_mul_right B4 hdne_sz
      have hM_le : 2 * M * BT ≤ BB * (rest.length + 1 + C.length + 1) := by
        have h1 : 2 * M * BT = (16 * BT) * (rest.length + C.length + 2) := by
          rw [hM_def, ← Nat.mul_assoc, show 2 * 8 = 16 from rfl, Nat.mul_right_comm]
        rw [h1]
        exact Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
      have hM4_le : M * B4 ≤ BB * (rest.length + 1 + C.length + 1) := by
        have h1 : M * B4 = (8 * B4) * (rest.length + C.length + 2) := by
          rw [hM_def, Nat.mul_right_comm]
        rw [h1]
        exact Nat.mul_le_mul (by dsimp only [BB]; omega) (by omega)
      have hgoal_eq : FregeBounded Γ (.imp A0 A3)
          ((n1 + n2 + n3 + n4 + 2 * nT + 10) * (rest.length + 1 + 1))
          (BB * (rest.length + 1 + C.length + 1)) := by
        refine hfin.mono (fun _ h => h) ?_ ?_
        · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
        · refine max_le (max_le (max_le (max_le (hT23_sz.trans hM_le) le_rfl)
            (by simp only [propSize_imp]; omega)) (hB4.trans hM4_le))
            (by simp only [propSize_imp]; omega)
      simpa [hA0_eq, A3] using hgoal_eq
    · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false]
      have hA0_eq : A0 = Proposition.or (Proposition.neg (.and (.atom u)
          (propConj (rest.map litToProp)))) (clauseToProp C) := by
        simp [A0, litToProp_true]
      have hA2_eq : A2 = Proposition.or (Proposition.neg (.atom u))
          (clauseToProp (rest.map Std.Sat.Literal.negate ++ C)) := by
        simp [A2, litToProp_true]
      have hgoal_eq : FregeBounded Γ (.imp A0 A2)
          ((n1 + n2 + n3 + n4 + 2 * nT + 10) * (rest.length + 1 + 1))
          (BB * (rest.length + 1 + C.length + 1)) := by
        refine h12_flat.mono (fun _ h => h) ?_ le_rfl
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
      simpa [hA0_eq, hA2_eq] using hgoal_eq

/-- From `indExtOrFormula α v [y₁.negate, y₂.negate]`, derive the three NAND clauses
`indExtNandClause1/2/3 α v y₁ y₂` in `O(|α| + 1)` Frege steps. -/
private theorem frege_nand_clauses_of_indExt :
    ∃ k B : ℕ, ∀ {V : Type*} (α : List (Literal V)) (v : V) (y₁ y₂ : Literal V)
      (Γ : List (Proposition V)),
      indExtOrFormula α v [y₁.negate, y₂.negate] ∈ Γ →
      FregeBounded Γ (clauseToProp (indExtNandClause1 α v y₁))
        (k * (α.length + 1)) (B * (α.length + 1)) ∧
      FregeBounded Γ (clauseToProp (indExtNandClause2 α v y₂))
        (k * (α.length + 1)) (B * (α.length + 1)) ∧
      FregeBounded Γ (clauseToProp (indExtNandClause3 α v y₁ y₂))
        (k * (α.length + 1)) (B * (α.length + 1)) := by
  obtain ⟨nc1, Bc1, hc1⟩ := frege_taut4 _ sch_nand_c1
  obtain ⟨nc2, Bc2, hc2⟩ := frege_taut4 _ sch_nand_c2
  obtain ⟨nc3, Bc3, hc3⟩ := frege_taut4 _ sch_nand_c3
  obtain ⟨ndne, Bdne, hdne⟩ := frege_taut3 _ sch_lit_neg_neg
  obtain ⟨kN, BN, hN⟩ := frege_neg_conj_to_clause
  refine ⟨nc1 + nc2 + nc3 + ndne + kN + 20, 24 * (Bc1 + Bc2 + Bc3 + Bdne + BN + 12),
    fun {V} α v y₁ y₂ Γ hmem => ?_⟩
  have hhyp : FregeBounded Γ (indExtOrFormula α v [y₁.negate, y₂.negate]) 1
      (10 * (α.length + 4)) := by
    have hsz := propSize_indExtOrFormula_le α v [y₁.negate, y₂.negate]
    simp only [List.length_cons, List.length_nil] at hsz
    exact (FregeBounded.hyp hmem).mono (fun _ h => h) le_rfl (by omega)
  have hdef_eq : indExtOrFormula α v [y₁.negate, y₂.negate] =
      .imp (propConj (α.map litToProp))
        (propIff (.atom v) (.or (litToProp y₁.negate) (.or (litToProp y₂.negate) .falsum))) := by
    simp only [indExtOrFormula_eq_imp, List.map_cons, List.map_nil, propDisj_cons, propDisj_nil]
  rw [hdef_eq] at hhyp
  set M := 4 * α.length + 4
  have hM_def : M = 4 * α.length + 4 := rfl
  have hszα : propSize (propConj (α.map litToProp)) ≤ M := by
    have := propSize_propConj_litToProp_le α; omega
  have hszy1 : propSize (litToProp y₁.negate) ≤ M := (propSize_litToProp_le _).trans (by omega)
  have hszy2 : propSize (litToProp y₂.negate) ≤ M := (propSize_litToProp_le _).trans (by omega)
  have hmx4 : max (max (propSize (propConj (α.map litToProp))) (propSize (.atom v)))
      (max (propSize (litToProp y₁.negate)) (propSize (litToProp y₂.negate))) ≤ M :=
    max_le (max_le hszα (by simp; omega)) (max_le hszy1 hszy2)
  -- Clause 1: `¬α ∨ v ∨ y₁`
  have hc1_step := hc1 Γ (propConj (α.map litToProp)) (.atom v)
    (litToProp y₁.negate) (litToProp y₂.negate)
  change FregeBounded Γ (.imp (.imp (propConj (α.map litToProp))
    (propIff (.atom v) (.or (litToProp y₁.negate) (.or (litToProp y₂.negate) .falsum))))
    (.or (Proposition.neg (propConj (α.map litToProp)))
      (.or (.atom v) (.or (Proposition.neg (litToProp y₁.negate)) .falsum)))) _ _ at hc1_step
  have hc1_raw := hc1_step.mp hhyp
  have hBc1 : max (max (propSize (propConj (α.map litToProp))) (propSize (.atom v)))
      (max (propSize (litToProp y₁.negate)) (propSize (litToProp y₂.negate))) * Bc1 ≤ M * Bc1 :=
    Nat.mul_le_mul_right Bc1 hmx4
  have hc1_norm : FregeBounded Γ
      (.or (Proposition.neg (propConj (α.map litToProp))) (clauseToProp [(v, true), y₁]))
      (nc1 + ndne + 4) ((Bc1 + 2 * Bdne + 12) * M) := by
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_true]
    have h12M : 12 * M ≤ (Bc1 + 2 * Bdne + 12) * M := Nat.mul_le_mul_right M (by omega)
    have hBc1M : M * Bc1 ≤ (Bc1 + 2 * Bdne + 12) * M := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
    have hBdM : 2 * M * Bdne ≤ (Bc1 + 2 * Bdne + 12) * M := by
      rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right M (by omega)
    rcases y₁ with ⟨u1, b1⟩
    cases b1
    · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true, litToProp_false]
        at hc1_raw hBc1 ⊢
      exact hc1_raw.mono (fun _ h => h) (by omega)
        (max_le (max_le (hBc1.trans hBc1M) (by omega))
          (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
                propSize_falsum, propSize_bot]; omega))
    · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false, litToProp_true]
        at hc1_raw hBc1 ⊢
      have hd := hdne Γ (Proposition.neg (propConj (α.map litToProp))) (.atom v) (.atom u1)
      change FregeBounded Γ (.imp
        (.or (Proposition.neg (propConj (α.map litToProp)))
          (.or (.atom v) (.or (Proposition.neg (Proposition.neg (.atom u1))) .falsum)))
        (.or (Proposition.neg (propConj (α.map litToProp)))
          (.or (.atom v) (.or (.atom u1) .falsum)))) _ _ at hd
      have hBd : max (propSize (Proposition.neg (propConj (α.map litToProp))))
          (max (propSize (.atom v)) (propSize (.atom u1))) * Bdne ≤ (2 * M) * Bdne :=
        Nat.mul_le_mul_right Bdne (max_le
          (by simp only [Proposition.neg, propSize_imp, propSize_bot]; omega)
          (max_le (by simp; omega) (by simp; omega)))
      refine (hd.mp hc1_raw).mono (fun _ h => h) (by omega) ?_
      refine max_le (max_le (hBd.trans hBdM) (max_le (max_le (hBc1.trans hBc1M) (by omega))
        (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
              propSize_falsum, propSize_bot]; omega)))
        (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
              propSize_falsum, propSize_bot]; omega)
  have h1 : FregeBounded Γ (clauseToProp (indExtNandClause1 α v y₁))
      ((nc1 + nc2 + nc3 + ndne + kN + 20) * (α.length + 1))
      (24 * (Bc1 + Bc2 + Bc3 + Bdne + BN + 12) * (α.length + 1)) := by
    refine ((hN α [(v, true), y₁] Γ).mp hc1_norm).mono (fun _ h => h) ?_ ?_
    · have hle : nc1 + nc2 + nc3 + ndne + 20 ≤ (nc1 + nc2 + nc3 + ndne + 20) * (α.length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rw [show nc1 + nc2 + nc3 + ndne + kN + 20 = kN + (nc1 + nc2 + nc3 + ndne + 20) by omega,
        Nat.add_mul]
      omega
    · have hszC1 : propSize (clauseToProp (α.map Std.Sat.Literal.negate ++ [(v, true), y₁])) ≤
          4 * (α.length + 2) + 1 := by
        have := propSize_clauseToProp_le (α.map Std.Sat.Literal.negate ++ [(v, true), y₁])
        simpa using this
      exact max_le (max_le (by simp; nlinarith) (by nlinarith)) (by nlinarith)
  refine ⟨h1, ?_, ?_⟩
  · -- Clause 2: `¬α ∨ v ∨ y₂`
    have hc2_step := hc2 Γ (propConj (α.map litToProp)) (.atom v)
      (litToProp y₁.negate) (litToProp y₂.negate)
    change FregeBounded Γ (.imp (.imp (propConj (α.map litToProp))
      (propIff (.atom v) (.or (litToProp y₁.negate) (.or (litToProp y₂.negate) .falsum))))
      (.or (Proposition.neg (propConj (α.map litToProp)))
        (.or (.atom v) (.or (Proposition.neg (litToProp y₂.negate)) .falsum)))) _ _ at hc2_step
    have hc2_raw := hc2_step.mp hhyp
    have hBc2 : max (max (propSize (propConj (α.map litToProp))) (propSize (.atom v)))
        (max (propSize (litToProp y₁.negate)) (propSize (litToProp y₂.negate))) * Bc2 ≤ M * Bc2 :=
      Nat.mul_le_mul_right Bc2 hmx4
    have hc2_norm : FregeBounded Γ
        (.or (Proposition.neg (propConj (α.map litToProp))) (clauseToProp [(v, true), y₂]))
        (nc2 + ndne + 4) ((Bc2 + 2 * Bdne + 12) * M) := by
      simp only [clauseToProp_cons, clauseToProp_nil, litToProp_true]
      have h12M : 12 * M ≤ (Bc2 + 2 * Bdne + 12) * M := Nat.mul_le_mul_right M (by omega)
      have hBc2M : M * Bc2 ≤ (Bc2 + 2 * Bdne + 12) * M := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by omega)
      have hBdM : 2 * M * Bdne ≤ (Bc2 + 2 * Bdne + 12) * M := by
        rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right M (by omega)
      rcases y₂ with ⟨u2, b2⟩
      cases b2
      · simp only [Std.Sat.Literal.negate, Bool.not_false, litToProp_true, litToProp_false]
          at hc2_raw hBc2 ⊢
        exact hc2_raw.mono (fun _ h => h) (by omega)
          (max_le (max_le (hBc2.trans hBc2M) (by omega))
            (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
                  propSize_falsum, propSize_bot]; omega))
      · simp only [Std.Sat.Literal.negate, Bool.not_true, litToProp_false, litToProp_true]
          at hc2_raw hBc2 ⊢
        have hd := hdne Γ (Proposition.neg (propConj (α.map litToProp))) (.atom v) (.atom u2)
        change FregeBounded Γ (.imp
          (.or (Proposition.neg (propConj (α.map litToProp)))
            (.or (.atom v) (.or (Proposition.neg (Proposition.neg (.atom u2))) .falsum)))
          (.or (Proposition.neg (propConj (α.map litToProp)))
            (.or (.atom v) (.or (.atom u2) .falsum)))) _ _ at hd
        have hBd : max (propSize (Proposition.neg (propConj (α.map litToProp))))
            (max (propSize (.atom v)) (propSize (.atom u2))) * Bdne ≤ (2 * M) * Bdne :=
          Nat.mul_le_mul_right Bdne (max_le
            (by simp only [Proposition.neg, propSize_imp, propSize_bot]; omega)
            (max_le (by simp; omega) (by simp; omega)))
        refine (hd.mp hc2_raw).mono (fun _ h => h) (by omega) ?_
        refine max_le (max_le (hBd.trans hBdM) (max_le (max_le (hBc2.trans hBc2M) (by omega))
          (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
                propSize_falsum, propSize_bot]; omega)))
          (by simp only [Proposition.neg, propSize_or, propSize_imp, propSize_atom,
                propSize_falsum, propSize_bot]; omega)
    refine ((hN α [(v, true), y₂] Γ).mp hc2_norm).mono (fun _ h => h)
      (by
        have hle : nc1 + nc2 + nc3 + ndne + 20 ≤ (nc1 + nc2 + nc3 + ndne + 20) * (α.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [show nc1 + nc2 + nc3 + ndne + kN + 20 = kN + (nc1 + nc2 + nc3 + ndne + 20) by omega,
          Nat.add_mul]
        omega) ?_
    have hszC2 : propSize (clauseToProp (α.map Std.Sat.Literal.negate ++ [(v, true), y₂])) ≤
        4 * (α.length + 2) + 1 := by
      have := propSize_clauseToProp_le (α.map Std.Sat.Literal.negate ++ [(v, true), y₂])
      simpa using this
    exact max_le (max_le (by simp; nlinarith) (by nlinarith)) (by nlinarith)
  · -- Clause 3: `¬α ∨ ¬v ∨ ¬y₁ ∨ ¬y₂`
    have hc3_step := hc3 Γ (propConj (α.map litToProp)) (.atom v)
      (litToProp y₁.negate) (litToProp y₂.negate)
    change FregeBounded Γ (.imp (.imp (propConj (α.map litToProp))
      (propIff (.atom v) (.or (litToProp y₁.negate) (.or (litToProp y₂.negate) .falsum))))
      (.or (Proposition.neg (propConj (α.map litToProp)))
        (.or (Proposition.neg (.atom v))
          (.or (litToProp y₁.negate) (.or (litToProp y₂.negate) .falsum))))) _ _ at hc3_step
    have hc3_raw := hc3_step.mp hhyp
    have hBc3 : max (max (propSize (propConj (α.map litToProp))) (propSize (.atom v)))
        (max (propSize (litToProp y₁.negate)) (propSize (litToProp y₂.negate))) * Bc3 ≤ M * Bc3 :=
      Nat.mul_le_mul_right Bc3 hmx4
    have hc3_eq : Proposition.or (Proposition.neg (propConj (α.map litToProp)))
        (.or (Proposition.neg (.atom v)) (.or (litToProp y₁.negate)
          (.or (litToProp y₂.negate) .falsum))) =
        .or (Proposition.neg (propConj (α.map litToProp)))
          (clauseToProp [(v, false), y₁.negate, y₂.negate]) := by
      simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false]
    rw [hc3_eq] at hc3_raw
    refine ((hN α [(v, false), y₁.negate, y₂.negate] Γ).mp hc3_raw).mono
      (fun _ h => h) (by
        have hle : nc1 + nc2 + nc3 + ndne + 20 ≤ (nc1 + nc2 + nc3 + ndne + 20) * (α.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [show nc1 + nc2 + nc3 + ndne + kN + 20 = kN + (nc1 + nc2 + nc3 + ndne + 20) by omega,
          Nat.add_mul]
        omega) ?_
    have hszC3 : propSize (clauseToProp
        (α.map Std.Sat.Literal.negate ++ [(v, false), y₁.negate, y₂.negate])) ≤
        4 * (α.length + 3) + 1 := by
      have := propSize_clauseToProp_le
        (α.map Std.Sat.Literal.negate ++ [(v, false), y₁.negate, y₂.negate])
      simpa using this
    exact max_le (max_le (by simp; nlinarith)
      (max_le (max_le (by nlinarith) (by nlinarith))
        (by simp only [propSize_or, propSize_imp, propSize_bot, propSize_falsum, clauseToProp_cons,
              clauseToProp_nil, litToProp_false, propSize_atom]; nlinarith))) (by nlinarith)

/-- **Theorem 3 (`⇐`, `mainlncs.tex:954`)**: `IndExtFrege + ∀red` p-simulates repaired
`IndExt QU-Res` in `O(W * (s + 1))` steps and `O(W)` max formula size, where
`W = indExtQUResMaxWidth π + 1`. -/
theorem indExtFrege_psim_indExtQURes :
    ∃ k B : ℕ, ∀ {pfx0 pfx : DQBFPrefix ℕ} {φ : CNF ℕ} {π : List (Clause ℕ)} {s : ℕ},
      (∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ pfx0.allVars) →
      IndExtQUResProof pfx0 φ pfx π s → [] ∈ π →
      let W := indExtQUResMaxWidth π + 1
      ∃ L s',
        s' ≤ k * W * (s + 1) ∧
        IndExtFregeProof pfx0 (φ.map clauseToProp) pfx L s' ∧
        Proposition.falsum ∈ L ∧
        ∀ A ∈ L, propSize A ≤ B * W := by
  obtain ⟨kR, BR, hR⟩ := IndExtGrows.addForallRedClause (V := ℕ)
  obtain ⟨cRes, BRes, hRes⟩ := frege_clause_res (V := ℕ)
  obtain ⟨kN, BN, hN⟩ := frege_nand_clauses_of_indExt
  let k := 3 * (kR + cRes + 3 * kN + 10)
  let B := 3 * (BR + BRes + BN + 40)
  refine ⟨k, B, fun {pfx0 pfx φ π s} hφ hproof hnil => ?_⟩
  set W := indExtQUResMaxWidth π + 1
  have hW1 : 1 ≤ W := by omega
  have hφ_vars : VarsInPrefix pfx0 (φ.map clauseToProp) := by
    intro A hA v hv
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hv))
    exact hφ C hC l hl
  have hsim : ∀ {pfx' π' s'}, IndExtQUResProof pfx0 φ pfx' π' s' →
      (∀ C ∈ π', C.length ≤ W) →
      ∃ L, IndExtGrows pfx0 (φ.map clauseToProp) pfx0 [] pfx' L (k * W * s') (B * W) ∧
        (∀ C ∈ π', clauseToProp C ∈ L) ∧ (∀ C ∈ π', ∀ l ∈ C, l.1 ∈ pfx'.allVars) := by
    intro pfx' π' s' hp
    induction hp with
    | nil =>
      intro _
      exact ⟨[], IndExtGrows.refl.mono (by simp) (by omega),
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
    | @ax pfx1 π1 s1 C hprev hC ih =>
      intro hlen
      have hC_len : C.length ≤ W := hlen C List.mem_cons_self
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have hCv : propVars (clauseToProp C) ⊆ pfx1.allVars :=
        (hφ_vars (clauseToProp C) (List.mem_map_of_mem hC)).trans
          (Finset.union_subset_union hprev.prefix_extends.1 hprev.prefix_extends.2.1)
      have hg₂ := IndExtGrows.addAxiom (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) (List.mem_map_of_mem hC) hCv
      have hszC : propSize (clauseToProp C) ≤ 4 * W + 1 :=
        (propSize_clauseToProp_le C).trans (by omega)
      refine ⟨clauseToProp C :: L₁, (hg₁.trans hg₂).mono (by dsimp only [k]; nlinarith)
        (max_le le_rfl (by dsimp only [B]; nlinarith)), fun D hD => ?_, fun D hD => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem₁ D hD)
      · rcases List.mem_cons.1 hD with rfl | hD
        · intro l hl
          exact (Finset.union_subset_union hprev.prefix_extends.1 hprev.prefix_extends.2.1)
            (hφ D hC l hl)
        · exact hvars₁ D hD
    | @res pfx1 π1 s1 C₁ C₂ x hprev hC₁ hC₂ hx1 hx2 ih =>
      intro hlen
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have h1len : C₁.length ≤ W := hlen C₁ (List.mem_cons_of_mem _ hC₁)
      have h2len : C₂.length ≤ W := hlen C₂ (List.mem_cons_of_mem _ hC₂)
      have hC₁v : propVars (clauseToProp C₁) ⊆ pfx1.allVars := fun v hv => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₁ hv))
        exact hvars₁ C₁ hC₁ l hl
      have hC₂v : propVars (clauseToProp C₂) ⊆ pfx1.allVars := fun v hv => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C₂ hv))
        exact hvars₁ C₂ hC₂ l hl
      have hres_vars : ∀ l ∈ C₁.resolvent C₂ x, l.1 ∈ pfx1.allVars := fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact hvars₁ C₁ hC₁ l (List.mem_filter.1 h).1
        · exact hvars₁ C₂ hC₂ l (List.mem_filter.1 h).1
      have hRv : propVars (clauseToProp (C₁.resolvent C₂ x)) ⊆ pfx1.allVars := fun v hv => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset _ hv))
        exact hres_vars l hl
      have hFB' := hRes [clauseToProp C₁, clauseToProp C₂] C₁ C₂ x List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨L₂, hg₂, hRin⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx1) (L₁ := L₁)
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hmem₁ C₁ hC₁
          · rw [List.mem_singleton.1 hδ]; exact hmem₁ C₂ hC₂)
        (fun δ hδ => by
          rcases List.mem_cons.1 hδ with rfl | hδ
          · exact hC₁v
          · rw [List.mem_singleton.1 hδ]; exact hC₂v)
        hRv hFB'
      refine ⟨L₂, (hg₁.trans hg₂).mono ?_ ?_, fun D hD => ?_, fun D hD => ?_⟩
      · dsimp only [k]; nlinarith
      · exact max_le le_rfl (by dsimp only [B]; nlinarith)
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hRin
        · exact hg₂.subset (hmem₁ D hD)
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hres_vars
        · exact hvars₁ D hD
    | @red pfx1 π1 s1 C u b hprev hC hu hnot hnd ih =>
      intro hlen
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih fun D hD => hlen D (List.mem_cons_of_mem _ hD)
      have hClen : C.length ≤ W := hlen C (List.mem_cons_of_mem _ hC)
      obtain ⟨L₂, hg₂, hred_in⟩ := hR (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx1)
        (L₁ := L₁) C u b (hmem₁ C hC) hu hnot (hvars₁ C hC) hnd
      refine ⟨L₂, (hg₁.trans hg₂).mono (by dsimp only [k]; nlinarith)
        (max_le le_rfl (by dsimp only [B]; nlinarith)), fun D hD => ?_, fun D hD => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hred_in
        · exact hg₂.subset (hmem₁ D hD)
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact fun l hl => hvars₁ C hC l (List.mem_filter.1 hl).1
        · exact hvars₁ D hD
    | @weakenUniv pfx1 π1 s1 u hprev huU huE _ _ ih =>
      intro hlen
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih hlen
      have hu : u ∉ pfx1.allVars := fun h => by
        rcases Finset.mem_union.1 h with hU | hE
        · exact huU hU
        · exact huE hE
      have hL₁v : VarsInPrefix pfx1 L₁ :=
        hg₁.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      have hg₂ := IndExtGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) hφ_vars hL₁v hprev.prefix_extends hu
      refine ⟨L₁, (hg₁.trans hg₂).mono (by dsimp only [k]; nlinarith) (max_le le_rfl (by omega)),
        hmem₁, fun D hD l hl =>
          (Finset.union_subset_union (DQBFPrefix.extends_addUniv pfx1 u huE).1
            (DQBFPrefix.extends_addUniv pfx1 u huE).2.1) (hvars₁ D hD l hl)⟩
    | @weakenExist pfx1 π1 s1 x D hprev hxU hxE hD _ _ ih =>
      intro hlen
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih hlen
      have hx : x ∉ pfx1.allVars := fun h => by
        rcases Finset.mem_union.1 h with hU | hE
        · exact hxU hU
        · exact hxE hE
      have hL₁v : VarsInPrefix pfx1 L₁ :=
        hg₁.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      have hg₂ := IndExtGrows.addWeakenExist (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) hφ_vars hL₁v hprev.prefix_extends hx hD
      refine ⟨L₁, (hg₁.trans hg₂).mono (by dsimp only [k]; nlinarith) (max_le le_rfl (by omega)),
        hmem₁, fun C hC l hl =>
          (Finset.union_subset_union (DQBFPrefix.extends_addExist pfx1 x D hxU hxE hD).1
            (DQBFPrefix.extends_addExist pfx1 x D hxU hxE hD).2.1) (hvars₁ C hC l hl)⟩
    | @indExt pfx1 π1 s1 α v y₁ y₂ hprev hvU hvE _ _ hαU hy₁ hy₂ ih =>
      intro hlen
      obtain ⟨L₁, hg₁, hmem₁, hvars₁⟩ := ih fun D hD =>
        hlen D (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hD)))
      have hαlen : α.length + 1 ≤ W := by
        have h1 := hlen (indExtNandClause1 α v y₁)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [indExtNandClause1, List.length_append, List.length_map, List.length_cons,
          List.length_nil] at h1
        omega
      have hv : v ∉ pfx1.allVars := fun h => by
        rcases Finset.mem_union.1 h with hU | hE
        · exact hvU hU
        · exact hvE hE
      have hL₁v : VarsInPrefix pfx1 L₁ :=
        hg₁.varsInPrefix (fun _ h => absurd h List.not_mem_nil)
      have hY : ∀ y ∈ [y₁.negate, y₂.negate], y.1 ∈ pfx1.allVars := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> simpa [Std.Sat.Literal.negate]
      have hg₂ := IndExtGrows.addIndExtOr (pfx0 := pfx0) (φ := φ.map clauseToProp)
        (pfx1 := pfx1) (L₁ := L₁) hφ_vars hL₁v hprev.prefix_extends hv hαU hY
      set pfx2 := pfx1.addExist v (indExtDepSet pfx1 α [y₁.negate, y₂.negate]) hvU hvE
        (indExtDepSet_subset_univ pfx1 α [y₁.negate, y₂.negate])
      set defF := indExtOrFormula α v [y₁.negate, y₂.negate]
      have hdef_vars : propVars defF ⊆ pfx2.allVars :=
        (hg₁.trans hg₂).varsInPrefix (fun _ h => absurd h List.not_mem_nil) defF List.mem_cons_self
      have hext12 : pfx1.Extends pfx2 := DQBFPrefix.extends_addExist _ _ _ _ _ _
      have hall12 : pfx1.allVars ⊆ pfx2.allVars :=
        Finset.union_subset_union hext12.1 hext12.2.1
      have hv_in2 : v ∈ pfx2.allVars := Finset.mem_union_right _ (Finset.mem_insert_self v _)
      have hc1_v : ∀ l ∈ indExtNandClause1 α v y₁, l.1 ∈ pfx2.allVars := fun l hl => by
        simp only [indExtNandClause1, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        rcases hl with ⟨k', hk', rfl⟩ | rfl | rfl
        · exact hall12 (Finset.mem_union_left _
            (by simpa [Std.Sat.Literal.negate] using hαU k' hk'))
        · exact hv_in2
        · exact hall12 hy₁
      have hc2_v : ∀ l ∈ indExtNandClause2 α v y₂, l.1 ∈ pfx2.allVars := fun l hl => by
        simp only [indExtNandClause2, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        rcases hl with ⟨k', hk', rfl⟩ | rfl | rfl
        · exact hall12 (Finset.mem_union_left _
            (by simpa [Std.Sat.Literal.negate] using hαU k' hk'))
        · exact hv_in2
        · exact hall12 hy₂
      have hc3_v : ∀ l ∈ indExtNandClause3 α v y₁ y₂, l.1 ∈ pfx2.allVars := fun l hl => by
        simp only [indExtNandClause3, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        rcases hl with ⟨k', hk', rfl⟩ | rfl | rfl | rfl
        · exact hall12 (Finset.mem_union_left _
            (by simpa [Std.Sat.Literal.negate] using hαU k' hk'))
        · exact hv_in2
        · exact hall12 (by simpa [Std.Sat.Literal.negate] using hy₁)
        · exact hall12 (by simpa [Std.Sat.Literal.negate] using hy₂)
      obtain ⟨hFB1, hFB2, hFB3⟩ := hN α v y₁ y₂ [defF] List.mem_cons_self
      have toPv : ∀ C : Clause ℕ, (∀ l ∈ C, l.1 ∈ pfx2.allVars) →
          propVars (clauseToProp C) ⊆ pfx2.allVars := fun C hC w hw => by
        obtain ⟨l, hl, rfl⟩ :=
          List.mem_map.1 (List.mem_toFinset.1 (propVars_clauseToProp_subset C hw))
        exact hC l hl
      obtain ⟨L₂, hg₃, hc1_in⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx2) (L₁ := defF :: L₁)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_vars)
        (toPv _ hc1_v) hFB1
      obtain ⟨L₃, hg₄, hc2_in⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx2) (L₁ := L₂)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hg₃.subset List.mem_cons_self)
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_vars)
        (toPv _ hc2_v) hFB2
      obtain ⟨L₄, hg₅, hc3_in⟩ := IndExtGrows.of_fregeBounded
        (pfx0 := pfx0) (φ := φ.map clauseToProp) (pfx1 := pfx2) (L₁ := L₃)
        (fun δ hδ => by
          rw [List.mem_singleton.1 hδ]; exact hg₄.subset (hg₃.subset List.mem_cons_self))
        (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdef_vars)
        (toPv _ hc3_v) hFB3
      have htot := (((hg₁.trans hg₂).trans hg₃).trans hg₄).trans hg₅
      refine ⟨L₄, htot.mono ?_ ?_, fun D hD => ?_, fun D hD => ?_⟩
      · dsimp only [k]; nlinarith
      · refine max_le (max_le (max_le (max_le le_rfl ?_) ?_) ?_) ?_
        · dsimp only [B]; simp only [List.length_cons, List.length_nil]; nlinarith
        · dsimp only [B]; nlinarith
        · dsimp only [B]; nlinarith
        · dsimp only [B]; nlinarith
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hc3_in
        · rcases List.mem_cons.1 hD with rfl | hD
          · exact hg₅.subset hc2_in
          · rcases List.mem_cons.1 hD with rfl | hD
            · exact hg₅.subset (hg₄.subset hc1_in)
            · exact hg₅.subset (hg₄.subset (hg₃.subset (List.mem_cons_of_mem _ (hmem₁ D hD))))
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hc3_v
        · rcases List.mem_cons.1 hD with rfl | hD
          · exact hc2_v
          · rcases List.mem_cons.1 hD with rfl | hD
            · exact hc1_v
            · exact fun l hl => hall12 (hvars₁ D hD l hl)
  obtain ⟨L, hg, hmem, _⟩ := hsim hproof
    (fun C hC => (length_le_indExtQUResMaxWidth hC).trans (by omega))
  obtain ⟨s', hs', hfp, hsz⟩ := hg.toProof
  have hbot : Proposition.falsum ∈ L := by
    have := hmem [] hnil
    simpa [clauseToProp_nil] using this
  exact ⟨L, s', hs'.trans (by nlinarith), hfp, hbot, hsz⟩

end Papers.arxiv_2505_20069
