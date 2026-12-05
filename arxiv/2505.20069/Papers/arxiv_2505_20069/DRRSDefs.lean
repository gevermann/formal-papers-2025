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

public import Papers.arxiv_2505_20069.QRATMixedRed
public import Papers.arxiv_2505_20069.DQBFIRSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflexive Resolution Path Dependency Scheme (`D^rrs`), `IR(D^rrs)-calc`, and `DQRAT`

This module sets up Section 4.3 (`mainlncs.tex:1469–1614`):
- Formalizes the reflexive resolution path dependency relation `drrsRel` (`D^rrs`), the reduced
  prefix `drrsPrefix`, **`IR(D^rrs)-calc`** (Figure 6, `mainlncs.tex:1480–1537`), and **`DQRAT`**
  (`mainlncs.tex:1545–1553`).
- Proves the Case-1 counterexample `drrs_fixed_dependent_counterexample` to the literal wording of
  Lemma 8 (`mainlncs.tex:1556–1562`), showing that keeping dependent variables `e`
  (`(u, e) ∈ D^rrs`) fixed while replacing independent variables `x` (`(u, x) ∉ D^rrs`) by `x'`
  (`u ∉ D_{x'}`) is impossible in `IndExtFrege + ∀red` (via `indExtFrege_preserves_skolem`).
- Proves the `IndExtGrows.lift_axioms` lifting lemma (used by Corollary 4).

## Main definitions

- `Papers.arxiv_2505_20069.drrsRelIn`, `Papers.arxiv_2505_20069.drrsRel`,
  `Papers.arxiv_2505_20069.drrsPrefix`.
- `Papers.arxiv_2505_20069.IRDrrsProof`, `Papers.arxiv_2505_20069.IRDrrsRefutes`.
- `Papers.arxiv_2505_20069.DQRATProof`, `Papers.arxiv_2505_20069.DQRATProofBounded`,
  `Papers.arxiv_2505_20069.DQRATRefutes`.

## Main results

- `Papers.arxiv_2505_20069.drrs_fixed_dependent_counterexample`: counterexample to the literal
  fixed-dependent-variable wording of Lemma 8 (`mainlncs.tex:1556–1562`).
- `Papers.arxiv_2505_20069.IndExtGrows.lift_axioms`: lifts an `IndExtGrows` derivation from
  already-derived clauses into an existing `IndExtGrows` context.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Reflexive Resolution Path Dependency Scheme (`D^rrs`), `IR(D^rrs)-calc`, and `DQRAT` -/

/-- Clauses of `φ` containing the literal `l`. -/
@[expose] def clausesWithLit [DecidableEq V] (φ : CNF V) (l : Literal V) : CNF V :=
  φ.filter (fun C => decide (l ∈ C))

/-- Resolution-path literal set `L_l = rpathL φ (clausesWithLit φ l) S` from a universal literal
`l` through an existential subset `S` (`mainlncs.tex:1572–1573`). -/
@[expose] def drrsLitSet [DecidableEq V] (φ : CNF V) (S : Finset V) (l : Literal V) :
    Finset (Literal V) :=
  rpathL φ (clausesWithLit φ l) S

theorem drrsLitSet_eq_rpathL [DecidableEq V] (φ : CNF V) (S : Finset V) (l : Literal V) :
    drrsLitSet φ S l = rpathL φ (clausesWithLit φ l) S := rfl

/-- Active-set reflexive resolution path dependency relation `(u, x) ∈ D^{rrs}`
(`mainlncs.tex:1473, 1572–1573`): `x ∈ Eact`, `u ∈ D_x`, and there is a resolution path from `u`
to `¬u` through `x` (equivalently `(x ∈ L_u ∧ ¬x ∈ L_{¬u}) ∨ (¬x ∈ L_u ∧ x ∈ L_{¬u})`). -/
@[expose] def drrsRelIn [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (φ : CNF V)
    (u x : V) : Prop :=
  let S := depExistVarsIn pfx Eact u
  let Lu := drrsLitSet φ S (u, true)
  let Lnu := drrsLitSet φ S (u, false)
  x ∈ Eact ∧ u ∈ pfx.deps x ∧
    (((x, true) ∈ Lu ∧ (x, false) ∈ Lnu) ∨ ((x, false) ∈ Lu ∧ (x, true) ∈ Lnu))

theorem drrsRelIn_iff [DecidableEq V] {pfx : DQBFPrefix V} {Eact : Finset V} {φ : CNF V}
    {u x : V} :
    drrsRelIn pfx Eact φ u x ↔
      x ∈ Eact ∧ u ∈ pfx.deps x ∧
        (((x, true) ∈ drrsLitSet φ (depExistVarsIn pfx Eact u) (u, true) ∧
          (x, false) ∈ drrsLitSet φ (depExistVarsIn pfx Eact u) (u, false)) ∨
        ((x, false) ∈ drrsLitSet φ (depExistVarsIn pfx Eact u) (u, true) ∧
          (x, true) ∈ drrsLitSet φ (depExistVarsIn pfx Eact u) (u, false))) := Iff.rfl

instance [DecidableEq V] (pfx : DQBFPrefix V) (Eact : Finset V) (φ : CNF V) (u x : V) :
    Decidable (drrsRelIn pfx Eact φ u x) := by
  unfold drrsRelIn
  infer_instance

/-- Full-prefix `D^{rrs}` dependency relation (`Eact := pfx.existVars`). -/
@[expose] def drrsRel [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) (u x : V) : Prop :=
  drrsRelIn pfx pfx.existVars φ u x

theorem drrsRel_iff_in [DecidableEq V] {pfx : DQBFPrefix V} {φ : CNF V} {u x : V} :
    drrsRel pfx φ u x ↔ drrsRelIn pfx pfx.existVars φ u x := Iff.rfl

instance [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) (u x : V) :
    Decidable (drrsRel pfx φ u x) := by
  unfold drrsRel
  infer_instance

/-- Prefix obtained by removing all spurious dependencies `(u, x) ∉ D^{rrs}`
(`mainlncs.tex:1473, 1552`). -/
@[expose] def drrsPrefix [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) : DQBFPrefix V where
  univVars := pfx.univVars
  existVars := pfx.existVars
  disjoint := pfx.disjoint
  deps := fun x => (pfx.deps x).filter (fun u => decide (drrsRel pfx φ u x))
  deps_subset := fun x => Finset.filter_subset _ _ |>.trans (pfx.deps_subset x)
  deps_of_not_mem := fun x hx => by simp [pfx.deps_of_not_mem x hx]

@[simp] theorem drrsPrefix_univVars [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) :
    (drrsPrefix pfx φ).univVars = pfx.univVars := rfl

@[simp] theorem drrsPrefix_existVars [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) :
    (drrsPrefix pfx φ).existVars = pfx.existVars := rfl

theorem drrsPrefix_deps_eq [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) (x : V) :
    (drrsPrefix pfx φ).deps x = (pfx.deps x).filter (fun u => decide (drrsRel pfx φ u x)) := rfl

/-- **`IR(D^{rrs})-calc`** proof system (Figure 6, `mainlncs.tex:1480–1537`): `DQBF-IR-calc`
operating on the `D^{rrs}`-reduced dependency prefix `drrsPrefix pfx φ`. -/
@[expose] def IRDrrsProof [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V)
    (π : List (AnnClause V)) : Prop :=
  DQBFIRProof (drrsPrefix pfx φ) φ π

theorem irDrrsProof_iff [DecidableEq V] {pfx : DQBFPrefix V} {φ : CNF V}
    {π : List (AnnClause V)} :
    IRDrrsProof pfx φ π ↔ DQBFIRProof (drrsPrefix pfx φ) φ π := Iff.rfl

/-- `(pfx, φ)` is refutable in `IR(D^{rrs})-calc` when the empty annotated clause `[]` is
derived. -/
@[expose] def IRDrrsRefutes [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) : Prop :=
  ∃ π, IRDrrsProof pfx φ π ∧ [] ∈ π

/-- **`DQRAT`** refutational proof system for false DQBFs (`mainlncs.tex:1545–1553`), starting
from `(pfx0, φ₀)` and applying `ATA`, `DQRAT_∃`, `UR`, `DQRAT_∀`, `BPM` (universal or existential
variable addition), `DRRS`, and `DEL`. -/
inductive DQRATProof [DecidableEq V] (pfx0 : DQBFPrefix V) (φ₀ : CNF V) :
    DQBFPrefix V → CNF V → ℕ → Prop
  /-- Initial DQBF `(pfx0, φ₀)`. -/
  | init : DQRATProof pfx0 φ₀ pfx0 φ₀ 0
  /-- `(ATA)`: add clause `C` if `φ ∧ ¬C ⊢₁ ⊥`. -/
  | ata {pfx φ s C} :
      DQRATProof pfx0 φ₀ pfx φ s →
      (∀ l ∈ C, l.1 ∈ pfx.allVars) →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ) →
      DQRATProof pfx0 φ₀ pfx (C :: φ) (s + 1)
  /-- `(DQRAT_∃)`: add `C` containing existential literal `l` when `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for all
  `D ∈ φ` with `¬l ∈ D`, where `O_D = outerClauseDQBFExist pfx l D`. -/
  | dqratExist {pfx φ s C l} :
      DQRATProof pfx0 φ₀ pfx φ s →
      l ∈ C → l.1 ∈ pfx.existVars →
      (∀ r ∈ C, r.1 ∈ pfx.allVars) →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFExist pfx l D).map (fun r => [r.negate]) ++ φ)) →
      DQRATProof pfx0 φ₀ pfx (C :: φ) (s + 1)
  /-- `(UR)`: reduce `u :: C ∈ φ` to `C` when `u` is universal, `¬u ∉ C`, and no existential
  variable of `C` depends on `u`. -/
  | ur {pfx φ s C u} :
      DQRATProof pfx0 φ₀ pfx φ s →
      (u :: C) ∈ φ → u.1 ∈ pfx.univVars → u.negate ∉ C →
      (∀ r ∈ C, r.1 ∈ pfx.existVars → u.1 ∉ pfx.deps r.1) →
      DQRATProof pfx0 φ₀ pfx (C :: φ.erase (u :: C)) (s + 1)
  /-- `(DQRAT_∀)`: reduce `u :: C ∈ φ` to `C` when `u` is universal, `¬u ∉ C`, and
  `φ ∧ ¬C ∧ ¬O_D ⊢₁ ⊥` for all `D ∈ φ` with `¬u ∈ D`, where `O_D = outerClauseDQBFUniv pfx u D`. -/
  | dqratUniv {pfx φ s C u} :
      DQRATProof pfx0 φ₀ pfx φ s →
      (u :: C) ∈ φ → u.1 ∈ pfx.univVars → u.negate ∉ C →
      (∀ D ∈ φ, u.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFUniv pfx u D).map (fun r => [r.negate]) ++ φ)) →
      DQRATProof pfx0 φ₀ pfx (C :: φ.erase (u :: C)) (s + 1)
  /-- `(BPM-∀)`: add a fresh universal variable to the prefix. -/
  | bpmUniv {pfx φ s u} :
      DQRATProof pfx0 φ₀ pfx φ s →
      u ∉ pfx.univVars → (huE : u ∉ pfx.existVars) →
      DQRATProof pfx0 φ₀ (pfx.addUniv u huE) φ (s + 1)
  /-- `(BPM-∃)`: add a fresh existential variable with an arbitrary dependency set `D ⊆ U`. -/
  | bpmExist {pfx φ s x D} :
      DQRATProof pfx0 φ₀ pfx φ s →
      (hxU : x ∉ pfx.univVars) → (hxE : x ∉ pfx.existVars) → (hD : D ⊆ pfx.univVars) →
      DQRATProof pfx0 φ₀ (pfx.addExist x D hxU hxE hD) φ (s + 1)
  /-- `(DRRS)`: shrink every existential dependency set using `D^{rrs}`. -/
  | drrs {pfx φ s} :
      DQRATProof pfx0 φ₀ pfx φ s →
      DQRATProof pfx0 φ₀ (drrsPrefix pfx φ) φ (s + 1)
  /-- `(DEL)`: delete a clause `C ∈ φ`. -/
  | del {pfx φ s C} :
      DQRATProof pfx0 φ₀ pfx φ s → C ∈ φ →
      DQRATProof pfx0 φ₀ pfx (φ.erase C) (s + 1)

/-- Size-bounded `DQRAT` derivation where every intermediate state satisfies
`cnfSize φ + pfx.existVars.card + pfx.univVars.card ≤ W` and added clauses have length `≤ W`. -/
inductive DQRATProofBounded [DecidableEq V] (pfx0 : DQBFPrefix V) (φ₀ : CNF V) (W : ℕ) :
    DQBFPrefix V → CNF V → ℕ → Prop
  | init : cnfSize φ₀ + pfx0.existVars.card + pfx0.univVars.card ≤ W →
      DQRATProofBounded pfx0 φ₀ W pfx0 φ₀ 0
  | ata {pfx φ s C} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      C.length ≤ W → cnfSize (C :: φ) + pfx.existVars.card + pfx.univVars.card ≤ W →
      (∀ l ∈ C, l.1 ∈ pfx.allVars) →
      UPRefutes (C.map (fun l => [l.negate]) ++ φ) →
      DQRATProofBounded pfx0 φ₀ W pfx (C :: φ) (s + 1)
  | dqratExist {pfx φ s C l} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      C.length ≤ W → cnfSize (C :: φ) + pfx.existVars.card + pfx.univVars.card ≤ W →
      l ∈ C → l.1 ∈ pfx.existVars →
      (∀ r ∈ C, r.1 ∈ pfx.allVars) →
      (∀ D ∈ φ, l.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFExist pfx l D).map (fun r => [r.negate]) ++ φ)) →
      DQRATProofBounded pfx0 φ₀ W pfx (C :: φ) (s + 1)
  | ur {pfx φ s C u} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      (u :: C) ∈ φ → u.1 ∈ pfx.univVars → u.negate ∉ C →
      (∀ r ∈ C, r.1 ∈ pfx.existVars → u.1 ∉ pfx.deps r.1) →
      DQRATProofBounded pfx0 φ₀ W pfx (C :: φ.erase (u :: C)) (s + 1)
  | dqratUniv {pfx φ s C u} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      (u :: C) ∈ φ → u.1 ∈ pfx.univVars → u.negate ∉ C →
      (∀ D ∈ φ, u.negate ∈ D →
        UPRefutes (C.map (fun r => [r.negate]) ++
          (outerClauseDQBFUniv pfx u D).map (fun r => [r.negate]) ++ φ)) →
      DQRATProofBounded pfx0 φ₀ W pfx (C :: φ.erase (u :: C)) (s + 1)
  | bpmUniv {pfx φ s u} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      u ∉ pfx.univVars → (huE : u ∉ pfx.existVars) →
      cnfSize φ + pfx.existVars.card + (pfx.univVars.card + 1) ≤ W →
      DQRATProofBounded pfx0 φ₀ W (pfx.addUniv u huE) φ (s + 1)
  | bpmExist {pfx φ s x D} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      (hxU : x ∉ pfx.univVars) → (hxE : x ∉ pfx.existVars) → (hD : D ⊆ pfx.univVars) →
      cnfSize φ + (pfx.existVars.card + 1) + pfx.univVars.card ≤ W →
      DQRATProofBounded pfx0 φ₀ W (pfx.addExist x D hxU hxE hD) φ (s + 1)
  | drrs {pfx φ s} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s →
      DQRATProofBounded pfx0 φ₀ W (drrsPrefix pfx φ) φ (s + 1)
  | del {pfx φ s C} :
      DQRATProofBounded pfx0 φ₀ W pfx φ s → C ∈ φ →
      DQRATProofBounded pfx0 φ₀ W pfx (φ.erase C) (s + 1)

/-- `(pfx0, φ₀)` is refutable in `DQRAT` when `[]` is derived. -/
@[expose] def DQRATRefutes [DecidableEq V] (pfx0 : DQBFPrefix V) (φ₀ : CNF V) : Prop :=
  ∃ pfx φ s, DQRATProof pfx0 φ₀ pfx φ s ∧ [] ∈ φ

/-! ### 2. Case-1 Counterexample to Literal Fixed-Dependent Lemma 8 (`mainlncs.tex:1556–1562`) -/

/-- **Counterexample to the literal wording of Lemma 8 (`mainlncs.tex:1556–1562`)**:
In the satisfiable 5-clause DQBF `∀ u, v ∃ x(u,v), e(u,v)` (`u = 0, v = 1, x = 2, e = 3`) with
clauses `(u ∨ v ∨ x)`, `(u ∨ ¬v ∨ ¬x)`, `(¬x ∨ ¬e)`, `(¬u ∨ ¬v ∨ ¬e)`, `(u ∨ ¬v ∨ e)`:
1. `(pfx, φ)` is true (satisfied by `x(u, v) = ¬u ∧ ¬v`, `e(u, v) = (u ≠ v)`).
2. `(u, x) ∉ D^{rrs}` and `(u, e) ∈ D^{rrs}`.
3. No `IndExtFrege + ∀red` derivation from `(pfx, φ)` can introduce `x'` with `u ∉ D_{x'}` and
   derive `φ[x := x']` while keeping the dependent variable `e` fixed.

This proves that replacing dependent variables `e ∈ S` with fresh copies `e'` (preserving `D_{e'} =
D_e`, as happens via `lem_mixedred` in the proof) is mathematically necessary for soundness. -/
theorem drrs_fixed_dependent_counterexample :
    let pfx : DQBFPrefix ℕ := {
      univVars := {0, 1}
      existVars := {2, 3}
      disjoint := by decide
      deps := fun v => if v = 2 ∨ v = 3 then {0, 1} else ∅
      deps_subset := by
        intro v; split_ifs <;> simp
      deps_of_not_mem := fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
    }
    let C₁ : Clause ℕ := [(0, true), (1, true), (2, true)]
    let C₂ : Clause ℕ := [(0, true), (1, false), (2, false)]
    let C₃ : Clause ℕ := [(2, false), (3, false)]
    let C₄ : Clause ℕ := [(0, false), (1, false), (3, false)]
    let C₅ : Clause ℕ := [(0, true), (1, false), (3, true)]
    let φ : CNF ℕ := [C₁, C₂, C₃, C₄, C₅]
    DQBFTrueLines pfx (φ.map clauseToProp) ∧
    ¬ drrsRel pfx φ 0 2 ∧
    drrsRel pfx φ 0 3 ∧
    ∀ {pfx' : DQBFPrefix ℕ} {L : List (Proposition ℕ)} {s x' : ℕ},
      IndExtFregeProof pfx (φ.map clauseToProp) pfx' L s →
      x' ∈ pfx'.existVars →
      0 ∉ pfx'.deps x' →
      ¬ (∀ C ∈ φ, clauseToProp (renameVarClause 2 x' C) ∈ L) := by
  intro pfx C₁ C₂ C₃ C₄ C₅ φ
  -- Winning Skolem strategy `σ₀`: `x(u,v) = !u && !v`, `e(u,v) = (u != v)`.
  let σ₀ : ℕ → (ℕ → Bool) → Bool := fun w γ =>
    if w = 2 then (!γ 0 && !γ 1)
    else if w = 3 then (γ 0 != γ 1)
    else false
  have hval₀ : IsValidSkolem pfx σ₀ := by
    intro w hw γ₁ γ₂ hγ
    simp only [pfx, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · have h0 := hγ 0 (by simp [pfx])
      have h1 := hγ 1 (by simp [pfx])
      simp [σ₀, h0, h1]
    · have h0 := hγ 0 (by simp [pfx])
      have h1 := hγ 1 (by simp [pfx])
      simp [σ₀, h0, h1]
  have hsat₀ : ∀ γ M, M ∈ φ.map clauseToProp → M.eval (evalAssign pfx γ σ₀) = true := by
    intro γ M hM
    simp only [φ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hM
    have he0 : evalAssign pfx γ σ₀ 0 = γ 0 := by simp [evalAssign_eq_ite, pfx]
    have he1 : evalAssign pfx γ σ₀ 1 = γ 1 := by simp [evalAssign_eq_ite, pfx]
    have he2 : evalAssign pfx γ σ₀ 2 = (!γ 0 && !γ 1) := by
      simp [evalAssign_eq_ite, pfx, σ₀]
    have he3 : evalAssign pfx γ σ₀ 3 = (γ 0 != γ 1) := by
      simp [evalAssign_eq_ite, pfx, σ₀]
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · simp only [C₁, clauseToProp_cons, clauseToProp_nil, litToProp_true, Proposition.eval_or_bool,
        Proposition.eval_atom_bool, Proposition.eval_falsum_bool, he0, he1, he2]
      cases γ 0 <;> cases γ 1 <;> rfl
    · simp only [C₂, clauseToProp_cons, clauseToProp_nil, litToProp_true, litToProp_false,
        Proposition.eval_or_bool, eval_neg, Proposition.eval_atom_bool,
        Proposition.eval_falsum_bool, he0, he1, he2]
      cases γ 0 <;> cases γ 1 <;> rfl
    · simp only [C₃, clauseToProp_cons, clauseToProp_nil, litToProp_false,
        Proposition.eval_or_bool, eval_neg, Proposition.eval_atom_bool,
        Proposition.eval_falsum_bool, he2, he3]
      cases γ 0 <;> cases γ 1 <;> rfl
    · simp only [C₄, clauseToProp_cons, clauseToProp_nil, litToProp_false,
        Proposition.eval_or_bool, eval_neg, Proposition.eval_atom_bool,
        Proposition.eval_falsum_bool, he0, he1, he3]
      cases γ 0 <;> cases γ 1 <;> rfl
    · simp only [C₅, clauseToProp_cons, clauseToProp_nil, litToProp_true, litToProp_false,
        Proposition.eval_or_bool, eval_neg, Proposition.eval_atom_bool,
        Proposition.eval_falsum_bool, he0, he1, he3]
      cases γ 0 <;> cases γ 1 <;> rfl
  have hS0 : depExistVarsIn pfx pfx.existVars 0 = {2, 3} := by
    ext w
    simp [depExistVarsIn_eq_filter, pfx]
    aesop
  have hLnu_sub : ∀ l ∈ drrsLitSet φ {2, 3} (0, false), l = (3, false) := by
    have hcl : clausesWithLit φ (0, false) = [C₄] := by decide
    have hind := rpath_induction (φ := φ) (χ := clausesWithLit φ (0, false)) (S := {2, 3})
      (PL := fun l => l = (3, false)) (PC := fun _ => True)
      (fun C hC l hl hlS => by
        rw [hcl, List.mem_singleton] at hC
        subst hC
        simp only [C₄, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · simp at hlS
        · simp at hlS
        · rfl)
      (fun _ _ => trivial)
      (fun D hD p hp hpn q hq hne hqS => by
        subst hp
        simp only [Std.Sat.Literal.negate, Bool.not_false] at hpn hne
        simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hpn; decide
        · exfalso; revert hpn; decide
        · exfalso; revert hpn; decide
        · exfalso; revert hpn; decide
        · simp only [C₅, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · simp at hqS
          · simp at hqS
          · exact absurd rfl hne)
      (fun _ _ _ _ _ => trivial)
    exact hind.1
  have hfp_u := rpath_fixpoint φ (clausesWithLit φ (0, true)) {2, 3}
  have hfp_nu := rpath_fixpoint φ (clausesWithLit φ (0, false)) {2, 3}
  refine ⟨⟨σ₀, hval₀, hsat₀⟩, ?_, ?_, ?_⟩
  · intro hrel
    simp only [drrsRel, drrsRelIn, hS0] at hrel
    rcases hrel.2.2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (hLnu_sub _ h2) (by decide)
    · exact absurd (hLnu_sub _ h2) (by decide)
  · simp only [drrsRel, drrsRelIn, hS0]
    refine ⟨by simp [pfx], by simp [pfx], Or.inl ⟨?_, ?_⟩⟩
    · exact hfp_u.2.1 C₅ (by simp [clausesWithLit, φ, C₅]) (3, true) (by simp [C₅]) (by simp)
    · exact hfp_nu.2.1 C₄ (by simp [clausesWithLit, φ, C₄]) (3, false) (by simp [C₄]) (by simp)
  · intro pfx' L s x' hproof hx'E h0_not_dx' hall
    obtain ⟨σ', hval', hagree', hsat'⟩ := indExtFrege_preserves_skolem hproof hval₀ hsat₀
    have hext := hproof.prefix_extends
    have h0U' : 0 ∈ pfx'.univVars := hext.1 (by simp [pfx])
    have h1U' : 1 ∈ pfx'.univVars := hext.1 (by simp [pfx])
    have h3E' : 3 ∈ pfx'.existVars := hext.2.1 (by simp [pfx])
    have h0nE : 0 ∉ pfx'.existVars := Finset.disjoint_left.1 pfx'.disjoint h0U'
    have h1nE : 1 ∉ pfx'.existVars := Finset.disjoint_left.1 pfx'.disjoint h1U'
    have hC1' := hall C₁ (by simp [φ])
    have hC3' := hall C₃ (by simp [φ])
    -- Evaluate `C₁[2 := x']` at `(u=false, v=false)` → `σ' x' γ₀ = true`.
    let γ₀ : ℕ → Bool := fun _ => false
    have h1 := hsat' γ₀ _ (List.mem_append_left _ hC1')
    have hC1_eq : renameVarClause 2 x' C₁ = [(0, true), (1, true), (x', true)] := by
      simp [renameVarClause_eq_map, renameVarLit_eq_ite, C₁]
    rw [hC1_eq] at h1
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_true, Proposition.eval_or_bool,
      Proposition.eval_atom_bool, Proposition.eval_falsum_bool, evalAssign_eq_ite, h0nE, h1nE, hx'E,
      ↓reduceIte, γ₀, Bool.false_or, Bool.or_false] at h1
    -- Evaluate `C₃[2 := x']` at `(u=true, v=false)` → `σ' x' γ₁ = false`.
    let γ₁ : ℕ → Bool := fun w => decide (w = 0)
    have h3 := hsat' γ₁ _ (List.mem_append_left _ hC3')
    have hC3_eq : renameVarClause 2 x' C₃ = [(x', false), (3, false)] := by
      simp [renameVarClause_eq_map, renameVarLit_eq_ite, C₃]
    rw [hC3_eq] at h3
    have hσ3 : σ' 3 γ₁ = true := by
      rw [hagree' 3 (by simp [pfx]) γ₁]
      simp [σ₀, γ₁]
    simp only [clauseToProp_cons, clauseToProp_nil, litToProp_false, Proposition.eval_or_bool,
      eval_neg, Proposition.eval_atom_bool, Proposition.eval_falsum_bool, evalAssign_eq_ite, hx'E,
        h3E',
      ↓reduceIte, hσ3, Bool.not_true, Bool.or_false, Bool.not_eq_true'] at h3
    -- Since `0 ∉ pfx'.deps x'` and `γ₀`, `γ₁` agree on all `w ≠ 0`, `σ' x' γ₀ = σ' x' γ₁`.
    have heq : σ' x' γ₀ = σ' x' γ₁ := hval' x' hx'E γ₀ γ₁ fun w hw => by
      have hne : w ≠ 0 := fun h => h0_not_dx' (h ▸ hw)
      simp [γ₀, γ₁, hne]
    rw [h1, h3] at heq
    exact Bool.noConfusion heq

/-! ### 3. Lifting an `IndExtGrows` Derivation from Derived Axioms -/

/-- Any `IndExtGrows` derivation from `(pfx1, φ₁)` starting at `[]` whose matrix axioms `φ₁` are
already derived in `L₁` lifts to an `IndExtGrows` extension of `(pfx1, L₁)` with identical prefix
`pfx2`, step count `s`, and max new-line size `B`. -/
theorem IndExtGrows.lift_axioms [DecidableEq V] {pfx0 pfx1 pfx2 : DQBFPrefix V}
    {φ₀ φ₁ L₁ L₂ : List (Proposition V)} {s B : ℕ}
    (hφ₀ : VarsInPrefix pfx0 φ₀) (hL₁ : VarsInPrefix pfx1 L₁) (hext01 : pfx0.Extends pfx1)
    (hφ₁_in : ∀ A ∈ φ₁, A ∈ L₁)
    (hg : IndExtGrows pfx1 φ₁ pfx1 [] pfx2 L₂ s B) :
    ∃ L₂', IndExtGrows pfx0 φ₀ pfx1 L₁ pfx2 L₂' s B ∧ ∀ A ∈ L₂, A ∈ L₂' := by
  obtain ⟨hext12, ⟨M₂, hM₂, hsz₂, hvars₂⟩, hrun₂⟩ := hg
  obtain ⟨t₂, ht₂, hproof⟩ := hrun₂ 0 .nil
  rw [List.append_nil] at hM₂
  subst hM₂
  have haux : ∀ {pfx : DQBFPrefix V} {L : List (Proposition V)} {t : ℕ},
      IndExtFregeProof pfx1 φ₁ pfx L t →
      ∃ M : List (Proposition V), M ⊆ L ∧ (∀ A ∈ L, A ∈ M ++ L₁) ∧
        ∀ s₀, IndExtFregeProof pfx0 φ₀ pfx1 L₁ s₀ →
          ∃ s', s' ≤ s₀ + t ∧ IndExtFregeProof pfx0 φ₀ pfx (M ++ L₁) s' := by
    intro pfx L t hp
    induction hp with
    | nil =>
      exact ⟨[], List.Subset.refl _, fun _ h => absurd h List.not_mem_nil,
        fun s₀ hs₀ => ⟨s₀, le_rfl, hs₀⟩⟩
    | @axiomLine pfx' lines steps A _ hA ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      refine ⟨M, fun x hx => List.mem_cons_of_mem _ (hMsub hx), fun x hx => ?_,
        fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_append_right _ (hφ₁_in x hA)
        · exact hmem x hx
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s', by omega, hp'⟩
    | @fregeAx pfx' lines steps A _ hax ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      refine ⟨A :: M, fun x hx => ?_, fun x hx => ?_, fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMsub hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x hx)
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s' + 1, by omega, hp'.fregeAx hax⟩
    | @mp pfx' lines steps A B' _ hA hAB ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      refine ⟨B' :: M, fun x hx => ?_, fun x hx => ?_, fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMsub hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x hx)
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s' + 1, by omega, hp'.mp (hmem A hA) (hmem (.imp A B') hAB)⟩
    | @weakenUniv pfx' lines steps u hprev huU huE _ hlv ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      have hext1 := hprev.prefix_extends
      have hu_not_all : u ∉ pfx'.allVars := fun h => (Finset.mem_union.1 h).elim huU huE
      have hu_not_φ₀ : ∀ A ∈ φ₀, u ∉ propVars A := fun A hA hu =>
        hu_not_all ((Finset.union_subset_union (hext01.trans hext1).1 (hext01.trans hext1).2.1)
          (hφ₀ A hA hu))
      have hu_not_ML : ∀ A ∈ M ++ L₁, u ∉ propVars A := fun A hA => by
        rcases List.mem_append.1 hA with hM | hL
        · exact hlv A (hMsub hM)
        · exact fun hu => hu_not_all ((Finset.union_subset_union hext1.1 hext1.2.1) (hL₁ A hL hu))
      refine ⟨M, hMsub, hmem, fun s₀ hs₀ => ?_⟩
      obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
      exact ⟨s' + 1, by omega, hp'.weakenUniv huU huE hu_not_φ₀ hu_not_ML⟩
    | @weakenExist pfx' lines steps x D hprev hxU hxE hD _ hlv ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      have hext1 := hprev.prefix_extends
      have hx_not_all : x ∉ pfx'.allVars := fun h => (Finset.mem_union.1 h).elim hxU hxE
      have hx_not_φ₀ : ∀ A ∈ φ₀, x ∉ propVars A := fun A hA hx =>
        hx_not_all ((Finset.union_subset_union (hext01.trans hext1).1 (hext01.trans hext1).2.1)
          (hφ₀ A hA hx))
      have hx_not_ML : ∀ A ∈ M ++ L₁, x ∉ propVars A := fun A hA => by
        rcases List.mem_append.1 hA with hM | hL
        · exact hlv A (hMsub hM)
        · exact fun hx => hx_not_all ((Finset.union_subset_union hext1.1 hext1.2.1) (hL₁ A hL hx))
      refine ⟨M, hMsub, hmem, fun s₀ hs₀ => ?_⟩
      obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
      exact ⟨s' + 1, by omega, hp'.weakenExist hxU hxE hD hx_not_φ₀ hx_not_ML⟩
    | @indExtAnd pfx' lines steps α v Y hprev hvU hvE _ hlv hαU hY ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      have hext1 := hprev.prefix_extends
      have hv_not_all : v ∉ pfx'.allVars := fun h => (Finset.mem_union.1 h).elim hvU hvE
      have hv_not_φ₀ : ∀ A ∈ φ₀, v ∉ propVars A := fun A hA hv =>
        hv_not_all ((Finset.union_subset_union (hext01.trans hext1).1 (hext01.trans hext1).2.1)
          (hφ₀ A hA hv))
      have hv_not_ML : ∀ A ∈ M ++ L₁, v ∉ propVars A := fun A hA => by
        rcases List.mem_append.1 hA with hM | hL
        · exact hlv A (hMsub hM)
        · exact fun hv => hv_not_all ((Finset.union_subset_union hext1.1 hext1.2.1) (hL₁ A hL hv))
      refine ⟨indExtAndFormula α v Y :: M, fun x hx => ?_, fun x hx => ?_, fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMsub hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x hx)
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s' + 1, by omega, hp'.indExtAnd hvU hvE hv_not_φ₀ hv_not_ML hαU hY⟩
    | @indExtOr pfx' lines steps α v Y hprev hvU hvE _ hlv hαU hY ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      have hext1 := hprev.prefix_extends
      have hv_not_all : v ∉ pfx'.allVars := fun h => (Finset.mem_union.1 h).elim hvU hvE
      have hv_not_φ₀ : ∀ A ∈ φ₀, v ∉ propVars A := fun A hA hv =>
        hv_not_all ((Finset.union_subset_union (hext01.trans hext1).1 (hext01.trans hext1).2.1)
          (hφ₀ A hA hv))
      have hv_not_ML : ∀ A ∈ M ++ L₁, v ∉ propVars A := fun A hA => by
        rcases List.mem_append.1 hA with hM | hL
        · exact hlv A (hMsub hM)
        · exact fun hv => hv_not_all ((Finset.union_subset_union hext1.1 hext1.2.1) (hL₁ A hL hv))
      refine ⟨indExtOrFormula α v Y :: M, fun x hx => ?_, fun x hx => ?_, fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMsub hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x hx)
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s' + 1, by omega, hp'.indExtOr hvU hvE hv_not_φ₀ hv_not_ML hαU hY⟩
    | @forallRed pfx' lines steps A u b _ hA huU hnd ih =>
      obtain ⟨M, hMsub, hmem, hrun⟩ := ih
      refine ⟨propSubstVar u (boolToProp b) A :: M, fun x hx => ?_, fun x hx => ?_,
        fun s₀ hs₀ => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hMsub hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem x hx)
      · obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
        exact ⟨s' + 1, by omega, hp'.forallRed (hmem A hA) huU hnd⟩
  obtain ⟨M, hMsub, hmem, hrun⟩ := haux hproof
  refine ⟨M ++ L₁, ⟨hext12, ⟨M, rfl, fun A hA => hsz₂ A (hMsub hA),
    fun A hA => hvars₂ A (hMsub hA)⟩, fun s₀ hs₀ => ?_⟩, hmem⟩
  obtain ⟨s', hs', hp'⟩ := hrun s₀ hs₀
  exact ⟨s', by omega, hp'⟩

end Papers.arxiv_2505_20069
