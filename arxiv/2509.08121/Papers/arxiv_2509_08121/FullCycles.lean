module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.CycleAvoidance
public import PaperLib.GroupTheory.Sequenceable.ZModPerm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Full Cyclic Permutations and Pivot Cycle Covers

This module develops full cyclic permutations (`Equiv.Perm.IsFullCycle`, `cycleSum`) and directed
cycle covers through a pivot vertex `none` (`IsCycleCover`, `inNone`, `outNone`, `stepOpt`,
`reachesNone`, `NoPureCycles`, `cycleCoverWeight`) used in the combinatorial cycle-cover
decomposition of Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for
Permanents via a Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isFullCycle_unique`, `cycleSum`, `cycleSum_submatrix_equiv`, `cycleSum_le_permanent`,
  `cycleSum_unique`, `card_isFullCycle`: full cycles (reusing `Equiv.Perm.IsFullCycle`), their
  weighted sums, and cardinality `(n - 1)!`.
* `IsCycleCover`, `inNone`, `outNone`, `card_inNone_eq_card_outNone`, `stepOpt`, `reachesNone`,
  `NoPureCycles`, `cycleCoverWeight`: directed cycle covers through the pivot vertex `none`.
* `fullCycleOptionEquiv`, `permOfCycleCover`, `permFinsetEquivCycleCover`, `stepsToNone`, `termOf`,
  `exitOf`, `noPureCycles_of_isFullCycle`, `isFullCycle_permOfCycleCover_iff`: combinatorial
  bijections linking permutations, full cycles, and pivot cycle covers.

## Source correspondence

Corresponds to the cycle and cycle-cover foundations of `\label{lem:cycles_bound}` in
`main.tex` (lines 842–913).
-/

public section

namespace Papers.arxiv_2509_08121

open Equiv Finset
open scoped Matrix

/-! ### 1. Full Cycles and `cycleSum` -/

section FullCycles

/-- Every permutation of a one-element type is a full cycle. -/
theorem isFullCycle_unique {α : Type*} [Unique α] [Fintype α] (σ : Equiv.Perm α) :
    Equiv.Perm.IsFullCycle σ :=
  Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mpr fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- Sum of cycle products `∏ i, M i (σ i)` over all full cyclic permutations `σ` of `α`. -/
noncomputable def cycleSum {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle, ∏ i : α, M i (σ i)

/-- Definitional equation for `cycleSum`. -/
theorem cycleSum_def {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ) :
    cycleSum M = ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle, ∏ i : α, M i (σ i) := by rfl

/-- `cycleSum M` is non-negative whenever `M` is entrywise non-negative. -/
theorem cycleSum_nonneg {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : 0 ≤ cycleSum M :=
  Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hM i (σ i)

private lemma permCongr_filter_bij {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (f : Equiv.Perm α → ℝ) (g : Equiv.Perm β → ℝ)
    (hfg : ∀ σ, f σ = g (e.permCongr σ)) :
    ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle, f σ =
      ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle, g τ := by
  refine Finset.sum_bij (fun σ _ ↦ e.permCongr σ) ?_
    (fun _ _ _ _ h ↦ (Equiv.permCongr e).injective h) ?_ (fun σ _ ↦ hfg σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact Equiv.Perm.IsFullCycle.permCongr hσ e
  · intro τ hτ
    refine ⟨e.symm.permCongr τ, ?_, by ext b; simp [Equiv.permCongr_apply]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact Equiv.Perm.IsFullCycle.permCongr hτ e.symm

/-- Reindexing rows and columns simultaneously by an equivalence preserves `cycleSum`. -/
theorem cycleSum_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix β β ℝ) (e : α ≃ β) :
    cycleSum (M.submatrix e e) = cycleSum M :=
  permCongr_filter_bij e _ _ fun σ ↦
    Fintype.prod_equiv e _ _ fun i ↦ by simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- For an entrywise non-negative matrix `M`, `cycleSum M` is at most `M.permanent`. -/
theorem cycleSum_le_permanent {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : cycleSum M ≤ M.permanent := by
  rw [cycleSum_def, ← Matrix.permanent_transpose]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun σ _ _ ↦ Finset.prod_nonneg fun i _ ↦ hM i (σ i)

/-- On a one-element index type, `cycleSum M` equals its unique entry `M default default`. -/
@[simp]
theorem cycleSum_unique {α : Type*} [Unique α] [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) : cycleSum M = M default default := by
  have hf : Finset.univ.filter (Equiv.Perm.IsFullCycle (α := α)) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim σ 1, fun _ ↦ isFullCycle_unique σ⟩
  rw [cycleSum_def, hf, Finset.sum_singleton]
  simp

/-- Action of `Equiv.Perm.decomposeOption.symm (some (σ r), σ)` on `some s`. -/
theorem decomposeOption_symm_some_apply {β : Type*} [DecidableEq β] (σ : Equiv.Perm β)
    (r s : β) : Equiv.Perm.decomposeOption.symm (some (σ r), σ) (some s) =
      if s = r then none else some (σ s) := by
  simp only [Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.mul_apply, Equiv.optionCongr_apply,
    Option.map_some]
  by_cases hs : s = r
  · subst hs; simp [Equiv.swap_apply_right]
  · have hne : σ s ≠ σ r := fun h ↦ hs (σ.injective h)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa),
      ite_eq_right_iff.mpr fun h ↦ absurd h hs]

/-- On `Option β` for nonempty `β`, no full cycle fixes `none`. -/
theorem isFullCycle_none_ne_none {β : Type*} [Fintype β] [Nonempty β]
    {τ : Equiv.Perm (Option β)} (hτ : Equiv.Perm.IsFullCycle τ) : τ none ≠ none := by
  intro h0
  obtain ⟨b₀⟩ := ‹Nonempty β›
  obtain ⟨k, hk⟩ := Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp hτ none (some b₀)
  have hfix : ∀ m : ℕ, (τ ^ m) none = none := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h0]
  rw [hfix] at hk; contradiction

/-- Bijection between full cycles on `Option β` and pairs `(σ, r)` where `σ` is a full cycle on `β`
and `r : β` is the predecessor of `none`. -/
noncomputable def fullCycleOptionEquiv {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] :
    {τ : Equiv.Perm (Option β) // Equiv.Perm.IsFullCycle τ} ≃
      {σ : Equiv.Perm β // Equiv.Perm.IsFullCycle σ} × β where
  toFun τ :=
    let y := Option.get (τ.1 none) (Option.isSome_iff_ne_none.mpr (isFullCycle_none_ne_none τ.2))
    let σ := Equiv.removeNone τ.1
    let r := σ.symm y
    have hτ_none : τ.1 none = some y := (Option.some_get _).symm
    have hτ_eq : τ.1 = Equiv.Perm.decomposeOption.symm (some (σ r), σ) := by
      rw [Equiv.apply_symm_apply, ← hτ_none]; exact (Equiv.Perm.decomposeOption.left_inv τ.1).symm
    have hσ_cyc : Equiv.Perm.IsFullCycle σ :=
        Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mpr fun x z ↦ by
      have hreach : ∀ m : ℕ, match (τ.1 ^ m) (some x) with
          | none => ∃ k : ℕ, (σ ^ k) x = r
          | some u => ∃ k : ℕ, (σ ^ k) x = u := fun m ↦ by
        induction m with
        | zero => exact ⟨0, rfl⟩
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          cases hm : (τ.1 ^ m) (some x) with
          | none =>
            rw [hm] at ih; rcases ih with ⟨k, hk⟩
            rw [hτ_none]; exact ⟨k + 1, by simp [pow_succ', hk, r]⟩
          | some u =>
            rw [hm] at ih; rcases ih with ⟨k, hk⟩
            rw [hτ_eq, decomposeOption_symm_some_apply]
            split_ifs with hu
            · exact ⟨k, hk.trans hu⟩
            · exact ⟨k + 1, by simp [pow_succ', hk]⟩
      obtain ⟨m, hm⟩ :=
        Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp τ.2 (some x) (some z)
      have := hreach m; rwa [hm] at this
    (⟨σ, hσ_cyc⟩, r)
  invFun p :=
    let σ := p.1.1; let r := p.2
    let τ := Equiv.Perm.decomposeOption.symm (some (σ r), σ)
    have hτ_none : τ none = some (σ r) := by simp [τ]
    have hpow : ∀ (k : ℕ) (s : β), ∃ m : ℕ, (τ ^ m) (some s) = some ((σ ^ k) s) := fun k ↦ by
      induction k with
      | zero => intro s; exact ⟨0, rfl⟩
      | succ k ih =>
        intro s
        have hstep : ∃ d : ℕ, (τ ^ d) (some s) = some (σ s) := by
          by_cases hs : s = r
          · refine ⟨2, ?_⟩
            rw [pow_two, Equiv.Perm.mul_apply, decomposeOption_symm_some_apply,
              ite_eq_left_iff.mpr fun h ↦ absurd hs h, hτ_none, hs]
          · refine ⟨1, ?_⟩
            rw [pow_one, decomposeOption_symm_some_apply,
              ite_eq_right_iff.mpr fun h ↦ absurd h hs]
        obtain ⟨m₁, hm₁⟩ := hstep; obtain ⟨m₂, hm₂⟩ := ih (σ s)
        exact ⟨m₂ + m₁, by rw [pow_add, Equiv.Perm.mul_apply, hm₁, hm₂, ← Equiv.Perm.mul_apply,
          ← pow_succ]⟩
    have hto : ∀ s : β, ∃ m : ℕ, (τ ^ m) (some s) = none := fun s ↦ by
      obtain ⟨k, hk⟩ := Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp p.1.2 s r
      obtain ⟨m, hm⟩ := hpow k s; rw [hk] at hm
      exact ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm, decomposeOption_symm_some_apply]
                       simp⟩
    have hfrom : ∀ z : β, ∃ m : ℕ, (τ ^ m) none = some z := fun z ↦ by
      obtain ⟨k, hk⟩ := Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp p.1.2 (σ r) z
      obtain ⟨m, hm⟩ := hpow k (σ r); rw [hk] at hm
      exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hτ_none, hm]⟩
    ⟨τ, Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mpr fun x y ↦ match x, y with
      | none, none => ⟨0, rfl⟩
      | none, some z => hfrom z
      | some s, none => hto s
      | some s, some z =>
        let ⟨m₁, hm₁⟩ := hto s; let ⟨m₂, hm₂⟩ := hfrom z
        ⟨m₂ + m₁, by rw [pow_add, Equiv.Perm.mul_apply, hm₁, hm₂]⟩⟩
  left_inv τ := by
    ext1; dsimp only
    rw [Equiv.apply_symm_apply, Option.some_get]
    exact Equiv.Perm.decomposeOption.left_inv τ.1
  right_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, r⟩
    have hrm : Equiv.removeNone (Equiv.Perm.decomposeOption.symm (some (σ r), σ)) = σ :=
      congrArg Prod.snd (Equiv.Perm.decomposeOption.right_inv (some (σ r), σ))
    have hval : (Equiv.Perm.decomposeOption.symm (some (σ r), σ)) none = some (σ r) := by simp
    refine Prod.ext (Subtype.ext hrm) ?_
    dsimp only; rw [hrm]
    exact (congrArg σ.symm (Option.some.inj ((Option.some_get _).trans hval))).trans
      (Equiv.symm_apply_apply σ r)

/-- Action of `fullCycleOptionEquiv.symm` at `none`. -/
@[simp]
theorem fullCycleOptionEquiv_symm_none {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (p : {σ : Equiv.Perm β // Equiv.Perm.IsFullCycle σ} × β) :
    ((fullCycleOptionEquiv (β := β)).symm p).1 none = some (p.1.1 p.2) := by
  simp [fullCycleOptionEquiv]

/-- Action of `fullCycleOptionEquiv.symm` at `some s`. -/
theorem fullCycleOptionEquiv_symm_some {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (p : {σ : Equiv.Perm β // Equiv.Perm.IsFullCycle σ} × β) (s : β) :
    ((fullCycleOptionEquiv (β := β)).symm p).1 (some s) =
      if s = p.2 then none else some (p.1.1 s) :=
  decomposeOption_symm_some_apply p.1.1 p.2 s

private theorem card_isFullCycle_aux :
    ∀ n : ℕ, ∀ (γ : Type*) [Fintype γ] [DecidableEq γ] [Nonempty γ],
      Fintype.card γ = n + 1 →
      (Finset.univ.filter (Equiv.Perm.IsFullCycle (α := γ))).card = Nat.factorial n := by
  intro n
  induction n with
  | zero =>
    intro γ _ _ _ hc
    have : Subsingleton γ := Fintype.card_le_one_iff_subsingleton.mp hc.le
    have hf : Finset.univ.filter (Equiv.Perm.IsFullCycle (α := γ)) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq]
      exact ⟨fun _ ↦ Subsingleton.elim σ 1, fun _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    rw [hf, Finset.card_singleton, Nat.factorial_zero]
  | succ m ih =>
    intro γ _ _ _ hc
    obtain ⟨a⟩ := ‹Nonempty γ›
    let β := {x : γ // x ≠ a}
    let e : Option β ≃ γ :=
      { toFun := Option.elim' a Subtype.val
        invFun := fun x ↦ if hx : x = a then none else some ⟨x, hx⟩
        left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2]
        right_inv := fun x ↦ by by_cases hx : x = a <;> simp [hx] }
    have hcard : Fintype.card β = m + 1 := by
      have := Fintype.card_congr e; simp only [Fintype.card_option] at this; omega
    have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    have hbij : (Finset.univ.filter (Equiv.Perm.IsFullCycle (α := γ))).card =
        (Finset.univ.filter (Equiv.Perm.IsFullCycle (α := Option β))).card := by
      have hsum := permCongr_filter_bij e (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at hsum
      exact hsum.symm
    rw [hbij, ← Fintype.card_subtype, Fintype.card_congr (fullCycleOptionEquiv (β := β)),
      Fintype.card_prod, Fintype.card_subtype, ih β hcard, hcard, Nat.factorial_succ, mul_comm]

/-- The number of full cycles on a nonempty finite type of cardinality `n` is `(n - 1)!`. -/
theorem card_isFullCycle {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (Finset.univ.filter (Equiv.Perm.IsFullCycle (α := α))).card =
      Nat.factorial (Fintype.card α - 1) :=
  card_isFullCycle_aux (Fintype.card α - 1) α (by have := Fintype.card_pos (α := α); omega)

end FullCycles

/-! ### 2. Cycle Covers Through Pivot `none` -/

section CycleCovers

/-- A successor assignment `f : S → Option S` represents a directed cycle cover on `Option S`
(with `none` acting as the pivot without self-loop) when distinct elements of `S` never map to the
same target `some s'`. -/
def IsCycleCover {S : Type*} (f : S → Option S) : Prop :=
  ∀ s₁ s₂ s' : S, f s₁ = some s' → f s₂ = some s' → s₁ = s₂

/-- Definitional equivalence for `IsCycleCover`. -/
@[simp]
theorem isCycleCover_iff {S : Type*} (f : S → Option S) :
    IsCycleCover f ↔ ∀ s₁ s₂ s' : S, f s₁ = some s' → f s₂ = some s' → s₁ = s₂ := Iff.rfl

/-- Decidability of `IsCycleCover` on finite types with decidable equality. -/
instance instDecidablePredIsCycleCover {S : Type*} [Fintype S] [DecidableEq S] :
    DecidablePred (IsCycleCover (S := S)) :=
  fun f ↦ decidable_of_iff _ (isCycleCover_iff f).symm

/-- The finset of elements of `S` whose outgoing edge under `f` enters the pivot `none`. -/
def inNone {S : Type*} [Fintype S] (f : S → Option S) : Finset S :=
  Finset.univ.filter fun s ↦ f s = none

/-- Definitional equation for `inNone`. -/
theorem inNone_def {S : Type*} [Fintype S] (f : S → Option S) :
    inNone f = Finset.univ.filter fun s ↦ f s = none := by rfl

/-- Membership in `inNone f` holds iff `f s = none`. -/
@[simp]
theorem mem_inNone {S : Type*} [Fintype S] {f : S → Option S} {s : S} :
    s ∈ inNone f ↔ f s = none := by simp [inNone_def]

/-- The finset of elements of `S` that receive no incoming edge from `S` under `f` (hence receive
an outgoing edge from the pivot `none`). -/
def outNone {S : Type*} [Fintype S] [DecidableEq S] (f : S → Option S) : Finset S :=
  Finset.univ.filter fun s' ↦ ∀ s : S, f s ≠ some s'

/-- Definitional equation for `outNone`. -/
theorem outNone_def {S : Type*} [Fintype S] [DecidableEq S] (f : S → Option S) :
    outNone f = Finset.univ.filter fun s' ↦ ∀ s : S, f s ≠ some s' := by rfl

/-- Membership in `outNone f` holds iff no element of `S` maps to `some s'`. -/
@[simp]
theorem mem_outNone {S : Type*} [Fintype S] [DecidableEq S] {f : S → Option S} {s' : S} :
    s' ∈ outNone f ↔ ∀ s : S, f s ≠ some s' := by simp [outNone_def]

/-- In any directed cycle cover on `Option S`, the pivot `none` has equal in-degree and
out-degree. -/
theorem card_inNone_eq_card_outNone {S : Type*} [Fintype S] [DecidableEq S] {f : S → Option S}
    (hf : IsCycleCover f) : (inNone f).card = (outNone f).card := by
  let someS := Finset.univ.filter fun s : S ↦ (f s).isSome
  let hitS := Finset.univ.filter fun s' : S ↦ ∃ s : S, f s = some s'
  have h1 : (inNone f).card + someS.card = Fintype.card S := by
    have hc : someS = Finset.univ.filter fun s : S ↦ ¬ (f s = none) := by
      ext s; simp [someS, Option.isSome_iff_ne_none]
    rw [inNone_def, hc, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h2 : (outNone f).card + hitS.card = Fintype.card S := by
    have hc : hitS = Finset.univ.filter fun s' : S ↦ ¬ (∀ s : S, f s ≠ some s') := by
      ext s'; simp [hitS]
    rw [outNone_def, hc, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h3 : someS.card = hitS.card := by
    refine Finset.card_bij (fun s _ ↦ (f s).getD s) ?_ ?_ ?_
    · intro s hs
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs).2 with ⟨s', hs'⟩
      simpa [hitS, hs'] using ⟨s, hs'⟩
    · intro s₁ hs₁ s₂ hs₂ h
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs₁).2 with ⟨s₁', h₁⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs₂).2 with ⟨s₂', h₂⟩
      simp only [h₁, h₂, Option.getD_some] at h
      exact hf s₁ s₂ s₁' h₁ (h ▸ h₂)
    · intro s' hs'
      rcases (Finset.mem_filter.mp hs').2 with ⟨s, hs⟩
      exact ⟨s, by simp [someS, hs], by simp [hs]⟩
  omega

/-- Single step along a directed cycle cover `f` on `Option S`, absorbing at `none`. -/
def stepOpt {S : Type*} (f : S → Option S) : Option S → Option S
  | none => none
  | some s => f s

/-- `stepOpt f` fixes `none`. -/
@[simp] theorem stepOpt_none {S : Type*} (f : S → Option S) : stepOpt f none = none := by rfl

/-- `stepOpt f` evaluates to `f s` on `some s`. -/
@[simp]
theorem stepOpt_some {S : Type*} (f : S → Option S) (s : S) : stepOpt f (some s) = f s := by rfl

/-- Every iterate `(stepOpt f)^[n]` fixes `none`. -/
theorem stepOpt_iter_none {S : Type*} (f : S → Option S) (n : ℕ) :
    (stepOpt f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => simp [ih]

/-- An element `s : S` reaches `none` under `f` if iterating `stepOpt f` from `some s` hits
`none` in finitely many steps. -/
def reachesNone {S : Type*} (f : S → Option S) (s : S) : Prop :=
  ∃ k : ℕ, (stepOpt f)^[k] (some s) = none

/-- Definitional equivalence for `reachesNone`. -/
@[simp]
theorem reachesNone_iff {S : Type*} (f : S → Option S) (s : S) :
    reachesNone f s ↔ ∃ k : ℕ, (stepOpt f)^[k] (some s) = none := Iff.rfl

/-- On a finite type `S`, `reachesNone f s` holds iff `some s` hits `none` within
`Fintype.card S + 1` steps. -/
theorem reachesNone_iff_fin {S : Type*} [Fintype S] (f : S → Option S) (s : S) :
    reachesNone f s ↔ ∃ k : Fin (Fintype.card S + 1), (stepOpt f)^[(k : ℕ)] (some s) = none := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk⟩⟩
  classical
  let k₀ := Nat.find h
  by_cases hlt : k₀ < Fintype.card S + 1
  · exact ⟨⟨k₀, hlt⟩, Nat.find_spec h⟩
  · exfalso
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card S + 2) ↦ (stepOpt f)^[(i : ℕ)] (some s)) (by simp)
    wlog hlt_ij : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    have hk₁ : (stepOpt f)^[k₀ - ((j : ℕ) - (i : ℕ))] (some s) = none := by
      have hsum : (k₀ - (j : ℕ)) + (i : ℕ) = k₀ - ((j : ℕ) - (i : ℕ)) := by omega
      rw [← hsum, Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega)]
      exact Nat.find_spec h
    exact Nat.find_min h (by omega) hk₁

/-- Decidability of `reachesNone f s` on finite types. -/
instance instDecidableReachesNone {S : Type*} [Fintype S]
    (f : S → Option S) (s : S) : Decidable (reachesNone f s) :=
  decidable_of_iff _ (reachesNone_iff_fin f s).symm

/-- A cycle cover `f : S → Option S` has no pure cycles (cycles disjoint from the pivot `none`)
when every vertex in `S` reaches `none` along `f`. -/
def NoPureCycles {S : Type*} (f : S → Option S) : Prop :=
  ∀ s : S, reachesNone f s

/-- Definitional equivalence for `NoPureCycles`. -/
@[simp]
theorem noPureCycles_iff {S : Type*} (f : S → Option S) :
    NoPureCycles f ↔ ∀ s : S, reachesNone f s := Iff.rfl

/-- Decidability of `NoPureCycles` on finite types. -/
instance instDecidablePredNoPureCycles {S : Type*} [Fintype S] :
    DecidablePred (NoPureCycles (S := S)) :=
  fun f ↦ decidable_of_iff _ (noPureCycles_iff f).symm

/-- Weight of a cycle cover `f : S → Option S` in a matrix `M : Matrix (Option S) (Option S) ℝ`,
multiplying outgoing weights from `S` by outgoing pivot weights from `none` to `outNone f`. -/
noncomputable def cycleCoverWeight {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (f : S → Option S) : ℝ :=
  (∏ s : S, Option.elim (f s) (M (some s) none) fun s' ↦ M (some s) (some s')) *
    (∏ s' ∈ outNone f, M none (some s'))

/-- Definitional equation for `cycleCoverWeight`. -/
theorem cycleCoverWeight_def {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (f : S → Option S) :
    cycleCoverWeight M f =
      (∏ s : S, Option.elim (f s) (M (some s) none) fun s' ↦ M (some s) (some s')) *
        (∏ s' ∈ outNone f, M none (some s')) := by rfl

/-- `cycleCoverWeight M f` is non-negative whenever `M` is entrywise non-negative. -/
theorem cycleCoverWeight_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix (Option S) (Option S) ℝ} (hM : ∀ x y, 0 ≤ M x y) (f : S → Option S) :
    0 ≤ cycleCoverWeight M f := by
  refine mul_nonneg (Finset.prod_nonneg fun s _ ↦ ?_) (Finset.prod_nonneg fun s' _ ↦ hM _ _)
  cases f s <;> exact hM _ _

/-- Permutation of `S` obtained from a cycle cover `f` by matching `inNone f` with `outNone f`
via `e`. -/
noncomputable def permOfCycleCover {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (e : inNone f ≃ outNone f) : Equiv.Perm S :=
  let πFun : S → S := fun s ↦ if hs : s ∈ inNone f then (e ⟨s, hs⟩).1 else (f s).getD s
  have hinj : Function.Injective πFun := by
    intro s₁ s₂ h
    simp only [πFun] at h
    by_cases h₁ : s₁ ∈ inNone f <;> by_cases h₂ : s₂ ∈ inNone f
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · simp only [h₁, h₂, ↓reduceDIte] at h
      rcases Option.ne_none_iff_exists'.mp (by simpa [mem_inNone] using h₂) with ⟨s₂', hs₂'⟩
      rw [hs₂', Option.getD_some] at h
      exact absurd (h ▸ hs₂') (mem_outNone.mp (e ⟨s₁, h₁⟩).2 s₂)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      rcases Option.ne_none_iff_exists'.mp (by simpa [mem_inNone] using h₁) with ⟨s₁', hs₁'⟩
      rw [hs₁', Option.getD_some] at h
      exact absurd (h.symm ▸ hs₁') (mem_outNone.mp (e ⟨s₂, h₂⟩).2 s₁)
    · simp only [h₁, h₂, ↓reduceDIte] at h
      rcases Option.ne_none_iff_exists'.mp (by simpa [mem_inNone] using h₁) with ⟨s₁', hs₁'⟩
      rcases Option.ne_none_iff_exists'.mp (by simpa [mem_inNone] using h₂) with ⟨s₂', hs₂'⟩
      rw [hs₁', hs₂', Option.getD_some, Option.getD_some] at h
      exact hf s₁ s₂ s₁' hs₁' (h ▸ hs₂')
  Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hinj, rfl⟩)

private theorem permOfCycleCover_apply_in {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (e : inNone f ≃ outNone f) {s : S}
    (hs : s ∈ inNone f) : permOfCycleCover f hf e s = (e ⟨s, hs⟩).1 := by
  dsimp only [permOfCycleCover]; rw [Equiv.ofBijective_apply]; split_ifs; rfl

private theorem permOfCycleCover_apply_out {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (e : inNone f ≃ outNone f) {s s' : S}
    (hs : f s = some s') : permOfCycleCover f hf e s = s' := by
  have hnot : s ∉ inNone f := by simp [mem_inNone, hs]
  dsimp only [permOfCycleCover]; rw [Equiv.ofBijective_apply]; split_ifs; simp [hs]

/-- Bijection between pairs `(π, T)` of a permutation and a marked subset, and pairs `(f, e)` of a
cycle cover and a pivot matching `inNone f ≃ outNone f`. -/
noncomputable def permFinsetEquivCycleCover {S : Type*} [Fintype S] [DecidableEq S] :
    Equiv.Perm S × Finset S ≃
      Σ f : {f : S → Option S // IsCycleCover f}, (inNone f.1 ≃ outNone f.1) where
  toFun p :=
    let f : S → Option S := fun s ↦ if s ∈ p.2 then none else some (p.1 s)
    have hf : IsCycleCover f := fun s₁ s₂ s' h₁ h₂ ↦ by
      simp only [f] at h₁ h₂; split_ifs at h₁ h₂
      exact p.1.injective (Option.some.inj (h₁.trans h₂.symm))
    have hin : inNone f = p.2 := by ext s; simp [f, mem_inNone]
    have hout : ∀ s ∈ p.2, p.1 s ∈ outNone f := fun s hs ↦ mem_outNone.mpr fun u hu ↦ by
      simp only [f] at hu; split_ifs at hu with huT
      exact huT (p.1.injective (Option.some.inj hu) ▸ hs)
    have hout_inv : ∀ s' ∈ outNone f, p.1.symm s' ∈ inNone f := fun s' hs' ↦ by
      rw [mem_inNone]; by_cases hm : p.1.symm s' ∈ p.2
      · simp [f, hm]
      · exact absurd (by simp [f, hm]) (mem_outNone.mp hs' (p.1.symm s'))
    ⟨⟨f, hf⟩,
      { toFun := fun ⟨s, hs⟩ ↦ ⟨p.1 s, hout s (hin ▸ hs)⟩
        invFun := fun ⟨s', hs'⟩ ↦ ⟨p.1.symm s', hout_inv s' hs'⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext; simp
        right_inv := fun ⟨_, _⟩ ↦ by ext; simp }⟩
  invFun q := (permOfCycleCover q.1.1 q.1.2 q.2, inNone q.1.1)
  left_inv p := by
    rcases p with ⟨π, T⟩
    refine Prod.ext (Equiv.ext fun s ↦ ?_) (by ext s; simp [mem_inNone])
    by_cases hs : s ∈ T
    · rw [permOfCycleCover_apply_in _ _ _ (by simp [mem_inNone, hs])]; rfl
    · rw [permOfCycleCover_apply_out _ _ _ (ite_eq_right_iff.mpr fun h ↦ absurd h hs)]
  right_inv q := by
    rcases q with ⟨⟨f, hf⟩, e⟩
    have hf_eq : (fun s ↦ if s ∈ inNone f then none else
        some (permOfCycleCover f hf e s)) = f := by
      ext s; by_cases hs : s ∈ inNone f
      · simp [hs, mem_inNone.mp hs]
      · rcases Option.ne_none_iff_exists'.mp (by simpa [mem_inNone] using hs) with ⟨s', hs'⟩
        simp [hs, permOfCycleCover_apply_out f hf e hs', hs']
    have hext : ∀ {f₁ f₂ : {f : S → Option S // IsCycleCover f}} (h : f₁.1 = f₂.1)
        {e₁ : inNone f₁.1 ≃ outNone f₁.1} {e₂ : inNone f₂.1 ≃ outNone f₂.1},
        (∀ s (h₁ : s ∈ inNone f₁.1) (h₂ : s ∈ inNone f₂.1),
          (e₁ ⟨s, h₁⟩).1 = (e₂ ⟨s, h₂⟩).1) →
        (⟨f₁, e₁⟩ : Σ f : {f : S → Option S // IsCycleCover f}, (inNone f.1 ≃ outNone f.1)) =
          ⟨f₂, e₂⟩ := by
      intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h e₁ e₂ he
      dsimp only at h; subst h; congr 1; ext ⟨s, hs⟩; exact he s hs hs
    exact hext hf_eq fun s _ h₂ ↦ permOfCycleCover_apply_in f hf e h₂

/-- The pivot-entry set of `permFinsetEquivCycleCover (π, T)` equals `T`. -/
@[simp]
theorem permFinsetEquivCycleCover_inNone {S : Type*} [Fintype S] [DecidableEq S]
    (p : Equiv.Perm S × Finset S) :
    inNone (permFinsetEquivCycleCover p).1.1 = p.2 := by
  ext s; simp [permFinsetEquivCycleCover, mem_inNone]

/-- Evaluation of the underlying cycle-cover map of `permFinsetEquivCycleCover p`. -/
theorem permFinsetEquivCycleCover_apply_fn {S : Type*} [Fintype S] [DecidableEq S]
    (p : Equiv.Perm S × Finset S) (s : S) :
    (permFinsetEquivCycleCover p).1.1 s = if s ∈ p.2 then none else some (p.1 s) := by rfl

/-- First projection of `permFinsetEquivCycleCover.symm q` recovers `permOfCycleCover`. -/
theorem permFinsetEquivCycleCover_symm_fst {S : Type*} [Fintype S] [DecidableEq S]
    (q : Σ f : {f : S → Option S // IsCycleCover f}, (inNone f.1 ≃ outNone f.1)) :
    (permFinsetEquivCycleCover.symm q).1 = permOfCycleCover q.1.1 q.1.2 q.2 := by rfl

/-- Evaluation of `permFinsetEquivCycleCover.symm q` without unfolding
`permFinsetEquivCycleCover`. -/
@[simp]
theorem permFinsetEquivCycleCover_symm_apply {S : Type*} [Fintype S] [DecidableEq S]
    (q : Σ f : {f : S → Option S // IsCycleCover f}, (inNone f.1 ≃ outNone f.1)) :
    permFinsetEquivCycleCover.symm q = (permOfCycleCover q.1.1 q.1.2 q.2, inNone q.1.1) := by rfl

/-- Least number of steps for `s` to hit `none` under a pure-cycle-free cover `f`. -/
noncomputable def stepsToNone {S : Type*} (f : S → Option S) (hn : NoPureCycles f)
    (s : S) : ℕ := by classical exact Nat.find (hn s)

/-- For a pure-cycle-free cover `f`, `stepsToNone f hn s` is strictly positive. -/
theorem stepsToNone_pos {S : Type*} (f : S → Option S) (hn : NoPureCycles f) (s : S) :
    0 < stepsToNone f hn s := by
  classical
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    have hs : (stepOpt f)^[stepsToNone f hn s] (some s) = none := Nat.find_spec (hn s)
    rw [h0, Function.iterate_zero_apply] at hs
    contradiction

/-- Iterating `stepOpt f` from `some s` for `stepsToNone f hn s` steps hits `none`. -/
theorem stepsToNone_spec {S : Type*} (f : S → Option S) (hn : NoPureCycles f) (s : S) :
    (stepOpt f)^[stepsToNone f hn s] (some s) = none := by classical exact Nat.find_spec (hn s)

/-- Before `stepsToNone f hn s` steps, iterating `stepOpt f` from `some s` stays in `some`. -/
theorem stepsToNone_lt {S : Type*} (f : S → Option S) (hn : NoPureCycles f) (s : S)
    {j : ℕ} (hj : j < stepsToNone f hn s) : (stepOpt f)^[j] (some s) ≠ none := by
  classical exact Nat.find_min (hn s) hj

/-- Terminal vertex in `inNone f` reached from `s` just before hitting `none`. -/
noncomputable def termOf {S : Type*} (f : S → Option S) (hn : NoPureCycles f) (s : S) : S :=
  Option.get ((stepOpt f)^[stepsToNone f hn s - 1] (some s))
    (Option.isSome_iff_ne_none.mpr
      (stepsToNone_lt f hn s (Nat.sub_lt (stepsToNone_pos f hn s) one_pos)))

/-- After `stepsToNone f hn s - 1` steps from `some s`, `stepOpt f` reaches
`some (termOf f hn s)`. -/
theorem some_termOf {S : Type*} (f : S → Option S) (hn : NoPureCycles f) (s : S) :
    (stepOpt f)^[stepsToNone f hn s - 1] (some s) = some (termOf f hn s) :=
  (Option.some_get _).symm

/-- For every `s : S`, `termOf f hn s` belongs to `inNone f`. -/
theorem termOf_inNone {S : Type*} [Fintype S]
    (f : S → Option S) (hn : NoPureCycles f) (s : S) : termOf f hn s ∈ inNone f := by
  rw [mem_inNone]
  change stepOpt f (some (termOf f hn s)) = none
  rw [← some_termOf f hn s,
    ← Function.iterate_succ_apply' (stepOpt f) (stepsToNone f hn s - 1) (some s),
    Nat.succ_eq_add_one, Nat.sub_add_cancel (stepsToNone_pos f hn s)]
  exact stepsToNone_spec f hn s

private lemma stepOpt_iter_back {S : Type*} {f : S → Option S} (hf : IsCycleCover f) :
    ∀ k₁ k₂ : ℕ, ∀ s₁ s₂ r : S, k₁ ≤ k₂ →
      (stepOpt f)^[k₁] (some s₁) = some r → (stepOpt f)^[k₂] (some s₂) = some r →
      (stepOpt f)^[k₂ - k₁] (some s₂) = some s₁ := by
  intro k₁
  induction k₁ with
  | zero => intro k₂ s₁ s₂ r _ h₁ h₂; simpa [Option.some.inj h₁] using h₂
  | succ m ih =>
    intro k₂ s₁ s₂ r hle h₁ h₂
    obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ ≠ 0)
    rw [Function.iterate_succ_apply'] at h₁ h₂
    cases hm₁ : (stepOpt f)^[m] (some s₁) with
    | none => rw [hm₁, stepOpt_none] at h₁; contradiction
    | some u₁ =>
      cases hm₂ : (stepOpt f)^[k₂'] (some s₂) with
      | none => rw [hm₂, stepOpt_none] at h₂; contradiction
      | some u₂ =>
        rw [hm₁, stepOpt_some] at h₁; rw [hm₂, stepOpt_some] at h₂
        rw [Nat.succ_sub_succ]
        exact ih k₂' s₁ s₂ u₁ (Nat.le_of_succ_le_succ hle) hm₁ (hf u₁ u₂ r h₁ h₂ ▸ hm₂)

/-- Path-endpoint bijection `outNone f ≃ inNone f` for a pure-cycle-free cycle cover `f`. -/
noncomputable def exitOf {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (hn : NoPureCycles f) : outNone f ≃ inNone f :=
  let g : outNone f → inNone f := fun s' ↦ ⟨termOf f hn s'.1, termOf_inNone f hn s'.1⟩
  have hinj : Function.Injective g := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h ↦ by
    have hterm : termOf f hn s₁ = termOf f hn s₂ := congrArg Subtype.val h
    have heq : ∀ {a b : S} {ka kb : ℕ}, a ∈ outNone f → ka ≤ kb →
        (stepOpt f)^[ka] (some a) = some (termOf f hn s₁) →
        (stepOpt f)^[kb] (some b) = some (termOf f hn s₁) → a = b := by
      intro a b ka kb ha hle ha' hb'
      have hback := stepOpt_iter_back hf ka kb a b _ hle ha' hb'
      cases hd : kb - ka with
      | zero => rw [hd] at hback; exact (Option.some.inj hback).symm
      | succ d =>
        rw [hd, Function.iterate_succ_apply'] at hback
        cases hv : (stepOpt f)^[d] (some b) with
        | none => rw [hv, stepOpt_none] at hback; contradiction
        | some v => rw [hv, stepOpt_some] at hback; exact absurd hback (mem_outNone.mp ha v)
    rcases le_total (stepsToNone f hn s₁ - 1) (stepsToNone f hn s₂ - 1) with hle | hle
    · exact Subtype.ext (heq hs₁ hle (some_termOf f hn s₁) (hterm ▸ some_termOf f hn s₂))
    · exact Subtype.ext (heq hs₂ hle (hterm ▸ some_termOf f hn s₂) (some_termOf f hn s₁)).symm
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by simp only [Fintype.card_coe]; exact (card_inNone_eq_card_outNone hf).symm⟩)

private lemma permOfCycleCover_pow_termOf {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (hn : NoPureCycles f) (e : inNone f ≃ outNone f) :
    ∀ k : ℕ, ∀ s : S, k < stepsToNone f hn s →
      (permOfCycleCover f hf e ^ k) s = ((stepOpt f)^[k] (some s)).getD s ∧
      ∀ j < k, (permOfCycleCover f hf e ^ j) s ∉ inNone f := by
  intro k
  induction k with
  | zero => intro s _; exact ⟨rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro s hk
    have hfs_ne : f s ≠ none := by
      simpa [Function.iterate_one, stepOpt_some] using stepsToNone_lt f hn s (by omega : 1 < _)
    rcases Option.ne_none_iff_exists'.mp hfs_ne with ⟨s', hs'⟩
    have hsteps : stepsToNone f hn s = stepsToNone f hn s' + 1 := by
      classical
      simp only [stepsToNone]
      refine le_antisymm (Nat.find_le (by
        rw [Function.iterate_succ_apply, stepOpt_some, hs']; exact Nat.find_spec (hn s'))) ?_
      have hpos : 0 < Nat.find (hn s) := stepsToNone_pos f hn s
      have hspec := Nat.find_spec (hn s)
      rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply, stepOpt_some, hs'] at hspec
      have hle : Nat.find (hn s') ≤ Nat.find (hn s) - 1 := Nat.find_le hspec
      omega
    obtain ⟨ih_eq, ih_not⟩ := ih s' (by omega)
    have hπs := permOfCycleCover_apply_out f hf e hs'
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply, hπs, ih_eq, Function.iterate_succ_apply, stepOpt_some,
        hs']
      rcases Option.ne_none_iff_exists'.mp
          (stepsToNone_lt f hn s' (by omega : k < stepsToNone f hn s')) with ⟨u, hu⟩
      simp [hu]
    · cases j with
      | zero => simp [mem_inNone, hs']
      | succ j =>
        rw [pow_succ, Equiv.Perm.mul_apply, hπs]
        exact ih_not j (Nat.lt_of_succ_lt_succ hj)

/-- Cutting a full cycle `π` along any nonempty subset `T` yields a pure-cycle-free pivot cover. -/
theorem noPureCycles_of_isFullCycle {S : Type*} [Fintype S] [DecidableEq S]
    {π : Equiv.Perm S} {T : Finset S} (hπ : Equiv.Perm.IsFullCycle π) (hT : 1 ≤ T.card) :
    NoPureCycles (permFinsetEquivCycleCover (π, T)).1.1 := by
  classical
  intro s
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨k, hk⟩ := Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq.mp hπ s r
  have hex : ∃ m : ℕ, (π ^ m) s ∈ T := ⟨k, hk ▸ hr⟩
  let m₀ := Nat.find hex
  have hstep : ∀ j ≤ m₀, (stepOpt (permFinsetEquivCycleCover (π, T)).1.1)^[j] (some s) =
      some ((π ^ j) s) := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), stepOpt_some]
      have hj_not : (π ^ j) s ∉ T := Nat.find_min hex (by omega)
      change (if (π ^ j) s ∈ T then none else some (π ((π ^ j) s))) = some ((π ^ (j + 1)) s)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_not, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨m₀ + 1, ?_⟩
  rw [Function.iterate_succ_apply', hstep m₀ le_rfl, stepOpt_some]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.find_spec hex) h

/-- For a pure-cycle-free cover `f`, `permOfCycleCover f hf e` is a full cycle on `S` if and only
if `e.trans (exitOf f hf hn)` is a full cycle on `inNone f`. -/
theorem isFullCycle_permOfCycleCover_iff {S : Type*} [Fintype S] [DecidableEq S]
    (f : S → Option S) (hf : IsCycleCover f) (hn : NoPureCycles f) (e : inNone f ≃ outNone f) :
    Equiv.Perm.IsFullCycle (permOfCycleCover f hf e) ↔
      Equiv.Perm.IsFullCycle (e.trans (exitOf f hf hn)) := by
  rw [Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq,
    Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq]
  let π := permOfCycleCover f hf e
  let τ := e.trans (exitOf f hf hn)
  have hreach_term : ∀ x : S, (π ^ (stepsToNone f hn x - 1)) x = termOf f hn x := fun x ↦ by
    have h := (permOfCycleCover_pow_termOf f hf hn e _ x
      (Nat.sub_lt (stepsToNone_pos f hn x) one_pos)).1
    rwa [some_termOf f hn x, Option.getD_some] at h
  have hjump : ∀ r : inNone f, ∃ m : ℕ, 0 < m ∧ (π ^ m) r.1 = (τ r).1 ∧
      ∀ j, 0 < j → j < m → (π ^ j) r.1 ∉ inNone f := fun r ↦ by
    let k := stepsToNone f hn (e r).1 - 1
    have hk : k < stepsToNone f hn (e r).1 := Nat.sub_lt (stepsToNone_pos f hn _) one_pos
    obtain ⟨hpow, hnot⟩ := permOfCycleCover_pow_termOf f hf hn e k (e r).1 hk
    refine ⟨k + 1, Nat.succ_pos k, ?_, fun j hj1 hj2 ↦ ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply, permOfCycleCover_apply_in f hf e r.2, hpow,
        some_termOf f hn _, Option.getD_some]; rfl
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [pow_succ, Equiv.Perm.mul_apply, permOfCycleCover_apply_in f hf e r.2]
      exact hnot j' (Nat.lt_of_succ_lt_succ hj2)
  constructor
  · intro hπ r₁ r₂
    obtain ⟨m, hm⟩ := hπ r₁.1 r₂.1
    suffices ∀ m : ℕ, ∀ a b : inNone f, (π ^ m) a.1 = b.1 → ∃ t : ℕ, (τ ^ t) a = b from
      this m r₁ r₂ hm
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b hab
      cases m with
      | zero => exact ⟨0, Subtype.ext hab⟩
      | succ m' =>
        obtain ⟨d, hd_pos, hd_eq, hd_not⟩ := hjump a
        have hd_le : d ≤ m' + 1 := by
          by_contra hlt; exact absurd (hab ▸ b.2) (hd_not _ (Nat.succ_pos _) (by omega))
        have hab' : (π ^ (m' + 1 - d)) (τ a).1 = b.1 := by
          rw [← hd_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hd_le]; exact hab
        obtain ⟨t, ht⟩ := ih (m' + 1 - d) (Nat.sub_lt (Nat.succ_pos m') hd_pos) (τ a) b hab'
        exact ⟨t + 1, by rw [pow_succ, Equiv.Perm.mul_apply, ht]⟩
  · intro hτ x y
    let rx : inNone f := ⟨termOf f hn x, termOf_inNone f hn x⟩
    let ry : inNone f := ⟨termOf f hn y, termOf_inNone f hn y⟩
    obtain ⟨t, ht⟩ := hτ rx ry
    have hτ_pow : ∀ t : ℕ, ∀ a : inNone f, ∃ d : ℕ, (π ^ d) a.1 = ((τ ^ t) a).1 := fun t ↦ by
      induction t with
      | zero => intro a; exact ⟨0, rfl⟩
      | succ t ih =>
        intro a; obtain ⟨d₁, _, hd₁, _⟩ := hjump a; obtain ⟨d₂, hd₂⟩ := ih (τ a)
        exact ⟨d₂ + d₁, by rw [pow_add, Equiv.Perm.mul_apply, hd₁, hd₂, ← Equiv.Perm.mul_apply,
          ← pow_succ]⟩
    obtain ⟨d, hd⟩ := hτ_pow t rx; rw [ht] at hd
    let ky := stepsToNone f hn y - 1
    let N := orderOf π
    have hord : 0 < N := orderOf_pos_iff.mpr (isOfFinOrder_of_finite π)
    have hpowN : π ^ ((ky + 1) * N) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hy_reach : (π ^ ky) y = ry.1 := hreach_term y
    have hy_back : (π ^ ((ky + 1) * N - ky)) ry.1 = y := by
      have hle : ky ≤ (ky + 1) * N := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hord)
      rw [← hy_reach, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hpowN,
        Equiv.Perm.one_apply]
    refine ⟨((ky + 1) * N - ky) + d + (stepsToNone f hn x - 1), ?_⟩
    rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hreach_term x, hd, hy_back]

end CycleCovers

end Papers.arxiv_2509_08121
