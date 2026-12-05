module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Basic.Real.Basic
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Cslib.Foundations.Relation.Termination
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Ramsey Quantifier Semantics and Termination Characterization

This module formalizes the foundational definitions and Section 1 liveness/termination
characterization of Lichtner, Bergsträßer, Ganardi, Lin, and Zetzsche,
*Fast Ramsey Quantifier Elimination in LIRA (with applications to liveness checking)*
(`arXiv:2511.05323`).

## Main definitions

* `Papers.arxiv_2511_05323.RamseyExists`: Semantics of the Ramsey quantifier
  `∃^ram x, y : φ(x, y)` (Equation (1), `main.tex:119-127`), holding iff there exists an
  infinite sequence of pairwise distinct elements forming a directed clique for `φ`.
* `Papers.arxiv_2511_05323.RamseyQuantifier`: Parameterized Ramsey quantifier
  `∃^ram x, y : φ(x, y, z)`.
* `Papers.arxiv_2511_05323.TerminatesFrom`: Termination of a transition relation `T` from
  a set of initial states `Start`, defined directly via `Cslib`'s `Relation.SN`.

## Main results

* `Papers.arxiv_2511_05323.ramseyExists_or_iff`: Ramsey quantifiers distribute over binary
  disjunctions (via `Cslib.infinite_graph_ramsey`).
* `Papers.arxiv_2511_05323.ramseyExists_exists_of_split`: Soundness of lifting an inner
  existential quantifier via split Ramsey variables (`main.tex:228`).
* `Papers.arxiv_2511_05323.terminatesFrom_iff_not_ramsey_and_not_cycle`: Exact
  characterization of termination from `Start` via the transitive closure `R = TransGen T`
  using a Ramsey quantifier and a cycle query (`main.tex:128-137`).
* `Papers.arxiv_2511_05323.terminatesFrom_real_iff`: Specialization to transition relations
  on `Fin k → ℝ` (`main.tex:129-137`).
* `Papers.arxiv_2511_05323.terminating_iff_not_ramsey_and_not_cycle`: Global termination
  characterization for `Relation.Terminating T`.
-/

public section

namespace Papers.arxiv_2511_05323

/-- Semantics of the Ramsey quantifier `∃^ram x, y : φ x y` (`main.tex:119-127`, Eq. (1)):
there exists an infinite sequence `a : ℕ → α` of pairwise distinct elements such that
`φ (a i) (a j)` holds for all `i < j`. -/
def RamseyExists {α : Type*} (φ : α → α → Prop) : Prop :=
  ∃ a : ℕ → α, Function.Injective a ∧ ∀ i j, i < j → φ (a i) (a j)

/-- Parameterized Ramsey quantifier `∃^ram x, y : φ x y c` (`main.tex:119-127`, Eq. (1)). -/
def RamseyQuantifier {α γ : Type*} (φ : α → α → γ → Prop) (c : γ) : Prop :=
  RamseyExists (fun x y => φ x y c)

/-- Unfolding characterization of `RamseyExists`. -/
theorem ramseyExists_iff {α : Type*} {φ : α → α → Prop} :
    RamseyExists φ ↔ ∃ a : ℕ → α, Function.Injective a ∧ ∀ i j, i < j → φ (a i) (a j) :=
  Iff.rfl

/-- Unfolding characterization of `RamseyQuantifier`. -/
theorem ramseyQuantifier_iff {α γ : Type*} {φ : α → α → γ → Prop} {c : γ} :
    RamseyQuantifier φ c ↔ RamseyExists (fun x y => φ x y c) :=
  Iff.rfl

/-- Monotonicity of `RamseyExists` in the relation `φ`. -/
theorem RamseyExists.mono {α : Type*} {φ ψ : α → α → Prop}
    (h : RamseyExists φ) (himp : ∀ x y, φ x y → ψ x y) : RamseyExists ψ := by
  obtain ⟨a, ha, hclique⟩ := h
  exact ⟨a, ha, fun i j hij => himp _ _ (hclique i j hij)⟩

/-- Any strictly increasing subsequence of a Ramsey clique is again a Ramsey clique. -/
theorem ramseyClique_comp_strictMono {α : Type*} {φ : α → α → Prop} {a : ℕ → α}
    (ha : Function.Injective a) (hclique : ∀ i j, i < j → φ (a i) (a j))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Function.Injective (a ∘ σ) ∧ ∀ i j, i < j → φ (a (σ i)) (a (σ j)) :=
  ⟨ha.comp hσ.injective, fun _ _ hij => hclique _ _ (hσ hij)⟩

/-- No finite carrier admits an infinite directed clique. -/
theorem not_ramseyExists_of_finite {α : Type*} [Finite α] (φ : α → α → Prop) :
    ¬ RamseyExists φ := by
  rintro ⟨a, ha, -⟩
  exact not_infinite_iff_finite.mpr ‹Finite α› (Infinite.of_injective a ha)

/-- Ramsey coloring helper on `ℕ`: for any coloring of ordered pairs `(i, j)` (`i < j`)
with finitely many colors, there exists a color `c` and a strictly increasing sequence
`σ : ℕ → ℕ` monochromatic for `c`. Built directly on `Cslib.infinite_graph_ramsey`. -/
theorem exists_monochromatic_strictMono {Color : Type*} [Finite Color]
    (color : ℕ → ℕ → Color) :
    ∃ c : Color, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i j, i < j → color (σ i) (σ j) = c := by
  classical
  cases isEmpty_or_nonempty Color with
  | inl hE => exact hE.elim (color 0 1)
  | inr hNE =>
    let d : Color := Classical.arbitrary Color
    let symColor : Finset ℕ → Color := fun e =>
      if h : e.Nonempty then
        let m := e.min' h
        let M := e.max' h
        color m M
      else d
    obtain ⟨c, s, hs_inf, hmono⟩ := Cslib.infinite_graph_ramsey (Vertex := ℕ) symColor
    refine ⟨c, Nat.nth (· ∈ s), Nat.nth_strictMono hs_inf, fun i j hij => ?_⟩
    have hi : Nat.nth (· ∈ s) i ∈ s := Nat.nth_mem_of_infinite hs_inf i
    have hj : Nat.nth (· ∈ s) j ∈ s := Nat.nth_mem_of_infinite hs_inf j
    have hlt : Nat.nth (· ∈ s) i < Nat.nth (· ∈ s) j := Nat.nth_strictMono hs_inf hij
    let e : Finset ℕ := {Nat.nth (· ∈ s) i, Nat.nth (· ∈ s) j}
    have hcard : e.card = 2 := Finset.card_pair (ne_of_lt hlt)
    have hsub : (e : Set ℕ) ⊆ s := by
      intro x hx
      simp only [e, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcol := hmono e hcard hsub
    have hne : e.Nonempty := ⟨Nat.nth (· ∈ s) i, by simp [e]⟩
    have hmin : e.min' hne = Nat.nth (· ∈ s) i := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp [e])
      · apply Finset.le_min'
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact le_rfl
        · exact le_of_lt hlt
    have hmax : e.max' hne = Nat.nth (· ∈ s) j := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact le_of_lt hlt
        · exact le_rfl
      · exact Finset.le_max' _ _ (by simp [e])
    simpa only [symColor, hne, ↓reduceDIte, hmin, hmax] using hcol

/-- Ramsey quantifiers distribute over binary disjunctions (via `Cslib.infinite_graph_ramsey`). -/
theorem ramseyExists_or_iff {α : Type*} {φ ψ : α → α → Prop} :
    RamseyExists (fun x y => φ x y ∨ ψ x y) ↔ RamseyExists φ ∨ RamseyExists ψ := by
  classical
  constructor
  · rintro ⟨a, ha, hclique⟩
    let col : ℕ → ℕ → Bool := fun i j => decide (φ (a i) (a j))
    obtain ⟨c, σ, hσ, hmono⟩ := exists_monochromatic_strictMono col
    cases c with
    | true =>
      left
      refine ⟨a ∘ σ, ha.comp hσ.injective, fun i j hij => ?_⟩
      have hc := hmono i j hij
      simp only [col, decide_eq_true_eq] at hc
      exact hc
    | false =>
      right
      refine ⟨a ∘ σ, ha.comp hσ.injective, fun i j hij => ?_⟩
      have hc := hmono i j hij
      simp only [col, decide_eq_false_iff_not] at hc
      exact (hclique _ _ (hσ hij)).resolve_left hc
  · rintro (h | h)
    · exact h.mono fun _ _ hp => Or.inl hp
    · exact h.mono fun _ _ hq => Or.inr hq

/-- Soundness of replacing an inner existential quantifier `∃ e, θ x y e` with additional
Ramsey-quantified components `(e₁, e₂)` combined via `combine` (`main.tex:228`). -/
theorem ramseyExists_exists_of_split {α β : Type*}
    {θ : α → α → β → Prop} (combine : β → β → β)
    (h : RamseyExists (fun p q : α × β × β =>
      p.1 ≠ q.1 ∧ θ p.1 q.1 (combine p.2.1 q.2.2))) :
    RamseyExists (fun x y => ∃ e : β, θ x y e) := by
  obtain ⟨a, _, hclique⟩ := h
  refine ⟨fun n => (a n).1, ?_, fun i j hij => ⟨combine (a i).2.1 (a j).2.2, (hclique i j hij).2⟩⟩
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hclique i j hlt).1
  · rfl
  · exact absurd hij.symm (hclique j i hgt).1

/-- A transition system `(Start, T)` terminates iff every initial state in `Start` is strongly
normalizing (`Relation.SN` from `Cslib.Foundations.Relation.Defs`) under `T`. -/
def TerminatesFrom {α : Type*} (Start : α → Prop) (T : α → α → Prop) : Prop :=
  ∀ s, Start s → Relation.SN T s

/-- `TerminatesFrom Start T` holds iff there is no infinite `T`-run starting from a state in
`Start` (bridging `Cslib`'s `Relation.SN.iff_isEmpty_chain`). -/
theorem terminatesFrom_iff_no_inf_run {α : Type*} {Start : α → Prop} {T : α → α → Prop} :
    TerminatesFrom Start T ↔
      ¬ ∃ f : ℕ → α, Start (f 0) ∧ ∀ n, T (f n) (f (n + 1)) := by
  constructor
  · rintro hterm ⟨f, h0, hstep⟩
    have hsn := (Relation.SN.iff_isEmpty_chain (r := T) (x := f 0)).mp (hterm (f 0) h0)
    exact hsn.false ⟨f, rfl, hstep⟩
  · intro hno s hs
    rw [Relation.SN.iff_isEmpty_chain]
    refine ⟨fun ⟨f, h0, hstep⟩ => hno ⟨f, h0 ▸ hs, hstep⟩⟩

/-- Along an infinite `T`-run `f`, every strict pair `i < j` is related by `Relation.TransGen T`. -/
private theorem transGen_of_run {α : Type*} {T : α → α → Prop} {f : ℕ → α}
    (hstep : ∀ n, T (f n) (f (n + 1))) :
    ∀ {i j}, i < j → Relation.TransGen T (f i) (f j) := by
  intro i j hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact Relation.TransGen.tail (ih hlt) (hstep k)
    · exact Relation.TransGen.single (hstep i)

/-- **Termination via Ramsey quantifiers (`main.tex:128-137`)**:
Let `R = Relation.TransGen T` be the transitive closure of a transition relation `T`.
Then `T` terminates from `Start` iff neither
`∃ z, Start z ∧ ∃^ram x, y : R z x ∧ R x y` nor
`∃ x y, Start x ∧ R x y ∧ R y y` holds. -/
theorem terminatesFrom_iff_not_ramsey_and_not_cycle {α : Type*}
    (Start : α → Prop) (T : α → α → Prop) :
    let R := Relation.TransGen T
    TerminatesFrom Start T ↔
      ¬ (∃ z, Start z ∧ RamseyExists (fun x y => R z x ∧ R x y)) ∧
      ¬ (∃ x y, Start x ∧ R x y ∧ R y y) := by
  intro R
  rw [terminatesFrom_iff_no_inf_run]
  constructor
  · intro hno
    constructor
    · rintro ⟨z, hz, a, _, hclique⟩
      have hR0 : R z (a 0) := (hclique 0 1 (by omega)).1
      have hRstep : ∀ n, R (a n) (a (n + 1)) := fun n => (hclique n (n + 1) (by omega)).2
      let g : ℕ → α := fun n => match n with | 0 => z | k + 1 => a k
      have hgstep : ∀ n, R (g n) (g (n + 1)) := by
        intro n
        cases n with
        | zero => exact hR0
        | succ k => exact hRstep k
      have hsn_T : Relation.SN T z := by
        rw [Relation.SN.iff_isEmpty_chain]
        exact ⟨fun ⟨f, h0, hf⟩ => hno ⟨f, h0 ▸ hz, hf⟩⟩
      have hsn_R : Relation.SN R z := Relation.SN.transGen hsn_T
      exact ((Relation.SN.iff_isEmpty_chain (r := R) (x := z)).mp hsn_R).false ⟨g, rfl, hgstep⟩
    · rintro ⟨x, y, hx, hxy, hyy⟩
      let g : ℕ → α := fun n => match n with | 0 => x | _ + 1 => y
      have hgstep : ∀ n, R (g n) (g (n + 1)) := by
        intro n
        cases n with
        | zero => exact hxy
        | succ _ => exact hyy
      have hsn_T : Relation.SN T x := by
        rw [Relation.SN.iff_isEmpty_chain]
        exact ⟨fun ⟨f, h0, hf⟩ => hno ⟨f, h0 ▸ hx, hf⟩⟩
      have hsn_R : Relation.SN R x := Relation.SN.transGen hsn_T
      exact ((Relation.SN.iff_isEmpty_chain (r := R) (x := x)).mp hsn_R).false ⟨g, rfl, hgstep⟩
  · rintro ⟨hnoRam, hnoCyc⟩ ⟨f, h0, hstep⟩
    by_cases hinj : Function.Injective f
    · refine hnoRam ⟨f 0, h0, fun n => f (n + 1), ?_, ?_⟩
      · intro i j hij
        have := hinj hij
        omega
      · intro i j hij
        exact ⟨transGen_of_run hstep (Nat.succ_pos i),
          transGen_of_run hstep (Nat.succ_lt_succ hij)⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hEq, hne⟩ := hinj
      wlog hlt : i < j generalizing i j
      · exact this j i hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      cases i with
      | zero =>
        have hloop : R (f 0) (f j) := transGen_of_run hstep hlt
        rw [← hEq] at hloop
        exact hnoCyc ⟨f 0, f 0, h0, hloop, hloop⟩
      | succ k =>
        have hreach : R (f 0) (f (k + 1)) := transGen_of_run hstep (Nat.succ_pos k)
        have hloop : R (f (k + 1)) (f j) := transGen_of_run hstep hlt
        rw [← hEq] at hloop
        exact hnoCyc ⟨f 0, f (k + 1), h0, hreach, hloop⟩

/-- Exact specialization of `terminatesFrom_iff_not_ramsey_and_not_cycle` to transition
relations `T` on `ℝ^k` (`Fin k → ℝ`), matching `main.tex:128-137`. -/
theorem terminatesFrom_real_iff {k : ℕ}
    (Start : (Fin k → ℝ) → Prop) (T : (Fin k → ℝ) → (Fin k → ℝ) → Prop) :
    let R := Relation.TransGen T
    TerminatesFrom Start T ↔
      ¬ (∃ z, Start z ∧ RamseyExists (fun x y => R z x ∧ R x y)) ∧
      ¬ (∃ x y, Start x ∧ R x y ∧ R y y) :=
  terminatesFrom_iff_not_ramsey_and_not_cycle Start T

/-- Global termination characterization (`Relation.Terminating T` from `Cslib`) via the
transitive closure `R = Relation.TransGen T`: `T` terminates from all states iff `R` has
neither an infinite directed clique nor a self-loop. -/
theorem terminating_iff_not_ramsey_and_not_cycle {α : Type*} (T : α → α → Prop) :
    let R := Relation.TransGen T
    Relation.Terminating T ↔ ¬ RamseyExists R ∧ ¬ ∃ y, R y y := by
  intro R
  rw [Relation.Terminating.iff_forall_sn]
  have h := terminatesFrom_iff_not_ramsey_and_not_cycle (fun _ : α => True) T
  simp only [TerminatesFrom, true_implies, true_and] at h
  rw [h]
  constructor
  · rintro ⟨hnoRam, hnoCyc⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hclique⟩
      refine hnoRam ⟨a 0, fun n => a (n + 1), ?_, ?_⟩
      · intro i j hij
        have := ha hij
        omega
      · intro i j hij
        exact ⟨hclique 0 (i + 1) (Nat.succ_pos i), hclique (i + 1) (j + 1) (Nat.succ_lt_succ hij)⟩
    · rintro ⟨y, hyy⟩
      exact hnoCyc ⟨y, y, hyy, hyy⟩
  · rintro ⟨hnoRam, hnoCyc⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hram⟩
      exact hnoRam (hram.mono fun _ _ h => h.2)
    · rintro ⟨_, y, _, hyy⟩
      exact hnoCyc ⟨y, hyy⟩

end Papers.arxiv_2511_05323
