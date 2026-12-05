module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21731.RepairL3Reduce
import Mathlib.Tactic.Tauto

/-!
# 4-Variable Truth-Table Helpers and Separation of `≤ 3`-Variable `IsNF3Repair` Shapes

This module provides 4-variable valuations (`assign4`, `assignLit4`), 4-variable truth-table
weights (`trueCount4`), 4-element AC permutation equivalence (`congr_or4_perm`), and semantic
separation for the `≤ 2`-variable (`xor2`) and 3-variable (`dual31`, `mux34`) normal forms
of the repaired `L_3` system `(Σ, B₃, Δ₃Repair)`.
-/

namespace Papers.arxiv_2507_21731

public section

universe u
/-! ### 4-Variable Valuations, Literal Assignments, and Truth-Table Weights -/

/-- Valuation setting `v₁ ↦ x`, `v₂ ↦ y`, `v₃ ↦ z`, `v₄ ↦ w`, and all other variables to `false`. -/
noncomputable def assign4 {β : Type u} (v₁ v₂ v₃ v₄ : β) (x y z w : Bool) : β → Bool :=
  fun b => by
    classical
    exact if b = v₁ then x else if b = v₂ then y else if b = v₃ then z else if b = v₄ then w
      else false

@[simp] theorem assign4_first {β : Type u} (v₁ v₂ v₃ v₄ : β) (x y z w : Bool) :
    assign4 v₁ v₂ v₃ v₄ x y z w v₁ = x := by
  classical simp [assign4]

theorem assign4_second {β : Type u} {v₁ v₂ v₃ v₄ : β} (h : v₂ ≠ v₁) (x y z w : Bool) :
    assign4 v₁ v₂ v₃ v₄ x y z w v₂ = y := by
  classical simp [assign4, h]

theorem assign4_third {β : Type u} {v₁ v₂ v₃ v₄ : β} (h1 : v₃ ≠ v₁) (h2 : v₃ ≠ v₂)
    (x y z w : Bool) : assign4 v₁ v₂ v₃ v₄ x y z w v₃ = z := by
  classical simp [assign4, h1, h2]

theorem assign4_fourth {β : Type u} {v₁ v₂ v₃ v₄ : β} (h1 : v₄ ≠ v₁) (h2 : v₄ ≠ v₂) (h3 : v₄ ≠ v₃)
    (x y z w : Bool) : assign4 v₁ v₂ v₃ v₄ x y z w v₄ = w := by
  classical simp [assign4, h1, h2, h3]

/-- Swap the first two variables of `assign4`. -/
theorem assign4_swap12 {β : Type u} {v₁ v₂ v₃ v₄ : β} (h : v₁ ≠ v₂) (x y z w : Bool) :
    assign4 v₂ v₁ v₃ v₄ y x z w = assign4 v₁ v₂ v₃ v₄ x y z w := by
  classical
  funext b; simp only [assign4]
  by_cases h1 : b = v₁
  · subst h1; simp [h]
  · by_cases h2 : b = v₂
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Swap the middle two variables of `assign4`. -/
theorem assign4_swap23 {β : Type u} {v₁ v₂ v₃ v₄ : β} (h : v₂ ≠ v₃) (x y z w : Bool) :
    assign4 v₁ v₃ v₂ v₄ x z y w = assign4 v₁ v₂ v₃ v₄ x y z w := by
  classical
  funext b; simp only [assign4]
  by_cases h1 : b = v₁
  · subst h1; simp
  · by_cases h2 : b = v₂
    · subst h2; simp [h]
    · by_cases h3 : b = v₃
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

/-- Swap the last two variables of `assign4`. -/
theorem assign4_swap34 {β : Type u} {v₁ v₂ v₃ v₄ : β} (h : v₃ ≠ v₄) (x y z w : Bool) :
    assign4 v₁ v₂ v₄ v₃ x y w z = assign4 v₁ v₂ v₃ v₄ x y z w := by
  classical
  funext b; simp only [assign4]
  by_cases h1 : b = v₁
  · subst h1; simp
  · by_cases h2 : b = v₂
    · subst h2; simp [h1]
    · by_cases h3 : b = v₃
      · subst h3; simp [h1, h2, h]
      · by_cases h4 : b = v₄
        · subst h4; simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

/-- Literal-aligned 4-variable valuation making `l₀ ↦ a`, `l₁ ↦ b`, `l₂ ↦ c`, `l₃ ↦ d` when the
four underlying variables are pairwise distinct. -/
noncomputable def assignLit4 {β : Type u} (l₀ l₁ l₂ l₃ : Lit β) (a b c d : Bool) : β → Bool :=
  assign4 l₀.var l₁.var l₂.var l₃.var
    (if l₀.pol then a else !a) (if l₁.pol then b else !b)
    (if l₂.pol then c else !c) (if l₃.pol then d else !d)

theorem Lit.eval_assignLit4_first {β : Type u} (l₀ l₁ l₂ l₃ : Lit β) (a b c d : Bool) :
    l₀.eval (assignLit4 l₀ l₁ l₂ l₃ a b c d) = a := by
  cases l₀ <;> simp [assignLit4, assign4_first]

theorem Lit.eval_assignLit4_second {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h01 : l₀.var ≠ l₁.var)
    (a b c d : Bool) : l₁.eval (assignLit4 l₀ l₁ l₂ l₃ a b c d) = b := by
  cases l₁ <;> (simp only [Lit.var_pos, Lit.var_neg] at h01; simp [assignLit4,
    assign4_second h01.symm])

theorem Lit.eval_assignLit4_third {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h02 : l₀.var ≠ l₂.var)
    (h12 : l₁.var ≠ l₂.var) (a b c d : Bool) : l₂.eval (assignLit4 l₀ l₁ l₂ l₃ a b c d) = c := by
  cases l₂ <;> (simp only [Lit.var_pos, Lit.var_neg] at h02 h12; simp [assignLit4,
    assign4_third h02.symm h12.symm])

theorem Lit.eval_assignLit4_fourth {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h03 : l₀.var ≠ l₃.var)
    (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (a b c d : Bool) :
    l₃.eval (assignLit4 l₀ l₁ l₂ l₃ a b c d) = d := by
  cases l₃ <;> (simp only [Lit.var_pos, Lit.var_neg] at h03 h13 h23; simp [assignLit4,
    assign4_fourth h03.symm h13.symm h23.symm])

theorem flip_assignLit4_first {β : Type u} (l₀ l₁ l₂ l₃ : Lit β) (a b c d : Bool) :
    (fun v => by classical
      exact if v = l₀.var then !(assignLit4 l₀ l₁ l₂ l₃ a b c d l₀.var)
        else assignLit4 l₀ l₁ l₂ l₃ a b c d v) = assignLit4 l₀ l₁ l₂ l₃ (!a) b c d := by
  classical
  funext v
  by_cases h0 : v = l₀.var
  · subst h0; simp only [assignLit4, assign4_first, ↓reduceIte]; cases l₀.pol <;> cases a <;> rfl
  · simp [assignLit4, assign4, h0]

theorem flip_assignLit4_second {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h01 : l₀.var ≠ l₁.var)
    (a b c d : Bool) :
    (fun v => by classical
      exact if v = l₁.var then !(assignLit4 l₀ l₁ l₂ l₃ a b c d l₁.var)
        else assignLit4 l₀ l₁ l₂ l₃ a b c d v) = assignLit4 l₀ l₁ l₂ l₃ a (!b) c d := by
  classical
  funext v
  by_cases h1 : v = l₁.var
  · subst h1
    simp only [assignLit4, assign4_second h01.symm, ↓reduceIte]
    cases l₁.pol <;> cases b <;> rfl
  · simp [assignLit4, assign4, h1]

theorem flip_assignLit4_third {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h02 : l₀.var ≠ l₂.var)
    (h12 : l₁.var ≠ l₂.var) (a b c d : Bool) :
    (fun v => by classical
      exact if v = l₂.var then !(assignLit4 l₀ l₁ l₂ l₃ a b c d l₂.var)
        else assignLit4 l₀ l₁ l₂ l₃ a b c d v) = assignLit4 l₀ l₁ l₂ l₃ a b (!c) d := by
  classical
  funext v
  by_cases h2 : v = l₂.var
  · subst h2
    simp only [assignLit4, assign4_third h02.symm h12.symm, ↓reduceIte]
    cases l₂.pol <;> cases c <;> rfl
  · simp [assignLit4, assign4, h2]

theorem flip_assignLit4_fourth {β : Type u} {l₀ l₁ l₂ l₃ : Lit β} (h03 : l₀.var ≠ l₃.var)
    (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (a b c d : Bool) :
    (fun v => by classical
      exact if v = l₃.var then !(assignLit4 l₀ l₁ l₂ l₃ a b c d l₃.var)
        else assignLit4 l₀ l₁ l₂ l₃ a b c d v) = assignLit4 l₀ l₁ l₂ l₃ a b c (!d) := by
  classical
  funext v
  by_cases h3 : v = l₃.var
  · subst h3
    simp only [assignLit4, assign4_fourth h03.symm h13.symm h23.symm, ↓reduceIte]
    cases l₃.pol <;> cases d <;> rfl
  · simp [assignLit4, assign4, h3]

/-- Number of satisfying assignments out of the `16` assignments on `(v₁, v₂, v₃, v₄)`. -/
noncomputable def trueCount4 {β : Type u} (c : BitCircuit β) (v₁ v₂ v₃ v₄ : β) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool × Bool × Bool =>
    c.eval (assign4 v₁ v₂ v₃ v₄ p.1 p.2.1 p.2.2.1 p.2.2.2) = true).card

/-- `LogEquiv` preserves `trueCount4`. -/
theorem trueCount4_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (v₁ v₂ v₃ v₄ : β) : trueCount4 c₁ v₁ v₂ v₃ v₄ = trueCount4 c₂ v₁ v₂ v₃ v₄ := by
  unfold trueCount4; congr 1; ext p; simp [h.eval_eq]

/-- Negating a circuit complements its 4-variable truth-table weight out of `16`. -/
theorem trueCount4_not {β : Type u} (c : BitCircuit β) (v₁ v₂ v₃ v₄ : β) :
    trueCount4 (.not c) v₁ v₂ v₃ v₄ + trueCount4 c v₁ v₂ v₃ v₄ = 16 := by
  unfold trueCount4
  let s₁ := Finset.univ.filter fun p : Bool × Bool × Bool × Bool =>
    (Term.not c).eval (assign4 v₁ v₂ v₃ v₄ p.1 p.2.1 p.2.2.1 p.2.2.2) = true
  let s₂ := Finset.univ.filter fun p : Bool × Bool × Bool × Bool =>
    c.eval (assign4 v₁ v₂ v₃ v₄ p.1 p.2.1 p.2.2.1 p.2.2.2) = true
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, Term.eval_not] at hp1 hp2
    simp [hp2] at hp1
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext p
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Term.eval_not, iff_true]
    cases c.eval (assign4 v₁ v₂ v₃ v₄ p.1 p.2.1 p.2.2.1 p.2.2.2) <;> simp
  calc s₁.card + s₂.card = (s₁ ∪ s₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = (Finset.univ : Finset (Bool × Bool × Bool × Bool)).card := by rw [hunion]
    _ = 16 := by decide

private theorem bool_pol_inv (p x : Bool) :
    (if p then (if p then x else !x) else !(if p then x else !x)) = x := by
  cases p <;> cases x <;> rfl

/-- Polarity-invariant `trueCount4` evaluation via a Boolean truth function on literals. -/
theorem trueCount4_eq_of_lits {β : Type u} (c : BitCircuit β) (l₀ l₁ l₂ l₃ : Lit β)
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var)
    (f : Bool → Bool → Bool → Bool → Bool)
    (hf : ∀ V : β → Bool, c.eval V = f (l₀.eval V) (l₁.eval V) (l₂.eval V) (l₃.eval V)) :
    trueCount4 c l₀.var l₁.var l₂.var l₃.var =
      (Finset.univ.filter fun p : Bool × Bool × Bool × Bool =>
        f p.1 p.2.1 p.2.2.1 p.2.2.2 = true).card := by
  unfold trueCount4
  let flipP : Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool := fun p =>
    (if l₀.pol then p.1 else !p.1, if l₁.pol then p.2.1 else !p.2.1,
     if l₂.pol then p.2.2.1 else !p.2.2.1, if l₃.pol then p.2.2.2 else !p.2.2.2)
  have hinv : ∀ p, flipP (flipP p) = p := by
    intro ⟨a, b, e, d⟩
    simp [flipP, bool_pol_inv]
  refine Finset.card_bij (fun p _ => flipP p) ?_ ?_ ?_
  · intro ⟨x, y, z, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have heq : assign4 l₀.var l₁.var l₂.var l₃.var x y z w =
        assignLit4 l₀ l₁ l₂ l₃ (flipP (x, y, z, w)).1 (flipP (x, y, z, w)).2.1
          (flipP (x, y, z, w)).2.2.1 (flipP (x, y, z, w)).2.2.2 := by
      simp [assignLit4, flipP, bool_pol_inv]
    rw [heq, hf, Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
      Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23] at hp
    exact hp
  · intro p₁ _ p₂ _ heq
    have := congrArg flipP heq
    simpa [hinv] using this
  · intro ⟨a, b, e, d⟩ hp
    refine ⟨flipP (a, b, e, d), ?_, hinv _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change c.eval (assignLit4 l₀ l₁ l₂ l₃ a b e d) = true
    rw [hf, Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
      Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23]
    exact hp

/-- `trueCount4` is symmetric in slots 1 and 2. -/
theorem trueCount4_swap12 {β : Type u} (c : BitCircuit β) {v₁ v₂ v₃ v₄ : β} (h : v₁ ≠ v₂) :
    trueCount4 c v₂ v₁ v₃ v₄ = trueCount4 c v₁ v₂ v₃ v₄ := by
  unfold trueCount4
  refine Finset.card_bij (fun p _ => (p.2.1, p.1, p.2.2.1, p.2.2.2)) ?_ ?_ ?_
  · intro ⟨x, y, z, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign4_swap12 h y x z w]
  · intro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z, w⟩ hp
    refine ⟨(y, x, z, w), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign4_swap12 h x y z w]

/-- `trueCount4` is symmetric in slots 2 and 3. -/
theorem trueCount4_swap23 {β : Type u} (c : BitCircuit β) {v₁ v₂ v₃ v₄ : β} (h : v₂ ≠ v₃) :
    trueCount4 c v₁ v₃ v₂ v₄ = trueCount4 c v₁ v₂ v₃ v₄ := by
  unfold trueCount4
  refine Finset.card_bij (fun p _ => (p.1, p.2.2.1, p.2.1, p.2.2.2)) ?_ ?_ ?_
  · intro ⟨x, y, z, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign4_swap23 h x z y w]
  · intro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z, w⟩ hp
    refine ⟨(x, z, y, w), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign4_swap23 h x y z w]

/-- `trueCount4` is symmetric in slots 3 and 4. -/
theorem trueCount4_swap34 {β : Type u} (c : BitCircuit β) {v₁ v₂ v₃ v₄ : β} (h : v₃ ≠ v₄) :
    trueCount4 c v₁ v₂ v₄ v₃ = trueCount4 c v₁ v₂ v₃ v₄ := by
  unfold trueCount4
  refine Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2.2, p.2.2.1)) ?_ ?_ ?_
  · intro ⟨x, y, z, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign4_swap34 h x y w z]
  · intro ⟨x₁, y₁, z₁, w₁⟩ _ ⟨x₂, y₂, z₂, w₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z, w⟩ hp
    refine ⟨(x, y, w, z), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign4_swap34 h x y z w]

/-- `trueCount4` is invariant under any permutation of four pairwise distinct variables. -/
theorem trueCount4_perm {β : Type u} (c : BitCircuit β) {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : β}
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu14 : u₁ ≠ u₄)
    (hu23 : u₂ ≠ u₃) (hu24 : u₂ ≠ u₄) (hu34 : u₃ ≠ u₄)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv14 : v₁ ≠ v₄)
    (hv23 : v₂ ≠ v₃) (hv24 : v₂ ≠ v₄) (hv34 : v₃ ≠ v₄)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₃ ∨ v₁ = u₄)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₃ ∨ v₂ = u₄)
    (h3 : v₃ = u₁ ∨ v₃ = u₂ ∨ v₃ = u₃ ∨ v₃ = u₄)
    (h4 : v₄ = u₁ ∨ v₄ = u₂ ∨ v₄ = u₃ ∨ v₄ = u₄) :
    trueCount4 c v₁ v₂ v₃ v₄ = trueCount4 c u₁ u₂ u₃ u₄ := by
  -- Helper sorting the trailing 3 distinct variables `{w₂, w₃, w₄} = {u₂, u₃, u₄}`.
  have htail3 : ∀ (w₂ w₃ w₄ : β), w₂ ≠ w₃ → w₂ ≠ w₄ → w₃ ≠ w₄ →
      (w₂ = u₂ ∨ w₂ = u₃ ∨ w₂ = u₄) → (w₃ = u₂ ∨ w₃ = u₃ ∨ w₃ = u₄) →
      (w₄ = u₂ ∨ w₄ = u₃ ∨ w₄ = u₄) →
      trueCount4 c u₁ w₂ w₃ w₄ = trueCount4 c u₁ u₂ u₃ u₄ := by
    intro w₂ w₃ w₄ h23 h24 h34 hw2 hw3 hw4
    rcases hw2 with rfl | rfl | rfl <;>
    rcases hw3 with hw3 | hw3 | hw3 <;>
    rcases hw4 with hw4 | hw4 | hw4 <;>
    subst_vars <;>
    first
    | exact (h23 rfl).elim | exact (h24 rfl).elim | exact (h34 rfl).elim | rfl
    | exact trueCount4_swap34 c hu34
    | exact trueCount4_swap23 c hu23
    | exact (trueCount4_swap34 c hu24).trans (trueCount4_swap23 c hu23)
    | exact (trueCount4_swap23 c hu24).trans (trueCount4_swap34 c hu34)
    | exact (trueCount4_swap23 c hu34).trans
        ((trueCount4_swap34 c hu24).trans (trueCount4_swap23 c hu23))
  -- Identify which slot holds `u₁` (by pigeonhole among 4 distinct elements in a 4-element set).
  have hu1_in : v₁ = u₁ ∨ v₂ = u₁ ∨ v₃ = u₁ ∨ v₄ = u₁ := by
    classical
    by_contra hno
    push Not at hno
    have hsub : ({v₁, v₂, v₃, v₄} : Finset β) ⊆ {u₂, u₃, u₄} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact h1.resolve_left hno.1
      · exact h2.resolve_left hno.2.1
      · exact h3.resolve_left hno.2.2.1
      · exact h4.resolve_left hno.2.2.2
    have hc4 : ({v₁, v₂, v₃, v₄} : Finset β).card = 4 := by
      simp [Finset.card_insert_of_notMem, hv12, hv13, hv14, hv23, hv24, hv34]
    have hc3 : ({u₂, u₃, u₄} : Finset β).card ≤ 3 := Finset.card_le_three
    have hle := Finset.card_le_card hsub
    omega
  rcases hu1_in with rfl | rfl | rfl | rfl
  · exact htail3 v₂ v₃ v₄ hv23 hv24 hv34
      (h2.resolve_left hv12.symm) (h3.resolve_left hv13.symm) (h4.resolve_left hv14.symm)
  · rw [trueCount4_swap12 c hv12.symm]
    exact htail3 v₁ v₃ v₄ hv13 hv14 hv34
      (h1.resolve_left hv12) (h3.resolve_left hv23.symm) (h4.resolve_left hv24.symm)
  · rw [trueCount4_swap23 c hv23.symm, trueCount4_swap12 c hv13.symm]
    exact htail3 v₁ v₂ v₄ hv12 hv14 hv24
      (h1.resolve_left hv13) (h2.resolve_left hv23) (h4.resolve_left hv34.symm)
  · rw [trueCount4_swap34 c hv34.symm, trueCount4_swap23 c hv24.symm,
      trueCount4_swap12 c hv14.symm]
    exact htail3 v₁ v₂ v₃ hv12 hv13 hv23
      (h1.resolve_left hv14) (h2.resolve_left hv24) (h3.resolve_left hv34)

/-- Number of assignments on `(v₁, v₂)` with `v₀` fixed to `val` making `c` true. -/
noncomputable def trueCount3Fix {β : Type u} (c : BitCircuit β) (v₀ v₁ v₂ : β) (val : Bool) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool =>
    c.eval (assign3 v₀ v₁ v₂ val p.1 p.2) = true).card

/-- `LogEquiv` preserves `trueCount3Fix`. -/
theorem trueCount3Fix_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (v₀ v₁ v₂ : β) (val : Bool) :
    trueCount3Fix c₁ v₀ v₁ v₂ val = trueCount3Fix c₂ v₀ v₁ v₂ val := by
  unfold trueCount3Fix; congr 1; ext p; simp [h.eval_eq]

/-- `trueCount3Fix` is symmetric in its two free variables when distinct. -/
theorem trueCount3Fix_swap23 {β : Type u} (c : BitCircuit β) {v₀ v₁ v₂ : β} (h : v₁ ≠ v₂)
    (val : Bool) : trueCount3Fix c v₀ v₂ v₁ val = trueCount3Fix c v₀ v₁ v₂ val := by
  unfold trueCount3Fix
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign3_swap23 h val y x]
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
  · intro ⟨x, y⟩ hp
    refine ⟨(y, x), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign3_swap23 h val x y]

/-- Evaluate `trueCount3Fix` via a computable 2-argument Boolean function. -/
theorem trueCount3Fix_eq_of_fun {β : Type u} (c : BitCircuit β) (v₀ v₁ v₂ : β) (val : Bool)
    (f : Bool → Bool → Bool) (hf : ∀ x y, c.eval (assign3 v₀ v₁ v₂ val x y) = f x y) :
    trueCount3Fix c v₀ v₁ v₂ val =
      (Finset.univ.filter fun p : Bool × Bool => f p.1 p.2 = true).card := by
  unfold trueCount3Fix; congr 1; ext ⟨x, y⟩; simp [hf x y]

/-- Four-element AC permutation equivalence under `B₃`. -/
theorem congr_or4_perm {β : Type u} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : BitCircuit β}
    (h : ({a₁, a₂, a₃, a₄} : Multiset (BitCircuit β)) = {b₁, b₂, b₃, b₄}) :
    CongrEquiv B₃ (.or (.or (.or a₁ a₂) a₃) a₄) (.or (.or (.or b₁ b₂) b₃) b₄) := by
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hswap12 : ∀ x₁ x₂ x₃ x₄ : BitCircuit β,
      CongrEquiv B₃ (.or (.or (.or x₁ x₂) x₃) x₄) (.or (.or (.or x₂ x₁) x₃) x₄) :=
    fun x₁ x₂ x₃ x₄ => ((congr_comm hComm x₁ x₂).or (.refl x₃)).or (.refl x₄)
  have hswap23 : ∀ x₁ x₂ x₃ x₄ : BitCircuit β,
      CongrEquiv B₃ (.or (.or (.or x₁ x₂) x₃) x₄) (.or (.or (.or x₁ x₃) x₂) x₄) :=
    fun x₁ x₂ x₃ x₄ => (congr_or_right_comm x₁ x₂ x₃).or (.refl x₄)
  have hswap34 : ∀ x₁ x₂ x₃ x₄ : BitCircuit β,
      CongrEquiv B₃ (.or (.or (.or x₁ x₂) x₃) x₄) (.or (.or (.or x₁ x₂) x₄) x₃) :=
    fun x₁ x₂ x₃ x₄ => congr_or_right_comm (.or x₁ x₂) x₃ x₄
  have hmem : b₄ ∈ ({a₁, a₂, a₃, a₄} : Multiset (BitCircuit β)) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hcancel : ∀ {x y₁ y₂ y₃ : BitCircuit β},
      ({y₁, y₂, y₃, x} : Multiset (BitCircuit β)) = {b₁, b₂, b₃, x} →
      ({y₁, y₂, y₃} : Multiset (BitCircuit β)) = {b₁, b₂, b₃} := by
    intro x y₁ y₂ y₃ heq
    have hc : x ::ₘ ({y₁, y₂, y₃} : Multiset _) = x ::ₘ ({b₁, b₂, b₃} : Multiset _) := by
      calc x ::ₘ ({y₁, y₂, y₃} : Multiset _)
          = {y₁, y₂, y₃, x} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
        _ = {b₁, b₂, b₃, x} := heq
        _ = x ::ₘ ({b₁, b₂, b₃} : Multiset _) := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    exact (Multiset.cons_inj_right x).mp hc
  rcases hmem with rfl | rfl | rfl | rfl
  · have h3 : ({a₂, a₃, a₄} : Multiset _) = {b₁, b₂, b₃} := hcancel (by
      rw [← h]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    exact ((hswap12 _ _ _ _).trans ((hswap23 _ _ _ _).trans (hswap34 _ _ _ _))).trans
      (((congr_or3_perm h3).mono B2_subset_B3).or (.refl _))
  · have h3 : ({a₁, a₃, a₄} : Multiset _) = {b₁, b₂, b₃} := hcancel (by
      rw [← h]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    exact ((hswap23 _ _ _ _).trans (hswap34 _ _ _ _)).trans
      (((congr_or3_perm h3).mono B2_subset_B3).or (.refl _))
  · have h3 : ({a₁, a₂, a₄} : Multiset _) = {b₁, b₂, b₃} := hcancel (by
      rw [← h]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    exact (hswap34 _ _ _ _).trans (((congr_or3_perm h3).mono B2_subset_B3).or (.refl _))
  · have h3 : ({a₁, a₂, a₃} : Multiset _) = {b₁, b₂, b₃} := hcancel h
    exact ((congr_or3_perm h3).mono B2_subset_B3).or (.refl _)

/-! ### Bucket A (`≤ 2` Essential Variables): `IsNF1` and `xor2` -/

/-- Essential variables of `xor2 l₀ l₁` are `{l₀.var, l₁.var}`. -/
theorem isEssentialVar_xor2_iff {β : Type u} {l₀ l₁ : Lit β} (h01 : l₀.var ≠ l₁.var) (v : β) :
    IsEssentialVar (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₁.flip.toTerm))) v ↔ v = l₀.var ∨ v = l₁.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;> simp at hm <;> tauto
  · rintro (rfl | rfl)
    · refine IsEssentialVar.intro (assign2 l₀.var l₁.var l₀.pol l₁.pol) ?_
      have hfl : (fun b => by classical
          exact if b = l₀.var then !(assign2 l₀.var l₁.var l₀.pol l₁.pol l₀.var)
            else assign2 l₀.var l₁.var l₀.pol l₁.pol b) =
          assign2 l₀.var l₁.var (!l₀.pol) l₁.pol := by
        funext b; by_cases hb : b = l₀.var
        · subst hb; simp [assign2_apply]
        · simp [assign2_apply, hb]
      rw [hfl]
      cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at h01 <;>
        simp [assign2_apply, h01.symm]
    · refine IsEssentialVar.intro (assign2 l₀.var l₁.var l₀.pol l₁.pol) ?_
      have hfl : (fun b => by classical
          exact if b = l₁.var then !(assign2 l₀.var l₁.var l₀.pol l₁.pol l₁.var)
            else assign2 l₀.var l₁.var l₀.pol l₁.pol b) =
          assign2 l₀.var l₁.var l₀.pol (!l₁.pol) := by
        funext b; by_cases hb : b = l₁.var
        · subst hb; simp [assign2_apply, h01.symm]
        · simp [assign2_apply, hb]
      rw [hfl]
      cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at h01 <;>
        simp [assign2_apply, h01.symm]

/-- `trueCount2` of `xor2 l₀ l₁` is `2`. -/
theorem trueCount2_xor2 {β : Type u} {l₀ l₁ : Lit β} (h01 : l₀.var ≠ l₁.var) :
    trueCount2 (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₁.flip.toTerm))) l₀.var l₁.var = 2 := by
  classical
  cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at h01
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(x || y) || !(!x || !y))
      (fun x y => by simp [assign2_apply, h01.symm])]; decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(x || !y) || !(!x || y))
      (fun x y => by simp [assign2_apply, h01.symm])]; decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(!x || y) || !(x || !y))
      (fun x y => by simp [assign2_apply, h01.symm])]; decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(!x || !y) || !(x || y))
      (fun x y => by simp [assign2_apply, h01.symm])]; decide

/-- `IsNF1` cannot be logically equivalent to `xor2`. -/
theorem not_logEquiv_nf1_xor2 {β : Type u} {n : BitCircuit β} (hn : IsNF1 n)
    {l₀ l₁ : Lit β} (h01 : l₀.var ≠ l₁.var) :
    ¬ LogEquiv n (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₁.flip.toTerm))) := by
  classical
  intro hlog
  have hxor_sw : trueCount2 (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₁.flip.toTerm))) l₁.var l₀.var = 2 := by
    have hsw : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₁.flip.toTerm)))
      (.or (.not (.or l₁.toTerm l₀.toTerm))
        (.not (.or l₁.flip.toTerm l₀.flip.toTerm))) :=
      LogEquiv.intro fun V => by simp [Bool.or_comm]
    rw [trueCount2_congr hsw]; exact trueCount2_xor2 h01.symm
  cases hn with
  | nf0 h0 =>
    have hm0 := mem_bvars_of_isEssentialVar
      ((isEssentialVar_congr hlog l₀.var).mpr ((isEssentialVar_xor2_iff h01 _).mpr (Or.inl rfl)))
    have hm1 := mem_bvars_of_isEssentialVar
      ((isEssentialVar_congr hlog l₁.var).mpr ((isEssentialVar_xor2_iff h01 _).mpr (Or.inr rfl)))
    cases h0 with
    | top | notTop => simp at hm0
    | lit l => cases l <;> simp at hm0 hm1 <;> exact h01 (hm0.trans hm1.symm)
  | or2 a b hab =>
    have ha : a.var = l₀.var ∨ a.var = l₁.var :=
      (isEssentialVar_xor2_iff h01 a.var).mp
        ((isEssentialVar_congr hlog a.var).mp ((isEssentialVar_or2_iff hab _).mpr (Or.inl rfl)))
    have hb : b.var = l₀.var ∨ b.var = l₁.var :=
      (isEssentialVar_xor2_iff h01 b.var).mp
        ((isEssentialVar_congr hlog b.var).mp ((isEssentialVar_or2_iff hab _).mpr (Or.inr rfl)))
    have hcnt := trueCount2_congr hlog a.var b.var
    rw [trueCount2_or2 hab] at hcnt
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · rw [ha, hb, trueCount2_xor2 h01] at hcnt; omega
    · rw [ha, hb, hxor_sw] at hcnt; omega
    · exact hab (ha.trans hb.symm)
  | notOr2 a b hab =>
    have ha : a.var = l₀.var ∨ a.var = l₁.var :=
      (isEssentialVar_xor2_iff h01 a.var).mp
        ((isEssentialVar_congr hlog a.var).mp
          ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hab _).mpr (Or.inl rfl))))
    have hb : b.var = l₀.var ∨ b.var = l₁.var :=
      (isEssentialVar_xor2_iff h01 b.var).mp
        ((isEssentialVar_congr hlog b.var).mp
          ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hab _).mpr (Or.inr rfl))))
    have hcnt := trueCount2_congr hlog a.var b.var
    rw [trueCount2_notOr2 hab] at hcnt
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · rw [ha, hb, trueCount2_xor2 h01] at hcnt; omega
    · rw [ha, hb, hxor_sw] at hcnt; omega
    · exact hab (ha.trans hb.symm)

/-- Two logically equivalent `xor2` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_xor2 {β : Type u} {l₀ l₁ m₀ m₁ : Lit β}
    (hl : l₀.var ≠ l₁.var) (hm : m₀.var ≠ m₁.var)
    (hlog : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₁.flip.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₀.flip.toTerm m₁.flip.toTerm)))) :
    CongrEquiv B₃ (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₁.flip.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₀.flip.toTerm m₁.flip.toTerm))) := by
  classical
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hm0 : m₀.var = l₀.var ∨ m₀.var = l₁.var :=
    (isEssentialVar_xor2_iff hl m₀.var).mp
      ((isEssentialVar_congr hlog m₀.var).mpr ((isEssentialVar_xor2_iff hm _).mpr (Or.inl rfl)))
  have hm1 : m₁.var = l₀.var ∨ m₁.var = l₁.var :=
    (isEssentialVar_xor2_iff hl m₁.var).mp
      ((isEssentialVar_congr hlog m₁.var).mpr ((isEssentialVar_xor2_iff hm _).mpr (Or.inr rfl)))
  have hval := hlog.eval_eq (assign2 l₀.var l₁.var l₀.pol l₁.pol)
  have hl_true : (Term.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₁.flip.toTerm))).eval (assign2 l₀.var l₁.var l₀.pol l₁.pol) =
      true := by
    cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
      simp [assign2_apply, hl.symm]
  rw [hl_true] at hval
  rcases hm0 with h00 | h01 <;> rcases hm1 with h10 | h11
  · exact (hm (h00.trans h10.symm)).elim
  · rcases Lit.eq_or_eq_flip_of_var_eq h00 with rfl | h0fl <;>
    rcases Lit.eq_or_eq_flip_of_var_eq h11 with rfl | h1fl
    · exact .refl _
    · exfalso; rw [h1fl] at hval
      cases m₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
        simp [assign2_apply, hl.symm] at hval
    · exfalso; rw [h0fl] at hval
      cases l₀ <;> cases m₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
        simp [assign2_apply, hl.symm] at hval
    · rw [h0fl, h1fl, Lit.flip_flip, Lit.flip_flip]; exact congr_comm hComm _ _
  · rcases Lit.eq_or_eq_flip_of_var_eq h01 with rfl | h0fl <;>
    rcases Lit.eq_or_eq_flip_of_var_eq h10 with rfl | h1fl
    · exact (congr_comm hComm _ _).not.or (congr_comm hComm _ _).not
    · exfalso; rw [h1fl] at hval
      cases l₀ <;> cases m₀ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
        simp [assign2_apply, hl.symm] at hval
    · exfalso; rw [h0fl] at hval
      cases m₁ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
        simp [assign2_apply, hl.symm] at hval
    · rw [h0fl, h1fl, Lit.flip_flip, Lit.flip_flip]
      exact (congr_comm hComm _ _).trans ((congr_comm hComm _ _).not.or (congr_comm hComm _ _).not)
  · exact (hm (h01.trans h11.symm)).elim

/-! ### Bucket B (`3` Essential Variables): `dual31` and `mux34` -/

/-- Essential variables of `dual31 l₀ l₁ l₂` are `{l₀.var, l₁.var, l₂.var}`. -/
theorem isEssentialVar_dual31_iff {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) (v : β) :
    IsEssentialVar (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm))) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;> cases l₂ <;> simp at hm <;> tauto
  · rintro (rfl | rfl | rfl)
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol (!l₁.pol) (!l₂.pol)) ?_
      rw [flip_assign3_first]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l₁.pol l₂.pol) ?_
      rw [flip_assign3_second h01.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l₁.pol l₂.pol) ?_
      rw [flip_assign3_third h02.symm h12.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `dual31 l₀ l₁ l₂` is `3`. -/
theorem trueCount3_dual31 {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
      l₀.var l₁.var l₂.var = 3 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      !((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) ||
      !((if l₀.pol then x else !x) || (if l₂.pol then z else !z)))
    (fun x y z => by
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- In `dual31 l₀ l₁ l₂`, `l₀` is the unique literal forcing `false`. -/
theorem forcesVal_dual31_false_iff {β : Type u} {l₀ l₁ l₂ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    ForcesVal (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm))) l false ↔
      l = l₀ := by
  classical
  constructor
  · intro hf
    by_cases h0 : l.var = l₀.var
    · rcases Lit.eq_or_eq_flip_of_var_eq h0 with rfl | hfl
      · rfl
      · exfalso; rw [hfl] at hf
        have hV := hf.apply (assign3 l₀.var l₁.var l₂.var (!l₀.pol) (!l₁.pol) (!l₂.pol)) (by
          simp only [Lit.eval_flip, Lit.eval_assign3_first]; cases l₀.pol <;> decide)
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
          l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
        cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> simp at hV
    · exfalso
      by_cases h1 : l.var = l₁.var
      · have hV := hf.apply (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l.pol (!l₂.pol)) (by
          rw [Lit.eval_eq_true_iff, h1, assign3_second h01.symm])
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
          l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
        cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> cases l.pol <;> simp at hV
      · by_cases h2 : l.var = l₂.var
        · have hV := hf.apply (assign3 l₀.var l₁.var l₂.var (!l₀.pol) (!l₁.pol) l.pol) (by
            rw [Lit.eval_eq_true_iff, h2, assign3_third h02.symm h12.symm])
          simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
            l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
          cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> cases l.pol <;> simp at hV
        · let V : β → Bool := fun b =>
            if b = l.var then l.pol
            else assign3 l₀.var l₁.var l₂.var (!l₀.pol) (!l₁.pol) (!l₂.pol) b
          have hV := hf.apply V (by rw [Lit.eval_eq_true_iff]; simp [V])
          have hl0 : l₀.eval V = false :=
            (Lit.eval_eq_false_iff V l₀).mpr (by simp [V, Ne.symm h0])
          have hl1 : l₁.eval V = false :=
            (Lit.eval_eq_false_iff V l₁).mpr (by simp [V, Ne.symm h1, assign3_second h01.symm])
          simp [hl0, hl1] at hV
  · rintro rfl
    exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]

/-- Two logically equivalent `dual31` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_dual31 {β : Type u} {l₀ l₁ l₂ m₀ m₁ m₂ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl12 : l₁.var ≠ l₂.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm12 : m₁.var ≠ m₂.var)
    (hlog : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₀.toTerm m₂.toTerm)))) :
    CongrEquiv B₃ (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₀.toTerm m₂.toTerm))) := by
  classical
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hl0_eq : l₀ = m₀ :=
    (forcesVal_dual31_false_iff hm01 hm02 hm12).mp
      ((forcesVal_congr hlog l₀ false).mp ((forcesVal_dual31_false_iff hl01 hl02 hl12).mpr rfl))
  subst hl0_eq
  -- Fixing `l₀ = false` yields `LogEquiv (l₁.flip ∨ l₂.flip) (m₁.flip ∨ m₂.flip)`.
  have hlog2 : LogEquiv (.or l₁.flip.toTerm l₂.flip.toTerm)
      (.or m₁.flip.toTerm m₂.flip.toTerm) := by
    refine LogEquiv.intro fun V => ?_
    let V' : β → Bool := fun b => if b = l₀.var then !l₀.pol else V b
    have hV' := hlog.eval_eq V'
    have hl0f : l₀.eval V' = false := by cases l₀ <;> simp [V']
    have hlit_eq : ∀ l : Lit β, l.var ≠ l₀.var → l.eval V' = l.eval V := by
      intro l hl; have hv : V' l.var = V l.var := by simp [V', hl]
      cases l <;> simpa using hv
    simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, hl0f, Bool.false_or,
      hlit_eq l₁ hl01.symm, hlit_eq l₂ hl02.symm, hlit_eq m₁ hm01.symm,
      hlit_eq m₂ hm02.symm] at hV'
    simpa [Term.eval_or, Lit.eval_toTerm, Lit.eval_flip] using hV'
  have hB1 := congr_B1_of_logEquiv_or2 (by simpa using hl12) (by simpa using hm12) hlog2
  have hrel := congrEquiv_B2_orArgs_rel (hB1.mono B1_subset_B2)
  simp only [Term.orArgs_or, Term.orArgs_lit, Multiset.singleton_add] at hrel
  -- `hrel` matches `{l₁.flip.toTerm, l₂.flip.toTerm}` against `{m₁.flip.toTerm, m₂.flip.toTerm}`.
  rw [Multiset.rel_cons_left] at hrel
  rcases hrel with ⟨u, s, hu, hrel2, hs⟩
  have hmemu : u ∈ ({m₁.flip.toTerm, m₂.flip.toTerm} : Multiset (BitCircuit β)) := by
    simp only [Multiset.insert_eq_cons]; rw [hs]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmemu
  have heq_of_B2 : ∀ (a b : Lit β), CongrEquiv B₂ a.flip.toTerm b.flip.toTerm → a = b := by
    intro a b hab
    have h0 := congrEquiv_B2_eq_of_size_zero hab (by cases a <;> simp)
    simpa using congrArg Lit.flip (Lit.toTerm_injective h0)
  rw [← Multiset.cons_zero, Multiset.rel_cons_left] at hrel2
  rcases hrel2 with ⟨v, t, hv, hzero, rfl⟩
  rw [Multiset.rel_zero_left] at hzero
  subst hzero
  rcases hmemu with rfl | rfl
  · have h1 : l₁ = m₁ := heq_of_B2 l₁ m₁ hu
    have hv_eq : v = m₂.flip.toTerm := by
      have h' : m₁.flip.toTerm ::ₘ ({m₂.flip.toTerm} : Multiset _) =
          m₁.flip.toTerm ::ₘ ({v} : Multiset _) := by simpa [Multiset.insert_eq_cons] using hs
      simpa using (Multiset.cons_inj_right _).mp h'.symm
    subst hv_eq
    have h2 : l₂ = m₂ := heq_of_B2 l₂ m₂ hv
    subst h1; subst h2; exact .refl _
  · have h1 : l₁ = m₂ := heq_of_B2 l₁ m₂ hu
    have hv_eq : v = m₁.flip.toTerm := by
      have h' : m₂.flip.toTerm ::ₘ ({m₁.flip.toTerm} : Multiset _) =
          m₂.flip.toTerm ::ₘ ({v} : Multiset _) := by
        calc m₂.flip.toTerm ::ₘ ({m₁.flip.toTerm} : Multiset _)
            = m₁.flip.toTerm ::ₘ ({m₂.flip.toTerm} : Multiset _) := by
                simpa [Multiset.insert_eq_cons] using
                  Multiset.pair_comm m₂.flip.toTerm m₁.flip.toTerm
          _ = m₂.flip.toTerm ::ₘ ({v} : Multiset _) := by simpa [Multiset.cons_zero] using hs
      simpa using (Multiset.cons_inj_right _).mp h'.symm
    subst hv_eq
    have h2 : l₂ = m₁ := heq_of_B2 l₂ m₁ hv
    subst h1; subst h2; exact congr_comm hComm _ _

/-- Essential variables of `mux34 l₀ l₁ l₂` are `{l₀.var, l₁.var, l₂.var}`. -/
theorem isEssentialVar_mux34_iff {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) (v : β) :
    IsEssentialVar (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₂.toTerm))) v ↔ v = l₀.var ∨ v = l₁.var ∨ v = l₂.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;> cases l₂ <;> simp at hm <;> tauto
  · rintro (rfl | rfl | rfl)
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol l₁.pol (!l₂.pol)) ?_
      rw [flip_assign3_first]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
        Lit.eval_assign3_first, l₁.eval_assign3_second h01.symm,
        l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l₁.pol l₂.pol) ?_
      rw [flip_assign3_second h01.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
        Lit.eval_assign3_first, l₁.eval_assign3_second h01.symm,
        l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol l₁.pol l₂.pol) ?_
      rw [flip_assign3_third h02.symm h12.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
        Lit.eval_assign3_first, l₁.eval_assign3_second h01.symm,
        l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `mux34 l₀ l₁ l₂` is `4`. -/
theorem trueCount3_mux34 {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₂.toTerm))) l₀.var l₁.var l₂.var = 4 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      !((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) ||
      !(!(if l₀.pol then x else !x) || (if l₂.pol then z else !z)))
    (fun x y z => by
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
        Lit.eval_assign3_first, l₁.eval_assign3_second h01.symm,
        l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- Two logically equivalent `mux34` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_mux34 {β : Type u} {l₀ l₁ l₂ m₀ m₁ m₂ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl12 : l₁.var ≠ l₂.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm12 : m₁.var ≠ m₂.var)
    (hlog : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₂.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₀.flip.toTerm m₂.toTerm)))) :
    CongrEquiv B₃ (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₂.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₀.flip.toTerm m₂.toTerm))) := by
  classical
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  -- Selector `m₀.var` has cofactor weight `2`, while data inputs `l₁.var, l₂.var` have `1` or `3`.
  have hfix_sel : ∀ (a b c : Lit β), a.var ≠ b.var → a.var ≠ c.var → b.var ≠ c.var →
      trueCount3Fix (.or (.not (.or a.toTerm b.toTerm)) (.not (.or a.flip.toTerm c.toTerm)))
        a.var b.var c.var true = 2 := by
    intro a b c hab hac hbc
    rw [trueCount3Fix_eq_of_fun _ _ _ _ _
      (fun y z => !((if a.pol then true else false) || (if b.pol then y else !y)) ||
        !(!(if a.pol then true else false) || (if c.pol then z else !z)))
      (fun y z => by
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
          Lit.eval_assign3_first, b.eval_assign3_second hab.symm,
          c.eval_assign3_third hac.symm hbc.symm]; rfl)]
    cases a.pol <;> cases b.pol <;> cases c.pol <;> decide
  have hfix_l1 : trueCount3Fix (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₂.toTerm))) l₁.var l₀.var l₂.var true ≠ 2 := by
    rw [trueCount3Fix_eq_of_fun _ _ _ _ _
      (fun x z => !((if l₀.pol then x else !x) || (if l₁.pol then true else false)) ||
        !(!(if l₀.pol then x else !x) || (if l₂.pol then z else !z)))
      (fun x z => by
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
          Lit.eval_assign3_first, l₀.eval_assign3_second hl01,
          l₂.eval_assign3_third hl12.symm hl02.symm]; rfl)]
    cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
  have hfix_l2 : trueCount3Fix (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.flip.toTerm l₂.toTerm))) l₂.var l₀.var l₁.var true ≠ 2 := by
    rw [trueCount3Fix_eq_of_fun _ _ _ _ _
      (fun x y => !((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) ||
        !(!(if l₀.pol then x else !x) || (if l₂.pol then true else false)))
      (fun x y => by
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip,
          Lit.eval_assign3_first, l₀.eval_assign3_second hl02,
          l₁.eval_assign3_third hl12 hl01.symm]; rfl)]
    cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
  have hvar : ∀ m : Lit β, m.var = m₀.var ∨ m.var = m₁.var ∨ m.var = m₂.var →
      m.var = l₀.var ∨ m.var = l₁.var ∨ m.var = l₂.var := fun m hm =>
    (isEssentialVar_mux34_iff hl01 hl02 hl12 m.var).mp
      ((isEssentialVar_congr hlog m.var).mpr
        ((isEssentialVar_mux34_iff hm01 hm02 hm12 m.var).mpr hm))
  have hv0 := hvar m₀ (Or.inl rfl)
  have hv1 := hvar m₁ (Or.inr (Or.inl rfl))
  have hv2 := hvar m₂ (Or.inr (Or.inr rfl))
  have hsel : m₀.var = l₀.var := by
    rcases hv0 with h | h | h
    · exact h
    · exfalso
      have hcnt := (trueCount3Fix_congr hlog m₀.var m₁.var m₂.var true).trans
        (hfix_sel m₀ m₁ m₂ hm01 hm02 hm12)
      rw [h] at hcnt
      have h1' : m₁.var = l₀.var ∨ m₁.var = l₂.var := by
        rcases hv1 with hv1 | hv1 | hv1
        · exact Or.inl hv1
        · exact (hm01 (h.trans hv1.symm)).elim
        · exact Or.inr hv1
      have h2' : m₂.var = l₀.var ∨ m₂.var = l₂.var := by
        rcases hv2 with hv2 | hv2 | hv2
        · exact Or.inl hv2
        · exact (hm02 (h.trans hv2.symm)).elim
        · exact Or.inr hv2
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · exact hm12 (h1'.trans h2'.symm)
      · rw [h1', h2'] at hcnt; exact hfix_l1 hcnt
      · rw [h1', h2', trueCount3Fix_swap23 _ hl02] at hcnt; exact hfix_l1 hcnt
      · exact hm12 (h1'.trans h2'.symm)
    · exfalso
      have hcnt := (trueCount3Fix_congr hlog m₀.var m₁.var m₂.var true).trans
        (hfix_sel m₀ m₁ m₂ hm01 hm02 hm12)
      rw [h] at hcnt
      have h1' : m₁.var = l₀.var ∨ m₁.var = l₁.var := by
        rcases hv1 with hv1 | hv1 | hv1
        · exact Or.inl hv1
        · exact Or.inr hv1
        · exact (hm01 (h.trans hv1.symm)).elim
      have h2' : m₂.var = l₀.var ∨ m₂.var = l₁.var := by
        rcases hv2 with hv2 | hv2 | hv2
        · exact Or.inl hv2
        · exact Or.inr hv2
        · exact (hm02 (h.trans hv2.symm)).elim
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · exact hm12 (h1'.trans h2'.symm)
      · rw [h1', h2'] at hcnt; exact hfix_l2 hcnt
      · rw [h1', h2', trueCount3Fix_swap23 _ hl01] at hcnt; exact hfix_l2 hcnt
      · exact hm12 (h1'.trans h2'.symm)
  -- Helper extracting literal equality from fixing `l₀.var` to a truth value.
  have hfixLit : ∀ (val : Bool) (a b : Lit β), a.var ≠ l₀.var → b.var ≠ l₀.var →
      (∀ V : β → Bool, a.eval (fun v => if v = l₀.var then val else V v) =
        b.eval (fun v => if v = l₀.var then val else V v)) → a = b := by
    intro val a b ha hb heq
    have hlogab : LogEquiv a.toTerm b.toTerm := LogEquiv.intro fun V => by
      have hv := heq V
      have h1 : a.eval (fun v => if v = l₀.var then val else V v) = a.eval V := by
        cases a <;> (simp only [Lit.var_pos, Lit.var_neg] at ha; simp [ha])
      have h2 : b.eval (fun v => if v = l₀.var then val else V v) = b.eval V := by
        cases b <;> (simp only [Lit.var_pos, Lit.var_neg] at hb; simp [hb])
      rw [h1, h2] at hv
      simpa [Lit.eval_toTerm] using hv
    exact Lit.toTerm_injective (sep_NF0 (.lit a) (.lit b) hlogab)
  rcases Lit.eq_or_eq_flip_of_var_eq hsel.symm with hm0_eq | hm0_fl
  · rw [← hm0_eq] at hm01 hm02 hlog ⊢
    have h1 : l₁ = m₁ := by
      refine hfixLit (!l₀.pol) l₁ m₁ hl01.symm hm01.symm fun V => ?_
      have hV := hlog.eval_eq (fun v => if v = l₀.var then !l₀.pol else V v)
      have hl0f : l₀.eval (fun v => if v = l₀.var then !l₀.pol else V v) = false := by
        cases l₀ <;> simp
      simpa [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip, hl0f] using hV
    have h2 : l₂ = m₂ := by
      refine hfixLit l₀.pol l₂ m₂ hl02.symm hm02.symm fun V => ?_
      have hV := hlog.eval_eq (fun v => if v = l₀.var then l₀.pol else V v)
      have hl0t : l₀.eval (fun v => if v = l₀.var then l₀.pol else V v) = true := by
        cases l₀ <;> simp
      simpa [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip, hl0t] using hV
    subst h1; subst h2; exact .refl _
  · have hm0_eq : m₀ = l₀.flip := by rw [hm0_fl, Lit.flip_flip]
    rw [hm0_eq] at hm01 hm02 hlog ⊢
    have hm1v : m₁.var ≠ l₀.var := by simpa using hm01.symm
    have hm2v : m₂.var ≠ l₀.var := by simpa using hm02.symm
    have h1 : l₁ = m₂ := by
      refine hfixLit (!l₀.pol) l₁ m₂ hl01.symm hm2v fun V => ?_
      have hV := hlog.eval_eq (fun v => if v = l₀.var then !l₀.pol else V v)
      have hl0f : l₀.eval (fun v => if v = l₀.var then !l₀.pol else V v) = false := by
        cases l₀ <;> simp
      simpa [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip, hl0f] using hV
    have h2 : l₂ = m₁ := by
      refine hfixLit l₀.pol l₂ m₁ hl02.symm hm1v fun V => ?_
      have hV := hlog.eval_eq (fun v => if v = l₀.var then l₀.pol else V v)
      have hl0t : l₀.eval (fun v => if v = l₀.var then l₀.pol else V v) = true := by
        cases l₀ <;> simp
      simpa [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_flip, hl0t] using hV
    subst h1; subst h2; rw [Lit.flip_flip]; exact congr_comm hComm _ _


end

end Papers.arxiv_2507_21731
