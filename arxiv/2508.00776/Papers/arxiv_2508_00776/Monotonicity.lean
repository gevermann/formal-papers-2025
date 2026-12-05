module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel

import Mathlib.Data.List.Basic

/-!
# Section 5: Relational Monotonicity Properties

This file formalizes Section 5 of Dieter van Melkebeek, *From Dynamic Programs to Greedy
Algorithms* (`arXiv:2508.00776`, `main.tex`, Section 5,
`sec:monotonicity`, `main.tex:497-515`):

- Equation `\eqref{eq:rel}` (`main.tex:505-507`), `BetterGlobal`: the relational inclusion
  $S \cdot \beta \subseteq \beta \cdot R$ (`SetRel.comp S β ⊆ SetRel.comp β R`) in the
  calculus of relations (Bird–de Moor, Curtis).
- The progressively weaker hierarchy described in `main.tex:508`:
  1. `BetterGlobal` ($S \cdot \beta \subseteq \beta \cdot R$);
  2. `BestGlobal` (imposing the extension condition only when the last step of $p_1$ is
     locally $S$-optimal);
  3. `GreedyPrefixOptimal` (imposing the extension condition only along prefixes obtained by
     successive locally-optimal choices).
- Proof that `BetterGlobal → BestGlobal → GreedyPrefixOptimal` and that `GreedyPrefixOptimal`
  suffices for a sequence of locally-optimal choices to yield a globally `R`-optimal full
  solution (`greedy_complete_optimal`), plus a concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2508_00776

universe u v

open scoped SetRel

/-- The relational monotonicity condition `\eqref{eq:rel}` (`main.tex:505-508`), called
"better global" in Curtis (2003): $S \cdot \beta \subseteq \beta \cdot R$, where `S` is the
local criterion on partial solutions `P`, `β` relates partial solutions to full solutions `Y`
extending them, and `R` is the global objective preorder on `Y`. -/
def BetterGlobal {P : Type u} {Y : Type v}
    (S : SetRel P P) (β : SetRel P Y) (R : SetRel Y Y) : Prop :=
  S ○ β ⊆ β ○ R

/-- Elementwise characterization of `\eqref{eq:rel}` (`main.tex:508`): whenever `S` prefers
`p₁` over `p₂` and full solution `y₂` extends `p₂`, there exists a full solution `y₁`
extending `p₁` that is at least as good as `y₂` under `R`. -/
theorem betterGlobal_iff {P : Type u} {Y : Type v}
    (S : SetRel P P) (β : SetRel P Y) (R : SetRel Y Y) :
    BetterGlobal S β R ↔
      ∀ p₁ p₂ y₂, (p₁, p₂) ∈ S → (p₂, y₂) ∈ β → ∃ y₁, (p₁, y₁) ∈ β ∧ (y₁, y₂) ∈ R := by
  constructor
  · intro h p₁ p₂ y₂ hS hβ
    have hmem : (p₁, y₂) ∈ S ○ β := ⟨p₂, hS, hβ⟩
    exact h hmem
  · intro h ⟨p₁, y₂⟩ ⟨p₂, hS, hβ⟩
    exact h p₁ p₂ y₂ hS hβ

/-- `p₁` is a locally `S`-optimal one-step extension of `p` under `step`: `(p, p₁) ∈ step`
and `S` prefers `p₁` over every sibling `p₂` with `(p, p₂) ∈ step` (`main.tex:508`). -/
def IsLocallyOptimal {P : Type u} (step S : SetRel P P) (p p₁ : P) : Prop :=
  (p, p₁) ∈ step ∧ ∀ p₂, (p, p₂) ∈ step → (p₁, p₂) ∈ S

/-- Prefixes reachable from an initial prefix `p₀` by successive locally-optimal choices
(`main.tex:508`). -/
inductive IsGreedyPrefix {P : Type u} (step S : SetRel P P) (p₀ : P) : P → Prop where
  | base : IsGreedyPrefix step S p₀ p₀
  | step {p p' : P} :
      IsGreedyPrefix step S p₀ p → IsLocallyOptimal step S p p' → IsGreedyPrefix step S p₀ p'

/-- Curtis's weaker "best global" condition (`main.tex:508`): imposes the extension property
only when `p₁` is a locally `S`-optimal one-step extension of some prefix `p`. -/
def BestGlobal {P : Type u} {Y : Type v}
    (step S : SetRel P P) (β : SetRel P Y) (R : SetRel Y Y) : Prop :=
  ∀ p p₁ p₂ y₂, IsLocallyOptimal step S p p₁ → (p, p₂) ∈ step → (p₂, y₂) ∈ β →
    ∃ y₁, (p₁, y₁) ∈ β ∧ (y₁, y₂) ∈ R

/-- The weakest condition in `main.tex:508`: imposes the extension property only when `p` is
reached from `p₀` by successive locally-optimal choices and `p₁` is a locally `S`-optimal
next step. -/
def GreedyPrefixOptimal {P : Type u} {Y : Type v}
    (step S : SetRel P P) (β : SetRel P Y) (R : SetRel Y Y) (p₀ : P) : Prop :=
  ∀ p p₁ p₂ y₂, IsGreedyPrefix step S p₀ p → IsLocallyOptimal step S p p₁ →
    (p, p₂) ∈ step → (p₂, y₂) ∈ β → ∃ y₁, (p₁, y₁) ∈ β ∧ (y₁, y₂) ∈ R

/-- `BetterGlobal` implies `BestGlobal` (`main.tex:508`). -/
theorem BetterGlobal.toBestGlobal {P : Type u} {Y : Type v}
    {step S : SetRel P P} {β : SetRel P Y} {R : SetRel Y Y}
    (h : BetterGlobal S β R) : BestGlobal step S β R := by
  intro p p₁ p₂ y₂ hopt hstep hβ
  exact (betterGlobal_iff S β R).mp h p₁ p₂ y₂ (hopt.2 p₂ hstep) hβ

/-- `BestGlobal` implies `GreedyPrefixOptimal` (`main.tex:508`). -/
theorem BestGlobal.toGreedyPrefixOptimal {P : Type u} {Y : Type v}
    {step S : SetRel P P} {β : SetRel P Y} {R : SetRel Y Y} {p₀ : P}
    (h : BestGlobal step S β R) : GreedyPrefixOptimal step S β R p₀ :=
  fun p p₁ p₂ y₂ _ hopt hstep hβ ↦ h p p₁ p₂ y₂ hopt hstep hβ

/-- Inductive invariant along greedy prefixes (`main.tex:508`): under `GreedyPrefixOptimal`,
if `R` is reflexive and transitive and every full solution extending an intermediate prefix
passes through a one-step extension, then for every greedy prefix `p` and every full solution
`y₂` extending `p₀`, there exists a full solution `y₁` extending `p` with `(y₁, y₂) ∈ R`. -/
theorem greedyPrefix_exists_ge {P : Type u} {Y : Type v}
    {step S : SetRel P P} {β : SetRel P Y} {R : SetRel Y Y} {p₀ : P}
    [R.IsRefl] [R.IsTrans]
    (hgreedy : GreedyPrefixOptimal step S β R p₀)
    (hdecomp : ∀ p p' y, IsGreedyPrefix step S p₀ p → IsLocallyOptimal step S p p' →
      (p, y) ∈ β → ∃ p₂, (p, p₂) ∈ step ∧ (p₂, y) ∈ β)
    {p : P} (hp : IsGreedyPrefix step S p₀ p) {y₂ : Y} (hy₂ : (p₀, y₂) ∈ β) :
    ∃ y₁, (p, y₁) ∈ β ∧ (y₁, y₂) ∈ R := by
  induction hp with
  | base => exact ⟨y₂, hy₂, R.refl y₂⟩
  | @step q q' hq hopt ih =>
    obtain ⟨yMid, hq_yMid, hyMid_R⟩ := ih
    obtain ⟨q₂, hstep₂, hq₂_yMid⟩ := hdecomp q q' yMid hq hopt hq_yMid
    obtain ⟨y₁, hq'_y₁, hy₁_R⟩ := hgreedy q q' q₂ yMid hq hopt hstep₂ hq₂_yMid
    exact ⟨y₁, hq'_y₁, R.trans hy₁_R hyMid_R⟩

/-- Sufficiency of `GreedyPrefixOptimal` (`main.tex:508`): if a greedy prefix `p` uniquely
determines a full solution `yStar`, then `yStar` is globally `R`-optimal among all full
solutions extending `p₀`. -/
theorem greedy_complete_optimal {P : Type u} {Y : Type v}
    {step S : SetRel P P} {β : SetRel P Y} {R : SetRel Y Y} {p₀ : P}
    [R.IsRefl] [R.IsTrans]
    (hgreedy : GreedyPrefixOptimal step S β R p₀)
    (hdecomp : ∀ p p' y, IsGreedyPrefix step S p₀ p → IsLocallyOptimal step S p p' →
      (p, y) ∈ β → ∃ p₂, (p, p₂) ∈ step ∧ (p₂, y) ∈ β)
    {p : P} (hp : IsGreedyPrefix step S p₀ p) {yStar : Y}
    (hunique : ∀ y, (p, y) ∈ β → y = yStar) :
    ∀ y₂, (p₀, y₂) ∈ β → (yStar, y₂) ∈ R := by
  intro y₂ hy₂
  obtain ⟨y₁, hp_y₁, hy₁_R⟩ := greedyPrefix_exists_ge hgreedy hdecomp hp hy₂
  rwa [hunique y₁ hp_y₁] at hy₁_R

/-! ### Concrete non-vacuity witness -/

/-- Non-vacuity witness on length-2 binary strings maximizing the number of `true` entries:
the local criterion preferring `true` over `false` at the latest step satisfies
`BetterGlobal`, `BestGlobal`, and `GreedyPrefixOptimal`, and uniquely yields `[true, true]`
as a globally optimal solution. -/
theorem monotonicity_nonvacuity :
    ∃ (step S : SetRel (List Bool) (List Bool))
      (β : SetRel (List Bool) (List Bool))
      (R : SetRel (List Bool) (List Bool)),
      BetterGlobal S β R ∧
      BestGlobal step S β R ∧
      GreedyPrefixOptimal step S β R [] ∧
      IsGreedyPrefix step S [] [true, true] ∧
      ∀ y, ([], y) ∈ β → ([true, true], y) ∈ R := by
  let countTrue : List Bool → ℕ := fun l ↦ l.count true
  let step : SetRel (List Bool) (List Bool) :=
    {x | x.1.length < 2 ∧ ∃ b : Bool, x.2 = x.1 ++ [b]}
  let S : SetRel (List Bool) (List Bool) :=
    {x | ∃ p b₁ b₂, x.1 = p ++ [b₁] ∧ x.2 = p ++ [b₂] ∧ (b₂ = true → b₁ = true)}
  let β : SetRel (List Bool) (List Bool) :=
    {x | x.2.length = 2 ∧ x.1 <+: x.2}
  let R : SetRel (List Bool) (List Bool) :=
    {x | countTrue x.2 ≤ countTrue x.1}
  have hBetter : BetterGlobal S β R := by
    rw [betterGlobal_iff]
    rintro p₁ p₂ y₂ ⟨p, b₁, b₂, hp₁, hp₂, himp⟩ ⟨hlen, r, hr⟩
    dsimp only at hp₁ hp₂ hlen hr
    subst hp₁ hp₂
    refine ⟨p ++ [b₁] ++ r, ⟨?_, List.prefix_append _ _⟩, ?_⟩
    · have hlen2 : (p ++ [b₂] ++ r).length = 2 := by rw [hr]; exact hlen
      simp only [List.length_append, List.length_singleton] at hlen2 ⊢
      exact hlen2
    · change countTrue y₂ ≤ countTrue (p ++ [b₁] ++ r)
      rw [← hr]
      simp only [countTrue, List.append_assoc, List.count_append]
      cases b₂ with
      | false =>
        cases b₁ <;> simp
      | true =>
        rw [himp rfl]
  have hBest : BestGlobal step S β R := hBetter.toBestGlobal
  have hGreedy : GreedyPrefixOptimal step S β R [] := hBest.toGreedyPrefixOptimal
  have hstep1 : IsLocallyOptimal step S [] [true] := by
    refine ⟨⟨by simp, true, rfl⟩, fun p₂ ⟨_, b₂, hb₂⟩ ↦ ?_⟩
    exact ⟨[], true, b₂, rfl, hb₂, fun _ ↦ rfl⟩
  have hstep2 : IsLocallyOptimal step S [true] [true, true] := by
    refine ⟨⟨by simp, true, rfl⟩, fun p₂ ⟨_, b₂, hb₂⟩ ↦ ?_⟩
    exact ⟨[true], true, b₂, rfl, hb₂, fun _ ↦ rfl⟩
  have hpref : IsGreedyPrefix step S [] [true, true] :=
    (IsGreedyPrefix.base.step hstep1).step hstep2
  have hRefl : R.IsRefl := ⟨fun x ↦ le_refl (countTrue x)⟩
  have hTrans : R.IsTrans := ⟨fun _ _ _ h1 h2 ↦ show countTrue _ ≤ countTrue _ from le_trans h2 h1⟩
  have hdecomp : ∀ p p' y, IsGreedyPrefix step S [] p → IsLocallyOptimal step S p p' →
      (p, y) ∈ β → ∃ p₂, (p, p₂) ∈ step ∧ (p₂, y) ∈ β := by
    rintro p p' y _ ⟨⟨hlen_p, _⟩, _⟩ ⟨hlen_y, r, hr⟩
    dsimp only at hlen_p hlen_y hr
    cases r with
    | nil =>
      simp only [List.append_nil] at hr
      rw [hr] at hlen_p
      omega
    | cons b r' =>
      refine ⟨p ++ [b], ⟨hlen_p, b, rfl⟩, ⟨hlen_y, r', ?_⟩⟩
      simpa [List.append_assoc] using hr
  have hunique : ∀ y, ([true, true], y) ∈ β → y = [true, true] := by
    rintro y ⟨hlen_y, r, hr⟩
    cases r with
    | nil => simpa using hr.symm
    | cons b r' =>
      have : ([true, true] ++ b :: r').length = 2 := hr ▸ hlen_y
      simp at this
  exact ⟨step, S, β, R, hBetter, hBest, hGreedy, hpref,
    greedy_complete_optimal hGreedy hdecomp hpref hunique⟩

end Papers.arxiv_2508_00776
