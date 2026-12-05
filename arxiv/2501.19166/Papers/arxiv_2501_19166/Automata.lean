module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Papers.arxiv_2501_19166.Preliminaries

import Mathlib.Basic.Finite.Set
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Lattice.Nat

/-!
# Section 3 Automata, Word Lengths, Thresholds, and Conjectures

This module formalizes Section 3 of Igor Rystsov, *"Černý type automata and rank conjecture"*
(`arXiv:2501.19166`, `paper.md`).

## Main definitions

- `Automaton` (Definition 3.1): a pair `(S, X)` consisting of a state type `S` and a generator
  set `X ⊆ Function.End S`.
- `Automaton.transitionMonoid`, `Automaton.rank`, `Automaton.IsSynchronizing`: transition monoid
  `M_A = ⟨X⟩`, rank `rk(A) = rk(M_A)`, and synchronization predicate.
- `genLength`: minimum length `l_X(f)` of a factorization of `f` over generators `X`.
- `rankThresholdOf`, `Automaton.resetThreshold`, `monoidRankThreshold`: rank threshold `rt_X(M)`,
  automaton reset/rank threshold `rt(A)`, and monoid rank threshold `rt(M)` (Eq. (7)).
- `CernyConjecture` (Conjecture 3.1) and `RankConjecture` (Conjecture 3.2).

## Main results

- `genLength_mul_le` (Eq. (6)): subadditivity `l_X(f * g) ≤ l_X(f) + l_X(g)`.
- `monoidRankThreshold_le`, `rankThresholdOf_le_monoidRankThreshold`,
  `exists_genSet_monoidRankThreshold_eq`: boundedness and attainment of the maximum `rt(M)` on
  finite state spaces.
-/

public section

namespace Papers.arxiv_2501_19166

section AutomatonDefs

/-- **Definition 3.1** (`paper.md:98`): An automaton `A = (S, X)` consists of a set of states `S`
and a subset of transformations `X ⊆ Function.End S`. -/
@[ext]
structure Automaton (S : Type*) where
  /-- The generating set of transformations `X ⊆ End(S)`. -/
  gens : Set (Function.End S)

variable {S : Type*}

/-- The transition monoid `M_A = ⟨X⟩` of an automaton `A = (S, X)`. -/
def Automaton.transitionMonoid (A : Automaton S) : Submonoid (Function.End S) :=
  Submonoid.closure A.gens

/-- The rank `rk(A) = rk(M_A)` of an automaton `A`. -/
noncomputable def Automaton.rank (A : Automaton S) : ℕ :=
  monoidRank A.transitionMonoid

/-- An automaton `A` is synchronizing if its transition monoid is synchronizing (`rk(A) = 1`). -/
def Automaton.IsSynchronizing (A : Automaton S) : Prop :=
  Papers.arxiv_2501_19166.IsSynchronizing A.transitionMonoid

theorem Automaton.transitionMonoid_eq (A : Automaton S) :
    A.transitionMonoid = Submonoid.closure A.gens := by
  rfl

theorem Automaton.rank_eq (A : Automaton S) :
    A.rank = monoidRank A.transitionMonoid := by
  rfl

theorem Automaton.isSynchronizing_iff (A : Automaton S) :
    A.IsSynchronizing ↔ Papers.arxiv_2501_19166.IsSynchronizing A.transitionMonoid :=
  Iff.rfl

end AutomatonDefs

section WordLength

variable {S : Type*}

/-- Membership in `Submonoid.closure X` is equivalent to representability as a finite list product
of elements of `X`. -/
theorem mem_closure_iff_exists_list_prod {X : Set (Function.End S)} {f : Function.End S} :
    f ∈ Submonoid.closure X ↔
      ∃ l : List (Function.End S), (∀ x ∈ l, x ∈ X) ∧ l.prod = f := by
  constructor
  · intro hf
    refine Submonoid.closure_induction (motive := fun g _ ↦
        ∃ l : List (Function.End S), (∀ x ∈ l, x ∈ X) ∧ l.prod = g)
      (fun x hx ↦ ⟨[x], by simp [hx], by simp⟩)
      ⟨[], by simp, by simp⟩
      (fun _ _ _ _ ⟨l₁, hl₁, hp₁⟩ ⟨l₂, hl₂, hp₂⟩ ↦
        ⟨l₁ ++ l₂, fun x hx ↦ (List.mem_append.1 hx).elim (hl₁ x) (hl₂ x), by
          rw [List.prod_append, hp₁, hp₂]⟩)
      hf
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact (Submonoid.closure X).one_mem
    | cons a t ih =>
      rw [List.prod_cons]
      exact (Submonoid.closure X).mul_mem
        (Submonoid.subset_closure (hl a (List.mem_cons_self ..)))
        (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- The length `l_X(f)` of a transformation `f` with respect to a generating set `X`, defined as
the minimum length of a list of elements of `X` whose product equals `f`. -/
noncomputable def genLength (X : Set (Function.End S)) (f : Function.End S) : ℕ :=
  sInf { n : ℕ | ∃ l : List (Function.End S), l.length = n ∧ (∀ x ∈ l, x ∈ X) ∧ l.prod = f }

theorem genLength_le_of_list_prod {X : Set (Function.End S)} {f : Function.End S}
    {l : List (Function.End S)} (hl : ∀ x ∈ l, x ∈ X) (hp : l.prod = f) :
    genLength X f ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, hp⟩

theorem exists_list_prod_of_mem_closure {X : Set (Function.End S)} {f : Function.End S}
    (hf : f ∈ Submonoid.closure X) :
    ∃ l : List (Function.End S),
      l.length = genLength X f ∧ (∀ x ∈ l, x ∈ X) ∧ l.prod = f := by
  rcases mem_closure_iff_exists_list_prod.1 hf with ⟨l, hl, hp⟩
  have hne :
      { n : ℕ | ∃ l : List (Function.End S),
        l.length = n ∧ (∀ x ∈ l, x ∈ X) ∧ l.prod = f }.Nonempty :=
    ⟨l.length, l, rfl, hl, hp⟩
  exact Nat.sInf_mem hne

theorem genLength_one (X : Set (Function.End S)) : genLength X 1 = 0 := by
  have hle : genLength X (1 : Function.End S) ≤ 0 :=
    genLength_le_of_list_prod (l := []) (by simp) (by simp)
  omega

theorem genLength_le_one_of_mem {X : Set (Function.End S)} {x : Function.End S} (hx : x ∈ X) :
    genLength X x ≤ 1 :=
  genLength_le_of_list_prod (l := [x]) (by simp [hx]) (by simp)

/-- **Eq. (6)** (`paper.md:105`): Subadditivity of generator length under multiplication. -/
theorem genLength_mul_le {X : Set (Function.End S)} {f g : Function.End S}
    (hf : f ∈ Submonoid.closure X) (hg : g ∈ Submonoid.closure X) :
    genLength X (f * g) ≤ genLength X f + genLength X g := by
  rcases exists_list_prod_of_mem_closure hf with ⟨l₁, hlen₁, hmem₁, hprod₁⟩
  rcases exists_list_prod_of_mem_closure hg with ⟨l₂, hlen₂, hmem₂, hprod₂⟩
  have hle := genLength_le_of_list_prod (X := X) (f := f * g) (l := l₁ ++ l₂)
    (fun x hx ↦ (List.mem_append.1 hx).elim (hmem₁ x) (hmem₂ x))
    (by rw [List.prod_append, hprod₁, hprod₂])
  simpa [List.length_append, hlen₁, hlen₂] using hle

theorem genLength_pow_le {X : Set (Function.End S)} {f : Function.End S}
    (hf : f ∈ Submonoid.closure X) (k : ℕ) :
    genLength X (f ^ k) ≤ k * genLength X f := by
  induction k with
  | zero => simp [genLength_one]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    calc
      genLength X (f ^ k * f) ≤ genLength X (f ^ k) + genLength X f :=
        genLength_mul_le ((Submonoid.closure X).pow_mem hf k) hf
      _ ≤ k * genLength X f + genLength X f := Nat.add_le_add_right ih _

theorem genLength_mono {X Y : Set (Function.End S)} (hXY : X ⊆ Y) {f : Function.End S}
    (hf : f ∈ Submonoid.closure X) : genLength Y f ≤ genLength X f := by
  rcases exists_list_prod_of_mem_closure hf with ⟨l, hlen, hmem, hprod⟩
  rw [← hlen]
  exact genLength_le_of_list_prod (fun x hx ↦ hXY (hmem x hx)) hprod

theorem le_genLength_of_forall_list {X : Set (Function.End S)} {f : Function.End S} {k : ℕ}
    (hf : f ∈ Submonoid.closure X)
    (h : ∀ l : List (Function.End S), (∀ x ∈ l, x ∈ X) → l.prod = f → k ≤ l.length) :
    k ≤ genLength X f := by
  rcases exists_list_prod_of_mem_closure hf with ⟨l, hlen, hmem, hprod⟩
  rw [← hlen]
  exact h l hmem hprod

end WordLength

section Thresholds

variable {S : Type*}

/-- The rank threshold `rt_X(M) = min { l_X(f) : f ∈ I(M) }` of a transformation monoid `M`
with respect to a generating set `X` (`paper.md:115`). -/
noncomputable def rankThresholdOf (X : Set (Function.End S))
    (M : Submonoid (Function.End S)) : ℕ :=
  sInf ((fun f ↦ genLength X f) '' minimalIdeal M)

/-- The reset/rank threshold `rt(A) = min { l_X(f) : f ∈ I(M_A) }` of an automaton `A = (S, X)`
(`paper.md:109`). -/
noncomputable def Automaton.resetThreshold (A : Automaton S) : ℕ :=
  rankThresholdOf A.gens A.transitionMonoid

theorem Automaton.resetThreshold_eq (A : Automaton S) :
    A.resetThreshold = rankThresholdOf A.gens A.transitionMonoid := by
  rfl

theorem rankThresholdOf_le {X : Set (Function.End S)} {M : Submonoid (Function.End S)}
    {f : Function.End S} (hf : f ∈ minimalIdeal M) :
    rankThresholdOf X M ≤ genLength X f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem exists_mem_minimalIdeal_genLength_eq (X : Set (Function.End S))
    (M : Submonoid (Function.End S)) :
    ∃ f ∈ minimalIdeal M, genLength X f = rankThresholdOf X M := by
  rcases exists_mem_minimalIdeal M with ⟨f₀, hf₀⟩
  have hne : ((fun f ↦ genLength X f) '' minimalIdeal M).Nonempty := ⟨genLength X f₀, f₀, hf₀, rfl⟩
  exact Nat.sInf_mem hne

theorem le_rankThresholdOf {X : Set (Function.End S)} {M : Submonoid (Function.End S)} {k : ℕ}
    (h : ∀ f ∈ minimalIdeal M, k ≤ genLength X f) : k ≤ rankThresholdOf X M := by
  rcases exists_mem_minimalIdeal_genLength_eq X M with ⟨f, hf, heq⟩
  rw [← heq]
  exact h f hf

theorem rankThresholdOf_mono {X Y : Set (Function.End S)} {M : Submonoid (Function.End S)}
    (hXY : X ⊆ Y) (hXM : Submonoid.closure X = M) :
    rankThresholdOf Y M ≤ rankThresholdOf X M := by
  rcases exists_mem_minimalIdeal_genLength_eq X M with ⟨f, hf, hlen⟩
  rw [← hlen]
  calc
    rankThresholdOf Y M ≤ genLength Y f := rankThresholdOf_le hf
    _ ≤ genLength X f := genLength_mono hXY (hXM.symm ▸ (mem_minimalIdeal_iff.1 hf).1)

/-- The rank threshold `rt(M) = max { rt_X(M) : X ⊆ M, ⟨X⟩ = M }` of a transformation monoid `M`
(Eq. (7), `paper.md:120`). -/
noncomputable def monoidRankThreshold (M : Submonoid (Function.End S)) : ℕ :=
  sSup { k : ℕ | ∃ X : Set (Function.End S),
    X ⊆ (M : Set (Function.End S)) ∧ Submonoid.closure X = M ∧ k = rankThresholdOf X M }

private theorem monoidRankThreshold_set_nonempty (M : Submonoid (Function.End S)) :
    { k : ℕ | ∃ X : Set (Function.End S),
      X ⊆ (M : Set (Function.End S)) ∧ Submonoid.closure X = M ∧
      k = rankThresholdOf X M }.Nonempty :=
  ⟨rankThresholdOf (M : Set (Function.End S)) M, (M : Set (Function.End S)),
    Set.Subset.rfl, Submonoid.closure_eq M, rfl⟩

private theorem monoidRankThreshold_set_finite [Finite S] (M : Submonoid (Function.End S)) :
    { k : ℕ | ∃ X : Set (Function.End S),
      X ⊆ (M : Set (Function.End S)) ∧ Submonoid.closure X = M ∧
      k = rankThresholdOf X M }.Finite := by
  have : Finite (Function.End S) := inferInstanceAs (Finite (S → S))
  have hsub :
      { k : ℕ | ∃ X : Set (Function.End S),
        X ⊆ (M : Set (Function.End S)) ∧ Submonoid.closure X = M ∧
        k = rankThresholdOf X M } ⊆
      (fun X : Set (Function.End S) ↦ rankThresholdOf X M) '' Set.univ := by
    rintro k ⟨X, _, _, rfl⟩
    exact ⟨X, Set.mem_univ X, rfl⟩
  exact ((Set.finite_univ (α := Set (Function.End S))).image _).subset hsub

theorem rankThresholdOf_le_monoidRankThreshold [Finite S] {M : Submonoid (Function.End S)}
    {X : Set (Function.End S)} (hXM : X ⊆ (M : Set (Function.End S)))
    (hgen : Submonoid.closure X = M) :
    rankThresholdOf X M ≤ monoidRankThreshold M :=
  le_csSup (monoidRankThreshold_set_finite M).bddAbove ⟨X, hXM, hgen, rfl⟩

theorem automaton_resetThreshold_le_monoidRankThreshold [Finite S] (A : Automaton S) :
    A.resetThreshold ≤ monoidRankThreshold A.transitionMonoid :=
  rankThresholdOf_le_monoidRankThreshold Submonoid.subset_closure rfl

theorem monoidRankThreshold_le {M : Submonoid (Function.End S)} {b : ℕ}
    (h : ∀ X : Set (Function.End S),
      X ⊆ (M : Set (Function.End S)) → Submonoid.closure X = M → rankThresholdOf X M ≤ b) :
    monoidRankThreshold M ≤ b := by
  refine csSup_le (monoidRankThreshold_set_nonempty M) ?_
  rintro k ⟨X, hXM, hgen, rfl⟩
  exact h X hXM hgen

theorem exists_genSet_monoidRankThreshold_eq [Finite S] (M : Submonoid (Function.End S)) :
    ∃ X : Set (Function.End S),
      X ⊆ (M : Set (Function.End S)) ∧ Submonoid.closure X = M ∧
      rankThresholdOf X M = monoidRankThreshold M := by
  have hmem :=
    Nat.sSup_mem (monoidRankThreshold_set_nonempty M) (monoidRankThreshold_set_finite M).bddAbove
  rcases hmem with ⟨X, hXM, hgen, hEq⟩
  exact ⟨X, hXM, hgen, hEq.symm⟩

end Thresholds

section Conjectures

universe u

/-- **Conjecture 3.1 (Černý conjecture)** (`paper.md:111`): Every synchronizing `n`-state
automaton `A = (S, X)` satisfies `rt(A) ≤ (n - 1)^2`. -/
def CernyConjecture : Prop :=
  ∀ (S : Type u) [Finite S], 2 < Nat.card S →
    ∀ A : Automaton S, A.IsSynchronizing → A.resetThreshold ≤ (Nat.card S - 1) ^ 2

/-- **Conjecture 3.2 (Rank conjecture)** (`paper.md:125`): Every `n`-state transformation monoid
`M` of rank `r` satisfies `rt(M) ≤ (n - r)^2`. -/
def RankConjecture : Prop :=
  ∀ (S : Type u) [Finite S], 2 < Nat.card S →
    ∀ M : Submonoid (Function.End S),
      monoidRankThreshold M ≤ (Nat.card S - monoidRank M) ^ 2

end Conjectures

end Papers.arxiv_2501_19166
