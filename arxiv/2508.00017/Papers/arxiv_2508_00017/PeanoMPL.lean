module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Sergeev, "Generative Logic: A
   Deterministic Reasoning Engine", arXiv:2508.00017, https://arxiv.org/abs/2508.00017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# MPL Listings for Functions and Peano Arithmetic, Arithmetic Laws, and Independence

This module formalizes Listing 1 (`fXY[f,X,Y]`, `main.tex:252-282`), Listing 2
(`NaturalNumbers[N,i0,i1,s,+,*]`, `main.tex:287-380`), the six foundational Peano arithmetic laws
cited in the Abstract (`main.tex:142`) and Conclusion (`main.tex:681-684`), the running example
`∀ n ∈ ℕ, 0 + n = n + 0` (`main.tex:422`), and an independence analysis of Listing 2 without
induction.

## Main definitions

- `Papers.arxiv_2508_00017.IsMPLFunction`: literal relational transcription of Listing 1
  `fXY[f,X,Y]` (`main.tex:253-281`).
- `Papers.arxiv_2508_00017.IsMPLBinOp`: binary-operation counterpart `fXYZ[op,X,Y,Z]` used in
  Listing 2 (`main.tex:317, 348`).
- `Papers.arxiv_2508_00017.IsMPLNaturalNumbers`: literal 11-conjunct relational transcription of
  Listing 2 `NaturalNumbers[N,i0,i1,s,+,*]` (`main.tex:288-379`).
- `Papers.arxiv_2508_00017.SatisfiesInduction`: Peano's induction principle on `(N, i0, s)`
  corresponding to GL's induction/recursion reasoning strategy (`main.tex:463, 504`).

## Main results

- `Papers.arxiv_2508_00017.isMPLFunction_iff_exists_unique_fn` and
  `Papers.arxiv_2508_00017.isMPLBinOp_iff_exists_unique_fn`: Listing 1 (`fXY`) and `fXYZ`
  characterize exact graphs of unique total functions `X → Y` and `X → Y → Z`.
- `Papers.arxiv_2508_00017.nat_satisfies_isMPLNaturalNumbers`: standard `ℕ` satisfies Listing 2
  and induction.
- `Papers.arxiv_2508_00017.exists_unique_iso_nat_of_mplNat`: Dedekind categoricity — every model
  of `IsMPLNaturalNumbers` + `SatisfiesInduction` is uniquely isomorphic to `ℕ`.
- `Papers.arxiv_2508_00017.add_assoc_of_mplNat`, `add_comm_of_mplNat`,
  `zero_add_eq_add_zero_of_mplNat`, `mul_assoc_of_mplNat`, `mul_comm_of_mplNat`,
  `left_distrib_of_mplNat`, `right_distrib_of_mplNat`: all six foundational arithmetic laws hold in
  every inductive model of Listing 2.
- `Papers.arxiv_2508_00017.nonstandard_satisfies_listing2` and
  `Papers.arxiv_2508_00017.listing2_independent_of_arithmetic_laws`: concrete non-standard model
  on `ℕ ⊕ ℤ` satisfying all 11 conjuncts of Listing 2 verbatim in which commutativity of `+`,
  commutativity of `*`, associativity of `*`, and right distributivity all fail, proving that
  Listing 2 alone (without induction) does not entail these laws.
-/

public section

namespace Papers.arxiv_2508_00017

/-! ### Section 3.2.4, Listing 1: `fXY[f,X,Y]` and `fXYZ[op,X,Y,Z]` -/

/-- Literal relational semantics of Listing 1 `fXY[f,X,Y]` (`main.tex:252-282`): `f ⊆ X × Y`,
every `x ∈ X` has at least one `y ∈ Y` with `(x, y) ∈ f` (encoded via `¬ ∀ y ∈ Y, (x, y) ∉ f`), and
every `x ∈ X` has at most one `y` with `(x, y) ∈ f`. -/
public def IsMPLFunction {α β : Type*} (f : Set (α × β)) (X : Set α) (Y : Set β) : Prop :=
  (∀ x y, (x, y) ∈ f → x ∈ X ∧ y ∈ Y) ∧
  (∀ x, x ∈ X → ¬ (∀ y, y ∈ Y → ¬ ((x, y) ∈ f))) ∧
  (∀ x, x ∈ X → ∀ y₁ y₂, ((x, y₁) ∈ f ∧ (x, y₂) ∈ f) → y₁ = y₂)

/-- Binary-operation analogue `fXYZ[op,X,Y,Z]` used in Listing 2 (`main.tex:317, 348`). -/
public def IsMPLBinOp {α β γ : Type*}
    (op : Set (α × β × γ)) (X : Set α) (Y : Set β) (Z : Set γ) : Prop :=
  (∀ x y z, (x, y, z) ∈ op → x ∈ X ∧ y ∈ Y ∧ z ∈ Z) ∧
  (∀ x y, x ∈ X → y ∈ Y → ¬ (∀ z, z ∈ Z → ¬ ((x, y, z) ∈ op))) ∧
  (∀ x y, x ∈ X → y ∈ Y → ∀ z₁ z₂, ((x, y, z₁) ∈ op ∧ (x, y, z₂) ∈ op) → z₁ = z₂)

/-- Listing 1 faithfulness theorem (`main.tex:250-282`): `IsMPLFunction f X Y` holds if and only if
`f` is the graph of a unique total function `g : X → Y`. -/
public theorem isMPLFunction_iff_exists_unique_fn {α β : Type*}
    (f : Set (α × β)) (X : Set α) (Y : Set β) :
    IsMPLFunction f X Y ↔
      ∃! g : X → Y, f = {p : α × β | ∃ hx : p.1 ∈ X, p.2 = (g ⟨p.1, hx⟩).1} := by
  classical
  constructor
  · rintro ⟨hdom, htot, huniq⟩
    have hex : ∀ x : X, ∃ y : Y, (x.1, y.1) ∈ f := by
      intro x
      by_contra hnone
      push Not at hnone
      exact htot x.1 x.2 (fun y hy hmem ↦ hnone ⟨y, hy⟩ hmem)
    choose g hg using hex
    refine ⟨g, ?_, ?_⟩
    · ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxy
        have ⟨hx, _⟩ := hdom x y hxy
        refine ⟨hx, huniq x hx y (g ⟨x, hx⟩).1 ⟨hxy, hg ⟨x, hx⟩⟩⟩
      · rintro ⟨hx, hyEq⟩
        rw [hyEq]
        exact hg ⟨x, hx⟩
    · intro g' hg'
      funext x
      apply Subtype.ext
      have hmem : (x.1, (g' x).1) ∈ f := by
        rw [hg']
        exact ⟨x.2, rfl⟩
      exact huniq x.1 x.2 (g' x).1 (g x).1 ⟨hmem, hg x⟩
  · rintro ⟨g, rfl, -⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x y ⟨hx, hyEq⟩
      change y = (g ⟨x, hx⟩).1 at hyEq
      refine ⟨hx, ?_⟩
      rw [hyEq]
      exact (g ⟨x, hx⟩).2
    · intro x hx hall
      exact hall (g ⟨x, hx⟩).1 (g ⟨x, hx⟩).2 ⟨hx, rfl⟩
    · rintro x hx y₁ y₂ ⟨⟨hx₁, h1⟩, ⟨hx₂, h2⟩⟩
      exact h1.trans h2.symm

/-- Binary-operation characterization (`main.tex:317, 348`): `IsMPLBinOp op X Y Z` holds if and only
if `op` is the graph of a unique total binary operation `g : X → Y → Z`. -/
public theorem isMPLBinOp_iff_exists_unique_fn {α β γ : Type*}
    (op : Set (α × β × γ)) (X : Set α) (Y : Set β) (Z : Set γ) :
    IsMPLBinOp op X Y Z ↔
      ∃! g : X → Y → Z,
        op = {p : α × β × γ | ∃ hx : p.1 ∈ X, ∃ hy : p.2.1 ∈ Y,
          p.2.2 = (g ⟨p.1, hx⟩ ⟨p.2.1, hy⟩).1} := by
  classical
  constructor
  · rintro ⟨hdom, htot, huniq⟩
    have hex : ∀ x : X, ∀ y : Y, ∃ z : Z, (x.1, y.1, z.1) ∈ op := by
      intro x y
      by_contra hnone
      push Not at hnone
      exact htot x.1 y.1 x.2 y.2 (fun z hz hmem ↦ hnone ⟨z, hz⟩ hmem)
    choose g hg using hex
    refine ⟨g, ?_, ?_⟩
    · ext ⟨x, y, z⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxyz
        have ⟨hx, hy, _⟩ := hdom x y z hxyz
        exact ⟨hx, hy, huniq x y hx hy z (g ⟨x, hx⟩ ⟨y, hy⟩).1 ⟨hxyz, hg ⟨x, hx⟩ ⟨y, hy⟩⟩⟩
      · rintro ⟨hx, hy, hzEq⟩
        rw [hzEq]
        exact hg ⟨x, hx⟩ ⟨y, hy⟩
    · intro g' hg'
      funext x y
      apply Subtype.ext
      have hmem : (x.1, y.1, (g' x y).1) ∈ op := by
        rw [hg']
        exact ⟨x.2, y.2, rfl⟩
      exact huniq x.1 y.1 x.2 y.2 (g' x y).1 (g x y).1 ⟨hmem, hg x y⟩
  · rintro ⟨g, rfl, -⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x y z ⟨hx, hy, hzEq⟩
      change z = (g ⟨x, hx⟩ ⟨y, hy⟩).1 at hzEq
      refine ⟨hx, hy, ?_⟩
      rw [hzEq]
      exact (g ⟨x, hx⟩ ⟨y, hy⟩).2
    · intro x y hx hy hall
      exact hall (g ⟨x, hx⟩ ⟨y, hy⟩).1 (g ⟨x, hx⟩ ⟨y, hy⟩).2 ⟨hx, hy, rfl⟩
    · rintro x y _ _ z₁ z₂ ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
      exact h1.trans h2.symm

/-! ### Section 3.2.4, Listing 2: `NaturalNumbers[N,i0,i1,s,+,*]` -/

/-- Literal 11-conjunct relational semantics of Listing 2 `NaturalNumbers[N,i0,i1,s,+,*]`
(`main.tex:287-380`). Note that Listing 2 specifies zero, one, successor, injectivity, and the
recursive defining equations of addition and multiplication, without an induction axiom. -/
public def IsMPLNaturalNumbers {α : Type*}
    (N : Set α) (i0 i1 : α)
    (s : Set (α × α)) (addRel mulRel : Set (α × α × α)) : Prop :=
  i0 ∈ N ∧
  (i0, i1) ∈ s ∧
  IsMPLFunction s N N ∧
  (∀ n, n ∈ N → (n, i0) ∉ s) ∧
  (∀ m, m ∈ N → ∀ n₁ n₂, ((n₁, m) ∈ s ∧ (n₂, m) ∈ s) → n₁ = n₂) ∧
  IsMPLBinOp addRel N N N ∧
  (∀ a, a ∈ N → ∀ b, (a, i0, b) ∈ addRel → a = b) ∧
  (∀ b, b ∈ N → ∀ a c d, ((b, c) ∈ s ∧ (a, b, d) ∈ addRel) →
    ((∀ e, (a, c, e) ∈ addRel → (d, e) ∈ s) ∧
     (∀ e, (d, e) ∈ s → (a, c, e) ∈ addRel))) ∧
  IsMPLBinOp mulRel N N N ∧
  (∀ a, a ∈ N → ∀ b, (a, i0, b) ∈ mulRel → b = i0) ∧
  (∀ b, b ∈ N → ∀ a c d, ((b, c) ∈ s ∧ (a, b, d) ∈ mulRel) →
    ((∀ e, (d, a, e) ∈ addRel → (a, c, e) ∈ mulRel) ∧
     (∀ e, (a, c, e) ∈ mulRel → (d, a, e) ∈ addRel)))

/-- Second-order Peano induction principle on `(N, i0, s)`, corresponding to the induction/recursion
reasoning strategy described in Sections 3.6.3 and 3.7.2 (`main.tex:463, 504`). -/
public def SatisfiesInduction {α : Type*} (N : Set α) (i0 : α) (s : Set (α × α)) : Prop :=
  ∀ S : Set α, i0 ∈ S → (∀ x y, x ∈ N → x ∈ S → (x, y) ∈ s → y ∈ S) → N ⊆ S

/-- The standard relational graph of `Nat.succ` on `ℕ`. -/
public def natSuccRel : Set (ℕ × ℕ) := {p | p.2 = p.1 + 1}

/-- The standard relational graph of addition on `ℕ`. -/
public def natAddRel : Set (ℕ × ℕ × ℕ) := {p | p.2.2 = p.1 + p.2.1}

/-- The standard relational graph of multiplication on `ℕ`. -/
public def natMulRel : Set (ℕ × ℕ × ℕ) := {p | p.2.2 = p.1 * p.2.1}

/-- Standard `ℕ` satisfies all 11 conjuncts of Listing 2 `NaturalNumbers` (`main.tex:287-380`). -/
public theorem nat_satisfies_isMPLNaturalNumbers :
    IsMPLNaturalNumbers (Set.univ : Set ℕ) 0 1 natSuccRel natAddRel natMulRel := by
  refine ⟨trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ ⟨trivial, trivial⟩,
      fun x _ hall ↦ hall (x + 1) trivial rfl,
      fun _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro n _ h
    exact Nat.succ_ne_zero n h.symm
  · intro m _ n₁ n₂ ⟨h1, h2⟩
    exact Nat.succ.inj (h1.symm.trans h2)
  · refine ⟨fun _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩,
      fun x y _ _ hall ↦ hall (x + y) trivial rfl,
      fun _ _ _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro a _ b hab
    exact (hab.trans (Nat.add_zero a)).symm
  · intro b _ a c d ⟨hbc, habd⟩
    have hc : c = b + 1 := hbc
    have hd : d = a + b := habd
    constructor
    · intro e he
      change e = d + 1
      change e = a + c at he
      omega
    · intro e he
      change e = a + c
      change e = d + 1 at he
      omega
  · refine ⟨fun _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩,
      fun x y _ _ hall ↦ hall (x * y) trivial rfl,
      fun _ _ _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro a _ b hab
    exact hab.trans (Nat.mul_zero a)
  · intro b _ a c d ⟨hbc, habd⟩
    have hc : c = b + 1 := hbc
    have hd : d = a * b := habd
    constructor
    · intro e he
      change e = a * c
      change e = d + a at he
      rw [he, hd, hc, Nat.mul_succ]
    · intro e he
      change e = d + a
      change e = a * c at he
      rw [he, hd, hc, Nat.mul_succ]

/-- Standard `ℕ` satisfies `SatisfiesInduction`. -/
public theorem nat_satisfies_induction :
    SatisfiesInduction (Set.univ : Set ℕ) 0 natSuccRel := by
  intro S h0 hstep n _
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k (k + 1) trivial (ih trivial) rfl

/-! ### Dedekind Categoricity and the Six Foundational Peano Laws -/

/-- Any model of Listing 2 satisfies `i1 ∈ N`. -/
public theorem i1_mem_of_isMPLNaturalNumbers {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel) : i1 ∈ N :=
  (h.2.2.1.1 i0 i1 h.2.1).2

/-- Dedekind categoricity for MPL Peano arithmetic: every model `(N, i0, i1, s, addRel, mulRel)`
satisfying Listing 2 (`IsMPLNaturalNumbers`) together with `SatisfiesInduction` is uniquely
isomorphic to `ℕ`, preserving `0`, `1`, `s`, `+`, and `*`. -/
public theorem exists_unique_iso_nat_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s) :
    ∃! e : ℕ ≃ N,
      (e 0 : α) = i0 ∧
      (e 1 : α) = i1 ∧
      (∀ n : ℕ, ((e n : α), (e (n + 1) : α)) ∈ s) ∧
      (∀ m n : ℕ, ((e m : α), (e n : α), (e (m + n) : α)) ∈ addRel) ∧
      (∀ m n : ℕ, ((e m : α), (e n : α), (e (m * n) : α)) ∈ mulRel) := by
  classical
  rcases h with
    ⟨hi0, hi01, hs, hno0, hsinj, hadd, hadd0, hadds, hmul, hmul0, hmuls⟩
  obtain ⟨succFn, hsGraph, -⟩ := (isMPLFunction_iff_exists_unique_fn s N N).mp hs
  obtain ⟨addFn, haddGraph, -⟩ := (isMPLBinOp_iff_exists_unique_fn addRel N N N).mp hadd
  obtain ⟨mulFn, hmulGraph, -⟩ := (isMPLBinOp_iff_exists_unique_fn mulRel N N N).mp hmul
  have hsMem : ∀ x : N, (x.1, (succFn x).1) ∈ s := by
    intro x
    rw [hsGraph]
    exact ⟨x.2, rfl⟩
  have haddMem : ∀ x y : N, (x.1, y.1, (addFn x y).1) ∈ addRel := by
    intro x y
    rw [haddGraph]
    exact ⟨x.2, y.2, rfl⟩
  have hmulMem : ∀ x y : N, (x.1, y.1, (mulFn x y).1) ∈ mulRel := by
    intro x y
    rw [hmulGraph]
    exact ⟨x.2, y.2, rfl⟩
  let zeroN : N := ⟨i0, hi0⟩
  let f : ℕ → N := fun n ↦ succFn^[n] zeroN
  have hf0 : (f 0 : α) = i0 := rfl
  have hfsucc : ∀ n : ℕ, ((f n : α), (f (n + 1) : α)) ∈ s := by
    intro n
    simpa only [f, Function.iterate_succ_apply'] using hsMem (succFn^[n] zeroN)
  have hf1 : (f 1 : α) = i1 := hs.2.2 i0 hi0 (f 1).1 i1 ⟨hfsucc 0, hi01⟩
  have hfinj : Function.Injective f := by
    intro m
    induction m with
    | zero =>
      intro n hmn
      cases n with
      | zero => rfl
      | succ k =>
        exfalso
        have hmem : ((f k : α), i0) ∈ s := by
          have := hfsucc k
          rwa [← hmn] at this
        exact hno0 (f k).1 (f k).2 hmem
    | succ k ih =>
      intro n hmn
      cases n with
      | zero =>
        exfalso
        have hmem : ((f k : α), i0) ∈ s := by
          have := hfsucc k
          rwa [hmn] at this
        exact hno0 (f k).1 (f k).2 hmem
      | succ j =>
        congr 1
        apply ih
        apply Subtype.ext
        exact hsinj (f (j + 1)).1 (f (j + 1)).2 (f k).1 (f j).1
          ⟨by rw [← hmn]; exact hfsucc k, hfsucc j⟩
  have hfsurj : Function.Surjective f := by
    intro x
    have hsub : N ⊆ Set.range (fun n : ℕ ↦ (f n : α)) := by
      apply hind
      · exact ⟨0, hf0⟩
      · rintro a b _ ⟨n, rfl⟩ hab
        refine ⟨n + 1, ?_⟩
        exact hs.2.2 (f n).1 (f n).2 (f (n + 1)).1 b ⟨hfsucc n, hab⟩
    obtain ⟨n, hn⟩ := hsub x.2
    exact ⟨n, Subtype.ext hn⟩
  let e : ℕ ≃ N := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have he_apply : ∀ n : ℕ, e n = f n := fun _ ↦ rfl
  have he_add : ∀ m n : ℕ, ((e m : α), (e n : α), (e (m + n) : α)) ∈ addRel := by
    intro m n
    induction n with
    | zero =>
      have hmem := haddMem (e m) (e 0)
      have hval : (e m : α) = (addFn (e m) (e 0)).1 := hadd0 (e m).1 (e m).2 _ hmem
      simpa only [Nat.add_zero, hval] using hmem
    | succ k ih =>
      have hstep := (hadds (e k).1 (e k).2 (e m).1 (e (k + 1)).1 (e (m + k)).1
        ⟨hfsucc k, ih⟩).2 (e (m + k + 1)).1 (hfsucc (m + k))
      simpa only [Nat.add_assoc] using hstep
  have he_mul : ∀ m n : ℕ, ((e m : α), (e n : α), (e (m * n) : α)) ∈ mulRel := by
    intro m n
    induction n with
    | zero =>
      have hmem := hmulMem (e m) (e 0)
      have hval : (mulFn (e m) (e 0)).1 = i0 := hmul0 (e m).1 (e m).2 _ hmem
      simpa only [Nat.mul_zero, he_apply, hf0, ← hval] using hmem
    | succ k ih =>
      have hstep := (hmuls (e k).1 (e k).2 (e m).1 (e (k + 1)).1 (e (m * k)).1
        ⟨hfsucc k, ih⟩).1 (e (m * k + m)).1 (he_add (m * k) m)
      simpa only [Nat.mul_succ] using hstep
  refine ⟨e, ⟨hf0, hf1, hfsucc, he_add, he_mul⟩, ?_⟩
  rintro e' ⟨he'0, -, he'succ, -, -⟩
  ext n
  induction n with
  | zero => exact he'0.trans hf0.symm
  | succ k ih =>
    have hprev : e' k = e k := Subtype.ext ih
    have hmem' : ((e k : α), (e' (k + 1) : α)) ∈ s := by
      rw [← hprev]
      exact he'succ k
    exact hs.2.2 (e k).1 (e k).2 (e' (k + 1)).1 (e (k + 1)).1 ⟨hmem', hfsucc k⟩

private theorem binOp_apply_iso {α : Type*} {N : Set α} {op : Set (α × α × α)}
    {f : ℕ → ℕ → ℕ} {e : ℕ ≃ N}
    (hop : IsMPLBinOp op N N N)
    (he : ∀ m n : ℕ, ((e m : α), (e n : α), (e (f m n) : α)) ∈ op)
    {a b c : α} {m n : ℕ}
    (ha : (e m : α) = a) (hb : (e n : α) = b) (hmem : (a, b, c) ∈ op) :
    c = (e (f m n) : α) :=
  hop.2.2 a b (ha ▸ (e m).2) (hb ▸ (e n).2) c (e (f m n) : α)
    ⟨hmem, by rw [← ha, ← hb]; exact he m n⟩

private theorem exists_nat_preimages₂ {α : Type*} {N : Set α} (e : ℕ ≃ N)
    {a b : α} (ha : a ∈ N) (hb : b ∈ N) :
    ∃ m n : ℕ, (e m : α) = a ∧ (e n : α) = b := by
  obtain ⟨m, hm⟩ := e.surjective ⟨a, ha⟩
  obtain ⟨n, hn⟩ := e.surjective ⟨b, hb⟩
  exact ⟨m, n, congrArg Subtype.val hm, congrArg Subtype.val hn⟩

private theorem exists_nat_preimages₃ {α : Type*} {N : Set α} (e : ℕ ≃ N)
    {a b c : α} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) :
    ∃ m n k : ℕ, (e m : α) = a ∧ (e n : α) = b ∧ (e k : α) = c := by
  obtain ⟨m, n, hm, hn⟩ := exists_nat_preimages₂ e ha hb
  obtain ⟨k, hk⟩ := e.surjective ⟨c, hc⟩
  exact ⟨m, n, k, hm, hn, congrArg Subtype.val hk⟩

/-- Associativity of addition in every inductive model of Listing 2 (`main.tex:142, 683`). -/
theorem add_assoc_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b c ab bc lhs rhs : α}
    (hab : (a, b, ab) ∈ addRel) (hlhs : (ab, c, lhs) ∈ addRel)
    (hbc : (b, c, bc) ∈ addRel) (hrhs : (a, bc, rhs) ∈ addRel) :
    lhs = rhs := by
  obtain ⟨e, ⟨-, -, -, hadd, -⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have haddOp := h.2.2.2.2.2.1
  have ⟨ha, hb, _⟩ := haddOp.1 a b ab hab
  have ⟨_, hc, _⟩ := haddOp.1 ab c lhs hlhs
  obtain ⟨m, n, k, ha', hb', hc'⟩ := exists_nat_preimages₃ e ha hb hc
  have habEq := binOp_apply_iso haddOp hadd ha' hb' hab
  have hbcEq := binOp_apply_iso haddOp hadd hb' hc' hbc
  have hlhsEq := binOp_apply_iso haddOp hadd habEq.symm hc' hlhs
  have hrhsEq := binOp_apply_iso haddOp hadd ha' hbcEq.symm hrhs
  rw [hlhsEq, hrhsEq, Nat.add_assoc]

/-- Commutativity of addition in every inductive model of Listing 2 (`main.tex:142, 683`). -/
theorem add_comm_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b ab ba : α}
    (hab : (a, b, ab) ∈ addRel) (hba : (b, a, ba) ∈ addRel) :
    ab = ba := by
  obtain ⟨e, ⟨-, -, -, hadd, -⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have haddOp := h.2.2.2.2.2.1
  have ⟨ha, hb, _⟩ := haddOp.1 a b ab hab
  obtain ⟨m, n, ha', hb'⟩ := exists_nat_preimages₂ e ha hb
  have habEq := binOp_apply_iso haddOp hadd ha' hb' hab
  have hbaEq := binOp_apply_iso haddOp hadd hb' ha' hba
  rw [habEq, hbaEq, Nat.add_comm]

/-- The paper's running compilation example `∀ n ∈ ℕ, 0 + n = n + 0` (`main.tex:422`) in every
inductive model of Listing 2. -/
theorem zero_add_eq_add_zero_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {n lhs rhs : α}
    (hlhs : (i0, n, lhs) ∈ addRel) (hrhs : (n, i0, rhs) ∈ addRel) :
    lhs = rhs ∧ rhs = n := by
  have hcomm := add_comm_of_mplNat h hind hlhs hrhs
  have hn : n ∈ N := (h.2.2.2.2.2.1.1 n i0 rhs hrhs).1
  have hrhsN : n = rhs := h.2.2.2.2.2.2.1 n hn rhs hrhs
  exact ⟨hcomm, hrhsN.symm⟩

/-- Associativity of multiplication in every inductive model of Listing 2 (`main.tex:142, 683`). -/
theorem mul_assoc_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b c ab bc lhs rhs : α}
    (hab : (a, b, ab) ∈ mulRel) (hlhs : (ab, c, lhs) ∈ mulRel)
    (hbc : (b, c, bc) ∈ mulRel) (hrhs : (a, bc, rhs) ∈ mulRel) :
    lhs = rhs := by
  obtain ⟨e, ⟨-, -, -, -, hmul⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have hmulOp := h.2.2.2.2.2.2.2.2.1
  have ⟨ha, hb, _⟩ := hmulOp.1 a b ab hab
  have ⟨_, hc, _⟩ := hmulOp.1 ab c lhs hlhs
  obtain ⟨m, n, k, ha', hb', hc'⟩ := exists_nat_preimages₃ e ha hb hc
  have habEq := binOp_apply_iso hmulOp hmul ha' hb' hab
  have hbcEq := binOp_apply_iso hmulOp hmul hb' hc' hbc
  have hlhsEq := binOp_apply_iso hmulOp hmul habEq.symm hc' hlhs
  have hrhsEq := binOp_apply_iso hmulOp hmul ha' hbcEq.symm hrhs
  rw [hlhsEq, hrhsEq, Nat.mul_assoc]

/-- Commutativity of multiplication in every inductive model of Listing 2 (`main.tex:142, 683`). -/
theorem mul_comm_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b ab ba : α}
    (hab : (a, b, ab) ∈ mulRel) (hba : (b, a, ba) ∈ mulRel) :
    ab = ba := by
  obtain ⟨e, ⟨-, -, -, -, hmul⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have hmulOp := h.2.2.2.2.2.2.2.2.1
  have ⟨ha, hb, _⟩ := hmulOp.1 a b ab hab
  obtain ⟨m, n, ha', hb'⟩ := exists_nat_preimages₂ e ha hb
  have habEq := binOp_apply_iso hmulOp hmul ha' hb' hab
  have hbaEq := binOp_apply_iso hmulOp hmul hb' ha' hba
  rw [habEq, hbaEq, Nat.mul_comm]

/-- Left distributivity `a * (b + c) = a * b + a * c` in every inductive model of Listing 2
(`main.tex:142, 683`). -/
theorem left_distrib_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b c bc ab ac lhs rhs : α}
    (hbc : (b, c, bc) ∈ addRel) (hlhs : (a, bc, lhs) ∈ mulRel)
    (hab : (a, b, ab) ∈ mulRel) (hac : (a, c, ac) ∈ mulRel)
    (hrhs : (ab, ac, rhs) ∈ addRel) :
    lhs = rhs := by
  obtain ⟨e, ⟨-, -, -, hadd, hmul⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have haddOp := h.2.2.2.2.2.1
  have hmulOp := h.2.2.2.2.2.2.2.2.1
  have ⟨hb, hc, _⟩ := haddOp.1 b c bc hbc
  have ⟨ha, _, _⟩ := hmulOp.1 a bc lhs hlhs
  obtain ⟨m, n, k, ha', hb', hc'⟩ := exists_nat_preimages₃ e ha hb hc
  have hbcEq := binOp_apply_iso haddOp hadd hb' hc' hbc
  have habEq := binOp_apply_iso hmulOp hmul ha' hb' hab
  have hacEq := binOp_apply_iso hmulOp hmul ha' hc' hac
  have hlhsEq := binOp_apply_iso hmulOp hmul ha' hbcEq.symm hlhs
  have hrhsEq := binOp_apply_iso haddOp hadd habEq.symm hacEq.symm hrhs
  rw [hlhsEq, hrhsEq, Nat.mul_add]

/-- Right distributivity `(a + b) * c = a * c + b * c` in every inductive model of Listing 2
(`main.tex:142, 683`). -/
theorem right_distrib_of_mplNat {α : Type*}
    {N : Set α} {i0 i1 : α} {s : Set (α × α)} {addRel mulRel : Set (α × α × α)}
    (h : IsMPLNaturalNumbers N i0 i1 s addRel mulRel)
    (hind : SatisfiesInduction N i0 s)
    {a b c ab ac bc lhs rhs : α}
    (hab : (a, b, ab) ∈ addRel) (hlhs : (ab, c, lhs) ∈ mulRel)
    (hac : (a, c, ac) ∈ mulRel) (hbc : (b, c, bc) ∈ mulRel)
    (hrhs : (ac, bc, rhs) ∈ addRel) :
    lhs = rhs := by
  obtain ⟨e, ⟨-, -, -, hadd, hmul⟩, -⟩ := exists_unique_iso_nat_of_mplNat h hind
  have haddOp := h.2.2.2.2.2.1
  have hmulOp := h.2.2.2.2.2.2.2.2.1
  have ⟨ha, hb, _⟩ := haddOp.1 a b ab hab
  have ⟨_, hc, _⟩ := hmulOp.1 ab c lhs hlhs
  obtain ⟨m, n, k, ha', hb', hc'⟩ := exists_nat_preimages₃ e ha hb hc
  have habEq := binOp_apply_iso haddOp hadd ha' hb' hab
  have hacEq := binOp_apply_iso hmulOp hmul ha' hc' hac
  have hbcEq := binOp_apply_iso hmulOp hmul hb' hc' hbc
  have hlhsEq := binOp_apply_iso hmulOp hmul habEq.symm hc' hlhs
  have hrhsEq := binOp_apply_iso haddOp hadd hacEq.symm hbcEq.symm hrhs
  rw [hlhsEq, hrhsEq, Nat.add_mul]

/-! ### Independence of Arithmetic Laws from Listing 2 Without Induction -/

/-- Successor operation on the non-standard model `ℕ ⊕ ℤ` of Listing 2. -/
public def nsSucc : ℕ ⊕ ℤ → ℕ ⊕ ℤ
  | .inl n => .inl (n + 1)
  | .inr z => .inr (z + 1)

/-- Addition operation on the non-standard model `ℕ ⊕ ℤ` of Listing 2. -/
public def nsAdd : ℕ ⊕ ℤ → ℕ ⊕ ℤ → ℕ ⊕ ℤ
  | .inl a, .inl b => .inl (a + b)
  | .inr w, .inl b => .inr (w + b)
  | _, .inr z => .inr z

/-- Multiplication operation on the non-standard model `ℕ ⊕ ℤ` of Listing 2. -/
public def nsMul : ℕ ⊕ ℤ → ℕ ⊕ ℤ → ℕ ⊕ ℤ
  | .inl a, .inl b => .inl (a * b)
  | .inl a, .inr z => .inr ((a : ℤ) * z)
  | .inr _, .inl 0 => .inl 0
  | .inr w, .inl (_ + 1) => .inr w
  | .inr w, .inr _ => .inr w

/-- Relational graph of `nsSucc` on `ℕ ⊕ ℤ`. -/
public def nsSuccRel : Set ((ℕ ⊕ ℤ) × (ℕ ⊕ ℤ)) := {p | p.2 = nsSucc p.1}

/-- Relational graph of `nsAdd` on `ℕ ⊕ ℤ`. -/
public def nsAddRel : Set ((ℕ ⊕ ℤ) × (ℕ ⊕ ℤ) × (ℕ ⊕ ℤ)) := {p | p.2.2 = nsAdd p.1 p.2.1}

/-- Relational graph of `nsMul` on `ℕ ⊕ ℤ`. -/
public def nsMulRel : Set ((ℕ ⊕ ℤ) × (ℕ ⊕ ℤ) × (ℕ ⊕ ℤ)) := {p | p.2.2 = nsMul p.1 p.2.1}

private theorem nsAdd_nsSucc (a b : ℕ ⊕ ℤ) : nsAdd a (nsSucc b) = nsSucc (nsAdd a b) := by
  cases a with
  | inl m =>
    cases b with
    | inl n => simp [nsAdd, nsSucc, Nat.add_assoc]
    | inr z => simp [nsAdd, nsSucc]
  | inr w =>
    cases b with
    | inl n =>
      simp only [nsAdd, nsSucc, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    | inr z => simp [nsAdd, nsSucc]

private theorem nsMul_nsSucc (a b : ℕ ⊕ ℤ) : nsMul a (nsSucc b) = nsAdd (nsMul a b) a := by
  cases a with
  | inl m =>
    cases b with
    | inl n => simp [nsMul, nsSucc, nsAdd, Nat.mul_succ]
    | inr z =>
      simp only [nsMul, nsSucc, nsAdd]
      congr 1
      ring
  | inr w =>
    cases b with
    | inl n =>
      cases n with
      | zero => simp [nsMul, nsSucc, nsAdd]
      | succ k => simp [nsMul, nsSucc, nsAdd]
    | inr z => simp [nsMul, nsSucc, nsAdd]

/-- The non-standard model on `ℕ ⊕ ℤ` satisfies every single one of the 11 conjuncts of Listing 2
`NaturalNumbers` (`main.tex:287-380`) verbatim. -/
public theorem nonstandard_satisfies_listing2 :
    IsMPLNaturalNumbers (Set.univ : Set (ℕ ⊕ ℤ)) (.inl 0) (.inl 1)
      nsSuccRel nsAddRel nsMulRel := by
  refine ⟨trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ ↦ ⟨trivial, trivial⟩,
      fun x _ hall ↦ hall (nsSucc x) trivial rfl,
      fun _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro n _ h
    cases n with
    | inl k =>
      change Sum.inl 0 = Sum.inl (k + 1) at h
      exact Nat.succ_ne_zero k (Sum.inl.inj h).symm
    | inr z =>
      change Sum.inl 0 = Sum.inr (z + 1) at h
      cases h
  · intro m _ n₁ n₂ ⟨h1, h2⟩
    have hEq : nsSucc n₁ = nsSucc n₂ := h1.symm.trans h2
    cases n₁ with
    | inl k₁ =>
      cases n₂ with
      | inl k₂ =>
        exact congrArg Sum.inl (Nat.succ.inj (Sum.inl.inj hEq))
      | inr z₂ =>
        simp only [nsSucc] at hEq
        cases hEq
    | inr z₁ =>
      cases n₂ with
      | inl k₂ =>
        simp only [nsSucc] at hEq
        cases hEq
      | inr z₂ =>
        have hz : z₁ + 1 = z₂ + 1 := Sum.inr.inj hEq
        exact congrArg Sum.inr (by omega)
  · refine ⟨fun _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩,
      fun x y _ _ hall ↦ hall (nsAdd x y) trivial rfl,
      fun _ _ _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro a _ b hab
    change b = nsAdd a (.inl 0) at hab
    cases a with
    | inl m =>
      simp only [nsAdd, Nat.add_zero] at hab
      exact hab.symm
    | inr w =>
      simp only [nsAdd, Nat.cast_zero, add_zero] at hab
      exact hab.symm
  · intro b _ a c d ⟨hbc, habd⟩
    have hc : c = nsSucc b := hbc
    have hd : d = nsAdd a b := habd
    constructor
    · intro e he
      change e = nsSucc d
      change e = nsAdd a c at he
      rw [he, hc, hd, nsAdd_nsSucc]
    · intro e he
      change e = nsAdd a c
      change e = nsSucc d at he
      rw [he, hc, hd, nsAdd_nsSucc]
  · refine ⟨fun _ _ _ _ ↦ ⟨trivial, trivial, trivial⟩,
      fun x y _ _ hall ↦ hall (nsMul x y) trivial rfl,
      fun _ _ _ _ _ _ ⟨h1, h2⟩ ↦ h1.trans h2.symm⟩
  · intro a _ b hab
    change b = nsMul a (.inl 0) at hab
    cases a with
    | inl m => simpa [nsMul] using hab
    | inr w => simpa [nsMul] using hab
  · intro b _ a c d ⟨hbc, habd⟩
    have hc : c = nsSucc b := hbc
    have hd : d = nsMul a b := habd
    constructor
    · intro e he
      change e = nsMul a c
      change e = nsAdd d a at he
      rw [he, hc, hd, nsMul_nsSucc]
    · intro e he
      change e = nsAdd d a
      change e = nsMul a c at he
      rw [he, hc, hd, nsMul_nsSucc]

/-- Formal independence theorem for Listing 2 (`main.tex:287-380`): without an induction axiom,
Listing 2 alone admits a concrete model (`ℕ ⊕ ℤ`) in which commutativity of addition, commutativity
of multiplication, associativity of multiplication, and right distributivity all fail. -/
public theorem listing2_independent_of_arithmetic_laws :
    IsMPLNaturalNumbers (Set.univ : Set (ℕ ⊕ ℤ)) (.inl 0) (.inl 1)
      nsSuccRel nsAddRel nsMulRel ∧
    nsAdd (.inl 1) (.inr 0) ≠ nsAdd (.inr 0) (.inl 1) ∧
    nsMul (.inl 0) (.inr 1) ≠ nsMul (.inr 1) (.inl 0) ∧
    nsMul (nsMul (.inr 1) (.inl 0)) (.inr 0) ≠ nsMul (.inr 1) (nsMul (.inl 0) (.inr 0)) ∧
    nsMul (nsAdd (.inl 1) (.inl 1)) (.inr 1) ≠
      nsAdd (nsMul (.inl 1) (.inr 1)) (nsMul (.inl 1) (.inr 1)) := by
  refine ⟨nonstandard_satisfies_listing2, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end Papers.arxiv_2508_00017
