module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Irreducible Finite Semigroups and Generalized Permutation Matrices

This module formalizes sums and direct sums of subsemigroups in finite semigroups, reducible and
irreducible finite semigroups, the cardinality bounds for proper direct summands, the sufficient
condition for irreducibility via an indecomposable absorbing element, generalized permutation
matrices, and the Kendziorra–Schmidt–Zumbrägel characterization of invertible matrices over finite
additively idempotent irreducible semirings.

## Main declarations

- `Papers.«arxiv-2505.00664».semigroupSum`: pointwise sum `A + B` of two additive subsemigroups.
- `Papers.«arxiv-2505.00664».IsDirectSum`: disjoint direct sum decomposition `A ⊕ B`.
- `Papers.«arxiv-2505.00664».IsZeroDirectSum`: direct sum decomposition `A ⊕₀ B` with `A ∩ B = {0}`
  for additive monoids/semirings.
- `Papers.«arxiv-2505.00664».IsReducibleSemigroup`, `IsIrreducibleSemigroup`: reducibility and
  irreducibility of additive semigroups.
- `Papers.«arxiv-2505.00664».card_direct_summand_bounds`: `1 < Nat.card A` and `Nat.card A < n`.
- `Papers.«arxiv-2505.00664».irreducible_of_indecomposable_absorbing`: sufficient condition for
  irreducibility of a finite additive semigroup.
- `Papers.«arxiv-2505.00664».isIrreducibleSemigroup_of_finite`: every finite additive semigroup
  is irreducible under empty-intersection direct sums.
- `Papers.«arxiv-2505.00664».card_zeroDirectSum_bounds`: `1 < Nat.card A` and
  `Nat.card A < Nat.card R` for `IsZeroDirectSum`.
- `Papers.«arxiv-2505.00664».IsGenPermMatrix`: generalized permutation matrices over a semiring.
- `Papers.«arxiv-2505.00664».isUnit_iff_isGenPermMatrix`: characterization of invertible matrices
  over a nontrivial additively idempotent zero-irreducible semiring.

## Source correspondence

- Definitions 19–21 (`Circulant_key_exchange_revised.tex`, lines 289–301): `semigroupSum`,
  `IsDirectSum`, `IsReducibleSemigroup`, `IsIrreducibleSemigroup`.
- Lemma 22 (`Circulant_key_exchange_revised.tex`, line 305, `\label{lem:card}`):
  `card_direct_summand_bounds`.
- Theorem 23 (`Circulant_key_exchange_revised.tex`, line 311, `\label{thm:irred}`):
  `irreducible_of_indecomposable_absorbing`.
- Definition 25 (`Circulant_key_exchange_revised.tex`, line 338) & Theorem 26
  (`Circulant_key_exchange_revised.tex`, line 344, KSZ 2013): `IsGenPermMatrix`,
  `isUnit_iff_isGenPermMatrix`.

## Formalization notes

- Theorem 26 (`Circulant_key_exchange_revised.tex`, lines 344–346, `arXiv:2505.00664v4`) cites
  Kendziorra–Schmidt–Zumbrägel (2013), whose characterization of invertible matrices requires the
  finite semiring `R` to be additively idempotent (`∀ x : R, x + x = x`); over `ZMod 2`, which
  is additively irreducible, `!![1, 1; 1, 0]` is invertible without being a generalized
  permutation matrix. Accordingly, `isUnit_iff_isGenPermMatrix` includes the additive idempotence
  hypothesis.
- Definition 20 (`Circulant_key_exchange_revised.tex`, lines 293–295, `arXiv:2505.00664v4`)
  formulates direct sums of subsemigroups with `A ∩ B = ∅`, whereas in additively idempotent
  semirings with `0`, `0 = a + b` forces `a = 0 = b`, so submonoid direct sums intersect at
  `{0}`. Thus `isUnit_iff_isGenPermMatrix` is stated using `IsZeroDirectSum`
  (`IsAddZeroIrreducible`).
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators

section SemigroupDirectSum

/-- Pointwise sum `A + B = {a + b | a ∈ A, b ∈ B}` of two additive subsemigroups. -/
def semigroupSum {R : Type*} [Add R] (A B : AddSubsemigroup R) : Set R :=
  { c : R | ∃ a ∈ A, ∃ b ∈ B, a + b = c }

/-- Two additive subsemigroups `A, B` form a **direct sum** (`A ⊕ B`) if they are disjoint and
every element of `A + B` has a unique representation `a + b` with `a ∈ A` and `b ∈ B`. -/
def IsDirectSum {R : Type*} [Add R] (A B : AddSubsemigroup R) : Prop :=
  Disjoint (A : Set R) (B : Set R) ∧
  ∀ c ∈ semigroupSum A B, ∃! p : A × B, p.1.1 + p.2.1 = c

/-- An additive semigroup `(R, +)` is **reducible** if there exist proper additive
subsemigroups `A, B ≠ ⊤` whose direct sum equals `R`. -/
def IsReducibleSemigroup (R : Type*) [AddSemigroup R] : Prop :=
  ∃ A B : AddSubsemigroup R,
    A ≠ ⊤ ∧ B ≠ ⊤ ∧ IsDirectSum A B ∧ semigroupSum A B = Set.univ

/-- An additive semigroup `(R, +)` is **irreducible** if it is not reducible. -/
def IsIrreducibleSemigroup (R : Type*) [AddSemigroup R] : Prop :=
  ¬ IsReducibleSemigroup R

/-- **Cardinality bounds for proper direct summands**: if a finite additive semigroup `R` is
a direct sum `R = A ⊕ B` of proper subsemigroups `A, B ≠ ⊤`, then
`1 < Nat.card A ∧ Nat.card A < Nat.card R` and `1 < Nat.card B ∧ Nat.card B < Nat.card R`. -/
theorem card_direct_summand_bounds {R : Type*} [AddSemigroup R] [Finite R]
    {A B : AddSubsemigroup R} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hdir : IsDirectSum A B) (hsum : semigroupSum A B = Set.univ) :
    (1 < Nat.card A ∧ Nat.card A < Nat.card R) ∧
    (1 < Nat.card B ∧ Nat.card B < Nat.card R) := by
  cases nonempty_fintype R
  classical
  have hcard_prod : Nat.card (A × B) = Nat.card R := by
    refine Nat.card_congr (Equiv.ofBijective (fun p : A × B ↦ p.1.1 + p.2.1) ⟨?_, ?_⟩)
    · intro p q hpq
      have hmem : p.1.1 + p.2.1 ∈ semigroupSum A B := ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
      rcases hdir.2 _ hmem with ⟨_, _, huniq⟩
      exact (huniq p rfl).trans (huniq q hpq.symm).symm
    · intro c
      have hc : c ∈ semigroupSum A B := by rw [hsum]; trivial
      rcases hc with ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [Nat.card_prod] at hcard_prod
  have hltA : Nat.card A < Nat.card R := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ : ∃ x : R, x ∉ A := by
      by_contra hall
      push Not at hall
      apply hA
      ext x
      simp [hall x]
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := x)
      fun ⟨a, ha⟩ ↦ hx (ha ▸ a.2)
  have hltB : Nat.card B < Nat.card R := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ : ∃ x : R, x ∉ B := by
      by_contra hall
      push Not at hall
      apply hB
      ext x
      simp [hall x]
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := x)
      fun ⟨b, hb⟩ ↦ hx (hb ▸ b.2)
  have h1A : 1 < Nat.card A := by
    by_contra hle
    have hpos : 0 < Nat.card R := by
      have hne : Nonempty (A × B) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        have hempR : IsEmpty R := by
          refine ⟨fun r ↦ ?_⟩
          have hc : r ∈ semigroupSum A B := by rw [hsum]; trivial
          rcases hc with ⟨a, ha, b, hb, _⟩
          exact hempty.false (⟨a, ha⟩, ⟨b, hb⟩)
        apply hA
        ext r
        exact hempR.elim r
      have hpos_prod : 0 < Nat.card (A × B) := Nat.card_pos
      rw [Nat.card_prod, hcard_prod] at hpos_prod
      exact hpos_prod
    have hA1 : Nat.card A = 1 := by
      rcases Nat.eq_zero_or_pos (Nat.card A) with h0 | hp
      · rw [h0, zero_mul] at hcard_prod; omega
      · omega
    rw [hA1, one_mul] at hcard_prod
    omega
  have h1B : 1 < Nat.card B := by
    by_contra hle
    have hpos : 0 < Nat.card R := lt_trans zero_lt_one (lt_trans h1A hltA)
    have hB1 : Nat.card B = 1 := by
      rcases Nat.eq_zero_or_pos (Nat.card B) with h0 | hp
      · rw [h0, mul_zero] at hcard_prod; omega
      · omega
    rw [hB1, mul_one] at hcard_prod
    omega
  exact ⟨⟨h1A, hltA⟩, ⟨h1B, hltB⟩⟩

/-- **Sufficient condition for irreducibility**: if a finite additive semigroup `(R, +)` contains
an absorbing element `x` (`x + y = y + x = x` for all `y`) that cannot be decomposed as `z + y = x`
with `z ≠ x` and `y ≠ x`, then `(R, +)` is irreducible. -/
theorem irreducible_of_indecomposable_absorbing {R : Type*} [AddSemigroup R] [Finite R]
    (x : R)
    (hindecomp : ∀ z y : R, z + y = x → z = x ∨ y = x)
    (habsorb : ∀ y : R, x + y = x ∧ y + x = x) :
    IsIrreducibleSemigroup R := by
  cases nonempty_fintype R
  classical
  rintro ⟨A, B, hA, hB, hdir, hsum⟩
  obtain ⟨⟨h1A, _⟩, ⟨h1B, _⟩⟩ := card_direct_summand_bounds hA hB hdir hsum
  have hxmem : x ∈ semigroupSum A B := by rw [hsum]; trivial
  rcases hxmem with ⟨a, ha, b, hb, hab⟩
  rcases hindecomp a b hab with hax | hbx
  · obtain ⟨d, hdB, hne'⟩ : ∃ d ∈ B, d ≠ b := by
      by_contra hall
      push Not at hall
      have hle1 : Nat.card B ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr
          ⟨fun u v ↦ Subtype.ext ((hall u.1 u.2).trans (hall v.1 v.2).symm)⟩
      omega
    rcases hdir.2 x ⟨a, ha, b, hb, hab⟩ with ⟨_, _, huniq⟩
    have eq1 := huniq (⟨a, ha⟩, ⟨d, hdB⟩) (by dsimp only; rw [hax]; exact (habsorb d).1)
    have eq2 := huniq (⟨a, ha⟩, ⟨b, hb⟩) hab
    exact hne' (congrArg (fun p : A × B ↦ p.2.1) (eq1.trans eq2.symm))
  · obtain ⟨d, hdA, hne'⟩ : ∃ d ∈ A, d ≠ a := by
      by_contra hall
      push Not at hall
      have hle1 : Nat.card A ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr
          ⟨fun u v ↦ Subtype.ext ((hall u.1 u.2).trans (hall v.1 v.2).symm)⟩
      omega
    rcases hdir.2 x ⟨a, ha, b, hb, hab⟩ with ⟨_, _, huniq⟩
    have eq1 := huniq (⟨d, hdA⟩, ⟨b, hb⟩) (by dsimp only; rw [hbx]; exact (habsorb d).2)
    have eq2 := huniq (⟨a, ha⟩, ⟨b, hb⟩) hab
    exact hne' (congrArg (fun p : A × B ↦ p.1.1) (eq1.trans eq2.symm))

/-- Every finite additive semigroup `(R, +)` is irreducible under empty-intersection direct sums:
any `A ⊕ B = R` decomposition of finite additive subsemigroups yields elements `eA ∈ A` and
`eB' ∈ B` satisfying `eA = eB'`, contradicting disjointness. -/
theorem isIrreducibleSemigroup_of_finite {R : Type*} [AddSemigroup R] [Finite R] :
    IsIrreducibleSemigroup R := by
  rintro ⟨A, B, hA, _, hdir, hsum⟩
  have hneR : Nonempty R := by
    by_contra h
    apply hA
    ext r
    exact absurd ⟨r⟩ h
  obtain ⟨r⟩ := hneR
  have hr : r ∈ semigroupSum A B := by rw [hsum]; trivial
  rcases hr with ⟨a₀, ha₀, _, _, _⟩
  have hB_idemp : ∀ a ∈ A, ∃ eB ∈ B, a + eB = a ∧ ∀ y ∈ B, eB + y = y := by
    intro a ha
    have ha_sum : a ∈ semigroupSum A B := by rw [hsum]; trivial
    rcases ha_sum with ⟨a', ha', b', hb', hab'⟩
    let f : B → B := fun y ↦ ⟨b' + y.1, B.add_mem hb' y.2⟩
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ hy
      have hhy : b' + y₁.1 = b' + y₂.1 := congrArg Subtype.val hy
      have hadd : a + y₁.1 = a + y₂.1 := by
        calc
          a + y₁.1 = (a' + b') + y₁.1 := by rw [hab']
          _ = a' + (b' + y₁.1) := add_assoc _ _ _
          _ = a' + (b' + y₂.1) := by rw [hhy]
          _ = (a' + b') + y₂.1 := (add_assoc _ _ _).symm
          _ = a + y₂.1 := by rw [hab']
      rcases hdir.2 (a + y₁.1) ⟨a, ha, y₁.1, y₁.2, rfl⟩ with ⟨_, _, huniq⟩
      have heq := (huniq (⟨a, ha⟩, y₁) rfl).trans (huniq (⟨a, ha⟩, y₂) hadd.symm).symm
      exact congrArg Prod.snd heq
    obtain ⟨eB, heB⟩ := Finite.surjective_of_injective hf_inj ⟨b', hb'⟩
    have hbe : b' + eB.1 = b' := congrArg Subtype.val heB
    refine ⟨eB.1, eB.2, ?_, ?_⟩
    · calc
        a + eB.1 = (a' + b') + eB.1 := by rw [hab']
        _ = a' + (b' + eB.1) := add_assoc _ _ _
        _ = a' + b' := by rw [hbe]
        _ = a := hab'
    · intro y hy
      have hf_eq : f ⟨eB.1 + y, B.add_mem eB.2 hy⟩ = f ⟨y, hy⟩ := by
        apply Subtype.ext
        dsimp only [f]
        rw [← add_assoc, hbe]
      exact congrArg Subtype.val (hf_inj hf_eq)
  have hA_idemp : ∀ b ∈ B, ∃ eA ∈ A, eA + b = b ∧ ∀ x ∈ A, x + eA = x := by
    intro b hb
    have hb_sum : b ∈ semigroupSum A B := by rw [hsum]; trivial
    rcases hb_sum with ⟨a'', ha'', b'', hb'', hab''⟩
    let g : A → A := fun x ↦ ⟨x.1 + a'', A.add_mem x.2 ha''⟩
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ hx
      have hhx : x₁.1 + a'' = x₂.1 + a'' := congrArg Subtype.val hx
      have hadd : x₁.1 + b = x₂.1 + b := by
        calc
          x₁.1 + b = x₁.1 + (a'' + b'') := by rw [hab'']
          _ = (x₁.1 + a'') + b'' := (add_assoc _ _ _).symm
          _ = (x₂.1 + a'') + b'' := by rw [hhx]
          _ = x₂.1 + (a'' + b'') := add_assoc _ _ _
          _ = x₂.1 + b := by rw [hab'']
      rcases hdir.2 (x₁.1 + b) ⟨x₁.1, x₁.2, b, hb, rfl⟩ with ⟨_, _, huniq⟩
      have heq := (huniq (x₁, ⟨b, hb⟩) rfl).trans (huniq (x₂, ⟨b, hb⟩) hadd.symm).symm
      exact congrArg Prod.fst heq
    obtain ⟨eA, heA⟩ := Finite.surjective_of_injective hg_inj ⟨a'', ha''⟩
    have hea : eA.1 + a'' = a'' := congrArg Subtype.val heA
    refine ⟨eA.1, eA.2, ?_, ?_⟩
    · calc
        eA.1 + b = eA.1 + (a'' + b'') := by rw [hab'']
        _ = (eA.1 + a'') + b'' := (add_assoc _ _ _).symm
        _ = a'' + b'' := by rw [hea]
        _ = b := hab''
    · intro x hx
      have hg_eq : g ⟨x + eA.1, A.add_mem hx eA.2⟩ = g ⟨x, hx⟩ := by
        apply Subtype.ext
        dsimp only [g]
        rw [add_assoc, hea]
      exact congrArg Subtype.val (hg_inj hg_eq)
  obtain ⟨eB, heB, _, heB_left⟩ := hB_idemp a₀ ha₀
  obtain ⟨eA, heA, heAB, _⟩ := hA_idemp eB heB
  obtain ⟨eB', heB', heAB', _⟩ := hB_idemp eA heA
  have heq : eA = eB' := by
    calc
      eA = eA + eB' := heAB'.symm
      _ = eA + (eB + eB') := by rw [heB_left eB' heB']
      _ = (eA + eB) + eB' := (add_assoc _ _ _).symm
      _ = eB + eB' := by rw [heAB]
      _ = eB' := heB_left eB' heB'
  exact Set.disjoint_left.mp hdir.1 heA (heq ▸ heB')

end SemigroupDirectSum

section ZeroDirectSumAndGenPerm

/-- Zero-direct-sum decomposition `R = A ⊕₀ B` for additive monoids/semirings with `0`:
`A` and `B` are nontrivial additive submonoids with `A ∩ B = {0}` such that every element of `R`
decomposes uniquely as `a + b` with `a ∈ A` and `b ∈ B`. -/
def IsZeroDirectSum {R : Type*} [AddZeroClass R] (A B : AddSubmonoid R) : Prop :=
  A ≠ ⊥ ∧ B ≠ ⊥ ∧ (∀ x : R, x ∈ A → x ∈ B → x = 0) ∧
  ∀ c : R, ∃! p : A × B, p.1.1 + p.2.1 = c

/-- A semiring `R` is **additively zero-irreducible** if `(R, +)` admits no `IsZeroDirectSum`
decomposition `R = A ⊕₀ B`. -/
def IsAddZeroIrreducible (R : Type*) [AddZeroClass R] : Prop :=
  ¬ ∃ A B : AddSubmonoid R, IsZeroDirectSum A B

/-- **Cardinality bounds for zero-direct-sum summands**: if a finite additive monoid `R` is a
zero-direct-sum `R = A ⊕₀ B`, then `1 < Nat.card A ∧ Nat.card A < Nat.card R` and
`1 < Nat.card B ∧ Nat.card B < Nat.card R`. -/
theorem card_zeroDirectSum_bounds {R : Type*} [AddMonoid R] [Finite R]
    {A B : AddSubmonoid R} (hdir : IsZeroDirectSum A B) :
    (1 < Nat.card A ∧ Nat.card A < Nat.card R) ∧
    (1 < Nat.card B ∧ Nat.card B < Nat.card R) := by
  cases nonempty_fintype R
  classical
  rcases hdir with ⟨hA, hB, _, huniq⟩
  have hcard_prod : Nat.card A * Nat.card B = Nat.card R := by
    rw [← Nat.card_prod]
    refine Nat.card_congr (Equiv.ofBijective (fun p : A × B ↦ p.1.1 + p.2.1) ⟨?_, ?_⟩)
    · intro p q hpq
      rcases huniq (p.1.1 + p.2.1) with ⟨_, _, h⟩
      exact (h p rfl).trans (h q hpq.symm).symm
    · intro c
      rcases huniq c with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
  have h1A : 1 < Nat.card A := by
    obtain ⟨a, haA, ha0⟩ : ∃ a ∈ A, a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hA
      ext y
      simp only [AddSubmonoid.mem_bot]
      exact ⟨hall y, fun hy ↦ hy ▸ A.zero_mem⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr
      ⟨⟨a, haA⟩, ⟨0, A.zero_mem⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩
  have h1B : 1 < Nat.card B := by
    obtain ⟨b, hbB, hb0⟩ : ∃ b ∈ B, b ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hB
      ext y
      simp only [AddSubmonoid.mem_bot]
      exact ⟨hall y, fun hy ↦ hy ▸ B.zero_mem⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr
      ⟨⟨b, hbB⟩, ⟨0, B.zero_mem⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩
  have hltA : Nat.card A < Nat.card R := by
    rw [← hcard_prod]
    exact lt_mul_of_one_lt_right (Nat.lt_trans Nat.zero_lt_one h1A) h1B
  have hltB : Nat.card B < Nat.card R := by
    rw [← hcard_prod]
    exact lt_mul_of_one_lt_left (Nat.lt_trans Nat.zero_lt_one h1B) h1A
  exact ⟨⟨h1A, hltA⟩, ⟨h1B, hltB⟩⟩

/-- An indecomposable absorbing element `x` in an additive monoid also implies
`IsAddZeroIrreducible R`. -/
theorem addZeroIrreducible_of_indecomposable_absorbing {R : Type*} [AddMonoid R]
    (x : R)
    (hindecomp : ∀ z y : R, z + y = x → z = x ∨ y = x)
    (habsorb : ∀ y : R, x + y = x ∧ y + x = x) :
    IsAddZeroIrreducible R := by
  rintro ⟨A, B, hA, hB, _, huniq⟩
  rcases huniq x with ⟨⟨a, b⟩, hab, h1⟩
  rcases hindecomp a.1 b.1 hab with hax | hbx
  · obtain ⟨d, hdB, hd0⟩ : ∃ d ∈ B, d ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hB
      ext y
      simp only [AddSubmonoid.mem_bot]
      exact ⟨hall y, fun hy ↦ hy ▸ B.zero_mem⟩
    have hdb : d ≠ b.1 := by
      intro heq
      apply hd0
      have e0 := h1 (a, ⟨0, B.zero_mem⟩) (by dsimp only; rw [hax, add_zero])
      have eb := h1 (a, b) hab
      have hb0 : b.1 = 0 := congrArg (fun p : A × B ↦ p.2.1) (eb.trans e0.symm)
      exact heq.trans hb0
    have e1 := h1 (a, ⟨d, hdB⟩) (by dsimp only; rw [hax]; exact (habsorb d).1)
    have e2 := h1 (a, b) hab
    exact hdb (congrArg (fun p : A × B ↦ p.2.1) (e1.trans e2.symm))
  · obtain ⟨d, hdA, hd0⟩ : ∃ d ∈ A, d ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hA
      ext y
      simp only [AddSubmonoid.mem_bot]
      exact ⟨hall y, fun hy ↦ hy ▸ A.zero_mem⟩
    have hda : d ≠ a.1 := by
      intro heq
      apply hd0
      have e0 := h1 (⟨0, A.zero_mem⟩, b) (by dsimp only; rw [hbx, zero_add])
      have ea := h1 (a, b) hab
      have ha0 : a.1 = 0 := congrArg (fun p : A × B ↦ p.1.1) (ea.trans e0.symm)
      exact heq.trans ha0
    have e1 := h1 (⟨d, hdA⟩, b) (by dsimp only; rw [hbx]; exact (habsorb d).2)
    have e2 := h1 (a, b) hab
    exact hda (congrArg (fun p : A × B ↦ p.1.1) (e1.trans e2.symm))

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is a **generalized permutation matrix** if each row
and each column contains a unique nonzero entry, and every nonzero entry is invertible (`IsUnit`).
-/
def IsGenPermMatrix {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, ∃! j : Fin n, A i j ≠ 0) ∧
  (∀ j : Fin n, ∃! i : Fin n, A i j ≠ 0) ∧
  (∀ i j : Fin n, A i j ≠ 0 → IsUnit (A i j))

/-- A generalized permutation matrix over any semiring is invertible (`IsUnit`). -/
theorem isUnit_of_isGenPermMatrix {R : Type*} [Semiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsGenPermMatrix A) :
    IsUnit A := by
  classical
  rcases hA with ⟨hrow, hcol, hunit⟩
  choose σ hσ_nz hσ_uniq using hrow
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ heq
    rcases hcol (σ i₁) with ⟨_, _, huniq_col⟩
    exact (huniq_col i₁ (hσ_nz i₁)).trans (huniq_col i₂ (heq ▸ hσ_nz i₂)).symm
  have hσ_bij : Function.Bijective σ := Fintype.bijective_iff_injective_and_card σ |>.mpr
    ⟨hσ_inj, rfl⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ hσ_bij
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun j i ↦
    if h : A i j ≠ 0 then ((hunit i j h).unit⁻¹ : Rˣ) else 0
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij
        simp [B, hσ_nz i]
      · have hnz_j : A j (σ i) = 0 := by
          by_contra hne
          rcases hcol (σ i) with ⟨_, _, huniq_col⟩
          exact hij ((huniq_col i (hσ_nz i)).trans (huniq_col j hne).symm)
        simp [B, hij, hnz_j]
    · intro k _ hk
      have hzk : A i k = 0 := by
        by_contra hne
        exact hk (hσ_uniq i k hne)
      simp [hzk]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hBA : B * A = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · have hej : σ (e.symm j) = j := e.apply_symm_apply j
      have hnz : A (e.symm j) j ≠ 0 := by
        have h0 := hσ_nz (e.symm j)
        rwa [hej] at h0
      by_cases hjk : j = k
      · subst hjk
        simp [B, hnz]
      · have hzk : A (e.symm j) k = 0 := by
          by_contra hne
          have hkq : k = σ (e.symm j) := hσ_uniq (e.symm j) k hne
          exact hjk (hej.symm.trans hkq.symm)
        simp [B, hjk, hzk]
    · intro i _ hi
      have hzi : A i j = 0 := by
        by_contra hne
        have hji : j = σ i := hσ_uniq i j hne
        apply hi
        apply e.injective
        simpa [e, Equiv.ofBijective_apply] using hji.symm
      simp [B, hzi]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

private lemma add_eq_zero_of_idemp {R : Type*} [AddCommMonoid R]
    (hidemp : ∀ x : R, x + x = x) {a b : R} (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    calc
      a = a + 0 := (add_zero a).symm
      _ = a + (a + b) := by rw [h]
      _ = (a + a) + b := (add_assoc a a b).symm
      _ = a + b := by rw [hidemp a]
      _ = 0 := h
  have hb : b = 0 := by
    rw [ha, zero_add] at h
    exact h
  exact ⟨ha, hb⟩

private lemma finset_sum_eq_zero_of_idemp {R : Type*} [AddCommMonoid R]
    (hidemp : ∀ x : R, x + x = x) {ι : Type*} (s : Finset ι) {f : ι → R}
    (h : ∑ i ∈ s, f i = 0) {i : ι} (hi : i ∈ s) :
    f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨hfa, hfs⟩ := add_eq_zero_of_idemp hidemp h
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hfa
    · exact ih hfs his

/-- **Kendziorra–Schmidt–Zumbrägel (2013) Theorem**: let `R` be a nontrivial additively
idempotent semiring whose additive monoid is zero-irreducible (`IsAddZeroIrreducible R`). Then a
matrix `A : Matrix (Fin n) (Fin n) R` is invertible (`IsUnit A`) if and only if `A` is a
generalized permutation matrix. -/
theorem isUnit_iff_isGenPermMatrix {R : Type*} [Semiring R] [Nontrivial R]
    (hidemp : ∀ x : R, x + x = x) (hirr : IsAddZeroIrreducible R)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsUnit A ↔ IsGenPermMatrix A := by
  refine ⟨fun hunit ↦ ?_, isUnit_of_isGenPermMatrix⟩
  classical
  rcases hunit with ⟨⟨A', B, hAB, hBA⟩, rfl⟩
  have hrow_unique : ∀ i : Fin n, ∃ k₀ : Fin n,
      A' i k₀ * B k₀ i = 1 ∧ ∀ k : Fin n, k ≠ k₀ → A' i k * B k i = 0 := by
    intro i
    let e : Fin n → R := fun k ↦ A' i k * B k i
    have hsum1 : ∑ k : Fin n, e k = 1 := by
      simpa [e, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAB i) i
    have horth : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → e k₁ * e k₂ = 0 := by
      intro k₁ k₂ hne
      have hBA0 : ∑ m : Fin n, B k₁ m * A' m k₂ = 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congrFun (congrFun hBA k₁) k₂
      have hmid : B k₁ i * A' i k₂ = 0 :=
        finset_sum_eq_zero_of_idemp hidemp Finset.univ hBA0 (Finset.mem_univ i)
      calc
        e k₁ * e k₂ = A' i k₁ * (B k₁ i * A' i k₂) * B k₂ i := by simp [e, mul_assoc]
        _ = 0 := by rw [hmid, mul_zero, zero_mul]
    have hidemp_e : ∀ k : Fin n, e k * e k = e k := by
      intro k
      calc
        e k * e k = ∑ k' : Fin n, e k * e k' := by
          rw [Finset.sum_eq_single k]
          · intro k' _ hk'
            exact horth k k' hk'.symm
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        _ = e k * ∑ k' : Fin n, e k' := (Finset.mul_sum _ _ _).symm
        _ = e k := by rw [hsum1, mul_one]
    have hsupp_ne : (Finset.univ.filter fun k : Fin n ↦ e k ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ k : Fin n, e k = 0 := by
        intro k
        by_contra hne
        have hk : k ∈ Finset.univ.filter fun k : Fin n ↦ e k ≠ 0 := by simp [hne]
        rw [hempty] at hk
        simp at hk
      rw [Finset.sum_eq_zero (fun k _ ↦ hall0 k)] at hsum1
      exact zero_ne_one hsum1
    obtain ⟨k₀, hk₀_mem⟩ := hsupp_ne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀_mem
    have hall_other : ∀ k : Fin n, k ≠ k₀ → e k = 0 := by
      intro k hne
      by_contra hne0
      let M₁ : AddSubmonoid R :=
        { carrier := { r : R | ∃ s : R, e k₀ * s = r }
          add_mem' := by
            rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
            exact ⟨s₁ + s₂, mul_add _ _ _⟩
          zero_mem' := ⟨0, mul_zero _⟩ }
      let M₂ : AddSubmonoid R :=
        { carrier := { r : R | ∃ s : R, (∑ j ∈ Finset.univ.erase k₀, e j) * s = r }
          add_mem' := by
            rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩
            exact ⟨s₁ + s₂, mul_add _ _ _⟩
          zero_mem' := ⟨0, mul_zero _⟩ }
      apply hirr
      refine ⟨M₁, M₂, ?_, ?_, ?_, ?_⟩
      · intro hbot
        have hem : e k₀ ∈ M₁ := ⟨e k₀, hidemp_e k₀⟩
        rw [hbot] at hem
        exact hk₀_mem hem
      · intro hbot
        have hsum_er : ∑ j ∈ Finset.univ.erase k₀, e j ≠ 0 := by
          intro hz
          have hk_mem : k ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩
          exact hne0 (finset_sum_eq_zero_of_idemp hidemp _ hz hk_mem)
        have hem : (∑ j ∈ Finset.univ.erase k₀, e j) * 1 ∈ M₂ := ⟨1, rfl⟩
        rw [hbot, AddSubmonoid.mem_bot, mul_one] at hem
        exact hsum_er hem
      · rintro x ⟨s₁, rfl⟩ ⟨s₂, hs₂⟩
        have horth_sum : e k₀ * (∑ j ∈ Finset.univ.erase k₀, e j) = 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact horth k₀ j (Finset.ne_of_mem_erase hj).symm
        calc
          e k₀ * s₁ = (e k₀ * e k₀) * s₁ := by rw [hidemp_e k₀]
          _ = e k₀ * (e k₀ * s₁) := mul_assoc _ _ _
          _ = e k₀ * ((∑ j ∈ Finset.univ.erase k₀, e j) * s₂) := by rw [hs₂]
          _ = (e k₀ * ∑ j ∈ Finset.univ.erase k₀, e j) * s₂ := (mul_assoc _ _ _).symm
          _ = 0 := by rw [horth_sum, zero_mul]
      · intro c
        refine ⟨(⟨e k₀ * c, ⟨c, rfl⟩⟩,
            ⟨(∑ j ∈ Finset.univ.erase k₀, e j) * c, ⟨c, rfl⟩⟩), ?_, ?_⟩
        · dsimp only
          rw [← add_mul, Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hsum1, one_mul]
        · rintro ⟨⟨_, s₁, rfl⟩, ⟨_, s₂, rfl⟩⟩ hc
          dsimp only at hc
          have horth_sum1 : e k₀ * (∑ j ∈ Finset.univ.erase k₀, e j) = 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun j hj ↦ horth k₀ j (Finset.ne_of_mem_erase hj).symm
          have horth_sum2 : (∑ j ∈ Finset.univ.erase k₀, e j) * e k₀ = 0 := by
            rw [Finset.sum_mul]
            exact Finset.sum_eq_zero fun j hj ↦ horth j k₀ (Finset.ne_of_mem_erase hj)
          have hsq2 : (∑ j ∈ Finset.univ.erase k₀, e j) * (∑ j ∈ Finset.univ.erase k₀, e j) =
              ∑ j ∈ Finset.univ.erase k₀, e j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · exact hidemp_e j
            · intro j' _ hj'
              exact horth j j' hj'.symm
            · intro hm
              exact absurd hj hm
          have h1 : e k₀ * s₁ = e k₀ * c := by
            have hzero : e k₀ * ((∑ j ∈ Finset.univ.erase k₀, e j) * s₂) = 0 := by
              rw [← mul_assoc, horth_sum1, zero_mul]
            calc
              e k₀ * s₁ = e k₀ * (e k₀ * s₁) + 0 := by
                rw [← mul_assoc, hidemp_e k₀, add_zero]
              _ = e k₀ * (e k₀ * s₁) + e k₀ * ((∑ j ∈ Finset.univ.erase k₀, e j) * s₂) := by
                rw [hzero]
              _ = e k₀ * (e k₀ * s₁ + (∑ j ∈ Finset.univ.erase k₀, e j) * s₂) :=
                (mul_add _ _ _).symm
              _ = e k₀ * c := by rw [hc]
          have h2 : (∑ j ∈ Finset.univ.erase k₀, e j) * s₂ =
              (∑ j ∈ Finset.univ.erase k₀, e j) * c := by
            have hzero : (∑ j ∈ Finset.univ.erase k₀, e j) * (e k₀ * s₁) = 0 := by
              rw [← mul_assoc, horth_sum2, zero_mul]
            calc
              (∑ j ∈ Finset.univ.erase k₀, e j) * s₂ =
                  0 + (∑ j ∈ Finset.univ.erase k₀, e j) * s₂ := (zero_add _).symm
              _ = (∑ j ∈ Finset.univ.erase k₀, e j) * (e k₀ * s₁) +
                  (∑ j ∈ Finset.univ.erase k₀, e j) * ((∑ j ∈ Finset.univ.erase k₀, e j) * s₂) := by
                rw [hzero, ← mul_assoc, hsq2]
              _ = (∑ j ∈ Finset.univ.erase k₀, e j) *
                  (e k₀ * s₁ + (∑ j ∈ Finset.univ.erase k₀, e j) * s₂) := (mul_add _ _ _).symm
              _ = (∑ j ∈ Finset.univ.erase k₀, e j) * c := by rw [hc]
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have hek0 : e k₀ = 1 := by
      rw [← hsum1, Finset.sum_eq_single k₀]
      · intro k _ hk
        exact hall_other k hk
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    exact ⟨k₀, hek0, hall_other⟩
  have hcol_unique : ∀ j : Fin n, ∃ i₀ : Fin n,
      B j i₀ * A' i₀ j = 1 ∧ ∀ i : Fin n, i ≠ i₀ → B j i * A' i j = 0 := by
    intro j
    let f : Fin n → R := fun i ↦ B j i * A' i j
    have hsum1 : ∑ i : Fin n, f i = 1 := by
      simpa [f, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBA j) j
    have horth : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → f i₁ * f i₂ = 0 := by
      intro i₁ i₂ hne
      have hAB0 : ∑ m : Fin n, A' i₁ m * B m i₂ = 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congrFun (congrFun hAB i₁) i₂
      have hmid : A' i₁ j * B j i₂ = 0 :=
        finset_sum_eq_zero_of_idemp hidemp Finset.univ hAB0 (Finset.mem_univ j)
      calc
        f i₁ * f i₂ = B j i₁ * (A' i₁ j * B j i₂) * A' i₂ j := by simp [f, mul_assoc]
        _ = 0 := by rw [hmid, mul_zero, zero_mul]
    have hidemp_f : ∀ i : Fin n, f i * f i = f i := by
      intro i
      calc
        f i * f i = ∑ i' : Fin n, f i * f i' := by
          rw [Finset.sum_eq_single i]
          · intro i' _ hi'
            exact horth i i' hi'.symm
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        _ = f i * ∑ i' : Fin n, f i' := (Finset.mul_sum _ _ _).symm
        _ = f i := by rw [hsum1, mul_one]
    obtain ⟨i₀, hi₀_mem⟩ : (Finset.univ.filter fun i : Fin n ↦ f i ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ i : Fin n, f i = 0 := by
        intro i
        by_contra hne
        have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ f i ≠ 0 := by simp [hne]
        rw [hempty] at hi
        simp at hi
      rw [Finset.sum_eq_zero (fun i _ ↦ hall0 i)] at hsum1
      exact zero_ne_one hsum1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem
    have hall_other : ∀ i : Fin n, i ≠ i₀ → f i = 0 := by
      intro i hne
      by_contra hne0
      let M₁ : AddSubmonoid R :=
        { carrier := { r : R | ∃ s : R, f i₀ * s = r }
          add_mem' := by rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩; exact ⟨s₁ + s₂, mul_add _ _ _⟩
          zero_mem' := ⟨0, mul_zero _⟩ }
      let M₂ : AddSubmonoid R :=
        { carrier := { r : R | ∃ s : R, (∑ m ∈ Finset.univ.erase i₀, f m) * s = r }
          add_mem' := by rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩; exact ⟨s₁ + s₂, mul_add _ _ _⟩
          zero_mem' := ⟨0, mul_zero _⟩ }
      apply hirr
      refine ⟨M₁, M₂, ?_, ?_, ?_, ?_⟩
      · intro hbot
        have hem : f i₀ ∈ M₁ := ⟨f i₀, hidemp_f i₀⟩
        rw [hbot] at hem
        exact hi₀_mem hem
      · intro hbot
        have hsum_er : ∑ m ∈ Finset.univ.erase i₀, f m ≠ 0 := by
          intro hz
          have hi_mem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
          exact hne0 (finset_sum_eq_zero_of_idemp hidemp _ hz hi_mem)
        have hem : (∑ m ∈ Finset.univ.erase i₀, f m) * 1 ∈ M₂ := ⟨1, rfl⟩
        rw [hbot, AddSubmonoid.mem_bot, mul_one] at hem
        exact hsum_er hem
      · rintro x ⟨s₁, rfl⟩ ⟨s₂, hs₂⟩
        have horth_sum : f i₀ * (∑ m ∈ Finset.univ.erase i₀, f m) = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun m hm ↦ horth i₀ m (Finset.ne_of_mem_erase hm).symm
        calc
          f i₀ * s₁ = f i₀ * (f i₀ * s₁) := by rw [← mul_assoc, hidemp_f i₀]
          _ = f i₀ * ((∑ m ∈ Finset.univ.erase i₀, f m) * s₂) := by rw [hs₂]
          _ = (f i₀ * ∑ m ∈ Finset.univ.erase i₀, f m) * s₂ := (mul_assoc _ _ _).symm
          _ = 0 := by rw [horth_sum, zero_mul]
      · intro c
        refine ⟨(⟨f i₀ * c, ⟨c, rfl⟩⟩,
            ⟨(∑ m ∈ Finset.univ.erase i₀, f m) * c, ⟨c, rfl⟩⟩), ?_, ?_⟩
        · dsimp only
          rw [← add_mul, Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hsum1, one_mul]
        · rintro ⟨⟨_, s₁, rfl⟩, ⟨_, s₂, rfl⟩⟩ hc
          dsimp only at hc
          have horth_sum1 : f i₀ * (∑ m ∈ Finset.univ.erase i₀, f m) = 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun m hm ↦ horth i₀ m (Finset.ne_of_mem_erase hm).symm
          have horth_sum2 : (∑ m ∈ Finset.univ.erase i₀, f m) * f i₀ = 0 := by
            rw [Finset.sum_mul]
            exact Finset.sum_eq_zero fun m hm ↦ horth m i₀ (Finset.ne_of_mem_erase hm)
          have hsq2 : (∑ m ∈ Finset.univ.erase i₀, f m) * (∑ m ∈ Finset.univ.erase i₀, f m) =
              ∑ m ∈ Finset.univ.erase i₀, f m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single m]
            · exact hidemp_f m
            · intro m' _ hm'
              exact horth m m' hm'.symm
            · intro hm0
              exact absurd hm hm0
          have h1 : f i₀ * s₁ = f i₀ * c := by
            have hzero : f i₀ * ((∑ m ∈ Finset.univ.erase i₀, f m) * s₂) = 0 := by
              rw [← mul_assoc, horth_sum1, zero_mul]
            calc
              f i₀ * s₁ = f i₀ * (f i₀ * s₁) + 0 := by rw [← mul_assoc, hidemp_f i₀, add_zero]
              _ = f i₀ * (f i₀ * s₁) + f i₀ * ((∑ m ∈ Finset.univ.erase i₀, f m) * s₂) := by
                rw [hzero]
              _ = f i₀ * (f i₀ * s₁ + (∑ m ∈ Finset.univ.erase i₀, f m) * s₂) :=
                (mul_add _ _ _).symm
              _ = f i₀ * c := by rw [hc]
          have h2 : (∑ m ∈ Finset.univ.erase i₀, f m) * s₂ =
              (∑ m ∈ Finset.univ.erase i₀, f m) * c := by
            have hzero : (∑ m ∈ Finset.univ.erase i₀, f m) * (f i₀ * s₁) = 0 := by
              rw [← mul_assoc, horth_sum2, zero_mul]
            calc
              (∑ m ∈ Finset.univ.erase i₀, f m) * s₂ =
                  0 + (∑ m ∈ Finset.univ.erase i₀, f m) * s₂ := (zero_add _).symm
              _ = (∑ m ∈ Finset.univ.erase i₀, f m) * (f i₀ * s₁) +
                  (∑ m ∈ Finset.univ.erase i₀, f m) * ((∑ m ∈ Finset.univ.erase i₀, f m) * s₂) := by
                rw [hzero, ← mul_assoc, hsq2]
              _ = (∑ m ∈ Finset.univ.erase i₀, f m) *
                  (f i₀ * s₁ + (∑ m ∈ Finset.univ.erase i₀, f m) * s₂) := (mul_add _ _ _).symm
              _ = (∑ m ∈ Finset.univ.erase i₀, f m) * c := by rw [hc]
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    have hfi0 : f i₀ = 1 := by
      rw [← hsum1, Finset.sum_eq_single i₀]
      · intro i _ hi
        exact hall_other i hi
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    exact ⟨i₀, hfi0, hall_other⟩
  have hunit_entry : ∀ i k : Fin n, A' i k * B k i = 1 → IsUnit (A' i k) ∧ B k i * A' i k = 1 := by
    intro i k h1
    obtain ⟨i₀, hfi0, hall_other⟩ := hcol_unique k
    have hi_eq : i = i₀ := by
      by_contra hne
      have h0 := hall_other i hne
      have hcontra : (1 : R) = 0 := by
        calc
          (1 : R) = 1 * 1 := (one_mul 1).symm
          _ = (A' i k * B k i) * (A' i k * B k i) := by rw [h1]
          _ = A' i k * (B k i * A' i k) * B k i := by simp [mul_assoc]
          _ = A' i k * 0 * B k i := by rw [h0]
          _ = 0 := by simp
      exact one_ne_zero hcontra
    subst hi_eq
    exact ⟨⟨⟨A' i k, B k i, h1, hfi0⟩, rfl⟩, hfi0⟩
  have hunit_entry_col : ∀ j i : Fin n, B j i * A' i j = 1 →
      IsUnit (A' i j) ∧ A' i j * B j i = 1 := by
    intro j i h1
    obtain ⟨k₀, hk₀, hall_row⟩ := hrow_unique i
    have hjk : j = k₀ := by
      by_contra hne
      have h0 := hall_row j hne
      have hcontra : (1 : R) = 0 := by
        calc
          (1 : R) = 1 * 1 := (one_mul 1).symm
          _ = (B j i * A' i j) * (B j i * A' i j) := by rw [h1]
          _ = B j i * (A' i j * B j i) * A' i j := by simp [mul_assoc]
          _ = B j i * 0 * A' i j := by rw [h0]
          _ = 0 := by simp
      exact one_ne_zero hcontra
    subst hjk
    exact ⟨⟨⟨A' i j, B j i, hk₀, h1⟩, rfl⟩, hk₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨k₀, hk₀, hall_row⟩ := hrow_unique i
    refine ⟨k₀, fun h0 ↦ ?_, fun k hk_nz ↦ ?_⟩
    · dsimp only at h0
      rw [h0, zero_mul] at hk₀
      exact one_ne_zero hk₀.symm
    by_contra hne
    obtain ⟨i₀, hfi0, _⟩ := hcol_unique k
    have h0 : A' i k * B k i = 0 := hall_row k hne
    have hAB_i_i₀ : ∑ m : Fin n, A' i m * B m i₀ = 0 := by
      have hii0 : i ≠ i₀ := by
        intro heq; subst heq
        have hcontra : (1 : R) = 0 := by
          calc
            (1 : R) = (B k i * A' i k) * (B k i * A' i k) := by rw [hfi0, mul_one]
            _ = B k i * (A' i k * B k i) * A' i k := by simp [mul_assoc]
            _ = 0 := by rw [h0, mul_zero, zero_mul]
        exact one_ne_zero hcontra
      have h1 := congrFun (congrFun hAB i) i₀
      simpa [Matrix.mul_apply, Matrix.one_apply, hii0] using h1
    have hAi_Bi0 : A' i k * B k i₀ = 0 :=
      finset_sum_eq_zero_of_idemp hidemp Finset.univ hAB_i_i₀ (Finset.mem_univ k)
    apply hk_nz
    dsimp only
    calc
      A' i k = A' i k * 1 := (mul_one _).symm
      _ = A' i k * (B k i₀ * A' i₀ k) := by rw [hfi0]
      _ = (A' i k * B k i₀) * A' i₀ k := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hAi_Bi0, zero_mul]
  · intro j
    obtain ⟨i₀, hfi0, _⟩ := hcol_unique j
    obtain ⟨_, hAB1⟩ := hunit_entry_col j i₀ hfi0
    refine ⟨i₀, fun h0 ↦ ?_, fun i hi_nz ↦ ?_⟩
    · dsimp only at h0
      rw [h0, zero_mul] at hAB1
      exact one_ne_zero hAB1.symm
    by_contra hne
    have hAB_i_i₀ : ∑ m : Fin n, A' i m * B m i₀ = 0 := by
      have h1 := congrFun (congrFun hAB i) i₀
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using h1
    have hAij_Bji0 : A' i j * B j i₀ = 0 :=
      finset_sum_eq_zero_of_idemp hidemp Finset.univ hAB_i_i₀ (Finset.mem_univ j)
    apply hi_nz
    dsimp only
    calc
      A' i j = A' i j * 1 := (mul_one _).symm
      _ = A' i j * (B j i₀ * A' i₀ j) := by rw [hfi0]
      _ = (A' i j * B j i₀) * A' i₀ j := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hAij_Bji0, zero_mul]
  · intro i j hne
    dsimp only at hne ⊢
    obtain ⟨k₀, hk₀, hall_row⟩ := hrow_unique i
    have hjk : j = k₀ := by
      by_contra hne_jk
      obtain ⟨i₀, hfi0, _⟩ := hcol_unique j
      have hAB_i_i₀ : ∑ m : Fin n, A' i m * B m i₀ = 0 := by
        have hii0 : i ≠ i₀ := by
          intro heq; subst heq
          obtain ⟨_, hAB1⟩ := hunit_entry_col j i hfi0
          have h0 := hall_row j hne_jk
          rw [hAB1] at h0; exact one_ne_zero h0
        have h1 := congrFun (congrFun hAB i) i₀
        simpa [Matrix.mul_apply, Matrix.one_apply, hii0] using h1
      have hAij_Bji0 : A' i j * B j i₀ = 0 :=
        finset_sum_eq_zero_of_idemp hidemp Finset.univ hAB_i_i₀ (Finset.mem_univ j)
      apply hne
      calc
        A' i j = A' i j * 1 := (mul_one _).symm
        _ = A' i j * (B j i₀ * A' i₀ j) := by rw [hfi0]
        _ = (A' i j * B j i₀) * A' i₀ j := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hAij_Bji0, zero_mul]
    subst hjk
    exact (hunit_entry i j hk₀).1

end ZeroDirectSumAndGenPerm

end Papers.arxiv_2505_00664
