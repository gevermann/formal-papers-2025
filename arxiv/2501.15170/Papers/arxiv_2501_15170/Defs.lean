module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "A Question of Erdős and
   Graham on Covering Systems", arXiv:2501.15170, https://arxiv.org/abs/2501.15170. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.ModEq

/-!
# Congruence Systems, Coprime-Disjointness, and Non-Intersecting Integers

Foundational definitions and basic overlap/divisor properties for finite congruence systems,
distinct covering systems, coprime-disjoint (CD) congruence sets, non-intersecting integers,
and CD covering integers.

## Main declarations

* `Papers.arxiv_2501_15170.Covers`: an integer `x : ℤ` satisfies a congruence `(a, d) : ℤ × ℕ`.
* `Papers.arxiv_2501_15170.Overlaps`: two congruences share a common integer solution.
* `Papers.arxiv_2501_15170.IsValidCongruenceSet`: every congruence has positive modulus `0 < d`.
* `Papers.arxiv_2501_15170.IsDistinctCongruenceSet`: moduli exceed `1` and are pairwise distinct.
* `Papers.arxiv_2501_15170.IsCoveringSystem`: valid congruence set covering every integer.
* `Papers.arxiv_2501_15170.IsDistinctCoveringSystem`: distinct covering system of congruences.
* `Papers.arxiv_2501_15170.IsCoprimeDisjoint`: overlapping distinct congruences have coprime
  moduli.
* `Papers.arxiv_2501_15170.divisorCongruenceSet`: congruence set `{a_d mod d : d ∣ n, d > 1}`.
* `Papers.arxiv_2501_15170.IsNonIntersecting`: existence of a CD congruence set on divisors `> 1`
  of `n`.
* `Papers.arxiv_2501_15170.IsCDCovering`: existence of a CD distinct covering system on divisors
  `> 1` of `n`.

## Source correspondence

* Section 1 (`main.tex`, lines 52–70): definitions of covering
  system, distinct covering system, overlapping congruences, coprime-disjoint (CD) congruence set,
  non-intersecting integer, and CD covering integer.
* Section 2 (`main.tex`, lines 75–76): covering of integers and
  residue classes modulo multiples of the least common multiple of the moduli.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_15170

/-- An integer `x : ℤ` satisfies (is covered by) the congruence `c = (a, d) : ℤ × ℕ`, meaning
`0 < d` and `x ≡ a [ZMOD d]`. -/
def Covers (c : ℤ × ℕ) (x : ℤ) : Prop :=
  0 < c.2 ∧ x ≡ c.1 [ZMOD (c.2 : ℤ)]

theorem covers_def (c : ℤ × ℕ) (x : ℤ) :
    Covers c x ↔ 0 < c.2 ∧ x ≡ c.1 [ZMOD (c.2 : ℤ)] :=
  Iff.rfl

@[simp]
theorem covers_mk (a : ℤ) (d : ℕ) (x : ℤ) :
    Covers (a, d) x ↔ 0 < d ∧ x ≡ a [ZMOD (d : ℤ)] :=
  Iff.rfl

instance instDecidableCovers (c : ℤ × ℕ) (x : ℤ) : Decidable (Covers c x) :=
  inferInstanceAs (Decidable (0 < c.2 ∧ x ≡ c.1 [ZMOD (c.2 : ℤ)]))

/-- Two congruences `c₁` and `c₂` overlap if there exists an integer `x` covered by both. -/
def Overlaps (c₁ c₂ : ℤ × ℕ) : Prop :=
  ∃ x : ℤ, Covers c₁ x ∧ Covers c₂ x

theorem overlaps_def (c₁ c₂ : ℤ × ℕ) :
    Overlaps c₁ c₂ ↔ ∃ x : ℤ, Covers c₁ x ∧ Covers c₂ x :=
  Iff.rfl

/-- A finite set of congruences `A : Finset (ℤ × ℕ)` is valid if every congruence has positive
modulus `0 < c.2`. -/
def IsValidCongruenceSet (A : Finset (ℤ × ℕ)) : Prop :=
  ∀ c ∈ A, 0 < c.2

theorem isValidCongruenceSet_def (A : Finset (ℤ × ℕ)) :
    IsValidCongruenceSet A ↔ ∀ c ∈ A, 0 < c.2 :=
  Iff.rfl

/-- A finite set of congruences `A : Finset (ℤ × ℕ)` is distinct if every modulus satisfies
`1 < c.2` and all moduli are pairwise distinct (`1 < d₁ < d₂ < ⋯ < d_t`). -/
def IsDistinctCongruenceSet (A : Finset (ℤ × ℕ)) : Prop :=
  (∀ c ∈ A, 1 < c.2) ∧ Set.InjOn Prod.snd (A : Set (ℤ × ℕ))

theorem isDistinctCongruenceSet_def (A : Finset (ℤ × ℕ)) :
    IsDistinctCongruenceSet A ↔ (∀ c ∈ A, 1 < c.2) ∧ Set.InjOn Prod.snd (A : Set (ℤ × ℕ)) :=
  Iff.rfl

theorem IsDistinctCongruenceSet.isValid {A : Finset (ℤ × ℕ)} (hA : IsDistinctCongruenceSet A) :
    IsValidCongruenceSet A :=
  fun c hc => Nat.zero_lt_of_lt (hA.1 c hc)

/-- An integer `x : ℤ` is covered by a congruence set `A` if it is covered by at least one
congruence in `A`. -/
def CoveredBy (A : Finset (ℤ × ℕ)) (x : ℤ) : Prop :=
  ∃ c ∈ A, Covers c x

theorem coveredBy_def (A : Finset (ℤ × ℕ)) (x : ℤ) :
    CoveredBy A x ↔ ∃ c ∈ A, Covers c x :=
  Iff.rfl

instance instDecidableCoveredBy (A : Finset (ℤ × ℕ)) (x : ℤ) : Decidable (CoveredBy A x) :=
  inferInstanceAs (Decidable (∃ c ∈ A, Covers c x))

/-- A residue class `a mod l` (with `0 < l`) is covered by `A` if every integer congruent to `a`
modulo `l` is covered by `A`. -/
def CoversResidueClass (A : Finset (ℤ × ℕ)) (a : ℤ) (l : ℕ) : Prop :=
  0 < l ∧ ∀ x : ℤ, x ≡ a [ZMOD (l : ℤ)] → CoveredBy A x

theorem coversResidueClass_def (A : Finset (ℤ × ℕ)) (a : ℤ) (l : ℕ) :
    CoversResidueClass A a l ↔ 0 < l ∧ ∀ x : ℤ, x ≡ a [ZMOD (l : ℤ)] → CoveredBy A x :=
  Iff.rfl

/-- A finite set of congruences `A` is a covering system if every congruence has positive modulus
and every integer `x : ℤ` is covered by `A`. -/
def IsCoveringSystem (A : Finset (ℤ × ℕ)) : Prop :=
  IsValidCongruenceSet A ∧ ∀ x : ℤ, CoveredBy A x

theorem isCoveringSystem_def (A : Finset (ℤ × ℕ)) :
    IsCoveringSystem A ↔ IsValidCongruenceSet A ∧ ∀ x : ℤ, CoveredBy A x :=
  Iff.rfl

/-- A finite set of congruences `A` is a distinct covering system if it is distinct
(`1 < d_1 < d_2 < ⋯ < d_t`) and covers every integer `x : ℤ`. -/
def IsDistinctCoveringSystem (A : Finset (ℤ × ℕ)) : Prop :=
  IsDistinctCongruenceSet A ∧ ∀ x : ℤ, CoveredBy A x

theorem isDistinctCoveringSystem_def (A : Finset (ℤ × ℕ)) :
    IsDistinctCoveringSystem A ↔ IsDistinctCongruenceSet A ∧ ∀ x : ℤ, CoveredBy A x :=
  Iff.rfl

theorem IsDistinctCoveringSystem.isCoveringSystem {A : Finset (ℤ × ℕ)}
    (hA : IsDistinctCoveringSystem A) : IsCoveringSystem A :=
  ⟨hA.1.isValid, hA.2⟩

/-- A finite congruence set `A` is coprime disjoint (CD) if every congruence has positive modulus
and whenever two distinct congruences `c₁ ≠ c₂` in `A` overlap, `Nat.Coprime c₁.2 c₂.2`. -/
def IsCoprimeDisjoint (A : Finset (ℤ × ℕ)) : Prop :=
  IsValidCongruenceSet A ∧
    ∀ c₁ ∈ A, ∀ c₂ ∈ A, c₁ ≠ c₂ → Overlaps c₁ c₂ → Nat.Coprime c₁.2 c₂.2

theorem isCoprimeDisjoint_def (A : Finset (ℤ × ℕ)) :
    IsCoprimeDisjoint A ↔
      IsValidCongruenceSet A ∧
        ∀ c₁ ∈ A, ∀ c₂ ∈ A, c₁ ≠ c₂ → Overlaps c₁ c₂ → Nat.Coprime c₁.2 c₂.2 :=
  Iff.rfl

/-- The congruence set `{a_d mod d : d ∣ n, d > 1}` formed by assigning residues `a d : ℤ` to the
divisors of `n` greater than `1`. -/
def divisorCongruenceSet (n : ℕ) (a : ℕ → ℤ) : Finset (ℤ × ℕ) :=
  (n.divisors.filter (1 < ·)).image (fun d => (a d, d))

theorem divisorCongruenceSet_def (n : ℕ) (a : ℕ → ℤ) :
    divisorCongruenceSet n a = (n.divisors.filter (1 < ·)).image (fun d => (a d, d)) :=
  rfl

@[simp]
theorem mem_divisorCongruenceSet {n : ℕ} {a : ℕ → ℤ} {c : ℤ × ℕ} :
    c ∈ divisorCongruenceSet n a ↔ c.2 ∈ n.divisors ∧ 1 < c.2 ∧ c.1 = a c.2 := by
  simp only [divisorCongruenceSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, hd1⟩, rfl⟩
    exact ⟨hd, hd1, rfl⟩
  · rintro ⟨hd, hd1, hca⟩
    refine ⟨c.2, ⟨hd, hd1⟩, ?_⟩
    ext <;> simp [hca]

theorem isDistinctCongruenceSet_divisorCongruenceSet (n : ℕ) (a : ℕ → ℤ) :
    IsDistinctCongruenceSet (divisorCongruenceSet n a) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    exact (mem_divisorCongruenceSet.mp hc).2.1
  · intro c₁ hc₁ c₂ hc₂ hsnd
    have h1 := (mem_divisorCongruenceSet.mp hc₁).2.2
    have h2 := (mem_divisorCongruenceSet.mp hc₂).2.2
    ext
    · rw [h1, h2, hsnd]
    · exact hsnd

/-- A natural number `n` is non-intersecting if there exist integers `{a_d : d ∣ n, d > 1}` such
that `{a_d mod d : d ∣ n, d > 1}` is a coprime-disjoint congruence set. -/
def IsNonIntersecting (n : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, IsCoprimeDisjoint (divisorCongruenceSet n a)

theorem isNonIntersecting_def (n : ℕ) :
    IsNonIntersecting n ↔ ∃ a : ℕ → ℤ, IsCoprimeDisjoint (divisorCongruenceSet n a) :=
  Iff.rfl

/-- A natural number `n` is CD covering if there exist integers `{a_d : d ∣ n, d > 1}` such that
`{a_d mod d : d ∣ n, d > 1}` is a coprime-disjoint distinct covering system. -/
def IsCDCovering (n : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, IsDistinctCoveringSystem (divisorCongruenceSet n a) ∧
    IsCoprimeDisjoint (divisorCongruenceSet n a)

theorem isCDCovering_def (n : ℕ) :
    IsCDCovering n ↔
      ∃ a : ℕ → ℤ, IsDistinctCoveringSystem (divisorCongruenceSet n a) ∧
        IsCoprimeDisjoint (divisorCongruenceSet n a) :=
  Iff.rfl

theorem IsCDCovering.isNonIntersecting {n : ℕ} (hn : IsCDCovering n) : IsNonIntersecting n :=
  let ⟨a, _, hcd⟩ := hn
  ⟨a, hcd⟩

theorem one_lt_of_isCDCovering {n : ℕ} (hn : IsCDCovering n) : 1 < n := by
  obtain ⟨a, hcov, _⟩ := hn
  obtain ⟨c, hc, _⟩ := hcov.2 0
  obtain ⟨hd, hd1, _⟩ := mem_divisorCongruenceSet.mp hc
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  exact lt_of_lt_of_le hd1 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd))

/-- Two congruences `(a₁, d₁)` and `(a₂, d₂)` with positive moduli overlap if and only if
`a₁ ≡ a₂ [ZMOD Nat.gcd d₁ d₂]`. -/
theorem overlaps_iff_modEq_gcd {c₁ c₂ : ℤ × ℕ} (h₁ : 0 < c₁.2) (h₂ : 0 < c₂.2) :
    Overlaps c₁ c₂ ↔ c₁.1 ≡ c₂.1 [ZMOD (Nat.gcd c₁.2 c₂.2 : ℤ)] := by
  constructor
  · rintro ⟨x, ⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
    have hg₁ : ((Nat.gcd c₁.2 c₂.2 : ℕ) : ℤ) ∣ (c₁.2 : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left c₁.2 c₂.2)
    have hg₂ : ((Nat.gcd c₁.2 c₂.2 : ℕ) : ℤ) ∣ (c₂.2 : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right c₁.2 c₂.2)
    exact (hx₁.symm.of_dvd hg₁).trans (hx₂.of_dvd hg₂)
  · intro hmod
    have h1pos : (0 : ℤ) < (c₁.2 : ℤ) := Int.ofNat_lt.mpr h₁
    have h2pos : (0 : ℤ) < (c₂.2 : ℤ) := Int.ofNat_lt.mpr h₂
    let r₁ : ℕ := (c₁.1 % (c₁.2 : ℤ)).toNat
    let r₂ : ℕ := (c₂.1 % (c₂.2 : ℤ)).toNat
    have hr₁ : (r₁ : ℤ) ≡ c₁.1 [ZMOD (c₁.2 : ℤ)] := by
      dsimp [r₁]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h1pos.ne')]
      simp [Int.ModEq]
    have hr₂ : (r₂ : ℤ) ≡ c₂.1 [ZMOD (c₂.2 : ℤ)] := by
      dsimp [r₂]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h2pos.ne')]
      simp [Int.ModEq]
    have hg₁ : ((Nat.gcd c₁.2 c₂.2 : ℕ) : ℤ) ∣ (c₁.2 : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left c₁.2 c₂.2)
    have hg₂ : ((Nat.gcd c₁.2 c₂.2 : ℕ) : ℤ) ∣ (c₂.2 : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right c₁.2 c₂.2)
    have hmod_r : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (Nat.gcd c₁.2 c₂.2 : ℤ)] :=
      ((hr₁.of_dvd hg₁).trans hmod).trans (hr₂.of_dvd hg₂).symm
    obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder' (Int.natCast_modEq_iff.mp hmod_r)
    exact ⟨(k : ℤ), ⟨h₁, (Int.natCast_modEq_iff.mpr hk₁).trans hr₁⟩,
      ⟨h₂, (Int.natCast_modEq_iff.mpr hk₂).trans hr₂⟩⟩

/-- Two congruences with coprime positive moduli always overlap (Chinese Remainder Theorem). -/
theorem overlaps_of_coprime {c₁ c₂ : ℤ × ℕ} (h₁ : 0 < c₁.2) (h₂ : 0 < c₂.2)
    (hcop : Nat.Coprime c₁.2 c₂.2) : Overlaps c₁ c₂ := by
  rw [overlaps_iff_modEq_gcd h₁ h₂, hcop]
  simp [Int.ModEq]

/-- If `lcm` of all moduli in `A` divides `l` (`0 < l`) and at least one integer `x ≡ a [ZMOD l]`
is covered by `A`, then the entire residue class `a mod l` is covered by `A`. -/
theorem coveredResidueClass_of_lcm_dvd {A : Finset (ℤ × ℕ)} {a x : ℤ} {l : ℕ}
    (hl : 0 < l) (hlcm : Finset.lcm A Prod.snd ∣ l) (hx : x ≡ a [ZMOD (l : ℤ)])
    (hcov : CoveredBy A x) : CoversResidueClass A a l := by
  refine ⟨hl, fun y hy => ?_⟩
  obtain ⟨c, hcA, hcpos, hcx⟩ := hcov
  have hcdvd : c.2 ∣ l := dvd_trans (Finset.dvd_lcm hcA) hlcm
  have hcdvdZ : (c.2 : ℤ) ∣ (l : ℤ) := Int.ofNat_dvd.mpr hcdvd
  exact ⟨c, hcA, hcpos, ((hy.trans hx.symm).of_dvd hcdvdZ).trans hcx⟩

end Papers.arxiv_2501_15170
