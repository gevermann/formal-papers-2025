module

/- Source paper attribution (adapted work):
   Adapted from: Boris Alexeev and Dustin G. Mixon, "Forbidden Sidon subsets of perfect
   difference sets, featuring a human-assisted proof", arXiv:2510.19804 (v2, 2026-01-16),
   https://arxiv.org/abs/2510.19804. Copyright (c) 2025-2026 Boris Alexeev and Dustin G. Mixon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Additive.GreedySidon
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet

/-!
# Core Definitions for Sidon Subsets and Perfect Difference Sets (`arXiv:2510.19804v2`)

Foundational definitions and basic API for Sections 1 and 6 of Boris Alexeev and Dustin G. Mixon,
*Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*
(`arXiv:2510.19804v2`), strictly inside `namespace Papers.«arxiv-2510.19804»`.

## Main declarations

* `Papers.«arxiv-2510.19804».isAddSidon_iff_injOn_sub_offDiag`: off-diagonal difference
  characterization of `Set.IsAddSidon` (`\label{def:sidon}`, `\label{obs:plusminus}`).
* `Papers.«arxiv-2510.19804».IsAddPerfectDifferenceSet`: additive perfect difference sets in
  abelian groups, with `_def`/`_iff` unfolding, `isAddSidon`, and `existsUnique_sub_eq`.
* `Papers.«arxiv-2510.19804».IsPerfectDifferenceSetMod`: integer sets representing a perfect
  difference set modulo `v : ℕ`, with `_def`/`_iff` unfolding, `injOn_intCast`, `isAddSidon`,
  and finiteness `finite` for `0 < v`.
* `Papers.«arxiv-2510.19804».ErdosProblem707`, `Papers.«arxiv-2510.19804».NatErdosProblem707`,
  `Papers.«arxiv-2510.19804».ErdosProblem707Prime`: integer, natural-number, and prime-modulus
  formulations of Erdős Problem 707 (`\label{conjecture:707}`, `\label{section:lean}`).
* `Papers.«arxiv-2510.19804».ErdosProblem329`: Erdős Problem 329 (`\label{conjecture:329}`).
-/

namespace Papers.arxiv_2510_19804

public section

open scoped Finset Pointwise

/-! ### Off-Diagonal Difference Characterization of Sidon Sets -/

/-- A subset `A` of an additive commutative group is an additive Sidon set if and only if
subtraction `(a, b) ↦ a - b` is injective on `A.offDiag`. -/
theorem isAddSidon_iff_injOn_sub_offDiag {G : Type*} [AddCommGroup G] {A : Set G} :
    A.IsAddSidon ↔ A.offDiag.InjOn (fun p ↦ p.1 - p.2) := by
  rw [Set.isAddSidon_iff_sub_eq_sub]
  refine ⟨fun h ⟨a, b⟩ hab ⟨c, d⟩ hcd hsub ↦ ?_, fun h a ha b hb c hc d hd hab hsub ↦ ?_⟩
  · rw [Set.mem_offDiag] at hab hcd
    obtain ⟨rfl, rfl⟩ := h hab.1 hab.2.1 hcd.1 hcd.2.1 hab.2.2 hsub; rfl
  · by_cases hcd : c = d
    · subst hcd; rw [sub_self] at hsub; exact (hab (sub_eq_zero.mp hsub)).elim
    · exact Prod.mk.inj
        (h (Set.mem_offDiag.mpr ⟨ha, hb, hab⟩) (Set.mem_offDiag.mpr ⟨hc, hd, hcd⟩) hsub)

/-- Embedding `A : Set ℕ` into `ℤ` via `Nat.cast` preserves and reflects `Set.IsAddSidon`. -/
theorem isAddSidon_image_natCast {A : Set ℕ} :
    Set.IsAddSidon ((Nat.cast : ℕ → ℤ) '' A) ↔ Set.IsAddSidon A := by
  rw [Set.isAddSidon_iff, Set.isAddSidon_iff]
  refine ⟨fun h a ha b hb c hc d hd habcd ↦ ?_, fun h ↦ ?_⟩
  · have hcast : (a : ℤ) + b = c + d := by exact_mod_cast habcd
    rcases h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ hcast with
      ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨Nat.cast_injective hac, Nat.cast_injective hbd⟩
    · exact Or.inr ⟨Nat.cast_injective had, Nat.cast_injective hbc⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ habcd
    rcases h ha hb hc hd (by exact_mod_cast habcd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-! ### Perfect Difference Sets in Abelian Groups and Modulo `v` -/

/-- A subset `B` of an additive commutative group `G` is an *additive perfect difference set* if
subtraction `(b₁, b₂) ↦ b₁ - b₂` maps `B.offDiag` bijectively onto `{d : G | d ≠ 0}`, so that
every nonzero element of `G` is uniquely represented as a difference of distinct elements of `B`. -/
@[expose]
def IsAddPerfectDifferenceSet {G : Type*} [AddCommGroup G] (B : Set G) : Prop :=
  B.offDiag.BijOn (fun p ↦ p.1 - p.2) {d : G | d ≠ 0}

/-- Definitional equality unfolding `IsAddPerfectDifferenceSet`. -/
theorem isAddPerfectDifferenceSet_def {G : Type*} [AddCommGroup G] (B : Set G) :
    IsAddPerfectDifferenceSet B = B.offDiag.BijOn (fun p ↦ p.1 - p.2) {d : G | d ≠ 0} := rfl

/-- Logical characterization unfolding `IsAddPerfectDifferenceSet`. -/
@[simp, grind =]
theorem isAddPerfectDifferenceSet_iff {G : Type*} [AddCommGroup G] {B : Set G} :
    IsAddPerfectDifferenceSet B ↔ B.offDiag.BijOn (fun p ↦ p.1 - p.2) {d : G | d ≠ 0} := Iff.rfl

/-- Every additive perfect difference set in an additive commutative group is an additive Sidon
set. -/
theorem IsAddPerfectDifferenceSet.isAddSidon {G : Type*} [AddCommGroup G] {B : Set G}
    (hB : IsAddPerfectDifferenceSet B) : B.IsAddSidon :=
  isAddSidon_iff_injOn_sub_offDiag.mpr hB.injOn

/-- In an additive perfect difference set `B`, every nonzero element `d` of the ambient group is
represented uniquely as `b₁ - b₂` with `(b₁, b₂) ∈ B.offDiag`. -/
theorem IsAddPerfectDifferenceSet.existsUnique_sub_eq {G : Type*} [AddCommGroup G] {B : Set G}
    (hB : IsAddPerfectDifferenceSet B) {d : G} (hd : d ≠ 0) :
    ∃! p : G × G, p ∈ B.offDiag ∧ p.1 - p.2 = d := by
  obtain ⟨p, hp, hpd⟩ := hB.surjOn hd
  exact ⟨p, ⟨hp, hpd⟩, fun q ⟨hq, hqd⟩ ↦ hB.injOn hq hp (hqd.trans hpd.symm)⟩

/-- A set of integers `B : Set ℤ` represents a *perfect difference set modulo `v`* if the modular
difference map `(a, b) ↦ (a - b : ZMod v)` maps `B.offDiag` bijectively onto
`{x : ZMod v | x ≠ 0}`. -/
@[expose]
def IsPerfectDifferenceSetMod (B : Set ℤ) (v : ℕ) : Prop :=
  B.offDiag.BijOn (fun p : ℤ × ℤ ↦ (p.1 - p.2 : ZMod v)) {x : ZMod v | x ≠ 0}

/-- Definitional equality unfolding `IsPerfectDifferenceSetMod`. -/
theorem isPerfectDifferenceSetMod_def (B : Set ℤ) (v : ℕ) :
    IsPerfectDifferenceSetMod B v =
      B.offDiag.BijOn (fun p : ℤ × ℤ ↦ (p.1 - p.2 : ZMod v)) {x : ZMod v | x ≠ 0} := rfl

/-- Logical characterization unfolding `IsPerfectDifferenceSetMod`. -/
@[simp, grind =]
theorem isPerfectDifferenceSetMod_iff {B : Set ℤ} {v : ℕ} :
    IsPerfectDifferenceSetMod B v ↔
      B.offDiag.BijOn (fun p : ℤ × ℤ ↦ (p.1 - p.2 : ZMod v)) {x : ZMod v | x ≠ 0} := Iff.rfl

/-- If `B : Set ℤ` represents a perfect difference set modulo `v`, then `Int.cast : ℤ → ZMod v`
is injective on `B` (distinct elements of `B` lie in distinct residue classes modulo `v`). -/
theorem IsPerfectDifferenceSetMod.injOn_intCast {B : Set ℤ} {v : ℕ}
    (hB : IsPerfectDifferenceSetMod B v) : B.InjOn (Int.cast : ℤ → ZMod v) :=
  fun a ha b hb hab ↦ by_contra fun hne ↦
    hB.mapsTo (x := (a, b)) ⟨ha, hb, hne⟩ (sub_eq_zero.mpr hab)

/-- Every integer set `B : Set ℤ` representing a perfect difference set modulo `v` (for any `v : ℕ`,
including `v = 0`) is an additive Sidon set in `ℤ`. -/
theorem IsPerfectDifferenceSetMod.isAddSidon {B : Set ℤ} {v : ℕ}
    (hB : IsPerfectDifferenceSetMod B v) : Set.IsAddSidon B := by
  rw [isAddSidon_iff_injOn_sub_offDiag]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hsub
  exact hB.injOn h₁ h₂ (by simpa only [Int.cast_sub] using congrArg (Int.cast : ℤ → ZMod v) hsub)

/-- For any positive modulus `0 < v`, every perfect difference set `B : Set ℤ` modulo `v` is
finite. -/
theorem IsPerfectDifferenceSetMod.finite {B : Set ℤ} {v : ℕ} (hv : 0 < v)
    (hB : IsPerfectDifferenceSetMod B v) : B.Finite := by
  have : NeZero v := ⟨hv.ne'⟩
  exact Set.Finite.of_injOn (Set.mapsTo_image _ _) hB.injOn_intCast
    (Set.toFinite ((Int.cast : ℤ → ZMod v) '' B))

/-! ### Erdős Problems 707 and 329 -/

/-- Integer formulation of **Erdős Problem 707**: every finite additive Sidon subset of `ℤ` extends
to a perfect difference set modulo some `0 < v`. -/
@[expose]
def ErdosProblem707 : Prop :=
  ∀ A : Set ℤ, A.Finite → Set.IsAddSidon A →
    ∃ (B : Set ℤ) (v : ℕ), 0 < v ∧ A ⊆ B ∧ IsPerfectDifferenceSetMod B v

/-- Definitional equality unfolding `ErdosProblem707`. -/
theorem erdosProblem707_def :
    ErdosProblem707 =
      (∀ A : Set ℤ, A.Finite → Set.IsAddSidon A →
        ∃ (B : Set ℤ) (v : ℕ), 0 < v ∧ A ⊆ B ∧ IsPerfectDifferenceSetMod B v) := rfl

/-- Natural-number formulation of **Erdős Problem 707**: every finite additive Sidon subset of `ℕ`
embeds via `Nat.cast` into a perfect difference set modulo some `v ≠ 0`. -/
@[expose]
def NatErdosProblem707 : Prop :=
  ∀ A : Set ℕ, A.Finite → Set.IsAddSidon A →
    ∃ (B : Set ℤ) (v : ℕ), v ≠ 0 ∧ (Nat.cast '' A) ⊆ B ∧ IsPerfectDifferenceSetMod B v

/-- Definitional equality unfolding `NatErdosProblem707`. -/
theorem natErdosProblem707_def :
    NatErdosProblem707 = (∀ A : Set ℕ, A.Finite → Set.IsAddSidon A →
      ∃ (B : Set ℤ) (v : ℕ), v ≠ 0 ∧ (Nat.cast '' A) ⊆ B ∧ IsPerfectDifferenceSetMod B v) := rfl

/-- Prime-modulus formulation of **Erdős Problem 707** (Erdős's 1980 `$1000` problem): every
finite additive Sidon subset of `ℕ` embeds via `Nat.cast` into a perfect difference set modulo
`p ^ 2 + p + 1` for some prime `p`. -/
@[expose]
def ErdosProblem707Prime : Prop :=
  ∀ A : Set ℕ, A.Finite → Set.IsAddSidon A →
    ∃ (B : Set ℤ) (p : ℕ), p.Prime ∧ (Nat.cast '' A) ⊆ B ∧
      IsPerfectDifferenceSetMod B (p ^ 2 + p + 1)

/-- Definitional equality unfolding `ErdosProblem707Prime`. -/
theorem erdosProblem707Prime_def :
    ErdosProblem707Prime = (∀ A : Set ℕ, A.Finite → Set.IsAddSidon A →
      ∃ (B : Set ℤ) (p : ℕ), p.Prime ∧ (Nat.cast '' A) ⊆ B ∧
        IsPerfectDifferenceSetMod B (p ^ 2 + p + 1)) := rfl

/-- **Erdős Problem 329**: there exists an additive Sidon subset `A : Set ℕ` whose counting
function on `{1, ..., n}` achieves upper asymptotic density `1` relative to `√n`. -/
@[expose]
def ErdosProblem329 : Prop :=
  ∃ A : Set ℕ, Set.IsAddSidon A ∧
    Filter.limsup (fun n : ℕ ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ) / Real.sqrt n) Filter.atTop = 1

/-- Definitional equality unfolding `ErdosProblem329`. -/
theorem erdosProblem329_def : ErdosProblem329 = (∃ A : Set ℕ, Set.IsAddSidon A ∧
    Filter.limsup (fun n : ℕ ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ) / Real.sqrt n) Filter.atTop = 1) := rfl

end

end Papers.arxiv_2510_19804
