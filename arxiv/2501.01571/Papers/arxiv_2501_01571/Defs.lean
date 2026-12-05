module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cindy Li, David Offner, Iris Ye, "Minimum
   packing density for sets of four integers", arXiv:2501.01571v1,
   https://arxiv.org/abs/2501.01571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Core Definitions for Integer Packing Density (`arXiv:2501.01571v1`)

This module introduces the basic definitions and APIs for integer packing sets, nonnegative
difference sets, symmetric interval densities, packing density, interval densities, forward
periodicity, and integer diameter on `Set ℤ`.

## Main declarations

- `diffSet`: nonnegative difference set $\{s - t : s, t \in S,\, t \le s\}$.
- `IsPacking`: $S$-packing sets $A \subseteq \mathbb{Z}$ with pairwise disjoint translates
  $S + \{a\}$.
- `IsCovering`: $S$-covering sets $A \subseteq \mathbb{Z}$ satisfying $S + A = \mathbb{Z}$.
- `symmIntervalRatio`, `upperDensity`, `lowerDensity`, `HasDensity`: symmetric interval
  counting ratios on $[-n, n]$ and associated upper, lower, and asymptotic densities.
- `packingDensity`, `coveringDensity`: supremum of $\overline{d}(A)$ over $S$-packing sets and
  infimum of $\underline{d}(A)$ over $S$-covering sets.
- `intervalDensity`, `IsForwardPeriodic`, `intDiam`: density on $[a, b - 1]$, $a$-forward
  periodicity, and integer diameter $\sup \{s - t : s, t \in S\}$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): $S$-packing (`L97`),
  $\overline{d}(A)$, $\underline{d}(A)$, $d(A)$ (`L100-104`), $d_p(S)$ (`L110`), $S$-covering and
  $d_c(S)$ (`L114`), $\mathrm{diff}(S)$ (`L125`).
- `main.tex`, Section 3 (A lower bound on packing density): $d(A, a, b)$ (`L209`),
  $a$-forward periodicity (`L211`), $\mathrm{diam}(S)$ (`L215`).
-/

public section

namespace Papers.arxiv_2501_01571

open Filter Set
open scoped Pointwise Topology

/-! ### Nonnegative difference set `diffSet` -/

section DiffSet

/-- The nonnegative difference set $\mathrm{diff}(S) := \{s - t : s, t \in S,\, t \le s\}$ of a
subset $S \subseteq \mathbb{Z}$. -/
def diffSet (S : Set ℤ) : Set ℤ :=
  {d : ℤ | ∃ s ∈ S, ∃ t ∈ S, t ≤ s ∧ s - t = d}

/-- Definitional unfolding of `diffSet`. -/
theorem diffSet_def (S : Set ℤ) :
    diffSet S = {d : ℤ | ∃ s ∈ S, ∃ t ∈ S, t ≤ s ∧ s - t = d} := by
  rfl

/-- Membership characterization for `diffSet`. -/
@[simp, grind =]
theorem mem_diffSet {S : Set ℤ} {d : ℤ} :
    d ∈ diffSet S ↔ ∃ s ∈ S, ∃ t ∈ S, t ≤ s ∧ s - t = d := by
  rfl

/-- Every element of `diffSet S` is nonnegative. -/
theorem nonneg_of_mem_diffSet {S : Set ℤ} {d : ℤ} (hd : d ∈ diffSet S) : 0 ≤ d := by
  obtain ⟨s, _, t, _, hts, rfl⟩ := mem_diffSet.mp hd
  omega

/-- If $s, t \in S$ with $t \le s$, then $s - t \in \mathrm{diff}(S)$. -/
theorem sub_mem_diffSet {S : Set ℤ} {s t : ℤ} (hs : s ∈ S) (ht : t ∈ S) (hts : t ≤ s) :
    s - t ∈ diffSet S :=
  ⟨s, hs, t, ht, hts, rfl⟩

/-- If $S$ is nonempty, then $0 \in \mathrm{diff}(S)$. -/
theorem zero_mem_diffSet {S : Set ℤ} (hS : S.Nonempty) : (0 : ℤ) ∈ diffSet S := by
  obtain ⟨s, hs⟩ := hS
  exact ⟨s, hs, s, hs, le_rfl, sub_self s⟩

/-- `diffSet ∅ = ∅`. -/
@[simp]
theorem diffSet_empty : diffSet (∅ : Set ℤ) = ∅ := by
  ext d; simp

/-- `diffSet {a} = {0}` for every integer $a$. -/
@[simp]
theorem diffSet_singleton (a : ℤ) : diffSet ({a} : Set ℤ) = {0} := by
  ext d
  simp only [mem_diffSet, mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl, t, rfl, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨a, rfl, a, rfl, le_rfl, sub_self a⟩

/-- Monotonicity of `diffSet` under set inclusion. -/
theorem diffSet_mono {S T : Set ℤ} (hST : S ⊆ T) : diffSet S ⊆ diffSet T := by
  rintro d ⟨s, hs, t, ht, hts, rfl⟩
  exact ⟨s, hST hs, t, hST ht, hts, rfl⟩

/-- If $S \subseteq \mathbb{Z}$ is finite, then $\mathrm{diff}(S)$ is finite. -/
theorem finite_diffSet {S : Set ℤ} (hS : S.Finite) : (diffSet S).Finite := by
  refine (hS.image2 (· - ·) hS).subset ?_
  rintro d ⟨s, hs, t, ht, _, rfl⟩
  exact ⟨s, hs, t, ht, rfl⟩

/-- `diffSet S` is nonempty if and only if $S$ is nonempty. -/
theorem nonempty_diffSet_iff {S : Set ℤ} : (diffSet S).Nonempty ↔ S.Nonempty := by
  refine ⟨?_, fun hS ↦ ⟨0, zero_mem_diffSet hS⟩⟩
  rintro ⟨_, s, hs, _⟩
  exact ⟨s, hs⟩

/-- For finite nonempty $S \subseteq \mathbb{Z}$, the cardinality of `diffSet S` is strictly
positive. -/
theorem ncard_diffSet_pos {S : Set ℤ} (hS : S.Finite) (hSne : S.Nonempty) :
    0 < (diffSet S).ncard :=
  Set.ncard_pos (finite_diffSet hS) |>.mpr (nonempty_diffSet_iff.mpr hSne)

end DiffSet

/-! ### Packing sets -/

section IsPacking

/-- A set $A \subseteq \mathbb{Z}$ is *$S$-packing* if for all distinct $a_1, a_2 \in A$, the
translates $S + \{a_1\}$ and $S + \{a_2\}$ are disjoint. -/
def IsPacking (S A : Set ℤ) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (S + {a₁}) (S + {a₂})

/-- Definitional unfolding of `IsPacking`. -/
theorem isPacking_def (S A : Set ℤ) :
    IsPacking S A = ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (S + {a₁}) (S + {a₂}) := by
  rfl

/-- Logical characterization of `IsPacking`. -/
@[grind =]
theorem isPacking_iff {S A : Set ℤ} :
    IsPacking S A ↔ ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (S + {a₁}) (S + {a₂}) := by
  rfl

/-- Equality of $S + \{t\}$, $\{t\} + S$, and $t +ᵥ S$ for subsets of $\mathbb{Z}$. -/
theorem set_add_singleton_eq_vadd (S : Set ℤ) (t : ℤ) : S + {t} = t +ᵥ S := by
  ext x
  simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨s, hs, y, hy, hsum⟩
    rw [hy] at hsum
    exact ⟨s, hs, by rw [← hsum, add_comm]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, t, rfl, add_comm s t⟩

/-- Commutativity of translation $t + S = S + t$ for subsets of $\mathbb{Z}$. -/
theorem set_add_singleton_comm (S : Set ℤ) (t : ℤ) : {t} + S = S + {t} :=
  add_comm {t} S

/-- The empty set is $S$-packing for every $S \subseteq \mathbb{Z}$. -/
@[simp]
theorem isPacking_empty (S : Set ℤ) : IsPacking S ∅ :=
  fun _ ha ↦ False.elim ha

/-- Every singleton $\{a\}$ is $S$-packing for every $S \subseteq \mathbb{Z}$. -/
@[simp]
theorem isPacking_singleton (S : Set ℤ) (a : ℤ) : IsPacking S {a} := by
  intro a₁ ha₁ a₂ ha₂ hne
  rw [mem_singleton_iff] at ha₁ ha₂
  exact absurd (ha₁.trans ha₂.symm) hne

/-- Any subset of an $S$-packing set is $S$-packing. -/
theorem IsPacking.mono {S A B : Set ℤ} (hBA : B ⊆ A) (hA : IsPacking S A) : IsPacking S B :=
  fun a₁ ha₁ a₂ ha₂ hne ↦ hA a₁ (hBA ha₁) a₂ (hBA ha₂) hne

/-- Enlarging $S$ preserves the complement: any $T$-packing set is $S$-packing for $S \subseteq T$.
-/
theorem IsPacking.anti_left {S T A : Set ℤ} (hST : S ⊆ T) (hA : IsPacking T A) : IsPacking S A :=
  fun a₁ ha₁ a₂ ha₂ hne ↦
    (hA a₁ ha₁ a₂ ha₂ hne).mono (Set.add_subset_add_right hST) (Set.add_subset_add_right hST)

/-- Disjointness of translates for distinct elements of an $S$-packing set. -/
theorem IsPacking.disjoint {S A : Set ℤ} (hA : IsPacking S A) {a₁ a₂ : ℤ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) : Disjoint (S + {a₁}) (S + {a₂}) :=
  hA a₁ ha₁ a₂ ha₂ hne

/-- Every subset $A \subseteq \mathbb{Z}$ is $\{0\}$-packing. -/
theorem isPacking_singleton_zero (A : Set ℤ) : IsPacking {0} A := by
  intro a₁ _ a₂ _ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_add, Set.mem_singleton_iff] at hx₁ hx₂
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hx₁
  obtain ⟨_, rfl, _, rfl, heq⟩ := hx₂
  exact hne (by omega)

end IsPacking

/-! ### Symmetric interval ratios and upper/lower densities -/

section Density

/-- The symmetric interval ratio $|A \cap [-n, n]| / (2n + 1)$ for $A \subseteq \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
noncomputable def symmIntervalRatio (A : Set ℤ) (n : ℕ) : ℝ :=
  ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) / (2 * (n : ℝ) + 1)

/-- Definitional unfolding of `symmIntervalRatio`. -/
theorem symmIntervalRatio_def (A : Set ℤ) (n : ℕ) :
    symmIntervalRatio A n =
      ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) / (2 * (n : ℝ) + 1) := by
  rfl

/-- Every symmetric interval ratio is nonnegative. -/
theorem symmIntervalRatio_nonneg (A : Set ℤ) (n : ℕ) : 0 ≤ symmIntervalRatio A n := by
  rw [symmIntervalRatio_def]
  positivity

/-- The cardinality of $A \cap [-n, n]$ is at most $2n + 1$. -/
theorem ncard_inter_symm_Icc_le (A : Set ℤ) (n : ℕ) :
    (A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard ≤ 2 * n + 1 := by
  have hfin : (Set.Icc (-(n : ℤ)) (n : ℤ)).Finite := Set.finite_Icc _ _
  calc (A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard
      ≤ (Set.Icc (-(n : ℤ)) (n : ℤ)).ncard := Set.ncard_le_ncard Set.inter_subset_right hfin
    _ = ((Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) : Set ℤ).ncard := by
      congr 1; ext x; simp
    _ = (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Set.ncard_coe_finset _
    _ = 2 * n + 1 := by
      rw [Int.card_Icc]
      omega

/-- Every symmetric interval ratio is at most $1$. -/
theorem symmIntervalRatio_le_one (A : Set ℤ) (n : ℕ) : symmIntervalRatio A n ≤ 1 := by
  rw [symmIntervalRatio_def]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [div_le_one hpos]
  exact_mod_cast ncard_inter_symm_Icc_le A n

/-- Monotonicity of `symmIntervalRatio` under set inclusion. -/
theorem symmIntervalRatio_mono {A B : Set ℤ} (hAB : A ⊆ B) (n : ℕ) :
    symmIntervalRatio A n ≤ symmIntervalRatio B n := by
  rw [symmIntervalRatio_def, symmIntervalRatio_def]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hpos.le
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Icc (-(n : ℤ)) (n : ℤ)) hAB)
    ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset Set.inter_subset_right)

/-- `symmIntervalRatio ∅ n = 0` for all $n$. -/
@[simp]
theorem symmIntervalRatio_empty (n : ℕ) : symmIntervalRatio ∅ n = 0 := by
  simp [symmIntervalRatio_def]

/-- `symmIntervalRatio Set.univ n = 1` for all $n$. -/
@[simp]
theorem symmIntervalRatio_univ (n : ℕ) : symmIntervalRatio Set.univ n = 1 := by
  rw [symmIntervalRatio_def, Set.univ_inter]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hcard : (Set.Icc (-(n : ℤ)) (n : ℤ)).ncard = 2 * n + 1 := by
    have hcoe : ((Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) : Set ℤ) =
        Set.Icc (-(n : ℤ)) (n : ℤ) := by ext x; simp
    rw [← hcoe, Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [hcard]
  push_cast
  exact div_self hpos.ne'

/-- Explicit upper-boundedness guard for `Filter.limsup` of `symmIntervalRatio A`. -/
theorem isBoundedUnder_le_symmIntervalRatio (A : Set ℤ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (symmIntervalRatio A) :=
  Filter.isBoundedUnder_of ⟨1, symmIntervalRatio_le_one A⟩

/-- Explicit coboundedness guard for `Filter.limsup` of `symmIntervalRatio A`. -/
theorem isCoboundedUnder_le_symmIntervalRatio (A : Set ℤ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (symmIntervalRatio A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (symmIntervalRatio_nonneg A)

/-- Explicit lower-boundedness guard for `Filter.liminf` of `symmIntervalRatio A`. -/
theorem isBoundedUnder_ge_symmIntervalRatio (A : Set ℤ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (symmIntervalRatio A) :=
  Filter.isBoundedUnder_of ⟨0, symmIntervalRatio_nonneg A⟩

/-- Explicit coboundedness guard for `Filter.liminf` of `symmIntervalRatio A`. -/
theorem isCoboundedUnder_ge_symmIntervalRatio (A : Set ℤ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (symmIntervalRatio A) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (symmIntervalRatio_le_one A)

/-- The upper density $\overline{d}(A) := \limsup_{n \to \infty} |A \cap [-n, n]| / (2n + 1)$ of
$A \subseteq \mathbb{Z}$. -/
noncomputable def upperDensity (A : Set ℤ) : ℝ :=
  Filter.limsup (symmIntervalRatio A) Filter.atTop

/-- Definitional unfolding of `upperDensity`. -/
theorem upperDensity_def (A : Set ℤ) :
    upperDensity A = Filter.limsup (symmIntervalRatio A) Filter.atTop := by
  rfl

/-- The lower density $\underline{d}(A) := \liminf_{n \to \infty} |A \cap [-n, n]| / (2n + 1)$ of
$A \subseteq \mathbb{Z}$. -/
noncomputable def lowerDensity (A : Set ℤ) : ℝ :=
  Filter.liminf (symmIntervalRatio A) Filter.atTop

/-- Definitional unfolding of `lowerDensity`. -/
theorem lowerDensity_def (A : Set ℤ) :
    lowerDensity A = Filter.liminf (symmIntervalRatio A) Filter.atTop := by
  rfl

/-- A subset $A \subseteq \mathbb{Z}$ has density $\delta$ if $\overline{d}(A) = \delta$ and
$\underline{d}(A) = \delta$. -/
def HasDensity (A : Set ℤ) (δ : ℝ) : Prop :=
  upperDensity A = δ ∧ lowerDensity A = δ

/-- Definitional unfolding of `HasDensity`. -/
theorem hasDensity_def (A : Set ℤ) (δ : ℝ) :
    HasDensity A δ = (upperDensity A = δ ∧ lowerDensity A = δ) := by
  rfl

/-- Characterization of `HasDensity`. -/
@[simp, grind =]
theorem hasDensity_iff {A : Set ℤ} {δ : ℝ} :
    HasDensity A δ ↔ upperDensity A = δ ∧ lowerDensity A = δ := by
  rfl

/-- Lower density is nonnegative. -/
theorem lowerDensity_nonneg (A : Set ℤ) : 0 ≤ lowerDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_symmIntervalRatio A)
    (Eventually.of_forall (symmIntervalRatio_nonneg A))

/-- Lower density is at most $1$. -/
theorem lowerDensity_le_one (A : Set ℤ) : lowerDensity A ≤ 1 :=
  Filter.liminf_le_of_frequently_le (Frequently.of_forall (symmIntervalRatio_le_one A))
    (isBoundedUnder_ge_symmIntervalRatio A)

/-- Upper density is at least lower density: $\underline{d}(A) \le \overline{d}(A)$. -/
theorem lowerDensity_le_upperDensity (A : Set ℤ) : lowerDensity A ≤ upperDensity A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_symmIntervalRatio A)
    (isBoundedUnder_ge_symmIntervalRatio A)

/-- Upper density is nonnegative. -/
theorem upperDensity_nonneg (A : Set ℤ) : 0 ≤ upperDensity A :=
  (lowerDensity_nonneg A).trans (lowerDensity_le_upperDensity A)

/-- Upper density is at most $1$. -/
theorem upperDensity_le_one (A : Set ℤ) : upperDensity A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_symmIntervalRatio A)
    (Eventually.of_forall (symmIntervalRatio_le_one A))

/-- Monotonicity of `upperDensity` under set inclusion. -/
theorem upperDensity_mono {A B : Set ℤ} (hAB : A ⊆ B) : upperDensity A ≤ upperDensity B :=
  Filter.limsup_le_limsup (Eventually.of_forall (symmIntervalRatio_mono hAB))
    (isCoboundedUnder_le_symmIntervalRatio A) (isBoundedUnder_le_symmIntervalRatio B)

/-- Monotonicity of `lowerDensity` under set inclusion. -/
theorem lowerDensity_mono {A B : Set ℤ} (hAB : A ⊆ B) : lowerDensity A ≤ lowerDensity B :=
  Filter.liminf_le_liminf (Eventually.of_forall (symmIntervalRatio_mono hAB))
    (isBoundedUnder_ge_symmIntervalRatio A) (isCoboundedUnder_ge_symmIntervalRatio B)

/-- Eventual upper bound criterion for `upperDensity`. -/
theorem upperDensity_le_of_eventually_le {A : Set ℤ} {u : ℕ → ℝ} {c : ℝ}
    (hle : ∀ᶠ n in Filter.atTop, symmIntervalRatio A n ≤ u n)
    (hu : Filter.limsup u Filter.atTop ≤ c)
    (hub : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    upperDensity A ≤ c :=
  (Filter.limsup_le_limsup hle (isCoboundedUnder_le_symmIntervalRatio A) hub).trans hu

/-- Constant eventual upper bound criterion for `upperDensity`. -/
theorem upperDensity_le_of_eventually_le_const {A : Set ℤ} {c : ℝ}
    (hle : ∀ᶠ n in Filter.atTop, symmIntervalRatio A n ≤ c) :
    upperDensity A ≤ c :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_symmIntervalRatio A) hle

/-- Constant eventual lower bound criterion for `lowerDensity`. -/
theorem le_lowerDensity_of_eventually_le_const {A : Set ℤ} {c : ℝ}
    (hle : ∀ᶠ n in Filter.atTop, c ≤ symmIntervalRatio A n) :
    c ≤ lowerDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_symmIntervalRatio A) hle

/-- `HasDensity A δ` holds if and only if `symmIntervalRatio A` converges to `δ`. -/
theorem hasDensity_iff_tendsto {A : Set ℤ} {δ : ℝ} :
    HasDensity A δ ↔ Filter.Tendsto (symmIntervalRatio A) Filter.atTop (nhds δ) := by
  refine ⟨fun ⟨hup, hlo⟩ ↦ ?_, fun ht ↦ ⟨?_, ?_⟩⟩
  · exact tendsto_of_le_liminf_of_limsup_le hlo.ge hup.le
      (isBoundedUnder_le_symmIntervalRatio A) (isBoundedUnder_ge_symmIntervalRatio A)
  · exact ht.limsup_eq
  · exact ht.liminf_eq

/-- If `HasDensity A δ`, then `upperDensity A = δ`. -/
theorem HasDensity.upperDensity_eq {A : Set ℤ} {δ : ℝ} (h : HasDensity A δ) :
    upperDensity A = δ :=
  h.1

/-- If `HasDensity A δ`, then `lowerDensity A = δ`. -/
theorem HasDensity.lowerDensity_eq {A : Set ℤ} {δ : ℝ} (h : HasDensity A δ) :
    lowerDensity A = δ :=
  h.2

/-- If `HasDensity A δ`, then `symmIntervalRatio A` converges to `δ`. -/
theorem HasDensity.tendsto {A : Set ℤ} {δ : ℝ} (h : HasDensity A δ) :
    Filter.Tendsto (symmIntervalRatio A) Filter.atTop (nhds δ) :=
  hasDensity_iff_tendsto.mp h

/-- Uniqueness of density. -/
theorem HasDensity.unique {A : Set ℤ} {δ₁ δ₂ : ℝ} (h₁ : HasDensity A δ₁) (h₂ : HasDensity A δ₂) :
    δ₁ = δ₂ :=
  h₁.1.symm.trans h₂.1

/-- The empty set has density $0$. -/
theorem hasDensity_empty : HasDensity ∅ 0 :=
  hasDensity_iff_tendsto.mpr
    (by
      rw [show symmIntervalRatio ∅ = fun _ ↦ 0 from funext symmIntervalRatio_empty]
      exact tendsto_const_nhds)

@[simp]
theorem upperDensity_empty : upperDensity ∅ = 0 :=
  hasDensity_empty.upperDensity_eq

@[simp]
theorem lowerDensity_empty : lowerDensity ∅ = 0 :=
  hasDensity_empty.lowerDensity_eq

/-- The full set $\mathbb{Z}$ has density $1$. -/
theorem hasDensity_univ : HasDensity Set.univ 1 :=
  hasDensity_iff_tendsto.mpr
    (by
      rw [show symmIntervalRatio Set.univ = fun _ ↦ 1 from funext symmIntervalRatio_univ]
      exact tendsto_const_nhds)

@[simp]
theorem upperDensity_univ : upperDensity Set.univ = 1 :=
  hasDensity_univ.upperDensity_eq

@[simp]
theorem lowerDensity_univ : lowerDensity Set.univ = 1 :=
  hasDensity_univ.lowerDensity_eq

end Density

/-! ### Packing density -/

section PackingDensity

/-- The packing density $d_p(S) := \sup \{\overline{d}(A) : A \text{ is } S\text{-packing}\}$ of
$S \subseteq \mathbb{Z}$. -/
noncomputable def packingDensity (S : Set ℤ) : ℝ :=
  sSup {d : ℝ | ∃ A : Set ℤ, IsPacking S A ∧ upperDensity A = d}

/-- Definitional unfolding of `packingDensity`. -/
theorem packingDensity_def (S : Set ℤ) :
    packingDensity S = sSup {d : ℝ | ∃ A : Set ℤ, IsPacking S A ∧ upperDensity A = d} := by
  rfl

/-- The set of upper densities of $S$-packing sets is always nonempty (containing `0` from `∅`). -/
theorem packingDensity_set_nonempty (S : Set ℤ) :
    {d : ℝ | ∃ A : Set ℤ, IsPacking S A ∧ upperDensity A = d}.Nonempty :=
  ⟨0, ∅, isPacking_empty S, upperDensity_empty⟩

/-- The set of upper densities of $S$-packing sets is bounded above by `1`. -/
theorem packingDensity_set_bddAbove (S : Set ℤ) :
    BddAbove {d : ℝ | ∃ A : Set ℤ, IsPacking S A ∧ upperDensity A = d} := by
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, rfl⟩
  exact upperDensity_le_one A

/-- Every set $S \subseteq \mathbb{Z}$ has nonnegative packing density. -/
theorem packingDensity_nonneg (S : Set ℤ) : 0 ≤ packingDensity S := by
  rw [packingDensity_def]
  exact le_csSup (packingDensity_set_bddAbove S) ⟨∅, isPacking_empty S, upperDensity_empty⟩

/-- Every set $S \subseteq \mathbb{Z}$ has packing density at most $1$. -/
theorem packingDensity_le_one (S : Set ℤ) : packingDensity S ≤ 1 := by
  rw [packingDensity_def]
  exact csSup_le (packingDensity_set_nonempty S) fun d ⟨A, _, hd⟩ ↦ hd ▸ upperDensity_le_one A

/-- Upper density of any $S$-packing set is at most $d_p(S)$. -/
theorem upperDensity_le_packingDensity {S A : Set ℤ} (hA : IsPacking S A) :
    upperDensity A ≤ packingDensity S := by
  rw [packingDensity_def]
  exact le_csSup (packingDensity_set_bddAbove S) ⟨A, hA, rfl⟩

/-- Lower bound criterion for $d_p(S)$ from an $S$-packing set $A$. -/
theorem le_packingDensity_of_isPacking {S A : Set ℤ} {c : ℝ}
    (hA : IsPacking S A) (hc : c ≤ upperDensity A) :
    c ≤ packingDensity S :=
  hc.trans (upperDensity_le_packingDensity hA)

/-- Characterization of upper bounds on $d_p(S)$ in terms of all $S$-packing sets. -/
theorem packingDensity_le_iff {S : Set ℤ} {c : ℝ} :
    packingDensity S ≤ c ↔ ∀ A : Set ℤ, IsPacking S A → upperDensity A ≤ c := by
  refine ⟨fun h A hA ↦ (upperDensity_le_packingDensity hA).trans h, fun h ↦ ?_⟩
  rw [packingDensity_def]
  exact csSup_le (packingDensity_set_nonempty S) fun d ⟨A, hA, hd⟩ ↦ hd ▸ h A hA

/-- Antitonicity of packing density: $S \subseteq T \implies d_p(T) \le d_p(S)$. -/
theorem packingDensity_anti {S T : Set ℤ} (hST : S ⊆ T) :
    packingDensity T ≤ packingDensity S :=
  packingDensity_le_iff.mpr fun _ hA ↦ upperDensity_le_packingDensity (hA.anti_left hST)

/-- `packingDensity {0} = 1`. -/
theorem packingDensity_singleton_zero : packingDensity ({0} : Set ℤ) = 1 :=
  le_antisymm (packingDensity_le_one _)
    (le_packingDensity_of_isPacking (isPacking_singleton_zero Set.univ) upperDensity_univ.ge)

end PackingDensity

/-! ### Covering sets and covering density -/

section CoveringDensity

/-- A set $A \subseteq \mathbb{Z}$ is *$S$-covering* if $S + A = \mathbb{Z}$. -/
def IsCovering (S A : Set ℤ) : Prop :=
  S + A = Set.univ

/-- Definitional unfolding of `IsCovering`. -/
theorem isCovering_def (S A : Set ℤ) :
    IsCovering S A = (S + A = Set.univ) := by
  rfl

/-- Logical characterization of `IsCovering`. -/
@[simp, grind =]
theorem isCovering_iff {S A : Set ℤ} :
    IsCovering S A ↔ S + A = Set.univ := by
  rfl

/-- Any superset of an $S$-covering set is $S$-covering. -/
theorem IsCovering.mono {S A B : Set ℤ} (hAB : A ⊆ B) (hA : IsCovering S A) : IsCovering S B := by
  rw [isCovering_iff] at hA ⊢
  exact Set.eq_univ_of_univ_subset (hA ▸ Set.add_subset_add_left hAB)

/-- Enlarging $S$ preserves the covering property. -/
theorem IsCovering.mono_left {S T A : Set ℤ} (hST : S ⊆ T) (hA : IsCovering S A) :
    IsCovering T A := by
  rw [isCovering_iff] at hA ⊢
  exact Set.eq_univ_of_univ_subset (hA ▸ Set.add_subset_add_right hST)

/-- For nonempty $S \subseteq \mathbb{Z}$, $\mathbb{Z}$ itself is $S$-covering. -/
theorem isCovering_univ {S : Set ℤ} (hSne : S.Nonempty) : IsCovering S Set.univ := by
  rw [isCovering_iff, Set.eq_univ_iff_forall]
  intro z
  obtain ⟨s, hs⟩ := hSne
  exact ⟨s, hs, z - s, trivial, by ring⟩

/-- No set $A \subseteq \mathbb{Z}$ is $\emptyset$-covering. -/
theorem not_isCovering_empty_left (A : Set ℤ) : ¬ IsCovering ∅ A := by
  rw [isCovering_iff]
  intro h
  have hmem : (0 : ℤ) ∈ (∅ : Set ℤ) + A := by
    rw [h]
    trivial
  simp at hmem

/-- The covering density $d_c(S) := \inf \{\underline{d}(A) : A \text{ is } S\text{-covering}\}$
of $S \subseteq \mathbb{Z}$. -/
noncomputable def coveringDensity (S : Set ℤ) : ℝ :=
  sInf {d : ℝ | ∃ A : Set ℤ, IsCovering S A ∧ lowerDensity A = d}

/-- Definitional unfolding of `coveringDensity`. -/
theorem coveringDensity_def (S : Set ℤ) :
    coveringDensity S = sInf {d : ℝ | ∃ A : Set ℤ, IsCovering S A ∧ lowerDensity A = d} := by
  rfl

/-- For nonempty $S \subseteq \mathbb{Z}$, the set of lower densities of $S$-covering sets is
nonempty (containing `1` from `Set.univ`). -/
theorem coveringDensity_set_nonempty {S : Set ℤ} (hSne : S.Nonempty) :
    {d : ℝ | ∃ A : Set ℤ, IsCovering S A ∧ lowerDensity A = d}.Nonempty :=
  ⟨1, Set.univ, isCovering_univ hSne, lowerDensity_univ⟩

/-- The set of lower densities of $S$-covering sets is bounded below by `0`. -/
theorem coveringDensity_set_bddBelow (S : Set ℤ) :
    BddBelow {d : ℝ | ∃ A : Set ℤ, IsCovering S A ∧ lowerDensity A = d} := by
  refine ⟨0, ?_⟩
  rintro d ⟨A, _, rfl⟩
  exact lowerDensity_nonneg A

/-- Every nonempty set $S \subseteq \mathbb{Z}$ has nonnegative covering density. -/
theorem coveringDensity_nonneg {S : Set ℤ} (hSne : S.Nonempty) : 0 ≤ coveringDensity S := by
  rw [coveringDensity_def]
  exact le_csInf (coveringDensity_set_nonempty hSne) fun d ⟨A, _, hd⟩ ↦ hd ▸ lowerDensity_nonneg A

/-- Every nonempty set $S \subseteq \mathbb{Z}$ has covering density at most $1$. -/
theorem coveringDensity_le_one {S : Set ℤ} (hSne : S.Nonempty) : coveringDensity S ≤ 1 := by
  rw [coveringDensity_def]
  exact csInf_le (coveringDensity_set_bddBelow S)
    ⟨Set.univ, isCovering_univ hSne, lowerDensity_univ⟩

/-- Lower density of any $S$-covering set is at least $d_c(S)$. -/
theorem coveringDensity_le_lowerDensity {S A : Set ℤ} (hA : IsCovering S A) :
    coveringDensity S ≤ lowerDensity A := by
  rw [coveringDensity_def]
  exact csInf_le (coveringDensity_set_bddBelow S) ⟨A, hA, rfl⟩

/-- Antitonicity of covering density: for nonempty $S \subseteq T$, $d_c(T) \le d_c(S)$. -/
theorem coveringDensity_anti {S T : Set ℤ} (hST : S ⊆ T) (hSne : S.Nonempty) :
    coveringDensity T ≤ coveringDensity S := by
  rw [coveringDensity_def]
  refine le_csInf (coveringDensity_set_nonempty hSne) ?_
  rintro d ⟨A, hA, rfl⟩
  exact coveringDensity_le_lowerDensity (hA.mono_left hST)

end CoveringDensity

/-! ### Interval density, forward periodicity, and integer diameter -/

section IntervalAndForwardPeriodic

/-- Half-open integer interval `[a, b)` equals closed interval `[a, b - 1]`. -/
theorem set_Icc_sub_one_eq_Ico (a b : ℤ) : Set.Icc a (b - 1) = Set.Ico a b := by
  ext x
  simp only [Set.mem_Icc, Set.mem_Ico]
  omega

/-- The interval density $d(A, a, b) := |A \cap [a, b - 1]| / (b - a)$ for $A \subseteq \mathbb{Z}$
and integers $a, b$. -/
noncomputable def intervalDensity (A : Set ℤ) (a b : ℤ) : ℝ :=
  ((A ∩ Set.Ico a b).ncard : ℝ) / ((b - a : ℤ) : ℝ)

/-- Definitional unfolding of `intervalDensity`. -/
theorem intervalDensity_def (A : Set ℤ) (a b : ℤ) :
    intervalDensity A a b = ((A ∩ Set.Ico a b).ncard : ℝ) / ((b - a : ℤ) : ℝ) := by
  rfl

/-- `intervalDensity` expressed with the closed interval `Set.Icc a (b - 1)`. -/
theorem intervalDensity_eq_Icc (A : Set ℤ) (a b : ℤ) :
    intervalDensity A a b = ((A ∩ Set.Icc a (b - 1)).ncard : ℝ) / ((b - a : ℤ) : ℝ) := by
  rw [intervalDensity_def, set_Icc_sub_one_eq_Ico]

/-- When $a < b$, `intervalDensity A a b` is nonnegative. -/
theorem intervalDensity_nonneg (A : Set ℤ) {a b : ℤ} (hab : a < b) :
    0 ≤ intervalDensity A a b := by
  rw [intervalDensity_def]
  have hpos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := Int.cast_pos.mpr (by omega)
  positivity

/-- When $a < b$, `intervalDensity A a b` is at most $1$. -/
theorem intervalDensity_le_one (A : Set ℤ) {a b : ℤ} (hab : a < b) :
    intervalDensity A a b ≤ 1 := by
  rw [intervalDensity_def]
  have hpos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := Int.cast_pos.mpr (by omega)
  rw [div_le_one hpos]
  have hfin : (Set.Ico a b).Finite := Set.finite_Ico a b
  have hle : (A ∩ Set.Ico a b).ncard ≤ (b - a).toNat := by
    calc (A ∩ Set.Ico a b).ncard
        ≤ (Set.Ico a b).ncard := Set.ncard_le_ncard Set.inter_subset_right hfin
      _ = ((Finset.Ico a b : Finset ℤ) : Set ℤ).ncard := by congr 1; ext x; simp
      _ = (Finset.Ico a b).card := Set.ncard_coe_finset _
      _ = (b - a).toNat := Int.card_Ico a b
  have hcast : ((A ∩ Set.Ico a b).ncard : ℝ) ≤ ((b - a).toNat : ℝ) := Nat.cast_le.mpr hle
  have hto : ((b - a).toNat : ℝ) = ((b - a : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  linarith

/-- Monotonicity of `intervalDensity` in $A$ when $a < b$. -/
theorem intervalDensity_mono {A B : Set ℤ} (hAB : A ⊆ B) {a b : ℤ} (hab : a < b) :
    intervalDensity A a b ≤ intervalDensity B a b := by
  rw [intervalDensity_def, intervalDensity_def]
  have hpos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := Int.cast_pos.mpr (by omega)
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hpos.le
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Ico a b) hAB)
    ((Set.finite_Ico a b).subset Set.inter_subset_right)

/-- A subset $A \subseteq \mathbb{Z}$ is *$a$-forward-periodic with period $p > 0$* if for every
integer $i \ge 0$, $a + i \in A \iff a + i + p \in A$. -/
def IsForwardPeriodic (A : Set ℤ) (a p : ℤ) : Prop :=
  0 < p ∧ ∀ i : ℤ, 0 ≤ i → (a + i ∈ A ↔ a + i + p ∈ A)

/-- Definitional unfolding of `IsForwardPeriodic`. -/
theorem isForwardPeriodic_def (A : Set ℤ) (a p : ℤ) :
    IsForwardPeriodic A a p = (0 < p ∧ ∀ i : ℤ, 0 ≤ i → (a + i ∈ A ↔ a + i + p ∈ A)) := by
  rfl

/-- Logical characterization of `IsForwardPeriodic`. -/
@[simp, grind =]
theorem isForwardPeriodic_iff {A : Set ℤ} {a p : ℤ} :
    IsForwardPeriodic A a p ↔ 0 < p ∧ ∀ i : ℤ, 0 ≤ i → (a + i ∈ A ↔ a + i + p ∈ A) := by
  rfl

/-- Every forward period is strictly positive. -/
theorem IsForwardPeriodic.pos {A : Set ℤ} {a p : ℤ} (h : IsForwardPeriodic A a p) : 0 < p :=
  h.1

/-- Shifting by one forward period preserves membership from `a` onward. -/
theorem IsForwardPeriodic.add_mem_iff {A : Set ℤ} {a p : ℤ} (h : IsForwardPeriodic A a p)
    {i : ℤ} (hi : 0 ≤ i) : a + i ∈ A ↔ a + i + p ∈ A :=
  h.2 i hi

/-- Shifting by any nonnegative integer multiple of the forward period preserves membership from `a`
onward. -/
theorem IsForwardPeriodic.add_nat_mul_mem_iff {A : Set ℤ} {a p : ℤ}
    (h : IsForwardPeriodic A a p) {i : ℤ} (hi : 0 ≤ i) (k : ℕ) :
    a + i + (k : ℤ) * p ∈ A ↔ a + i ∈ A := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hik : 0 ≤ i + (k : ℤ) * p := by nlinarith [h.1]
    have hstep := (h.2 (i + (k : ℤ) * p) hik).symm
    rw [show a + (i + (k : ℤ) * p) + p = a + i + ((k + 1 : ℕ) : ℤ) * p by push_cast; ring,
      show a + (i + (k : ℤ) * p) = a + i + (k : ℤ) * p by ring] at hstep
    exact hstep.trans ih

/-- Every `p`-periodic set (`0 < p` and `Function.Periodic (· ∈ A) p`) is `a`-forward-periodic
with period `p` for every $a \in \mathbb{Z}$. -/
theorem IsForwardPeriodic.of_periodic {A : Set ℤ} {p : ℤ} (hp : 0 < p)
    (hper : Function.Periodic (· ∈ A) p) (a : ℤ) : IsForwardPeriodic A a p :=
  ⟨hp, fun i _ ↦ by
    have h := hper (a + i)
    exact eq_iff_iff.mp h.symm⟩

/-- The diameter $\mathrm{diam}(S) := \sup \{s - t : s, t \in S\}$ of a subset
$S \subseteq \mathbb{Z}$ (taken as a natural number). -/
noncomputable def intDiam (S : Set ℤ) : ℕ :=
  sSup {d : ℕ | ∃ s ∈ S, ∃ t ∈ S, (d : ℤ) = s - t}

/-- Definitional unfolding of `intDiam`. -/
theorem intDiam_def (S : Set ℤ) :
    intDiam S = sSup {d : ℕ | ∃ s ∈ S, ∃ t ∈ S, (d : ℤ) = s - t} := by
  rfl

/-- For any finite subset $S \subseteq \mathbb{Z}$, the difference set defining `intDiam S` is
bounded above in `ℕ`. -/
theorem bddAbove_intDiam_set {S : Set ℤ} (hS : S.Finite) :
    BddAbove {d : ℕ | ∃ s ∈ S, ∃ t ∈ S, (d : ℤ) = s - t} := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, by simp⟩
  · have hne : hS.toFinset.Nonempty := hS.toFinset_nonempty.mpr hSne
    refine ⟨(hS.toFinset.max' hne - hS.toFinset.min' hne).toNat, ?_⟩
    rintro d ⟨s, hs, t, ht, hd⟩
    have hs' : s ≤ hS.toFinset.max' hne := Finset.le_max' _ _ (hS.mem_toFinset.mpr hs)
    have ht' : hS.toFinset.min' hne ≤ t := Finset.min'_le _ _ (hS.mem_toFinset.mpr ht)
    omega

/-- For finite $S \subseteq \mathbb{Z}$, every difference $s - t$ ($s, t \in S$) is at most
`intDiam S`. -/
theorem sub_le_intDiam {S : Set ℤ} (hS : S.Finite) {s t : ℤ} (hs : s ∈ S) (ht : t ∈ S) :
    s - t ≤ (intDiam S : ℤ) := by
  by_cases hle : s - t ≤ 0
  · exact hle.trans (Int.natCast_nonneg _)
  · have hpos : 0 ≤ s - t := by omega
    have hmem : (s - t).toNat ∈ {d : ℕ | ∃ s ∈ S, ∃ t ∈ S, (d : ℤ) = s - t} :=
      ⟨s, hs, t, ht, Int.toNat_of_nonneg hpos⟩
    have hsup := le_csSup (bddAbove_intDiam_set hS) hmem
    rw [intDiam_def]
    omega

/-- The empty set has diameter `0`. -/
@[simp]
theorem intDiam_empty : intDiam (∅ : Set ℤ) = 0 := by
  simp [intDiam_def]

/-- Every singleton $\{a\}$ has diameter `0`. -/
@[simp]
theorem intDiam_singleton (a : ℤ) : intDiam ({a} : Set ℤ) = 0 := by
  rw [intDiam_def]
  have heq : {d : ℕ | ∃ s ∈ ({a} : Set ℤ), ∃ t ∈ ({a} : Set ℤ), (d : ℤ) = s - t} = {0} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, rfl, t, rfl, hst⟩
      omega
    · rintro rfl
      exact ⟨a, rfl, a, rfl, by simp⟩
  rw [heq]
  simp

end IntervalAndForwardPeriodic

end Papers.arxiv_2501_01571
