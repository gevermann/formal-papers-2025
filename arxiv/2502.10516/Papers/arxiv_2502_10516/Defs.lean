module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kasper Green Larsen,
   Sudarshan Shyam, "A new lower bound for multi-color discrepancy with applications to fair
   division", arXiv:2502.10516, https://arxiv.org/abs/2502.10516. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Multi-Color Discrepancy and Fair Division Lower Bounds

This module formalizes Section 2 (`sec:prelim`, `main.tex:225-266`) of
Caragiannis–Larsen–Shyam (`arXiv:2502.10516`), reusing the indivisible-goods carriers
`Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and `AdditiveValuation` from
`CslibFrontier`.

## Main definitions

- `Papers.arxiv_2502_10516.IsCD`, `cd`: consensus `1/k`-division up to `d` items (`CDd`,
  `CD(n, k)`).
- `Papers.arxiv_2502_10516.IsEF`, `ef`: group envy-freeness up to `d` items (`EFd`,
  `EF(n₁, ..., nₖ)`).
- `Papers.arxiv_2502_10516.IsPROP`, `prop`: group proportionality up to `d` items (`PROPd`,
  `PROP(n₁, ..., nₖ)`).
- `Papers.arxiv_2502_10516.SetSystem`, `HasDiscrepancy`, `disc`: set systems, multi-color
  discrepancy of a `k`-coloring, and `DISC(n, k)`.

## Main results

- `Papers.arxiv_2502_10516.IsCD.hasDiscrepancy_of_toBinaryValuation` and `disc_le_cd`:
  self-contained proof of the reduction `DISC(n, k) ≤ CD(n, k)` (Manurangsi–Suksompong 2022,
  Theorem 3.1) connecting multi-color discrepancy to consensus `1/k`-division.
- `Papers.arxiv_2502_10516.card_completeAllocations`: the number of complete `k`-allocations
  of `m` items equals `k ^ m`.
-/

public section

namespace Papers.arxiv_2502_10516

open Cslib.GameTheory.FairDivision.Indivisible
open scoped NNReal ENNReal

/-! ### Fair division concepts for groups of agents -/

/-- A complete `k`-allocation `A` of `m` items is a consensus `1/k`-division up to `d` items
(`CDd`, `main.tex:230-232`) for `n` agents with additive valuations `W` if for every agent `i`
and every pair of bundle indices `h, ℓ`, there exists `B ⊆ A.bundle ℓ` of cardinality at most
`d` such that `W.bundleVal i (A.bundle h) ≥ W.bundleVal i (A.bundle ℓ \ B)`. -/
def IsCD {n m k : ℕ} (d : ℝ) (W : AdditiveValuation n m ℝ) (A : BundleAllocation k m) : Prop :=
  A.IsComplete ∧ ∀ (i : Fin n) (h ℓ : Fin k),
    ∃ B : Finset (Fin m), B ⊆ A.bundle ℓ ∧ (B.card : ℝ) ≤ d ∧
      W.bundleVal i (A.bundle ℓ \ B) ≤ W.bundleVal i (A.bundle h)

/-- `cd n k` (`CD(n, k)`, `main.tex:236-238`) is the minimum `d : ℕ` (in `ℝ≥0∞`) such that every
instance with `n` agents and nonnegative additive valuations over `m` items admits a `CDd`
`k`-allocation. -/
noncomputable def cd (n k : ℕ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ d₀ : ℕ, d = d₀ ∧
    ∀ (m : ℕ) (W : AdditiveValuation n m ℝ), ∃ A : BundleAllocation k m, IsCD (d₀ : ℝ) W A}

/-- A complete `k`-allocation `A` is envy-free up to `d` items (`EFd`, `main.tex:242-244`) for
`n` agents partitioned into `k` groups via `g` with additive valuations `W` if for every agent
`i` and every group `h`, there exists a set `B` of at most `d` items such that
`W.bundleVal i (A.bundle (g i)) ≥ W.bundleVal i (A.bundle h \ B)`. -/
def IsEF {n m k : ℕ} (d : ℝ) (g : Fin n → Fin k) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation k m) : Prop :=
  A.IsComplete ∧ ∀ (i : Fin n) (h : Fin k),
    ∃ B : Finset (Fin m), (B.card : ℝ) ≤ d ∧
      W.bundleVal i (A.bundle h \ B) ≤ W.bundleVal i (A.bundle (g i))

/-- A complete `k`-allocation `A` is proportional up to `d` items (`PROPd`, `main.tex:246-248`)
for `n` agents partitioned into `k` groups via `g` with additive valuations `W` if for every
agent `i`, there exists a set `B ⊆ Finset.univ \ A.bundle (g i)` of at most `d` items such that
`W.bundleVal i (A.bundle (g i)) ≥ (1 / k) * W.bundleVal i Finset.univ - W.bundleVal i B`. -/
def IsPROP {n m k : ℕ} (d : ℝ) (g : Fin n → Fin k) (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation k m) : Prop :=
  A.IsComplete ∧ ∀ i : Fin n,
    ∃ B : Finset (Fin m), B ⊆ Finset.univ \ A.bundle (g i) ∧ (B.card : ℝ) ≤ d ∧
      (1 / (k : ℝ)) * W.bundleVal i Finset.univ - W.bundleVal i B ≤
        W.bundleVal i (A.bundle (g i))

/-- Predicate asserting that group assignment `g : Fin n → Fin k` assigns exactly `groupSize h`
agents to each group `h : Fin k`. -/
def HasGroupSizes {n k : ℕ} (groupSize : Fin k → ℕ) (g : Fin n → Fin k) : Prop :=
  ∀ h : Fin k, (Finset.univ.filter fun i ↦ g i = h).card = groupSize h

/-- `ef groupSize` (`EF(n₁, ..., nₖ)`, `main.tex:252-254`) is the minimum `d : ℕ` (in `ℝ≥0∞`)
such that every fair division instance with `groupSize h` agents in group `h` admits an `EFd`
`k`-allocation. -/
noncomputable def ef {k : ℕ} (groupSize : Fin k → ℕ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ d₀ : ℕ, d = d₀ ∧
    ∀ (n m : ℕ) (g : Fin n → Fin k), HasGroupSizes groupSize g →
      ∀ W : AdditiveValuation n m ℝ, ∃ A : BundleAllocation k m, IsEF (d₀ : ℝ) g W A}

/-- `prop groupSize` (`PROP(n₁, ..., nₖ)`, `main.tex:252-254`) is the minimum `d : ℕ` (in `ℝ≥0∞`)
such that every fair division instance with `groupSize h` agents in group `h` admits a `PROPd`
`k`-allocation. -/
noncomputable def prop {k : ℕ} (groupSize : Fin k → ℕ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ d₀ : ℕ, d = d₀ ∧
    ∀ (n m : ℕ) (g : Fin n → Fin k), HasGroupSizes groupSize g →
      ∀ W : AdditiveValuation n m ℝ, ∃ A : BundleAllocation k m, IsPROP (d₀ : ℝ) g W A}

/-! ### Set systems and multi-color discrepancy -/

/-- A finite set system `(U, 𝒮)` consisting of a universe `Fin m` of `m` elements and an indexed
collection of `n` subsets `sets i ⊆ Fin m` (`main.tex:256`). -/
@[ext]
structure SetSystem (n m : ℕ) where
  /-- The `i`-th subset `S_i ⊆ Fin m` in the collection. -/
  sets : Fin n → Finset (Fin m)

/-- The color class `χ⁻¹(h)` of elements assigned color `h` by a `k`-coloring `χ`. -/
def colorClass {m k : ℕ} (χ : Fin m → Fin k) (h : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ χ j = h

@[simp]
theorem mem_colorClass {m k : ℕ} {χ : Fin m → Fin k} {h : Fin k} {j : Fin m} :
    j ∈ colorClass χ h ↔ χ j = h := by
  simp [colorClass]

/-- A `k`-coloring `χ` of a set system `S` has multi-color discrepancy at most `d`
(`main.tex:258-261`) if for every color `h` and set `S_i`,
`| |χ⁻¹(h) ∩ S_i| - |S_i| / k | ≤ d`. -/
def HasDiscrepancy {n m k : ℕ} (d : ℝ) (S : SetSystem n m) (χ : Fin m → Fin k) : Prop :=
  ∀ (h : Fin k) (i : Fin n),
    |((colorClass χ h ∩ S.sets i).card : ℝ) - ((S.sets i).card : ℝ) / (k : ℝ)| ≤ d

/-- `disc n k` (`DISC(n, k)`, `main.tex:264-266`) is the infimum of all `d ≥ 0` (in `ℝ≥0∞`) such
that every set system with `n` subsets over a finite universe `Fin m` admits a `k`-coloring of
discrepancy at most `d`. -/
noncomputable def disc (n k : ℕ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ d₀ : ℝ≥0, d = d₀ ∧
    ∀ (m : ℕ) (S : SetSystem n m), ∃ χ : Fin m → Fin k, HasDiscrepancy (d₀ : ℝ) S χ}

/-! ### Monotonicity and lower-bound bridges -/

/-- `HasDiscrepancy` is monotone in the discrepancy threshold `d`. -/
theorem HasDiscrepancy.mono {n m k : ℕ} {d₁ d₂ : ℝ} {S : SetSystem n m} {χ : Fin m → Fin k}
    (h : HasDiscrepancy d₁ S χ) (hle : d₁ ≤ d₂) : HasDiscrepancy d₂ S χ :=
  fun c i ↦ (h c i).trans hle

/-- Every `CDd` allocation is complete. -/
theorem IsCD.isComplete {n m k : ℕ} {d : ℝ} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsCD d W A) : A.IsComplete :=
  h.1

/-- Every `EFd` allocation is complete. -/
theorem IsEF.isComplete {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsEF d g W A) : A.IsComplete :=
  h.1

/-- Elimination lemma for `IsEF`: for any agent `i` and group `h`, there exists `B` of size at
most `d` removing envy toward `A.bundle h`. -/
theorem IsEF.exists_remove {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (hEF : IsEF d g W A) (i : Fin n) (h : Fin k) :
    ∃ B : Finset (Fin m), (B.card : ℝ) ≤ d ∧
      W.bundleVal i (A.bundle h \ B) ≤ W.bundleVal i (A.bundle (g i)) :=
  hEF.2 i h

/-- Every `PROPd` allocation is complete. -/
theorem IsPROP.isComplete {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsPROP d g W A) : A.IsComplete :=
  h.1

/-- Elimination lemma for `IsPROP`: for any agent `i`, there exists `B ⊆ Finset.univ \ A_{g(i)}`
of size at most `d` witnessing proportionality. -/
theorem IsPROP.exists_add {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (hP : IsPROP d g W A) (i : Fin n) :
    ∃ B : Finset (Fin m), B ⊆ Finset.univ \ A.bundle (g i) ∧ (B.card : ℝ) ≤ d ∧
      (1 / (k : ℝ)) * W.bundleVal i Finset.univ - W.bundleVal i B ≤
        W.bundleVal i (A.bundle (g i)) :=
  hP.2 i

/-- Elimination lemma for `HasGroupSizes`: the number of agents in group `h` is `groupSize h`. -/
theorem HasGroupSizes.card_eq {n k : ℕ} {groupSize : Fin k → ℕ} {g : Fin n → Fin k}
    (hg : HasGroupSizes groupSize g) (h : Fin k) :
    (Finset.univ.filter fun i ↦ g i = h).card = groupSize h :=
  hg h

/-- Characterization of `HasGroupSizes`. -/
theorem hasGroupSizes_iff {n k : ℕ} {groupSize : Fin k → ℕ} {g : Fin n → Fin k} :
    HasGroupSizes groupSize g ↔
      ∀ h : Fin k, (Finset.univ.filter fun i ↦ g i = h).card = groupSize h := by
  rfl

/-- Elimination lemma for `HasDiscrepancy`: for every color `h` and set `i`,
`| |χ⁻¹(h) ∩ S_i| - |S_i| / k | ≤ d`. -/
theorem HasDiscrepancy.bound {n m k : ℕ} {d : ℝ} {S : SetSystem n m} {χ : Fin m → Fin k}
    (hdisc : HasDiscrepancy d S χ) (h : Fin k) (i : Fin n) :
    |((colorClass χ h ∩ S.sets i).card : ℝ) - ((S.sets i).card : ℝ) / (k : ℝ)| ≤ d :=
  hdisc h i

/-- Characterization of `HasDiscrepancy`. -/
theorem hasDiscrepancy_iff {n m k : ℕ} {d : ℝ} {S : SetSystem n m} {χ : Fin m → Fin k} :
    HasDiscrepancy d S χ ↔ ∀ (h : Fin k) (i : Fin n),
      |((colorClass χ h ∩ S.sets i).card : ℝ) - ((S.sets i).card : ℝ) / (k : ℝ)| ≤ d := by
  rfl

/-- Characterization of `IsCD`. -/
theorem isCD_iff {n m k : ℕ} {d : ℝ} {W : AdditiveValuation n m ℝ} {A : BundleAllocation k m} :
    IsCD d W A ↔ A.IsComplete ∧ ∀ (i : Fin n) (h ℓ : Fin k),
      ∃ B : Finset (Fin m), B ⊆ A.bundle ℓ ∧ (B.card : ℝ) ≤ d ∧
        W.bundleVal i (A.bundle ℓ \ B) ≤ W.bundleVal i (A.bundle h) := by
  rfl

/-- Characterization of `IsEF`. -/
theorem isEF_iff {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} :
    IsEF d g W A ↔ A.IsComplete ∧ ∀ (i : Fin n) (h : Fin k),
      ∃ B : Finset (Fin m), (B.card : ℝ) ≤ d ∧
        W.bundleVal i (A.bundle h \ B) ≤ W.bundleVal i (A.bundle (g i)) := by
  rfl

/-- Characterization of `IsPROP`. -/
theorem isPROP_iff {n m k : ℕ} {d : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} :
    IsPROP d g W A ↔ A.IsComplete ∧ ∀ i : Fin n,
      ∃ B : Finset (Fin m), B ⊆ Finset.univ \ A.bundle (g i) ∧ (B.card : ℝ) ≤ d ∧
        (1 / (k : ℝ)) * W.bundleVal i Finset.univ - W.bundleVal i B ≤
          W.bundleVal i (A.bundle (g i)) := by
  rfl

/-- Cardinality of `colorClass χ h ∩ T` equals the number of elements in `T` colored `h`. -/
theorem card_colorClass_inter {m k : ℕ} (χ : Fin m → Fin k) (h : Fin k) (T : Finset (Fin m)) :
    (colorClass χ h ∩ T).card = (T.filter fun j ↦ χ j = h).card := by
  congr 1
  ext j
  simp [Finset.mem_inter, Finset.mem_filter, and_comm]

/-- `IsCD` is monotone in the threshold `d`. -/
theorem IsCD.mono {n m k : ℕ} {d₁ d₂ : ℝ} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsCD d₁ W A) (hle : d₁ ≤ d₂) : IsCD d₂ W A :=
  ⟨h.1, fun i c ℓ ↦ let ⟨B, hBsub, hBcard, hBval⟩ := h.2 i c ℓ
    ⟨B, hBsub, hBcard.trans hle, hBval⟩⟩

/-- `IsEF` is monotone in the threshold `d`. -/
theorem IsEF.mono {n m k : ℕ} {d₁ d₂ : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsEF d₁ g W A) (hle : d₁ ≤ d₂) : IsEF d₂ g W A :=
  ⟨h.1, fun i c ↦ let ⟨B, hBcard, hBval⟩ := h.2 i c
    ⟨B, hBcard.trans hle, hBval⟩⟩

/-- `IsPROP` is monotone in the threshold `d`. -/
theorem IsPROP.mono {n m k : ℕ} {d₁ d₂ : ℝ} {g : Fin n → Fin k} {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation k m} (h : IsPROP d₁ g W A) (hle : d₁ ≤ d₂) : IsPROP d₂ g W A :=
  ⟨h.1, fun i ↦ let ⟨B, hBsub, hBcard, hBval⟩ := h.2 i
    ⟨B, hBsub, hBcard.trans hle, hBval⟩⟩

/-- If there exists a set system with `n` sets for which no `k`-coloring has discrepancy at most
`r`, then `ENNReal.ofReal r ≤ disc n k`. -/
theorem le_disc_of_no_coloring {n m k : ℕ} {r : ℝ} (S : SetSystem n m)
    (hno : ∀ χ : Fin m → Fin k, ¬ HasDiscrepancy r S χ) :
    ENNReal.ofReal r ≤ disc n k := by
  refine le_sInf ?_
  rintro d ⟨d₀, rfl, hd₀⟩
  obtain ⟨χ, hχ⟩ := hd₀ m S
  have hlt : r < (d₀ : ℝ) := by
    by_contra hle
    exact hno χ (hχ.mono (not_lt.mp hle))
  simpa using ENNReal.ofReal_le_ofReal hlt.le

/-- If there exists an instance with `n` agents for which no `k`-allocation is `CD r`, then
`ENNReal.ofReal r ≤ cd n k`. -/
theorem le_cd_of_no_alloc {n m k : ℕ} {r : ℝ} (W : AdditiveValuation n m ℝ)
    (hno : ∀ A : BundleAllocation k m, ¬ IsCD r W A) :
    ENNReal.ofReal r ≤ cd n k := by
  refine le_sInf ?_
  rintro d ⟨d₀, rfl, hd₀⟩
  obtain ⟨A, hA⟩ := hd₀ m W
  have hlt : r < (d₀ : ℝ) := by
    by_contra hle
    exact hno A (hA.mono (not_lt.mp hle))
  exact (ENNReal.ofReal_le_ofReal hlt.le).trans (by simp)

/-- If there exists an instance with group assignment `g` satisfying `HasGroupSizes groupSize g`
for which no `k`-allocation is `EF r`, then `ENNReal.ofReal r ≤ ef groupSize`. -/
theorem le_ef_of_no_alloc {n m k : ℕ} {groupSize : Fin k → ℕ} {r : ℝ}
    {g : Fin n → Fin k} (hg : HasGroupSizes groupSize g) (W : AdditiveValuation n m ℝ)
    (hno : ∀ A : BundleAllocation k m, ¬ IsEF r g W A) :
    ENNReal.ofReal r ≤ ef groupSize := by
  refine le_sInf ?_
  rintro d ⟨d₀, rfl, hd₀⟩
  obtain ⟨A, hA⟩ := hd₀ n m g hg W
  have hlt : r < (d₀ : ℝ) := by
    by_contra hle
    exact hno A (hA.mono (not_lt.mp hle))
  exact (ENNReal.ofReal_le_ofReal hlt.le).trans (by simp)

/-- If there exists an instance with group assignment `g` satisfying `HasGroupSizes groupSize g`
for which no `k`-allocation is `PROP r`, then `ENNReal.ofReal r ≤ prop groupSize`. -/
theorem le_prop_of_no_alloc {n m k : ℕ} {groupSize : Fin k → ℕ} {r : ℝ}
    {g : Fin n → Fin k} (hg : HasGroupSizes groupSize g) (W : AdditiveValuation n m ℝ)
    (hno : ∀ A : BundleAllocation k m, ¬ IsPROP r g W A) :
    ENNReal.ofReal r ≤ prop groupSize := by
  refine le_sInf ?_
  rintro d ⟨d₀, rfl, hd₀⟩
  obtain ⟨A, hA⟩ := hd₀ n m g hg W
  have hlt : r < (d₀ : ℝ) := by
    by_contra hle
    exact hno A (hA.mono (not_lt.mp hle))
  exact (ENNReal.ofReal_le_ofReal hlt.le).trans (by simp)

/-! ### Complete allocations, colorings, and binary valuations -/

/-- Every complete `k`-allocation `A` induces an item-to-bundle assignment `Fin m → Fin k`
mapping each item `j` to the unique bundle containing `j`. -/
noncomputable def completeAllocToColoring {m k : ℕ} {A : BundleAllocation k m}
    (hA : A.IsComplete) : Fin m → Fin k :=
  fun j ↦ (hA j).choose

/-- Membership in `A.bundle h` agrees with the coloring induced by a complete allocation `A`. -/
theorem mem_bundle_iff_completeAllocToColoring {m k : ℕ} {A : BundleAllocation k m}
    (hA : A.IsComplete) (h : Fin k) (j : Fin m) :
    j ∈ A.bundle h ↔ completeAllocToColoring hA j = h := by
  constructor
  · intro hj
    exact A.eq_of_mem_bundle (hA j).choose_spec hj
  · intro heq
    rw [← heq]
    exact (hA j).choose_spec

/-- The color class of `completeAllocToColoring hA` equals `A.bundle h`. -/
theorem colorClass_completeAllocToColoring {m k : ℕ} {A : BundleAllocation k m}
    (hA : A.IsComplete) (h : Fin k) :
    colorClass (completeAllocToColoring hA) h = A.bundle h := by
  ext j
  simp [mem_colorClass, mem_bundle_iff_completeAllocToColoring hA]

/-- A complete allocation `A` is reconstructed by `BundleAllocation.ofAssignment` from its
induced coloring. -/
theorem ofAssignment_completeAllocToColoring {m k : ℕ} {A : BundleAllocation k m}
    (hA : A.IsComplete) :
    BundleAllocation.ofAssignment (completeAllocToColoring hA) = A := by
  ext h j
  simp [BundleAllocation.mem_ofAssignment, mem_bundle_iff_completeAllocToColoring hA]

/-- `BundleAllocation.ofAssignment` is injective on item assignments `Fin m → Fin k`. -/
theorem ofAssignment_injective {m k : ℕ} :
    Function.Injective (BundleAllocation.ofAssignment (n := k) (m := m)) := by
  intro f₁ f₂ h
  funext j
  have hm : j ∈ (BundleAllocation.ofAssignment f₁).bundle (f₁ j) := by
    simp [BundleAllocation.mem_ofAssignment]
  rw [h, BundleAllocation.mem_ofAssignment] at hm
  exact hm.symm

/-- The sum of bundle sizes of any complete `k`-allocation of `m` items equals `m`. -/
theorem sum_card_bundle_of_isComplete {m k : ℕ} {A : BundleAllocation k m} (hA : A.IsComplete) :
    ∑ h : Fin k, (A.bundle h).card = m := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A.bundle :=
    fun i _ j _ hij ↦ A.pairwiseDisjoint hij
  have hbi : (Finset.univ.biUnion A.bundle).card = ∑ h : Fin k, (A.bundle h).card :=
    Finset.card_biUnion hdisj
  have huniv : Finset.univ.biUnion A.bundle = (Finset.univ : Finset (Fin m)) :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ).mp hA
  rw [← hbi, huniv, Finset.card_univ, Fintype.card_fin]

/-- The number of complete `k`-allocations of `m` items is `k ^ m`. -/
theorem card_completeAllocations (k m : ℕ) :
    (BundleAllocation.completeAllocations k m).card = k ^ m := by
  have himg : BundleAllocation.completeAllocations k m =
      Finset.univ.image (BundleAllocation.ofAssignment (n := k) (m := m)) := by
    ext A
    rw [BundleAllocation.mem_completeAllocations_iff, Finset.mem_image]
    constructor
    · intro hA
      exact ⟨completeAllocToColoring hA, Finset.mem_univ _,
        ofAssignment_completeAllocToColoring hA⟩
    · rintro ⟨f, -, rfl⟩
      exact BundleAllocation.isComplete_ofAssignment f
  rw [himg, Finset.card_image_of_injective _ ofAssignment_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Binary additive valuation profile associated with a set system `S`: agent `i` has value `1`
for items in `S.sets i` and `0` otherwise (`main.tex:210, 430`). -/
def SetSystem.toBinaryValuation {n m : ℕ} (S : SetSystem n m) : AdditiveValuation n m ℝ where
  weight i j := if j ∈ S.sets i then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num

/-- Under the binary valuation of `S`, agent `i`'s value for bundle `T` equals `|(T ∩ S_i)|`. -/
theorem SetSystem.toBinaryValuation_bundleVal {n m : ℕ} (S : SetSystem n m)
    (i : Fin n) (T : Finset (Fin m)) :
    S.toBinaryValuation.bundleVal i T = ((T ∩ S.sets i).card : ℝ) := by
  classical
  simp only [AdditiveValuation.bundleVal, SetSystem.toBinaryValuation]
  rw [Finset.sum_boole]
  congr 2

/-- Under any `{0, 1}`-valued additive valuation `W`, removing a set `B` from `T` decreases
`W.bundleVal i T` by at most `|B|`. -/
theorem bundleVal_sdiff_ge_sub_card {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h01 : ∀ i j, W.weight i j ≤ 1) (i : Fin n) (T B : Finset (Fin m)) :
    W.bundleVal i T - (B.card : ℝ) ≤ W.bundleVal i (T \ B) := by
  classical
  have hsplit : W.bundleVal i T = W.bundleVal i (T \ B) + W.bundleVal i (T ∩ B) := by
    simp only [AdditiveValuation.bundleVal]
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T B), Finset.sdiff_union_inter]
  have hcap : W.bundleVal i (T ∩ B) ≤ (B.card : ℝ) := by
    calc W.bundleVal i (T ∩ B)
        = ∑ j ∈ T ∩ B, W.weight i j := rfl
      _ ≤ ∑ _j ∈ T ∩ B, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ h01 i j
      _ = ((T ∩ B).card : ℝ) := by simp
      _ ≤ (B.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  linarith

/-- Under any `{0, 1}`-valued additive valuation `W`, the value of any bundle `B` is at most
`|B|`. -/
theorem bundleVal_le_card_of_le_one {n m : ℕ} {W : AdditiveValuation n m ℝ}
    (h01 : ∀ i j, W.weight i j ≤ 1) (i : Fin n) (B : Finset (Fin m)) :
    W.bundleVal i B ≤ (B.card : ℝ) := by
  calc W.bundleVal i B
      = ∑ j ∈ B, W.weight i j := rfl
    _ ≤ ∑ _j ∈ B, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ h01 i j
    _ = (B.card : ℝ) := by simp

/-- Reduction from multi-color discrepancy to consensus `1/k`-division (Manurangsi–Suksompong
2022, Theorem 3.1; `main.tex:430`): if a complete `k`-allocation `A` is `CD d` for the binary
valuation profile of a set system `S` (with `k ≥ 1`), then its induced `k`-coloring has
discrepancy at most `d`. -/
theorem IsCD.hasDiscrepancy_of_toBinaryValuation {n m k : ℕ} (hk : 0 < k) {d : ℝ}
    {S : SetSystem n m} {A : BundleAllocation k m}
    (hCD : IsCD d S.toBinaryValuation A) :
    HasDiscrepancy d S (completeAllocToColoring hCD.isComplete) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h01 : ∀ i j, S.toBinaryValuation.weight i j ≤ 1 := fun i j ↦ by
    simp only [SetSystem.toBinaryValuation]; split_ifs <;> norm_num
  have hpair : ∀ (i : Fin n) (h ℓ : Fin k),
      ((A.bundle ℓ ∩ S.sets i).card : ℝ) - d ≤ ((A.bundle h ∩ S.sets i).card : ℝ) := by
    intro i h ℓ
    obtain ⟨B, -, hBcard, hBval⟩ := hCD.2 i h ℓ
    have hsub := bundleVal_sdiff_ge_sub_card h01 i (A.bundle ℓ) B
    rw [S.toBinaryValuation_bundleVal, S.toBinaryValuation_bundleVal] at hBval hsub
    linarith
  have hsum : ∀ i : Fin n,
      ∑ c : Fin k, ((A.bundle c ∩ S.sets i).card : ℝ) = ((S.sets i).card : ℝ) := by
    intro i
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
        (fun c ↦ A.bundle c ∩ S.sets i) :=
      fun a _ b _ hab ↦
        (A.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbi : (Finset.univ.biUnion fun c ↦ A.bundle c ∩ S.sets i) = S.sets i := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      constructor
      · rintro ⟨_, _, hj⟩; exact hj
      · intro hj; obtain ⟨c, hc⟩ := hCD.1 j; exact ⟨c, hc, hj⟩
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj, hbi]
  intro h i
  rw [colorClass_completeAllocToColoring hCD.1 h, abs_le]
  constructor
  · have hlo := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ ↦ hpair i h ℓ
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum i] at hlo
    have hmul : ((S.sets i).card : ℝ) ≤
        (((A.bundle h ∩ S.sets i).card : ℝ) + d) * (k : ℝ) := by nlinarith
    have hdiv : ((S.sets i).card : ℝ) / (k : ℝ) ≤ ((A.bundle h ∩ S.sets i).card : ℝ) + d :=
      (div_le_iff₀ hkpos).mpr hmul
    linarith
  · have hhi := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hpair i c h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hsum i] at hhi
    have hmul : (((A.bundle h ∩ S.sets i).card : ℝ) - d) * (k : ℝ) ≤ ((S.sets i).card : ℝ) := by
      nlinarith
    have hdiv : ((A.bundle h ∩ S.sets i).card : ℝ) - d ≤ ((S.sets i).card : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hkpos).mpr hmul
    linarith

/-- `DISC(n, k) ≤ CD(n, k)` for every `n` and `k ≥ 1` (`main.tex:430`, Manurangsi–Suksompong
2022, Theorem 3.1). -/
theorem disc_le_cd {n k : ℕ} (hk : 0 < k) : disc n k ≤ cd n k := by
  refine le_sInf ?_
  rintro d ⟨d₀, rfl, hd₀⟩
  refine sInf_le ?_
  refine ⟨(d₀ : ℝ≥0), by simp, fun m T ↦ ?_⟩
  obtain ⟨A, hA⟩ := hd₀ m T.toBinaryValuation
  exact ⟨completeAllocToColoring hA.1, by simpa using hA.hasDiscrepancy_of_toBinaryValuation hk⟩

end Papers.arxiv_2502_10516
