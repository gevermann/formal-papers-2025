module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Approximately Bisubmodular Regret Minimization in Billboard and Social Media Advertising",
   arXiv:2510.09084v1, https://arxiv.org/abs/2510.09084v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximately Bisubmodular Regret Minimization (`arXiv:2510.09084`)

This module defines the mathematical models, set/biset properties, Lovász extension, combined
influence model, regret function, and multi-advertiser allocation problem from Section 2 of
Dildar Ali, Suman Banerjee, and Yamuna Prasad, *"Approximately Bisubmodular Regret Minimization
in Billboard and Social Media Advertising"* (`arXiv:2510.09084`,
`main.tex`).

## Main definitions

* `IsApproxSubmodular`, `IsNormalizedBiset`, `IsNonnegBiset`, `IsMonotoneBiset`,
  `IsAntitoneBiset`, `IsOrthantWiseBisubmodular`, `IsApproxBisubmodular`:
  set and biset function properties (Section 2.1,
  Definition `Def:epsilon-approximate-bisubmodular`).
* `lovaszExtension`, `shiftedLovaszExtension`, `lovaszSubgradient`:
  the Lovász extension and greedy vector on `EuclideanSpace ℝ (Fin d)` (Section 2.2).
* `BillboardModel`, `BillboardModel.userInfluence`, `BillboardModel.influence`:
  billboard slot influence model (Section 2.3, Definition `Def:1`, Equation `Eq:1`).
* `UndirectedICModel`, `UndirectedICModel.influence`:
  undirected Independent Cascade social-network model bridging to
  `Cslib.GameTheory.Network.IndependentCascadeModel` (Section 2.4, Definition `Def:2`).
* `CombinedInfluenceModel`, `CombinedInfluenceModel.interaction`,
  `CombinedInfluenceModel.influence`:
  interaction effect `Ψ(S, P)` and combined influence `Φ(S, P)` (Section 2.5,
  Definitions `Def:CIM` and `Def:Interaction_Effect`).
* `Advertiser`, `RegretParams`, `advertiserRegret`, `Allocation`, `Allocation.IsFeasible`,
  `totalRegret`, `IsOptimalAllocation`:
  regret model, feasible allocations, total regret, and optimal allocation problem
  (Sections 2.6–2.7, Definitions `Def:Combine_Regret_Model`, `Def:FA`, `Def:Total_Regret`,
  and `Def:Problem_Definition`).
-/

public section

namespace Papers.arxiv_2510_09084

open Cslib.Algorithms.Lean.Submodular Cslib.GameTheory.Network

/-! ## Section 2.1: Set Functions and Biset Functions -/

section SetAndBiset

variable {α β : Type*}

/-- Diminishing-returns submodularity on finite subsets `Finset α → ℝ`
(`main.tex:179`). -/
@[expose] def IsDiminishingReturns [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ ⦃A B : Finset α⦄ (s : α), A ⊆ B → s ∉ B → f (insert s A) - f A ≥ f (insert s B) - f B

/-- Equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and the
diminishing-returns condition in `main.tex:179`. -/
theorem isSubmodular_iff_isDiminishingReturns [DecidableEq α] (f : Finset α → ℝ) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular f ↔ IsDiminishingReturns f := by
  rw [isSubmodular_iff_insert_add_le]
  constructor
  · intro h A B s hAB hs
    have := h s hAB hs
    linarith
  · intro h A B s hAB hs
    have := h s hAB hs
    linarith

/-- Equivalence between `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
`TauCeti.IsSubmodular` for real-valued functions on `Finset α`. -/
theorem cslib_isSubmodular_iff_tauCeti [DecidableEq α] (f : Finset α → ℝ) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular f ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  rfl

/-- A set function `f : Finset α → ℝ` is `ε`-approximately submodular (`ε ≥ 0`) if
adding `s ∉ B` to `A ⊆ B` loses at most `ε` relative to `B`. -/
def IsApproxSubmodular [DecidableEq α] (f : Finset α → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    ∀ ⦃A B : Finset α⦄ (s : α), A ⊆ B → s ∉ B →
      f (insert s A) - f A ≥ f (insert s B) - f B - ε

/-- Non-negativity of the error parameter in `IsApproxSubmodular`. -/
theorem IsApproxSubmodular.nonneg [DecidableEq α] {f : Finset α → ℝ} {ε : ℝ}
    (hf : IsApproxSubmodular f ε) : 0 ≤ ε := hf.1

/-- Diminishing-returns inequality for `IsApproxSubmodular`. -/
theorem IsApproxSubmodular.marginal_ge [DecidableEq α] {f : Finset α → ℝ} {ε : ℝ}
    (hf : IsApproxSubmodular f ε) ⦃A B : Finset α⦄ (s : α) (hAB : A ⊆ B) (hs : s ∉ B) :
    f (insert s A) - f A ≥ f (insert s B) - f B - ε :=
  hf.2 s hAB hs

/-- Constructor for `IsApproxSubmodular`. -/
theorem isApproxSubmodular_mk [DecidableEq α] {f : Finset α → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ⦃A B : Finset α⦄ (s : α), A ⊆ B → s ∉ B →
      f (insert s A) - f A ≥ f (insert s B) - f B - ε) :
    IsApproxSubmodular f ε := ⟨hε, h⟩

/-- A biset function `f : Finset α → Finset β → ℝ` is normalized if `f ∅ ∅ = 0`
(`main.tex:179`). -/
@[expose] def IsNormalizedBiset (f : Finset α → Finset β → ℝ) : Prop :=
  f ∅ ∅ = 0

/-- A biset function `f : Finset α → Finset β → ℝ` is non-negative if `0 ≤ f S P`
for all `S, P`. -/
@[expose] def IsNonnegBiset (f : Finset α → Finset β → ℝ) : Prop :=
  ∀ S P, 0 ≤ f S P

/-- A biset function `f : Finset α → Finset β → ℝ` is monotone (non-decreasing) in
both arguments (`main.tex:179`). -/
@[expose] def IsMonotoneBiset (f : Finset α → Finset β → ℝ) : Prop :=
  ∀ ⦃S₁ S₂ : Finset α⦄ ⦃P₁ P₂ : Finset β⦄, S₁ ⊆ S₂ → P₁ ⊆ P₂ → f S₁ P₁ ≤ f S₂ P₂

/-- A biset function `f : Finset α → Finset β → ℝ` is monotonically non-increasing
(antitone) in both arguments (`main.tex:335`, `main.tex:528`, `main.tex:595`). -/
@[expose] def IsAntitoneBiset (f : Finset α → Finset β → ℝ) : Prop :=
  ∀ ⦃S₁ S₂ : Finset α⦄ ⦃P₁ P₂ : Finset β⦄, S₁ ⊆ S₂ → P₁ ⊆ P₂ → f S₂ P₂ ≤ f S₁ P₁

/-- Coordinate-wise (orthant-wise) bisubmodularity as proved in
Proposition `Prop:OrthantWiseBisubmodular` (`main.tex:253-261`): `f (·, P)` is submodular for
every fixed `P`, and `f (S, ·)` is submodular for every fixed `S`. -/
@[expose] def IsOrthantWiseBisubmodular [DecidableEq α] [DecidableEq β]
    (f : Finset α → Finset β → ℝ) : Prop :=
  (∀ P, Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S ↦ f S P)) ∧
    (∀ S, Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun P ↦ f S P))

/-- Definition `Def:epsilon-approximate-bisubmodular` (`main.tex:181-191`):
a biset function `f : Finset α → Finset β → ℝ` is `ε`-approximately bisubmodular (`ε ≥ 0`)
if for all `X₁ ⊆ X₁'`, `X₂ ⊆ X₂'`, `x ∉ X₁'`, and `y ∉ X₂'`,
`f (insert x X₁) X₂ - f X₁ X₂ ≥ f (insert x X₁') X₂' - f X₁' X₂' - ε` and
`f X₁ (insert y X₂) - f X₁ X₂ ≥ f X₁' (insert y X₂') - f X₁' X₂' - ε`. -/
def IsApproxBisubmodular [DecidableEq α] [DecidableEq β]
    (f : Finset α → Finset β → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    (∀ ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (x : α),
      X₁ ⊆ X₁' → X₂ ⊆ X₂' → x ∉ X₁' →
      f (insert x X₁) X₂ - f X₁ X₂ ≥ f (insert x X₁') X₂' - f X₁' X₂' - ε) ∧
    (∀ ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (y : β),
      X₁ ⊆ X₁' → X₂ ⊆ X₂' → y ∉ X₂' →
      f X₁ (insert y X₂) - f X₁ X₂ ≥ f X₁' (insert y X₂') - f X₁' X₂' - ε)

/-- Constructor for `IsApproxBisubmodular`. -/
theorem isApproxBisubmodular_mk [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (x : α),
      X₁ ⊆ X₁' → X₂ ⊆ X₂' → x ∉ X₁' →
      f (insert x X₁) X₂ - f X₁ X₂ ≥ f (insert x X₁') X₂' - f X₁' X₂' - ε)
    (h₂ : ∀ ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (y : β),
      X₁ ⊆ X₁' → X₂ ⊆ X₂' → y ∉ X₂' →
      f X₁ (insert y X₂) - f X₁ X₂ ≥ f X₁' (insert y X₂') - f X₁' X₂' - ε) :
    IsApproxBisubmodular f ε := ⟨hε, h₁, h₂⟩

/-- Non-negativity of `ε` in `IsApproxBisubmodular`. -/
theorem IsApproxBisubmodular.nonneg [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ} {ε : ℝ}
    (hf : IsApproxBisubmodular f ε) : 0 ≤ ε := hf.1

/-- First-coordinate diminishing-returns inequality for `IsApproxBisubmodular`. -/
theorem IsApproxBisubmodular.marginal_left [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ} {ε : ℝ}
    (hf : IsApproxBisubmodular f ε) ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (x : α)
    (h₁ : X₁ ⊆ X₁') (h₂ : X₂ ⊆ X₂') (hx : x ∉ X₁') :
    f (insert x X₁) X₂ - f X₁ X₂ ≥ f (insert x X₁') X₂' - f X₁' X₂' - ε :=
  hf.2.1 x h₁ h₂ hx

/-- Second-coordinate diminishing-returns inequality for `IsApproxBisubmodular`. -/
theorem IsApproxBisubmodular.marginal_right [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ} {ε : ℝ}
    (hf : IsApproxBisubmodular f ε) ⦃X₁ X₁' : Finset α⦄ ⦃X₂ X₂' : Finset β⦄ (y : β)
    (h₁ : X₁ ⊆ X₁') (h₂ : X₂ ⊆ X₂') (hy : y ∉ X₂') :
    f X₁ (insert y X₂) - f X₁ X₂ ≥ f X₁' (insert y X₂') - f X₁' X₂' - ε :=
  hf.2.2 y h₁ h₂ hy

/-- Convert a subset of the disjoint union `α ⊕ β` into its pair of coordinate subsets. -/
noncomputable def splitSumFinset (A : Finset (α ⊕ β)) : Finset α × Finset β :=
  (A.preimage Sum.inl Sum.inl_injective.injOn, A.preimage Sum.inr Sum.inr_injective.injOn)

/-- Combine coordinate subsets `(S, P)` into a subset of the disjoint union `α ⊕ β`. -/
def joinSumFinset [DecidableEq α] [DecidableEq β] (S : Finset α) (P : Finset β) :
    Finset (α ⊕ β) :=
  S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ P.map ⟨Sum.inr, Sum.inr_injective⟩

@[simp]
theorem splitSumFinset_empty : splitSumFinset (α := α) (β := β) ∅ = (∅, ∅) := by
  ext <;> simp [splitSumFinset]

@[simp]
theorem joinSumFinset_empty [DecidableEq α] [DecidableEq β] :
    joinSumFinset (α := α) (β := β) ∅ ∅ = ∅ := by
  simp [joinSumFinset]

@[simp]
theorem splitSumFinset_joinSumFinset [DecidableEq α] [DecidableEq β]
    (S : Finset α) (P : Finset β) :
    splitSumFinset (joinSumFinset S P) = (S, P) := by
  ext x <;> simp [splitSumFinset, joinSumFinset]

@[simp]
theorem joinSumFinset_splitSumFinset [DecidableEq α] [DecidableEq β] (A : Finset (α ⊕ β)) :
    joinSumFinset (splitSumFinset A).1 (splitSumFinset A).2 = A := by
  ext z
  cases z <;> simp [splitSumFinset, joinSumFinset]

theorem joinSumFinset_mono [DecidableEq α] [DecidableEq β]
    {S₁ S₂ : Finset α} {P₁ P₂ : Finset β}
    (hS : S₁ ⊆ S₂) (hP : P₁ ⊆ P₂) : joinSumFinset S₁ P₁ ⊆ joinSumFinset S₂ P₂ :=
  Finset.union_subset_union (Finset.map_subset_map.mpr hS) (Finset.map_subset_map.mpr hP)

theorem splitSumFinset_insert_inl [DecidableEq α] [DecidableEq β]
    (x : α) (A : Finset (α ⊕ β)) :
    splitSumFinset (insert (Sum.inl x) A) =
      (insert x (splitSumFinset A).1, (splitSumFinset A).2) := by
  ext z <;> simp [splitSumFinset]

theorem splitSumFinset_insert_inr [DecidableEq α] [DecidableEq β]
    (y : β) (A : Finset (α ⊕ β)) :
    splitSumFinset (insert (Sum.inr y) A) =
      ((splitSumFinset A).1, insert y (splitSumFinset A).2) := by
  ext z <;> simp [splitSumFinset]

/-- View a biset function `f : Finset α → Finset β → ℝ` as a set function on `Finset (α ⊕ β)`. -/
noncomputable def uncurrySum (f : Finset α → Finset β → ℝ) (A : Finset (α ⊕ β)) : ℝ :=
  f (splitSumFinset A).1 (splitSumFinset A).2

@[simp]
theorem uncurrySum_joinSumFinset [DecidableEq α] [DecidableEq β]
    (f : Finset α → Finset β → ℝ) (S : Finset α) (P : Finset β) :
    uncurrySum f (joinSumFinset S P) = f S P := by
  simp [uncurrySum]

/-- `IsApproxBisubmodular f ε` is equivalent to `IsApproxSubmodular (uncurrySum f) ε`
on the disjoint union `α ⊕ β`. -/
theorem isApproxBisubmodular_iff_uncurrySum [DecidableEq α] [DecidableEq β]
    (f : Finset α → Finset β → ℝ) (ε : ℝ) :
    IsApproxBisubmodular f ε ↔ IsApproxSubmodular (uncurrySum f) ε := by
  constructor
  · rintro ⟨hε, h₁, h₂⟩
    refine ⟨hε, fun A B e hAB he ↦ ?_⟩
    have h1 : (splitSumFinset A).1 ⊆ (splitSumFinset B).1 := fun x hx ↦ by
      simp only [splitSumFinset, Finset.mem_preimage] at hx ⊢
      exact hAB hx
    have h2 : (splitSumFinset A).2 ⊆ (splitSumFinset B).2 := fun y hy ↦ by
      simp only [splitSumFinset, Finset.mem_preimage] at hy ⊢
      exact hAB hy
    cases e with
    | inl x =>
      have hx : x ∉ (splitSumFinset B).1 := by
        simpa [splitSumFinset] using he
      simpa only [uncurrySum, splitSumFinset_insert_inl] using h₁ x h1 h2 hx
    | inr y =>
      have hy : y ∉ (splitSumFinset B).2 := by
        simpa [splitSumFinset] using he
      simpa only [uncurrySum, splitSumFinset_insert_inr] using h₂ y h1 h2 hy
  · rintro ⟨hε, h⟩
    refine ⟨hε, fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_, fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_⟩
    · have hnot : Sum.inl x ∉ joinSumFinset X₁' X₂' := by
        simpa [joinSumFinset] using hx
      have hstep := h (Sum.inl x) (joinSumFinset_mono h₁ h₂) hnot
      simpa only [uncurrySum, splitSumFinset_insert_inl, splitSumFinset_joinSumFinset] using hstep
    · have hnot : Sum.inr y ∉ joinSumFinset X₁' X₂' := by
        simpa [joinSumFinset] using hy
      have hstep := h (Sum.inr y) (joinSumFinset_mono h₁ h₂) hnot
      simpa only [uncurrySum, splitSumFinset_insert_inr, splitSumFinset_joinSumFinset] using hstep

/-- Exact (`ε = 0`) approximate bisubmodularity implies orthant-wise bisubmodularity. -/
theorem IsApproxBisubmodular.isOrthantWise [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ}
    (hf : IsApproxBisubmodular f 0) : IsOrthantWiseBisubmodular f := by
  refine ⟨fun P ↦ (isSubmodular_iff_isDiminishingReturns _).mpr ?_,
    fun S ↦ (isSubmodular_iff_isDiminishingReturns _).mpr ?_⟩
  · intro A B x hAB hx
    simpa only [sub_zero] using hf.2.1 x hAB Finset.Subset.rfl hx
  · intro A B y hAB hy
    simpa only [sub_zero] using hf.2.2 y Finset.Subset.rfl hAB hy

/-- Sum of two approximately bisubmodular functions has additive error equal to the sum
of their errors. -/
theorem IsApproxBisubmodular.add [DecidableEq α] [DecidableEq β]
    {f g : Finset α → Finset β → ℝ} {ε₁ ε₂ : ℝ}
    (hf : IsApproxBisubmodular f ε₁) (hg : IsApproxBisubmodular g ε₂) :
    IsApproxBisubmodular (fun S P ↦ f S P + g S P) (ε₁ + ε₂) := by
  refine ⟨add_nonneg hf.1 hg.1, fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_,
    fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_⟩
  · have h1 := hf.2.1 x h₁ h₂ hx
    have h2 := hg.2.1 x h₁ h₂ hx
    linarith
  · have h1 := hf.2.2 y h₁ h₂ hy
    have h2 := hg.2.2 y h₁ h₂ hy
    linarith

/-- Increasing the approximation error preserves `IsApproxBisubmodular`. -/
theorem IsApproxBisubmodular.mono_eps [DecidableEq α] [DecidableEq β]
    {f : Finset α → Finset β → ℝ} {ε₁ ε₂ : ℝ}
    (hf : IsApproxBisubmodular f ε₁) (h : ε₁ ≤ ε₂) :
    IsApproxBisubmodular f ε₂ := by
  refine ⟨hf.1.trans h, fun X₁ X₁' X₂ X₂' x h₁ h₂ hx ↦ ?_,
    fun X₁ X₁' X₂ X₂' y h₁ h₂ hy ↦ ?_⟩
  · linarith [hf.2.1 x h₁ h₂ hx]
  · linarith [hf.2.2 y h₁ h₂ hy]

end SetAndBiset

/-! ## Section 2.2: Lovász Extension -/

section Lovasz

variable {d : ℕ}

/-- A permutation `σ : Equiv.Perm (Fin d)` sorts `x : EuclideanSpace ℝ (Fin d)` in
non-increasing order if `i ≤ j → x (σ j) ≤ x (σ i)`. -/
@[expose] def IsDescSort (x : EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin d)) : Prop :=
  Antitone (fun k : Fin d ↦ x (σ k))

/-- Prefix subset `S_k = {σ 0, ..., σ (k - 1)} ⊆ Fin d` determined by a permutation `σ`. -/
def permPrefix (σ : Equiv.Perm (Fin d)) (k : ℕ) : Finset (Fin d) :=
  (Finset.univ.filter fun j : Fin d ↦ j.val < k).image σ

@[simp]
theorem permPrefix_zero (σ : Equiv.Perm (Fin d)) : permPrefix σ 0 = ∅ := by
  ext i
  simp [permPrefix]

theorem permPrefix_succ (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    permPrefix σ (k.val + 1) = insert (σ k) (permPrefix σ k.val) := by
  ext i
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · exact Or.inl (congrArg σ (Fin.ext heq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨k, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

theorem mem_permPrefix_iff (σ : Equiv.Perm (Fin d)) (k : ℕ) (i : Fin d) :
    i ∈ permPrefix σ k ↔ (σ.symm i).val < k := by
  simp only [permPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · intro h
    exact ⟨σ.symm i, h, by simp⟩

theorem permPrefix_mono (σ : Equiv.Perm (Fin d)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    permPrefix σ k₁ ⊆ permPrefix σ k₂ := fun i hi ↦
  (mem_permPrefix_iff σ k₂ i).mpr (lt_of_lt_of_le ((mem_permPrefix_iff σ k₁ i).mp hi) h)

theorem apply_notMem_permPrefix (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    σ k ∉ permPrefix σ k.val := by
  rw [mem_permPrefix_iff]
  simp

@[simp]
theorem permPrefix_full (σ : Equiv.Perm (Fin d)) : permPrefix σ d = Finset.univ := by
  ext i
  rw [mem_permPrefix_iff]
  exact iff_of_true (σ.symm i).isLt (Finset.mem_univ i)

/-- Every vector `x : EuclideanSpace ℝ (Fin d)` admits a descending sorting permutation. -/
theorem exists_isDescSort (x : EuclideanSpace ℝ (Fin d)) : ∃ σ, IsDescSort x σ := by
  classical
  let σ₀ := Tuple.sort (fun i : Fin d ↦ OrderDual.toDual (x i))
  refine ⟨σ₀, fun i j hij ↦ ?_⟩
  exact Tuple.monotone_sort (fun i : Fin d ↦ OrderDual.toDual (x i)) hij

/-- Canonical choice of a descending sorting permutation for `x`. -/
noncomputable def descSort (x : EuclideanSpace ℝ (Fin d)) : Equiv.Perm (Fin d) :=
  (exists_isDescSort x).choose

/-- `descSort x` sorts the coordinates of `x` in non-increasing order. -/
theorem isDescSort_descSort (x : EuclideanSpace ℝ (Fin d)) : IsDescSort x (descSort x) :=
  (exists_isDescSort x).choose_spec

/-- Lovász extension formula evaluated along a permutation `σ`:
`∑ k : Fin d, x (σ k) * (f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val))`
(`main.tex:195-198`). -/
def lovaszAlong (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, x (σ k) * (f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val))

/-- Semantic expansion of `lovaszAlong` as a finite sum. -/
theorem lovaszAlong_eq_sum (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    lovaszAlong f σ x =
      ∑ k : Fin d, x (σ k) * (f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val)) := by
  rfl

/-- Lovász extension `f_L : ℝ^d → ℝ` for a set function `f : Finset (Fin d) → ℝ`
(Section 2.2, `main.tex:195-198`). -/
noncomputable def lovaszExtension (f : Finset (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lovaszAlong f (descSort x) x

/-- `lovaszExtension` equals `lovaszAlong` at `descSort x`. -/
theorem lovaszExtension_eq_along (f : Finset (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lovaszExtension f x = lovaszAlong f (descSort x) x := by
  rfl

/-- Shifted Lovász extension `f ∅ + f_L(x)`, agreeing with `f` on indicator vectors even when
`f ∅ ≠ 0` (such as non-negative antitone regret functions). -/
noncomputable def shiftedLovaszExtension (f : Finset (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f ∅ + lovaszExtension f x

/-- Semantic expansion of `shiftedLovaszExtension`. -/
theorem shiftedLovaszExtension_eq (f : Finset (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedLovaszExtension f x = f ∅ + lovaszExtension f x := by
  rfl

/-- Lovász greedy subgradient vector `g` at `x` along permutation `σ`:
`g (σ k) = f (permPrefix σ (k + 1)) - f (permPrefix σ k)` (`main.tex:200`, `main.tex:490-496`). -/
noncomputable def lovaszGradAlong (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
    f (permPrefix σ ((σ.symm i).val + 1)) - f (permPrefix σ (σ.symm i).val)

/-- Coordinate value of `lovaszGradAlong f σ` at `i`. -/
theorem lovaszGradAlong_apply (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    lovaszGradAlong f σ i =
      f (permPrefix σ ((σ.symm i).val + 1)) - f (permPrefix σ (σ.symm i).val) := by
  rfl

/-- Coordinate value of `lovaszGradAlong f σ` at `σ k`. -/
@[simp]
theorem lovaszGradAlong_apply_perm (f : Finset (Fin d) → ℝ) (σ : Equiv.Perm (Fin d)) (k : Fin d) :
    lovaszGradAlong f σ (σ k) =
      f (permPrefix σ (k.val + 1)) - f (permPrefix σ k.val) := by
  simp [lovaszGradAlong_apply]

/-- Canonical Lovász greedy vector at `x` using `descSort x`. -/
noncomputable def lovaszSubgradient (f : Finset (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  lovaszGradAlong f (descSort x)

/-- Semantic identity relating `lovaszSubgradient` to `lovaszGradAlong`. -/
theorem lovaszSubgradient_eq (f : Finset (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lovaszSubgradient f x = lovaszGradAlong f (descSort x) := by
  rfl

/-- Indicator vector `1_S ∈ EuclideanSpace ℝ (Fin d)` of a finite subset `S`. -/
noncomputable def indicatorVec (S : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ if i ∈ S then 1 else 0

/-- Coordinate evaluation of `indicatorVec`. -/
theorem indicatorVec_apply (S : Finset (Fin d)) (i : Fin d) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  rfl

/-- The unit hypercube `[0, 1]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1}

/-- Membership characterization of `unitCube d`. -/
theorem mem_unitCube_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  rfl

/-- Every indicator vector lies in the unit hypercube `[0, 1]^d`. -/
theorem indicatorVec_mem_unitCube (S : Finset (Fin d)) : indicatorVec S ∈ unitCube d := by
  intro i
  rw [indicatorVec_apply]
  split_ifs <;> norm_num

end Lovasz

/-! ## Section 2.3: Billboard Advertisement -/

section Billboard

/-- Billboard influence model on finite user/trajectory set `U` and billboard slot set `BS`
(Section 2.3, Definition `Def:1`, `main.tex:202-211`). -/
@[ext]
structure BillboardModel (U BS : Type*) [Fintype U] [DecidableEq BS] where
  /-- Probability `Pr(u, b) ∈ [0, 1]` that user/trajectory `u` is influenced by slot `b`. -/
  prob : U → BS → ℝ
  /-- Influence probabilities are non-negative. -/
  prob_nonneg : ∀ u b, 0 ≤ prob u b
  /-- Influence probabilities are at most `1`. -/
  prob_le_one : ∀ u b, prob u b ≤ 1

/-- Construct a `BillboardModel` from panel sizes `size(b) ≥ 0`, a normalization constant
`A > 0` with `size(b) ≤ A`, and an exposure predicate `exposes u b` (`main.tex:202`). -/
noncomputable def BillboardModel.ofPanelSize {U BS : Type*} [Fintype U] [DecidableEq BS]
    (exposes : U → BS → Prop) [∀ u b, Decidable (exposes u b)]
    (size : BS → ℝ) (A : ℝ) (hA : 0 < A)
    (hsize_nonneg : ∀ b, 0 ≤ size b) (hsize_le : ∀ b, size b ≤ A) :
    BillboardModel U BS where
  prob u b := if exposes u b then size b / A else 0
  prob_nonneg u b := by
    split_ifs
    · exact div_nonneg (hsize_nonneg b) hA.le
    · exact le_rfl
  prob_le_one u b := by
    split_ifs
    · exact (div_le_one hA).mpr (hsize_le b)
    · exact zero_le_one

/-- Probability `φ_u(S) = 1 - ∏_{b ∈ S} (1 - Pr(u, b))` that user `u` is influenced by
at least one billboard slot in `S` (`main.tex:208`, `main.tex:287`). -/
def BillboardModel.userInfluence {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (u : U) (S : Finset BS) : ℝ :=
  1 - ∏ b ∈ S, (1 - M.prob u b)

/-- Total expected billboard influence `I(S) = ∑_{u ∈ U} (1 - ∏_{b ∈ S} (1 - Pr(u, b)))`
(Definition `Def:1`, Equation `Eq:1`, `main.tex:204-211`). -/
def BillboardModel.influence {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (S : Finset BS) : ℝ :=
  ∑ u : U, M.userInfluence u S

@[simp]
theorem BillboardModel.userInfluence_empty {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (u : U) : M.userInfluence u ∅ = 0 := by
  simp [BillboardModel.userInfluence]

@[simp]
theorem BillboardModel.influence_empty {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) : M.influence ∅ = 0 := by
  simp [BillboardModel.influence]

/-- Formula for `BillboardModel.userInfluence`. -/
theorem BillboardModel.userInfluence_eq {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (u : U) (S : Finset BS) :
    M.userInfluence u S = 1 - ∏ b ∈ S, (1 - M.prob u b) := by
  rfl

/-- Marginal billboard influence on a single user `u` when adding `b ∉ S`. -/
theorem BillboardModel.userInfluence_insert_sub {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (u : U) {S : Finset BS} {b : BS} (hb : b ∉ S) :
    M.userInfluence u (insert b S) - M.userInfluence u S =
      M.prob u b * ∏ c ∈ S, (1 - M.prob u c) := by
  simp only [BillboardModel.userInfluence, Finset.prod_insert hb]
  ring

/-- Formula for `BillboardModel.influence` as a sum over users. -/
theorem BillboardModel.influence_eq_sum {U BS : Type*} [Fintype U] [DecidableEq BS]
    (M : BillboardModel U BS) (S : Finset BS) :
    M.influence S = ∑ u : U, M.userInfluence u S := by
  rfl

end Billboard

/-! ## Section 2.4: Social Network Advertisement (Independent Cascade Model) -/

section SocialNetwork

/-- Undirected weighted social network under the Independent Cascade Model
(Section 2.4, Definition `Def:2`, `main.tex:217-228`), bridging directly to
`Cslib.GameTheory.Network.IndependentCascadeModel`. -/
@[ext]
structure UndirectedICModel (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying undirected social graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Decidability of adjacency in `graph`. -/
  decAdj : DecidableRel graph.Adj
  /-- Symmetric edge influence probability `W(u, v)` with `W(u, v) ∈ (0, 1]` on edges
  and `W(u, v) = 0` on non-edges (`main.tex:218-222`). -/
  weight : V → V → ℝ
  /-- Edge probabilities are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Edge probabilities are strictly positive on edges of `graph`. -/
  weight_pos_of_adj : ∀ u v, graph.Adj u v → 0 < weight u v
  /-- Edge probabilities are at most `1`. -/
  weight_le_one : ∀ u v, weight u v ≤ 1
  /-- Edge probabilities vanish on non-edges. -/
  weight_eq_zero_of_not_adj : ∀ u v, ¬ graph.Adj u v → weight u v = 0

attribute [instance] UndirectedICModel.decAdj

/-- View an undirected `SimpleGraph V` as its symmetric `Digraph V`. -/
@[expose] def UndirectedICModel.toDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) : Digraph V :=
  ⟨M.graph.Adj⟩

/-- Decidability of adjacency in the symmetric digraph associated with an `UndirectedICModel`. -/
local instance instDecidableRelToDigraphAdj {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) : DecidableRel M.toDigraph.Adj :=
  M.decAdj

/-- Non-negativity of edge weights in `UndirectedICModel`. -/
theorem UndirectedICModel.weight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) (u v : V) : 0 ≤ M.weight u v := by
  by_cases h : M.graph.Adj u v
  · exact (M.weight_pos_of_adj u v h).le
  · rw [M.weight_eq_zero_of_not_adj u v h]

/-- Canonical embedding of `UndirectedICModel` into
`Cslib.GameTheory.Network.IndependentCascadeModel`. -/
def UndirectedICModel.toIC {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) : IndependentCascadeModel M.toDigraph where
  edgeProb := M.weight
  edgeProb_nonneg := M.weight_nonneg
  edgeProb_le_one := M.weight_le_one
  edgeProb_eq_zero_of_not_adj u v h := M.weight_eq_zero_of_not_adj u v h

/-- Expected social-network influence `I^G(P)` under the Independent Cascade Model
(`main.tex:224-228`), defined directly via `IndependentCascadeModel.influence`. -/
noncomputable def UndirectedICModel.influence {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) (P : Finset V) : ℝ :=
  @IndependentCascadeModel.influence V _ _ M.toDigraph M.decAdj M.toIC P

@[simp]
theorem UndirectedICModel.influence_empty {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) : M.influence ∅ = 0 :=
  @IndependentCascadeModel.influence_empty V _ _ M.toDigraph M.decAdj M.toIC

/-- Empty social network model on an arbitrary finite vertex type `V` (zero edges). -/
def UndirectedICModel.empty (V : Type*) [Fintype V] [DecidableEq V] : UndirectedICModel V where
  graph := ⊥
  decAdj _ _ := isFalse id
  weight _ _ := 0
  weight_symm _ _ := rfl
  weight_pos_of_adj _ _ h := False.elim h
  weight_le_one _ _ := zero_le_one
  weight_eq_zero_of_not_adj _ _ _ := rfl

/-- Monotonicity of `UndirectedICModel.influence`, directly inherited from
`Cslib.GameTheory.Network.IndependentCascadeModel.monotone_influence`. -/
theorem UndirectedICModel.monotone_influence {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) : Monotone M.influence :=
  @IndependentCascadeModel.monotone_influence V _ _ M.toDigraph M.decAdj M.toIC

/-- Submodularity of `UndirectedICModel.influence`, directly inherited from
`Cslib.GameTheory.Network.IndependentCascadeModel.isSubmodular_influence`. -/
theorem UndirectedICModel.isSubmodular_influence {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence :=
  @IndependentCascadeModel.isSubmodular_influence V _ _ M.toDigraph M.decAdj M.toIC

/-- Non-negativity of `UndirectedICModel.influence`. -/
theorem UndirectedICModel.influence_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (M : UndirectedICModel V) (P : Finset V) : 0 ≤ M.influence P := by
  have h0 : 0 ≤ M.influence ∅ := by simp
  exact h0.trans (M.monotone_influence (Finset.empty_subset P))

end SocialNetwork

/-! ## Section 2.5: Combined Influence Model and Interaction Effect -/

section CombinedInfluence

/-- Combined billboard and social-network influence model
(Section 2.5, Definitions `Def:CIM` and `Def:Interaction_Effect`, `main.tex:230-251`). -/
@[ext]
structure CombinedInfluenceModel (U BS V : Type*)
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V] where
  /-- Billboard slot influence component `I(S)`. -/
  billboard : BillboardModel U BS
  /-- Social-network Independent Cascade component `I^G(P)`. -/
  social : UndirectedICModel V
  /-- Interaction strength parameter `ρ ∈ [0, 1]` (`main.tex:250`). -/
  rho : ℝ
  /-- `0 ≤ ρ`. -/
  rho_nonneg : 0 ≤ rho
  /-- `ρ ≤ 1`. -/
  rho_le_one : rho ≤ 1
  /-- Activation probability `Pr'(u, v) ∈ [0, 1]` that user `u` is activated by seed `v`
  (`main.tex:250`). -/
  actProb : U → V → ℝ
  /-- Activation probabilities are non-negative. -/
  actProb_nonneg : ∀ u v, 0 ≤ actProb u v
  /-- Activation probabilities are at most `1`. -/
  actProb_le_one : ∀ u v, actProb u v ≤ 1

/-- Additive social-activation term `θ_u(P) = ∑_{v ∈ P} Pr'(u, v)` (`main.tex:287`). -/
def CombinedInfluenceModel.userSeedSum {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (u : U) (P : Finset V) : ℝ :=
  ∑ v ∈ P, M.actProb u v

/-- Formula for `CombinedInfluenceModel.userSeedSum`. -/
theorem CombinedInfluenceModel.userSeedSum_eq {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (u : U) (P : Finset V) :
    M.userSeedSum u P = ∑ v ∈ P, M.actProb u v := by
  rfl

/-- Interaction effect
`Ψ(S, P) = ρ · ∑_{u ∈ U} (1 - ∏_{b ∈ S} (1 - Pr(u, b))) · ∑_{v ∈ P} Pr'(u, v)`
(Definition `Def:Interaction_Effect`, `main.tex:242-251`). -/
def CombinedInfluenceModel.interaction {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (S : Finset BS) (P : Finset V) : ℝ :=
  M.rho * ∑ u : U, M.billboard.userInfluence u S * M.userSeedSum u P

/-- Formula for `CombinedInfluenceModel.interaction`. -/
theorem CombinedInfluenceModel.interaction_eq {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (S : Finset BS) (P : Finset V) :
    M.interaction S P = M.rho * ∑ u : U, M.billboard.userInfluence u S * M.userSeedSum u P := by
  rfl

/-- Combined influence `Φ(S, P) = I(S) + I^G(P) + Ψ(S, P)`
(Definition `Def:CIM`, Equation `Eq:CIM`, `main.tex:233-239`). -/
noncomputable def CombinedInfluenceModel.influence {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (S : Finset BS) (P : Finset V) : ℝ :=
  M.billboard.influence S + M.social.influence P + M.interaction S P

/-- Decomposition of `CombinedInfluenceModel.influence`. -/
theorem CombinedInfluenceModel.influence_eq {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (S : Finset BS) (P : Finset V) :
    M.influence S P = M.billboard.influence S + M.social.influence P + M.interaction S P := by
  rfl

@[simp]
theorem CombinedInfluenceModel.interaction_empty_left {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (P : Finset V) : M.interaction ∅ P = 0 := by
  simp [CombinedInfluenceModel.interaction]

@[simp]
theorem CombinedInfluenceModel.interaction_empty_right {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) (S : Finset BS) : M.interaction S ∅ = 0 := by
  simp [CombinedInfluenceModel.interaction, CombinedInfluenceModel.userSeedSum]

@[simp]
theorem CombinedInfluenceModel.influence_empty {U BS V : Type*}
    [Fintype U] [DecidableEq BS] [Fintype V] [DecidableEq V]
    (M : CombinedInfluenceModel U BS V) : M.influence ∅ ∅ = 0 := by
  simp [CombinedInfluenceModel.influence]

end CombinedInfluence

/-! ## Sections 2.6–2.7: Regret Model, Feasible Allocations, and Optimization Problem -/

section RegretAndAllocation

/-- An advertiser's campaign proposal `(σ_i, K_i)` with positive influence demand `σ_i > 0`
and non-negative payment `K_i ≥ 0` (`main.tex:320`, `main.tex:331`). -/
@[ext]
structure Advertiser where
  /-- Required influence demand `σ_i > 0`. -/
  demand : ℝ
  /-- Positivity of influence demand (guarding division in `Def:Combine_Regret_Model`). -/
  demand_pos : 0 < demand
  /-- Payment / budget `K_i ≥ 0`. -/
  payment : ℝ
  /-- Non-negativity of payment. -/
  payment_nonneg : 0 ≤ payment

/-- Penalty parameters `γ, δ ∈ [0, 1]` of the regret model
(Definition `Def:Combine_Regret_Model`, `main.tex:331`). -/
@[ext]
structure RegretParams where
  /-- Unsatisfied-demand penalty coefficient `γ ∈ [0, 1]`. -/
  gamma : ℝ
  /-- `0 ≤ γ`. -/
  gamma_nonneg : 0 ≤ gamma
  /-- `γ ≤ 1`. -/
  gamma_le_one : gamma ≤ 1
  /-- Cardinality penalty coefficient `δ ∈ [0, 1]`. -/
  delta : ℝ
  /-- `0 ≤ δ`. -/
  delta_nonneg : 0 ≤ delta
  /-- `δ ≤ 1`. -/
  delta_le_one : delta ≤ 1

/-- Individual advertiser regret
`R(S, P) = K · (1 - γ · min(Φ(S, P), σ) / σ) + δ · log(1 + |S| + |P|)`
(Definition `Def:Combine_Regret_Model`, `main.tex:322-332`). -/
noncomputable def advertiserRegret {BS V : Type*}
    (Φ : Finset BS → Finset V → ℝ) (p : RegretParams) (a : Advertiser)
    (S : Finset BS) (P : Finset V) : ℝ :=
  a.payment * (1 - p.gamma * (min (Φ S P) a.demand / a.demand)) +
    p.delta * Real.log (1 + (S.card : ℝ) + (P.card : ℝ))

/-- Formula for `advertiserRegret`. -/
theorem advertiserRegret_eq {BS V : Type*}
    (Φ : Finset BS → Finset V → ℝ) (p : RegretParams) (a : Advertiser)
    (S : Finset BS) (P : Finset V) :
    advertiserRegret Φ p a S P =
      a.payment * (1 - p.gamma * (min (Φ S P) a.demand / a.demand)) +
        p.delta * Real.log (1 + (S.card : ℝ) + (P.card : ℝ)) := by
  rfl

/-- An allocation `L = {(S_i, P_i)}_{i ∈ A}` assigning billboard slots and seed nodes
to each advertiser (`main.tex:320`, `main.tex:353`). -/
@[ext]
structure Allocation (A BS V : Type*) where
  /-- Billboard slots assigned to each advertiser. -/
  slots : A → Finset BS
  /-- Social-network seed nodes assigned to each advertiser. -/
  seeds : A → Finset V

/-- Definition `Def:FA` (`main.tex:355-357`): an allocation is feasible if distinct
advertisers receive pairwise disjoint billboard slots and pairwise disjoint seed nodes. -/
@[expose] def Allocation.IsFeasible {A BS V : Type*} (L : Allocation A BS V) : Prop :=
  (∀ i j, i ≠ j → Disjoint (L.slots i) (L.slots j)) ∧
    (∀ i j, i ≠ j → Disjoint (L.seeds i) (L.seeds j))

/-- The empty allocation assigning `∅` slots and `∅` seeds to every advertiser. -/
def Allocation.empty (A BS V : Type*) : Allocation A BS V where
  slots _ := ∅
  seeds _ := ∅

/-- The empty allocation is always feasible. -/
theorem Allocation.isFeasible_empty (A BS V : Type*) :
    (Allocation.empty A BS V).IsFeasible :=
  ⟨fun _ _ _ ↦ Finset.disjoint_empty_left _, fun _ _ _ ↦ Finset.disjoint_empty_left _⟩

/-- Definition `Def:Total_Regret` (`main.tex:362-367`): total regret
`R(L) = ∑_{i ∈ A} R(S_i, P_i)` across all advertisers. -/
noncomputable def totalRegret {A BS V : Type*} [Fintype A]
    (Φ : Finset BS → Finset V → ℝ) (p : RegretParams) (adv : A → Advertiser)
    (L : Allocation A BS V) : ℝ :=
  ∑ i : A, advertiserRegret Φ p (adv i) (L.slots i) (L.seeds i)

/-- Formula for `totalRegret`. -/
theorem totalRegret_eq_sum {A BS V : Type*} [Fintype A]
    (Φ : Finset BS → Finset V → ℝ) (p : RegretParams) (adv : A → Advertiser)
    (L : Allocation A BS V) :
    totalRegret Φ p adv L = ∑ i : A, advertiserRegret Φ p (adv i) (L.slots i) (L.seeds i) := by
  rfl

/-- Definition `Def:Problem_Definition` (`main.tex:370-375`): `L` is an optimal allocation
for the Regret Minimization Problem if it is feasible and minimizes `totalRegret` over all
feasible allocations. -/
@[expose] def IsOptimalAllocation {A BS V : Type*} [Fintype A]
    (Φ : Finset BS → Finset V → ℝ) (p : RegretParams) (adv : A → Advertiser)
    (L : Allocation A BS V) : Prop :=
  L.IsFeasible ∧ ∀ L' : Allocation A BS V, L'.IsFeasible →
    totalRegret Φ p adv L ≤ totalRegret Φ p adv L'

end RegretAndAllocation

end Papers.arxiv_2510_09084
