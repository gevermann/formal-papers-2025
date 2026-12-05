module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, Markus Frohme, "Deconstructing
   Subset Construction -- Reducing While Determinizing", arXiv:2505.10319,
   https://arxiv.org/abs/2505.10319. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Antichain
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Minimal
public import Papers.arxiv_2505_10319.Automata

import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet

/-!
# Join-Semilattices, Convexity Closures, Antichains, and Convex Lattices

Formalizes Section 2.3 (Semilattice, Convexity, Antichain; `main.tex:205-232`) and the algebraic
foundations and data-structure operations of Section 4.1 (CCL -- Convexity Closure Lattice;
`main.tex:399-435`) of John Nicol and Markus Frohme, *Deconstructing Subset Construction --
Reducing While Determinizing* (`arXiv:2505.10319`).

## Main definitions

* `Papers.arxiv_2505_10319.IsJoinSubsemilattice`: predicate for a subset closed under join `⊔`.
* `Papers.arxiv_2505_10319.convexityClosure`: the order-convex closure of a set in a preorder.
* `Papers.arxiv_2505_10319.minimalElements`: the set of minimal elements of a set `Y`.
* `Papers.arxiv_2505_10319.ConvexLattice`: finite antichain + greatest-element representation of
  a convex powerset sub-semilattice (`main.tex:223-231, 419-445`), with `singleton`, `interval`,
  `covers`, and `merge`.

## Main results

* `Papers.arxiv_2505_10319.ordConnected_convexityClosure` and
  `Papers.arxiv_2505_10319.convexityClosure_minimal`: `convexityClosure` is the least
  order-convex (`Set.OrdConnected`) superset.
* `Papers.arxiv_2505_10319.IsJoinSubsemilattice.convexityClosure`: the convexity closure of a
  join-subsemilattice is a join-subsemilattice (`main.tex:221`).
* `Papers.arxiv_2505_10319.isAntichain_minimalElements`: minimal elements form an antichain
  (`main.tex:231`).
* `Papers.arxiv_2505_10319.mem_convexityClosure_iff_exists_minimal_and_subset_sUnion`: efficient
  membership test for finite powerset join-subsemilattices via minimal antichain + greatest element
  (`main.tex:223-228`).
* `Papers.arxiv_2505_10319.exampleL1_convexityClosure`: exact verification of the paper's
  running example `L₁` on `{1, ..., 5}` (`main.tex:219-221, 229-230`).
* `Papers.arxiv_2505_10319.metastateLang_union_eq_of_eq` (Eq. (1), `main.tex:405`),
  `Papers.arxiv_2505_10319.metastateLang_eq_of_subset_union` (Eq. (2), `main.tex:412`), and
  `Papers.arxiv_2505_10319.metastateLang_eq_of_mem_convexityClosure` (`main.tex:416`).
* `Papers.arxiv_2505_10319.ConvexLattice.merge_lang_sound`,
  `Papers.arxiv_2505_10319.ConvexLattice.covers_merge_of_left`,
  `Papers.arxiv_2505_10319.ConvexLattice.covers_merge_of_right`, and
  `Papers.arxiv_2505_10319.ConvexLattice.merge_comparisons_le` (`main.tex:426-435`).
-/

public section

namespace Papers.arxiv_2505_10319

open Cslib.Automata

section OrderConvexity

variable {α : Type*}

/-- A subset `M` of a join-semilattice is a join-subsemilattice iff it is closed under `⊔`
(`main.tex:210-211`). -/
@[expose]
def IsJoinSubsemilattice [SemilatticeSup α] (M : Set α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ M → y ∈ M → x ⊔ y ∈ M

/-- The convexity closure of a set `M` in a preorder (`main.tex:217-218`):
all elements sandwiched between two elements of `M`. -/
@[expose]
def convexityClosure [Preorder α] (M : Set α) : Set α :=
  {y | ∃ x ∈ M, ∃ z ∈ M, x ≤ y ∧ y ≤ z}

/-- The set of minimal elements of a set `Y` in a preorder (`main.tex:226`). -/
@[expose]
def minimalElements [LE α] (Y : Set α) : Set α :=
  {m | Minimal (· ∈ Y) m}

/-- Membership characterization for `convexityClosure`. -/
theorem mem_convexityClosure_iff [Preorder α] {M : Set α} {y : α} :
    y ∈ convexityClosure M ↔ ∃ x ∈ M, ∃ z ∈ M, x ≤ y ∧ y ≤ z :=
  Iff.rfl

/-- Every set is contained in its convexity closure. -/
theorem subset_convexityClosure [Preorder α] (M : Set α) : M ⊆ convexityClosure M :=
  fun x hx ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩

/-- `convexityClosure M` is order-convex (`Set.OrdConnected`, `main.tex:212, 218`). -/
theorem ordConnected_convexityClosure [Preorder α] (M : Set α) :
    (convexityClosure M).OrdConnected := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ w hw ↦ ?_⟩
  rcases hy₁ with ⟨x₁, hx₁, _, _, hx₁y₁, _⟩
  rcases hy₂ with ⟨_, _, z₂, hz₂, _, hy₂z₂⟩
  exact ⟨x₁, hx₁, z₂, hz₂, hx₁y₁.trans hw.1, hw.2.trans hy₂z₂⟩

/-- `convexityClosure M` is the smallest order-convex superset of `M`. -/
theorem convexityClosure_minimal [Preorder α] {M K : Set α} (hMK : M ⊆ K) (hK : K.OrdConnected) :
    convexityClosure M ⊆ K := by
  rintro y ⟨x, hx, z, hz, hxy, hyz⟩
  exact hK.out (hMK hx) (hMK hz) ⟨hxy, hyz⟩

/-- `convexityClosure` is monotone. -/
@[gcongr]
theorem convexityClosure_mono [Preorder α] {M₁ M₂ : Set α} (h : M₁ ⊆ M₂) :
    convexityClosure M₁ ⊆ convexityClosure M₂ :=
  convexityClosure_minimal (h.trans (subset_convexityClosure M₂))
    (ordConnected_convexityClosure M₂)

/-- `convexityClosure` is idempotent. -/
@[simp]
theorem convexityClosure_idempotent [Preorder α] (M : Set α) :
    convexityClosure (convexityClosure M) = convexityClosure M :=
  Set.Subset.antisymm
    (convexityClosure_minimal Set.Subset.rfl (ordConnected_convexityClosure M))
    (subset_convexityClosure _)

/-- A set equals its convexity closure iff it is order-convex (`Set.OrdConnected`). -/
theorem convexityClosure_eq_self_iff [Preorder α] {M : Set α} :
    convexityClosure M = M ↔ M.OrdConnected := by
  constructor
  · intro h
    rw [← h]
    exact ordConnected_convexityClosure M
  · intro h
    exact Set.Subset.antisymm (convexityClosure_minimal Set.Subset.rfl h)
      (subset_convexityClosure M)

/-- The convexity closure of a join-subsemilattice is itself a join-subsemilattice
(`main.tex:221`). -/
theorem IsJoinSubsemilattice.convexityClosure [SemilatticeSup α] {M : Set α}
    (hM : IsJoinSubsemilattice M) : IsJoinSubsemilattice (convexityClosure M) := by
  rintro y₁ y₂ ⟨x₁, hx₁, z₁, hz₁, hxy₁, hyz₁⟩ ⟨x₂, hx₂, z₂, hz₂, hxy₂, hyz₂⟩
  exact ⟨x₁ ⊔ x₂, hM hx₁ hx₂, z₁ ⊔ z₂, hM hz₁ hz₂, sup_le_sup hxy₁ hxy₂, sup_le_sup hyz₁ hyz₂⟩

/-- The minimal elements of any subset of a partial order form an antichain (`main.tex:231`). -/
theorem isAntichain_minimalElements [PartialOrder α] (Y : Set α) :
    IsAntichain (· ≤ ·) (minimalElements Y) := by
  intro a ha b hb hne hle
  exact hne (hb.eq_of_le ha.prop hle)

/-- Every element of a finite set in a partial order lies above some minimal element. -/
theorem exists_minimalElement_le_of_finite [PartialOrder α] {Y : Set α} (hfin : Y.Finite)
    {x : α} (hx : x ∈ Y) : ∃ m ∈ minimalElements Y, m ≤ x := by
  let S : Set α := {y ∈ Y | y ≤ x}
  have hSfin : S.Finite := hfin.subset (fun _ hy ↦ hy.1)
  have hSnon : S.Nonempty := ⟨x, hx, le_rfl⟩
  obtain ⟨m, hm⟩ := hSfin.exists_minimal hSnon
  refine ⟨m, ⟨hm.prop.1, fun y hy hym ↦ ?_⟩, hm.prop.2⟩
  exact hm.le_of_le ⟨hy, hym.trans hm.prop.2⟩ hym

/-- For a finite nonempty join-subsemilattice `Y ⊆ Set X`, `⋃₀ Y` belongs to `Y` and is its
greatest element (`main.tex:225`). -/
theorem isGreatest_sUnion_of_isJoinSubsemilattice {X : Type*} {Y : Set (Set X)}
    (hfin : Y.Finite) (hnon : Y.Nonempty) (hjoin : IsJoinSubsemilattice Y) :
    IsGreatest Y (⋃₀ Y) := by
  refine ⟨?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  classical
  have hmem : ∀ (F : Finset (Set X)), F.Nonempty → (↑F : Set (Set X)) ⊆ Y →
      (⋃ s ∈ F, s) ∈ Y := by
    intro F
    refine Finset.Nonempty.cons_induction ?_ ?_
    · intro a hsub
      simpa using hsub (Finset.mem_singleton_self a)
    · intro a s ha hs ih hsub
      have haY : a ∈ Y := hsub (Finset.mem_cons_self a s)
      have hsY : (↑s : Set (Set X)) ⊆ Y := fun x hx ↦ hsub (Finset.mem_cons_of_mem hx)
      have hbi : (⋃ x ∈ Finset.cons a s ha, x) = a ∪ (⋃ x ∈ s, x) := by
        ext t
        simp
      rw [hbi]
      exact hjoin haY (ih hsY)
  have hFnon : hfin.toFinset.Nonempty := by
    rcases hnon with ⟨s, hs⟩
    exact ⟨s, hfin.mem_toFinset.mpr hs⟩
  have hFsub : (↑hfin.toFinset : Set (Set X)) ⊆ Y := fun s hs ↦
    hfin.mem_toFinset.mp (Finset.mem_coe.mp hs)
  have hEq : ⋃₀ Y = ⋃ s ∈ hfin.toFinset, s := by
    ext t
    simp [Set.mem_sUnion, hfin.mem_toFinset]
  rw [hEq]
  exact hmem hfin.toFinset hFnon hFsub

/-- Efficient convexity-closure membership characterization (`main.tex:223-228`):
for any finite join-subsemilattice `Y ⊆ Set X`, a subset `Q` lies in `convexityClosure Y` iff it
is bounded below by some minimal element of `Y` and bounded above by `⋃₀ Y`. -/
theorem mem_convexityClosure_iff_exists_minimal_and_subset_sUnion {X : Type*} {Y : Set (Set X)}
    (hfin : Y.Finite) (hjoin : IsJoinSubsemilattice Y) (Q : Set X) :
    Q ∈ convexityClosure Y ↔ (∃ m ∈ minimalElements Y, m ⊆ Q) ∧ Q ⊆ ⋃₀ Y := by
  constructor
  · rintro ⟨x, hx, z, hz, hxQ, hQz⟩
    obtain ⟨m, hm, hmx⟩ := exists_minimalElement_le_of_finite hfin hx
    exact ⟨⟨m, hm, hmx.trans hxQ⟩, hQz.trans (Set.subset_sUnion_of_mem hz)⟩
  · rintro ⟨⟨m, hm, hmQ⟩, hQtop⟩
    have htop := isGreatest_sUnion_of_isJoinSubsemilattice hfin ⟨m, hm.prop⟩ hjoin
    exact ⟨m, hm.prop, ⋃₀ Y, htop.1, hmQ, hQtop⟩

/-- Specialization of the efficient membership characterization to an already convex finite
join-subsemilattice (`main.tex:223`). -/
theorem mem_convex_joinSubsemilattice_iff {X : Type*} {Y : Set (Set X)}
    (hfin : Y.Finite) (hjoin : IsJoinSubsemilattice Y) (hconv : Y.OrdConnected) (Q : Set X) :
    Q ∈ Y ↔ (∃ m ∈ minimalElements Y, m ⊆ Q) ∧ Q ⊆ ⋃₀ Y := by
  rw [← mem_convexityClosure_iff_exists_minimal_and_subset_sUnion hfin hjoin Q,
    convexityClosure_eq_self_iff.mpr hconv]

end OrderConvexity

section RunningExample

/-- The paper's running join-subsemilattice example `L₁ = {{1,2}, {3,4}, {1,2,3,4}}`
(`main.tex:219-221, 229-230`). -/
@[expose]
def exampleL1 : Set (Finset ℕ) :=
  {{1, 2}, {3, 4}, {1, 2, 3, 4}}

/-- `exampleL1` is a join-subsemilattice under `∪`. -/
theorem exampleL1_isJoinSubsemilattice : IsJoinSubsemilattice exampleL1 := by
  rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
    simp only [exampleL1, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

/-- Exact 7-element characterization of `convexityClosure exampleL1` (`main.tex:220`). -/
theorem exampleL1_convexityClosure :
    convexityClosure exampleL1 =
      {{1, 2}, {3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {1, 2, 3, 4}} := by
  ext Q
  simp only [convexityClosure, exampleL1, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, z, hz, hxQ, hQz⟩
    have hQsub : Q ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
      rcases hz with rfl | rfl | rfl
      · exact hQz.trans (by decide)
      · exact hQz.trans (by decide)
      · exact hQz
    have hlow : ({1, 2} : Finset ℕ) ⊆ Q ∨ ({3, 4} : Finset ℕ) ⊆ Q := by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hxQ
      · exact Or.inr hxQ
      · exact Or.inl ((by decide : ({1, 2} : Finset ℕ) ⊆ {1, 2, 3, 4}).trans hxQ)
    have hmem : Q ∈ ({1, 2, 3, 4} : Finset ℕ).powerset := Finset.mem_powerset.mpr hQsub
    have hcheck : ∀ R ∈ ({1, 2, 3, 4} : Finset ℕ).powerset,
        ({1, 2} ⊆ R ∨ {3, 4} ⊆ R) →
        R = {1, 2} ∨ R = {3, 4} ∨ R = {1, 2, 3} ∨ R = {1, 2, 4} ∨
          R = {1, 3, 4} ∨ R = {2, 3, 4} ∨ R = {1, 2, 3, 4} := by decide
    exact hcheck Q hmem hlow
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{1, 2}, Or.inl rfl, {1, 2}, Or.inl rfl, le_rfl, le_rfl⟩
    · exact ⟨{3, 4}, Or.inr (Or.inl rfl), {3, 4}, Or.inr (Or.inl rfl), le_rfl, le_rfl⟩
    · exact ⟨{1, 2}, Or.inl rfl, {1, 2, 3, 4}, Or.inr (Or.inr rfl), by decide, by decide⟩
    · exact ⟨{1, 2}, Or.inl rfl, {1, 2, 3, 4}, Or.inr (Or.inr rfl), by decide, by decide⟩
    · exact ⟨{3, 4}, Or.inr (Or.inl rfl), {1, 2, 3, 4}, Or.inr (Or.inr rfl), by decide, by decide⟩
    · exact ⟨{3, 4}, Or.inr (Or.inl rfl), {1, 2, 3, 4}, Or.inr (Or.inr rfl), by decide, by decide⟩
    · exact ⟨{1, 2, 3, 4}, Or.inr (Or.inr rfl), {1, 2, 3, 4}, Or.inr (Or.inr rfl), le_rfl, le_rfl⟩

/-- The minimal elements of `exampleL1` are `{1, 2}` and `{3, 4}` (`main.tex:229`). -/
theorem exampleL1_minimalElements : minimalElements exampleL1 = {{1, 2}, {3, 4}} := by
  ext Q
  simp only [minimalElements, Set.mem_ofPred_eq, exampleL1, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hmin⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hsub := hmin (Or.inl rfl) (by decide : ({1, 2} : Finset ℕ) ≤ {1, 2, 3, 4})
      exact ((by decide : ¬ ({1, 2, 3, 4} : Finset ℕ) ≤ {1, 2}) hsub).elim
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl | rfl) hy
      · exact le_rfl
      · exact ((by decide : ¬ ({3, 4} : Finset ℕ) ≤ {1, 2}) hy).elim
      · exact ((by decide : ¬ ({1, 2, 3, 4} : Finset ℕ) ≤ {1, 2}) hy).elim
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro y (rfl | rfl | rfl) hy
      · exact ((by decide : ¬ ({1, 2} : Finset ℕ) ≤ {3, 4}) hy).elim
      · exact le_rfl
      · exact ((by decide : ¬ ({1, 2, 3, 4} : Finset ℕ) ≤ {3, 4}) hy).elim

/-- The greatest element of `exampleL1` is `{1, 2, 3, 4}` (`main.tex:229`). -/
theorem exampleL1_isGreatest : IsGreatest exampleL1 ({1, 2, 3, 4} : Finset ℕ) := by
  refine ⟨Or.inr (Or.inr rfl), ?_⟩
  rintro y (rfl | rfl | rfl) <;> decide

/-- `{1, 2, 3}` belongs to `convexityClosure exampleL1` (`main.tex:230`). -/
theorem exampleL1_mem_123 : ({1, 2, 3} : Finset ℕ) ∈ convexityClosure exampleL1 := by
  rw [exampleL1_convexityClosure]
  simp

end RunningExample

section CCLLanguageLaws

variable {S α : Type*}

/-- Equation (1) (`main.tex:405`):
if `L(Q₁) = L(Q₂)`, then `L(Q₁ ∪ Q₂) = L(Q₁) = L(Q₂)`. -/
theorem metastateLang_union_eq_of_eq (A : NA.FinAcc S α) {Q₁ Q₂ : Set S}
    (h : metastateLang A Q₁ = metastateLang A Q₂) :
    metastateLang A (Q₁ ∪ Q₂) = metastateLang A Q₁ ∧
      metastateLang A (Q₁ ∪ Q₂) = metastateLang A Q₂ := by
  rw [metastateLang_union, h, sup_idem]
  exact ⟨rfl, rfl⟩

/-- Equation (2) (`main.tex:412`):
if `L(Q₁) = L(Q₁ ∪ Q₂)`, then every `X` with `Q₁ ⊆ X ⊆ Q₁ ∪ Q₂` satisfies
`L(X) = L(Q₁) = L(Q₁ ∪ Q₂)`. -/
theorem metastateLang_eq_of_subset_union (A : NA.FinAcc S α) {Q₁ Q₂ X : Set S}
    (h : metastateLang A Q₁ = metastateLang A (Q₁ ∪ Q₂))
    (h₁ : Q₁ ⊆ X) (h₂ : X ⊆ Q₁ ∪ Q₂) :
    metastateLang A X = metastateLang A Q₁ ∧
      metastateLang A X = metastateLang A (Q₁ ∪ Q₂) := by
  have hle₁ : metastateLang A Q₁ ≤ metastateLang A X := metastateLang_mono h₁
  have hle₂ : metastateLang A X ≤ metastateLang A (Q₁ ∪ Q₂) := metastateLang_mono h₂
  have hEq : metastateLang A X = metastateLang A Q₁ :=
    le_antisymm (h ▸ hle₂) hle₁
  exact ⟨hEq, hEq.trans h⟩

/-- General sandwich lemma: if `Q₁ ⊆ X ⊆ Q₂` and `L(Q₁) = L(Q₂)`, then `L(X) = L(Q₁)`. -/
theorem metastateLang_eq_of_between (A : NA.FinAcc S α) {Q₁ Q₂ X : Set S}
    (h : metastateLang A Q₁ = metastateLang A Q₂) (h₁ : Q₁ ⊆ X) (h₂ : X ⊆ Q₂) :
    metastateLang A X = metastateLang A Q₁ :=
  le_antisymm (h ▸ metastateLang_mono h₂) (metastateLang_mono h₁)

/-- Convexity-closure language invariance (`main.tex:416`): if every metastate in `Y` has language
`L₀`, then every metastate in `convexityClosure Y` also has language `L₀`. -/
theorem metastateLang_eq_of_mem_convexityClosure (A : NA.FinAcc S α) {Y : Set (Set S)}
    {L₀ : Language α} (hY : ∀ Q ∈ Y, metastateLang A Q = L₀)
    {X : Set S} (hX : X ∈ convexityClosure Y) :
    metastateLang A X = L₀ := by
  rcases hX with ⟨Q₁, hQ₁, Q₂, hQ₂, h₁, h₂⟩
  have hEq : metastateLang A Q₁ = metastateLang A Q₂ := (hY Q₁ hQ₁).trans (hY Q₂ hQ₂).symm
  exact (metastateLang_eq_of_between A hEq h₁ h₂).trans (hY Q₁ hQ₁)

end CCLLanguageLaws

section ConvexLatticeCarrier

/-- Antichain + greatest-element representation of a convex equivalence region of finite
metastates (`main.tex:223-231, 419-445`). -/
@[ext]
structure ConvexLattice (S : Type*) [DecidableEq S] where
  /-- Nonempty antichain of minimal metastates. -/
  mins : Finset (Finset S)
  /-- Greatest metastate bounding all covered elements from above. -/
  greatest : Finset S
  /-- There is at least one minimal metastate. -/
  mins_nonempty : mins.Nonempty
  /-- The minimal metastates form an antichain under subset inclusion. -/
  mins_antichain : IsAntichain (· ⊆ ·) (mins : Set (Finset S))
  /-- Every minimal metastate is a subset of `greatest`. -/
  mins_subset_greatest : ∀ m ∈ mins, m ⊆ greatest

namespace ConvexLattice

variable {S : Type*} [DecidableEq S]

/-- Membership test for a `ConvexLattice` (`main.tex:223, 440-443`):
`Q` is covered iff `Q ⊆ L.greatest` and some `m ∈ L.mins` satisfies `m ⊆ Q`. -/
@[expose]
def covers (L : ConvexLattice S) (Q : Finset S) : Prop :=
  Q ⊆ L.greatest ∧ ∃ m ∈ L.mins, m ⊆ Q

instance instDecidableCovers (L : ConvexLattice S) (Q : Finset S) :
    Decidable (L.covers Q) := by
  unfold covers
  infer_instance

/-- Singleton lattice representing `{Q}` (`main.tex:423`). -/
@[expose]
def singleton (Q : Finset S) : ConvexLattice S where
  mins := {Q}
  greatest := Q
  mins_nonempty := Finset.singleton_nonempty Q
  mins_antichain := by
    rw [Finset.coe_singleton]
    exact IsAntichain.singleton
  mins_subset_greatest := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]

/-- Interval lattice `[Qp, Qs]` with single minimal element `Qp` and greatest element `Qs`
(`main.tex:470`, used by CCLS `PUT`). -/
@[expose]
def interval (Qp Qs : Finset S) (h : Qp ⊆ Qs) : ConvexLattice S where
  mins := {Qp}
  greatest := Qs
  mins_nonempty := Finset.singleton_nonempty Qp
  mins_antichain := by
    rw [Finset.coe_singleton]
    exact IsAntichain.singleton
  mins_subset_greatest := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    exact h

/-- A singleton lattice covers `X` iff `X = Q`. -/
@[simp]
theorem covers_singleton_iff (Q X : Finset S) : (singleton Q).covers X ↔ X = Q := by
  simp only [covers, singleton, Finset.mem_singleton, exists_eq_left]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Finset.Subset.antisymm h₁ h₂,
    fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩

/-- An interval lattice `[Qp, Qs]` covers `X` iff `Qp ⊆ X ⊆ Qs`. -/
@[simp]
theorem covers_interval_iff (Qp Qs : Finset S) (h : Qp ⊆ Qs) (X : Finset S) :
    (interval Qp Qs h).covers X ↔ Qp ⊆ X ∧ X ⊆ Qs := by
  simp only [covers, interval, Finset.mem_singleton, exists_eq_left, and_comm]

/-- Antichain-preserving merge filter of two minimal antichains `M₁` and `M₂` (`main.tex:432-434`):
retains elements of `M₁` not strictly above any element of `M₂`, and elements of `M₂` not above
any element of `M₁`. -/
@[expose]
def minimalFilter (M₁ M₂ : Finset (Finset S)) : Finset (Finset S) :=
  M₁.filter (fun m₁ ↦ ∀ m₂ ∈ M₂, ¬ m₂ ⊂ m₁) ∪ M₂.filter (fun m₂ ↦ ∀ m₁ ∈ M₁, ¬ m₁ ⊆ m₂)

/-- Every element of `M₁ ∪ M₂` lies above some element of `minimalFilter M₁ M₂`, assuming `M₁` and
`M₂` are antichains. -/
theorem exists_subset_in_minimalFilter {M₁ M₂ : Finset (Finset S)}
    (h₁ : IsAntichain (· ⊆ ·) (M₁ : Set (Finset S)))
    (h₂ : IsAntichain (· ⊆ ·) (M₂ : Set (Finset S)))
    {x : Finset S} (hx : x ∈ M₁ ∪ M₂) :
    ∃ m ∈ minimalFilter M₁ M₂, m ⊆ x := by
  rcases Finset.mem_union.mp hx with hx₁ | hx₂
  · by_cases hmin : ∀ m₂ ∈ M₂, ¬ m₂ ⊂ x
    · exact ⟨x, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx₁, hmin⟩), Finset.Subset.rfl⟩
    · push Not at hmin
      rcases hmin with ⟨m₂, hm₂, hm₂x⟩
      by_cases hm₂ok : ∀ m₁ ∈ M₁, ¬ m₁ ⊆ m₂
      · exact ⟨m₂, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm₂, hm₂ok⟩), hm₂x.subset⟩
      · push Not at hm₂ok
        rcases hm₂ok with ⟨m₁, hm₁, hm₁m₂⟩
        have hlt : m₁ ⊂ x := lt_of_le_of_lt hm₁m₂ hm₂x
        exact (h₁ (Finset.mem_coe.mpr hm₁) (Finset.mem_coe.mpr hx₁) hlt.ne hlt.subset).elim
  · by_cases hmin : ∀ m₁ ∈ M₁, ¬ m₁ ⊆ x
    · exact ⟨x, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx₂, hmin⟩), Finset.Subset.rfl⟩
    · push Not at hmin
      rcases hmin with ⟨m₁, hm₁, hm₁x⟩
      by_cases hm₁ok : ∀ m₂ ∈ M₂, ¬ m₂ ⊂ m₁
      · exact ⟨m₁, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm₁, hm₁ok⟩), hm₁x⟩
      · push Not at hm₁ok
        rcases hm₁ok with ⟨m₂, hm₂, hm₂m₁⟩
        have hlt : m₂ ⊂ x := lt_of_lt_of_le hm₂m₁ hm₁x
        exact (h₂ (Finset.mem_coe.mpr hm₂) (Finset.mem_coe.mpr hx₂) hlt.ne hlt.subset).elim

/-- `minimalFilter M₁ M₂` is a subset of `M₁ ∪ M₂`. -/
theorem minimalFilter_subset_union (M₁ M₂ : Finset (Finset S)) :
    minimalFilter M₁ M₂ ⊆ M₁ ∪ M₂ := by
  intro m hm
  rcases Finset.mem_union.mp hm with hm₁ | hm₂
  · exact Finset.mem_union_left _ (Finset.mem_filter.mp hm₁).1
  · exact Finset.mem_union_right _ (Finset.mem_filter.mp hm₂).1

/-- `minimalFilter M₁ M₂` is an antichain whenever `M₁` and `M₂` are antichains. -/
theorem isAntichain_minimalFilter {M₁ M₂ : Finset (Finset S)}
    (h₁ : IsAntichain (· ⊆ ·) (M₁ : Set (Finset S)))
    (h₂ : IsAntichain (· ⊆ ·) (M₂ : Set (Finset S))) :
    IsAntichain (· ⊆ ·) (minimalFilter M₁ M₂ : Set (Finset S)) := by
  intro a ha b hb hne hsub
  have ha' := Finset.mem_union.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_union.mp (Finset.mem_coe.mp hb)
  rcases ha' with ha₁ | ha₂ <;> rcases hb' with hb₁ | hb₂
  · exact h₁ (Finset.mem_coe.mpr (Finset.mem_filter.mp ha₁).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hb₁).1) hne hsub
  · exact (Finset.mem_filter.mp hb₂).2 a (Finset.mem_filter.mp ha₁).1 hsub
  · exact (Finset.mem_filter.mp hb₁).2 a (Finset.mem_filter.mp ha₂).1
      (lt_of_le_of_ne hsub hne)
  · exact h₂ (Finset.mem_coe.mpr (Finset.mem_filter.mp ha₂).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hb₂).1) hne hsub

/-- Merging two `ConvexLattice` instances (`main.tex:426-435`):
takes `G₁ ∪ G₂` as greatest element and `minimalFilter M₁ M₂` as minimal antichain. -/
@[expose]
def merge (L₁ L₂ : ConvexLattice S) : ConvexLattice S where
  mins := minimalFilter L₁.mins L₂.mins
  greatest := L₁.greatest ∪ L₂.greatest
  mins_nonempty := by
    rcases L₁.mins_nonempty with ⟨x, hx⟩
    obtain ⟨m, hm, _⟩ := exists_subset_in_minimalFilter L₁.mins_antichain L₂.mins_antichain
      (Finset.mem_union_left _ hx)
    exact ⟨m, hm⟩
  mins_antichain := isAntichain_minimalFilter L₁.mins_antichain L₂.mins_antichain
  mins_subset_greatest := by
    intro m hm
    rcases Finset.mem_union.mp (minimalFilter_subset_union L₁.mins L₂.mins hm) with hm₁ | hm₂
    · exact (L₁.mins_subset_greatest m hm₁).trans Finset.subset_union_left
    · exact (L₂.mins_subset_greatest m hm₂).trans Finset.subset_union_right

/-- Every metastate covered by `L₁` is covered by `L₁.merge L₂` (`main.tex:431`). -/
theorem covers_merge_of_left (L₁ L₂ : ConvexLattice S) {Q : Finset S}
    (h : L₁.covers Q) : (L₁.merge L₂).covers Q := by
  rcases h with ⟨hQtop, m, hm, hmQ⟩
  obtain ⟨m', hm', hm'm⟩ := exists_subset_in_minimalFilter L₁.mins_antichain L₂.mins_antichain
    (Finset.mem_union_left _ hm)
  exact ⟨hQtop.trans Finset.subset_union_left, m', hm', hm'm.trans hmQ⟩

/-- Every metastate covered by `L₂` is covered by `L₁.merge L₂` (`main.tex:431`). -/
theorem covers_merge_of_right (L₁ L₂ : ConvexLattice S) {Q : Finset S}
    (h : L₂.covers Q) : (L₁.merge L₂).covers Q := by
  rcases h with ⟨hQtop, m, hm, hmQ⟩
  obtain ⟨m', hm', hm'm⟩ := exists_subset_in_minimalFilter L₁.mins_antichain L₂.mins_antichain
    (Finset.mem_union_right _ hm)
  exact ⟨hQtop.trans Finset.subset_union_right, m', hm', hm'm.trans hmQ⟩

/-- `L₁.merge L₂` covers the entire convexity closure of the union of covered regions of `L₁` and
`L₂`, including all unions `Q₁ ∪ Q₂` (`main.tex:429-431`). -/
theorem covers_merge_of_convexityClosure (L₁ L₂ : ConvexLattice S) {Q : Finset S}
    (h : Q ∈ convexityClosure {X : Finset S | L₁.covers X ∨ L₂.covers X ∨
      ∃ X₁ X₂, L₁.covers X₁ ∧ L₂.covers X₂ ∧ X = X₁ ∪ X₂}) :
    (L₁.merge L₂).covers Q := by
  rcases h with ⟨X, hX, Z, hZ, hXQ, hQZ⟩
  have hXcov : (L₁.merge L₂).covers X := by
    rcases hX with h₁ | h₂ | ⟨X₁, X₂, h₁, h₂, rfl⟩
    · exact covers_merge_of_left L₁ L₂ h₁
    · exact covers_merge_of_right L₁ L₂ h₂
    · rcases covers_merge_of_left L₁ L₂ h₁ with ⟨h₁top, m₁, hm₁, hm₁X₁⟩
      rcases covers_merge_of_right L₁ L₂ h₂ with ⟨h₂top, _, _, _⟩
      exact ⟨Finset.union_subset h₁top h₂top, m₁, hm₁, hm₁X₁.trans Finset.subset_union_left⟩
  have hZtop : Z ⊆ L₁.greatest ∪ L₂.greatest := by
    rcases hZ with h₁ | h₂ | ⟨Z₁, Z₂, h₁, h₂, rfl⟩
    · exact h₁.1.trans Finset.subset_union_left
    · exact h₂.1.trans Finset.subset_union_right
    · exact Finset.union_subset (h₁.1.trans Finset.subset_union_left)
        (h₂.1.trans Finset.subset_union_right)
  rcases hXcov with ⟨_, m, hm, hmX⟩
  exact ⟨hQZ.trans hZtop, m, hm, hmX.trans hXQ⟩

/-- Language soundness predicate for a `ConvexLattice` with respect to an NFA `A` and target
language `L₀`: every minimal element and the greatest element have language `L₀`. -/
@[expose]
def IsLangSound {α : Type*} (A : NA.FinAcc S α) (L : ConvexLattice S) (L₀ : Language α) : Prop :=
  (∀ m ∈ L.mins, metastateLang A (m : Set S) = L₀) ∧
  metastateLang A (L.greatest : Set S) = L₀

/-- Every metastate covered by a language-sound `ConvexLattice` has the exact target language `L₀`
(`main.tex:444`). -/
theorem IsLangSound.metastateLang_eq {α : Type*} {A : NA.FinAcc S α} {L : ConvexLattice S}
    {L₀ : Language α} (hsound : L.IsLangSound A L₀) {Q : Finset S} (hcov : L.covers Q) :
    metastateLang A (Q : Set S) = L₀ := by
  rcases hcov with ⟨hQtop, m, hm, hmQ⟩
  have hmL : metastateLang A (m : Set S) = L₀ := hsound.1 m hm
  have hEq : metastateLang A (m : Set S) = metastateLang A (L.greatest : Set S) :=
    hmL.trans hsound.2.symm
  exact (metastateLang_eq_of_between A hEq (Finset.coe_subset.mpr hmQ)
    (Finset.coe_subset.mpr hQtop)).trans hmL

/-- Merging two language-sound `ConvexLattice` instances for the same language `L₀` preserves
language soundness (`main.tex:429-434`). -/
theorem IsLangSound.merge {α : Type*} {A : NA.FinAcc S α} {L₁ L₂ : ConvexLattice S}
    {L₀ : Language α} (h₁ : L₁.IsLangSound A L₀) (h₂ : L₂.IsLangSound A L₀) :
    (L₁.merge L₂).IsLangSound A L₀ := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp (minimalFilter_subset_union L₁.mins L₂.mins hm) with hm₁ | hm₂
    · exact h₁.1 m hm₁
    · exact h₂.1 m hm₂
  · change metastateLang A ((L₁.greatest ∪ L₂.greatest : Finset S) : Set S) = L₀
    rw [Finset.coe_union, metastateLang_union, h₁.2, h₂.2, sup_idem]

/-- Comparison-cost upper bound for `minimalFilter`: filtering `M₁` against `M₂` and `M₂` against
`M₁` performs at most `2 * |M₁| * |M₂|` pairwise subset comparisons (`O(|M₁|·|M₂|)`,
`main.tex:434`). -/
@[expose]
def mergeComparisonCost (L₁ L₂ : ConvexLattice S) : ℕ :=
  L₁.mins.card * L₂.mins.card + L₂.mins.card * L₁.mins.card

/-- The subset-comparison cost of `merge` is `2 * |M₁| * |M₂|`. -/
theorem mergeComparisonCost_eq (L₁ L₂ : ConvexLattice S) :
    mergeComparisonCost L₁ L₂ = 2 * (L₁.mins.card * L₂.mins.card) := by
  unfold mergeComparisonCost
  rw [Nat.mul_comm L₂.mins.card, two_mul]

/-- The size of `(L₁.merge L₂).mins` is bounded by `|M₁| + |M₂|`. -/
theorem merge_mins_card_le (L₁ L₂ : ConvexLattice S) :
    (L₁.merge L₂).mins.card ≤ L₁.mins.card + L₂.mins.card := by
  calc (L₁.merge L₂).mins.card
      ≤ (L₁.mins ∪ L₂.mins).card := Finset.card_le_card (minimalFilter_subset_union _ _)
    _ ≤ L₁.mins.card + L₂.mins.card := Finset.card_union_le _ _

end ConvexLattice

end ConvexLatticeCarrier

end Papers.arxiv_2505_10319
