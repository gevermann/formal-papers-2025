module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.UltrafilterExtension
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Countable

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Ring

/-!
# Bounded and Almost Bounded Relational Structures, Neighborhoods, and Ultrafilter Roads

This module formalizes the foundational definitions, degree decomposition, distinguishing sets,
boundedness preservation under ultrafilter extensions, undirected neighborhoods, pointed ball and
component isomorphisms, ultrafilter roads, and concrete non-vacuity and sharpness witnesses for
bounded and almost bounded relational structures $\langle A, R \rangle$.

## Main declarations

- `hasInfiniteDegree`, `infDegreeNodes`, `IsBoundedWith`, `IsBounded`, `IsAlmostBoundedWith`,
  `IsAlmostBounded`, `IsBounded.isAlmostBounded`, `infEdges`, `boundedPart`,
  `boundedPart_union_infEdges`, `disjoint_boundedPart_infEdges`, `isBoundedWith_boundedPart`.
- `exists_distinguishing_sets`, `exists_distinguishing_sets_of_finite`,
  `IsBoundedWith.ultrafilterExtension`, `IsBounded.ultrafilterExtension`,
  `observation_degree_bounded`, `IsAlmostBounded.observation_degree_bounded`,
  `mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal`,
  `ultrafilterExtension_boundedPart_union_infEdges`.
- `SymmRel`, `ReachIn`, `reachBall`, `reachOmega`, `IsBoundedWith.finite_reachBall`,
  `IsBoundedWith.ncard_reachBall_le`, `IsBoundedWith.countable_reachOmega`, `PointedBallIso`,
  `PointedOmegaIso`, `UeRoad`, `UeRoad.eval`, `nonempty_ueRoad_of_reachIn`, `UeRoad.mem_eval`.
- `natSuccRel_isBoundedWith`, `natStarSuccRel_isAlmostBoundedWith`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.1 (Notation & Definition 1.1): `hasInfiniteDegree`, `infDegreeNodes`, `IsBoundedWith`,
  `IsBounded`, `IsAlmostBoundedWith`, `IsAlmostBounded`, `infEdges`, `boundedPart`,
  `boundedPart_union_infEdges`, `disjoint_boundedPart_infEdges`, `isBoundedWith_boundedPart`.
- Section 2.1 (Observation 2.1(i), Proposition 2.2(iii)): `observation_degree_bounded`,
  `IsAlmostBounded.observation_degree_bounded`,
  `mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal`,
  `ultrafilterExtension_boundedPart_union_infEdges`.
- Section 2.2 (Definition 2.5, Proposition 2.6, neighborhoods): `UeRoad`, `UeRoad.eval`,
  `nonempty_ueRoad_of_reachIn`, `UeRoad.mem_eval`, `SymmRel`, `ReachIn`, `reachBall`,
  `reachOmega`, `IsBoundedWith.finite_reachBall`, `IsBoundedWith.countable_reachOmega`,
  `PointedBallIso`, `PointedOmegaIso`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09451

open scoped Finset

/-! ### Bounded and Almost Bounded Structures -/

section BoundedAndAlmostBounded

variable {A : Type*}

/-- A node `w : A` has infinite degree in `R : SetRel A A` if either its predecessor set
`R.pred {w}` or its successor set `R.succ w` is infinite. -/
def hasInfiniteDegree (R : SetRel A A) (w : A) : Prop :=
  (R.pred {w}).Infinite ∨ (R.succ w).Infinite

/-- Definitional expansion of `hasInfiniteDegree`. -/
theorem hasInfiniteDegree_def (R : SetRel A A) (w : A) :
    hasInfiniteDegree R w = ((R.pred {w}).Infinite ∨ (R.succ w).Infinite) := rfl

/-- Logical characterization of `hasInfiniteDegree`. -/
theorem hasInfiniteDegree_iff {R : SetRel A A} {w : A} :
    hasInfiniteDegree R w ↔ (R.pred {w}).Infinite ∨ (R.succ w).Infinite := Iff.rfl

/-- The set $R_\infty$ of nodes with infinite in- or out-degree in `R`. -/
def infDegreeNodes (R : SetRel A A) : Set A :=
  {w : A | hasInfiniteDegree R w}

/-- Definitional expansion of `infDegreeNodes`. -/
theorem infDegreeNodes_def (R : SetRel A A) :
    infDegreeNodes R = {w : A | hasInfiniteDegree R w} := rfl

/-- Membership characterization for `infDegreeNodes`. -/
@[simp, grind =]
theorem mem_infDegreeNodes_iff {R : SetRel A A} {w : A} :
    w ∈ infDegreeNodes R ↔ hasInfiniteDegree R w := Iff.rfl

/-- A node lies outside `infDegreeNodes R` iff both `R.pred {w}` and `R.succ w` are finite. -/
theorem notMem_infDegreeNodes_iff {R : SetRel A A} {w : A} :
    w ∉ infDegreeNodes R ↔ (R.pred {w}).Finite ∧ (R.succ w).Finite := by
  simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff, not_or, Set.not_infinite]

/-- `R : SetRel A A` is bounded by `n : ℕ` if every node has finite in- and out-neighborhoods
of cardinality at most `n`. -/
def IsBoundedWith (R : SetRel A A) (n : ℕ) : Prop :=
  ∀ w : A,
    (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧ (R.succ w).Finite ∧ (R.succ w).ncard ≤ n

/-- Definitional expansion of `IsBoundedWith`. -/
theorem isBoundedWith_def (R : SetRel A A) (n : ℕ) :
    IsBoundedWith R n =
      (∀ w : A, (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
        (R.succ w).Finite ∧ (R.succ w).ncard ≤ n) := rfl

/-- Logical characterization of `IsBoundedWith`. -/
theorem isBoundedWith_iff {R : SetRel A A} {n : ℕ} :
    IsBoundedWith R n ↔
      ∀ w : A, (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
        (R.succ w).Finite ∧ (R.succ w).ncard ≤ n := Iff.rfl

/-- Monotonicity of `IsBoundedWith` in the degree bound `n`. -/
theorem IsBoundedWith.mono {R : SetRel A A} {m n : ℕ} (hR : IsBoundedWith R m) (hle : m ≤ n) :
    IsBoundedWith R n := fun w ↦
  let ⟨hf1, hn1, hf2, hn2⟩ := hR w
  ⟨hf1, hn1.trans hle, hf2, hn2.trans hle⟩

/-- Passing to a subrelation preserves `IsBoundedWith`. -/
theorem IsBoundedWith.subset {Q R : SetRel A A} {n : ℕ} (hR : IsBoundedWith R n)
    (hQR : Q ⊆ R) : IsBoundedWith Q n := by
  intro w
  obtain ⟨hf1, hn1, hf2, hn2⟩ := hR w
  have hpred : Q.pred {w} ⊆ R.pred {w} := SetRel.pred_mono_left hQR {w}
  have hsucc : Q.succ w ⊆ R.succ w := SetRel.succ_mono hQR w
  exact ⟨hf1.subset hpred, (Set.ncard_le_ncard hpred hf1).trans hn1,
    hf2.subset hsucc, (Set.ncard_le_ncard hsucc hf2).trans hn2⟩

/-- Relational inversion preserves `IsBoundedWith`. -/
theorem IsBoundedWith.inv {R : SetRel A A} {n : ℕ} (hR : IsBoundedWith R n) :
    IsBoundedWith R.inv n := by
  intro w
  have hpred : R.inv.pred {w} = R.succ w := by
    ext u; simp [SetRel.pred_inv_eq_image, SetRel.succ_eq_image_singleton]
  have hsucc : R.inv.succ w = R.pred {w} := by
    ext u; simp [SetRel.mem_succ_iff, SetRel.mem_pred_iff]
  obtain ⟨hf1, hn1, hf2, hn2⟩ := hR w
  simpa only [hpred, hsucc] using ⟨hf2, hn2, hf1, hn1⟩

/-- `R : SetRel A A` is bounded if `IsBoundedWith R n` holds for some `n : ℕ`. -/
def IsBounded (R : SetRel A A) : Prop :=
  ∃ n : ℕ, IsBoundedWith R n

/-- Definitional expansion of `IsBounded`. -/
theorem isBounded_def (R : SetRel A A) :
    IsBounded R = ∃ n : ℕ, IsBoundedWith R n := rfl

/-- Logical characterization of `IsBounded`. -/
theorem isBounded_iff {R : SetRel A A} :
    IsBounded R ↔ ∃ n : ℕ, IsBoundedWith R n := Iff.rfl

/-- Witnessing `IsBoundedWith R n` establishes `IsBounded R`. -/
theorem IsBoundedWith.isBounded {R : SetRel A A} {n : ℕ} (hR : IsBoundedWith R n) :
    IsBounded R := ⟨n, hR⟩

/-- `R : SetRel A A` is almost bounded with finite bound `n : ℕ` if `infDegreeNodes R` is
finite and all nodes outside `infDegreeNodes R` have finite in- and out-degree at most `n`. -/
def IsAlmostBoundedWith (R : SetRel A A) (n : ℕ) : Prop :=
  (infDegreeNodes R).Finite ∧
    ∀ w ∉ infDegreeNodes R,
      (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧ (R.succ w).Finite ∧ (R.succ w).ncard ≤ n

/-- Definitional expansion of `IsAlmostBoundedWith`. -/
theorem isAlmostBoundedWith_def (R : SetRel A A) (n : ℕ) :
    IsAlmostBoundedWith R n =
      ((infDegreeNodes R).Finite ∧
        ∀ w ∉ infDegreeNodes R,
          (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
            (R.succ w).Finite ∧ (R.succ w).ncard ≤ n) := rfl

/-- Logical characterization of `IsAlmostBoundedWith`. -/
theorem isAlmostBoundedWith_iff {R : SetRel A A} {n : ℕ} :
    IsAlmostBoundedWith R n ↔
      (infDegreeNodes R).Finite ∧
        ∀ w ∉ infDegreeNodes R,
          (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
            (R.succ w).Finite ∧ (R.succ w).ncard ≤ n := Iff.rfl

/-- Monotonicity of `IsAlmostBoundedWith` in the bound `n`. -/
theorem IsAlmostBoundedWith.mono {R : SetRel A A} {m n : ℕ}
    (hR : IsAlmostBoundedWith R m) (hle : m ≤ n) : IsAlmostBoundedWith R n :=
  ⟨hR.1, fun w hw ↦
    let ⟨hf1, hn1, hf2, hn2⟩ := hR.2 w hw
    ⟨hf1, hn1.trans hle, hf2, hn2.trans hle⟩⟩

/-- `R : SetRel A A` is almost bounded if `infDegreeNodes R` is finite and there is a uniform
finite bound on the in- and out-degrees of all nodes outside `infDegreeNodes R`. -/
def IsAlmostBounded (R : SetRel A A) : Prop :=
  (infDegreeNodes R).Finite ∧
    ∃ n : ℕ, ∀ w ∉ infDegreeNodes R,
      (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧ (R.succ w).Finite ∧ (R.succ w).ncard ≤ n

/-- Definitional expansion of `IsAlmostBounded`. -/
theorem isAlmostBounded_def (R : SetRel A A) :
    IsAlmostBounded R =
      ((infDegreeNodes R).Finite ∧
        ∃ n : ℕ, ∀ w ∉ infDegreeNodes R,
          (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
            (R.succ w).Finite ∧ (R.succ w).ncard ≤ n) := rfl

/-- Logical characterization of `IsAlmostBounded`. -/
theorem isAlmostBounded_iff {R : SetRel A A} :
    IsAlmostBounded R ↔
      (infDegreeNodes R).Finite ∧
        ∃ n : ℕ, ∀ w ∉ infDegreeNodes R,
          (R.pred {w}).Finite ∧ (R.pred {w}).ncard ≤ n ∧
            (R.succ w).Finite ∧ (R.succ w).ncard ≤ n := Iff.rfl

/-- `IsAlmostBounded R` holds iff `IsAlmostBoundedWith R n` holds for some `n : ℕ`. -/
theorem isAlmostBounded_iff_exists_isAlmostBoundedWith {R : SetRel A A} :
    IsAlmostBounded R ↔ ∃ n : ℕ, IsAlmostBoundedWith R n :=
  ⟨fun ⟨hfin, n, hn⟩ ↦ ⟨n, hfin, hn⟩, fun ⟨n, hfin, hn⟩ ↦ ⟨hfin, n, hn⟩⟩

/-- Witnessing `IsAlmostBoundedWith R n` establishes `IsAlmostBounded R`. -/
theorem IsAlmostBoundedWith.isAlmostBounded {R : SetRel A A} {n : ℕ}
    (hR : IsAlmostBoundedWith R n) : IsAlmostBounded R := ⟨hR.1, n, hR.2⟩

/-- Every relation bounded by `n` has empty `infDegreeNodes` and is almost bounded by `n`. -/
theorem IsBoundedWith.isAlmostBoundedWith {R : SetRel A A} {n : ℕ}
    (hR : IsBoundedWith R n) : IsAlmostBoundedWith R n := by
  have hempty : infDegreeNodes R = ∅ := by
    ext w
    simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff, Set.mem_empty_iff_false, iff_false,
      not_or, Set.not_infinite]
    exact ⟨(hR w).1, (hR w).2.2.1⟩
  exact ⟨hempty ▸ Set.finite_empty, fun w _ ↦ hR w⟩

/-- Every bounded relation is almost bounded. -/
theorem IsBounded.isAlmostBounded {R : SetRel A A} (hR : IsBounded R) :
    IsAlmostBounded R :=
  let ⟨_, hn⟩ := hR
  hn.isAlmostBoundedWith.isAlmostBounded

/-- The edge subrelation $P$ of `R` incident to at least one node in `infDegreeNodes R`. -/
def infEdges (R : SetRel A A) : SetRel A A :=
  {p | p ∈ R ∧ (p.1 ∈ infDegreeNodes R ∨ p.2 ∈ infDegreeNodes R)}

/-- Definitional expansion of `infEdges`. -/
theorem infEdges_def (R : SetRel A A) :
    infEdges R = {p | p ∈ R ∧ (p.1 ∈ infDegreeNodes R ∨ p.2 ∈ infDegreeNodes R)} := rfl

/-- Membership characterization for `infEdges`. -/
@[simp, grind =]
theorem mem_infEdges_iff {R : SetRel A A} {p : A × A} :
    p ∈ infEdges R ↔ p ∈ R ∧ (p.1 ∈ infDegreeNodes R ∨ p.2 ∈ infDegreeNodes R) := Iff.rfl

/-- `infEdges R` is a subrelation of `R`. -/
theorem infEdges_subset (R : SetRel A A) : infEdges R ⊆ R := fun _ hp ↦ hp.1

/-- The bounded part $S = R \setminus P$ of `R`, obtained by removing edges incident to
infinite-degree nodes. -/
def boundedPart (R : SetRel A A) : SetRel A A :=
  R \ infEdges R

/-- Definitional expansion of `boundedPart`. -/
theorem boundedPart_def (R : SetRel A A) :
    boundedPart R = R \ infEdges R := rfl

/-- Membership characterization for `boundedPart`. -/
@[simp, grind =]
theorem mem_boundedPart_iff {R : SetRel A A} {p : A × A} :
    p ∈ boundedPart R ↔ p ∈ R ∧ p.1 ∉ infDegreeNodes R ∧ p.2 ∉ infDegreeNodes R := by
  simp only [boundedPart_def, Set.mem_sdiff, mem_infEdges_iff]
  tauto

/-- `boundedPart R` is a subrelation of `R`. -/
theorem boundedPart_subset (R : SetRel A A) : boundedPart R ⊆ R := Set.sdiff_subset

/-- The decomposition $S \cup P = R$ recovers `R`. -/
theorem boundedPart_union_infEdges (R : SetRel A A) :
    boundedPart R ∪ infEdges R = R :=
  Set.sdiff_union_of_subset (infEdges_subset R)

/-- The decomposition $S$ and $P$ are disjoint. -/
theorem disjoint_boundedPart_infEdges (R : SetRel A A) :
    Disjoint (boundedPart R) (infEdges R) :=
  disjoint_sdiff_self_left

/-- If `R` is almost bounded with bound `n`, then `boundedPart R` is bounded with bound `n`. -/
theorem isBoundedWith_boundedPart {R : SetRel A A} {n : ℕ}
    (hR : IsAlmostBoundedWith R n) : IsBoundedWith (boundedPart R) n := by
  intro w
  by_cases hw : w ∈ infDegreeNodes R
  · have hpred : (boundedPart R).pred {w} = ∅ := by
      ext u
      simp only [SetRel.mem_pred_iff, Set.mem_singleton_iff, mem_boundedPart_iff,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro x rfl _ _ hw'
      exact hw' hw
    have hsucc : (boundedPart R).succ w = ∅ := by
      ext u
      simp only [SetRel.mem_succ_iff, mem_boundedPart_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hw' _
      exact hw' hw
    simp [hpred, hsucc]
  · obtain ⟨hf1, hn1, hf2, hn2⟩ := hR.2 w hw
    have hpred : (boundedPart R).pred {w} ⊆ R.pred {w} :=
      SetRel.pred_mono_left (boundedPart_subset R) {w}
    have hsucc : (boundedPart R).succ w ⊆ R.succ w :=
      SetRel.succ_mono (boundedPart_subset R) w
    exact ⟨hf1.subset hpred, (Set.ncard_le_ncard hpred hf1).trans hn1,
      hf2.subset hsucc, (Set.ncard_le_ncard hsucc hf2).trans hn2⟩

/-- If `R` is almost bounded, then `boundedPart R` is bounded. -/
theorem IsAlmostBounded.isBounded_boundedPart {R : SetRel A A} (hR : IsAlmostBounded R) :
    IsBounded (boundedPart R) :=
  let ⟨_, hn⟩ := isAlmostBounded_iff_exists_isAlmostBoundedWith.mp hR
  (isBoundedWith_boundedPart hn).isBounded

end BoundedAndAlmostBounded

/-! ### Distinguishing Sets and Observation on Bounded Degree Extensions -/

section DistinguishingAndObservation

variable {A : Type*}

private lemma exists_sep_mem_notMem {u₁ u₂ : Ultrafilter A} (hne : u₁ ≠ u₂) :
    ∃ X : Set A, X ∈ u₁ ∧ Xᶜ ∈ u₂ := by
  by_contra h
  push Not at h
  apply hne
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · by_contra hnot
    exact (h X hX) (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
  · by_contra hnot
    exact (h Xᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)) (by simpa using hX)

/-- Any finite set of ultrafilters admits pairwise disjoint distinguishing sets `D v ∈ v`
separated across distinct elements of `S`. -/
theorem exists_distinguishing_sets (S : Finset (Ultrafilter A)) :
    ∃ D : Ultrafilter A → Set A,
      ∀ v₁ ∈ S, ∀ v₂ ∈ S, (D v₁ ∈ v₂ ↔ v₁ = v₂) ∧ (v₁ ≠ v₂ → Disjoint (D v₁) (D v₂)) := by
  classical
  let sep : Ultrafilter A → Ultrafilter A → Set A := fun u₁ u₂ ↦
    if h : u₁ = u₂ then Set.univ else Classical.choose (exists_sep_mem_notMem h)
  have hsep_left : ∀ {u₁ u₂ : Ultrafilter A}, u₁ ≠ u₂ → sep u₁ u₂ ∈ u₁ := by
    intro u₁ u₂ hne
    dsimp [sep]; rw [dite_eq_right hne]
    exact (Classical.choose_spec (exists_sep_mem_notMem hne)).1
  have hsep_right : ∀ {u₁ u₂ : Ultrafilter A}, u₁ ≠ u₂ → (sep u₁ u₂)ᶜ ∈ u₂ := by
    intro u₁ u₂ hne
    dsimp [sep]; rw [dite_eq_right hne]
    exact (Classical.choose_spec (exists_sep_mem_notMem hne)).2
  let D : Ultrafilter A → Set A := fun u ↦
    (⋂ v ∈ (S : Set (Ultrafilter A)) \ {u}, sep u v) ∩
      (⋂ v ∈ (S : Set (Ultrafilter A)) \ {u}, (sep v u)ᶜ)
  have hmem_self : ∀ u ∈ S, D u ∈ u := by
    intro u _
    have hfin : ((S : Set (Ultrafilter A)) \ {u}).Finite := S.finite_toSet.sdiff
    refine Filter.inter_mem ?_ ?_
    · refine (Filter.biInter_mem hfin).2 fun v hv ↦ ?_
      exact hsep_left (Ne.symm (Set.mem_singleton_iff.not.mp hv.2))
    · refine (Filter.biInter_mem hfin).2 fun v hv ↦ ?_
      exact hsep_right (Set.mem_singleton_iff.not.mp hv.2)
  have hdisj : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → Disjoint (D v₁) (D v₂) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hv₂' : v₂ ∈ (S : Set (Ultrafilter A)) \ {v₁} := ⟨hv₂, hne.symm⟩
    have hv₁' : v₁ ∈ (S : Set (Ultrafilter A)) \ {v₂} := ⟨hv₁, hne⟩
    have h1 : x ∈ sep v₁ v₂ := Set.mem_iInter₂.1 hx₁.1 v₂ hv₂'
    have h2 : x ∈ (sep v₁ v₂)ᶜ := Set.mem_iInter₂.1 hx₂.2 v₁ hv₁'
    exact h2 h1
  refine ⟨D, fun v₁ hv₁ v₂ hv₂ ↦ ⟨⟨fun hD ↦ ?_, fun heq ↦ heq ▸ hmem_self v₁ hv₁⟩,
    hdisj v₁ hv₁ v₂ hv₂⟩⟩
  by_contra hne
  have hinter : D v₁ ∩ D v₂ ∈ v₂ := Filter.inter_mem hD (hmem_self v₂ hv₂)
  rw [(hdisj v₁ hv₁ v₂ hv₂ hne).inter_eq] at hinter
  exact Ultrafilter.empty_notMem hinter

/-- Any `Set.Finite` set of ultrafilters admits pairwise disjoint distinguishing sets. -/
theorem exists_distinguishing_sets_of_finite {S : Set (Ultrafilter A)} (hS : S.Finite) :
    ∃ D : Ultrafilter A → Set A,
      ∀ v₁ ∈ S, ∀ v₂ ∈ S, (D v₁ ∈ v₂ ↔ v₁ = v₂) ∧ (v₁ ≠ v₂ → Disjoint (D v₁) (D v₂)) := by
  obtain ⟨D, hD⟩ := exists_distinguishing_sets hS.toFinset
  exact ⟨D, fun v₁ hv₁ v₂ hv₂ ↦ hD v₁ (hS.mem_toFinset.mpr hv₁) v₂ (hS.mem_toFinset.mpr hv₂)⟩

private lemma finite_ncard_le_of_not_exists_fin_injective {β : Type*} {s : Set β} {n : ℕ}
    (h : ¬ ∃ f : Fin (n + 1) → β, (∀ i, f i ∈ s) ∧ Function.Injective f) :
    s.Finite ∧ s.ncard ≤ n := by
  rw [← Set.le_encard_iff_exists_fin_injective] at h
  have hlt : s.encard < ((n + 1 : ℕ) : ℕ∞) := lt_of_not_ge h
  have hle : s.encard ≤ (n : ℕ) := Order.le_of_lt_add_one (by simpa [Nat.cast_add] using hlt)
  exact Set.encard_le_coe_iff_finite_ncard_le.mp hle

private lemma finite_succ_ultrafilterExtension_of_isBoundedWith {Q : SetRel A A} {n : ℕ}
    (hQ : IsBoundedWith Q n) (u : Ultrafilter A) :
    (Q.ultrafilterExtension.succ u).Finite ∧ (Q.ultrafilterExtension.succ u).ncard ≤ n := by
  refine finite_ncard_le_of_not_exists_fin_injective ?_
  rintro ⟨v, hv, hinj⟩
  obtain ⟨D, hD⟩ := exists_distinguishing_sets_of_finite (Set.finite_range v)
  have hmem : ∀ i : Fin (n + 1), Q.pred (D (v i)) ∈ u := fun i ↦ by
    have hvi : (u, v i) ∈ Q.ultrafilterExtension := by
      simpa [SetRel.mem_succ_iff] using hv i
    rw [SetRel.mem_ultrafilterExtension_iff] at hvi
    refine hvi (D (v i)) ?_
    have hi : v i ∈ Set.range v := Set.mem_range_self i
    exact (hD (v i) hi (v i) hi).1.2 rfl
  have hinter : (⋂ i : Fin (n + 1), Q.pred (D (v i))) ∈ u :=
    Filter.iInter_mem.2 hmem
  obtain ⟨w, hw⟩ := Ultrafilter.nonempty_of_mem hinter
  have hw_ex : ∀ i : Fin (n + 1), ∃ s ∈ D (v i), (w, s) ∈ Q := fun i ↦ by
    simpa [SetRel.mem_pred_iff] using Set.mem_iInter.1 hw i
  choose s hsD hws using hw_ex
  have hs_inj : Function.Injective s := by
    intro i j hij
    by_contra hne
    have hdisj : Disjoint (D (v i)) (D (v j)) :=
      (hD (v i) (Set.mem_range_self i) (v j) (Set.mem_range_self j)).2
        (fun heq ↦ hne (hinj heq))
    exact Set.disjoint_left.1 hdisj (hsD i) (hij ▸ hsD j)
  have hsub : Set.range s ⊆ Q.succ w := by
    rintro _ ⟨i, rfl⟩
    exact hws i
  have hcard : n + 1 ≤ (Q.succ w).ncard := by
    calc n + 1 = Fintype.card (Fin (n + 1)) := (Fintype.card_fin (n + 1)).symm
      _ = Nat.card (Fin (n + 1)) := (Nat.card_eq_fintype_card).symm
      _ = (Set.range s).ncard := (Set.ncard_range_of_injective hs_inj).symm
      _ ≤ (Q.succ w).ncard := Set.ncard_le_ncard hsub (hQ w).2.2.1
  have hle := (hQ w).2.2.2
  omega

/-- If `R : SetRel A A` is bounded by `n`, then its ultrafilter extension `R.ultrafilterExtension`
is also bounded by `n`. -/
theorem IsBoundedWith.ultrafilterExtension {R : SetRel A A} {n : ℕ} (hR : IsBoundedWith R n) :
    IsBoundedWith R.ultrafilterExtension n := by
  intro u
  obtain ⟨hf_succ, hn_succ⟩ := finite_succ_ultrafilterExtension_of_isBoundedWith hR u
  have hpred_eq : R.ultrafilterExtension.pred {u} = R.inv.ultrafilterExtension.succ u := by
    ext v
    rw [SetRel.mem_pred_iff, SetRel.mem_succ_iff, SetRel.ultrafilterExtension_inv]
    simp
  obtain ⟨hf_pred, hn_pred⟩ := finite_succ_ultrafilterExtension_of_isBoundedWith hR.inv u
  rw [← hpred_eq] at hf_pred hn_pred
  exact ⟨hf_pred, hn_pred, hf_succ, hn_succ⟩

/-- If `R` is bounded, then `R.ultrafilterExtension` is bounded. -/
theorem IsBounded.ultrafilterExtension {R : SetRel A A} (hR : IsBounded R) :
    IsBounded R.ultrafilterExtension :=
  let ⟨_, hn⟩ := hR
  hn.ultrafilterExtension.isBounded

/-- For an almost bounded relation `R` with bound `n`, both `boundedPart R` and
`(boundedPart R).ultrafilterExtension` are bounded with bound `n`. -/
theorem observation_degree_bounded {R : SetRel A A} {n : ℕ} (hR : IsAlmostBoundedWith R n) :
    IsBoundedWith (boundedPart R) n ∧ IsBoundedWith (boundedPart R).ultrafilterExtension n :=
  let hS := isBoundedWith_boundedPart hR
  ⟨hS, hS.ultrafilterExtension⟩

/-- For an almost bounded relation `R`, both `boundedPart R` and
`(boundedPart R).ultrafilterExtension` are bounded. -/
theorem IsAlmostBounded.observation_degree_bounded {R : SetRel A A} (hR : IsAlmostBounded R) :
    IsBounded (boundedPart R) ∧ IsBounded (boundedPart R).ultrafilterExtension :=
  let ⟨_, hn⟩ := isAlmostBounded_iff_exists_isAlmostBoundedWith.mp hR
  let ⟨h1, h2⟩ := Papers.arxiv_2502_09451.observation_degree_bounded hn
  ⟨h1.isBounded, h2.isBounded⟩

/-- On pairs of non-principal ultrafilters of an almost bounded structure, `R.ultrafilterExtension`
agrees with `(boundedPart R).ultrafilterExtension`. -/
theorem mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal {R : SetRel A A}
    (hR : IsAlmostBounded R) {u v : Ultrafilter A}
    (hu : ∀ a : A, u ≠ pure a) (hv : ∀ a : A, v ≠ pure a) :
    (u, v) ∈ R.ultrafilterExtension ↔ (u, v) ∈ (boundedPart R).ultrafilterExtension := by
  refine ⟨fun h X hX ↦ ?_, fun h ↦ SetRel.ultrafilterExtension_mono (boundedPart_subset R) h⟩
  have hfin : (infDegreeNodes R).Finite := hR.1
  have hu_compl : (infDegreeNodes R)ᶜ ∈ u := by
    by_contra hnot
    obtain ⟨a, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hfin
      (by simpa using Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    exact hu a rfl
  have hv_compl : (infDegreeNodes R)ᶜ ∈ v := by
    by_contra hnot
    obtain ⟨a, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hfin
      (by simpa using Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    exact hv a rfl
  have hpred : R.pred (X ∩ (infDegreeNodes R)ᶜ) ∈ u := by
    rw [SetRel.mem_ultrafilterExtension_iff] at h
    exact h _ (Filter.inter_mem hX hv_compl)
  refine Filter.mem_of_superset (Filter.inter_mem hpred hu_compl) ?_
  rintro x ⟨⟨y, ⟨hyX, hy⟩, hxy⟩, hx⟩
  exact ⟨y, hyX, (mem_boundedPart_iff.mpr ⟨hxy, hx, hy⟩)⟩

/-- Splitting `R` into `boundedPart R ∪ infEdges R` commutes with ultrafilter extension. -/
theorem ultrafilterExtension_boundedPart_union_infEdges (R : SetRel A A) :
    (boundedPart R).ultrafilterExtension ∪ (infEdges R).ultrafilterExtension =
      R.ultrafilterExtension := by
  rw [← SetRel.ultrafilterExtension_union, boundedPart_union_infEdges]

end DistinguishingAndObservation

/-! ### Neighborhoods, Reachability, Ultrafilter Roads, and Pointed Isomorphisms -/

section Neighborhoods

variable {A A₁ A₂ A₃ : Type*}

/-- Symmetric closure `{p | p ∈ R ∨ (p.2, p.1) ∈ R}` of a binary relation `R : SetRel A A`. -/
def SymmRel (R : SetRel A A) : SetRel A A :=
  {p | p ∈ R ∨ (p.2, p.1) ∈ R}

/-- Definitional expansion of `SymmRel`. -/
theorem symmRel_def (R : SetRel A A) :
    SymmRel R = {p | p ∈ R ∨ (p.2, p.1) ∈ R} := rfl

/-- Membership characterization for `SymmRel`. -/
@[simp, grind =]
theorem mem_symmRel_iff {R : SetRel A A} {w v : A} :
    (w, v) ∈ SymmRel R ↔ (w, v) ∈ R ∨ (v, w) ∈ R := Iff.rfl

/-- `SymmRel R` equals `R ∪ R.inv`. -/
theorem symmRel_eq_union_inv (R : SetRel A A) : SymmRel R = R ∪ R.inv := rfl

/-- Symmetry of `SymmRel R`. -/
theorem symmRel_symm {R : SetRel A A} {w v : A} (h : (w, v) ∈ SymmRel R) :
    (v, w) ∈ SymmRel R := by
  simpa only [mem_symmRel_iff, or_comm] using h

/-- Symmetry equivalence for `SymmRel R`. -/
theorem symmRel_comm {R : SetRel A A} {w v : A} :
    (w, v) ∈ SymmRel R ↔ (v, w) ∈ SymmRel R :=
  ⟨symmRel_symm, symmRel_symm⟩

/-- `SymmRel` commutes with `SetRel.ultrafilterExtension`. -/
theorem symmRel_ultrafilterExtension (R : SetRel A A) :
    (SymmRel R).ultrafilterExtension = SymmRel R.ultrafilterExtension := by
  rw [symmRel_eq_union_inv, SetRel.ultrafilterExtension_union, SetRel.ultrafilterExtension_inv,
    symmRel_eq_union_inv]

/-- Undirected `n`-step reachability along `SymmRel R`: `v` is reachable from `w` in at most `n`
undirected steps. -/
def ReachIn (R : SetRel A A) : ℕ → A → A → Prop
  | 0, w, v => w = v
  | n + 1, w, v => ReachIn R n w v ∨ ∃ z, ReachIn R n w z ∧ (z, v) ∈ SymmRel R

/-- Base case `n = 0` for `ReachIn`. -/
@[simp]
theorem reachIn_zero {R : SetRel A A} {w v : A} :
    ReachIn R 0 w v ↔ w = v := Iff.rfl

/-- Recursive step `n + 1` for `ReachIn`. -/
theorem reachIn_succ {R : SetRel A A} {n : ℕ} {w v : A} :
    ReachIn R (n + 1) w v ↔ ReachIn R n w v ∨ ∃ z, ReachIn R n w z ∧ (z, v) ∈ SymmRel R :=
  Iff.rfl

/-- One-step characterization of `ReachIn`. -/
theorem reachIn_one_iff {R : SetRel A A} {w v : A} :
    ReachIn R 1 w v ↔ w = v ∨ (w, v) ∈ SymmRel R := by
  simp [ReachIn]

/-- Reflexivity of `ReachIn R n`. -/
@[simp]
theorem reachIn_refl (R : SetRel A A) (n : ℕ) (w : A) : ReachIn R n w w := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

/-- Monotonicity of `ReachIn` in the step bound `n`. -/
theorem reachIn_mono {R : SetRel A A} {m n : ℕ} (hle : m ≤ n) {w v : A}
    (h : ReachIn R m w v) : ReachIn R n w v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- Triangle inequality for `ReachIn`. -/
theorem reachIn_trans {R : SetRel A A} {m n : ℕ} {w z v : A}
    (hwz : ReachIn R m w z) (hzv : ReachIn R n z v) : ReachIn R (m + n) w v := by
  induction n generalizing v with
  | zero =>
    obtain rfl : z = v := hzv
    simpa using hwz
  | succ n ih =>
    rcases hzv with hzn | ⟨y, hzy, hyv⟩
    · exact Or.inl (ih hzn)
    · exact Or.inr ⟨y, ih hzy, hyv⟩

/-- Prepending a step on the left to `ReachIn R n`. -/
theorem reachIn_step_left {R : SetRel A A} {n : ℕ} {w z v : A}
    (hwz : (w, z) ∈ SymmRel R) (hzv : ReachIn R n z v) : ReachIn R (n + 1) w v := by
  have h1 : ReachIn R 1 w z := reachIn_one_iff.mpr (Or.inr hwz)
  rw [Nat.add_comm]
  exact reachIn_trans h1 hzv

/-- Symmetry of `ReachIn R n`. -/
theorem reachIn_symm {R : SetRel A A} {n : ℕ} {w v : A}
    (h : ReachIn R n w v) : ReachIn R n v w := by
  induction n generalizing v with
  | zero => exact h.symm
  | succ n ih =>
    rcases h with hn | ⟨z, hwz, hzv⟩
    · exact Or.inl (ih hn)
    · exact reachIn_step_left (symmRel_symm hzv) (ih hwz)

/-- Symmetry equivalence for `ReachIn R n`. -/
theorem reachIn_comm {R : SetRel A A} {n : ℕ} {w v : A} :
    ReachIn R n w v ↔ ReachIn R n v w :=
  ⟨reachIn_symm, reachIn_symm⟩

/-- The undirected `n`-ball $\langle w \rangle_R^n$ of vertices reachable in $\le n$ steps. -/
def reachBall (R : SetRel A A) (n : ℕ) (w : A) : Set A :=
  {v : A | ReachIn R n w v}

/-- Definitional expansion of `reachBall`. -/
theorem reachBall_def (R : SetRel A A) (n : ℕ) (w : A) :
    reachBall R n w = {v : A | ReachIn R n w v} := rfl

/-- Membership characterization for `reachBall`. -/
@[simp, grind =]
theorem mem_reachBall_iff {R : SetRel A A} {n : ℕ} {w v : A} :
    v ∈ reachBall R n w ↔ ReachIn R n w v := Iff.rfl

/-- The center `w` always lies in `reachBall R n w`. -/
theorem mem_reachBall_self (R : SetRel A A) (n : ℕ) (w : A) : w ∈ reachBall R n w :=
  reachIn_refl R n w

/-- The `0`-ball around `w` is the singleton `{w}`. -/
@[simp]
theorem reachBall_zero (R : SetRel A A) (w : A) : reachBall R 0 w = {w} := by
  ext v; simp [eq_comm]

/-- Recursive formula for `reachBall R (n + 1) w`. -/
theorem reachBall_succ (R : SetRel A A) (n : ℕ) (w : A) :
    reachBall R (n + 1) w = reachBall R n w ∪ (SymmRel R).image (reachBall R n w) :=
  rfl

/-- Monotonicity of `reachBall` in the radius `n`. -/
theorem reachBall_mono {R : SetRel A A} {m n : ℕ} (hle : m ≤ n) (w : A) :
    reachBall R m w ⊆ reachBall R n w :=
  fun _ hv ↦ reachIn_mono hle hv

/-- The connected component $\langle w \rangle_R^\omega = \bigcup_{n} \langle w \rangle_R^n$. -/
def reachOmega (R : SetRel A A) (w : A) : Set A :=
  ⋃ n : ℕ, reachBall R n w

/-- Definitional expansion of `reachOmega`. -/
theorem reachOmega_def (R : SetRel A A) (w : A) :
    reachOmega R w = ⋃ n : ℕ, reachBall R n w := rfl

/-- Membership characterization for `reachOmega`. -/
@[simp, grind =]
theorem mem_reachOmega_iff {R : SetRel A A} {w v : A} :
    v ∈ reachOmega R w ↔ ∃ n : ℕ, ReachIn R n w v := by
  simp [reachOmega]

/-- The center `w` always lies in `reachOmega R w`. -/
theorem mem_reachOmega_self (R : SetRel A A) (w : A) : w ∈ reachOmega R w :=
  mem_reachOmega_iff.mpr ⟨0, rfl⟩

/-- Every `n`-ball around `w` is contained in `reachOmega R w`. -/
theorem reachBall_subset_reachOmega (R : SetRel A A) (n : ℕ) (w : A) :
    reachBall R n w ⊆ reachOmega R w :=
  Set.subset_iUnion (fun m ↦ reachBall R m w) n

/-- In a structure bounded by `d`, every vertex has at most `2 * d` undirected neighbors. -/
theorem IsBoundedWith.finite_symmRel_succ {R : SetRel A A} {d : ℕ}
    (hR : IsBoundedWith R d) (w : A) :
    ((SymmRel R).succ w).Finite ∧ ((SymmRel R).succ w).ncard ≤ 2 * d := by
  have heq : (SymmRel R).succ w = R.succ w ∪ R.pred {w} := by
    ext v; simp [SetRel.mem_succ_iff, SetRel.mem_pred_iff]
  obtain ⟨hf1, hn1, hf2, hn2⟩ := hR w
  rw [heq]
  refine ⟨hf2.union hf1, ?_⟩
  calc (R.succ w ∪ R.pred {w}).ncard
      ≤ (R.succ w).ncard + (R.pred {w}).ncard := Set.ncard_union_le _ _
    _ ≤ d + d := Nat.add_le_add hn2 hn1
    _ = 2 * d := by omega

/-- In a bounded structure, every `n`-ball `reachBall R n w` is finite. -/
theorem IsBoundedWith.finite_reachBall {R : SetRel A A} {d : ℕ}
    (hR : IsBoundedWith R d) (n : ℕ) (w : A) : (reachBall R n w).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [reachBall_succ]
    refine ih.union ?_
    have himg : (SymmRel R).image (reachBall R n w) =
        ⋃ z ∈ reachBall R n w, (SymmRel R).succ z := by
      ext v; simp [SetRel.mem_image, SetRel.mem_succ_iff]
    rw [himg]
    exact ih.biUnion fun z _ ↦ (hR.finite_symmRel_succ z).1

/-- In a `d`-bounded structure, `(reachBall R n w).ncard ≤ (2 * d + 1) ^ n`. -/
theorem IsBoundedWith.ncard_reachBall_le {R : SetRel A A} {d : ℕ}
    (hR : IsBoundedWith R d) (n : ℕ) (w : A) :
    (reachBall R n w).ncard ≤ (2 * d + 1) ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hfin : (reachBall R n w).Finite := hR.finite_reachBall n w
    let s : Finset A := hfin.toFinset
    let nbr : A → Finset A := fun z ↦ (hR.finite_symmRel_succ z).1.toFinset
    have hsub : reachBall R (n + 1) w ⊆ (s : Set A) ∪ ((s.biUnion nbr : Finset A) : Set A) := by
      intro v hv
      rw [reachBall_succ] at hv
      rcases hv with hv | ⟨z, hz, hzv⟩
      · exact Or.inl (hfin.mem_toFinset.mpr hv)
      · right
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨z, hfin.mem_toFinset.mpr hz, (hR.finite_symmRel_succ z).1.mem_toFinset.mpr hzv⟩
    have hsum : ∑ z ∈ s, (nbr z).card ≤ ∑ _z ∈ s, (2 * d) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hnc := (hR.finite_symmRel_succ z).2
      rwa [Set.ncard_eq_toFinset_card _ (hR.finite_symmRel_succ z).1] at hnc
    have hs_card : s.card = (reachBall R n w).ncard :=
      (Set.ncard_eq_toFinset_card _ hfin).symm
    calc (reachBall R (n + 1) w).ncard
        ≤ ((s ∪ s.biUnion nbr : Finset A) : Set A).ncard := by
          rw [Finset.coe_union]; exact Set.ncard_le_ncard hsub
      _ = (s ∪ s.biUnion nbr).card := Set.ncard_coe_finset _
      _ ≤ s.card + (s.biUnion nbr).card := Finset.card_union_le _ _
      _ ≤ s.card + ∑ z ∈ s, (nbr z).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ s.card + ∑ _z ∈ s, (2 * d) := Nat.add_le_add_left hsum _
      _ = s.card * (2 * d + 1) := by simp [mul_add, mul_one]; ring
      _ ≤ (2 * d + 1) ^ n * (2 * d + 1) := by
          rw [hs_card]; exact Nat.mul_le_mul_right _ ih
      _ = (2 * d + 1) ^ (n + 1) := by ring

/-- In a bounded structure, every connected component `reachOmega R w` is countable. -/
theorem IsBoundedWith.countable_reachOmega {R : SetRel A A} {d : ℕ}
    (hR : IsBoundedWith R d) (w : A) : (reachOmega R w).Countable :=
  Set.countable_iUnion fun n ↦ (hR.finite_reachBall n w).countable

/-- A pointed isomorphism between the `n`-balls `reachBall R₁ n w₁` and `reachBall R₂ n w₂`. -/
structure PointedBallIso (R₁ : SetRel A₁ A₁) (R₂ : SetRel A₂ A₂) (n : ℕ) (w₁ : A₁) (w₂ : A₂)
    where
  /-- Underlying bijection between the `n`-balls. -/
  toEquiv : reachBall R₁ n w₁ ≃ reachBall R₂ n w₂
  /-- The root `w₁` maps to `w₂`. -/
  map_root : toEquiv ⟨w₁, mem_reachBall_self R₁ n w₁⟩ = ⟨w₂, mem_reachBall_self R₂ n w₂⟩
  /-- The bijection preserves and reflects the binary relations on both balls. -/
  map_rel_iff' : ∀ x y : reachBall R₁ n w₁,
    ((toEquiv x : A₂), (toEquiv y : A₂)) ∈ R₂ ↔ (x.1, y.1) ∈ R₁

instance {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂} :
    CoeFun (PointedBallIso R₁ R₂ n w₁ w₂)
      (fun _ ↦ reachBall R₁ n w₁ → reachBall R₂ n w₂) :=
  ⟨fun f ↦ f.toEquiv⟩

@[ext]
theorem PointedBallIso.ext {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    {f g : PointedBallIso R₁ R₂ n w₁ w₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [PointedBallIso.mk.injEq]; exact Equiv.ext h

/-- Evaluating a `PointedBallIso` at the root yields the target root. -/
@[simp]
theorem PointedBallIso.apply_root {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) :
    f ⟨w₁, mem_reachBall_self R₁ n w₁⟩ = ⟨w₂, mem_reachBall_self R₂ n w₂⟩ :=
  f.map_root

/-- A `PointedBallIso` preserves and reflects the relation. -/
theorem PointedBallIso.map_rel_iff {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) (x y : reachBall R₁ n w₁) :
    ((f x : A₂), (f y : A₂)) ∈ R₂ ↔ (x.1, y.1) ∈ R₁ :=
  f.map_rel_iff' x y

/-- A `PointedBallIso` preserves and reflects the symmetric relation `SymmRel`. -/
theorem PointedBallIso.map_symmRel_iff {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) (x y : reachBall R₁ n w₁) :
    ((f x : A₂), (f y : A₂)) ∈ SymmRel R₂ ↔ (x.1, y.1) ∈ SymmRel R₁ := by
  simp only [mem_symmRel_iff, f.map_rel_iff]

/-- Identity `PointedBallIso`. -/
def PointedBallIso.refl (R : SetRel A A) (n : ℕ) (w : A) : PointedBallIso R R n w w where
  toEquiv := Equiv.refl _
  map_root := rfl
  map_rel_iff' _ _ := Iff.rfl

/-- Inverse `PointedBallIso`. -/
def PointedBallIso.symm {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedBallIso R₁ R₂ n w₁ w₂) : PointedBallIso R₂ R₁ n w₂ w₁ where
  toEquiv := f.toEquiv.symm
  map_root := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
  map_rel_iff' x y := by
    have h := f.map_rel_iff' (f.toEquiv.symm x) (f.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of `PointedBallIso`s. -/
def PointedBallIso.trans {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {R₃ : SetRel A₃ A₃}
    {n : ℕ} {w₁ : A₁} {w₂ : A₂} {w₃ : A₃}
    (f : PointedBallIso R₁ R₂ n w₁ w₂) (g : PointedBallIso R₂ R₃ n w₂ w₃) :
    PointedBallIso R₁ R₃ n w₁ w₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_root := by simp [f.map_root, g.map_root]
  map_rel_iff' x y := (g.map_rel_iff' (f.toEquiv x) (f.toEquiv y)).trans (f.map_rel_iff' x y)

private lemma reachIn_map_of_pointedBallIso {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n k : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) (hk : k ≤ n)
    (x : reachBall R₁ n w₁) (hx : ReachIn R₁ k w₁ x.1) :
    ReachIn R₂ k w₂ (f x : A₂) := by
  induction k generalizing x with
  | zero =>
    have hxeq : x = ⟨w₁, mem_reachBall_self R₁ n w₁⟩ := Subtype.ext hx.symm
    rw [hxeq, f.apply_root]
    rfl
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rcases hx with hxk | ⟨z, hwz, hzx⟩
    · exact Or.inl (ih hk' x hxk)
    · have hz_ball : z ∈ reachBall R₁ n w₁ := reachIn_mono hk' hwz
      exact Or.inr ⟨(f ⟨z, hz_ball⟩ : A₂), ih hk' ⟨z, hz_ball⟩ hwz,
        (f.map_symmRel_iff ⟨z, hz_ball⟩ x).mpr hzx⟩

/-- A `PointedBallIso` preserves `ReachIn` distance from the root up to `n`. -/
theorem PointedBallIso.reachIn_map_iff {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {n k : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) (hk : k ≤ n)
    (x : reachBall R₁ n w₁) :
    ReachIn R₂ k w₂ (f x : A₂) ↔ ReachIn R₁ k w₁ x.1 := by
  refine ⟨fun hx₂ ↦ ?_, reachIn_map_of_pointedBallIso f hk x⟩
  have hback := reachIn_map_of_pointedBallIso f.symm hk (f x) hx₂
  simpa [PointedBallIso.symm] using hback

/-- Restricting a `PointedBallIso` of radius `n` to any radius `m ≤ n`. -/
def PointedBallIso.restrict {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {m n : ℕ}
    {w₁ : A₁} {w₂ : A₂} (f : PointedBallIso R₁ R₂ n w₁ w₂) (hm : m ≤ n) :
    PointedBallIso R₁ R₂ m w₁ w₂ where
  toEquiv :=
    { toFun := fun x ↦ ⟨(f ⟨x.1, reachIn_mono hm x.2⟩ : A₂),
        (f.reachIn_map_iff hm ⟨x.1, reachIn_mono hm x.2⟩).mpr x.2⟩
      invFun := fun y ↦ ⟨(f.symm ⟨y.1, reachIn_mono hm y.2⟩ : A₁),
        (f.symm.reachIn_map_iff hm ⟨y.1, reachIn_mono hm y.2⟩).mpr y.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        change ((f.toEquiv.symm (f.toEquiv ⟨x.1, _⟩) : reachBall R₁ n w₁) : A₁) = x.1
        simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        change ((f.toEquiv (f.toEquiv.symm ⟨y.1, _⟩) : reachBall R₂ n w₂) : A₂) = y.1
        simp }
  map_root := by
    apply Subtype.ext
    change (f ⟨w₁, mem_reachBall_self R₁ n w₁⟩ : A₂) = w₂
    rw [f.apply_root]
  map_rel_iff' x y :=
    f.map_rel_iff' ⟨x.1, reachIn_mono hm x.2⟩ ⟨y.1, reachIn_mono hm y.2⟩

/-- A pointed isomorphism between the connected components `reachOmega R₁ w₁` and
`reachOmega R₂ w₂`. -/
structure PointedOmegaIso (R₁ : SetRel A₁ A₁) (R₂ : SetRel A₂ A₂) (w₁ : A₁) (w₂ : A₂) where
  /-- Underlying bijection between the `ω`-neighborhoods. -/
  toEquiv : reachOmega R₁ w₁ ≃ reachOmega R₂ w₂
  /-- The root `w₁` maps to `w₂`. -/
  map_root : toEquiv ⟨w₁, mem_reachOmega_self R₁ w₁⟩ = ⟨w₂, mem_reachOmega_self R₂ w₂⟩
  /-- The bijection preserves and reflects the binary relations on both components. -/
  map_rel_iff' : ∀ x y : reachOmega R₁ w₁,
    ((toEquiv x : A₂), (toEquiv y : A₂)) ∈ R₂ ↔ (x.1, y.1) ∈ R₁

instance {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂} :
    CoeFun (PointedOmegaIso R₁ R₂ w₁ w₂) (fun _ ↦ reachOmega R₁ w₁ → reachOmega R₂ w₂) :=
  ⟨fun f ↦ f.toEquiv⟩

@[ext]
theorem PointedOmegaIso.ext {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂}
    {f g : PointedOmegaIso R₁ R₂ w₁ w₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [PointedOmegaIso.mk.injEq]; exact Equiv.ext h

/-- Evaluating a `PointedOmegaIso` at the root yields the target root. -/
@[simp]
theorem PointedOmegaIso.apply_root {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedOmegaIso R₁ R₂ w₁ w₂) :
    f ⟨w₁, mem_reachOmega_self R₁ w₁⟩ = ⟨w₂, mem_reachOmega_self R₂ w₂⟩ :=
  f.map_root

/-- A `PointedOmegaIso` preserves and reflects the relation. -/
theorem PointedOmegaIso.map_rel_iff {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedOmegaIso R₁ R₂ w₁ w₂) (x y : reachOmega R₁ w₁) :
    ((f x : A₂), (f y : A₂)) ∈ R₂ ↔ (x.1, y.1) ∈ R₁ :=
  f.map_rel_iff' x y

/-- A `PointedOmegaIso` preserves and reflects `SymmRel`. -/
theorem PointedOmegaIso.map_symmRel_iff {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂}
    {w₁ : A₁} {w₂ : A₂} (f : PointedOmegaIso R₁ R₂ w₁ w₂) (x y : reachOmega R₁ w₁) :
    ((f x : A₂), (f y : A₂)) ∈ SymmRel R₂ ↔ (x.1, y.1) ∈ SymmRel R₁ := by
  simp only [mem_symmRel_iff, f.map_rel_iff]

/-- Identity `PointedOmegaIso`. -/
def PointedOmegaIso.refl (R : SetRel A A) (w : A) : PointedOmegaIso R R w w where
  toEquiv := Equiv.refl _
  map_root := rfl
  map_rel_iff' _ _ := Iff.rfl

/-- Inverse `PointedOmegaIso`. -/
def PointedOmegaIso.symm {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedOmegaIso R₁ R₂ w₁ w₂) : PointedOmegaIso R₂ R₁ w₂ w₁ where
  toEquiv := f.toEquiv.symm
  map_root := f.toEquiv.symm_apply_eq.mpr f.map_root.symm
  map_rel_iff' x y := by
    have h := f.map_rel_iff' (f.toEquiv.symm x) (f.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of `PointedOmegaIso`s. -/
def PointedOmegaIso.trans {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {R₃ : SetRel A₃ A₃}
    {w₁ : A₁} {w₂ : A₂} {w₃ : A₃}
    (f : PointedOmegaIso R₁ R₂ w₁ w₂) (g : PointedOmegaIso R₂ R₃ w₂ w₃) :
    PointedOmegaIso R₁ R₃ w₁ w₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_root := by simp [f.map_root, g.map_root]
  map_rel_iff' x y := (g.map_rel_iff' (f.toEquiv x) (f.toEquiv y)).trans (f.map_rel_iff' x y)

/-- A `PointedOmegaIso` preserves `ReachIn` distance from the root. -/
theorem PointedOmegaIso.reachIn_map {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂}
    {w₁ : A₁} {w₂ : A₂} (f : PointedOmegaIso R₁ R₂ w₁ w₂) (k : ℕ)
    (x : reachOmega R₁ w₁) (hx : ReachIn R₁ k w₁ x.1) :
    ReachIn R₂ k w₂ (f x : A₂) := by
  induction k generalizing x with
  | zero =>
    have hxeq : x = ⟨w₁, mem_reachOmega_self R₁ w₁⟩ := Subtype.ext hx.symm
    rw [hxeq, f.apply_root]
    rfl
  | succ k ih =>
    rcases hx with hxk | ⟨z, hwz, hzx⟩
    · exact Or.inl (ih x hxk)
    · have hz_om : z ∈ reachOmega R₁ w₁ := reachBall_subset_reachOmega R₁ k w₁ hwz
      exact Or.inr ⟨(f ⟨z, hz_om⟩ : A₂), ih ⟨z, hz_om⟩ hwz,
        (f.map_symmRel_iff ⟨z, hz_om⟩ x).mpr hzx⟩

/-- A `PointedOmegaIso` restricts to a `PointedBallIso` for every radius `n : ℕ`. -/
def PointedOmegaIso.toBallIso {R₁ : SetRel A₁ A₁} {R₂ : SetRel A₂ A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedOmegaIso R₁ R₂ w₁ w₂) (n : ℕ) : PointedBallIso R₁ R₂ n w₁ w₂ where
  toEquiv :=
    { toFun := fun x ↦
        ⟨(f ⟨x.1, reachBall_subset_reachOmega R₁ n w₁ x.2⟩ : A₂),
          f.reachIn_map n ⟨x.1, reachBall_subset_reachOmega R₁ n w₁ x.2⟩ x.2⟩
      invFun := fun y ↦
        ⟨(f.symm ⟨y.1, reachBall_subset_reachOmega R₂ n w₂ y.2⟩ : A₁),
          f.symm.reachIn_map n ⟨y.1, reachBall_subset_reachOmega R₂ n w₂ y.2⟩ y.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        change ((f.toEquiv.symm (f.toEquiv ⟨x.1, _⟩) : reachOmega R₁ w₁) : A₁) = x.1
        simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        change ((f.toEquiv (f.toEquiv.symm ⟨y.1, _⟩) : reachOmega R₂ w₂) : A₂) = y.1
        simp }
  map_root := by
    apply Subtype.ext
    change (f ⟨w₁, mem_reachOmega_self R₁ w₁⟩ : A₂) = w₂
    rw [f.apply_root]
  map_rel_iff' x y :=
    f.map_rel_iff' ⟨x.1, reachBall_subset_reachOmega R₁ n w₁ x.2⟩
      ⟨y.1, reachBall_subset_reachOmega R₁ n w₁ y.2⟩

/-- An oriented `Q.ultrafilterExtension`-road from `u` to `v` recording the step directions. -/
inductive UeRoad {A : Type*} (Q : SetRel A A) (u : Ultrafilter A) : Ultrafilter A → Type _
  | nil : UeRoad Q u u
  | fwd {z v : Ultrafilter A} :
      UeRoad Q u z → (z, v) ∈ Q.ultrafilterExtension → UeRoad Q u v
  | bwd {z v : Ultrafilter A} :
      UeRoad Q u z → (v, z) ∈ Q.ultrafilterExtension → UeRoad Q u v

/-- The ultrafilter road set $\Delta(X, Q^{\mathrm{ue}}[\overline{w}])$ built from a base
set `X : Set A` and distinguishing sets `D`. -/
def UeRoad.eval {Q : SetRel A A} (D : Ultrafilter A → Set A) (X : Set A) {u : Ultrafilter A} :
    ∀ {v : Ultrafilter A}, UeRoad Q u v → Set A
  | _, .nil => X
  | v, .fwd r _ => Q.image (eval D X r) ∩ D v
  | v, .bwd r _ => Q.pred (eval D X r) ∩ D v

/-- Every `ReachIn Q.ultrafilterExtension n u v` is witnessed by an `UeRoad Q u v`. -/
theorem nonempty_ueRoad_of_reachIn {Q : SetRel A A} {n : ℕ} {u v : Ultrafilter A}
    (h : ReachIn Q.ultrafilterExtension n u v) : Nonempty (UeRoad Q u v) := by
  induction n generalizing v with
  | zero =>
    obtain rfl : u = v := h
    exact ⟨.nil⟩
  | succ n ih =>
    rcases h with hn | ⟨z, huz, hzv⟩
    · exact ih hn
    · obtain ⟨r⟩ := ih huz
      rcases hzv with hfwd | hbwd
      · exact ⟨.fwd r hfwd⟩
      · exact ⟨.bwd r hbwd⟩

/-- If `X ∈ u` and `D w ∈ w` at every visited ultrafilter, then `r.eval D X ∈ v`. -/
theorem UeRoad.mem_eval {Q : SetRel A A} {D : Ultrafilter A → Set A} {X : Set A}
    (hD : ∀ w : Ultrafilter A, D w ∈ w) {u v : Ultrafilter A} (hX : X ∈ u) (r : UeRoad Q u v) :
    r.eval D X ∈ v := by
  induction r with
  | nil => exact hX
  | @fwd z v r hzv ih =>
    refine Filter.inter_mem ?_ (hD v)
    exact (SetRel.mem_ultrafilterExtension_iff_image.mp hzv) _ ih
  | @bwd z v r hvz ih =>
    refine Filter.inter_mem ?_ (hD v)
    exact hvz _ ih

end Neighborhoods

/-! ### Non-Vacuity and Sharpness Sanity Witnesses -/

section Witnesses

/-- Sanity witness: the successor relation on $\mathbb{N}$ is bounded with bound `1`, and not
bounded with bound `0`. -/
theorem natSuccRel_isBoundedWith :
    let R : SetRel ℕ ℕ := {p | p.2 = p.1 + 1}
    IsBoundedWith R 1 ∧ ¬ IsBoundedWith R 0 := by
  intro R
  refine ⟨fun w ↦ ?_, fun h0 ↦ ?_⟩
  · have hsucc : R.succ w = {w + 1} := by
      ext v; simp [R, SetRel.mem_succ_iff]
    have hpred : R.pred {w} = if w = 0 then ∅ else {w - 1} := by
      ext u
      simp only [R, SetRel.mem_pred_iff, Set.mem_singleton_iff, exists_eq_right, Set.mem_ofPred_eq]
      split_ifs with hw
      · subst hw; simp
      · simp only [Set.mem_singleton_iff]; omega
    rw [hsucc, hpred]
    split_ifs <;> simp
  · have hsucc0 : (R.succ 0).ncard ≤ 0 := (h0 0).2.2.2
    have hsucc : R.succ 0 = {1} := by ext v; simp [R, SetRel.mem_succ_iff]
    rw [hsucc, Set.ncard_singleton] at hsucc0
    omega

/-- Sharpness witness: adjoining an infinite-degree star at `0` to the shifted successor relation
on $\mathbb{N}$ yields a relation that is almost bounded with bound `2` (and not `1`), has
`infDegreeNodes = {0}`, is not bounded, and decomposes into a `2`-bounded `boundedPart`. -/
theorem natStarSuccRel_isAlmostBoundedWith :
    let R : SetRel ℕ ℕ := {p | (p.1 = 0 ∧ p.2 ≥ 1) ∨ (p.1 ≥ 1 ∧ p.2 = p.1 + 1)}
    infDegreeNodes R = {0} ∧
      IsAlmostBoundedWith R 2 ∧
      ¬ IsAlmostBoundedWith R 1 ∧
      ¬ IsBounded R ∧
      IsBoundedWith (boundedPart R) 2 := by
  intro R
  have hsucc0 : R.succ 0 = {k : ℕ | 1 ≤ k} := by
    ext v; simp [R, SetRel.mem_succ_iff]
  have hinf0 : (R.succ 0).Infinite := by
    rw [hsucc0]
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1)
      (fun _ _ h ↦ Nat.succ.inj h) (fun n ↦ by simp)
  have hpred_pos : ∀ w : ℕ, w ≥ 1 → R.pred {w} = if w = 1 then {0} else {0, w - 1} := by
    intro w hw
    ext u
    simp only [R, SetRel.mem_pred_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [exists_eq_left]
    split_ifs with hw1
    · subst hw1; simp only [Set.mem_singleton_iff]; omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hsucc_pos : ∀ w : ℕ, w ≥ 1 → R.succ w = {w + 1} := by
    intro w hw; ext v; simp only [R, SetRel.mem_succ_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    omega
  have hnodes : infDegreeNodes R = {0} := by
    ext w
    simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ Or.inr hinf0⟩
    by_contra hw0
    have hw1 : w ≥ 1 := Nat.one_le_iff_ne_zero.mpr hw0
    rcases hw with hpi | hsi
    · rw [hpred_pos w hw1] at hpi
      split_ifs at hpi
      · exact hpi (Set.finite_singleton 0)
      · exact hpi ((Set.finite_singleton (w - 1)).insert 0)
    · rw [hsucc_pos w hw1] at hsi
      exact hsi (Set.finite_singleton (w + 1))
  have halmost : IsAlmostBoundedWith R 2 := by
    refine ⟨hnodes ▸ Set.finite_singleton 0, fun w hw ↦ ?_⟩
    rw [hnodes, Set.mem_singleton_iff] at hw
    have hw1 : w ≥ 1 := Nat.one_le_iff_ne_zero.mpr hw
    rw [hpred_pos w hw1, hsucc_pos w hw1]
    split_ifs with hw1'
    · simp
    · refine ⟨(Set.finite_singleton _).insert 0, ?_, Set.finite_singleton _, by simp⟩
      have hne0 : (0 : ℕ) ∉ ({w - 1} : Set ℕ) := by
        simp only [Set.mem_singleton_iff]; omega
      rw [Set.ncard_insert_of_notMem hne0 (Set.finite_singleton _), Set.ncard_singleton]
  have hnot1 : ¬ IsAlmostBoundedWith R 1 := by
    intro h1
    have hw2 : (2 : ℕ) ∉ infDegreeNodes R := by rw [hnodes]; simp
    have hcard := (h1.2 2 hw2).2.1
    rw [hpred_pos 2 (by omega)] at hcard
    simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hcard
    have h01 : (0 : ℕ) ≠ 1 := by omega
    rw [Set.ncard_pair h01] at hcard
    omega
  have hnotb : ¬ IsBounded R := by
    rintro ⟨n, hn⟩
    exact hinf0 (hn 0).2.2.1
  exact ⟨hnodes, halmost, hnot1, hnotb, isBoundedWith_boundedPart halmost⟩

end Witnesses

end Papers.arxiv_2502_09451
