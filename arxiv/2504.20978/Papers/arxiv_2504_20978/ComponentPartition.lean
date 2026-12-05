module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2504_20978.Defs

import PaperLib.Combinatorics.SimpleGraph.RecoloringProduct
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Component-Wise Partitions and Equivalence Classes (Section 4.2)

This module develops the properties of component-wise color partitions (`def:comp-partition`) and
formalizes the paw graph counterexample (`fig:paw`) from Shamil Asgarli, Sara Krehbiel, and
Howard W. Levinson, "Coloring graphs as complete graph invariants" (`arXiv:2504.20978`,
`paper.tex:914-957`):

1. **Component-wise partition structure**:
   - `compPartition_card`: `(compPartition α c).ncard = (compColorImage α c).card`.
   - `compPartition_restricted_isPartition`: restriction of `compPartition α c` to `↥c` forms a
     `Setoid.IsPartition`.
   - `compPartition_union_isPartition`: union of `compPartition α c` across all components `c`
     forms a `Setoid.IsPartition` on `V`.
   - `areEquivalentColorings_iff_compPartition_eq`: two `k`-colorings belong to the same
     `S_k^d`-orbit iff they induce the same component-wise partition `compPartition α c` on every
     connected component `c`.
2. **Paw graph example (`fig:paw`)**:
   - `pawGraph`, `pawGraph_connected`, `pawGraph_chromaticNumber`: the `4`-vertex paw graph is
     connected with chromatic number `3`.
   - `pawAlpha`, `pawBeta`: non-equivalent link `4`-colorings `(0, 1, 2, 0)` and `(2, 1, 2, 0)`
     (corresponding to `(1, 2, 3, 1)` and `(3, 2, 3, 1)`) having equal component-wise integer
     partition `{2, 1, 1}` (`paw_compIntPartition_eq`) yet distinct component-wise partitions
     (`paw_compPartition_ne`) and `¬ AreEquivalentColorings pawAlpha pawBeta`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section ComponentPartitions

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

@[simp]
theorem compColorClass_nonempty_iff {α : G.Coloring (Fin k)} {c : G.ConnectedComponent}
    {a : Fin k} :
    (compColorClass α c a).Nonempty ↔ a ∈ compColorImage α c := by
  simp only [Set.Nonempty, mem_compColorClass, mem_compColorImage]

theorem compColorClass_injOn (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    (compColorImage α c : Set (Fin k)).InjOn (compColorClass α c) := by
  intro a ha b hb hab
  obtain ⟨v, hv, rfl⟩ := mem_compColorImage.mp (Finset.mem_coe.mp ha)
  have hmem : v ∈ compColorClass α c b := by
    rw [← hab]
    exact mem_compColorClass.mpr ⟨hv, rfl⟩
  exact (mem_compColorClass.mp hmem).2

theorem compPartition_eq_image (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    compPartition α c = compColorClass α c '' (compColorImage α c : Set (Fin k)) := by
  ext S
  simp only [mem_compPartition, Set.mem_image, Finset.mem_coe, eq_comm]

/-- The number of parts in `compPartition α c` equals the number of colors used on `c`. -/
theorem compPartition_card (α : G.Coloring (Fin k)) (c : G.ConnectedComponent) :
    (compPartition α c).ncard = (compColorImage α c).card := by
  rw [compPartition_eq_image, (compColorClass_injOn α c).ncard_image, Set.ncard_coe_finset]

theorem compColorClass_disjoint {α : G.Coloring (Fin k)} {c₁ c₂ : G.ConnectedComponent}
    {a₁ a₂ : Fin k} (h : c₁ ≠ c₂ ∨ a₁ ≠ a₂) :
    Disjoint (compColorClass α c₁ a₁) (compColorClass α c₂ a₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_compColorClass] at hv₁ hv₂
  rcases h with hne | hne
  · exact hne (hv₁.1.symm.trans hv₂.1)
  · exact hne (hv₁.2.symm.trans hv₂.2)

/-- Restricting `compPartition α c` to the vertex subtype `↥c` yields a partition of `↥c`. -/
theorem compPartition_restricted_isPartition (α : G.Coloring (Fin k))
    (c : G.ConnectedComponent) :
    Setoid.IsPartition
      {S : Set ↥c | ∃ S' ∈ compPartition α c, S = Subtype.val ⁻¹' S'} := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro S₁ ⟨S₁', hS₁, rfl⟩ S₂ ⟨S₂', hS₂, rfl⟩ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨a₁, _, rfl⟩ := mem_compPartition.mp hS₁
    obtain ⟨a₂, _, rfl⟩ := mem_compPartition.mp hS₂
    have ha₁ : α v.1 = a₁ := (mem_compColorClass.mp hv₁).2
    have ha₂ : α v.1 = a₂ := (mem_compColorClass.mp hv₂).2
    have ha : a₁ = a₂ := ha₁.symm.trans ha₂
    subst ha
    exact hne rfl
  · intro v
    refine ⟨Subtype.val ⁻¹' compColorClass α c (α v.1), ⟨compColorClass α c (α v.1),
      mem_compPartition.mpr ⟨α v.1, mem_compColorImage.mpr ⟨v.1, v.2, rfl⟩, rfl⟩, rfl⟩,
      mem_compColorClass.mpr ⟨v.2, rfl⟩⟩
  · rintro ⟨S', hS', hEmpty⟩
    obtain ⟨a, ha, rfl⟩ := mem_compPartition.mp hS'
    obtain ⟨v, hv, hva⟩ := mem_compColorImage.mp ha
    have hmem : (⟨v, hv⟩ : ↥c) ∈ Subtype.val ⁻¹' compColorClass α c a :=
      mem_compColorClass.mpr ⟨hv, hva⟩
    rw [← hEmpty] at hmem
    exact hmem

/-- Taking the union of `compPartition α c` across all connected components `c` yields a
partition of `V`. -/
theorem compPartition_union_isPartition (α : G.Coloring (Fin k)) :
    Setoid.IsPartition
      {S : Set V | ∃ c : G.ConnectedComponent, S ∈ compPartition α c} := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro S₁ ⟨c₁, hS₁⟩ S₂ ⟨c₂, hS₂⟩ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨a₁, _, rfl⟩ := mem_compPartition.mp hS₁
    obtain ⟨a₂, _, rfl⟩ := mem_compPartition.mp hS₂
    rw [mem_compColorClass] at hv₁ hv₂
    have hc : c₁ = c₂ := hv₁.1.symm.trans hv₂.1
    have ha : a₁ = a₂ := hv₁.2.symm.trans hv₂.2
    subst hc; subst ha
    exact hne rfl
  · intro v
    let c := G.connectedComponentMk v
    refine ⟨compColorClass α c (α v), ⟨c, mem_compPartition.mpr ⟨α v,
      mem_compColorImage.mpr ⟨v, rfl, rfl⟩, rfl⟩⟩, mem_compColorClass.mpr ⟨rfl, rfl⟩⟩
  · rintro ⟨c, hS⟩
    obtain ⟨a, ha, hEmpty⟩ := mem_compPartition.mp hS
    obtain ⟨v, hv, hva⟩ := mem_compColorImage.mp ha
    have hmem : v ∈ compColorClass α c a := mem_compColorClass.mpr ⟨hv, hva⟩
    rw [← hEmpty] at hmem
    exact hmem

/-- Two `k`-colorings of `G` lie in the same `S_k^d`-orbit iff they induce identical
component-wise partitions on every connected component. -/
theorem areEquivalentColorings_iff_compPartition_eq {α β : G.Coloring (Fin k)} :
    AreEquivalentColorings α β ↔
      ∀ c : G.ConnectedComponent, compPartition α c = compPartition β c := by
  classical
  rw [areEquivalentColorings_iff]
  constructor
  · rintro ⟨σ, rfl⟩ c
    exact (compPartition_componentPermAct σ α c).symm
  · intro hpart
    have hmatch : ∀ c : G.ConnectedComponent, ∀ a ∈ compColorImage α c,
        ∃ b ∈ compColorImage β c, compColorClass α c a = compColorClass β c b := by
      intro c a ha
      have hmem : compColorClass α c a ∈ compPartition β c := by
        rw [← hpart c, mem_compPartition]
        exact ⟨a, ha, rfl⟩
      exact mem_compPartition.mp hmem
    have hcard : ∀ c : G.ConnectedComponent,
        ((compColorImage α c)ᶜ : Finset (Fin k)).card =
          ((compColorImage β c)ᶜ : Finset (Fin k)).card := by
      intro c
      rw [Finset.card_compl, Finset.card_compl, ← compPartition_card α c,
        ← compPartition_card β c, hpart c]
    let σFun : G.ConnectedComponent → Fin k → Fin k := fun c a ↦
      if ha : a ∈ compColorImage α c then (hmatch c a ha).choose
      else (Finset.equivOfCardEq (hcard c) ⟨a, Finset.mem_compl.mpr ha⟩).1
    have hσ_inj : ∀ c, Function.Injective (σFun c) := by
      intro c a₁ a₂ heq
      dsimp only [σFun] at heq
      split_ifs at heq with ha₁ ha₂ ha₂
      · have h1 := (hmatch c a₁ ha₁).choose_spec.2
        have h2 := (hmatch c a₂ ha₂).choose_spec.2
        rw [heq] at h1
        exact compColorClass_injOn (α := α) (c := c) ha₁ ha₂ (h1.trans h2.symm)
      · exfalso
        have hmem1 := (hmatch c a₁ ha₁).choose_spec.1
        have hnot2 := Finset.mem_compl.mp
          (Finset.equivOfCardEq (hcard c) ⟨a₂, Finset.mem_compl.mpr ha₂⟩).2
        exact hnot2 (heq ▸ hmem1)
      · exfalso
        have hmem2 := (hmatch c a₂ ha₂).choose_spec.1
        have hnot1 := Finset.mem_compl.mp
          (Finset.equivOfCardEq (hcard c) ⟨a₁, Finset.mem_compl.mpr ha₁⟩).2
        exact hnot1 (heq.symm ▸ hmem2)
      · have hsub : (⟨a₁, Finset.mem_compl.mpr ha₁⟩ :
            ↥((compColorImage α c)ᶜ : Finset (Fin k))) =
            ⟨a₂, Finset.mem_compl.mpr ha₂⟩ :=
          (Finset.equivOfCardEq (hcard c)).injective (Subtype.ext heq)
        exact congrArg Subtype.val hsub
    let σ : G.ConnectedComponent → Equiv.Perm (Fin k) := fun c ↦
      Equiv.ofBijective (σFun c) (Finite.injective_iff_bijective.mp (hσ_inj c))
    refine ⟨σ, DFunLike.ext _ _ fun v ↦ ?_⟩
    rw [componentPermAct_apply]
    let c := G.connectedComponentMk v
    have hv : v ∈ c := rfl
    have ha : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hv, rfl⟩
    change σFun c (α v) = β v
    dsimp only [σFun]
    split_ifs
    have hvmem : v ∈ compColorClass β c (hmatch c (α v) ha).choose := by
      rw [← (hmatch c (α v) ha).choose_spec.2]
      exact mem_compColorClass.mpr ⟨hv, rfl⟩
    exact (mem_compColorClass.mp hvmem).2.symm

end ComponentPartitions

section PawExample

/-- The `4`-vertex paw graph (`0-1-2-3-1`, corresponding to `v_1-v_2-v_3-v_4-v_2`). -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
  symm := ⟨fun u v ↦ by tauto⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

@[simp]
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  rfl

/-- `pawGraph` is connected. -/
theorem pawGraph_connected : pawGraph.Connected := by
  have h1 : ∀ u : Fin 4, pawGraph.Reachable u 1 := fun u ↦ by
    fin_cases u
    · exact Adj.reachable (by rw [pawGraph_adj]; decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by rw [pawGraph_adj]; decide)
    · exact Adj.reachable (by rw [pawGraph_adj]; decide)
  exact ⟨fun u v ↦ (h1 u).trans (h1 v).symm⟩

/-- The unique connected component of `pawGraph`. -/
def pawComp : pawGraph.ConnectedComponent := pawGraph.connectedComponentMk 0

theorem pawComp_def : pawComp = pawGraph.connectedComponentMk 0 := by rfl

theorem pawGraph_mem_comp (v : Fin 4) : v ∈ pawComp := by
  change pawGraph.connectedComponentMk v = pawComp
  rw [pawComp_def]
  exact ConnectedComponent.sound (pawGraph_connected.preconnected v 0)

private lemma pawComp_eq (c : pawGraph.ConnectedComponent) : c = pawComp := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact pawGraph_mem_comp v

/-- `pawGraph` has chromatic number `3`. -/
theorem pawGraph_chromaticNumber : pawGraph.chromaticNumber = 3 := by
  have hle : pawGraph.chromaticNumber ≤ 3 := by
    let col : pawGraph.Coloring (Fin 3) :=
      Coloring.mk ![0, 1, 2, 0] fun {u v} hadj huv ↦ by
        rw [pawGraph_adj] at hadj
        fin_cases u <;> fin_cases v <;> simp_all
    simpa [Fintype.card_fin] using col.colorable.chromaticNumber_le
  have hge : (3 : ℕ∞) ≤ pawGraph.chromaticNumber := by
    let tri : Finset (Fin 4) := {1, 2, 3}
    have hclq : pawGraph.IsClique (tri : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, tri] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (rw [pawGraph_adj]; decide)
    simpa [tri] using hclq.card_le_chromaticNumber
  exact le_antisymm hle hge

private lemma pawComp_chromaticNumber : pawComp.toSimpleGraph.chromaticNumber = 3 := by
  have hEq := chromaticNumber_eq_iSup_connectedComponent pawGraph
  rw [pawGraph_chromaticNumber] at hEq
  let uinst : Unique pawGraph.ConnectedComponent := ⟨⟨pawComp⟩, pawComp_eq⟩
  rw [iSup_unique] at hEq
  exact hEq.symm

/-- First link `4`-coloring `α_G` (`0↦0, 1↦1, 2↦2, 3↦0`) of `pawGraph` (`fig:paw`). -/
def pawAlpha : pawGraph.Coloring (Fin 4) :=
  Coloring.mk ![0, 1, 2, 0] fun {u v} hadj huv ↦ by
    rw [pawGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all

/-- Second link `4`-coloring `β_G` (`0↦2, 1↦1, 2↦2, 3↦0`) of `pawGraph` (`fig:paw`). -/
def pawBeta : pawGraph.Coloring (Fin 4) :=
  Coloring.mk ![2, 1, 2, 0] fun {u v} hadj huv ↦ by
    rw [pawGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp_all

@[simp]
theorem pawAlpha_apply (v : Fin 4) : pawAlpha v = ![0, 1, 2, 0] v := by rfl

@[simp]
theorem pawBeta_apply (v : Fin 4) : pawBeta v = ![2, 1, 2, 0] v := by rfl

private lemma pawAlpha_compColorImage :
    compColorImage pawAlpha pawComp = ({0, 1, 2} : Finset (Fin 4)) := by
  ext a
  simp only [mem_compColorImage, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, _, rfl⟩
    fin_cases v <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, pawGraph_mem_comp 0, by simp⟩
    · exact ⟨1, pawGraph_mem_comp 1, by simp⟩
    · exact ⟨2, pawGraph_mem_comp 2, by simp⟩

private lemma pawBeta_compColorImage :
    compColorImage pawBeta pawComp = ({0, 1, 2} : Finset (Fin 4)) := by
  ext a
  simp only [mem_compColorImage, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, _, rfl⟩
    fin_cases v <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, pawGraph_mem_comp 3, by simp⟩
    · exact ⟨1, pawGraph_mem_comp 1, by simp⟩
    · exact ⟨0, pawGraph_mem_comp 0, by simp⟩

/-- `pawAlpha` is a link `4`-coloring of `pawGraph`. -/
theorem pawAlpha_isLinkColoring : IsLinkColoring pawAlpha := by
  rw [isLinkColoring_iff]
  intro c
  obtain rfl := pawComp_eq c
  rw [pawAlpha_compColorImage, pawComp_chromaticNumber]
  decide

/-- `pawBeta` is a link `4`-coloring of `pawGraph`. -/
theorem pawBeta_isLinkColoring : IsLinkColoring pawBeta := by
  rw [isLinkColoring_iff]
  intro c
  obtain rfl := pawComp_eq c
  rw [pawBeta_compColorImage, pawComp_chromaticNumber]
  decide

/-- Standing-hypothesis non-vacuity witness for `pawGraph` and `k = 4`. -/
theorem pawGraph_standing_hypotheses_nonvacuous :
    Nonempty (Fintype (Fin 4)) ∧ Nonempty (Fin 4) ∧
      pawGraph.chromaticNumber < (4 : ℕ∞) ∧
      ∃ α : pawGraph.Coloring (Fin 4), IsLinkColoring α := by
  refine ⟨⟨inferInstance⟩, ⟨0⟩, ?_, pawAlpha, pawAlpha_isLinkColoring⟩
  rw [pawGraph_chromaticNumber]
  exact Nat.cast_lt.mpr (by decide)

private lemma pawAlpha_classes :
    compColorClass pawAlpha pawComp 0 = ({0, 3} : Set (Fin 4)) ∧
      compColorClass pawAlpha pawComp 1 = ({1} : Set (Fin 4)) ∧
      compColorClass pawAlpha pawComp 2 = ({2} : Set (Fin 4)) := by
  refine ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩ <;>
    · simp only [mem_compColorClass, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hv
        fin_cases v <;> simp_all
      · rintro (rfl | rfl) <;> first | exact ⟨pawGraph_mem_comp _, by simp⟩

private lemma pawBeta_classes :
    compColorClass pawBeta pawComp 0 = ({3} : Set (Fin 4)) ∧
      compColorClass pawBeta pawComp 1 = ({1} : Set (Fin 4)) ∧
      compColorClass pawBeta pawComp 2 = ({0, 2} : Set (Fin 4)) := by
  refine ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩ <;>
    · simp only [mem_compColorClass, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hv
        fin_cases v <;> simp_all
      · rintro (rfl | rfl) <;> first | exact ⟨pawGraph_mem_comp _, by simp⟩

/-- `pawAlpha` and `pawBeta` share the component-wise integer partition `{2, 1, 1}`. -/
theorem paw_compIntPartition_eq (c : pawGraph.ConnectedComponent) :
    compIntPartition pawAlpha c = compIntPartition pawBeta c := by
  obtain rfl := pawComp_eq c
  have hα : compIntPartition pawAlpha pawComp = ({2, 1, 1} : Multiset ℕ) := by
    rw [compIntPartition_def, pawAlpha_compColorImage]
    have hval : ({0, 1, 2} : Finset (Fin 4)).val = (0 ::ₘ 1 ::ₘ {2} : Multiset (Fin 4)) := by
      decide
    rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
      pawAlpha_classes.1, pawAlpha_classes.2.1, pawAlpha_classes.2.2,
      Set.ncard_pair (by decide), Set.ncard_singleton, Set.ncard_singleton]
    rfl
  have hβ : compIntPartition pawBeta pawComp = ({2, 1, 1} : Multiset ℕ) := by
    rw [compIntPartition_def, pawBeta_compColorImage]
    have hval : ({0, 1, 2} : Finset (Fin 4)).val = (0 ::ₘ 1 ::ₘ {2} : Multiset (Fin 4)) := by
      decide
    rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
      pawBeta_classes.1, pawBeta_classes.2.1, pawBeta_classes.2.2,
      Set.ncard_singleton, Set.ncard_singleton, Set.ncard_pair (by decide)]
    decide
  exact hα.trans hβ.symm

/-- `pawAlpha` and `pawBeta` induce distinct component-wise partitions on `pawComp`. -/
theorem paw_compPartition_ne :
    compPartition pawAlpha pawComp ≠ compPartition pawBeta pawComp := by
  intro heq
  have hmem : ({0, 3} : Set (Fin 4)) ∈ compPartition pawAlpha pawComp := by
    rw [mem_compPartition]
    refine ⟨0, ?_, pawAlpha_classes.1.symm⟩
    rw [pawAlpha_compColorImage]
    decide
  rw [heq, mem_compPartition] at hmem
  obtain ⟨a, _, ha⟩ := hmem
  have h0 : (0 : Fin 4) ∈ compColorClass pawBeta pawComp a := by rw [← ha]; simp
  have h3 : (3 : Fin 4) ∈ compColorClass pawBeta pawComp a := by rw [← ha]; simp
  have h0a := (mem_compColorClass.mp h0).2
  have h3a := (mem_compColorClass.mp h3).2
  have h03 : (2 : Fin 4) = 0 := by simpa using h0a.trans h3a.symm
  exact absurd h03 (by decide)

/-- `pawAlpha` and `pawBeta` are non-equivalent link `4`-colorings (`fig:paw`). -/
theorem paw_not_areEquivalentColorings : ¬ AreEquivalentColorings pawAlpha pawBeta := by
  rw [areEquivalentColorings_iff_compPartition_eq]
  intro h
  exact paw_compPartition_ne (h pawComp)

end PawExample

end Papers.arxiv_2504_20978
