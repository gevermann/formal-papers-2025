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

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_09451.BoundedStructures

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Ring

/-!
# Finite-Color Compactness, Pointed $P$-Isomorphisms, and Local Łoś Properties

This module formalizes De Bruijn–Erdős finite-color compactness, bounded distance graphs and
their degeneracy colorability, the reflexivity characterization in ultrafilter extensions of almost
bounded structures, pointed $P$-isomorphisms between bounded-part balls and components, and the
local Łoś properties for bounded and almost bounded structures.

## Main declarations

- `colorable_of_forall_induce`, `distGraph`, `distTwoGraph`,
  `distTwoGraph_isSubgraphDegenerate`, `distTwoGraph_induce_degeneracy_le`,
  `distTwoGraph_induce_isDegenerate`, `distTwoGraph_colorable`,
  `distGraph_isSubgraphDegenerate`, `distGraph_colorable`.
- `observation_ue_refl_iff`: reflexivity characterization in $R^{\mathrm{ue}}$ for almost
  bounded structures.
- `fact_local_los_bounded`: local Łoś property for bounded structures.
- `PointedPBallIso`, `PointedPOmegaIso`: pointed $P$-isomorphisms between $(S, n)$-balls and
  $(S, \omega)$-components preserving $P$-connections to $R_\infty$.
- `lemma_local_los_almost_bounded`: local Łoś property for almost bounded structures.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (`obs_degree` (ii)): `observation_ue_refl_iff`.
- Section 2.2 (Definition of $\cong_P$, `thm2`, `thm`): `PointedPBallIso`, `PointedPOmegaIso`,
  `fact_local_los_bounded`, `lemma_local_los_almost_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09451

open scoped Finset

/-! ### Finite-Color Compactness, Bounded Distance Graphs, and Reflexivity Observation -/

section CompactnessAndReflexivity

variable {A : Type*}

/-- De Bruijn–Erdős finite-color compactness: if every finite induced subgraph of `G` is
`c`-colorable, then `G` is `c`-colorable. -/
theorem colorable_of_forall_induce {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (h : ∀ F : Finset V, (G.induce (F : Set V)).Colorable c) : G.Colorable c := by
  classical
  cases c with
  | zero =>
    by_cases he : IsEmpty V
    · exact SimpleGraph.Colorable.of_isEmpty 0
    · obtain ⟨v⟩ := not_isEmpty_iff.mp he
      have h0 := (SimpleGraph.colorable_zero_iff).mp (h {v})
      exact (h0.false ⟨v, Finset.mem_singleton_self v⟩).elim
  | succ k =>
    let U : Ultrafilter (Finset V) := Ultrafilter.of (Filter.atTop : Filter (Finset V))
    have hU : ∀ v : V, {F : Finset V | v ∈ F} ∈ U := fun v ↦
      Ultrafilter.of_le (Filter.atTop : Filter (Finset V))
        (Filter.mem_of_superset (Filter.mem_atTop {v})
          fun F hF ↦ hF (Finset.mem_singleton_self v))
    let extCol : Finset V → V → Fin (k + 1) := fun F v ↦
      if hv : v ∈ F then (h F).some ⟨v, hv⟩ else 0
    have hex_col : ∀ v : V, ∃ col : Fin (k + 1), {F : Finset V | v ∈ F ∧ extCol F v = col} ∈ U :=
      fun v ↦ by
        have hpart : {F : Finset V | v ∈ F} =
            ⋃ col ∈ (Set.univ : Set (Fin (k + 1))), {F : Finset V | v ∈ F ∧ extCol F v = col} := by
          ext F
          simp only [Set.mem_ofPred_eq, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
          exact ⟨fun hv ↦ ⟨extCol F v, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
        have huniv : (⋃ col ∈ (Set.univ : Set (Fin (k + 1))),
            {F : Finset V | v ∈ F ∧ extCol F v = col}) ∈ U := by
          rw [← hpart]; exact hU v
        obtain ⟨col, _, hcol⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
        exact ⟨col, hcol⟩
    let color : V → Fin (k + 1) := fun v ↦ Classical.choose (hex_col v)
    have hcolor_mem : ∀ v : V, {F : Finset V | v ∈ F ∧ extCol F v = color v} ∈ U :=
      fun v ↦ Classical.choose_spec (hex_col v)
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro u v huv heq
    have hinter : {F : Finset V | u ∈ F ∧ extCol F u = color u} ∩
        {F : Finset V | v ∈ F ∧ extCol F v = color v} ∈ U :=
      Filter.inter_mem (hcolor_mem u) (hcolor_mem v)
    obtain ⟨F, ⟨huF, hcu⟩, ⟨hvF, hcv⟩⟩ := Ultrafilter.nonempty_of_mem hinter
    have hadjF : (G.induce (F : Set V)).Adj ⟨u, huF⟩ ⟨v, hvF⟩ := huv
    have hne : (h F).some ⟨u, huF⟩ ≠ (h F).some ⟨v, hvF⟩ := (h F).some.valid hadjF
    apply hne
    have hcu' : (h F).some ⟨u, huF⟩ = color u := by simpa [extCol, huF] using hcu
    have hcv' : (h F).some ⟨v, hvF⟩ = color v := by simpa [extCol, hvF] using hcv
    rw [hcu', hcv', heq]

/-- The loopless distance-`≤ m` simple graph on `A` induced by `ReachIn R m`. -/
def distGraph (R : SetRel A A) (m : ℕ) : SimpleGraph A where
  Adj u v := u ≠ v ∧ ReachIn R m u v
  symm := { symm := fun _ _ h ↦ ⟨h.1.symm, reachIn_symm h.2⟩ }
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `distGraph`. -/
@[simp, grind =]
theorem distGraph_adj {R : SetRel A A} {m : ℕ} {u v : A} :
    (distGraph R m).Adj u v ↔ u ≠ v ∧ ReachIn R m u v := Iff.rfl

/-- The loopless distance-`≤ 2` simple graph on `A`: distinct vertices `u ≠ v` satisfying
`ReachIn R 2 u v`. -/
def distTwoGraph (R : SetRel A A) : SimpleGraph A where
  Adj u v := u ≠ v ∧ ReachIn R 2 u v
  symm := { symm := fun _ _ h ↦ ⟨h.1.symm, reachIn_symm h.2⟩ }
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `distTwoGraph`. -/
@[simp, grind =]
theorem distTwoGraph_adj {R : SetRel A A} {u v : A} :
    (distTwoGraph R).Adj u v ↔ u ≠ v ∧ ReachIn R 2 u v := Iff.rfl

/-- `distTwoGraph R` coincides with `distGraph R 2`. -/
theorem distTwoGraph_eq_distGraph (R : SetRel A A) : distTwoGraph R = distGraph R 2 := rfl

private lemma distTwoGraph_neighbor_ncard_le {R : SetRel A A} {d : ℕ}
    (hR : IsBoundedWith R d) (v : A) :
    {u : A | (distTwoGraph R).Adj v u}.Finite ∧
      {u : A | (distTwoGraph R).Adj v u}.ncard ≤ 4 * d ^ 2 := by
  classical
  have hv_fin := (hR.finite_symmRel_succ v).1
  have hv_le := (hR.finite_symmRel_succ v).2
  let N₁ : Set A := (SymmRel R).succ v \ {v}
  have hN₁_fin : N₁.Finite := hv_fin.sdiff
  have hN₁_le : N₁.ncard ≤ 2 * d := (Set.ncard_le_ncard Set.sdiff_subset hv_fin).trans hv_le
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : {u : A | (distTwoGraph R).Adj v u} = ∅ := by
      ext u
      simp only [distTwoGraph_adj, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro huv h2
      have hsucc0 : ∀ x : A, (SymmRel R).succ x = ∅ := fun x ↦
        (Set.ncard_eq_zero (hR.finite_symmRel_succ x).1).mp
          (Nat.eq_zero_of_le_zero (by simpa using (hR.finite_symmRel_succ x).2))
      rcases h2 with h1 | ⟨z, h1, hzv⟩
      · rcases reachIn_one_iff.mp h1 with rfl | hvx
        · exact huv rfl
        · have hmem : u ∈ (SymmRel R).succ v := hvx
          rw [hsucc0 v] at hmem; exact hmem
      · have hmem : u ∈ (SymmRel R).succ z := hzv
        rw [hsucc0 z] at hmem; exact hmem
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  · let s₁ : Finset A := hN₁_fin.toFinset
    have hs₁_card : s₁.card ≤ 2 * d := by
      rwa [← Set.ncard_eq_toFinset_card _ hN₁_fin]
    have hstep : ∀ z ∈ s₁,
        ((hR.finite_symmRel_succ z).1.sdiff (t := {v})).toFinset.card ≤ 2 * d - 1 := by
      intro z hz
      have hzN₁ : z ∈ N₁ := hN₁_fin.mem_toFinset.mp hz
      have hv_succ_z : v ∈ (SymmRel R).succ z := symmRel_symm hzN₁.1
      have hfin_z := (hR.finite_symmRel_succ z).1
      have hle_z := (hR.finite_symmRel_succ z).2
      rw [← Set.ncard_eq_toFinset_card _ (hfin_z.sdiff (t := {v})),
        Set.ncard_sdiff_singleton_of_mem hv_succ_z]
      exact Nat.sub_le_sub_right hle_z 1
    let s₂ : A → Finset A := fun z ↦ ((hR.finite_symmRel_succ z).1.sdiff (t := {v})).toFinset
    have hsub : {u : A | (distTwoGraph R).Adj v u} ⊆
        ((s₁ ∪ s₁.biUnion s₂ : Finset A) : Set A) := by
      intro u hu
      simp only [distTwoGraph_adj, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨hvu, h2⟩
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
      rcases h2 with h1 | ⟨z, h1, hzu⟩
      · rcases reachIn_one_iff.mp h1 with rfl | hvu'
        · exact (hvu rfl).elim
        · exact Or.inl (hN₁_fin.mem_toFinset.mpr ⟨hvu', fun heq ↦ hvu heq.symm⟩)
      · by_cases hzv : z = v
        · subst hzv
          exact Or.inl (hN₁_fin.mem_toFinset.mpr ⟨hzu, fun heq ↦ hvu heq.symm⟩)
        · rcases reachIn_one_iff.mp h1 with rfl | hvz
          · exact (hzv rfl).elim
          · refine Or.inr ⟨z, hN₁_fin.mem_toFinset.mpr ⟨hvz, hzv⟩, ?_⟩
            exact ((hR.finite_symmRel_succ z).1.sdiff).mem_toFinset.mpr
              ⟨hzu, fun heq ↦ hvu heq.symm⟩
    have hfin_adj : {u : A | (distTwoGraph R).Adj v u}.Finite :=
      (Finset.finite_toSet _).subset hsub
    have hsum : ∑ z ∈ s₁, (s₂ z).card ≤ ∑ _z ∈ s₁, (2 * d - 1) :=
      Finset.sum_le_sum hstep
    have hle_mul : s₁.card + s₁.card * (2 * d - 1) ≤ 4 * d ^ 2 := by
      calc s₁.card + s₁.card * (2 * d - 1)
          = s₁.card * (1 + (2 * d - 1)) := by ring
        _ = s₁.card * (2 * d) := by congr 1; omega
        _ ≤ (2 * d) * (2 * d) := Nat.mul_le_mul_right _ hs₁_card
        _ = 4 * d ^ 2 := by ring
    refine ⟨hfin_adj, ?_⟩
    calc {u : A | (distTwoGraph R).Adj v u}.ncard
        ≤ ((s₁ ∪ s₁.biUnion s₂ : Finset A) : Set A).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (s₁ ∪ s₁.biUnion s₂).card := Set.ncard_coe_finset _
      _ ≤ s₁.card + (s₁.biUnion s₂).card := Finset.card_union_le _ _
      _ ≤ s₁.card + ∑ z ∈ s₁, (s₂ z).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ s₁.card + ∑ _z ∈ s₁, (2 * d - 1) := Nat.add_le_add_left hsum _
      _ = s₁.card + s₁.card * (2 * d - 1) := by simp [mul_comm]
      _ ≤ 4 * d ^ 2 := hle_mul

/-- If `IsBoundedWith R d`, then `distTwoGraph R` is `(4 * d ^ 2)`-subgraph-degenerate. -/
theorem distTwoGraph_isSubgraphDegenerate {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d) :
    (distTwoGraph R).IsSubgraphDegenerate (4 * d ^ 2) := by
  intro S _ ⟨v, hv⟩
  obtain ⟨hfin, hle⟩ := distTwoGraph_neighbor_ncard_le hR v
  refine ⟨v, hv, ?_⟩
  exact (Set.ncard_le_ncard (s := {w ∈ S | (distTwoGraph R).Adj v w})
    (fun _ hw ↦ hw.2) hfin).trans hle

/-- Every finite induced subgraph of `distTwoGraph R` has degeneracy at most `4 * d ^ 2`. -/
theorem distTwoGraph_induce_degeneracy_le {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d)
    (F : Finset A) : ((distTwoGraph R).induce (F : Set A)).degeneracy ≤ 4 * d ^ 2 :=
  ((distTwoGraph_isSubgraphDegenerate hR).induce (F : Set A)).degeneracy_le

/-- Every finite induced subgraph of `distTwoGraph R` is `(4 * d ^ 2)`-degenerate. -/
theorem distTwoGraph_induce_isDegenerate {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d)
    (F : Finset A) : ((distTwoGraph R).induce (F : Set A)).IsDegenerate (4 * d ^ 2) :=
  ((distTwoGraph_isSubgraphDegenerate hR).induce (F : Set A)).isDegenerate

/-- If `IsBoundedWith R d`, then `distTwoGraph R` is `(4 * d ^ 2 + 1)`-colorable. -/
theorem distTwoGraph_colorable {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d) :
    (distTwoGraph R).Colorable (4 * d ^ 2 + 1) := by
  refine colorable_of_forall_induce fun F ↦ ?_
  obtain ⟨_, hord⟩ := distTwoGraph_induce_isDegenerate hR F
  exact SimpleGraph.IsDegeneracyOrdering.colorable hord

/-- If `IsBoundedWith R d`, then `distGraph R m` is `((2 * d + 1) ^ m)`-subgraph-degenerate. -/
theorem distGraph_isSubgraphDegenerate {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d)
    (m : ℕ) : (distGraph R m).IsSubgraphDegenerate ((2 * d + 1) ^ m) := by
  intro S _ ⟨v, hv⟩
  refine ⟨v, hv, ?_⟩
  have hsub : {w ∈ S | (distGraph R m).Adj v w} ⊆ reachBall R m v :=
    fun _ hw ↦ hw.2.2
  exact (Set.ncard_le_ncard hsub (hR.finite_reachBall m v)).trans (hR.ncard_reachBall_le m v)

/-- If `IsBoundedWith R d`, then `distGraph R m` is `((2 * d + 1) ^ m + 1)`-colorable. -/
theorem distGraph_colorable {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d) (m : ℕ) :
    (distGraph R m).Colorable ((2 * d + 1) ^ m + 1) := by
  refine colorable_of_forall_induce fun F ↦ ?_
  obtain ⟨_, hord⟩ := ((distGraph_isSubgraphDegenerate hR m).induce (F : Set A)).isDegenerate
  exact SimpleGraph.IsDegeneracyOrdering.colorable hord

private lemma ue_refl_iff_of_isBoundedWith {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d)
    (u : Ultrafilter A) :
    (u, u) ∈ R.ultrafilterExtension ↔ {w : A | (w, w) ∈ R} ∈ u := by
  refine ⟨fun huu ↦ ?_, fun hdiag X hX ↦ ?_⟩
  · obtain ⟨C⟩ := distTwoGraph_colorable hR
    have hpart : (Set.univ : Set A) =
        ⋃ c ∈ (Set.univ : Set (Fin (4 * d ^ 2 + 1))), {w : A | C w = c} := by
      ext w; simp
    have huniv : (⋃ c ∈ (Set.univ : Set (Fin (4 * d ^ 2 + 1))), {w : A | C w = c}) ∈ u := by
      rw [← hpart]; exact Filter.univ_mem
    obtain ⟨c₀, _, hc₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
    by_contra hnot
    have hX : ({w : A | C w = c₀} ∩ {w : A | (w, w) ∉ R}) ∈ u :=
      Filter.inter_mem hc₀ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    have hpred : R.pred ({w : A | C w = c₀} ∩ {w : A | (w, w) ∉ R}) ∈ u := huu _ hX
    obtain ⟨w, ⟨hwc, hwnr⟩, v, ⟨hvc, _⟩, hwv⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hX hpred)
    have hne : w ≠ v := fun heq ↦ hwnr (heq ▸ hwv)
    have hadj : (distTwoGraph R).Adj w v :=
      ⟨hne, reachIn_mono (by omega : 1 ≤ 2) (reachIn_one_iff.mpr (Or.inr (Or.inl hwv)))⟩
    exact C.valid hadj (by simpa only [Set.mem_ofPred_eq] using hwc.trans hvc.symm)
  · refine Filter.mem_of_superset (Filter.inter_mem hX hdiag) ?_
    rintro w ⟨hwX, hww⟩
    exact ⟨w, hwX, hww⟩

/-- In an almost bounded structure, `u` is reflexive in `R.ultrafilterExtension` iff the set
of `R`-reflexive worlds belongs to `u`. -/
theorem observation_ue_refl_iff {R : SetRel A A} (hR : IsAlmostBounded R) (u : Ultrafilter A) :
    (u, u) ∈ R.ultrafilterExtension ↔ {w : A | (w, w) ∈ R} ∈ u := by
  refine ⟨fun huu ↦ ?_, fun hdiag X hX ↦ ?_⟩
  · by_cases hprin : ∃ a : A, u = pure a
    · obtain ⟨a, rfl⟩ := hprin
      rw [SetRel.pure_mem_ultrafilterExtension_iff] at huu
      simpa [Ultrafilter.mem_pure] using huu
    · push Not at hprin
      obtain ⟨_, hn⟩ := isAlmostBounded_iff_exists_isAlmostBoundedWith.mp hR
      have hS := isBoundedWith_boundedPart hn
      have huuS : (u, u) ∈ (boundedPart R).ultrafilterExtension :=
        (mem_ultrafilterExtension_boundedPart_iff_of_nonprincipal hR hprin hprin).mp huu
      have hdiagS : {w : A | (w, w) ∈ boundedPart R} ∈ u :=
        (ue_refl_iff_of_isBoundedWith hS u).mp huuS
      exact Filter.mem_of_superset hdiagS fun w hw ↦ boundedPart_subset R hw
  · refine Filter.mem_of_superset (Filter.inter_mem hX hdiag) ?_
    rintro w ⟨hwX, hww⟩
    exact ⟨w, hwX, hww⟩

end CompactnessAndReflexivity

/-! ### Local Łoś Property for Bounded Structures -/

section LocalLosBounded

variable {A : Type*}

/-- Local Łoś property for bounded structures: for any `u : Ultrafilter A`, radius `n : ℕ`, and
distinguishing sets `D` on `reachBall R.ultrafilterExtension n u`, `u`-almost all worlds `w : A`
have `reachBall R n w` pointed-isomorphic to `reachBall R.ultrafilterExtension n u` inside `D`. -/
theorem fact_local_los_bounded {R : SetRel A A} {d : ℕ} (hR : IsBoundedWith R d)
    (u : Ultrafilter A) (n : ℕ) (D : Ultrafilter A → Set A)
    (hD : ∀ v₁ ∈ reachBall R.ultrafilterExtension n u,
      ∀ v₂ ∈ reachBall R.ultrafilterExtension n u,
        (D v₁ ∈ v₂ ↔ v₁ = v₂) ∧ (v₁ ≠ v₂ → Disjoint (D v₁) (D v₂))) :
    {w : A | ∃ f : PointedBallIso R.ultrafilterExtension R n u w,
      ∀ v : reachBall R.ultrafilterExtension n u, (f v : A) ∈ D v} ∈ u := by
  classical
  let B : Set (Ultrafilter A) := reachBall R.ultrafilterExtension n u
  have hB_fin : B.Finite := hR.ultrafilterExtension.finite_reachBall n u
  obtain ⟨C⟩ := distGraph_colorable hR (2 * n + 1)
  have hex_col : ∀ v : Ultrafilter A,
      ∃ c : Fin ((2 * d + 1) ^ (2 * n + 1) + 1), {x : A | C x = c} ∈ v := fun v ↦ by
    have huniv : (⋃ c ∈ (Set.univ : Set (Fin ((2 * d + 1) ^ (2 * n + 1) + 1))),
        {x : A | C x = c}) ∈ v := by
      have heq : (⋃ c ∈ (Set.univ : Set (Fin ((2 * d + 1) ^ (2 * n + 1) + 1))),
          {x : A | C x = c}) = Set.univ := by
        ext x; simp
      rw [heq]; exact Filter.univ_mem
    obtain ⟨c, _, hc⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
    exact ⟨c, hc⟩
  let col : Ultrafilter A → Fin ((2 * d + 1) ^ (2 * n + 1) + 1) :=
    fun v ↦ Classical.choose (hex_col v)
  have hcol_mem : ∀ v : Ultrafilter A, {x : A | C x = col v} ∈ v :=
    fun v ↦ Classical.choose_spec (hex_col v)
  let D' : Ultrafilter A → Set A := fun v ↦ D v ∩ {x : A | C x = col v}
  have hD'_mem : ∀ v ∈ B, D' v ∈ v := fun v hv ↦
    Filter.inter_mem ((hD v hv v hv).1.2 rfl) (hcol_mem v)
  have hD'_sub : ∀ v, D' v ⊆ D v := fun _ _ hx ↦ hx.1
  have hD'_disj : ∀ v₁ ∈ B, ∀ v₂ ∈ B, v₁ ≠ v₂ → Disjoint (D' v₁) (D' v₂) := by
    intro v₁ hv₁ v₂ hv₂ hne
    exact Disjoint.mono (hD'_sub v₁) (hD'_sub v₂) ((hD v₁ hv₁ v₂ hv₂).2 hne)
  have huniq : ∀ (w : A) (v : Ultrafilter A) {x y : A},
      x ∈ reachBall R n w → y ∈ reachBall R (n + 1) w → x ∈ D' v → y ∈ D' v → x = y := by
    intro w v x y hx hy hxD hyD
    by_contra hne
    have hreach : ReachIn R (2 * n + 1) x y := by
      have hx' : ReachIn R n x w := reachIn_symm hx
      have hxy := reachIn_trans hx' hy
      rwa [show n + (n + 1) = 2 * n + 1 by omega] at hxy
    have hadj : (distGraph R (2 * n + 1)).Adj x y := ⟨hne, hreach⟩
    exact C.valid hadj (by
      have hcx : C x = col v := hxD.2
      have hcy : C y = col v := hyD.2
      exact hcx.trans hcy.symm)
  have hex_Z : ∀ v₁ v₂ : Ultrafilter A, (v₁, v₂) ∉ R.ultrafilterExtension →
      ∃ Z ∈ v₂, (R.pred Z)ᶜ ∈ v₁ := by
    intro v₁ v₂ hnot
    rw [SetRel.mem_ultrafilterExtension_iff] at hnot
    push Not at hnot
    obtain ⟨Z, hZv₂, hZn⟩ := hnot
    exact ⟨Z, hZv₂, Ultrafilter.compl_mem_iff_notMem.mpr hZn⟩
  have hex_Y : ∀ v₁ v₂ : Ultrafilter A, (v₁, v₂) ∉ R.ultrafilterExtension →
      ∃ Y ∈ v₁, (R.image Y)ᶜ ∈ v₂ := by
    intro v₁ v₂ hnot
    rw [SetRel.mem_ultrafilterExtension_iff_image] at hnot
    push Not at hnot
    obtain ⟨Y, hYv₁, hYn⟩ := hnot
    exact ⟨Y, hYv₁, Ultrafilter.compl_mem_iff_notMem.mpr hYn⟩
  let Z : Ultrafilter A → Ultrafilter A → Set A := fun v₁ v₂ ↦
    if h : (v₁, v₂) ∉ R.ultrafilterExtension then Classical.choose (hex_Z v₁ v₂ h) else Set.univ
  let Y : Ultrafilter A → Ultrafilter A → Set A := fun v₁ v₂ ↦
    if h : (v₁, v₂) ∉ R.ultrafilterExtension then Classical.choose (hex_Y v₁ v₂ h) else Set.univ
  have hZ_mem : ∀ v₁ v₂ : Ultrafilter A, Z v₁ v₂ ∈ v₂ := fun v₁ v₂ ↦ by
    by_cases h : (v₁, v₂) ∉ R.ultrafilterExtension
    · simp only [Z, dite_eq_left h]; exact (Classical.choose_spec (hex_Z v₁ v₂ h)).1
    · simp only [Z, dite_eq_right h]; exact Filter.univ_mem
  have hY_mem : ∀ v₁ v₂ : Ultrafilter A, Y v₁ v₂ ∈ v₁ := fun v₁ v₂ ↦ by
    by_cases h : (v₁, v₂) ∉ R.ultrafilterExtension
    · simp only [Y, dite_eq_left h]; exact (Classical.choose_spec (hex_Y v₁ v₂ h)).1
    · simp only [Y, dite_eq_right h]; exact Filter.univ_mem
  let D'' : Ultrafilter A → Set A := fun v ↦
    D' v ∩ (⋂ v₁ ∈ B, Z v₁ v) ∩ (⋂ v₂ ∈ B, Y v v₂)
  have hD''_mem : ∀ v ∈ B, D'' v ∈ v := fun v hv ↦
    Filter.inter_mem
      (Filter.inter_mem (hD'_mem v hv) ((Filter.biInter_mem hB_fin).2 fun v₁ _ ↦ hZ_mem v₁ v))
      ((Filter.biInter_mem hB_fin).2 fun v₂ _ ↦ hY_mem v v₂)
  have hD''_sub : ∀ v, D'' v ⊆ D' v := fun _ _ hx ↦ hx.1.1
  have hD''_non_out : ∀ v₁ ∈ B, ∀ v₂ ∈ B, (v₁, v₂) ∉ R.ultrafilterExtension →
      (R.pred (D'' v₂))ᶜ ∈ v₁ := by
    intro v₁ hv₁ v₂ _ hnot
    have hsub : D'' v₂ ⊆ Z v₁ v₂ := fun _ hx ↦ Set.mem_iInter₂.1 hx.1.2 v₁ hv₁
    have hcompl : (R.pred (Z v₁ v₂))ᶜ ⊆ (R.pred (D'' v₂))ᶜ :=
      Set.compl_subset_compl.mpr (SetRel.pred_mono hsub)
    have hmemZ : (R.pred (Z v₁ v₂))ᶜ ∈ v₁ := by
      dsimp [Z]; rw [dite_eq_left hnot]; exact (Classical.choose_spec (hex_Z v₁ v₂ hnot)).2
    exact Filter.mem_of_superset hmemZ hcompl
  have hD''_non_in : ∀ v₁ ∈ B, ∀ v₂ ∈ B, (v₁, v₂) ∉ R.ultrafilterExtension →
      (R.image (D'' v₁))ᶜ ∈ v₂ := by
    intro v₁ _ v₂ hv₂ hnot
    have hsub : D'' v₁ ⊆ Y v₁ v₂ := fun _ hx ↦ Set.mem_iInter₂.1 hx.2 v₂ hv₂
    have hcompl : (R.image (Y v₁ v₂))ᶜ ⊆ (R.image (D'' v₁))ᶜ :=
      Set.compl_subset_compl.mpr (SetRel.image_subset_image hsub)
    have hmemY : (R.image (Y v₁ v₂))ᶜ ∈ v₂ := by
      dsimp [Y]; rw [dite_eq_left hnot]; exact (Classical.choose_spec (hex_Y v₁ v₂ hnot)).2
    exact Filter.mem_of_superset hmemY hcompl
  let G : Ultrafilter A → Set A := fun v ↦
    D'' v ∩
      (⋂ v' ∈ B, if (v, v') ∈ R.ultrafilterExtension then R.pred (D'' v')
        else (R.pred (D'' v'))ᶜ) ∩
      (⋂ v' ∈ B, if (v', v) ∈ R.ultrafilterExtension then R.image (D'' v')
        else (R.image (D'' v'))ᶜ) ∩
      (if ∃ m, n = m + 1 ∧ v ∈ reachBall R.ultrafilterExtension m u then
        R.core (⋃ v' ∈ {v' ∈ B | (v, v') ∈ R.ultrafilterExtension}, D'' v') ∩
        R.inv.core (⋃ v' ∈ {v' ∈ B | (v', v) ∈ R.ultrafilterExtension}, D'' v')
      else Set.univ)
  have hG_mem : ∀ v ∈ B, G v ∈ v := by
    intro v hv
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hD''_mem v hv) ?_) ?_) ?_
    · refine (Filter.biInter_mem hB_fin).2 fun v' hv' ↦ ?_
      split_ifs with huv
      · exact huv _ (hD''_mem v' hv')
      · exact hD''_non_out v hv v' hv' huv
    · refine (Filter.biInter_mem hB_fin).2 fun v' hv' ↦ ?_
      split_ifs with hvu
      · exact (SetRel.mem_ultrafilterExtension_iff_image.mp hvu) _ (hD''_mem v' hv')
      · exact hD''_non_in v' hv' v hv hvu
    · split_ifs with hm
      · obtain ⟨m, hnm, hvm⟩ := hm
        refine Filter.inter_mem ?_ ?_
        · refine SetRel.forall_ultrafilterExtension_mem_iff.mp ?_
          intro v' hvv'
          have hv'B : v' ∈ B := by
            have hreach : ReachIn R.ultrafilterExtension (m + 1) u v' :=
              Or.inr ⟨v, hvm, Or.inl hvv'⟩
            simpa [B, hnm] using hreach
          exact Filter.mem_of_superset (hD''_mem v' hv'B)
            (Set.subset_biUnion_of_mem (u := fun x ↦ D'' x) ⟨hv'B, hvv'⟩)
        · refine SetRel.forall_ultrafilterExtension_mem_iff.mp ?_
          intro v' hvv'
          rw [SetRel.ultrafilterExtension_inv, SetRel.mem_inv] at hvv'
          have hv'B : v' ∈ B := by
            have hreach : ReachIn R.ultrafilterExtension (m + 1) u v' :=
              Or.inr ⟨v, hvm, Or.inr hvv'⟩
            simpa [B, hnm] using hreach
          exact Filter.mem_of_superset (hD''_mem v' hv'B)
            (Set.subset_biUnion_of_mem (u := fun x ↦ D'' x) ⟨hv'B, hvv'⟩)
      · exact Filter.univ_mem
  let H : ℕ → Ultrafilter A → Set A := Nat.rec G fun _ prev v ↦
    prev v ∩
      (⋂ v' ∈ B, if (v, v') ∈ R.ultrafilterExtension then R.pred (prev v') else Set.univ) ∩
      (⋂ v' ∈ B, if (v', v) ∈ R.ultrafilterExtension then R.image (prev v') else Set.univ)
  have hH_zero : ∀ v, H 0 v = G v := fun _ ↦ rfl
  have hH_succ_sub : ∀ k v, H (k + 1) v ⊆ H k v := fun _ _ _ hx ↦ hx.1.1
  have hH_sub_G : ∀ k v, H k v ⊆ G v := by
    intro k v
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact (hH_succ_sub k v).trans ih
  have hH_mem : ∀ k, k ≤ n → ∀ v ∈ reachBall R.ultrafilterExtension (n - k) u, H k v ∈ v := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      rw [hH_zero]
      exact hG_mem v (by simpa [B] using hv)
    | succ k ih =>
      intro hk v hv
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hv' : v ∈ reachBall R.ultrafilterExtension (n - k) u :=
        reachBall_mono (by omega) u hv
      refine Filter.inter_mem (Filter.inter_mem (ih hk' v hv') ?_) ?_
      · refine (Filter.biInter_mem hB_fin).2 fun v' _ ↦ ?_
        split_ifs with hvv'
        · have hv'_ball : v' ∈ reachBall R.ultrafilterExtension (n - k) u := by
            have hreach : ReachIn R.ultrafilterExtension (n - (k + 1) + 1) u v' :=
              Or.inr ⟨v, hv, Or.inl hvv'⟩
            rwa [show n - (k + 1) + 1 = n - k by omega] at hreach
          exact hvv' _ (ih hk' v' hv'_ball)
        · exact Filter.univ_mem
      · refine (Filter.biInter_mem hB_fin).2 fun v' _ ↦ ?_
        split_ifs with hv'v
        · have hv'_ball : v' ∈ reachBall R.ultrafilterExtension (n - k) u := by
            have hreach : ReachIn R.ultrafilterExtension (n - (k + 1) + 1) u v' :=
              Or.inr ⟨v, hv, Or.inr hv'v⟩
            rwa [show n - (k + 1) + 1 = n - k by omega] at hreach
          exact (SetRel.mem_ultrafilterExtension_iff_image.mp hv'v) _ (ih hk' v' hv'_ball)
        · exact Filter.univ_mem
  have hW_mem : H n u ∈ u :=
    hH_mem n le_rfl u (by simp)
  refine Filter.mem_of_superset hW_mem fun w hw ↦ ?_
  have hClaimA : ∀ k, k ≤ n → ∀ v ∈ reachBall R.ultrafilterExtension k u,
      ∃ x ∈ reachBall R k w, x ∈ H (n - k) v := by
    intro k
    induction k with
    | zero =>
      intro _ v hv
      obtain rfl : v = u := by simpa using hv
      exact ⟨w, mem_reachBall_self R 0 w, by simpa using hw⟩
    | succ k ih =>
      intro hk v hv
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      rcases hv with hvk | ⟨z, hzk, hzv⟩
      · obtain ⟨x, hxw, hxH⟩ := ih hk' v hvk
        refine ⟨x, reachBall_mono (Nat.le_succ k) w hxw, ?_⟩
        rw [show n - k = (n - (k + 1)) + 1 by omega] at hxH
        exact hH_succ_sub (n - (k + 1)) v hxH
      · obtain ⟨xz, hxz_w, hxz_H⟩ := ih hk' z hzk
        have hvB : v ∈ B := reachBall_mono hk u (Or.inr ⟨z, hzk, hzv⟩)
        rw [show n - k = (n - (k + 1)) + 1 by omega] at hxz_H
        rcases hzv with hfwd | hbwd
        · have hpred : xz ∈ R.pred (H (n - (k + 1)) v) := by
            have hmem := Set.mem_iInter₂.1 hxz_H.1.2 v hvB
            rwa [ite_eq_left hfwd] at hmem
          obtain ⟨y, hyH, hxzy⟩ := hpred
          exact ⟨y, Or.inr ⟨xz, hxz_w, Or.inl hxzy⟩, hyH⟩
        · have himg : xz ∈ R.image (H (n - (k + 1)) v) := by
            have hmem := Set.mem_iInter₂.1 hxz_H.2 v hvB
            rwa [ite_eq_left hbwd] at hmem
          obtain ⟨y, hyH, hyxz⟩ := himg
          exact ⟨y, Or.inr ⟨xz, hxz_w, Or.inr hyxz⟩, hyH⟩
  have hClaimB : ∀ k, k ≤ n → ∀ y ∈ reachBall R k w,
      ∃ v ∈ reachBall R.ultrafilterExtension k u, y ∈ H (n - k) v := by
    intro k
    induction k with
    | zero =>
      intro _ y hy
      obtain rfl : w = y := hy
      exact ⟨u, mem_reachBall_self _ 0 u, by simpa using hw⟩
    | succ k ih =>
      intro hk y hy
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      rcases hy with hyk | ⟨x, hxk, hxy⟩
      · obtain ⟨v, hv, hyH⟩ := ih hk' y hyk
        refine ⟨v, reachBall_mono (Nat.le_succ k) u hv, ?_⟩
        rw [show n - k = (n - (k + 1)) + 1 by omega] at hyH
        exact hH_succ_sub (n - (k + 1)) v hyH
      · obtain ⟨z, hz, hxH⟩ := ih hk' x hxk
        have hxG : x ∈ G z := hH_sub_G (n - k) z hxH
        have hm_ex : ∃ m, n = m + 1 ∧ z ∈ reachBall R.ultrafilterExtension m u :=
          ⟨n - 1, by omega, reachBall_mono (by omega) u hz⟩
        have hcore := hxG.2
        rw [ite_eq_left hm_ex] at hcore
        rcases hxy with hxy | hyx
        · obtain ⟨v, ⟨hvB, hzv⟩, hyD''⟩ := Set.mem_iUnion₂.1 (hcore.1 hxy)
          have hv_ball : v ∈ reachBall R.ultrafilterExtension (k + 1) u :=
            Or.inr ⟨z, hz, Or.inl hzv⟩
          obtain ⟨y', hy'_ball, hy'H⟩ := hClaimA (k + 1) hk v hv_ball
          have hy'_D' : y' ∈ D' v := hD''_sub v (hH_sub_G (n - (k + 1)) v hy'H).1.1.1
          have hy_D' : y ∈ D' v := hD''_sub v hyD''
          have hy_eq : y = y' := huniq w v (reachBall_mono hk w (Or.inr ⟨x, hxk, Or.inl hxy⟩))
            (reachBall_mono (Nat.le_succ n) w (reachBall_mono hk w hy'_ball)) hy_D' hy'_D'
          exact ⟨v, hv_ball, hy_eq ▸ hy'H⟩
        · obtain ⟨v, ⟨hvB, hvz⟩, hyD''⟩ := Set.mem_iUnion₂.1 (hcore.2 hyx)
          have hv_ball : v ∈ reachBall R.ultrafilterExtension (k + 1) u :=
            Or.inr ⟨z, hz, Or.inr hvz⟩
          obtain ⟨y', hy'_ball, hy'H⟩ := hClaimA (k + 1) hk v hv_ball
          have hy'_D' : y' ∈ D' v := hD''_sub v (hH_sub_G (n - (k + 1)) v hy'H).1.1.1
          have hy_D' : y ∈ D' v := hD''_sub v hyD''
          have hy_eq : y = y' := huniq w v (reachBall_mono hk w (Or.inr ⟨x, hxk, Or.inr hyx⟩))
            (reachBall_mono (Nat.le_succ n) w (reachBall_mono hk w hy'_ball)) hy_D' hy'_D'
          exact ⟨v, hv_ball, hy_eq ▸ hy'H⟩
  have hA_n : ∀ v ∈ B, ∃ x ∈ reachBall R n w, x ∈ G v := fun v hv ↦ by
    obtain ⟨x, hx_ball, hxH⟩ := hClaimA n le_rfl v hv
    rw [Nat.sub_self, hH_zero] at hxH
    exact ⟨x, hx_ball, hxH⟩
  have hB_n : ∀ y ∈ reachBall R n w, ∃ v ∈ B, y ∈ G v := fun y hy ↦ by
    obtain ⟨v, hvB, hyH⟩ := hClaimB n le_rfl y hy
    rw [Nat.sub_self, hH_zero] at hyH
    exact ⟨v, hvB, hyH⟩
  let toFun : B → reachBall R n w := fun v ↦
    ⟨Classical.choose (hA_n v.1 v.2), (Classical.choose_spec (hA_n v.1 v.2)).1⟩
  have htoFun_G : ∀ v : B, (toFun v : A) ∈ G v.1 := fun v ↦
    (Classical.choose_spec (hA_n v.1 v.2)).2
  have htoFun_D' : ∀ v : B, (toFun v : A) ∈ D' v.1 := fun v ↦
    hD''_sub v.1 (htoFun_G v).1.1.1
  have h_inj : Function.Injective toFun := by
    intro v₁ v₂ heq
    by_contra hne
    have hdisj := hD'_disj v₁.1 v₁.2 v₂.1 v₂.2 (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.1 hdisj (htoFun_D' v₁) (congrArg Subtype.val heq ▸ htoFun_D' v₂)
  have h_surj : Function.Surjective toFun := by
    intro y
    obtain ⟨v, hvB, hyG⟩ := hB_n y.1 y.2
    refine ⟨⟨v, hvB⟩, Subtype.ext ?_⟩
    exact huniq w v (toFun ⟨v, hvB⟩).2 (reachBall_mono (Nat.le_succ n) w y.2)
      (htoFun_D' ⟨v, hvB⟩) (hD''_sub v hyG.1.1.1)
  let e : B ≃ reachBall R n w := Equiv.ofBijective toFun ⟨h_inj, h_surj⟩
  have he_root : e ⟨u, mem_reachBall_self _ n u⟩ = ⟨w, mem_reachBall_self R n w⟩ := by
    apply Subtype.ext
    have hwG : w ∈ G u := hH_sub_G n u hw
    exact huniq w u (toFun ⟨u, mem_reachBall_self _ n u⟩).2
      (reachBall_mono (Nat.le_succ n) w (mem_reachBall_self R n w))
      (htoFun_D' ⟨u, mem_reachBall_self _ n u⟩) (hD''_sub u hwG.1.1.1)
  have he_rel : ∀ v₁ v₂ : B,
      ((e v₁ : A), (e v₂ : A)) ∈ R ↔ (v₁.1, v₂.1) ∈ R.ultrafilterExtension := by
    intro v₁ v₂
    have hv₁G : (toFun v₁ : A) ∈ G v₁.1 := htoFun_G v₁
    have hv₂D'' : (toFun v₂ : A) ∈ D'' v₂.1 := (htoFun_G v₂).1.1.1
    refine ⟨fun hrel ↦ ?_, fun hue ↦ ?_⟩
    · by_contra hnot
      have hmem := Set.mem_iInter₂.1 hv₁G.1.1.2 v₂.1 v₂.2
      rw [ite_eq_right hnot] at hmem
      exact hmem ⟨(toFun v₂ : A), hv₂D'', hrel⟩
    · have hmem := Set.mem_iInter₂.1 hv₁G.1.1.2 v₂.1 v₂.2
      rw [ite_eq_left hue] at hmem
      obtain ⟨y, hyD'', hrel⟩ := hmem
      have hy_ball : y ∈ reachBall R (n + 1) w :=
        Or.inr ⟨(toFun v₁ : A), (toFun v₁).2, Or.inl hrel⟩
      have hy_eq : (toFun v₂ : A) = y :=
        huniq w v₂.1 (toFun v₂).2 hy_ball (htoFun_D' v₂) (hD''_sub v₂.1 hyD'')
      change ((toFun v₁ : A), (toFun v₂ : A)) ∈ R
      rwa [hy_eq]
  refine ⟨⟨e, he_root, he_rel⟩, fun v ↦ ?_⟩
  exact hD'_sub v.1 (htoFun_D' v)

end LocalLosBounded

/-! ### Pointed $P$-Isomorphisms and Local Łoś Property for Almost Bounded Structures -/

section PointedPIsomorphismsAndAlmostBoundedLos

variable {A A₁ A₂ A₃ I : Type*}

/-- A pointed $P$-isomorphism between the $(S_1, n)$-ball around `w₁` and the $(S_2, n)$-ball
around `w₂`, preserving both $S$-edges and $P$-connections to the distinguished infinite-degree
nodes indexed by `d₁ : I → A₁` and `d₂ : I → A₂`. -/
structure PointedPBallIso (S₁ P₁ : SetRel A₁ A₁) (d₁ : I → A₁)
    (S₂ P₂ : SetRel A₂ A₂) (d₂ : I → A₂) (n : ℕ) (w₁ : A₁) (w₂ : A₂) where
  /-- Underlying pointed isomorphism of the $(S, n)$-balls. -/
  toBallIso : PointedBallIso S₁ S₂ n w₁ w₂
  /-- Preservation and reflection of outgoing $P$-edges to `d t`. -/
  map_left_rel_iff' : ∀ (x : reachBall S₁ n w₁) (t : I),
    ((toBallIso x : A₂), d₂ t) ∈ P₂ ↔ (x.1, d₁ t) ∈ P₁
  /-- Preservation and reflection of incoming $P$-edges from `d t`. -/
  map_right_rel_iff' : ∀ (t : I) (x : reachBall S₁ n w₁),
    (d₂ t, (toBallIso x : A₂)) ∈ P₂ ↔ (d₁ t, x.1) ∈ P₁

instance {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁} {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂}
    {n : ℕ} {w₁ : A₁} {w₂ : A₂} :
    CoeFun (PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂)
      (fun _ ↦ reachBall S₁ n w₁ → reachBall S₂ n w₂) :=
  ⟨fun f ↦ f.toBallIso⟩

@[ext]
theorem PointedPBallIso.ext {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    {f g : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [PointedPBallIso.mk.injEq]; exact PointedBallIso.ext h

theorem PointedPBallIso.apply_root {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) :
    f ⟨w₁, mem_reachBall_self S₁ n w₁⟩ = ⟨w₂, mem_reachBall_self S₂ n w₂⟩ :=
  f.toBallIso.apply_root

theorem PointedPBallIso.map_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) (x y : reachBall S₁ n w₁) :
    ((f x : A₂), (f y : A₂)) ∈ S₂ ↔ (x.1, y.1) ∈ S₁ :=
  f.toBallIso.map_rel_iff x y

theorem PointedPBallIso.map_left_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) (x : reachBall S₁ n w₁) (t : I) :
    ((f x : A₂), d₂ t) ∈ P₂ ↔ (x.1, d₁ t) ∈ P₁ :=
  f.map_left_rel_iff' x t

theorem PointedPBallIso.map_right_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) (t : I) (x : reachBall S₁ n w₁) :
    (d₂ t, (f x : A₂)) ∈ P₂ ↔ (d₁ t, x.1) ∈ P₁ :=
  f.map_right_rel_iff' t x

/-- Identity `PointedPBallIso`. -/
def PointedPBallIso.refl (S P : SetRel A A) (d : I → A) (n : ℕ) (w : A) :
    PointedPBallIso S P d S P d n w w where
  toBallIso := PointedBallIso.refl S n w
  map_left_rel_iff' _ _ := Iff.rfl
  map_right_rel_iff' _ _ := Iff.rfl

/-- Inverse `PointedPBallIso`. -/
def PointedPBallIso.symm {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) :
    PointedPBallIso S₂ P₂ d₂ S₁ P₁ d₁ n w₂ w₁ where
  toBallIso := f.toBallIso.symm
  map_left_rel_iff' y t := by
    have h := f.map_left_rel_iff (f.toBallIso.symm y) t
    have hinv : (f.toBallIso (f.toBallIso.symm y) : A₂) = y.1 :=
      congrArg Subtype.val (f.toBallIso.toEquiv.apply_symm_apply y)
    rw [hinv] at h
    exact h.symm
  map_right_rel_iff' t y := by
    have h := f.map_right_rel_iff t (f.toBallIso.symm y)
    have hinv : (f.toBallIso (f.toBallIso.symm y) : A₂) = y.1 :=
      congrArg Subtype.val (f.toBallIso.toEquiv.apply_symm_apply y)
    rw [hinv] at h
    exact h.symm

/-- Composition of `PointedPBallIso`s. -/
def PointedPBallIso.trans {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {S₃ P₃ : SetRel A₃ A₃} {d₃ : I → A₃}
    {n : ℕ} {w₁ : A₁} {w₂ : A₂} {w₃ : A₃}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂)
    (g : PointedPBallIso S₂ P₂ d₂ S₃ P₃ d₃ n w₂ w₃) :
    PointedPBallIso S₁ P₁ d₁ S₃ P₃ d₃ n w₁ w₃ where
  toBallIso := f.toBallIso.trans g.toBallIso
  map_left_rel_iff' x t := (g.map_left_rel_iff (f.toBallIso x) t).trans (f.map_left_rel_iff x t)
  map_right_rel_iff' t x := (g.map_right_rel_iff t (f.toBallIso x)).trans (f.map_right_rel_iff t x)

/-- Restricting a `PointedPBallIso` of radius `n` to any radius `m ≤ n`. -/
def PointedPBallIso.restrict {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {m n : ℕ} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) (hm : m ≤ n) :
    PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ m w₁ w₂ where
  toBallIso := f.toBallIso.restrict hm
  map_left_rel_iff' x t := f.map_left_rel_iff ⟨x.1, reachIn_mono hm x.2⟩ t
  map_right_rel_iff' t x := f.map_right_rel_iff t ⟨x.1, reachIn_mono hm x.2⟩

/-- A pointed $P$-isomorphism between the $(S_1, \omega)$-component of `w₁` and the
$(S_2, \omega)$-component of `w₂`. -/
structure PointedPOmegaIso (S₁ P₁ : SetRel A₁ A₁) (d₁ : I → A₁)
    (S₂ P₂ : SetRel A₂ A₂) (d₂ : I → A₂) (w₁ : A₁) (w₂ : A₂) where
  /-- Underlying pointed isomorphism of the $(S, \omega)$-components. -/
  toOmegaIso : PointedOmegaIso S₁ S₂ w₁ w₂
  /-- Preservation and reflection of outgoing $P$-edges to `d t`. -/
  map_left_rel_iff' : ∀ (x : reachOmega S₁ w₁) (t : I),
    ((toOmegaIso x : A₂), d₂ t) ∈ P₂ ↔ (x.1, d₁ t) ∈ P₁
  /-- Preservation and reflection of incoming $P$-edges from `d t`. -/
  map_right_rel_iff' : ∀ (t : I) (x : reachOmega S₁ w₁),
    (d₂ t, (toOmegaIso x : A₂)) ∈ P₂ ↔ (d₁ t, x.1) ∈ P₁

instance {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁} {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂}
    {w₁ : A₁} {w₂ : A₂} :
    CoeFun (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂)
      (fun _ ↦ reachOmega S₁ w₁ → reachOmega S₂ w₂) :=
  ⟨fun f ↦ f.toOmegaIso⟩

@[ext]
theorem PointedPOmegaIso.ext {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    {f g : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [PointedPOmegaIso.mk.injEq]; exact PointedOmegaIso.ext h

theorem PointedPOmegaIso.apply_root {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) :
    f ⟨w₁, mem_reachOmega_self S₁ w₁⟩ = ⟨w₂, mem_reachOmega_self S₂ w₂⟩ :=
  f.toOmegaIso.apply_root

theorem PointedPOmegaIso.map_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) (x y : reachOmega S₁ w₁) :
    ((f x : A₂), (f y : A₂)) ∈ S₂ ↔ (x.1, y.1) ∈ S₁ :=
  f.toOmegaIso.map_rel_iff x y

theorem PointedPOmegaIso.map_left_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) (x : reachOmega S₁ w₁) (t : I) :
    ((f x : A₂), d₂ t) ∈ P₂ ↔ (x.1, d₁ t) ∈ P₁ :=
  f.map_left_rel_iff' x t

theorem PointedPOmegaIso.map_right_rel_iff {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) (t : I) (x : reachOmega S₁ w₁) :
    (d₂ t, (f x : A₂)) ∈ P₂ ↔ (d₁ t, x.1) ∈ P₁ :=
  f.map_right_rel_iff' t x

/-- Identity `PointedPOmegaIso`. -/
def PointedPOmegaIso.refl (S P : SetRel A A) (d : I → A) (w : A) :
    PointedPOmegaIso S P d S P d w w where
  toOmegaIso := PointedOmegaIso.refl S w
  map_left_rel_iff' _ _ := Iff.rfl
  map_right_rel_iff' _ _ := Iff.rfl

/-- Inverse `PointedPOmegaIso`. -/
def PointedPOmegaIso.symm {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) :
    PointedPOmegaIso S₂ P₂ d₂ S₁ P₁ d₁ w₂ w₁ where
  toOmegaIso := f.toOmegaIso.symm
  map_left_rel_iff' y t := by
    have h := f.map_left_rel_iff (f.toOmegaIso.symm y) t
    have hinv : (f.toOmegaIso (f.toOmegaIso.symm y) : A₂) = y.1 :=
      congrArg Subtype.val (f.toOmegaIso.toEquiv.apply_symm_apply y)
    rw [hinv] at h
    exact h.symm
  map_right_rel_iff' t y := by
    have h := f.map_right_rel_iff t (f.toOmegaIso.symm y)
    have hinv : (f.toOmegaIso (f.toOmegaIso.symm y) : A₂) = y.1 :=
      congrArg Subtype.val (f.toOmegaIso.toEquiv.apply_symm_apply y)
    rw [hinv] at h
    exact h.symm

/-- Composition of `PointedPOmegaIso`s. -/
def PointedPOmegaIso.trans {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {S₃ P₃ : SetRel A₃ A₃} {d₃ : I → A₃}
    {w₁ : A₁} {w₂ : A₂} {w₃ : A₃}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂)
    (g : PointedPOmegaIso S₂ P₂ d₂ S₃ P₃ d₃ w₂ w₃) :
    PointedPOmegaIso S₁ P₁ d₁ S₃ P₃ d₃ w₁ w₃ where
  toOmegaIso := f.toOmegaIso.trans g.toOmegaIso
  map_left_rel_iff' x t :=
    (g.map_left_rel_iff (f.toOmegaIso x) t).trans (f.map_left_rel_iff x t)
  map_right_rel_iff' t x :=
    (g.map_right_rel_iff t (f.toOmegaIso x)).trans (f.map_right_rel_iff t x)

/-- A `PointedPOmegaIso` restricts to a `PointedPBallIso` for every radius `n : ℕ`. -/
def PointedPOmegaIso.toBallIso {S₁ P₁ : SetRel A₁ A₁} {d₁ : I → A₁}
    {S₂ P₂ : SetRel A₂ A₂} {d₂ : I → A₂} {w₁ : A₁} {w₂ : A₂}
    (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂) (n : ℕ) :
    PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂ where
  toBallIso := f.toOmegaIso.toBallIso n
  map_left_rel_iff' x t :=
    f.map_left_rel_iff ⟨x.1, reachBall_subset_reachOmega S₁ n w₁ x.2⟩ t
  map_right_rel_iff' t x :=
    f.map_right_rel_iff t ⟨x.1, reachBall_subset_reachOmega S₁ n w₁ x.2⟩

private def InBallRoad {A : Type*} (Q : SetRel A A) (n : ℕ) (u : Ultrafilter A) :
    ∀ {v : Ultrafilter A}, UeRoad Q u v → Prop
  | _, .nil => True
  | v, @UeRoad.fwd _ _ _ z _ r _ =>
      InBallRoad Q n u r ∧ z ∈ reachBall Q.ultrafilterExtension n u ∧
        v ∈ reachBall Q.ultrafilterExtension n u
  | v, @UeRoad.bwd _ _ _ z _ r _ =>
      InBallRoad Q n u r ∧ z ∈ reachBall Q.ultrafilterExtension n u ∧
        v ∈ reachBall Q.ultrafilterExtension n u

private lemma exists_inBallRoad {A : Type*} (Q : SetRel A A) (n : ℕ) (u : Ultrafilter A) :
    ∀ {k : ℕ}, k ≤ n → ∀ {v : Ultrafilter A}, v ∈ reachBall Q.ultrafilterExtension k u →
      ∃ r : UeRoad Q u v, InBallRoad Q n u r
  | 0, _, v, hv => by
    obtain rfl : u = v := hv
    exact ⟨.nil, trivial⟩
  | k + 1, hk, v, hv => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rcases hv with hvk | ⟨z, hzk, hzv⟩
    · exact exists_inBallRoad Q n u hk' hvk
    · obtain ⟨r, hr⟩ := exists_inBallRoad Q n u hk' hzk
      have hzB : z ∈ reachBall Q.ultrafilterExtension n u := reachIn_mono hk' hzk
      have hvB : v ∈ reachBall Q.ultrafilterExtension n u :=
        reachIn_mono hk (Or.inr ⟨z, hzk, hzv⟩)
      rcases hzv with hfwd | hbwd
      · exact ⟨.fwd r hfwd, hr, hzB, hvB⟩
      · exact ⟨.bwd r hbwd, hr, hzB, hvB⟩

private lemma eval_eq_of_inBallRoad {A : Type*} {Q : SetRel A A} {n : ℕ} {u : Ultrafilter A}
    {D' : Ultrafilter A → Set A} {U_n Y : Set A} (hY_sub : Y ⊆ U_n)
    (fw : ∀ w ∈ U_n, PointedBallIso Q.ultrafilterExtension Q n u w)
    (hfw_mem : ∀ (w : A) (hw : w ∈ U_n) (z : reachBall Q.ultrafilterExtension n u),
      (fw w hw z : A) ∈ D' z.1)
    (huniq : ∀ (w : A) (z : Ultrafilter A), z ∈ reachBall Q.ultrafilterExtension n u →
      ∀ {x₁ x₂ : A},
        x₁ ∈ reachBall Q n w → x₂ ∈ reachBall Q (n + 1) w → x₁ ∈ D' z → x₂ ∈ D' z → x₁ = x₂)
    {v : Ultrafilter A} (hv : v ∈ reachBall Q.ultrafilterExtension n u)
    (r : UeRoad Q u v) (hr : InBallRoad Q n u r) {x : A} (hx : x ∈ r.eval D' Y) :
    ∃ (w : A) (hw : w ∈ U_n), w ∈ Y ∧ x = (fw w hw ⟨v, hv⟩ : A) := by
  induction r generalizing x with
  | nil =>
    have hwU : x ∈ U_n := hY_sub hx
    refine ⟨x, hwU, hx, ?_⟩
    have hroot : (fw x hwU ⟨u, mem_reachBall_self _ n u⟩ : A) = x :=
      congrArg Subtype.val ((fw x hwU).apply_root)
    exact hroot.symm
  | @fwd z v r hzv ih =>
    rcases hr with ⟨hr₀, hzB, _⟩
    rcases hx with ⟨⟨x₀, hx₀, hx₀x⟩, hxD⟩
    obtain ⟨w, hwU, hwY, rfl⟩ := ih hzB hr₀ hx₀
    have hx_ball : x ∈ reachBall Q (n + 1) w :=
      Or.inr ⟨(fw w hwU ⟨z, hzB⟩ : A), (fw w hwU ⟨z, hzB⟩).2, Or.inl hx₀x⟩
    exact ⟨w, hwU, hwY,
      (huniq w v hv (fw w hwU ⟨v, hv⟩).2 hx_ball (hfw_mem w hwU ⟨v, hv⟩) hxD).symm⟩
  | @bwd z v r hvz ih =>
    rcases hr with ⟨hr₀, hzB, _⟩
    rcases hx with ⟨⟨x₀, hx₀, hxx₀⟩, hxD⟩
    obtain ⟨w, hwU, hwY, rfl⟩ := ih hzB hr₀ hx₀
    have hx_ball : x ∈ reachBall Q (n + 1) w :=
      Or.inr ⟨(fw w hwU ⟨z, hzB⟩ : A), (fw w hwU ⟨z, hzB⟩).2, Or.inr hxx₀⟩
    exact ⟨w, hwU, hwY,
      (huniq w v hv (fw w hwU ⟨v, hv⟩).2 hx_ball (hfw_mem w hwU ⟨v, hv⟩) hxD).symm⟩

/-- Local Łoś property for almost bounded structures: for any almost bounded relation `R`,
`u : Ultrafilter A`, radius `n : ℕ`, and distinguishing sets `D` on the
`((boundedPart R).ultrafilterExtension, n)`-ball around `u`, `u`-almost all worlds `w : A` admit a
pointed $P$-isomorphism `PointedPBallIso` from `u` to `w` inside `D`. -/
theorem lemma_local_los_almost_bounded {R : SetRel A A} {d : ℕ} (hR : IsAlmostBoundedWith R d)
    (u : Ultrafilter A) (n : ℕ) (D : Ultrafilter A → Set A)
    (hD : ∀ v₁ ∈ reachBall (boundedPart R).ultrafilterExtension n u,
      ∀ v₂ ∈ reachBall (boundedPart R).ultrafilterExtension n u,
        (D v₁ ∈ v₂ ↔ v₁ = v₂) ∧ (v₁ ≠ v₂ → Disjoint (D v₁) (D v₂))) :
    {w : A | ∃ f : PointedPBallIso (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
        (boundedPart R) (infEdges R) (fun t : infDegreeNodes R ↦ t.1) n u w,
      ∀ v : reachBall (boundedPart R).ultrafilterExtension n u, (f v : A) ∈ D v} ∈ u := by
  classical
  let S := boundedPart R
  let P := infEdges R
  have hS : IsBoundedWith S d := isBoundedWith_boundedPart hR
  let B : Set (Ultrafilter A) := reachBall S.ultrafilterExtension n u
  have hB_fin : B.Finite := hS.ultrafilterExtension.finite_reachBall n u
  obtain ⟨C⟩ := distGraph_colorable hS (2 * n + 1)
  have hex_col : ∀ v : Ultrafilter A,
      ∃ c : Fin ((2 * d + 1) ^ (2 * n + 1) + 1), {x : A | C x = c} ∈ v := fun v ↦ by
    have huniv : (⋃ c ∈ (Set.univ : Set (Fin ((2 * d + 1) ^ (2 * n + 1) + 1))),
        {x : A | C x = c}) ∈ v := by
      have heq : (⋃ c ∈ (Set.univ : Set (Fin ((2 * d + 1) ^ (2 * n + 1) + 1))),
          {x : A | C x = c}) = Set.univ := by
        ext x; simp
      rw [heq]; exact Filter.univ_mem
    obtain ⟨c, _, hc⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
    exact ⟨c, hc⟩
  let col : Ultrafilter A → Fin ((2 * d + 1) ^ (2 * n + 1) + 1) :=
    fun v ↦ Classical.choose (hex_col v)
  have hcol_mem : ∀ v : Ultrafilter A, {x : A | C x = col v} ∈ v :=
    fun v ↦ Classical.choose_spec (hex_col v)
  let D' : Ultrafilter A → Set A := fun v ↦
    if v ∈ B then D v ∩ {x : A | C x = col v} else Set.univ
  have hD'_mem : ∀ v : Ultrafilter A, D' v ∈ v := fun v ↦ by
    dsimp [D']
    split_ifs with hv
    · exact Filter.inter_mem ((hD v hv v hv).1.2 rfl) (hcol_mem v)
    · exact Filter.univ_mem
  have hD'_ball : ∀ v₁ ∈ B, ∀ v₂ ∈ B,
      (D' v₁ ∈ v₂ ↔ v₁ = v₂) ∧ (v₁ ≠ v₂ → Disjoint (D' v₁) (D' v₂)) := by
    intro v₁ hv₁ v₂ hv₂
    refine ⟨⟨fun hmem ↦ ?_, fun heq ↦ heq ▸ hD'_mem v₁⟩, fun hne ↦ ?_⟩
    · have hmem' : D' v₁ ⊆ D v₁ := by
        dsimp [D']; rw [ite_eq_left hv₁]; exact Set.inter_subset_left
      exact ((hD v₁ hv₁ v₂ hv₂).1).mp (Filter.mem_of_superset hmem hmem')
    · have hsub₁ : D' v₁ ⊆ D v₁ := by
        dsimp [D']; rw [ite_eq_left hv₁]; exact Set.inter_subset_left
      have hsub₂ : D' v₂ ⊆ D v₂ := by
        dsimp [D']; rw [ite_eq_left hv₂]; exact Set.inter_subset_left
      exact Disjoint.mono hsub₁ hsub₂ ((hD v₁ hv₁ v₂ hv₂).2 hne)
  have huniq : ∀ (w : A) (z : Ultrafilter A), z ∈ B → ∀ {x₁ x₂ : A},
      x₁ ∈ reachBall S n w → x₂ ∈ reachBall S (n + 1) w → x₁ ∈ D' z → x₂ ∈ D' z → x₁ = x₂ := by
    intro w z hz x₁ x₂ hx₁ hx₂ hx₁D hx₂D
    dsimp [D'] at hx₁D hx₂D
    rw [ite_eq_left hz] at hx₁D hx₂D
    by_contra hne
    have hreach : ReachIn S (2 * n + 1) x₁ x₂ := by
      have hxy := reachIn_trans (reachIn_symm hx₁) hx₂
      rwa [show n + (n + 1) = 2 * n + 1 by omega] at hxy
    exact C.valid ⟨hne, hreach⟩ (hx₁D.2.trans hx₂D.2.symm)
  let U_n : Set A :=
    {w : A | ∃ f : PointedBallIso S.ultrafilterExtension S n u w,
      ∀ v : B, (f v : A) ∈ D' v.1}
  have hU_n : U_n ∈ u := fact_local_los_bounded hS u n D' hD'_ball
  let fw : ∀ w ∈ U_n, PointedBallIso S.ultrafilterExtension S n u w :=
    fun _ hw ↦ Classical.choose hw
  have hfw_mem : ∀ (w : A) (hw : w ∈ U_n) (v : B), (fw w hw v : A) ∈ D' v.1 :=
    fun _ hw v ↦ Classical.choose_spec hw v
  let U_out : infDegreeNodes R → B → Set A := fun t v ↦
    {w : A | ∃ hw : w ∈ U_n, ((fw w hw v : A), t.1) ∈ P ↔ (v.1, pure t.1) ∈ P.ultrafilterExtension}
  let U_in : infDegreeNodes R → B → Set A := fun t v ↦
    {w : A | ∃ hw : w ∈ U_n, (t.1, (fw w hw v : A)) ∈ P ↔ (pure t.1, v.1) ∈ P.ultrafilterExtension}
  have hU_out : ∀ (t : infDegreeNodes R) (v : B), U_out t v ∈ u := by
    intro t v
    obtain ⟨r, hr⟩ := exists_inBallRoad S n u le_rfl v.2
    by_cases hp : (v.1, pure t.1) ∈ P.ultrafilterExtension
    · by_contra hnot
      have hY : U_n \ U_out t v ∈ u :=
        Filter.inter_mem hU_n (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have heval : r.eval D' (U_n \ U_out t v) ∈ v.1 := r.mem_eval hD'_mem hY
      have hpred : P.pred {t.1} ∈ v.1 := SetRel.mem_ultrafilterExtension_pure_right.mp hp
      obtain ⟨x, hx_pred, hx_eval⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hpred heval)
      obtain ⟨w, hwU, ⟨_, hwNot⟩, rfl⟩ :=
        eval_eq_of_inBallRoad Set.sdiff_subset fw hfw_mem huniq v.2 r hr hx_eval
      have hxt : ((fw w hwU v : A), t.1) ∈ P := by simpa [SetRel.mem_pred_iff] using hx_pred
      exact hwNot ⟨hwU, iff_of_true hxt hp⟩
    · by_contra hnot
      have hY : U_n \ U_out t v ∈ u :=
        Filter.inter_mem hU_n (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have heval : r.eval D' (U_n \ U_out t v) ∈ v.1 := r.mem_eval hD'_mem hY
      have hnpred : (P.pred {t.1})ᶜ ∈ v.1 :=
        Ultrafilter.compl_mem_iff_notMem.mpr (mt SetRel.mem_ultrafilterExtension_pure_right.mpr hp)
      obtain ⟨x, hx_npred, hx_eval⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hnpred heval)
      obtain ⟨w, hwU, ⟨_, hwNot⟩, rfl⟩ :=
        eval_eq_of_inBallRoad Set.sdiff_subset fw hfw_mem huniq v.2 r hr hx_eval
      have hxt : ((fw w hwU v : A), t.1) ∉ P := by simpa [SetRel.mem_pred_iff] using hx_npred
      exact hwNot ⟨hwU, iff_of_false hxt hp⟩
  have hU_in : ∀ (t : infDegreeNodes R) (v : B), U_in t v ∈ u := by
    intro t v
    obtain ⟨r, hr⟩ := exists_inBallRoad S n u le_rfl v.2
    by_cases hp : (pure t.1, v.1) ∈ P.ultrafilterExtension
    · by_contra hnot
      have hY : U_n \ U_in t v ∈ u :=
        Filter.inter_mem hU_n (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have heval : r.eval D' (U_n \ U_in t v) ∈ v.1 := r.mem_eval hD'_mem hY
      have hsucc : P.succ t.1 ∈ v.1 := SetRel.mem_ultrafilterExtension_pure_left.mp hp
      obtain ⟨x, hx_succ, hx_eval⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hsucc heval)
      obtain ⟨w, hwU, ⟨_, hwNot⟩, rfl⟩ :=
        eval_eq_of_inBallRoad Set.sdiff_subset fw hfw_mem huniq v.2 r hr hx_eval
      have htx : (t.1, (fw w hwU v : A)) ∈ P := hx_succ
      exact hwNot ⟨hwU, iff_of_true htx hp⟩
    · by_contra hnot
      have hY : U_n \ U_in t v ∈ u :=
        Filter.inter_mem hU_n (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have heval : r.eval D' (U_n \ U_in t v) ∈ v.1 := r.mem_eval hD'_mem hY
      have hnsucc : (P.succ t.1)ᶜ ∈ v.1 :=
        Ultrafilter.compl_mem_iff_notMem.mpr (mt SetRel.mem_ultrafilterExtension_pure_left.mpr hp)
      obtain ⟨x, hx_nsucc, hx_eval⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hnsucc heval)
      obtain ⟨w, hwU, ⟨_, hwNot⟩, rfl⟩ :=
        eval_eq_of_inBallRoad Set.sdiff_subset fw hfw_mem huniq v.2 r hr hx_eval
      have htx : (t.1, (fw w hwU v : A)) ∉ P := hx_nsucc
      exact hwNot ⟨hwU, iff_of_false htx hp⟩
  have _ : Finite (infDegreeNodes R) := hR.1.to_subtype
  have _ : Finite B := hB_fin.to_subtype
  have hW_mem : (U_n ∩ (⋂ t : infDegreeNodes R, ⋂ v : B, U_out t v) ∩
      (⋂ t : infDegreeNodes R, ⋂ v : B, U_in t v)) ∈ u := by
    refine Filter.inter_mem (Filter.inter_mem hU_n ?_) ?_
    · exact Filter.iInter_mem.2 fun t ↦ Filter.iInter_mem.2 fun v ↦ hU_out t v
    · exact Filter.iInter_mem.2 fun t ↦ Filter.iInter_mem.2 fun v ↦ hU_in t v
  refine Filter.mem_of_superset hW_mem fun w hw ↦ ?_
  rcases hw with ⟨⟨hwU, hw_out⟩, hw_in⟩
  refine ⟨⟨fw w hwU,
    fun v t ↦ (Set.mem_iInter.1 (Set.mem_iInter.1 hw_out t) v).2,
    fun t v ↦ (Set.mem_iInter.1 (Set.mem_iInter.1 hw_in t) v).2⟩, fun v ↦ ?_⟩
  have hvD' : (fw w hwU v : A) ∈ D' v.1 := hfw_mem w hwU v
  dsimp [D'] at hvD'
  rw [ite_eq_left v.2] at hvD'
  exact hvD'.1

end PointedPIsomorphismsAndAlmostBoundedLos

end Papers.arxiv_2502_09451
