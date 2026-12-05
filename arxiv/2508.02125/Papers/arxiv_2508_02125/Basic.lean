module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa
   Chang, "The zero blocking numbers of generalized Kneser graphs and generalized Johnson
   graphs", arXiv:2508.02125 (v1), https://arxiv.org/abs/2508.02125v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.ZeroBlocking
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedKneser
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Rat.Cast.Order

/-!
# Foundations for Zero Blocking Numbers of Generalized Kneser and Johnson Graphs

This module formalizes the Section 1 structural properties of the zero blocking number `B(G)` and
shared finite-subset utilities for `arXiv:2508.02125v1`:

1. **Connected-component minimum**: `B(G)` equals the minimum of `B(G_i)` over the connected
   components of a finite nonempty graph, together with the `disjointUnion` form.
2. **Isolated-vertex and twin characterizations**: `B(G) ≥ 1` with `B(G) = 1` if and only if `G`
   has an isolated vertex; if `G` has no isolated vertices, `B(G) = 2` if and only if `G` has a
   pair of twins.
3. **Generalized Johnson complement duality**: `B(J(n, k, a)) = B(J(n, n - k, n - 2k + a))` for
   `n ≥ k` and `n ≥ 2k - a`.
4. **Shared finite-subset and ceiling-division helpers**: pairwise disjoint `k`-subsets when
   `m * k ≤ n`, canonical `(k + 1) \ {i}` subsets embedded in `Fin n`, and rational ceiling
   equivalences for `⌈(k - a) / (a + 1)⌉`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_02125.zeroBlockingNumber_eq_sInf_connectedComponent`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_eq_inf'_of_equiv_connectedComponent`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_disjointUnion`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_ge_one`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_eq_one_iff_exists_isIsolated`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_eq_two_iff_hasTwinPair`
- `Papers.arxiv_2508_02125.three_le_zeroBlockingNumber_of_no_isolated_no_twins`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_compl`
- `Papers.arxiv_2508_02125.exists_pairwiseDisjoint_finset_card_eq`
- `Papers.arxiv_2508_02125.eraseCastFin`
- `Papers.arxiv_2508_02125.le_ceil_sub_div_add_one_iff`
- `Papers.arxiv_2508_02125.add_one_le_mul_ceil_sub_div_add_one`

## Source correspondence

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
- Proposition `\label{components}` (L85–87): `zeroBlockingNumber_eq_sInf_connectedComponent`,
  `zeroBlockingNumber_eq_inf'_of_equiv_connectedComponent`, `zeroBlockingNumber_disjointUnion`.
- Proposition `\label{isolated}` (L90–92): `zeroBlockingNumber_ge_one`,
  `zeroBlockingNumber_eq_one_iff_exists_isIsolated`.
- Proposition `\label{twins}` (L95–98): `zeroBlockingNumber_eq_two_iff_hasTwinPair`.
- Proposition `\label{change k a}`, first part (L125–128):
  `zeroBlockingNumber_generalizedJohnsonGraph_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Connected-Component Decomposition of the Zero Blocking Number -/

section Components

variable {V : Type*}

private lemma zeroForces_toSimpleGraph_iff {G : SimpleGraph V} (c : G.ConnectedComponent)
    (B : Set V) (u v : c) :
    c.toSimpleGraph.ZeroForces (Subtype.val ⁻¹' B) u v ↔ G.ZeroForces B u.1 v.1 := by
  simp only [zeroForces_iff, Set.mem_preimage]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine ⟨fun h z haz hzB ↦ ?_, fun h z haz hzB ↦ ?_⟩
  · have hzc : z ∈ c := c.mem_supp_of_adj_mem_supp u.2 haz
    exact congrArg Subtype.val (h ⟨z, hzc⟩ haz hzB)
  · exact Subtype.ext (h z.1 haz hzB)

private lemma mem_zeroForcingStep_preimage {G : SimpleGraph V} (c : G.ConnectedComponent)
    (B : Set V) (v : c) :
    v ∈ c.toSimpleGraph.zeroForcingStep (Subtype.val ⁻¹' B) ↔ v.1 ∈ G.zeroForcingStep B := by
  simp only [mem_zeroForcingStep, Set.mem_preimage]
  refine or_congr Iff.rfl ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, (zeroForces_toSimpleGraph_iff c B u v).mp hu⟩,
    fun ⟨u, hu⟩ ↦ ?_⟩
  have huc : u ∈ c := c.mem_supp_of_adj_mem_supp v.2 hu.2.2.1.symm
  exact ⟨⟨u, huc⟩, (zeroForces_toSimpleGraph_iff c B ⟨u, huc⟩ v).mpr hu⟩

private lemma zeroForcingStep_preimage {G : SimpleGraph V} (c : G.ConnectedComponent)
    (B : Set V) :
    c.toSimpleGraph.zeroForcingStep (Subtype.val ⁻¹' B) =
      Subtype.val ⁻¹' (G.zeroForcingStep B) := by
  ext v
  exact mem_zeroForcingStep_preimage c B v

private lemma zeroForcingStep_iterate_preimage {G : SimpleGraph V} (c : G.ConnectedComponent)
    (B : Set V) (n : ℕ) :
    (c.toSimpleGraph.zeroForcingStep)^[n] (Subtype.val ⁻¹' B) =
      Subtype.val ⁻¹' ((G.zeroForcingStep)^[n] B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, zeroForcingStep_preimage]

private lemma isZeroForcingSet_iff_forall_connectedComponent {G : SimpleGraph V} (B : Set V) :
    G.IsZeroForcingSet B ↔
      ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsZeroForcingSet (Subtype.val ⁻¹' B) := by
  simp only [isZeroForcingSet_iff, Set.eq_univ_iff_forall, mem_zeroForcingClosure,
    zeroForcingStep_iterate_preimage, Set.mem_preimage]
  refine ⟨fun h c v ↦ h v.1, fun h v ↦ h (G.connectedComponentMk v) ⟨v, rfl⟩⟩

private lemma isZeroBlockingSet_iff_exists_connectedComponent {G : SimpleGraph V} (W : Set V) :
    G.IsZeroBlockingSet W ↔
      ∃ c : G.ConnectedComponent, c.toSimpleGraph.IsZeroBlockingSet (Subtype.val ⁻¹' W) := by
  rw [isZeroBlockingSet_iff_not_isZeroForcingSet, isZeroForcingSet_iff_forall_connectedComponent]
  push Not
  simp only [isZeroBlockingSet_iff_not_isZeroForcingSet, Set.preimage_compl]

private lemma isZeroBlockingSet_image_val {G : SimpleGraph V} {c : G.ConnectedComponent}
    {Wc : Set c} (hWc : c.toSimpleGraph.IsZeroBlockingSet Wc) :
    G.IsZeroBlockingSet (Subtype.val '' Wc) := by
  rw [isZeroBlockingSet_iff_exists_connectedComponent]
  refine ⟨c, ?_⟩
  rwa [Set.preimage_image_eq _ Subtype.val_injective]

/-- **Component minimum (`sInf` form)**: for any finite nonempty simple graph `G`, `B(G)` equals
the minimum of `B(C)` over all connected components `C` of `G`. -/
theorem zeroBlockingNumber_eq_sInf_connectedComponent [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.zeroBlockingNumber =
      sInf (Set.range fun c : G.ConnectedComponent ↦ c.toSimpleGraph.zeroBlockingNumber) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine le_csInf ⟨_, G.connectedComponentMk v₀, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    have hne : Nonempty c := ⟨c.out, c.out_eq⟩
    obtain ⟨Wc, hWc, hcard⟩ := c.toSimpleGraph.exists_isZeroBlockingSet_ncard_eq
    have hW : G.IsZeroBlockingSet (Subtype.val '' Wc) := isZeroBlockingSet_image_val hWc
    have hle := G.zeroBlockingNumber_le_of_isZeroBlockingSet hW
    rwa [Set.ncard_image_of_injective Wc Subtype.val_injective, hcard] at hle
  · obtain ⟨W, hW, hcard⟩ := G.exists_isZeroBlockingSet_ncard_eq
    obtain ⟨c, hc⟩ := (isZeroBlockingSet_iff_exists_connectedComponent W).mp hW
    have hmem : c.toSimpleGraph.zeroBlockingNumber ∈
        Set.range fun c : G.ConnectedComponent ↦ c.toSimpleGraph.zeroBlockingNumber := ⟨c, rfl⟩
    have hle1 : sInf (Set.range fun c : G.ConnectedComponent ↦
        c.toSimpleGraph.zeroBlockingNumber) ≤ c.toSimpleGraph.zeroBlockingNumber :=
      Nat.sInf_le hmem
    have hle2 := c.toSimpleGraph.zeroBlockingNumber_le_of_isZeroBlockingSet hc
    have hle3 : (Subtype.val ⁻¹' W : Set c).ncard ≤ W.ncard := by
      rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' W) Subtype.val_injective]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite W)
    omega

/-- **Component minimum (`Fin r` form)**: if a finite graph `G` has `r ≥ 1` connected components
indexed by `e : Fin r ≃ G.ConnectedComponent`, then
`B(G) = min_{0 ≤ i < r} B((e i).toSimpleGraph)`. -/
theorem zeroBlockingNumber_eq_inf'_of_equiv_connectedComponent [Finite V] {r : ℕ} (hr : 0 < r)
    {G : SimpleGraph V} (e : Fin r ≃ G.ConnectedComponent) :
    G.zeroBlockingNumber =
      (Finset.univ : Finset (Fin r)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
        fun i ↦ (e i).toSimpleGraph.zeroBlockingNumber := by
  have hneC : Nonempty G.ConnectedComponent := ⟨e ⟨0, hr⟩⟩
  have hneV : Nonempty V := by
    obtain ⟨c⟩ := hneC
    exact ⟨c.out⟩
  rw [zeroBlockingNumber_eq_sInf_connectedComponent]
  have hneF : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hneF _ fun i _ ↦ ?_
    exact Nat.sInf_le ⟨e i, rfl⟩
  · refine le_csInf ⟨_, e ⟨0, hr⟩, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    have hle := Finset.inf'_le (fun i : Fin r ↦ (e i).toSimpleGraph.zeroBlockingNumber)
      (Finset.mem_univ (e.symm c))
    rwa [Equiv.apply_symm_apply] at hle

private lemma zeroForces_disjointUnion_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) (i : ι) (u v : W i) :
    (G i).ZeroForces {w | (⟨i, w⟩ : Σ j, W j) ∈ B} u v ↔
      (disjointUnion G).ZeroForces B ⟨i, u⟩ ⟨i, v⟩ := by
  simp only [zeroForces_iff, Set.mem_ofPred_eq, disjointUnion_adj_mk_mk, and_congr_right_iff]
  intro _ _ _
  refine ⟨fun h ⟨j, z⟩ haz hzB ↦ ?_, fun h z haz hzB ↦ ?_⟩
  · obtain ⟨hji, haz'⟩ := haz
    dsimp only at hji haz'
    subst hji
    exact congrArg (Sigma.mk i) (h z haz' hzB)
  · exact (Sigma.mk.inj (h ⟨i, z⟩ ⟨rfl, haz⟩ hzB)).2 |> eq_of_heq

private lemma mem_zeroForcingStep_disjointUnion_fiber {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) (i : ι) (v : W i) :
    v ∈ (G i).zeroForcingStep {w | (⟨i, w⟩ : Σ j, W j) ∈ B} ↔
      (⟨i, v⟩ : Σ j, W j) ∈ (disjointUnion G).zeroForcingStep B := by
  simp only [mem_zeroForcingStep, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl ⟨fun ⟨u, hu⟩ ↦ ⟨⟨i, u⟩, (zeroForces_disjointUnion_iff G B i u v).mp hu⟩,
    fun ⟨⟨j, u⟩, hu⟩ ↦ ?_⟩
  have hji : j = i := hu.2.2.1.1
  subst hji
  exact ⟨u, (zeroForces_disjointUnion_iff G B j u v).mpr hu⟩

private lemma zeroForcingStep_iterate_disjointUnion_fiber {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (B : Set (Σ i, W i)) (i : ι) (n : ℕ) :
    ((G i).zeroForcingStep)^[n] {w | (⟨i, w⟩ : Σ j, W j) ∈ B} =
      {w | (⟨i, w⟩ : Σ j, W j) ∈ ((disjointUnion G).zeroForcingStep)^[n] B} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext v
    exact mem_zeroForcingStep_disjointUnion_fiber G _ i v

private lemma isZeroBlockingSet_disjointUnion_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    (disjointUnion G).IsZeroBlockingSet S ↔
      ∃ i : ι, (G i).IsZeroBlockingSet {w | (⟨i, w⟩ : Σ j, W j) ∈ S} := by
  rw [isZeroBlockingSet_iff_not_isZeroForcingSet]
  have hcompl (i : ι) :
      ({w | (⟨i, w⟩ : Σ j, W j) ∈ S}ᶜ : Set (W i)) = {w | (⟨i, w⟩ : Σ j, W j) ∈ Sᶜ} := rfl
  have hzf : (disjointUnion G).IsZeroForcingSet Sᶜ ↔
      ∀ i : ι, (G i).IsZeroForcingSet ({w | (⟨i, w⟩ : Σ j, W j) ∈ S}ᶜ) := by
    simp only [isZeroForcingSet_iff, Set.eq_univ_iff_forall, mem_zeroForcingClosure]
    refine ⟨fun h i w ↦ ?_, fun h ⟨i, w⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := h ⟨i, w⟩
      exact ⟨n, by rw [hcompl i, zeroForcingStep_iterate_disjointUnion_fiber]; exact hn⟩
    · obtain ⟨n, hn⟩ := h i w
      rw [hcompl i, zeroForcingStep_iterate_disjointUnion_fiber] at hn
      exact ⟨n, hn⟩
  rw [hzf]
  push Not
  simp only [isZeroBlockingSet_iff_not_isZeroForcingSet]

/-- **Disjoint-union minimum**: for any nonempty finite family of finite nonempty graphs
`G : ∀ i, SimpleGraph (W i)`, `(disjointUnion G).zeroBlockingNumber` equals the minimum of
`(G i).zeroBlockingNumber`. -/
theorem zeroBlockingNumber_disjointUnion {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Type*}
    [∀ i, Finite (W i)] [∀ i, Nonempty (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (disjointUnion G).zeroBlockingNumber =
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty fun i ↦ (G i).zeroBlockingNumber := by
  classical
  have hneSigma : Nonempty (Σ i, W i) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨w₀⟩ := ‹∀ i, Nonempty (W i)› i₀
    exact ⟨⟨i₀, w₀⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨Si, hSi, hcard⟩ := (G i).exists_isZeroBlockingSet_ncard_eq
    let S : Set (Σ j, W j) := (Sigma.mk i) '' Si
    have hS : (disjointUnion G).IsZeroBlockingSet S := by
      rw [isZeroBlockingSet_disjointUnion_iff]
      refine ⟨i, ?_⟩
      have heq : {w | (⟨i, w⟩ : Σ j, W j) ∈ S} = Si := by
        ext w
        simp [S]
      rwa [heq]
    have hle := (disjointUnion G).zeroBlockingNumber_le_of_isZeroBlockingSet hS
    rwa [Set.ncard_image_of_injective Si sigma_mk_injective, hcard] at hle
  · obtain ⟨S, hS, hcard⟩ := (disjointUnion G).exists_isZeroBlockingSet_ncard_eq
    obtain ⟨i, hi⟩ := (isZeroBlockingSet_disjointUnion_iff G S).mp hS
    have hle1 : (Finset.univ : Finset ι).inf' Finset.univ_nonempty
        (fun j ↦ (G j).zeroBlockingNumber) ≤ (G i).zeroBlockingNumber :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hle2 := (G i).zeroBlockingNumber_le_of_isZeroBlockingSet hi
    have hle3 : ({w | (⟨i, w⟩ : Σ j, W j) ∈ S} : Set (W i)).ncard ≤ S.ncard := by
      rw [← Set.ncard_image_of_injective {w | (⟨i, w⟩ : Σ j, W j) ∈ S} sigma_mk_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite S)
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    omega

end Components

/-! ### 2. Isolated Vertices and Twin Characterizations -/

section SmallValues

variable {V : Type*}

/-- **Positivity of `B(G)`**: every finite nonempty simple graph satisfies `1 ≤ B(G)`. -/
theorem zeroBlockingNumber_ge_one [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.zeroBlockingNumber :=
  G.one_le_zeroBlockingNumber

/-- **Isolated-vertex characterization (`B(G) = 1`)**: for every finite nonempty simple graph `G`,
`B(G) = 1` if and only if `G` has an isolated vertex. -/
theorem zeroBlockingNumber_eq_one_iff_exists_isIsolated [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    G.zeroBlockingNumber = 1 ↔ ∃ v : V, G.IsIsolated v := by
  classical
  let _ := Fintype.ofFinite V
  rw [G.zeroBlockingNumber_eq_card_sub_failedZeroForcingNumber]
  have hle := G.failedZeroForcingNumber_le_card_sub_one
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [← G.failedZeroForcingNumber_eq_card_sub_one_iff]
  omega

private lemma areTwins_component_iff {G : SimpleGraph V} (hno : ∀ v : V, ¬ G.IsIsolated v)
    {u v : V} :
    G.AreTwins u v ↔
      ∃ c : G.ConnectedComponent, ∃ hu : u ∈ c, ∃ hv : v ∈ c,
        c.toSimpleGraph.AreTwins ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ⟨fun huv ↦ ?_, fun ⟨c, hu, hv, huvc⟩ ↦ ⟨Subtype.coe_ne_coe.mpr huvc.ne, ?_⟩⟩
  · have hreach : G.Reachable u v := by
      by_cases hadj : G.Adj u v
      · exact hadj.reachable
      · have hnotiso : ¬ G.IsIsolated u := hno u
        simp only [IsIsolated, not_forall, not_not] at hnotiso
        obtain ⟨w, huw⟩ := hnotiso
        have hwu : w ≠ u := (G.ne_of_adj huw).symm
        have hwv : w ≠ v := fun hwv ↦ hadj (hwv ▸ huw)
        have hvw : G.Adj v w := (huv.adj_iff hwu hwv).mp huw
        exact huw.reachable.trans hvw.symm.reachable
    let c := G.connectedComponentMk u
    have hu : u ∈ c := rfl
    have hv : v ∈ c := (c.mem_supp_iff v).mpr (ConnectedComponent.sound hreach.symm)
    refine ⟨c, hu, hv, Subtype.coe_ne_coe.mp huv.ne, fun w hwu hwv ↦ ?_⟩
    change G.Adj u w.1 ↔ G.Adj v w.1
    exact huv.adj_iff (Subtype.coe_ne_coe.mpr hwu) (Subtype.coe_ne_coe.mpr hwv)
  · intro w hwu hwv
    by_cases hwc : w ∈ c
    · have h := huvc.adj_iff (w := ⟨w, hwc⟩)
        (fun heq ↦ hwu (congrArg Subtype.val heq)) (fun heq ↦ hwv (congrArg Subtype.val heq))
      simpa only [ConnectedComponent.toSimpleGraph_adj] using h
    · have hnu : ¬ G.Adj u w := fun hadj ↦ hwc (c.mem_supp_of_adj_mem_supp hu hadj)
      have hnv : ¬ G.Adj v w := fun hadj ↦ hwc (c.mem_supp_of_adj_mem_supp hv hadj)
      simp [hnu, hnv]

private lemma hasTwinPair_iff_exists_component_hasTwinPair {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    G.HasTwinPair ↔ ∃ c : G.ConnectedComponent, c.toSimpleGraph.HasTwinPair := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun ⟨c, ⟨u, v, huv⟩⟩ ↦ ?_⟩
  · obtain ⟨c, hu, hv, huvc⟩ := (areTwins_component_iff hno).mp huv
    exact ⟨c, ⟨u, hu⟩, ⟨v, hv⟩, huvc⟩
  · exact ⟨u.1, v.1, (areTwins_component_iff hno).mpr ⟨c, u.2, v.2, huv⟩⟩

/-- **Twin characterization (`B(G) = 2`)**: for any finite simple graph `G` without isolated
vertices, `B(G) = 2` if and only if `G` has a pair of twins. -/
theorem zeroBlockingNumber_eq_two_iff_hasTwinPair [Finite V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) :
    G.zeroBlockingNumber = 2 ↔ G.HasTwinPair := by
  classical
  by_cases hne : Nonempty V
  · let _ := Fintype.ofFinite V
    have hcomp_ne (c : G.ConnectedComponent) : Nonempty c := ⟨c.out, c.out_eq⟩
    have hcomp_noiso (c : G.ConnectedComponent) (v : c) : ¬ c.toSimpleGraph.IsIsolated v := by
      have h := hno v.1
      simp only [IsIsolated, not_forall, not_not] at h ⊢
      obtain ⟨w, hw⟩ := h
      exact ⟨⟨w, c.mem_supp_of_adj_mem_supp v.2 hw⟩, hw⟩
    have hcomp_two_le_card (c : G.ConnectedComponent) : 2 ≤ Fintype.card c := by
      obtain ⟨v⟩ := hcomp_ne c
      have h := hcomp_noiso c v
      simp only [IsIsolated, not_forall, not_not] at h
      obtain ⟨w, hw⟩ := h
      exact Fintype.one_lt_card_iff.mpr ⟨v, w, c.toSimpleGraph.ne_of_adj hw⟩
    have hcomp_two_le_B (c : G.ConnectedComponent) : 2 ≤ c.toSimpleGraph.zeroBlockingNumber := by
      have _ := hcomp_ne c
      have h1 := c.toSimpleGraph.one_le_zeroBlockingNumber
      have hne1 : c.toSimpleGraph.zeroBlockingNumber ≠ 1 :=
        (zeroBlockingNumber_eq_one_iff_exists_isIsolated c.toSimpleGraph).not.mpr
          fun ⟨v, hv⟩ ↦ hcomp_noiso c v hv
      omega
    have hcomp_two_iff (c : G.ConnectedComponent) :
        c.toSimpleGraph.zeroBlockingNumber = 2 ↔ c.toSimpleGraph.HasTwinPair := by
      have _ := hcomp_ne c
      have hB_nat := c.toSimpleGraph.zeroBlockingNumber_eq_natCard_sub_failedZeroForcingNumber
      have hcard2 : 2 ≤ Nat.card c := by
        rw [Nat.card_eq_fintype_card]
        exact hcomp_two_le_card c
      have hF_le : c.toSimpleGraph.failedZeroForcingNumber ≤ Nat.card c - 2 := by
        have hB2 := hcomp_two_le_B c
        omega
      have hconn := c.connected_toSimpleGraph
      have hiff := hconn.failedZeroForcingNumber_eq_card_sub_two_iff (hcomp_two_le_card c)
      rw [← Nat.card_eq_fintype_card] at hiff
      constructor
      · intro hB
        have hF : c.toSimpleGraph.failedZeroForcingNumber = Nat.card c - 2 := by omega
        obtain ⟨M, hM, hMcard⟩ := hiff.mp hF
        obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hMcard
        exact ⟨u, v, areTwins_iff_ne_and_isModule.mpr ⟨huv, hM⟩⟩
      · intro ⟨u, v, huv⟩
        have hF : c.toSimpleGraph.failedZeroForcingNumber = Nat.card c - 2 :=
          hiff.mpr ⟨{u, v}, huv.isModule, Set.ncard_pair huv.ne⟩
        rw [hB_nat, hF, Nat.sub_sub_self hcard2]
    rw [zeroBlockingNumber_eq_sInf_connectedComponent,
      hasTwinPair_iff_exists_component_hasTwinPair hno]
    constructor
    · intro hs
      obtain ⟨v₀⟩ := hne
      have hs_mem : 2 ∈ Set.range fun c : G.ConnectedComponent ↦
          c.toSimpleGraph.zeroBlockingNumber := by
        rw [← hs]
        exact Nat.sInf_mem ⟨_, G.connectedComponentMk v₀, rfl⟩
      obtain ⟨c, hc⟩ := hs_mem
      exact ⟨c, (hcomp_two_iff c).mp hc⟩
    · rintro ⟨c, hc⟩
      have hc2 := (hcomp_two_iff c).mpr hc
      refine le_antisymm ?_ ?_
      · exact hc2 ▸ Nat.sInf_le ⟨c, rfl⟩
      · refine le_csInf ⟨_, c, rfl⟩ ?_
        rintro _ ⟨c', rfl⟩
        exact hcomp_two_le_B c'
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [G.zeroBlockingNumber_eq_zero_of_isEmpty]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.nontrivial (not_nontrivial V)⟩

/-- If a finite nonempty graph `G` has neither isolated vertices nor twin pairs, then `3 ≤ B(G)`.
-/
theorem three_le_zeroBlockingNumber_of_no_isolated_no_twins [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hno : ∀ v : V, ¬ G.IsIsolated v) (htw : ¬ G.HasTwinPair) :
    3 ≤ G.zeroBlockingNumber := by
  have h1 := G.one_le_zeroBlockingNumber
  have hne1 : G.zeroBlockingNumber ≠ 1 :=
    (zeroBlockingNumber_eq_one_iff_exists_isIsolated G).not.mpr fun ⟨v, hv⟩ ↦ hno v hv
  have hne2 : G.zeroBlockingNumber ≠ 2 :=
    (zeroBlockingNumber_eq_two_iff_hasTwinPair hno).not.mpr htw
  omega

end SmallValues

/-! ### 3. Complement Duality for Generalized Johnson Graphs -/

section ComplementDuality

private def generalizedJohnsonGraphCongr {V : Type*} [DecidableEq V] {k₁ k₂ i₁ i₂ : ℕ}
    (hk : k₁ = k₂) (hi : i₁ = i₂) :
    generalizedJohnsonGraph V k₁ i₁ ≃g generalizedJohnsonGraph V k₂ i₂ where
  toFun s := ⟨s.1, hk ▸ s.2⟩
  invFun s := ⟨s.1, hk.symm ▸ s.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by subst hk hi; exact Iff.rfl

/-- **Generalized Johnson complement symmetry**: for `k ≤ n` and `2 * k ≤ n + a`,
`B(J(n, k, a)) = B(J(n, n - k, n - 2k + a))`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_compl {n k a : ℕ} (hk : k ≤ n)
    (ha : 2 * k ≤ n + a) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber =
      (generalizedJohnsonGraph (Fin n) (n - k) (n + a - 2 * k)).zeroBlockingNumber := by
  have iso1 := generalizedJohnsonGraphComplIso (V := Fin n) (k := k) (i := a)
    (by simpa only [Fintype.card_fin] using hk)
    (by simpa only [Fintype.card_fin] using ha)
  have iso2 := generalizedJohnsonGraphCongr (V := Fin n)
    (k₁ := Fintype.card (Fin n) - k) (k₂ := n - k)
    (i₁ := Fintype.card (Fin n) + a - 2 * k) (i₂ := n + a - 2 * k)
    (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin])
  exact iso1.zeroBlockingNumber_eq.trans iso2.zeroBlockingNumber_eq

end ComplementDuality

/-! ### 4. Shared Finite-Subset and Ceiling-Division Toolkit -/

section SharedHelpers

/-- When `m * k ≤ n`, `Fin n` admits `m` pairwise disjoint `k`-element subsets. -/
theorem exists_pairwiseDisjoint_finset_card_eq {n m k : ℕ} (hmk : m * k ≤ n) :
    ∃ W : Fin m → {s : Finset (Fin n) // s.card = k},
      Pairwise fun i j ↦ Disjoint (W i).1 (W j).1 := by
  have hstep (i : Fin m) (j : Fin k) : i.val * k + j.val < n := by
    have h1 : i.val * k + j.val < (i.val + 1) * k := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact h1.trans_le ((Nat.mul_le_mul_right k i.isLt).trans hmk)
  let emb (i : Fin m) : Fin k ↪ Fin n :=
    ⟨fun j ↦ ⟨i.val * k + j.val, hstep i j⟩, fun a b h ↦ by
      have hval : i.val * k + a.val = i.val * k + b.val := congrArg Fin.val h
      ext
      omega⟩
  refine ⟨fun i ↦ ⟨Finset.univ.map (emb i), by simp⟩, fun i j hij ↦ ?_⟩
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hxi
  obtain ⟨b, _, hxb⟩ := Finset.mem_map.mp hxj
  have hval : j.val * k + b.val = i.val * k + a.val := congrArg Fin.val hxb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have ha : a.val < k := a.isLt
    have hle : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k hlt
    rw [Nat.add_mul, one_mul] at hle
    omega
  · have hb : b.val < k := b.isLt
    have hle : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k hlt
    rw [Nat.add_mul, one_mul] at hle
    omega

/-- Canonical `k`-subset `[k + 1] \ {i}` embedded in `Fin n` when `k + 1 ≤ n`. -/
@[expose] def eraseCastFin {n k : ℕ} (hk : k + 1 ≤ n) (i : Fin (k + 1)) :
    {s : Finset (Fin n) // s.card = k} :=
  ⟨(Finset.univ.erase i).map (Fin.castLEEmb hk), by
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega⟩

/-- Underlying finset of `eraseCastFin hk i`. -/
@[simp, grind =] theorem eraseCastFin_val {n k : ℕ} (hk : k + 1 ≤ n) (i : Fin (k + 1)) :
    (eraseCastFin hk i).1 = (Finset.univ.erase i).map (Fin.castLEEmb hk) := rfl

/-- Membership in `eraseCastFin hk i`: `Fin.castLE hk j ∈ (eraseCastFin hk i).1 ↔ j ≠ i`. -/
theorem castLE_mem_eraseCastFin {n k : ℕ} (hk : k + 1 ≤ n) (i j : Fin (k + 1)) :
    Fin.castLE hk j ∈ (eraseCastFin hk i).1 ↔ j ≠ i := by
  simp [eraseCastFin_val, Fin.castLEEmb]

/-- General membership characterization for `eraseCastFin hk i`. -/
theorem mem_eraseCastFin_iff {n k : ℕ} (hk : k + 1 ≤ n) (i : Fin (k + 1)) (x : Fin n) :
    x ∈ (eraseCastFin hk i).1 ↔ ∃ j : Fin (k + 1), j ≠ i ∧ Fin.castLE hk j = x := by
  simp only [eraseCastFin_val, Finset.mem_map, Finset.mem_erase, ne_eq, Finset.mem_univ,
    and_true, Fin.castLEEmb_apply]

/-- Injectivity of `eraseCastFin hk`. -/
theorem eraseCastFin_injective {n k : ℕ} (hk : k + 1 ≤ n) :
    Injective (eraseCastFin hk) := by
  intro i j hij
  by_contra hne
  have hi : Fin.castLE hk i ∈ (eraseCastFin hk j).1 :=
    (castLE_mem_eraseCastFin hk j i).mpr hne
  rw [← hij] at hi
  exact ((castLE_mem_eraseCastFin hk i i).mp hi) rfl

/-- Equivalence for the ceiling lower bound: for `a ≤ k` and `1 ≤ m`,
`m ≤ ⌈(k - a) / (a + 1)⌉ + 1` if and only if `(a + 1) * (m - 1) ≤ k`. -/
theorem le_ceil_sub_div_add_one_iff {k a m : ℕ} (hak : a ≤ k) (hm : 1 ≤ m) :
    m ≤ Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 1 ↔ (a + 1) * (m - 1) ≤ k := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  have hpos : (0 : ℚ) < ((a + 1 : ℕ) : ℚ) := by positivity
  have hlt_iff : m - 2 < Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) ↔
      (a + 1) * (m - 1) ≤ k := by
    rw [Nat.lt_ceil, lt_div_iff₀ hpos]
    norm_cast
    have hmul : (m - 2) * (a + 1) + (a + 1) = (a + 1) * (m - 1) := by
      have hm1 : m - 1 = (m - 2) + 1 := by omega
      rw [hm1]
      ring
    omega
  omega

/-- Ceiling division multiplication bound: for `a ≤ k`,
`k + 1 ≤ (a + 1) * (⌈(k - a) / (a + 1)⌉ + 1)`. -/
theorem add_one_le_mul_ceil_sub_div_add_one {k a : ℕ} (hak : a ≤ k) :
    k + 1 ≤ (a + 1) * (Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 1) := by
  have hpos : (0 : ℚ) < ((a + 1 : ℕ) : ℚ) := by positivity
  have hceil : ((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ) ≤
      (Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) : ℚ) := Nat.le_ceil _
  rw [div_le_iff₀ hpos] at hceil
  have hnat : k - a ≤ Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) * (a + 1) := by
    exact_mod_cast hceil
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (a + 1)]
  omega

end SharedHelpers

end Papers.arxiv_2508_02125
