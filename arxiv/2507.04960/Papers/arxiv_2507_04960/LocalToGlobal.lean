module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.LocalModel

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local-to-Global Approximation (`prop:local_approx_w_errors`, `prop:local_approx`)

This module formalizes Section 3 and Section 4 (`sec:propwitherrors`) of Bonamy, Gavoille,
Picavet, and Wesolek (`arXiv:2507.04960`):

- Shared componentwise approximation bound (`card_outputSet_diff_error_le`) using a `(d + 1)`-color
  `f (2 * k + 2)`-bounded coloring of `G^(2k+2)` and Fact 1 (`fact_dom`).
- Algorithm 1 (`algoB`, `main.tex:341-359`) and **Proposition `prop:local_approx_w_errors`**
  (`prop_local_approx_w_errors`, `main.tex:332-337`): converting a `k`-uniform `α`-approximation
  on a hereditary class `C` into a `k`-uniform `(α (d + 1) + 1)`-approximation (or `α (d + 1)`
  when `T`-locally-`C`) on a class `D` with `d`-dimensional control function `f` in `T + δ + 2`
  rounds, where `T = f (2 * k + 2) + max (k + 1) r`.
- **Proposition `prop:local_approx`** (`main.tex:325-327`): sharp repaired statements
  (`prop_local_approx` and `prop_local_approx_literal_of_pos`) proving that `A` itself is a
  `k`-uniform (hence global) `α (d + 1)`-approximation on `D` under
  `max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1)`-locality (in particular under
  literal `(f (2 * k + 2) + A.rounds)`-locality whenever `1 ≤ f (2 * k + 2)` and
  `k + 1 ≤ A.rounds`). See `LocalApproxCounterexample.lean` for the counterexample at
  `f (2 * k + 2) = 0`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph Cslib.Distributed.LocalGraph

/-! ### 1. Shared Componentwise Approximation Bound -/

section ComponentBound

/-- Core componentwise counting lemma from Section 3 (`main.tex:418-468`): for any finite graph `G`
whose `(2k + 2)`-th power admits a `(d + 1)`-coloring `f (2k + 2)`-bounded in `G`, and any
`T ≥ f (2k + 2) + max (k + 1) A.rounds`, the vertices outside the `T`-error set selected by a
`k`-uniform `α`-approximation `A` on hereditary `C` satisfy
`|(A(G) \ X) ∩ W| ≤ α (d + 1) * MDS(G, N^k[W])` for every `W ⊆ V(G)`. -/
theorem card_outputSet_diff_error_le {V : Type*} [Fintype V]
    (A : LocalMDSAlg) {C : GraphClass} {k d T : ℕ} {α : ℝ} {f : ℕ → ℕ}
    (hα : 0 ≤ α) (hA : IsUniformApprox A C k α)
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (hcol : IsColorableBounded (graphPower G (2 * k + 2)) G (d + 1) (f (2 * k + 2)))
    (hT : f (2 * k + 2) + max (k + 1) A.rounds ≤ T)
    (W : Set V) :
    (((A.outputSet G id \ errorSet C T G) ∩ W).ncard : ℝ) ≤
      α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) := by
  classical
  obtain ⟨col, hcol_bound⟩ := (isColorableBounded_iff).mp hcol
  let S : Set V := (A.outputSet G id \ errorSet C T G) ∩ W
  -- Partition `S` by color class `i : Fin (d + 1)`.
  have hpart_col : S.ncard = ∑ i : Fin (d + 1), (S ∩ {v : V | col v = i}).ncard := by
    let Sf : Finset V := S.toFinite.toFinset
    have hSf : (Sf : Set V) = S := Set.Finite.coe_toFinset _
    have hcard_S : S.ncard = Sf.card := by rw [← Set.ncard_coe_finset, hSf]
    rw [hcard_S]
    have hbi : Sf = Finset.univ.biUnion (fun i : Fin (d + 1) => Sf.filter (fun v => col v =
      i)) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hv => ⟨col v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (d + 1)))
        (fun i => Sf.filter (fun v => col v = i)) := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoe : ((Sf.filter (fun v => col v = i) : Finset V) : Set V) = S ∩ {v : V | col v =
      i} := by
      ext v
      simp [Sf, S]
    rw [← Set.ncard_coe_finset, hcoe]
  -- Bound each color class `i` by `α * mds G (closedBallSet G k W)`.
  have hcol_le : ∀ i : Fin (d + 1),
      ((S ∩ {v : V | col v = i}).ncard : ℝ) ≤ α * (mds G (closedBallSet G k W) : ℝ) := by
    intro i
    let Gi : SimpleGraph {v : V // col v = i} := (graphPower G (2 * k + 2)).induce {v | col v = i}
    have : Fintype Gi.ConnectedComponent := Fintype.ofFinite _
    let compSet (comp : Gi.ConnectedComponent) : Set V :=
      {v : V | ∃ hv : col v = i, Gi.connectedComponentMk ⟨v, hv⟩ = comp}
    -- Partition `S ∩ {v | col v = i}` across connected components of `Gi`.
    let Si : Finset V := (S ∩ {v : V | col v = i}).toFinite.toFinset
    have hSi_coe : (Si : Set V) = S ∩ {v : V | col v = i} := Set.Finite.coe_toFinset _
    have hSi_part : Si.card =
        ∑ comp : Gi.ConnectedComponent, (S ∩ compSet comp).ncard := by
      have hbi : Si = Finset.univ.biUnion
          (fun comp : Gi.ConnectedComponent => Si.filter (fun v => v ∈ compSet comp)) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hv
          have hvcol : col v = i := (hSi_coe ▸ Finset.mem_coe.mpr hv).2
          exact ⟨Gi.connectedComponentMk ⟨v, hvcol⟩, hv, ⟨hvcol, rfl⟩⟩
        · rintro ⟨_, hv, _⟩
          exact hv
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Gi.ConnectedComponent)
          (fun comp => Si.filter (fun v => v ∈ compSet comp)) := by
        intro c₁ _ c₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨hv1', rfl⟩ := (Finset.mem_filter.mp hv1).2
        obtain ⟨hv2', h2⟩ := (Finset.mem_filter.mp hv2).2
        exact hne h2
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun comp _ => ?_
      have hcoe : ((Si.filter (fun v => v ∈ compSet comp) : Finset V) : Set V) =
          S ∩ compSet comp := by
        ext v
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · rintro ⟨hvSi, hvc⟩
          have hv' : v ∈ S ∩ {v : V | col v = i} := hSi_coe ▸ Finset.mem_coe.mpr hvSi
          exact ⟨hv'.1, hvc⟩
        · rintro ⟨hvS, hvc⟩
          have hvSi : v ∈ Si := by rw [← Finset.mem_coe, hSi_coe]; exact ⟨hvS, hvc.1⟩
          exact ⟨hvSi, hvc⟩
      rw [← Set.ncard_coe_finset, hcoe]
    -- Per-component upper bound: `|S ∩ compSet comp| ≤ α * mds G (closedBallSet G k (compSet comp ∩
    -- W))`.
    have hcomp_le : ∀ comp : Gi.ConnectedComponent,
        ((S ∩ compSet comp).ncard : ℝ) ≤
          α * (mds G (closedBallSet G k (compSet comp ∩ W)) : ℝ) := by
      intro comp
      by_cases hall : compSet comp ⊆ errorSet C T G
      · have hemp : S ∩ compSet comp = ∅ := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨_, hvnot⟩, _⟩, hvc⟩
          exact hvnot (hall hvc)
        rw [hemp, Set.ncard_empty, Nat.cast_zero]
        exact mul_nonneg hα (Nat.cast_nonneg _)
      · rw [Set.not_subset] at hall
        obtain ⟨v, hv_comp, hv_not_err⟩ := hall
        let Bv : Set V := closedBall G T v
        let Gv : SimpleGraph Bv := G.induce Bv
        have hGv_C : C.Contains Gv := by
          rwa [mem_errorSet_iff, not_not] at hv_not_err
        -- Every `u ∈ compSet comp` is at distance `≤ f (2k + 2)` from `v`.
        have hdiam_v : ∀ u ∈ compSet comp, G.edist v u ≤ (f (2 * k + 2) : ℕ∞) := by
          rintro u ⟨hu_col, hu_eq⟩
          obtain ⟨hv_col, hv_eq⟩ := hv_comp
          have hreach : Gi.Reachable ⟨v, hv_col⟩ ⟨u, hu_col⟩ :=
            ConnectedComponent.exact (hv_eq.trans hu_eq.symm)
          exact hcol_bound i ⟨v, hv_col⟩ ⟨u, hu_col⟩ hreach
        -- Hence for any `t ≤ max (k + 1) A.rounds` and `u ∈ compSet comp`, `N^t[u] ⊆ N^T[v]`.
        have hball_sub : ∀ {t : ℕ}, t ≤ max (k + 1) A.rounds → ∀ u ∈ compSet comp,
            closedBall G t u ⊆ Bv := by
          intro t ht u hu z hz
          rw [mem_closedBall_iff] at hz ⊢
          calc
            G.edist v z ≤ G.edist v u + G.edist u z := G.edist_triangle
            _ ≤ (f (2 * k + 2) : ℕ∞) + (t : ℕ∞) := add_le_add (hdiam_v u hu) hz
            _ = ((f (2 * k + 2) + t : ℕ) : ℕ∞) := by rw [Nat.cast_add]
            _ ≤ (T : ℕ∞) := Nat.cast_le.mpr (by omega)
        have hcomp_sub_Bv : compSet comp ⊆ Bv := fun u hu =>
          hball_sub (Nat.zero_le _) u hu (self_mem_closedBall G 0 u)
        -- Apply `hA.eval` to `Gv` with `id ∘ Subtype.val` and target `Subtype.val ⁻¹' (compSet comp
        -- ∩ W)`.
        have hid_sub : Function.Injective (id ∘ (Subtype.val : Bv → V)) :=
          hid.comp Subtype.val_injective
        obtain ⟨_, hunif_v⟩ := hA.eval hGv_C hid_sub
        let Wv : Set Bv := Subtype.val ⁻¹' (compSet comp ∩ W)
        have hbound_v := hunif_v Wv
        -- Compare `(S ∩ compSet comp).ncard` with `(A.outputSet Gv _ ∩ Wv).ncard`.
        have hcard_le : (S ∩ compSet comp).ncard ≤
            (A.outputSet Gv (id ∘ Subtype.val) ∩ Wv).ncard := by
          have himg : Subtype.val '' (A.outputSet Gv (id ∘ Subtype.val) ∩ Wv) =
              A.outputSet G id ∩ (compSet comp ∩ W) := by
            ext u
            constructor
            · rintro ⟨⟨u', hu'Bv⟩, ⟨hu'A, hu'W⟩, rfl⟩
              have hbr : closedBall G A.rounds u' ⊆ Bv := hball_sub (le_max_right _ _) u' hu'W.1
              have hu'G : u' ∈ A.outputSet G id :=
                (A.mem_outputSet_induce_iff G id hbr).mpr hu'A
              exact ⟨hu'G, hu'W⟩
            · rintro ⟨huG, huC, huW⟩
              have hbr : closedBall G A.rounds u ⊆ Bv := hball_sub (le_max_right _ _) u huC
              have huBv : u ∈ Bv := hcomp_sub_Bv huC
              refine ⟨⟨u, huBv⟩, ⟨?_, ⟨huC, huW⟩⟩, rfl⟩
              exact (A.mem_outputSet_induce_iff G id hbr).mp huG
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro u ⟨⟨⟨huA, _⟩, huW⟩, huC⟩
          exact ⟨huA, huC, huW⟩
        -- Compare `mds Gv (closedBallSet Gv k Wv)` with `mds G (closedBallSet G k (compSet comp ∩
        -- W))`.
        have hball_eq : closedBallSet Gv k Wv =
            Subtype.val ⁻¹' closedBallSet G k (compSet comp ∩ W) := by
          ext x
          simp only [mem_closedBallSet_iff, Set.mem_preimage]
          constructor
          · rintro ⟨y, hyW, hyx⟩
            have hbr : closedBall G k y.1 ⊆ Bv :=
              hball_sub (le_trans (Nat.le_succ k) (le_max_left _ _)) y.1 hyW.1
            have hyx' : x.1 ∈ closedBall G k y.1 :=
              (mem_closedBall_induce_iff hbr x).mp (mem_closedBall_iff.mpr hyx)
            exact ⟨y.1, hyW, mem_closedBall_iff.mp hyx'⟩
          · rintro ⟨u, huW, hux⟩
            have hbr : closedBall G k u ⊆ Bv :=
              hball_sub (le_trans (Nat.le_succ k) (le_max_left _ _)) u huW.1
            have huBv : u ∈ Bv := hcomp_sub_Bv huW.1
            refine ⟨⟨u, huBv⟩, huW, ?_⟩
            exact mem_closedBall_iff.mp ((mem_closedBall_induce_iff hbr x).mpr
              (mem_closedBall_iff.mpr hux))
        have hnbhd_sub : closedNbhdSet G (closedBallSet G k (compSet comp ∩ W)) ⊆ Bv := by
          intro z hz
          rw [closedNbhdSet_eq] at hz
          have hz' := closedBallSet_closedBallSet_subset G 1 k (compSet comp ∩ W) hz
          obtain ⟨u, huW, huz⟩ := mem_closedBallSet_iff.mp hz'
          have hbr : closedBall G (k + 1) u ⊆ Bv := hball_sub (le_max_left _ _) u huW.1
          exact hbr (mem_closedBall_iff.mpr (by rwa [add_comm] at huz))
        have hmds_eq : mds Gv (closedBallSet Gv k Wv) =
            mds G (closedBallSet G k (compSet comp ∩ W)) := by
          rw [hball_eq]
          exact mds_induce_eq_of_closedNbhdSet_subset hnbhd_sub
        rw [hmds_eq] at hbound_v
        exact le_trans (Nat.cast_le.mpr hcard_le) hbound_v
    -- Distinct components `c₁ ≠ c₂` have disjoint `N^{k+1}` neighborhoods, so the sum of
    -- component `mds` values is at most `mds G (closedBallSet G k W)`.
    have hdisj_nbhd : ∀ c₁ c₂ : Gi.ConnectedComponent, c₁ ≠ c₂ →
        Disjoint (closedNbhdSet G (closedBallSet G k (compSet c₁ ∩ W)))
          (closedNbhdSet G (closedBallSet G k (compSet c₂ ∩ W))) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [closedNbhdSet_eq] at hz1 hz2
      have h1 := closedBallSet_closedBallSet_subset G 1 k (compSet c₁ ∩ W) hz1
      have h2 := closedBallSet_closedBallSet_subset G 1 k (compSet c₂ ∩ W) hz2
      obtain ⟨u, ⟨⟨hu_col, hu_c⟩, _⟩, huz⟩ := mem_closedBallSet_iff.mp h1
      obtain ⟨v, ⟨⟨hv_col, hv_c⟩, _⟩, hvz⟩ := mem_closedBallSet_iff.mp h2
      have huv_le : G.edist u v ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
        calc
          G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
          _ ≤ ((1 + k : ℕ) : ℕ∞) + ((1 + k : ℕ) : ℕ∞) :=
            add_le_add huz (G.edist_comm ▸ hvz)
          _ = ((2 * k + 2 : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; congr 1; omega
      have hreach : Gi.Reachable ⟨u, hu_col⟩ ⟨v, hv_col⟩ := by
        by_cases huv : u = v
        · subst huv; exact Reachable.refl _
        · exact Adj.reachable (graphPower_adj.mpr ⟨huv, huv_le⟩)
      exact hne (hu_c.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hv_c))
    obtain ⟨M, hMdom, hMcard⟩ := exists_dominates_card_eq_mds G (closedBallSet G k W)
    have hsum_mds : ∑ comp : Gi.ConnectedComponent,
        mds G (closedBallSet G k (compSet comp ∩ W)) ≤ mds G (closedBallSet G k W) := by
      let Mpart (comp : Gi.ConnectedComponent) : Finset V :=
        M.filter (fun x => x ∈ closedNbhdSet G (closedBallSet G k (compSet comp ∩ W)))
      have hmds_part : ∀ comp : Gi.ConnectedComponent,
          mds G (closedBallSet G k (compSet comp ∩ W)) ≤ (Mpart comp).card := by
        intro comp
        have hdom_sub : Dominates G (M : Set V) (closedBallSet G k (compSet comp ∩ W)) :=
          Dominates.mono G hMdom Set.Subset.rfl
            (closedBallSet_mono le_rfl Set.inter_subset_right)
        have hdom_part : Dominates G (Mpart comp : Set V)
            (closedBallSet G k (compSet comp ∩ W)) := by
          have hcoe : (Mpart comp : Set V) =
              (M : Set V) ∩ closedNbhdSet G (closedBallSet G k (compSet comp ∩ W)) := by
            ext x; simp [Mpart]
          rw [hcoe]
          exact fact_dom G hdom_sub
        exact mds_le_card hdom_part
      have hdisj_M : Set.PairwiseDisjoint (Finset.univ : Finset Gi.ConnectedComponent) Mpart := by
        intro c₁ _ c₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact Set.disjoint_left.mp (hdisj_nbhd c₁ c₂ hne)
          (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
      calc
        ∑ comp : Gi.ConnectedComponent, mds G (closedBallSet G k (compSet comp ∩ W))
            ≤ ∑ comp : Gi.ConnectedComponent, (Mpart comp).card :=
          Finset.sum_le_sum fun comp _ => hmds_part comp
        _ = (Finset.univ.biUnion Mpart).card := (Finset.card_biUnion hdisj_M).symm
        _ ≤ M.card := Finset.card_le_card (by
            intro x hx
            obtain ⟨comp, _, hxc⟩ := Finset.mem_biUnion.mp hx
            exact (Finset.mem_filter.mp hxc).1)
        _ = mds G (closedBallSet G k W) := hMcard
    have hSi_ncard : (S ∩ {v : V | col v = i}).ncard = Si.card := by
      rw [← Set.ncard_coe_finset, hSi_coe]
    rw [hSi_ncard, hSi_part, Nat.cast_sum]
    calc
      ∑ comp : Gi.ConnectedComponent, ((S ∩ compSet comp).ncard : ℝ)
          ≤ ∑ comp : Gi.ConnectedComponent,
              α * (mds G (closedBallSet G k (compSet comp ∩ W)) : ℝ) :=
        Finset.sum_le_sum fun comp _ => hcomp_le comp
      _ = α * ∑ comp : Gi.ConnectedComponent,
            (mds G (closedBallSet G k (compSet comp ∩ W)) : ℝ) := by
        rw [Finset.mul_sum]
      _ = α * ((∑ comp : Gi.ConnectedComponent,
            mds G (closedBallSet G k (compSet comp ∩ W)) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
      _ ≤ α * (mds G (closedBallSet G k W) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum_mds) hα
  -- Sum over all `d + 1` color classes.
  change (S.ncard : ℝ) ≤ α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ)
  rw [hpart_col, Nat.cast_sum]
  calc
    ∑ i : Fin (d + 1), ((S ∩ {v : V | col v = i}).ncard : ℝ)
        ≤ ∑ _i : Fin (d + 1), α * (mds G (closedBallSet G k W) : ℝ) :=
      Finset.sum_le_sum fun i _ => hcol_le i
    _ = ((d + 1 : ℕ) : ℝ) * (α * (mds G (closedBallSet G k W) : ℝ)) := by
      simp [Finset.sum_const]
    _ = α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) := by
      push_cast; ring

end ComponentBound

/-! ### 2. Algorithm 1 (`algoB`) and Proposition `prop:local_approx_w_errors` -/

section AlgoB

/-- A finite subset `Y ⊆ Hverts` dominates `Uverts` with respect to an edge list `Hadj`. -/
private def FinDom (Hverts : Finset ℕ) (Hadj : Finset (ℕ × ℕ)) (Uverts Y : Finset ℕ) : Prop :=
  Y ⊆ Hverts ∧ ∀ u ∈ Uverts, u ∈ Y ∨ ∃ v ∈ Y, (v, u) ∈ Hadj

/-- Canonical deterministic minimum dominating set of `Uverts` inside `(Hverts, Hadj)`: depends
strictly on the finite triple `(Hverts, Hadj, Uverts)` so all nodes viewing the same component
compute the exact same `Finset ℕ`. -/
private noncomputable def canonMinDomSet (Hverts : Finset ℕ) (Hadj : Finset (ℕ × ℕ))
    (Uverts : Finset ℕ) : Finset ℕ :=
  let _ := Classical.dec
  if h : ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y then
    let m := sInf {n : ℕ | ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y ∧ Y.card = n}
    Classical.choose (show ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y ∧ Y.card = m by
      obtain ⟨Y₀, hY₀⟩ := h
      exact Nat.sInf_mem (show {n : ℕ | ∃ Y : Finset ℕ,
        FinDom Hverts Hadj Uverts Y ∧ Y.card = n}.Nonempty from ⟨Y₀.card, Y₀, hY₀, rfl⟩))
  else ∅

private theorem canonMinDomSet_spec {Hverts : Finset ℕ} {Hadj : Finset (ℕ × ℕ)}
    {Uverts : Finset ℕ} (hU : Uverts ⊆ Hverts) :
    FinDom Hverts Hadj Uverts (canonMinDomSet Hverts Hadj Uverts) ∧
      ∀ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y →
        (canonMinDomSet Hverts Hadj Uverts).card ≤ Y.card := by
  classical
  have hex : ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y :=
    ⟨Hverts, Finset.Subset.rfl, fun u hu => Or.inl (hU hu)⟩
  unfold canonMinDomSet
  simp only [hex, ↓reduceDIte]
  set m := sInf {n : ℕ | ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y ∧ Y.card = n}
  have hspec := Classical.choose_spec
    (show ∃ Y : Finset ℕ, FinDom Hverts Hadj Uverts Y ∧ Y.card = m by
      obtain ⟨Y₀, hY₀⟩ := hex
      exact Nat.sInf_mem (show {n : ℕ | ∃ Y : Finset ℕ,
        FinDom Hverts Hadj Uverts Y ∧ Y.card = n}.Nonempty from ⟨Y₀.card, Y₀, hY₀, rfl⟩))
  refine ⟨hspec.1, fun Y hY => ?_⟩
  rw [hspec.2]
  exact Nat.sInf_le ⟨Y, hY, rfl⟩

/-- Extract the `X`-membership bit for vertex ID `i` from a `LabeledBall (Bool × Bool)`. -/
private def ballHasX (b : LabeledBall (Bool × Bool)) (i : ℕ) : Bool :=
  decide ((i, (true, false)) ∈ b.labels ∨ (i, (true, true)) ∈ b.labels)

/-- Extract the `S`-membership bit for vertex ID `i` from a `LabeledBall (Bool × Bool)`. -/
private def ballHasS (b : LabeledBall (Bool × Bool)) (i : ℕ) : Bool :=
  decide ((i, (false, true)) ∈ b.labels ∨ (i, (true, true)) ∈ b.labels)

/-- Local post-processing function for Step 4 of Algorithm 1 (`algoB`) after `δ + 1` rounds of
labeled ball gathering: reconstructs `M_u ⊆ N^δ[u]` (vertices within 2 steps of `X ∩ N^δ[u]`),
the connected component `Hverts` of `b.center` in `G[M_u]`, the uncovered subset `Uverts` of
`Hverts`, and decides whether `b.center ∈ S ∪ canonMinDomSet Hverts Hadj Uverts`. -/
private noncomputable def algoBStep4 (δ : ℕ) (b : LabeledBall (Bool × Bool)) : Bool :=
  let _ := Classical.dec
  if ballHasS b b.center = true then true
  else
    let Bδ : Finset ℕ :=
      (insert b.center b.verts).filter (fun i => i ∈ closedBall b.toGraph δ b.center)
    let M : Finset ℕ := Bδ.filter (fun i =>
      ballHasX b i = true ∨
      (∃ x ∈ Bδ, ballHasX b x = true ∧ b.toGraph.Adj x i) ∨
      (∃ x ∈ Bδ, ∃ y ∈ Bδ, ballHasX b x = true ∧ b.toGraph.Adj x y ∧ b.toGraph.Adj y i))
    if hcM : b.center ∈ M then
      let Hverts : Finset ℕ := M.filter (fun i =>
        ∃ hi : i ∈ M, (b.toGraph.induce (M : Set ℕ)).Reachable ⟨b.center, hcM⟩ ⟨i, hi⟩)
      let Hadj : Finset (ℕ × ℕ) :=
        (Hverts ×ˢ Hverts).filter (fun p => b.toGraph.Adj p.1 p.2)
      let Uverts : Finset ℕ := Hverts.filter (fun i =>
        ballHasS b i = false ∧ ∀ j ∈ b.verts, b.toGraph.Adj i j → ballHasS b j = false)
      decide (b.center ∈ canonMinDomSet Hverts Hadj Uverts)
    else false

/-- Phase 1 of Algorithm 1: run `A` (frozen after `A.rounds`) in parallel with `ballGatherProtocol`
and emit `(id v, v ∈ X, v ∈ S)`. -/
private noncomputable def algoBPhase1 (A : LocalMDSAlg) (C : GraphClass) (T : ℕ) :
    BroadcastProtocol ℕ (A.State × LabeledBall Unit) (A.Msg × LabeledBall Unit)
      (ℕ × (Bool × Bool)) :=
  let _ := Classical.dec
  (broadcastProd (broadcastFreezeAfter A.protocol A.rounds) ballGatherProtocol).mapOutput
    (fun p =>
      let inX : Bool :=
        decide (¬ C.Contains (p.2.toGraph.induce (closedBall p.2.toGraph T p.2.center)))
      (p.2.center, (inX, p.1 && !inX)))

/-- **Algorithm 1 (`algo:MDS`, `main.tex:341-359`)**: runs `A` (frozen at round `A.rounds`) and
`ballGatherProtocol` in parallel for `T + 1` rounds to compute `X` and `S = A(G) \ X`, then runs
`labeledBallGatherProtocol (Bool × Bool)` for `δ + 1` rounds to compute the componentwise minimum
dominating set `S'` of `U = V(G) \ N[S]` inside `G[N^2[X]]`. Total round complexity: `T + δ + 2`. -/
noncomputable def algoB (A : LocalMDSAlg) (C : GraphClass) (T δ : ℕ) : LocalMDSAlg where
  State := (A.State × LabeledBall Unit) × LabeledBall (Bool × Bool)
  Msg := (A.Msg × LabeledBall Unit) ⊕ LabeledBall (Bool × Bool)
  protocol :=
    (algoBPhase1 A C T).seq (T + 1)
      ((labeledBallGatherProtocol (Bool × Bool)).mapOutput (algoBStep4 δ))
  rounds := T + 1 + (δ + 1)

/-- `algoB` has exact round complexity `T + δ + 2`. -/
theorem algoB_rounds (A : LocalMDSAlg) (C : GraphClass) (T δ : ℕ) :
    (algoB A C T δ).rounds = T + δ + 2 := by
  dsimp [algoB]
  omega

/-- Trivial `R`-round `LOCAL` algorithm that outputs every vertex (`V(G)`). -/
def allVerticesAlg (R : ℕ) : LocalMDSAlg where
  State := Unit
  Msg := Unit
  protocol :=
    { init := fun _ => ()
      send := fun _ _ => ()
      recv := fun _ _ _ => ()
      output := fun _ => true }
  rounds := R

/-- `allVerticesAlg R` outputs `Set.univ` on every finite graph. -/
theorem allVerticesAlg_outputSet (R : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ) :
    (allVerticesAlg R).outputSet G id = Set.univ := by
  classical
  ext v
  simp only [LocalMDSAlg.mem_outputSet_iff, Set.mem_univ, iff_true]
  rfl

/-- Exact behavioral characterization of `algoB` on any finite graph `G` with injective IDs when
`A.rounds ≤ T + 1`, every component of `G[N^2[X]]` has weak diameter `≤ δ`, and
`V(G) \ N[X] ⊆ N[S]`. -/
private theorem algoB_outputSet_spec {V : Type*} [Fintype V]
    (A : LocalMDSAlg) (C : GraphClass) (T δ : ℕ)
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (hAr : A.rounds ≤ T + 1)
    (hdom_out : Set.univ \ closedNbhdSet G (errorSet C T G) ⊆
      closedNbhdSet G (A.outputSet G id \ errorSet C T G))
    (hδ : ∀ c : (G.induce (closedBallSet G 2 (errorSet C T G))).ConnectedComponent,
      HasWeakDiamLe G {v : V | ∃ hv : v ∈ closedBallSet G 2 (errorSet C T G),
        (G.induce (closedBallSet G 2 (errorSet C T G))).connectedComponentMk ⟨v, hv⟩ = c} δ) :
    let S := A.outputSet G id \ errorSet C T G
    let U := Set.univ \ closedNbhdSet G S
    ∃ S' : Set V,
      (algoB A C T δ).outputSet G id = S ∪ S' ∧
      Dominates G S' U ∧
      (∀ Y : Finset V, Dominates G (Y : Set V) U → S'.ncard ≤ Y.card) ∧
      (errorSet C T G = ∅ → S' = ∅) := by
  classical
  set X : Set V := errorSet C T G
  set S : Set V := A.outputSet G id \ X
  set U : Set V := Set.univ \ closedNbhdSet G S
  set N2X : Set V := closedBallSet G 2 X
  -- Step 1: Identify Phase 1 output at every vertex `v`.
  let phase2 : BroadcastProtocol (ℕ × (Bool × Bool)) (LabeledBall (Bool × Bool))
      (LabeledBall (Bool × Bool)) Bool :=
    (labeledBallGatherProtocol (Bool × Bool)).mapOutput (algoBStep4 δ)
  have hphase1 : ∀ v : V, (algoBPhase1 A C T).run G id (T + 1) v =
      (id v, (decide (v ∈ X), decide (v ∈ S))) := by
    intro v
    unfold algoBPhase1
    rw [BroadcastProtocol.mapOutput_run, broadcastProd_run,
      broadcastFreezeAfter_run_ge A.protocol A.rounds G id hAr v]
    have hb_center : (ballGatherProtocol.run G id (T + 1) v).center = id v := by
      rw [ballGatherProtocol_run, labeledBallGather_run_eq_state]
      exact labeledBallGather_center G (fun w => (id w, ())) (T + 1) v
    have hb_iso : G.induce (closedBall G T v) ≃g
        (ballGatherProtocol.run G id (T + 1) v).toGraph.induce
          (closedBall (ballGatherProtocol.run G id (T + 1) v).toGraph T
            (ballGatherProtocol.run G id (T + 1) v).center) := by
      rw [ballGatherProtocol_run]
      exact labeledBallGather_ballIso G hid (fun _ => ()) T v le_rfl
    have hX_iff : ¬ C.Contains ((ballGatherProtocol.run G id (T + 1) v).toGraph.induce
        (closedBall (ballGatherProtocol.run G id (T + 1) v).toGraph T
          (ballGatherProtocol.run G id (T + 1) v).center)) ↔ v ∈ X := by
      rw [mem_errorSet_iff, GraphClass.iso_contains_iff C hb_iso]
    have hX_dec : decide (¬ C.Contains ((ballGatherProtocol.run G id (T + 1) v).toGraph.induce
        (closedBall (ballGatherProtocol.run G id (T + 1) v).toGraph T
          (ballGatherProtocol.run G id (T + 1) v).center))) = decide (v ∈ X) :=
      decide_eq_decide.mpr hX_iff
    have hA_dec : A.protocol.run G id A.rounds v = decide (v ∈ A.outputSet G id) := by
      rw [A.mem_outputSet_iff G id v]
      cases A.protocol.run G id A.rounds v <;> simp
    have hS_dec : (A.protocol.run G id A.rounds v && !decide (v ∈ X)) = decide (v ∈ S) := by
      rw [hA_dec]
      by_cases h1 : v ∈ A.outputSet G id <;> by_cases h2 : v ∈ X <;> simp [S, h1, h2]
    dsimp only
    refine Prod.ext hb_center (Prod.ext ?_ ?_)
    · rw [decide_eq_decide]
      exact hX_iff
    · convert hS_dec using 3
      rw [decide_eq_decide]
      exact hX_iff
  -- Step 2: For every connected component `comp` of `G[N^2[X]]`, define the canonical `Finset ℕ`
  -- minimum dominating set `S'_comp_ids` of `id '' (U ∩ V(comp))` inside `id '' V(comp)`.
  let G2 : SimpleGraph N2X := G.induce N2X
  let compVerts (comp : G2.ConnectedComponent) : Set V :=
    {v : V | ∃ hv : v ∈ N2X, G2.connectedComponentMk ⟨v, hv⟩ = comp}
  let compIds (comp : G2.ConnectedComponent) : Finset ℕ :=
    (Finset.univ.filter (fun v : V => v ∈ compVerts comp)).image id
  let compAdjIds (comp : G2.ConnectedComponent) : Finset (ℕ × ℕ) :=
    ((Finset.univ.filter (fun v : V => v ∈ compVerts comp)) ×ˢ
      (Finset.univ.filter (fun v : V => v ∈ compVerts comp))).filter
      (fun p => G.Adj p.1 p.2) |>.image (fun p => (id p.1, id p.2))
  let compUIds (comp : G2.ConnectedComponent) : Finset ℕ :=
    (Finset.univ.filter (fun v : V => v ∈ compVerts comp ∧ v ∈ U)).image id
  let S'comp (comp : G2.ConnectedComponent) : Finset ℕ :=
    canonMinDomSet (compIds comp) (compAdjIds comp) (compUIds comp)
  let S' : Set V := {v : V | ∃ hv : v ∈ N2X, id v ∈ S'comp (G2.connectedComponentMk ⟨v, hv⟩)}
  -- Step 3: Show that `(algoB A C T δ).outputSet G id = S ∪ S'`.
  have houtput_eq : (algoB A C T δ).outputSet G id = S ∪ S' := by
    let lab : V → Bool × Bool := fun v => (decide (v ∈ X), decide (v ∈ S))
    ext u
    rw [LocalMDSAlg.mem_outputSet_iff]
    unfold algoB
    dsimp only
    rw [BroadcastProtocol.seq_run]
    have hfun : (algoBPhase1 A C T).run G id (T + 1) = fun v => (id v, lab v) := funext hphase1
    rw [hfun]
    rw [BroadcastProtocol.mapOutput_run]
    set b := (labeledBallGatherProtocol (Bool × Bool)).run G (fun v => (id v, lab v)) (δ + 1) u
    have hb_center : b.center = id u := by
      dsimp only [b]
      rw [labeledBallGather_run_eq_state]
      exact labeledBallGather_center G (fun v => (id v, lab v)) (δ + 1) u
    have hhasX : ∀ w ∈ closedBall G (δ + 1) u, ballHasX b (id w) = decide (w ∈ X) := by
      intro w hw
      have hmem : ∀ p : Bool × Bool, (id w, p) ∈ b.labels ↔ p = lab w := by
        intro p
        dsimp only [b]
        rw [labeledBallGather_run_eq_state, labeledBallGather_mem_labels_iff]
        constructor
        · rintro ⟨w', _, hEq⟩
          have : w' = w := hid (congrArg Prod.fst hEq)
          subst this
          exact (congrArg Prod.snd hEq).symm
        · rintro rfl
          exact ⟨w, hw, rfl⟩
      dsimp only [ballHasX]
      rw [decide_eq_decide, hmem, hmem]
      by_cases hwX : w ∈ X <;> by_cases hwS : w ∈ S <;> simp [lab, hwX, hwS]
    have hhasS : ∀ w ∈ closedBall G (δ + 1) u, ballHasS b (id w) = decide (w ∈ S) := by
      intro w hw
      have hmem : ∀ p : Bool × Bool, (id w, p) ∈ b.labels ↔ p = lab w := by
        intro p
        dsimp only [b]
        rw [labeledBallGather_run_eq_state, labeledBallGather_mem_labels_iff]
        constructor
        · rintro ⟨w', _, hEq⟩
          have : w' = w := hid (congrArg Prod.fst hEq)
          subst this
          exact (congrArg Prod.snd hEq).symm
        · rintro rfl
          exact ⟨w, hw, rfl⟩
      dsimp only [ballHasS]
      rw [decide_eq_decide, hmem, hmem]
      by_cases hwX : w ∈ X <;> by_cases hwS : w ∈ S <;> simp [lab, hwX, hwS]
    -- Unfold `algoBStep4 δ b`.
    unfold algoBStep4
    have hcenterS : ballHasS b b.center = decide (u ∈ S) :=
      hb_center ▸ hhasS u (self_mem_closedBall G (δ + 1) u)
    rw [hcenterS]
    by_cases huS : u ∈ S
    · simp [huS]
    · simp only [huS, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_union, false_or]
      let Bδ : Finset ℕ :=
        (insert b.center b.verts).filter (fun i => i ∈ closedBall b.toGraph δ b.center)
      let M : Finset ℕ := Bδ.filter (fun i =>
        ballHasX b i = true ∨
        (∃ x ∈ Bδ, ballHasX b x = true ∧ b.toGraph.Adj x i) ∨
        (∃ x ∈ Bδ, ∃ y ∈ Bδ, ballHasX b x = true ∧ b.toGraph.Adj x y ∧ b.toGraph.Adj y i))
      have hBδ_mem : ∀ i : ℕ, i ∈ Bδ ↔ ∃ w ∈ closedBall G δ u, id w = i := by
        intro i
        dsimp only [Bδ]
        rw [Finset.mem_filter]
        have hball := labeledBallGather_closedBall_eq G hid lab δ u (r := δ) (Nat.le_succ δ)
        rw [Set.ext_iff] at hball
        constructor
        · intro ⟨_, hi⟩
          exact (hball i).mp hi
        · rintro ⟨w, hw, rfl⟩
          refine ⟨?_, (hball (id w)).mpr ⟨w, hw, rfl⟩⟩
          apply Finset.mem_insert_of_mem
          dsimp only [b]
          rw [labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
          exact ⟨w, closedBall_mono (Nat.le_succ δ) u hw, rfl⟩
      -- Every element of `M` is `id w` for some `w ∈ closedBall G δ u ∩ N2X`.
      have hM_sub : ∀ i ∈ M, ∃ w ∈ closedBall G δ u, w ∈ N2X ∧ id w = i := by
        intro i hiM
        have hiB : i ∈ Bδ := (Finset.mem_filter.mp hiM).1
        obtain ⟨w, hwδ, rfl⟩ := (hBδ_mem i).mp hiB
        refine ⟨w, hwδ, ?_, rfl⟩
        rcases (Finset.mem_filter.mp hiM).2 with h0 | ⟨x, hxB, hxX, hxw⟩ |
            ⟨x, hxB, y, hyB, hxX, hxy, hyw⟩
        · rw [hhasX w (closedBall_mono (Nat.le_succ δ) u hwδ), decide_eq_true_eq] at h0
          exact subset_closedBallSet G 2 X h0
        · obtain ⟨x', hx'δ, rfl⟩ := (hBδ_mem x).mp hxB
          rw [hhasX x' (closedBall_mono (Nat.le_succ δ) u hx'δ), decide_eq_true_eq] at hxX
          have hadj : G.Adj x' w :=
            ((labeledBallGather_toGraph_adj_iff G hid lab δ u x' w).mp hxw).1
          refine mem_closedBallSet_iff.mpr ⟨x', hxX, ?_⟩
          rw [edist_eq_one_iff_adj.mpr hadj]
          exact by decide
        · obtain ⟨x', hx'δ, rfl⟩ := (hBδ_mem x).mp hxB
          obtain ⟨y', hy'δ, rfl⟩ := (hBδ_mem y).mp hyB
          rw [hhasX x' (closedBall_mono (Nat.le_succ δ) u hx'δ), decide_eq_true_eq] at hxX
          have hadj1 : G.Adj x' y' :=
            ((labeledBallGather_toGraph_adj_iff G hid lab δ u x' y').mp hxy).1
          have hadj2 : G.Adj y' w :=
            ((labeledBallGather_toGraph_adj_iff G hid lab δ u y' w).mp hyw).1
          refine mem_closedBallSet_iff.mpr ⟨x', hxX, ?_⟩
          calc
            G.edist x' w ≤ G.edist x' y' + G.edist y' w := G.edist_triangle
            _ = 1 + 1 := by
              rw [edist_eq_one_iff_adj.mpr hadj1, edist_eq_one_iff_adj.mpr hadj2]
            _ ≤ (2 : ℕ∞) := by decide
      -- Case split on whether `u ∈ N2X`.
      by_cases huN : u ∈ N2X
      · set comp := G2.connectedComponentMk ⟨u, huN⟩
        -- Every vertex in `compVerts comp` lies in `closedBall G δ u` and its ID lies in `M`!
        have hcomp_in_Bδ : ∀ w ∈ compVerts comp, w ∈ closedBall G δ u := by
          intro w hw
          have hdiam := (hasWeakDiamLe_iff G).mp (hδ comp)
          exact mem_closedBall_iff.mpr (hdiam u ⟨huN, rfl⟩ w hw)
        have hcomp_in_M : ∀ w ∈ compVerts comp, id w ∈ M := by
          intro w hw
          have hwδ : w ∈ closedBall G δ u := hcomp_in_Bδ w hw
          have hwB : id w ∈ Bδ := (hBδ_mem (id w)).mpr ⟨w, hwδ, rfl⟩
          refine Finset.mem_filter.mpr ⟨hwB, ?_⟩
          obtain ⟨x, hxX, hxw⟩ := mem_closedBallSet_iff.mp hw.1
          have hne : G.edist x w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hxw
          obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
          have hplen : p.length ≤ 2 := Nat.cast_le.mp (hp.symm ▸ hxw)
          cases p with
          | nil =>
            left
            rw [hhasX w (closedBall_mono (Nat.le_succ δ) u hwδ), decide_eq_true_eq]
            exact hxX
          | @cons _ y _ hxy q =>
            cases q with
            | nil =>
              right; left
              have hxN : x ∈ N2X := subset_closedBallSet G 2 X hxX
              have hx_comp : x ∈ compVerts comp := by
                refine ⟨hxN, ?_⟩
                have hr : G2.Reachable ⟨x, hxN⟩ ⟨w, hw.1⟩ := Adj.reachable hxy
                exact (ConnectedComponent.eq.mpr hr).trans hw.2
              have hxδ : x ∈ closedBall G δ u := hcomp_in_Bδ x hx_comp
              refine ⟨id x, (hBδ_mem _).mpr ⟨x, hxδ, rfl⟩, ?_, ?_⟩
              · rw [hhasX x (closedBall_mono (Nat.le_succ δ) u hxδ), decide_eq_true_eq]
                exact hxX
              · exact (labeledBallGather_toGraph_adj_iff G hid lab δ u x w).mpr
                  ⟨hxy, Or.inl hxδ⟩
            | @cons _ z _ hyz q' =>
              cases q' with
              | nil =>
                right; right
                have hxN : x ∈ N2X := subset_closedBallSet G 2 X hxX
                have hyN : y ∈ N2X := mem_closedBallSet_iff.mpr ⟨x, hxX, by
                  rw [edist_eq_one_iff_adj.mpr hxy]; decide⟩
                have hy_comp : y ∈ compVerts comp := by
                  refine ⟨hyN, ?_⟩
                  have hr : G2.Reachable ⟨y, hyN⟩ ⟨w, hw.1⟩ := Adj.reachable hyz
                  exact (ConnectedComponent.eq.mpr hr).trans hw.2
                have hx_comp : x ∈ compVerts comp := by
                  refine ⟨hxN, ?_⟩
                  have hr : G2.Reachable ⟨x, hxN⟩ ⟨y, hyN⟩ := Adj.reachable hxy
                  exact (ConnectedComponent.eq.mpr hr).trans hy_comp.2
                have hxδ : x ∈ closedBall G δ u := hcomp_in_Bδ x hx_comp
                have hyδ : y ∈ closedBall G δ u := hcomp_in_Bδ y hy_comp
                refine ⟨id x, (hBδ_mem _).mpr ⟨x, hxδ, rfl⟩,
                  id y, (hBδ_mem _).mpr ⟨y, hyδ, rfl⟩, ?_, ?_, ?_⟩
                · rw [hhasX x (closedBall_mono (Nat.le_succ δ) u hxδ), decide_eq_true_eq]
                  exact hxX
                · exact (labeledBallGather_toGraph_adj_iff G hid lab δ u x y).mpr
                    ⟨hxy, Or.inl hxδ⟩
                · exact (labeledBallGather_toGraph_adj_iff G hid lab δ u y w).mpr
                    ⟨hyz, Or.inl hyδ⟩
              | cons _ _ =>
                simp only [Walk.length_cons] at hplen
                omega
        have huM : id u ∈ M := hcomp_in_M u ⟨huN, rfl⟩
        have hcenterM : b.center ∈ M := hb_center ▸ huM
        split_ifs with hM_if
        swap
        · exfalso
          apply hM_if
          convert hcenterM
        -- Now prove `Hverts = compIds comp`, `Hadj = compAdjIds comp`, `Uverts = compUIds comp`!
        let Hverts : Finset ℕ := M.filter (fun i =>
          ∃ hi : i ∈ M, (b.toGraph.induce (M : Set ℕ)).Reachable
            ⟨b.center, hb_center ▸ huM⟩ ⟨i, hi⟩)
        have hHverts_eq : Hverts = compIds comp := by
          ext i
          dsimp only [Hverts, compIds]
          rw [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hiM, _, hreach⟩
            obtain ⟨w, _, hwN, rfl⟩ := hM_sub i hiM
            refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hwN, ?_⟩⟩, rfl⟩
            -- Map the walk in `b.toGraph[M]` back to `G2 = G[N2X]`!
            obtain ⟨p⟩ := hreach
            suffices hpull : ∀ {a₁ a₂ : (M : Set ℕ)} (q : (b.toGraph.induce (M : Set ℕ)).Walk a₁ a₂)
                (v₁ v₂ : V) (hv₁ : v₁ ∈ N2X) (hv₂ : v₂ ∈ N2X),
                id v₁ = a₁.1 → id v₂ = a₂.1 → G2.Reachable ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ by
              have hruw := hpull p u w huN hwN hb_center.symm rfl
              exact (ConnectedComponent.eq.mpr hruw).symm
            intro a₁ a₂ q
            induction q with
            | nil =>
              intro v₁ v₂ hv₁ hv₂ h1 h2
              have : v₁ = v₂ := hid (h1.trans h2.symm)
              subst this
              exact Reachable.refl _
            | @cons x y z hxy q' ih =>
              intro v₁ v₂ hv₁ hv₂ h1 h2
              obtain ⟨vy, _, hvyN, hvy_id⟩ := hM_sub y.1 y.2
              have hadj : G.Adj v₁ vy := by
                have hxy' : b.toGraph.Adj (id v₁) (id vy) := by rwa [h1, hvy_id]
                exact ((labeledBallGather_toGraph_adj_iff G hid lab δ u v₁ vy).mp hxy').1
              exact (Adj.reachable (G := G2) (u := ⟨v₁, hv₁⟩) (v := ⟨vy, hvyN⟩) hadj).trans
                (ih vy v₂ hvyN hv₂ hvy_id h2)
          · rintro ⟨w, hwF, rfl⟩
            have hw_comp : w ∈ compVerts comp := (Finset.mem_filter.mp hwF).2
            have hwM : id w ∈ M := hcomp_in_M w hw_comp
            refine ⟨hwM, hwM, ?_⟩
            have hreachG2 : G2.Reachable ⟨u, huN⟩ ⟨w, hw_comp.1⟩ :=
              ConnectedComponent.exact hw_comp.2.symm
            obtain ⟨p⟩ := hreachG2
            suffices hpush : ∀ {a₁ a₂ : N2X} (q : G2.Walk a₁ a₂)
                (ha₁ : a₁.1 ∈ compVerts comp),
                (b.toGraph.induce (M : Set ℕ)).Reachable
                  ⟨id a₁.1, hcomp_in_M a₁.1 ha₁⟩
                  ⟨id a₂.1, hcomp_in_M a₂.1
                    ⟨a₂.2, (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans ha₁.2⟩⟩ by
              have h1 := hpush p ⟨huN, rfl⟩
              have hcast : (⟨b.center, hb_center ▸ huM⟩ : (M : Set ℕ)) = ⟨id u, huM⟩ :=
                Subtype.ext hb_center
              rw [hcast]
              exact h1
            intro a₁ a₂ q
            induction q with
            | nil => intro _; exact Reachable.refl _
            | @cons x y z hxy q' ih =>
              intro hxC
              have hyC : y.1 ∈ compVerts comp :=
                ⟨y.2, (ConnectedComponent.eq.mpr (Adj.reachable (G := G2) hxy)).symm.trans hxC.2⟩
              have hxδ : x.1 ∈ closedBall G δ u := hcomp_in_Bδ x.1 hxC
              have hxy_b : (b.toGraph.induce (M : Set ℕ)).Adj
                  ⟨id x.1, hcomp_in_M x.1 hxC⟩ ⟨id y.1, hcomp_in_M y.1 hyC⟩ :=
                (labeledBallGather_toGraph_adj_iff G hid lab δ u x.1 y.1).mpr ⟨hxy, Or.inl hxδ⟩
              exact (Adj.reachable hxy_b).trans (ih hyC)
        have hHadj_eq : (Hverts ×ˢ Hverts).filter (fun p => b.toGraph.Adj p.1 p.2) =
            compAdjIds comp := by
          rw [hHverts_eq]
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, compIds, compAdjIds,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩, hadj⟩
            have hadjG : G.Adj v₁ v₂ :=
              ((labeledBallGather_toGraph_adj_iff G hid lab δ u v₁ v₂).mp hadj).1
            exact ⟨(v₁, v₂), ⟨⟨hv₁, hv₂⟩, hadjG⟩, rfl⟩
          · rintro ⟨⟨v₁, v₂⟩, ⟨⟨hv₁, hv₂⟩, hadjG⟩, hEq⟩
            have h1 : id v₁ = i := congrArg Prod.fst hEq
            have h2 : id v₂ = j := congrArg Prod.snd hEq
            subst h1; subst h2
            refine ⟨⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩⟩, ?_⟩
            exact (labeledBallGather_toGraph_adj_iff G hid lab δ u v₁ v₂).mpr
              ⟨hadjG, Or.inl (hcomp_in_Bδ v₁ hv₁)⟩
        have hUverts_eq : Hverts.filter (fun i =>
            ballHasS b i = false ∧ ∀ j ∈ b.verts, b.toGraph.Adj i j → ballHasS b j = false) =
            compUIds comp := by
          rw [hHverts_eq]
          ext i
          simp only [Finset.mem_filter, Finset.mem_image, compIds, compUIds, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨w, hwC, rfl⟩, hwS, hnb⟩
            refine ⟨w, ⟨hwC, ⟨Set.mem_univ _, ?_⟩⟩, rfl⟩
            intro hmem_nbhd
            have hwδ : w ∈ closedBall G δ u := hcomp_in_Bδ w hwC
            rcases mem_closedNbhdSet_iff.mp hmem_nbhd with hw_in_S | ⟨z, hzS, hzw⟩
            · rw [hhasS w (closedBall_mono (Nat.le_succ δ) u hwδ), decide_eq_false_iff_not] at hwS
              exact hwS hw_in_S
            · have hz_ball : z ∈ closedBall G (δ + 1) u := by
                rw [mem_closedBall_iff]
                calc
                  G.edist u z ≤ G.edist u w + G.edist w z := G.edist_triangle
                  _ ≤ (δ : ℕ∞) + 1 :=
                    add_le_add (mem_closedBall_iff.mp hwδ)
                      (by rw [edist_eq_one_iff_adj.mpr hzw.symm])
                  _ = ((δ + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
              have hz_vert : id z ∈ b.verts := by
                dsimp only [b]
                rw [labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
                exact ⟨z, hz_ball, rfl⟩
              have hadj_b : b.toGraph.Adj (id w) (id z) :=
                (labeledBallGather_toGraph_adj_iff G hid lab δ u w z).mpr ⟨hzw.symm, Or.inl hwδ⟩
              have hnot := hnb (id z) hz_vert hadj_b
              rw [hhasS z hz_ball, decide_eq_false_iff_not] at hnot
              exact hnot hzS
          · rintro ⟨w, ⟨hwC, _, hwNotNb⟩, rfl⟩
            have hwδ : w ∈ closedBall G δ u := hcomp_in_Bδ w hwC
            refine ⟨⟨w, hwC, rfl⟩, ?_, ?_⟩
            · rw [hhasS w (closedBall_mono (Nat.le_succ δ) u hwδ), decide_eq_false_iff_not]
              intro hwS
              exact hwNotNb (mem_closedNbhdSet_iff.mpr (Or.inl hwS))
            · intro j hjv hadj_b
              have hjv' : j ∈ ((labeledBallGatherProtocol (Bool × Bool)).state G
                  (fun v => (id v, lab v)) (δ + 1) u).verts := by
                rwa [← labeledBallGather_run_eq_state]
              obtain ⟨z, hz_ball, rfl⟩ := (labeledBallGather_mem_verts_iff G _ (δ + 1) u j).mp hjv'
              have hwz : G.Adj w z :=
                ((labeledBallGather_toGraph_adj_iff G hid lab δ u w z).mp hadj_b).1
              rw [hhasS z hz_ball, decide_eq_false_iff_not]
              intro hzS
              exact hwNotNb (mem_closedNbhdSet_iff.mpr (Or.inr ⟨z, hzS, hwz.symm⟩))
        have hgoal : decide (b.center ∈ canonMinDomSet Hverts
            ((Hverts ×ˢ Hverts).filter (fun p => b.toGraph.Adj p.1 p.2))
            (Hverts.filter (fun i => ballHasS b i = false ∧
              ∀ j ∈ b.verts, b.toGraph.Adj i j → ballHasS b j = false))) = true ↔ u ∈ S' := by
          rw [hb_center, hHadj_eq, hUverts_eq, hHverts_eq, decide_eq_true_eq]
          exact ⟨fun h => ⟨huN, h⟩, fun ⟨_, h⟩ => h⟩
        convert hgoal
      · -- `u ∉ N2X`, so `id u ∉ M` and `u ∉ S'`.
        have huNotM : b.center ∉ M := by
          rw [hb_center]
          intro huM
          obtain ⟨w, _, hwN, hidw⟩ := hM_sub (id u) huM
          exact huN (hid hidw ▸ hwN)
        split_ifs with hM_if
        · exfalso
          apply huNotM
          convert hM_if
        · simp [S', huN]
  -- Step 4: Verify `Dominates G S' U`, global minimality of `S'`, and `X = ∅ → S' = ∅`.
  have hU_sub_NX : U ⊆ closedNbhdSet G X := by
    intro w ⟨_, hwNotS⟩
    by_contra hwNotX
    exact hwNotS (hdom_out ⟨Set.mem_univ w, hwNotX⟩)
  have hU_nbhd_comp : ∀ (w : V) (hwU : w ∈ U) (hwN : w ∈ N2X) (z : V),
      z ∈ closedNbhd G w → z ∈ compVerts (G2.connectedComponentMk ⟨w, hwN⟩) := by
    intro w hwU hwN z hz
    have hwNX : w ∈ closedBallSet G 1 X := closedNbhdSet_eq G X ▸ hU_sub_NX hwU
    have hzN : z ∈ N2X := by
      have : z ∈ closedBallSet G 1 (closedBallSet G 1 X) :=
        mem_closedBallSet_iff.mpr ⟨w, hwNX, mem_closedBall_iff.mp (closedNbhd_eq G w ▸ hz)⟩
      exact closedBallSet_closedBallSet_subset G 1 1 X this
    refine ⟨hzN, ?_⟩
    rcases mem_closedNbhd_iff.mp hz with rfl | hwz
    · rfl
    · exact ConnectedComponent.eq.mpr (Adj.reachable (G := G2) hwz.symm)
  refine ⟨S', houtput_eq, ?_, ?_, ?_⟩
  · -- `Dominates G S' U`
    rw [dominates_iff]
    intro w hwU
    have hwN : w ∈ N2X :=
      closedBallSet_mono (by decide : 1 ≤ 2) Set.Subset.rfl (closedNbhdSet_eq G X ▸ hU_sub_NX hwU)
    set comp := G2.connectedComponentMk ⟨w, hwN⟩
    have hUsub : compUIds comp ⊆ compIds comp := by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hv).2.1⟩, rfl⟩
    have hdom_comp := (canonMinDomSet_spec (Hadj := compAdjIds comp) hUsub).1
    have hw_mem : id w ∈ compUIds comp :=
      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨hwN, rfl⟩, hwU⟩⟩, rfl⟩
    rcases hdom_comp.2 (id w) hw_mem with hwS' | ⟨j, hjS', hjw⟩
    · exact mem_closedNbhdSet_iff.mpr (Or.inl ⟨hwN, hwS'⟩)
    · have hj_id : j ∈ compIds comp := hdom_comp.1 hjS'
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hj_id
      have hvC : v ∈ compVerts comp := (Finset.mem_filter.mp hvF).2
      obtain ⟨⟨v', w'⟩, hvwF, hEq⟩ := Finset.mem_image.mp hjw
      have hv' : v' = v := hid (congrArg Prod.fst hEq)
      have hw' : w' = w := hid (congrArg Prod.snd hEq)
      have hadj : G.Adj v w := hv' ▸ hw' ▸ (Finset.mem_filter.mp hvwF).2
      have hvS' : v ∈ S' := ⟨hvC.1, hvC.2.symm ▸ hjS'⟩
      exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨v, hvS', hadj⟩)
  · -- Global minimality: `∀ Y : Finset V, Dominates G Y U → S'.ncard ≤ Y.card`
    intro Y hYdom
    have : Fintype G2.ConnectedComponent := Fintype.ofFinite _
    let S'f : Finset V := S'.toFinite.toFinset
    have hS'f : (S'f : Set V) = S' := Set.Finite.coe_toFinset _
    have hS'card : S'.ncard = ∑ comp : G2.ConnectedComponent, (S'comp comp).card := by
      rw [← hS'f, Set.ncard_coe_finset]
      let piece (comp : G2.ConnectedComponent) : Finset V :=
        S'f.filter (fun v => v ∈ compVerts comp)
      have hbi : S'f = Finset.univ.biUnion piece := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, piece, Finset.mem_filter]
        constructor
        · intro hv
          have hvS' : v ∈ S' := hS'f ▸ Finset.mem_coe.mpr hv
          exact ⟨G2.connectedComponentMk ⟨v, hvS'.1⟩, hv, ⟨hvS'.1, rfl⟩⟩
        · rintro ⟨_, hv, _⟩
          exact hv
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G2.ConnectedComponent) piece := by
        intro c₁ _ c₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨_, rfl⟩ := (Finset.mem_filter.mp hv1).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv2).2
        exact hne h2
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun comp _ => ?_
      have himg : (piece comp).image id = S'comp comp := by
        ext i
        simp only [Finset.mem_image, piece, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨hvS'f, hvC⟩, rfl⟩
          have hvS' : v ∈ S' := hS'f ▸ Finset.mem_coe.mpr hvS'f
          obtain ⟨hvN, hv_mem⟩ := hvS'
          rwa [hvC.2] at hv_mem
        · intro hi
          have hUsub : compUIds comp ⊆ compIds comp := by
            intro j hj
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩, rfl⟩
          have hi_id : i ∈ compIds comp :=
            (canonMinDomSet_spec (Hadj := compAdjIds comp) hUsub).1.1 hi
          obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hi_id
          have hvC : v ∈ compVerts comp := (Finset.mem_filter.mp hvF).2
          have hvS' : v ∈ S' := ⟨hvC.1, hvC.2.symm ▸ hi⟩
          exact ⟨v, ⟨by rwa [← Finset.mem_coe, hS'f], hvC⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hid]
    -- Partition `Y` by `compVerts comp`: `Y ∩ compVerts comp` dominates `U ∩ compVerts comp`!
    let Ypiece (comp : G2.ConnectedComponent) : Finset V :=
      Y.filter (fun v => v ∈ compVerts comp)
    have hdisjY : Set.PairwiseDisjoint (Finset.univ : Finset G2.ConnectedComponent) Ypiece := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨_, rfl⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hv2).2
      exact hne h2
    have hcomp_le : ∀ comp : G2.ConnectedComponent, (S'comp comp).card ≤ (Ypiece comp).card := by
      intro comp
      have hUsub : compUIds comp ⊆ compIds comp := by
        intro j hj
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩, rfl⟩
      have hY_dom_ids : FinDom (compIds comp) (compAdjIds comp) (compUIds comp)
          ((Ypiece comp).image id) := by
        refine ⟨?_, ?_⟩
        · intro i hi
          obtain ⟨v, hvY, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hvY).2⟩, rfl⟩
        · intro i hiU
          obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hiU
          obtain ⟨hwC, hwU⟩ := (Finset.mem_filter.mp hwF).2
          have hw_dom := ((dominates_iff G).mp hYdom) hwU
          rcases mem_closedNbhdSet_iff.mp hw_dom with hwY | ⟨z, hzY, hzw⟩
          · left
            exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwY, hwC⟩, rfl⟩
          · right
            have hz_comp : z ∈ compVerts comp := by
              have hz' := hU_nbhd_comp w hwU hwC.1 z (mem_closedNbhd_iff.mpr (Or.inr hzw.symm))
              rwa [hwC.2] at hz'
            refine ⟨id z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzY, hz_comp⟩, rfl⟩, ?_⟩
            exact Finset.mem_image.mpr
              ⟨(z, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_comp⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC⟩⟩, hzw⟩, rfl⟩
      calc
        (S'comp comp).card ≤ ((Ypiece comp).image id).card :=
          (canonMinDomSet_spec hUsub).2 _ hY_dom_ids
        _ = (Ypiece comp).card := Finset.card_image_of_injective _ hid
    rw [hS'card]
    calc
      ∑ comp : G2.ConnectedComponent, (S'comp comp).card
          ≤ ∑ comp : G2.ConnectedComponent, (Ypiece comp).card :=
        Finset.sum_le_sum fun comp _ => hcomp_le comp
      _ = (Finset.univ.biUnion Ypiece).card := (Finset.card_biUnion hdisjY).symm
      _ ≤ Y.card := Finset.card_le_card (by
          intro v hv
          obtain ⟨comp, _, hvc⟩ := Finset.mem_biUnion.mp hv
          exact (Finset.mem_filter.mp hvc).1)
  · -- `X = ∅ → S' = ∅`
    intro hXemp
    ext v
    simp only [Set.mem_empty_iff_false, iff_false, S', Set.mem_ofPred_eq, not_exists]
    intro hvN
    obtain ⟨x, hxX, _⟩ := mem_closedBallSet_iff.mp hvN
    rw [hXemp] at hxX
    exact (Set.notMem_empty x hxX).elim

/-- **Proposition `prop:local_approx_w_errors`** (`main.tex:332-337`): given a `k`-uniform
`α`-approximation `A` (`k ≥ 1`, `α ≥ 0`) on a hereditary class `C` and a graph class `D` with a
`d`-dimensional control function `f`, if every connected component of `G[N^2[X]]` (where `X` is the
`T`-error set for `T = f (2k + 2) + max (k + 1) A.rounds`) has weak diameter at most `δ` in `G`,
then there exists a `LOCAL` algorithm `B` of round complexity `T + δ + 2` that is a `k`-uniform
`(α (d + 1) + 1)`-approximation on `D`, and a `k`-uniform `α (d + 1)`-approximation whenever `D` is
`T`-locally-`C`. -/
theorem prop_local_approx_w_errors
    (A : LocalMDSAlg) {C D : GraphClass} {k d δ : ℕ} {α : ℝ} {f : ℕ → ℕ}
    (hC : IsHereditary C) (hk : 1 ≤ k) (hα : 0 ≤ α)
    (hA : IsUniformApprox A C k α)
    (hf : IsControlFunction D d f)
    (hδ : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), D.mem n G →
      let T := f (2 * k + 2) + max (k + 1) A.rounds
      let X := errorSet C T G
      ∀ c : (G.induce (closedBallSet G 2 X)).ConnectedComponent,
        HasWeakDiamLe G {v : Fin n | ∃ hv : v ∈ closedBallSet G 2 X,
          (G.induce (closedBallSet G 2 X)).connectedComponentMk ⟨v, hv⟩ = c} δ) :
    ∃ B : LocalMDSAlg,
      B.rounds = f (2 * k + 2) + max (k + 1) A.rounds + δ + 2 ∧
      IsUniformApprox B D k (α * (d + 1 : ℝ) + 1) ∧
      (IsLocallyIn D C (f (2 * k + 2) + max (k + 1) A.rounds) →
        IsUniformApprox B D k (α * (d + 1 : ℝ))) := by
  classical
  set T : ℕ := f (2 * k + 2) + max (k + 1) A.rounds
  by_cases hcase : A.rounds + 1 ≤ T ∨ ∀ {n : ℕ} (G : SimpleGraph (Fin n)), C.mem n G → n = 0
  · -- Standard case: Algorithm 1 (`algoB A C T δ`) works directly!
    refine ⟨algoB A C T δ, algoB_rounds A C T δ, ?_, ?_⟩
    · rw [isUniformApprox_iff]
      intro n G hG id hid
      have hdom_out : Set.univ \ closedNbhdSet G (errorSet C T G) ⊆
          closedNbhdSet G (A.outputSet G id \ errorSet C T G) := by
        intro w ⟨_, hwNotX⟩
        rcases hcase with hArT | hCempty
        · have hw_not_err : w ∉ errorSet C T G :=
            fun h => hwNotX (mem_closedNbhdSet_iff.mpr (Or.inl h))
          let Bw : Set (Fin n) := closedBall G T w
          let Gw : SimpleGraph Bw := G.induce Bw
          have hGw_C : C.Contains Gw := by rwa [mem_errorSet_iff, not_not] at hw_not_err
          obtain ⟨hdom_w, _⟩ := hA.eval hGw_C (hid.comp Subtype.val_injective)
          have hw_dom := ((dominates_iff Gw).mp hdom_w)
            (Set.mem_univ ⟨w, self_mem_closedBall G T w⟩)
          rcases mem_closedNbhdSet_iff.mp hw_dom with hwA | ⟨z, hzA, hzw⟩
          · have hwG : w ∈ A.outputSet G id :=
              (A.mem_outputSet_induce_iff G id (closedBall_mono (by omega) w)).mpr hwA
            exact mem_closedNbhdSet_iff.mpr (Or.inl ⟨hwG, hw_not_err⟩)
          · have hzb : closedBall G A.rounds z.1 ⊆ Bw := by
              intro y hy
              rw [mem_closedBall_iff] at hy ⊢
              calc
                G.edist w y ≤ G.edist w z.1 + G.edist z.1 y := G.edist_triangle
                _ ≤ 1 + (A.rounds : ℕ∞) :=
                  add_le_add (by rw [edist_eq_one_iff_adj.mpr (show G.Adj w z.1 from hzw.symm)]) hy
                _ = ((A.rounds + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
                _ ≤ (T : ℕ∞) := Nat.cast_le.mpr hArT
            have hzG : z.1 ∈ A.outputSet G id :=
              (A.mem_outputSet_induce_iff G id hzb).mpr hzA
            have hz_not_err : z.1 ∉ errorSet C T G := fun hzX =>
              hwNotX (mem_closedNbhdSet_iff.mpr (Or.inr ⟨z.1, hzX, hzw⟩))
            exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨z.1, ⟨hzG, hz_not_err⟩, hzw⟩)
        · -- Every graph in `C` is empty, so `w ∈ errorSet C T G`, contradicting `hwNotX`.
          exfalso
          apply hwNotX
          apply mem_closedNbhdSet_iff.mpr
          left
          rw [mem_errorSet_iff]
          intro hcon
          obtain ⟨m, e, hm⟩ := (C.contains_iff _).mp hcon
          have hm0 : m = 0 := hCempty _ hm
          subst hm0
          exact Fin.elim0 (e ⟨w, self_mem_closedBall G T w⟩)
      have hAr_le : A.rounds ≤ T + 1 := by omega
      obtain ⟨S', hB_eq, hS'dom, hS'min, _⟩ :=
        algoB_outputSet_spec A C T δ G hid hAr_le hdom_out (hδ G hG)
      set S := A.outputSet G id \ errorSet C T G
      set U := Set.univ \ closedNbhdSet G S
      constructor
      · rw [hB_eq, dominates_iff]
        intro v _
        rw [closedNbhdSet_eq]
        by_cases hv : v ∈ closedNbhdSet G S
        · exact closedBallSet_mono le_rfl Set.subset_union_left (closedNbhdSet_eq G S ▸ hv)
        · exact closedBallSet_mono le_rfl Set.subset_union_right
            (closedNbhdSet_eq G S' ▸ ((dominates_iff G).mp hS'dom) ⟨Set.mem_univ v, hv⟩)
      · intro W
        have hcol := (isControlFunction_iff.mp hf) G hG (2 * k + 2) (by omega)
        have hS_bound : ((S ∩ W).ncard : ℝ) ≤ α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) :=
          card_outputSet_diff_error_le A hα hA G hid hcol le_rfl W
        -- Bound `|S' ∩ W| ≤ mds G (closedNbhdSet G W) ≤ mds G (closedBallSet G k W)`.
        have hS'_bound : (S' ∩ W).ncard ≤ mds G (closedBallSet G k W) := by
          obtain ⟨Dw, hDw_dom, hDw_card⟩ := exists_dominates_card_eq_mds G (closedNbhdSet G W)
          let S'f : Finset (Fin n) := S'.toFinite.toFinset
          have hS'f : (S'f : Set (Fin n)) = S' := Set.Finite.coe_toFinset _
          let S'diff : Finset (Fin n) := S'f.filter (fun v => v ∉ W)
          let S'inter : Finset (Fin n) := S'f.filter (fun v => v ∈ W)
          have hdom_rep : Dominates G ((S'diff ∪ Dw : Finset (Fin n)) : Set (Fin n)) U := by
            rw [dominates_iff]
            intro u huU
            have huS' := ((dominates_iff G).mp hS'dom) huU
            rcases mem_closedNbhdSet_iff.mp huS' with hu_in | ⟨v, hvS', hvu⟩
            · by_cases huW : u ∈ W
              · rw [closedNbhdSet_eq]
                exact closedBallSet_mono le_rfl (by simp)
                  (closedNbhdSet_eq G (Dw : Set (Fin n)) ▸
                    ((dominates_iff G).mp hDw_dom) (mem_closedNbhdSet_iff.mpr (Or.inl huW)))
              · refine mem_closedNbhdSet_iff.mpr (Or.inl (Finset.mem_coe.mpr
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, huW⟩))))
                rwa [← Finset.mem_coe, hS'f]
            · by_cases hvW : v ∈ W
              · have huNW : u ∈ closedNbhdSet G W :=
                  mem_closedNbhdSet_iff.mpr (Or.inr ⟨v, hvW, hvu⟩)
                rw [closedNbhdSet_eq]
                exact closedBallSet_mono le_rfl (by simp)
                  (closedNbhdSet_eq G (Dw : Set (Fin n)) ▸ ((dominates_iff G).mp hDw_dom) huNW)
              · refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨v, ?_, hvu⟩)
                exact Finset.mem_coe.mpr (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨by rwa [← Finset.mem_coe, hS'f], hvW⟩))
          have hmin := hS'min (S'diff ∪ Dw) hdom_rep
          have hS'f_eq : S'f.card = S'inter.card + S'diff.card := by
            rw [← Finset.card_filter_add_card_filter_not (s := S'f) (p := fun v => v ∈ W)]
          have hS'_nc : S'.ncard = S'f.card := by rw [← Set.ncard_coe_finset, hS'f]
          have hS'inter_nc : (S' ∩ W).ncard = S'inter.card := by
            have hcoe : (S'inter : Set (Fin n)) = S' ∩ W := by ext v; simp [S'inter, S'f]
            rw [← Set.ncard_coe_finset, hcoe]
          have hunion_le : (S'diff ∪ Dw).card ≤ S'diff.card + Dw.card := Finset.card_union_le _ _
          have hle_nbhd : (S' ∩ W).ncard ≤ mds G (closedNbhdSet G W) := by
            rw [hS'inter_nc]
            rw [hS'_nc, hS'f_eq] at hmin
            omega
          exact le_trans hle_nbhd (mds_mono G (by
            rw [closedNbhdSet_eq]
            exact closedBallSet_mono hk Set.Subset.rfl))
        have hunion_nc : ((S ∪ S') ∩ W).ncard ≤ (S ∩ W).ncard + (S' ∩ W).ncard := by
          rw [Set.union_inter_distrib_right]
          exact Set.ncard_union_le _ _
        rw [hB_eq]
        calc
          (((S ∪ S') ∩ W).ncard : ℝ)
              ≤ ((S ∩ W).ncard : ℝ) + ((S' ∩ W).ncard : ℝ) := by exact_mod_cast hunion_nc
          _ ≤ α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) +
                (mds G (closedBallSet G k W) : ℝ) :=
            add_le_add hS_bound (Nat.cast_le.mpr hS'_bound)
          _ = (α * (d + 1 : ℝ) + 1) * (mds G (closedBallSet G k W) : ℝ) := by ring
    · -- Furthermore: if `IsLocallyIn D C T`, then `X = ∅` and `S' = ∅`.
      intro hloc
      rw [isUniformApprox_iff]
      intro n G hG id hid
      have hXemp : errorSet C T G = ∅ := (isLocallyIn_iff_errorSet_empty.mp hloc) G hG
      have hdom_out : Set.univ \ closedNbhdSet G (errorSet C T G) ⊆
          closedNbhdSet G (A.outputSet G id \ errorSet C T G) := by
        intro w ⟨_, hwNotX⟩
        rcases hcase with hArT | hCempty
        · have hw_not_err : w ∉ errorSet C T G := by rw [hXemp]; exact Set.notMem_empty w
          let Bw : Set (Fin n) := closedBall G T w
          let Gw : SimpleGraph Bw := G.induce Bw
          have hGw_C : C.Contains Gw := by rwa [mem_errorSet_iff, not_not] at hw_not_err
          obtain ⟨hdom_w, _⟩ := hA.eval hGw_C (hid.comp Subtype.val_injective)
          have hw_dom := ((dominates_iff Gw).mp hdom_w)
            (Set.mem_univ ⟨w, self_mem_closedBall G T w⟩)
          rcases mem_closedNbhdSet_iff.mp hw_dom with hwA | ⟨z, hzA, hzw⟩
          · have hwG : w ∈ A.outputSet G id :=
              (A.mem_outputSet_induce_iff G id (closedBall_mono (by omega) w)).mpr hwA
            exact mem_closedNbhdSet_iff.mpr (Or.inl ⟨hwG, hw_not_err⟩)
          · have hzb : closedBall G A.rounds z.1 ⊆ Bw := by
              intro y hy
              rw [mem_closedBall_iff] at hy ⊢
              calc
                G.edist w y ≤ G.edist w z.1 + G.edist z.1 y := G.edist_triangle
                _ ≤ 1 + (A.rounds : ℕ∞) :=
                  add_le_add (by rw [edist_eq_one_iff_adj.mpr (show G.Adj w z.1 from hzw.symm)]) hy
                _ = ((A.rounds + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
                _ ≤ (T : ℕ∞) := Nat.cast_le.mpr hArT
            have hzG : z.1 ∈ A.outputSet G id :=
              (A.mem_outputSet_induce_iff G id hzb).mpr hzA
            have hz_not_err : z.1 ∉ errorSet C T G := by rw [hXemp]; exact Set.notMem_empty z.1
            exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨z.1, ⟨hzG, hz_not_err⟩, hzw⟩)
        · exfalso
          have hw_not_err : w ∉ errorSet C T G := by rw [hXemp]; exact Set.notMem_empty w
          rw [mem_errorSet_iff, not_not] at hw_not_err
          obtain ⟨m, e, hm⟩ := (C.contains_iff _).mp hw_not_err
          have hm0 : m = 0 := hCempty _ hm
          subst hm0
          exact Fin.elim0 (e ⟨w, self_mem_closedBall G T w⟩)
      obtain ⟨S', hB_eq, hS'dom, _, hS'emp⟩ :=
        algoB_outputSet_spec A C T δ G hid (by omega) hdom_out (hδ G hG)
      have hS'0 : S' = ∅ := hS'emp hXemp
      rw [hS'0, Set.union_empty] at hB_eq
      constructor
      · rw [hB_eq, dominates_iff]
        intro v _
        by_cases hv : v ∈ closedNbhdSet G (A.outputSet G id \ errorSet C T G)
        · exact hv
        · have hv' := ((dominates_iff G).mp hS'dom) ⟨Set.mem_univ v, hv⟩
          rw [hS'0, closedNbhdSet_eq] at hv'
          obtain ⟨x, hx, _⟩ := mem_closedBallSet_iff.mp hv'
          exact absurd hx (Set.notMem_empty x)
      · intro W
        rw [hB_eq]
        have hcol := (isControlFunction_iff.mp hf) G hG (2 * k + 2) (by omega)
        exact card_outputSet_diff_error_le A hα hA G hid hcol le_rfl W
  · -- Degenerate zero-control case: `f (2k + 2) = 0`, `k + 1 ≤ A.rounds`, and `C` contains a
    -- nonempty graph (hence `K_1 ∈ C` by hereditariness, forcing `1 ≤ α`, and every `G ∈ D` has
    -- `|N[v]| ≤ d + 1` everywhere, so `allVerticesAlg (T + δ + 2)` is a `k`-uniform
    -- `α(d+1)`-approx!).
    push Not at hcase
    obtain ⟨hT_lt, n₀, G₀, hG₀, hn₀⟩ := hcase
    have hf0 : f (2 * k + 2) = 0 := by omega
    -- Since `C` is hereditary and contains a nonempty graph `G₀`, `C` contains `K_1`, so `1 ≤ α`.
    have hα_ge_one : 1 ≤ α := by
      let v₀ : Fin n₀ := ⟨0, Nat.pos_of_ne_zero hn₀⟩
      have hK1 : C.Contains (G₀.induce ({v₀} : Set (Fin n₀))) :=
        hC.induce ((C.contains_fin_iff G₀).mpr hG₀) {v₀}
      obtain ⟨hdom1, hunif1⟩ := hA.eval hK1 (fun _ _ h => Subsingleton.elim _ _)
      have hne1 : (A.outputSet (G₀.induce ({v₀} : Set (Fin n₀))) (fun _ => 0)).Nonempty := by
        have hv := ((dominates_iff _).mp hdom1) (Set.mem_univ ⟨v₀, Set.mem_singleton v₀⟩)
        rcases mem_closedNbhdSet_iff.mp hv with h1 | ⟨x, hx, _⟩
        · exact ⟨_, h1⟩
        · exact ⟨x, hx⟩
      have hcard1 : 1 ≤ (A.outputSet (G₀.induce ({v₀} : Set (Fin n₀))) (fun _ => 0)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr hne1
      have hmds1 : mds (G₀.induce ({v₀} : Set (Fin n₀)))
          (closedBallSet (G₀.induce ({v₀} : Set (Fin n₀))) k Set.univ) ≤ 1 := by
        have hdom_u := dominates_univ_left (G₀.induce ({v₀} : Set (Fin n₀)))
          (closedBallSet (G₀.induce ({v₀} : Set (Fin n₀))) k Set.univ)
        have h1 : mds (G₀.induce ({v₀} : Set (Fin n₀)))
            (closedBallSet (G₀.induce ({v₀} : Set (Fin n₀))) k Set.univ) ≤
            (Finset.univ : Finset ({v₀} : Set (Fin n₀))).card :=
          mds_le_card (by rw [Finset.coe_univ]; exact hdom_u)
        simpa using h1
      have hb1 := hunif1 Set.univ
      rw [Set.inter_univ] at hb1
      have hcard1_r : (1 : ℝ) ≤
        (A.outputSet (G₀.induce ({v₀} : Set (Fin n₀))) (fun _ => 0)).ncard :=
        by exact_mod_cast hcard1
      have hmds1_r : (mds (G₀.induce ({v₀} : Set (Fin n₀)))
          (closedBallSet (G₀.induce ({v₀} : Set (Fin n₀))) k Set.univ) : ℝ) ≤ 1 := by
        exact_mod_cast hmds1
      calc
        (1 : ℝ) ≤ (A.outputSet (G₀.induce ({v₀} : Set (Fin n₀))) (fun _ => 0)).ncard := hcard1_r
        _ ≤ α * (mds (G₀.induce ({v₀} : Set (Fin n₀)))
            (closedBallSet (G₀.induce ({v₀} : Set (Fin n₀))) k Set.univ) : ℝ) := hb1
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hmds1_r hα
        _ = α := mul_one α
    have hall_unif : IsUniformApprox (allVerticesAlg (T + δ + 2)) D k (α * (d + 1 : ℝ)) := by
      rw [isUniformApprox_iff]
      intro n G hG id _
      rw [allVerticesAlg_outputSet]
      refine ⟨dominates_univ_left G Set.univ, fun W => ?_⟩
      -- Every closed 1-neighborhood in `G` has cardinality `≤ d + 1` since `G^{2k+2}` is properly
      -- `(d + 1)`-colored (`f (2k + 2) = 0`) and `2k + 2 ≥ 2`!
      have hcol := (isControlFunction_iff.mp hf) G hG (2 * k + 2) (by omega)
      rw [hf0] at hcol
      obtain ⟨col, hcol_bound⟩ := (isColorableBounded_iff).mp hcol
      have hnbhd_card : ∀ v : Fin n, (Finset.univ.filter (fun u => u ∈ closedNbhd G v)).card ≤
        d + 1 := by
        intro v
        let nbv : Finset (Fin n) := Finset.univ.filter (fun u => u ∈ closedNbhd G v)
        have hinj : Set.InjOn col (nbv : Set (Fin n)) := by
          intro a ha b hb hcol_eq
          have ha' : a ∈ closedBall G 1 v := closedNbhd_eq G v ▸ (Finset.mem_filter.mp ha).2
          have hb' : b ∈ closedBall G 1 v := closedNbhd_eq G v ▸ (Finset.mem_filter.mp hb).2
          by_contra hab
          have hab_dist : G.edist a b ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
            calc
              G.edist a b ≤ G.edist a v + G.edist v b := G.edist_triangle
              _ ≤ 1 + 1 := add_le_add (G.edist_comm ▸ mem_closedBall_iff.mp ha')
                (mem_closedBall_iff.mp hb')
              _ ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
                have : 1 + 1 ≤ 2 * k + 2 := by omega
                exact_mod_cast this
          have hreach : ((graphPower G (2 * k + 2)).induce {x | col x = col a}).Reachable
              ⟨a, rfl⟩ ⟨b, hcol_eq.symm⟩ := Adj.reachable (graphPower_adj.mpr ⟨hab, hab_dist⟩)
          have h0 := hcol_bound (col a) ⟨a, rfl⟩ ⟨b, hcol_eq.symm⟩ hreach
          rw [Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at h0
          exact hab h0
        calc
          (Finset.univ.filter (fun u => u ∈ closedNbhd G v)).card
              = ((Finset.univ.filter (fun u => u ∈ closedNbhd G v)).image col).card :=
            (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin (d + 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = d + 1 := Fintype.card_fin (d + 1)
      obtain ⟨M, hMdom, hMcard⟩ := exists_dominates_card_eq_mds G W
      let Wf : Finset (Fin n) := W.toFinite.toFinset
      have hWf : (Wf : Set (Fin n)) = W := Set.Finite.coe_toFinset _
      have hW_sub : Wf ⊆ M.biUnion (fun m => Finset.univ.filter (fun u => u ∈ closedNbhd G m)) := by
        intro u hu
        have huW : u ∈ W := hWf ▸ Finset.mem_coe.mpr hu
        obtain ⟨m, hmM, hmu⟩ := mem_closedBallSet_iff.mp
          (closedNbhdSet_eq G (M : Set (Fin n)) ▸ ((dominates_iff G).mp hMdom) huW)
        exact Finset.mem_biUnion.mpr ⟨m, hmM, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, closedNbhd_eq G m ▸ mem_closedBall_iff.mpr hmu⟩⟩
      have hW_card : W.ncard ≤ (d + 1) * mds G W := by
        rw [← hMcard, ← hWf, Set.ncard_coe_finset]
        calc
          Wf.card ≤ (M.biUnion (fun m => Finset.univ.filter (fun u => u ∈ closedNbhd G m))).card :=
            Finset.card_le_card hW_sub
          _ ≤ ∑ m ∈ M, (Finset.univ.filter (fun u => u ∈ closedNbhd G m)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ M, (d + 1) := Finset.sum_le_sum fun m _ => hnbhd_card m
          _ = M.card * (d + 1) := by simp
          _ = (d + 1) * M.card := mul_comm _ _
      rw [Set.univ_inter]
      have hmds_le : mds G W ≤ mds G (closedBallSet G k W) :=
        mds_mono G (subset_closedBallSet G k W)
      calc
        (W.ncard : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (mds G W : ℝ) := by exact_mod_cast hW_card
        _ ≤ (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmds_le) (by positivity)
        _ ≤ α * (d + 1 : ℝ) * (mds G (closedBallSet G k W) : ℝ) := by
          have : (d + 1 : ℝ) ≤ α * (d + 1 : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    refine ⟨allVerticesAlg (T + δ + 2), rfl, hall_unif.mono_alpha (by linarith), fun _ => hall_unif⟩

end AlgoB

/-! ### 3. Proposition `prop:local_approx`: Sharp Repair and Counterexample at `f(2k+2) = 0` -/

section PropLocalApprox

/-- **Proposition `prop:local_approx` (sharp repaired form, `main.tex:325-327`)**:
let `A` be a `k`-uniform `α`-approximation (`α ≥ 0`) on a hereditary class `C`, and let `D` have a
`d`-dimensional control function `f`. If `D` is `T`-locally-`C` with
`T = max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1)`, then `A` itself is a `k`-uniform
(hence global) `α (d + 1)`-approximation on `D`. -/
theorem prop_local_approx
    (A : LocalMDSAlg) {C D : GraphClass} {k d : ℕ} {α : ℝ} {f : ℕ → ℕ}
    (hα : 0 ≤ α) (hA : IsUniformApprox A C k α)
    (hf : IsControlFunction D d f)
    (hloc : IsLocallyIn D C (max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1))) :
    IsUniformApprox A D k (α * (d + 1 : ℝ)) := by
  classical
  set T : ℕ := max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1)
  rw [isUniformApprox_iff]
  intro n G hG id hid
  have hXemp : errorSet C T G = ∅ := (isLocallyIn_iff_errorSet_empty.mp hloc) G hG
  constructor
  · rw [dominates_iff]
    intro w _
    have hw_not_err : w ∉ errorSet C T G := by rw [hXemp]; exact Set.notMem_empty w
    let Bw : Set (Fin n) := closedBall G T w
    let Gw : SimpleGraph Bw := G.induce Bw
    have hGw_C : C.Contains Gw := by rwa [mem_errorSet_iff, not_not] at hw_not_err
    obtain ⟨hdom_w, _⟩ := hA.eval hGw_C (hid.comp Subtype.val_injective)
    have hw_dom := ((dominates_iff Gw).mp hdom_w) (Set.mem_univ ⟨w, self_mem_closedBall G T w⟩)
    rcases mem_closedNbhdSet_iff.mp hw_dom with hwA | ⟨z, hzA, hzw⟩
    · have hwG : w ∈ A.outputSet G id :=
        (A.mem_outputSet_induce_iff G id (closedBall_mono (by omega) w)).mpr hwA
      exact mem_closedNbhdSet_iff.mpr (Or.inl hwG)
    · have hzb : closedBall G A.rounds z.1 ⊆ Bw := by
        intro y hy
        rw [mem_closedBall_iff] at hy ⊢
        calc
          G.edist w y ≤ G.edist w z.1 + G.edist z.1 y := G.edist_triangle
          _ ≤ 1 + (A.rounds : ℕ∞) :=
            add_le_add (by rw [edist_eq_one_iff_adj.mpr (show G.Adj w z.1 from hzw.symm)]) hy
          _ = ((A.rounds + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
          _ ≤ (T : ℕ∞) := Nat.cast_le.mpr (le_max_right _ _)
      have hzG : z.1 ∈ A.outputSet G id := (A.mem_outputSet_induce_iff G id hzb).mpr hzA
      exact mem_closedNbhdSet_iff.mpr (Or.inr ⟨z.1, hzG, hzw⟩)
  · intro W
    have hcol := (isControlFunction_iff.mp hf) G hG (2 * k + 2) (by omega)
    have hbound := card_outputSet_diff_error_le A hα hA G hid hcol (T := T) (le_max_left _ _) W
    rwa [hXemp, Set.sdiff_empty] at hbound

/-- **Proposition `prop:local_approx` (literal radius `f (2k + 2) + r` when `f (2k + 2) ≥ 1` and
`k + 1 ≤ r`)**: under the exact locality radius `f (2 * k + 2) + A.rounds` stated in
`main.tex:326`, the conclusion holds whenever `1 ≤ f (2 * k + 2)` and `k + 1 ≤ A.rounds`. -/
theorem prop_local_approx_literal_of_pos
    (A : LocalMDSAlg) {C D : GraphClass} {k d : ℕ} {α : ℝ} {f : ℕ → ℕ}
    (hα : 0 ≤ α) (hA : IsUniformApprox A C k α)
    (hf : IsControlFunction D d f)
    (hfpos : 1 ≤ f (2 * k + 2)) (hrk : k + 1 ≤ A.rounds)
    (hloc : IsLocallyIn D C (f (2 * k + 2) + A.rounds)) :
    IsApprox A D (α * (d + 1 : ℝ)) := by
  have heq : max (f (2 * k + 2) + max (k + 1) A.rounds) (A.rounds + 1) =
      f (2 * k + 2) + A.rounds := by omega
  exact (prop_local_approx A hα hA hf (heq.symm ▸ hloc)).isApprox

end PropLocalApprox

end Papers.arxiv_2507_04960
