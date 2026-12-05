module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.Cactus
import Papers.arxiv_2509_05157.DKLWedge
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Dinits–Karzanov–Lomonosov Cactus Existence and Non-Vacuity of `theorem_cactus`

This module completes the unconditional proof of the **Dinits–Karzanov–Lomonosov (1976) existence
theorem** (`exists_cactusRepresentation`) under standard Lean axioms, building on `DKLWedge.lean`:

* **Case C** (every non-trivial minimum cut crosses some minimum cut, `|V| ≥ 4`): submodularity
  and posimodularity (`Cslib.WeightedCut.cutWeight_union_add_cutWeight_inter_le`,
  `cutWeight_sdiff_add_cutWeight_sdiff_le`) force `W` itself to be a connected 2-regular weighted
  cycle of uniform edge weight `h = minCut W / 2`, represented directly by its unit-weight cycle.
* **Three-case strong induction** (`exists_cactusRepresentation`): combines Case A (star / 3-cycle),
  Case B (wedge sum from `DKLWedge.lean`), and Case C to construct a cactus representation `(R, φ)`
  on at most `2 * |V|` nodes for every finite multigraph `(V, W)` with `|V| ≥ 2`.
* **Unconditional non-vacuity** (`staticCactusSolver_nonempty`, `theorem_cactus_nonempty_witness`):
  proves `Nonempty (StaticCactusSolver (fun _ => 1))` and the joint non-vacuity of all type-family
  hypotheses of `theorem_cactus`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

/-! ### Case C: Every non-trivial minimum cut crosses some minimum cut (`|V| ≥ 4`) -/

section CaseC

/-- Two cuts `A, B` **cross** if all four regions `A ∩ B`, `A \ B`, `B \ A`, and `(A ∪ B)ᶜ` are
nonempty. -/
private def Crosses {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (Finset.univ \ (A ∪ B)).Nonempty

private theorem inter_union_sdiff_eq {V : Type*} [DecidableEq V] (A B : Finset V) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private theorem disjoint_inter_sdiff {V : Type*} [DecidableEq V] (A B : Finset V) :
    Disjoint (A ∩ B) (A \ B) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

private theorem crossing_four_cycle_weights {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {A B : Finset V}
    (hA : IsMinCut W A) (hB : IsMinCut W B) (hcr : Crosses A B) :
    IsMinCut W (A ∩ B) ∧ IsMinCut W (A \ B) ∧ IsMinCut W (B \ A) ∧
    IsMinCut W (Finset.univ \ (A ∪ B)) ∧
    2 * crossWeight W (A ∩ B) (A \ B) = minCut W ∧
    2 * crossWeight W (A ∩ B) (B \ A) = minCut W ∧
    crossWeight W (A ∩ B) (Finset.univ \ (A ∪ B)) = 0 ∧
    crossWeight W (A \ B) (B \ A) = 0 := by
  obtain ⟨hAB_ne, hAmB_ne, hBmA_ne, hU_ne⟩ := hcr
  have hA_cw := (isMinCut_iff.mp hA).2
  have hB_cw := (isMinCut_iff.mp hB).2
  have hnt_of : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → IsNonTrivialCut X :=
    fun X h1 h2 => ⟨h1, fun hu => by simp [hu] at h2⟩
  have hAB_nt : IsNonTrivialCut (A ∩ B) := hnt_of _ hAB_ne
    (hU_ne.mono fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B (Finset.mem_inter.mp h).1)⟩)
  have hAuB_nt : IsNonTrivialCut (A ∪ B) :=
    hnt_of _ (hAB_ne.mono Finset.inter_subset_union) hU_ne
  have hAmB_nt : IsNonTrivialCut (A \ B) := hnt_of _ hAmB_ne
    (hAB_ne.mono fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hx).2⟩)
  have hBmA_nt : IsNonTrivialCut (B \ A) := hnt_of _ hBmA_ne
    (hAB_ne.mono fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hx).1⟩)
  have hsub := cutWeight_union_add_cutWeight_inter_le W A B
  have hpos := cutWeight_sdiff_add_cutWeight_sdiff_le hW A B
  have hge1 := minCut_le_cutWeight W hAuB_nt
  have hge2 := minCut_le_cutWeight W hAB_nt
  have hge3 := minCut_le_cutWeight W hAmB_nt
  have hge4 := minCut_le_cutWeight W hBmA_nt
  have hcw_AuB : cutWeight W (A ∪ B) = minCut W := by omega
  have hcw_AB : cutWeight W (A ∩ B) = minCut W := by omega
  have hcw_AmB : cutWeight W (A \ B) = minCut W := by omega
  have hcw_BmA : cutWeight W (B \ A) = minCut W := by omega
  have hcw_U : cutWeight W (Finset.univ \ (A ∪ B)) = minCut W :=
    (cutWeight_compl hW (A ∪ B)).trans hcw_AuB
  have hA_part : (A ∩ B) ∪ (A \ B) = A := inter_union_sdiff_eq A B
  have hA_disj : Disjoint (A ∩ B) (A \ B) := disjoint_inter_sdiff A B
  have hB_part : (A ∩ B) ∪ (B \ A) = B := by
    rw [Finset.inter_comm]; exact inter_union_sdiff_eq B A
  have hB_disj : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.inter_comm]; exact disjoint_inter_sdiff B A
  have h1 := cutWeight_disjoint_union hW hA_disj
  rw [hA_part, hA_cw, hcw_AB, hcw_AmB] at h1
  have h2 := cutWeight_disjoint_union hW hB_disj
  rw [hB_part, hB_cw, hcw_AB, hcw_BmA] at h2
  have hAB_compl : Finset.univ \ (A ∩ B) = (A \ B) ∪ ((B \ A) ∪ (Finset.univ \ (A ∪ B))) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
    tauto
  have hd1 : Disjoint (A \ B) ((B \ A) ∪ (Finset.univ \ (A ∪ B))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hx1 hx2
    tauto
  have hd2 : Disjoint (B \ A) (Finset.univ \ (A ∪ B)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hx1 hx2
    tauto
  have hcw_AB_split : cutWeight W (A ∩ B) =
      crossWeight W (A ∩ B) (A \ B) + crossWeight W (A ∩ B) (B \ A) +
      crossWeight W (A ∩ B) (Finset.univ \ (A ∪ B)) := by
    rw [cutWeight_eq_crossWeight, hAB_compl, crossWeight_union_right _ _ _ _ hd1,
      crossWeight_union_right _ _ _ _ hd2, add_assoc]
  have hAmB_compl : Finset.univ \ (A \ B) = (A ∩ B) ∪ ((B \ A) ∪ (Finset.univ \ (A ∪ B))) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_union]
    tauto
  have hd3 : Disjoint (A ∩ B) ((B \ A) ∪ (Finset.univ \ (A ∪ B))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hx1 hx2
    tauto
  have hcw_AmB_split : cutWeight W (A \ B) =
      crossWeight W (A \ B) (A ∩ B) + crossWeight W (A \ B) (B \ A) +
      crossWeight W (A \ B) (Finset.univ \ (A ∪ B)) := by
    rw [cutWeight_eq_crossWeight, hAmB_compl, crossWeight_union_right _ _ _ _ hd3,
      crossWeight_union_right _ _ _ _ hd2, add_assoc]
  have hU_part : (A \ B) ∪ (Finset.univ \ (A ∪ B)) = Finset.univ \ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hd4 : Disjoint (A \ B) (Finset.univ \ (A ∪ B)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hx1 hx2
    tauto
  have h3 := cutWeight_disjoint_union hW hd4
  rw [hU_part, cutWeight_compl hW B, hB_cw, hcw_AmB, hcw_U] at h3
  rw [crossWeight_comm hW (A \ B) (A ∩ B)] at hcw_AmB_split
  exact ⟨isMinCut_iff.mpr ⟨hAB_nt, hcw_AB⟩, isMinCut_iff.mpr ⟨hAmB_nt, hcw_AmB⟩,
    isMinCut_iff.mpr ⟨hBmA_nt, hcw_BmA⟩, isMinCut_iff.mpr ⟨isNonTrivialCut_compl hAuB_nt, hcw_U⟩,
    by omega, by omega, by omega, by omega⟩

private theorem exists_cycle_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) {h : ℕ} (hh : 1 ≤ h) (hmc : minCut W = 2 * h)
    (hcross_all : ∀ S : Finset V, IsNonTrivialMinCut W S →
      ∃ B : Finset V, IsMinCut W B ∧ Crosses S B)
    (u : V) (hu_deg : rowDeg W u = 2 * h) :
    ∀ k : ℕ, ∀ X : Finset V, X.card = k → X.Nonempty → u ∉ X → IsMinCut W X →
      crossWeight W {u} X = h → ∃ x ∈ X, W u x = h ∧ rowDeg W x = 2 * h := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X hcard hXne huX hXmin hcw_uX
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨x, Finset.mem_singleton_self x, ?_, ?_⟩
      · simpa [crossWeight_singleton] using hcw_uX
      · have h1 := (isMinCut_iff.mp hXmin).2
        rw [cutWeight_singleton hW, hmc] at h1
        exact h1
    · have hk2 : 2 ≤ X.card := by
        have := Finset.card_pos.mpr hXne; omega
      have hXc2 : 2 ≤ (Finset.univ \ X).card := by
        have hrem : ∃ w ∈ Finset.univ \ X, w ≠ u := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ \ X ⊆ {u} := fun w hw => Finset.mem_singleton.mpr (hall w hw)
          have hle1 : ({u} : Finset V).card ≤ (Finset.univ \ X).card := by
            rw [Finset.card_singleton]
            exact Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩⟩
          have heq : Finset.univ \ X = {u} := Finset.eq_of_subset_of_card_le hsub hle1
          have hrow : rowDeg W u = crossWeight W {u} X := by
            rw [rowDeg, crossWeight_singleton_left]
            have huniv : (Finset.univ : Finset V) = X ∪ {u} := by
              ext z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
              by_cases hz : z ∈ X
              · exact Or.inl hz
              · exact Or.inr (Finset.mem_singleton.mp (heq ▸ Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ z, hz⟩))
            rw [huniv, Finset.sum_union (Finset.disjoint_singleton_right.mpr huX),
              Finset.sum_singleton, hW.2 u, add_zero]
          omega
        obtain ⟨w, hw, hwu⟩ := hrem
        calc 2 = ({u, w} : Finset V).card := (Finset.card_pair hwu.symm).symm
          _ ≤ (Finset.univ \ X).card := Finset.card_le_card fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huX⟩
            · rw [Finset.mem_singleton.mp hz']; exact hw
      have hX_ntm : IsNonTrivialMinCut W X := isNonTrivialMinCut_iff.mpr
        ⟨isNonTrivialVertexCut_iff.mpr ⟨hk2, hXc2⟩, (isMinCut_iff.mp hXmin).2⟩
      obtain ⟨C, hCmin, hcr⟩ := hcross_all X hX_ntm
      obtain ⟨hXC_min, hXmC_min, _, _, _, _, hzero1, hzero2⟩ :=
        crossing_four_cycle_weights hW hXmin hCmin hcr
      have hX_disj : Disjoint (X ∩ C) (X \ C) := disjoint_inter_sdiff X C
      have hX_card_split : X.card = (X ∩ C).card + (X \ C).card := by
        rw [← Finset.card_union_of_disjoint hX_disj, inter_union_sdiff_eq]
      have hcw_split : crossWeight W {u} X =
          crossWeight W {u} (X ∩ C) + crossWeight W {u} (X \ C) := by
        rw [← crossWeight_union_right _ _ _ _ hX_disj, inter_union_sdiff_eq]
      have hcw_le_of_mem : ∀ {P Q : Finset V}, u ∈ P → crossWeight W {u} Q ≤ crossWeight W P Q := by
        intro P Q huP
        have hdisj : Disjoint ({u} : Finset V) (P.erase u) :=
          Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
        rw [← Finset.insert_erase huP, Finset.insert_eq, crossWeight_union_left _ _ _ _ hdisj]
        omega
      by_cases huC : u ∈ C
      · have hu_in : u ∈ C \ X := Finset.mem_sdiff.mpr ⟨huC, huX⟩
        have hz : crossWeight W {u} (X \ C) = 0 := by
          have hle := hcw_le_of_mem (Q := X \ C) hu_in
          rw [crossWeight_comm hW (C \ X) (X \ C), hzero2] at hle
          omega
        have hlt : (X ∩ C).card < k := by
          have := Finset.card_pos.mpr hcr.2.1; omega
        obtain ⟨x, hx, hWux, hdegx⟩ := ih (X ∩ C).card hlt (X ∩ C) rfl hcr.1
          (fun h => huX (Finset.mem_inter.mp h).1) hXC_min (by omega)
        exact ⟨x, (Finset.mem_inter.mp hx).1, hWux, hdegx⟩
      · have hu_in : u ∈ Finset.univ \ (X ∪ C) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact huX h1
            · exact huC h2⟩
        have hz : crossWeight W {u} (X ∩ C) = 0 := by
          have hle := hcw_le_of_mem (Q := X ∩ C) hu_in
          rw [crossWeight_comm hW (Finset.univ \ (X ∪ C)) (X ∩ C), hzero1] at hle
          omega
        have hlt : (X \ C).card < k := by
          have := Finset.card_pos.mpr hcr.1; omega
        obtain ⟨x, hx, hWux, hdegx⟩ := ih (X \ C).card hlt (X \ C) rfl hcr.2.1
          (fun h => huX (Finset.mem_sdiff.mp h).1) hXmC_min (by omega)
        exact ⟨x, (Finset.mem_sdiff.mp hx).1, hWux, hdegx⟩

/-- Any finite connected 2-regular unit-weight multigraph is a DKL cactus (a single simple cycle).
-/
private theorem isDKLCactus_of_connected_two_regular {V : Type*} [Fintype V]
    {R : V → V → ℕ} (hR : IsMultigraph R) (h01 : ∀ u v, R u v = 0 ∨ R u v = 1)
    (hconn : (underlyingGraph R hR).Connected)
    (hdeg2 : ∀ u : V, (Finset.univ.filter fun v => R u v = 1).card = 2) :
    IsDKLCactus R := by
  classical
  let G := underlyingGraph R hR
  have hG_adj : ∀ u v : V, G.Adj u v ↔ R u v = 1 := fun u v => by
    rw [underlyingGraph_adj_iff hR]; rcases h01 u v with h | h <;> simp [h]
  have hG_deg : ∀ u : V, G.degree u = 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hdeg2 u]
    congr 1; ext v
    simp [SimpleGraph.mem_neighborFinset, hG_adj]
  refine ⟨hR, fun u v => by rcases h01 u v with h | h <;> omega, hconn,
    fun u v h => by rcases h01 u v with h' | h' <;> omega, ?_⟩
  intro u v huv1
  have huv : G.Adj u v := (hG_adj u v).mpr huv1
  have hne_uv : u ≠ v := G.ne_of_adj huv
  have hreach_del : (G.deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hnot
    let G' := G.deleteEdges {s(u, v)}
    let C : Finset V := Finset.univ.filter fun x => G'.Reachable u x
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvC : v ∉ C := fun hm => hnot (Finset.mem_filter.mp hm).2
    have hsum_even : Even (∑ x ∈ C, G'.degree x) := by
      let H : SimpleGraph C := G'.induce (C : Set V)
      have hdeg_eq : ∀ x : C, H.degree x = G'.degree x.1 := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          exact hy
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          have hyC : y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            (Finset.mem_filter.mp x.2).2.trans hy.reachable⟩
          exact ⟨⟨y, hyC⟩, (SimpleGraph.mem_neighborFinset H x ⟨y, hyC⟩).mpr hy, rfl⟩
      have hsum_H : ∑ x : C, H.degree x = 2 * H.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges H
      have hsum_eq : ∑ x ∈ C, G'.degree x = ∑ x : C, H.degree x := by
        rw [← Finset.sum_attach C (fun x => G'.degree x)]
        exact Finset.sum_congr rfl fun x _ => (hdeg_eq x).symm
      rw [hsum_eq, hsum_H]
      exact even_two_mul _
    have hdeg_u : G'.degree u = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnb : G'.neighborFinset u = G.neighborFinset u \ {v} := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_sdiff, Finset.mem_singleton, Sym2.eq_iff]
        refine and_congr_right fun hadj => ?_
        constructor
        · intro h hy; subst hy; exact h (Or.inl ⟨trivial, rfl⟩)
        · rintro h (⟨_, rfl⟩ | ⟨h1, _⟩)
          · exact h rfl
          · exact hne_uv h1
      rw [hnb, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset G u v).mpr huv)),
        SimpleGraph.card_neighborFinset_eq_degree, hG_deg u, Finset.card_singleton]
    have hdeg_other : ∀ x ∈ C.erase u, G'.degree x = 2 := by
      intro x hx
      have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
      have hxv : x ≠ v := fun h => hvC (h ▸ (Finset.mem_erase.mp hx).2)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hG_deg x,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y
      simp only [SimpleGraph.mem_neighborFinset, G', SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
      rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hxu rfl
      · exact hxv rfl
    rw [← Finset.add_sum_erase C _ huC, hdeg_u,
      Finset.sum_congr rfl hdeg_other, Finset.sum_const, smul_eq_mul] at hsum_even
    rcases hsum_even with ⟨m, hm⟩
    omega
  obtain ⟨w₀, p₀, hp₀, hmem₀⟩ :=
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨huv, hreach_del⟩
  have hcyc_all : ∀ {w : V} (p : G.Walk w w), p.IsCycle → {e | e ∈ p.edges} = G.edgeSet := by
    intro w p hp
    have hclosed_v : ∀ z ∈ p.support, ∀ y : V, G.Adj z y → s(z, y) ∈ p.edges := by
      intro z hz y hadj
      let p' := p.rotate z hz
      have hp' : p'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hz).mpr hp
      have hlen3 : 3 ≤ p'.length := hp'.three_le_length
      cases hp'_eq : p' with
      | nil => rw [hp'_eq] at hlen3; simp at hlen3
      | @cons _ y₁ _ h1 q =>
        rw [hp'_eq] at hlen3 hp'
        have hlast : ∀ {a b : V} (r : G.Walk a b), 1 ≤ r.length →
            ∃ t : V, G.Adj t b ∧ s(t, b) ∈ r.edges := by
          intro a b r hr
          induction r with
          | nil => simp at hr
          | cons ha t ih =>
            cases t with
            | nil => exact ⟨_, ha, List.mem_cons_self⟩
            | cons _ _ =>
              obtain ⟨x, hx, hxe⟩ := ih (by simp)
              exact ⟨x, hx, List.mem_cons_of_mem _ hxe⟩
        have hq_len : 1 ≤ q.length := by simp at hlen3; omega
        obtain ⟨y₂, hy₂_adj, hy₂_edge⟩ := hlast q hq_len
        have hy₁_ne_y₂ : y₁ ≠ y₂ := by
          intro heq
          subst heq
          have hnd := hp'.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (by simpa [Sym2.eq_swap] using hy₂_edge)
        have hnb_eq : G.neighborFinset z = {y₁, y₂} := by
          have hsub : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset z := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact (SimpleGraph.mem_neighborFinset G z a).mpr h1
            · rw [Finset.mem_singleton.mp ha']
              exact (SimpleGraph.mem_neighborFinset G z y₂).mpr hy₂_adj.symm
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [SimpleGraph.card_neighborFinset_eq_degree, hG_deg z,
              Finset.card_pair hy₁_ne_y₂])).symm
        have hy_mem : y ∈ ({y₁, y₂} : Finset V) :=
          hnb_eq ▸ (SimpleGraph.mem_neighborFinset G z y).mpr hadj
        have hperm := SimpleGraph.Walk.rotate_edges p z hz
        rw [← hperm.mem_iff]
        change s(z, y) ∈ p'.edges
        rw [hp'_eq]
        rcases Finset.mem_insert.mp hy_mem with rfl | hy'
        · exact List.mem_cons_self
        · rw [Finset.mem_singleton.mp hy', Sym2.eq_swap]
          exact List.mem_cons_of_mem _ hy₂_edge
    have hall_v : ∀ x : V, x ∈ p.support := by
      intro x
      obtain ⟨q⟩ := hconn w x
      have hwalk : ∀ {a b : V} (r : G.Walk a b), a ∈ p.support → b ∈ p.support := by
        intro a b r
        induction r with
        | nil => exact id
        | @cons a' c b' hac _ ih =>
          intro ha
          exact ih (SimpleGraph.Walk.snd_mem_support_of_mem_edges p (hclosed_v a' ha c hac))
      exact hwalk q (SimpleGraph.Walk.start_mem_support p)
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => p.adj_of_mem_edges h, fun hadj => hclosed_v a (hall_v a) b hadj⟩
  exact ⟨G.edgeSet, ⟨w₀, p₀, hp₀, hmem₀, (hcyc_all p₀ hp₀).symm⟩,
    fun E' ⟨w', p', hp', _, hE'⟩ => hE'.trans (hcyc_all p' hp')⟩

/-- Case C (`|V| ≥ 4`, every non-trivial min-cut crosses some min-cut): `W` is a connected
2-regular weighted cycle of uniform weight `h = minCut W / 2`, represented by its unit cycle. -/
private theorem exists_cactus_all_crossing {V : Type} [Fintype V] [DecidableEq V]
    {W : V → V → ℕ} (hW : IsMultigraph W) (hV : 4 ≤ Fintype.card V) (hpos : 0 < minCut W)
    (hex : ∃ S : Finset V, IsNonTrivialMinCut W S)
    (hcross_all : ∀ S : Finset V, IsNonTrivialMinCut W S →
      ∃ B : Finset V, IsMinCut W B ∧ Crosses S B) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V - 3 := by
  classical
  let ntmCuts : Finset (Finset V) := Finset.univ.filter fun S => IsNonTrivialMinCut W S
  have hntm_ne : ntmCuts.Nonempty := by
    obtain ⟨S₀, hS₀⟩ := hex; exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  obtain ⟨S, hS_in, hS_mincard⟩ := Finset.exists_min_image ntmCuts Finset.card hntm_ne
  have hS_ntm : IsNonTrivialMinCut W S := (Finset.mem_filter.mp hS_in).2
  have hS_min : IsMinCut W S := hS_ntm.isMinCut
  obtain ⟨hS_c1, hS_c2⟩ := isNonTrivialVertexCut_iff.mp (isNonTrivialMinCut_iff.mp hS_ntm).1
  obtain ⟨B, hB_min, hcr⟩ := hcross_all S hS_ntm
  obtain ⟨hSB_min, hSmB_min, _, _, h2w_ab, _, _, _⟩ :=
    crossing_four_cycle_weights hW hS_min hB_min hcr
  have hSB_card1 : (S ∩ B).card = 1 := by
    have hpos1 : 1 ≤ (S ∩ B).card := Finset.card_pos.mpr hcr.1
    by_contra hne1
    have hge2 : 2 ≤ (S ∩ B).card := by omega
    have hcompl2 : 2 ≤ (Finset.univ \ (S ∩ B)).card := hS_c2.trans
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl Finset.inter_subset_left))
    have hntm : IsNonTrivialMinCut W (S ∩ B) :=
      isNonTrivialMinCut_iff.mpr ⟨isNonTrivialVertexCut_iff.mpr ⟨hge2, hcompl2⟩,
        (isMinCut_iff.mp hSB_min).2⟩
    have hle := hS_mincard (S ∩ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntm⟩)
    have hlt : (S ∩ B).card < S.card := by
      have hsplit : S.card = (S ∩ B).card + (S \ B).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_inter_sdiff S B), inter_union_sdiff_eq]
      have := Finset.card_pos.mpr hcr.2.1; omega
    omega
  have hSmB_card1 : (S \ B).card = 1 := by
    have hpos1 : 1 ≤ (S \ B).card := Finset.card_pos.mpr hcr.2.1
    by_contra hne1
    have hge2 : 2 ≤ (S \ B).card := by omega
    have hcompl2 : 2 ≤ (Finset.univ \ (S \ B)).card := hS_c2.trans
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl Finset.sdiff_subset))
    have hntm : IsNonTrivialMinCut W (S \ B) :=
      isNonTrivialMinCut_iff.mpr ⟨isNonTrivialVertexCut_iff.mpr ⟨hge2, hcompl2⟩,
        (isMinCut_iff.mp hSmB_min).2⟩
    have hle := hS_mincard (S \ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hntm⟩)
    have hlt : (S \ B).card < S.card := by
      have hsplit : S.card = (S ∩ B).card + (S \ B).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_inter_sdiff S B), inter_union_sdiff_eq]
      have := Finset.card_pos.mpr hcr.1; omega
    omega
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hSB_card1
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hSmB_card1
  let h : ℕ := W a b
  have hmc_eq : minCut W = 2 * h := by
    rw [← h2w_ab, ha_eq, hb_eq, crossWeight_singleton]
  have hh : 1 ≤ h := by omega
  have ha_deg : rowDeg W a = 2 * h := by
    have h1 := (isMinCut_iff.mp hSB_min).2
    rw [ha_eq, cutWeight_singleton hW, hmc_eq] at h1; exact h1
  have hb_deg : rowDeg W b = 2 * h := by
    have h1 := (isMinCut_iff.mp hSmB_min).2
    rw [hb_eq, cutWeight_singleton hW, hmc_eq] at h1; exact h1
  have hdeg_step : ∀ u v : V, W u v = h → rowDeg W u = 2 * h → rowDeg W v = 2 * h →
      ∃ w : V, w ≠ v ∧ W u w = h ∧ rowDeg W w = 2 * h ∧ ∀ z : V, z ≠ v → z ≠ w → W u z = 0 := by
    intro u v huv hu_d hv_d
    have huv_ne : u ≠ v := by intro heq; subst heq; rw [hW.2] at huv; omega
    have hpair_cw : cutWeight W {u, v} = minCut W := by
      have h1 := cutWeight_disjoint_union hW (Finset.disjoint_singleton.mpr huv_ne)
      rw [Finset.singleton_union, cutWeight_singleton hW, cutWeight_singleton hW,
        crossWeight_singleton, huv, hu_d, hv_d] at h1
      omega
    have hpair_ntm : IsNonTrivialMinCut W {u, v} := by
      refine isNonTrivialMinCut_iff.mpr ⟨isNonTrivialVertexCut_iff.mpr ⟨?_, ?_⟩, hpair_cw⟩
      · rw [Finset.card_pair huv_ne]
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huv_ne]
        omega
    obtain ⟨B', hB'_min, hcr'⟩ := hcross_all {u, v} hpair_ntm
    have hex_sep : ∃ B₁ : Finset V, IsMinCut W B₁ ∧ Crosses {u, v} B₁ ∧ u ∈ B₁ ∧ v ∉ B₁ := by
      have hu_or_v : (u ∈ B' ∧ v ∉ B') ∨ (v ∈ B' ∧ u ∉ B') := by
        obtain ⟨x, hx⟩ := hcr'.1; obtain ⟨y, hy⟩ := hcr'.2.1
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl
        · exact absurd hx.2 hy.2
        · exact Or.inl ⟨hx.2, hy.2⟩
        · exact Or.inr ⟨hx.2, hy.2⟩
        · exact absurd hx.2 hy.2
      rcases hu_or_v with ⟨huB, hvB⟩ | ⟨hvB, huB⟩
      · exact ⟨B', hB'_min, hcr', huB, hvB⟩
      · refine ⟨Finset.univ \ B',
          isMinCut_iff.mpr ⟨isNonTrivialCut_compl (isMinCut_iff.mp hB'_min).1,
            (cutWeight_compl hW B').trans (isMinCut_iff.mp hB'_min).2⟩,
          ⟨?_, ?_, ?_, ?_⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩,
          fun hm => (Finset.mem_sdiff.mp hm).2 hvB⟩
        · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huB⟩⟩⟩
        · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v),
            fun hm => (Finset.mem_sdiff.mp hm).2 hvB⟩⟩
        · obtain ⟨z, hz⟩ := hcr'.2.2.2
          exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hm =>
            (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ hm)⟩, fun hm =>
            (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hm)⟩⟩
        · obtain ⟨z, hz⟩ := hcr'.2.2.1
          exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact (Finset.mem_sdiff.mp hz).2 h1
            · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp hz).1⟩⟩
    obtain ⟨B₁, hB₁_min, hcr₁, huB₁, hvB₁⟩ := hex_sep
    obtain ⟨_, _, hX'_min, _, _, h2w_uX, _, _⟩ :=
      crossing_four_cycle_weights hW hpair_ntm.isMinCut hB₁_min hcr₁
    have hinter_eq : ({u, v} : Finset V) ∩ B₁ = {u} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hB⟩ => hz.elim id fun h => absurd (h ▸ hB) hvB₁,
        fun h => ⟨Or.inl h, h ▸ huB₁⟩⟩
    rw [hinter_eq, hmc_eq] at h2w_uX
    have hu_not_X' : u ∉ B₁ \ {u, v} := fun hm =>
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self u {v})
    obtain ⟨w, hwX', hWuw, hw_d⟩ := exists_cycle_neighbor hW hh hmc_eq hcross_all u hu_d
      (B₁ \ {u, v}).card (B₁ \ {u, v}) rfl hcr₁.2.2.1 hu_not_X' hX'_min (by omega)
    have hwv : w ≠ v := fun heq => (Finset.mem_sdiff.mp hwX').2 (heq ▸ by simp)
    refine ⟨w, hwv, hWuw, hw_d, fun z hzv hzw => ?_⟩
    have hsum_le : W u v + W u w + W u z ≤ rowDeg W u := by
      rw [rowDeg]
      have h3 : ({v, w, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x => W u x) h3
      rw [Finset.sum_insert (by simp [hwv.symm, hzv.symm]),
        Finset.sum_insert (by simp [hzw.symm]), Finset.sum_singleton] at hle
      omega
    omega
  let H : SimpleGraph V := {
    Adj := fun u v => W u v = h ∧ rowDeg W u = 2 * h ∧ rowDeg W v = 2 * h
    symm := ⟨fun u v ⟨h1, h2, h3⟩ => ⟨by rw [hW.1 v u]; exact h1, h3, h2⟩⟩
    loopless := ⟨fun u ⟨h1, _, _⟩ => by rw [hW.2 u] at h1; omega⟩ }
  let Comp : Finset V := Finset.univ.filter fun x => H.Reachable a x
  have ha_Comp : a ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ a, SimpleGraph.Reachable.refl a⟩
  have hComp_adj : ∀ u ∈ Comp, ∃ v : V, H.Adj u v := by
    intro u hu
    obtain ⟨p⟩ := (Finset.mem_filter.mp hu).2
    cases p with
    | nil => exact ⟨b, rfl, ha_deg, hb_deg⟩
    | @cons _ c _ hac p' =>
      have hlast : ∀ {x y : V} (r : H.Walk x y), 1 ≤ r.length → ∃ z : V, H.Adj y z := by
        intro x y r hr
        induction r with
        | nil => simp at hr
        | cons ha t ih =>
          cases t with
          | nil => exact ⟨_, ha.symm⟩
          | cons _ _ => exact ih (by simp)
      exact hlast (.cons hac p') (by simp)
  have hComp_cw0 : cutWeight W Comp = 0 := by
    rw [cutWeight]
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨v, huv, hu_d, hv_d⟩ := hComp_adj u hu
    obtain ⟨w, hwv, huw, hw_d, hzero⟩ := hdeg_step u v huv hu_d hv_d
    have hvC : v ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      (Finset.mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable ⟨huv, hu_d, hv_d⟩)⟩
    have hwC : w ∈ Comp := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
      (Finset.mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable ⟨huw, hu_d, hw_d⟩)⟩
    have hz_not : z ∉ Comp := (Finset.mem_sdiff.mp hz).2
    exact hzero z (fun h => hz_not (h ▸ hvC)) (fun h => hz_not (h ▸ hwC))
  have hComp_univ : Comp = Finset.univ := by
    by_contra hne
    have hnt : IsNonTrivialCut Comp := ⟨⟨a, ha_Comp⟩, hne⟩
    have hle := minCut_le_cutWeight W hnt
    omega
  have hall_two : ∀ u : V, ∃ v w : V, v ≠ w ∧ W u v = h ∧ W u w = h ∧
      ∀ z : V, z ≠ v → z ≠ w → W u z = 0 := by
    intro u
    have huC : u ∈ Comp := hComp_univ.symm ▸ Finset.mem_univ u
    obtain ⟨v, huv, hu_d, hv_d⟩ := hComp_adj u huC
    obtain ⟨w, hwv, huw, _, hzero⟩ := hdeg_step u v huv hu_d hv_d
    exact ⟨v, w, hwv.symm, huv, huw, hzero⟩
  let R : V → V → ℕ := fun u v => if W u v = h then 1 else 0
  have hR_m : IsMultigraph R := ⟨fun u v => by simp [R, hW.1 u v],
    fun u => by simp [R, hW.2 u, show 0 ≠ h by omega]⟩
  have hW_eq : ∀ u v : V, W u v = h * R u v := by
    intro u v
    obtain ⟨x, y, hxy, hux, huy, hzero⟩ := hall_two u
    by_cases hvx : v = x
    · subst hvx; simp [R, hux]
    · by_cases hvy : v = y
      · subst hvy; simp [R, huy]
      · have h0 := hzero v hvx hvy
        simp [R, h0, show 0 ≠ h by omega]
  have hR_conn : (underlyingGraph R hR_m).Connected := by
    have : Nonempty V := ⟨a⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hx : H.Reachable a x :=
      (Finset.mem_filter.mp (show x ∈ Comp from hComp_univ.symm ▸ Finset.mem_univ x)).2
    have hy : H.Reachable a y :=
      (Finset.mem_filter.mp (show y ∈ Comp from hComp_univ.symm ▸ Finset.mem_univ y)).2
    have hle : H ≤ underlyingGraph R hR_m := fun u v ⟨h1, _, _⟩ =>
      (underlyingGraph_adj_iff hR_m u v).mpr (by simp [R, h1])
    exact (hx.symm.trans hy).mono hle
  have hR_deg2 : ∀ u : V, (Finset.univ.filter fun v => R u v = 1).card = 2 := by
    intro u
    obtain ⟨x, y, hxy, hux, huy, hzero⟩ := hall_two u
    have hfilt : (Finset.univ.filter fun v => R u v = 1) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, R]
      by_cases hvx : v = x
      · subst hvx; simp [hux]
      · by_cases hvy : v = y
        · subst hvy; simp [huy]
        · simp [hvx, hvy, hzero v hvx hvy, show 0 ≠ h by omega]
    rw [hfilt, Finset.card_pair hxy]
  have hR_dkl : IsDKLCactus R := isDKLCactus_of_connected_two_regular hR_m
    (fun u v => by simp only [R]; split_ifs <;> simp) hR_conn hR_deg2
  have hcw_scale : ∀ T : Finset V, cutWeight W T = h * cutWeight R T := by
    intro T
    rw [cutWeight, cutWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hW_eq u v
  have hmcR : minCut R = 2 := hR_dkl.minCut_eq_two (by omega)
  refine ⟨V, inferInstance, inferInstance, R, id, ⟨Or.inl ⟨hpos, hR_dkl⟩, ?_, ?_⟩, by omega⟩
  · intro T hT
    obtain ⟨hT_nt, hT_cw⟩ := isMinCut_iff.mp hT
    have hpb : pullbackCut (id : V → V) T = T := by ext x; simp [mem_pullbackCut]
    rw [hpb]
    refine isMinCut_iff.mpr ⟨hT_nt, ?_⟩
    rw [hcw_scale, hT_cw, hmcR, hmc_eq, mul_comm]
  · intro T hT
    obtain ⟨hT_nt, hT_cw⟩ := isMinCut_iff.mp hT
    refine ⟨T, isMinCut_iff.mpr ⟨hT_nt, ?_⟩, by ext x; simp [mem_pullbackCut]⟩
    rw [hcw_scale, hmc_eq] at hT_cw
    rw [hmcR]
    have : h * cutWeight R T = h * 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) this

end CaseC

/-! ### Main DKL existence theorem and `StaticCactusSolver` non-vacuity -/

section MainDKL

/-- Positive-min-cut strong induction proving `|K| ≤ 2 * |V| - 3` for all `|V| ≥ 3`. -/
private theorem exists_cactus_pos_ge_three :
    ∀ n : ℕ, 3 ≤ n →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (W : V → V → ℕ),
        IsMultigraph W → Fintype.card V = n → 0 < minCut W →
        ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
          IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ _ W hW hcard hpos
    classical
    by_cases hall_triv : ∀ S : Finset V, IsMinCut W S → IsTrivialMinCut W S
    · simpa [hcard] using exists_cactus_all_trivial hW (by omega) hpos hall_triv
    · push Not at hall_triv
      obtain ⟨S₀, hS₀_min, hS₀_not_triv⟩ := hall_triv
      have hex_ntm : ∃ S : Finset V, IsNonTrivialMinCut W S := by
        rcases isMinCut_iff_trivial_or_nonTrivial.mp hS₀_min with htriv | hnt
        · exact absurd htriv hS₀_not_triv
        · exact ⟨S₀, hnt⟩
      by_cases huncross : ∃ S : Finset V, IsNonTrivialMinCut W S ∧
          ∀ B : Finset V, IsMinCut W B → ¬Crosses S B
      · -- Case B: uncrossed non-trivial minimum cut `S` -> wedge sum of `W / Sᶜ` and `W / S`.
        obtain ⟨S, hS_ntm, hS_uncross⟩ := huncross
        obtain ⟨hS_c1, hS_c2⟩ := isNonTrivialVertexCut_iff.mp (isNonTrivialMinCut_iff.mp hS_ntm).1
        have hS_cw : cutWeight W S = minCut W := (isNonTrivialMinCut_iff.mp hS_ntm).2
        let V₁ := Option { v : V // v ∈ S }
        let V₂ := Option { v : V // v ∉ S }
        let π₁ : V → V₁ := fun v => if h : v ∈ S then some ⟨v, h⟩ else none
        let π₂ : V → V₂ := fun v => if h : v ∉ S then some ⟨v, h⟩ else none
        have hSc_card : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
        have hV₁_card : Fintype.card V₁ = S.card + 1 := by
          rw [Fintype.card_option, Fintype.card_coe]
        have hV₂_card : Fintype.card V₂ = (Finset.univ \ S).card + 1 := by
          rw [Fintype.card_option]
          have hsub : Fintype.card { v : V // v ∉ S } = (Finset.univ \ S).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          rw [hsub]
        have hS_le : S.card ≤ n := hcard ▸ Finset.card_le_univ S
        have hV₁_ge3 : 3 ≤ Fintype.card V₁ := by omega
        have hV₁_lt : Fintype.card V₁ < n := by omega
        have hV₂_ge3 : 3 ≤ Fintype.card V₂ := by omega
        have hV₂_lt : Fintype.card V₂ < n := by omega
        have hπ₁_surj : Function.Surjective π₁ := by
          intro x
          cases x with
          | none =>
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
            exact ⟨v, by simp [π₁, (Finset.mem_sdiff.mp hv).2]⟩
          | some v => exact ⟨v.1, by simp [π₁, v.2]⟩
        have hπ₂_surj : Function.Surjective π₂ := by
          intro x
          cases x with
          | none =>
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            exact ⟨v, by simp [π₂, hv]⟩
          | some v => exact ⟨v.1, by simp [π₂, v.2]⟩
        let W₁ := contractBy W π₁
        let W₂ := contractBy W π₂
        have hcon₁ : IsContractionOf W π₁ W₁ := contractBy_isContractionOf hW hπ₁_surj
        have hcon₂ : IsContractionOf W π₂ W₂ := contractBy_isContractionOf hW hπ₂_surj
        have hpb₁_none : pullbackCut π₁ {none} = Finset.univ \ S := by
          ext v; simp only [mem_pullbackCut, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_univ, true_and, π₁]
          split_ifs with hv <;> simp [hv]
        have hpb₂_none : pullbackCut π₂ {none} = S := by
          ext v; simp only [mem_pullbackCut, Finset.mem_singleton, π₂]
          split_ifs with hv <;> simp [hv]
        have hmc₁ : minCut W₁ = minCut W := by
          apply le_antisymm
          · have hle := minCut_le_cutWeight W₁
              (isNonTrivialCut_singleton (by dsimp only [V₁] at hV₁_ge3; omega) (none : V₁))
            rw [← cutWeight_pullbackCut hcon₁, hpb₁_none, cutWeight_compl hW, hS_cw] at hle
            exact hle
          · exact minCut_le_of_isContractionOf (by dsimp only [V₁] at hV₁_ge3; omega) hcon₁
        have hmc₂ : minCut W₂ = minCut W := by
          apply le_antisymm
          · have hle := minCut_le_cutWeight W₂
              (isNonTrivialCut_singleton (by dsimp only [V₂] at hV₂_ge3; omega) (none : V₂))
            rw [← cutWeight_pullbackCut hcon₂, hpb₂_none, hS_cw] at hle
            exact hle
          · exact minCut_le_of_isContractionOf (by dsimp only [V₂] at hV₂_ge3; omega) hcon₂
        obtain ⟨K₁, _, _, R₁, φ₁, hcac₁, hK₁_bd⟩ :=
          ih (Fintype.card V₁) hV₁_lt hV₁_ge3 V₁ W₁ hcon₁.multigraph rfl (by omega)
        obtain ⟨K₂, _, _, R₂, φ₂, hcac₂, hK₂_bd⟩ :=
          ih (Fintype.card V₂) hV₂_lt hV₂_ge3 V₂ W₂ hcon₂.multigraph rfl (by omega)
        have hR₁_dkl : IsDKLCactus R₁ := by
          rcases hcac₁.isCactus with ⟨_, h⟩ | ⟨h0, _, _⟩
          · exact h
          · omega
        have hR₂_dkl : IsDKLCactus R₂ := by
          rcases hcac₂.isCactus with ⟨_, h⟩ | ⟨h0, _, _⟩
          · exact h
          · omega
        let N₁ : K₁ := φ₁ none
        let N₂ : K₂ := φ₂ none
        let K := WedgeNode K₁ K₂ N₂
        let R := wedgeSum R₁ N₁ R₂ N₂
        let φ : V → K := fun v =>
          if h : v ∈ S then Sum.inl (φ₁ (some ⟨v, h⟩))
          else wedgeInr N₁ N₂ (φ₂ (some ⟨v, h⟩))
        have hR_dkl : IsDKLCactus R := wedgeSum_isDKLCactus hR₁_dkl hR₂_dkl N₁ N₂
        have hK₁_ge2 : 2 ≤ Fintype.card K₁ := by
          obtain ⟨B₀, hB₀_nt, hB₀_cw⟩ := exists_minCut_achiever (by omega) W₁
          obtain ⟨T₀, hT₀, _⟩ := hcac₁.surj_minCut B₀ (isMinCut_iff.mpr ⟨hB₀_nt, hB₀_cw⟩)
          have := (isNonTrivialCut_iff_card T₀).mp (isMinCut_iff.mp hT₀).1; omega
        have hK₂_ge2 : 2 ≤ Fintype.card K₂ := by
          obtain ⟨B₀, hB₀_nt, hB₀_cw⟩ := exists_minCut_achiever (by omega) W₂
          obtain ⟨T₀, hT₀, _⟩ := hcac₂.surj_minCut B₀ (isMinCut_iff.mpr ⟨hB₀_nt, hB₀_cw⟩)
          have := (isNonTrivialCut_iff_card T₀).mp (isMinCut_iff.mp hT₀).1; omega
        have hK_card_eq : Fintype.card K = Fintype.card K₁ + (Fintype.card K₂ - 1) := by
          rw [Fintype.card_sum]
          have hsub : Fintype.card { k : K₂ // k ≠ N₂ } = Fintype.card K₂ - 1 := by
            rw [Fintype.card_subtype]
            have hf : (Finset.univ.filter fun k : K₂ => k ≠ N₂) = Finset.univ \ {N₂} := by
              ext k; simp
            rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_singleton]
          rw [hsub]
        have hK_ge2 : 2 ≤ Fintype.card K := by omega
        have hK_bd : Fintype.card K ≤ 2 * n - 3 := by omega
        have hmcR : minCut R = 2 := hR_dkl.minCut_eq_two hK_ge2
        refine ⟨K, inferInstance, inferInstance, R, φ, ⟨Or.inl ⟨hpos, hR_dkl⟩, ?_, ?_⟩, hK_bd⟩
        · intro T hT
          obtain ⟨hT_nt, hT_cw⟩ := isMinCut_iff.mp hT
          rw [hmcR, cutWeight_wedgeSum hR₁_dkl.isMultigraph hR₂_dkl.isMultigraph N₁ N₂ T] at hT_cw
          set T₁ : Finset K₁ := Finset.univ.filter fun x => Sum.inl x ∈ T
          set T₂ : Finset K₂ := Finset.univ.filter fun y => wedgeInr N₁ N₂ y ∈ T
          by_cases hT₁_nt : IsNonTrivialCut T₁
          · have h1ge := hR₁_dkl.cutWeight_ge_two hT₁_nt
            have h2z : cutWeight R₂ T₂ = 0 := by omega
            have hT₂_triv : T₂ = ∅ ∨ T₂ = Finset.univ := by
              by_contra hneither
              push Not at hneither
              have := hR₂_dkl.cutWeight_ge_two ⟨hneither.1, hneither.2⟩
              omega
            have hT₁_min : IsMinCut R₁ T₁ :=
              isMinCut_iff.mpr ⟨hT₁_nt, by rw [hR₁_dkl.minCut_eq_two hK₁_ge2]; omega⟩
            obtain ⟨hB₁_nt, hB₁_cw⟩ := isMinCut_iff.mp (hcac₁.pullback_isMinCut T₁ hT₁_min)
            have hpb_eq : pullbackCut φ T = pullbackCut π₁ (pullbackCut φ₁ T₁) := by
              ext v
              simp only [mem_pullbackCut, φ, π₁]
              split_ifs with hv
              · simp [T₁]
              · have hN1_iff : N₁ ∈ T₁ ↔ N₂ ∈ T₂ := by simp [T₁, T₂, wedgeInr_base]
                have h2_const : ∀ y : K₂, y ∈ T₂ ↔ N₂ ∈ T₂ := fun y => by
                  rcases hT₂_triv with hE | hU
                  · simp [hE]
                  · simp [hU]
                have hmem : wedgeInr N₁ N₂ (φ₂ (some ⟨v, hv⟩)) ∈ T ↔ φ₂ (some ⟨v, hv⟩) ∈ T₂ := by
                  simp [T₂]
                exact hmem.trans ((h2_const _).trans hN1_iff.symm)
            rw [hpb_eq]
            exact isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hcon₁.surj hB₁_nt,
              (cutWeight_pullbackCut hcon₁ _).trans (hB₁_cw.trans hmc₁)⟩
          · have hT₁_triv : T₁ = ∅ ∨ T₁ = Finset.univ := by
              by_contra hneither
              push Not at hneither
              exact hT₁_nt ⟨hneither.1, hneither.2⟩
            have h1z : cutWeight R₁ T₁ = 0 := by
              rcases hT₁_triv with hE | hU
              · simp [cutWeight, hE]
              · simp [cutWeight, hU]
            have hT₂_nt : IsNonTrivialCut T₂ := by
              by_contra hnot
              have hT₂_triv : T₂ = ∅ ∨ T₂ = Finset.univ := by
                by_contra hneither; push Not at hneither; exact hnot ⟨hneither.1, hneither.2⟩
              have h2z : cutWeight R₂ T₂ = 0 := by
                rcases hT₂_triv with hE | hU
                · simp [cutWeight, hE]
                · simp [cutWeight, hU]
              omega
            have hT₂_min : IsMinCut R₂ T₂ :=
              isMinCut_iff.mpr ⟨hT₂_nt, by rw [hR₂_dkl.minCut_eq_two hK₂_ge2]; omega⟩
            obtain ⟨hB₂_nt, hB₂_cw⟩ := isMinCut_iff.mp (hcac₂.pullback_isMinCut T₂ hT₂_min)
            have hpb_eq : pullbackCut φ T = pullbackCut π₂ (pullbackCut φ₂ T₂) := by
              ext v
              simp only [mem_pullbackCut, φ, π₂]
              split_ifs with hv
              · have hN1_iff : N₁ ∈ T₁ ↔ N₂ ∈ T₂ := by simp [T₁, T₂, wedgeInr_base]
                have h1_const : ∀ x : K₁, x ∈ T₁ ↔ N₁ ∈ T₁ := fun x => by
                  rcases hT₁_triv with hE | hU
                  · simp [hE]
                  · simp [hU]
                have hmem : Sum.inl (φ₁ (some ⟨v, hv⟩)) ∈ T ↔ φ₁ (some ⟨v, hv⟩) ∈ T₁ := by
                  simp [T₁]
                exact hmem.trans ((h1_const _).trans hN1_iff)
              · simp [T₂]
            rw [hpb_eq]
            exact isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hcon₂.surj hB₂_nt,
              (cutWeight_pullbackCut hcon₂ _).trans (hB₂_cw.trans hmc₂)⟩
        · intro B hB
          obtain ⟨hB_nt, hB_cw⟩ := isMinCut_iff.mp hB
          have hnot_cr : ¬Crosses S B := hS_uncross B hB
          have hcase : (B ⊆ S ∨ Finset.univ \ S ⊆ B) ∨ (B ⊆ Finset.univ \ S ∨ S ⊆ B) := by
            unfold Crosses at hnot_cr
            simp only [Finset.nonempty_iff_ne_empty, not_and_or, not_not] at hnot_cr
            rcases hnot_cr with h1 | h2 | h3 | h4
            · refine Or.inr (Or.inl fun v hv =>
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvS => ?_⟩)
              have : v ∈ S ∩ B := Finset.mem_inter.mpr ⟨hvS, hv⟩
              rw [h1] at this; exact Finset.notMem_empty v this
            · refine Or.inr (Or.inr fun v hv => ?_)
              by_contra hvB
              have : v ∈ S \ B := Finset.mem_sdiff.mpr ⟨hv, hvB⟩
              rw [h2] at this; exact Finset.notMem_empty v this
            · refine Or.inl (Or.inl fun v hv => ?_)
              by_contra hvS
              have : v ∈ B \ S := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rw [h3] at this; exact Finset.notMem_empty v this
            · refine Or.inl (Or.inr fun v hv => ?_)
              by_contra hvB
              have : v ∈ Finset.univ \ (S ∪ B) := Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ v, fun h => by
                  rcases Finset.mem_union.mp h with hS' | hB'
                  · exact (Finset.mem_sdiff.mp hv).2 hS'
                  · exact hvB hB'⟩
              rw [h4] at this; exact Finset.notMem_empty v this
          rcases hcase with hside1 | hside2
          · let B₁ : Finset V₁ := B.image π₁
            have hpb₁ : pullbackCut π₁ B₁ = B := by
              ext v
              simp only [mem_pullbackCut, B₁, Finset.mem_image]
              constructor
              · rintro ⟨u, huB, huv⟩
                by_cases hvS : v ∈ S
                · by_cases huS : u ∈ S
                  · have huv' : some (⟨u, huS⟩ : { x : V // x ∈ S }) = some ⟨v, hvS⟩ := by
                      dsimp only [π₁] at huv
                      rwa [dite_eq_left_of_eq_true (eq_true huS),
                        dite_eq_left_of_eq_true (eq_true hvS)] at huv
                    have huv'' : u = v := congrArg Subtype.val (Option.some.inj huv')
                    exact huv'' ▸ huB
                  · simp [π₁, hvS, huS] at huv
                · rcases hside1 with hsub | hsup
                  · exact absurd (hsub huB) (fun huS => by simp [π₁, hvS, huS] at huv)
                  · exact hsup (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
              · intro hvB; exact ⟨v, hvB, rfl⟩
            have hB₁_min : IsMinCut W₁ B₁ := isMinCut_iff.mpr
              ⟨isNonTrivialCut_of_pullbackCut π₁ (hpb₁ ▸ hB_nt), by
                rw [← cutWeight_pullbackCut hcon₁ B₁, hpb₁, hB_cw, hmc₁]⟩
            obtain ⟨T₁, hT₁_min, hT₁_pb⟩ := hcac₁.surj_minCut B₁ hB₁_min
            let T : Finset K := Finset.univ.filter fun z =>
              match z with
              | Sum.inl x => x ∈ T₁
              | Sum.inr _ => N₁ ∈ T₁
            have hT₁_eq : (Finset.univ.filter fun x : K₁ => Sum.inl x ∈ T) = T₁ := by
              ext x; simp [T]
            have hT₂_cw0 :
                cutWeight R₂ (Finset.univ.filter fun y : K₂ => wedgeInr N₁ N₂ y ∈ T) = 0 := by
              by_cases hN : N₁ ∈ T₁
              · have hu :
                    (Finset.univ.filter fun y : K₂ => wedgeInr N₁ N₂ y ∈ T) = Finset.univ := by
                  ext y
                  by_cases hy : y = N₂
                  · subst hy; simp [wedgeInr_base, T, hN]
                  · simp [wedgeInr_of_ne N₁ hy, T, hN]
                rw [hu]; simp [cutWeight]
              · have he : (Finset.univ.filter fun y : K₂ => wedgeInr N₁ N₂ y ∈ T) = ∅ := by
                  ext y
                  by_cases hy : y = N₂
                  · subst hy; simp [wedgeInr_base, T, hN]
                  · simp [wedgeInr_of_ne N₁ hy, T, hN]
                rw [he]; simp [cutWeight]
            have hT_pb : pullbackCut φ T = B := by
              rw [← hpb₁]
              ext v
              rw [mem_pullbackCut, mem_pullbackCut, ← hT₁_pb, mem_pullbackCut]
              simp only [φ, π₁]
              split_ifs with hv
              · simp [T]
              · by_cases hφ2 : φ₂ (some ⟨v, hv⟩) = N₂
                · simp [hφ2, wedgeInr_base, T, N₁]
                · simp [wedgeInr_of_ne N₁ hφ2, T, N₁]
            refine ⟨T, isMinCut_iff.mpr ⟨isNonTrivialCut_of_pullbackCut φ (hT_pb ▸ hB_nt), ?_⟩,
              hT_pb⟩
            rw [hmcR, cutWeight_wedgeSum hR₁_dkl.isMultigraph hR₂_dkl.isMultigraph N₁ N₂ T,
              hT₁_eq, hT₂_cw0, add_zero, (isMinCut_iff.mp hT₁_min).2,
              hR₁_dkl.minCut_eq_two hK₁_ge2]
          · let B₂ : Finset V₂ := B.image π₂
            have hpb₂ : pullbackCut π₂ B₂ = B := by
              ext v
              simp only [mem_pullbackCut, B₂, Finset.mem_image]
              constructor
              · rintro ⟨u, huB, huv⟩
                by_cases hvS : v ∉ S
                · by_cases huS : u ∉ S
                  · have huv' : some (⟨u, huS⟩ : { x : V // x ∉ S }) = some ⟨v, hvS⟩ := by
                      dsimp only [π₂] at huv
                      rwa [dite_eq_left_of_eq_true (eq_true huS),
                        dite_eq_left_of_eq_true (eq_true hvS)] at huv
                    have huv'' : u = v := congrArg Subtype.val (Option.some.inj huv')
                    exact huv'' ▸ huB
                  · have huS' : u ∈ S := not_not.mp huS
                    simp [π₂, hvS, huS'] at huv
                · push Not at hvS
                  rcases hside2 with hsub | hsup
                  · have huS : u ∉ S := (Finset.mem_sdiff.mp (hsub huB)).2
                    simp [π₂, hvS, huS] at huv
                  · exact hsup hvS
              · intro hvB; exact ⟨v, hvB, rfl⟩
            have hB₂_min : IsMinCut W₂ B₂ := isMinCut_iff.mpr
              ⟨isNonTrivialCut_of_pullbackCut π₂ (hpb₂ ▸ hB_nt), by
                rw [← cutWeight_pullbackCut hcon₂ B₂, hpb₂, hB_cw, hmc₂]⟩
            obtain ⟨T₂, hT₂_min, hT₂_pb⟩ := hcac₂.surj_minCut B₂ hB₂_min
            let T : Finset K := Finset.univ.filter fun z =>
              match z with
              | Sum.inl _ => N₂ ∈ T₂
              | Sum.inr y => y.1 ∈ T₂
            have hT₂_eq : (Finset.univ.filter fun y : K₂ => wedgeInr N₁ N₂ y ∈ T) = T₂ := by
              ext y
              by_cases hy : y = N₂
              · subst hy; simp [wedgeInr_base, T]
              · simp [wedgeInr_of_ne N₁ hy, T]
            have hT₁_cw0 : cutWeight R₁ (Finset.univ.filter fun x : K₁ => Sum.inl x ∈ T) = 0 := by
              by_cases hN : N₂ ∈ T₂
              · have hu : (Finset.univ.filter fun x : K₁ => Sum.inl x ∈ T) = Finset.univ := by
                  ext x; simp [T, hN]
                rw [hu]; simp [cutWeight]
              · have he : (Finset.univ.filter fun x : K₁ => Sum.inl x ∈ T) = ∅ := by
                  ext x; simp [T, hN]
                rw [he]; simp [cutWeight]
            have hT_pb : pullbackCut φ T = B := by
              rw [← hpb₂]
              ext v
              rw [mem_pullbackCut, mem_pullbackCut, ← hT₂_pb, mem_pullbackCut]
              simp only [φ, π₂]
              by_cases hv : v ∈ S
              · simp [hv, T, N₂]
              · by_cases hφ2 : φ₂ (some ⟨v, hv⟩) = N₂
                · simp [hv, hφ2, wedgeInr_base, T]
                · simp [hv, wedgeInr_of_ne N₁ hφ2, T]
            refine ⟨T, isMinCut_iff.mpr ⟨isNonTrivialCut_of_pullbackCut φ (hT_pb ▸ hB_nt), ?_⟩,
              hT_pb⟩
            rw [hmcR, cutWeight_wedgeSum hR₁_dkl.isMultigraph hR₂_dkl.isMultigraph N₁ N₂ T,
              hT₁_cw0, zero_add, hT₂_eq, (isMinCut_iff.mp hT₂_min).2,
              hR₂_dkl.minCut_eq_two hK₂_ge2]
      · -- Case C: every non-trivial min-cut crosses some min-cut (`|V| ≥ 4`).
        push Not at huncross
        have hV4 : 4 ≤ Fintype.card V := by
          obtain ⟨S, hS⟩ := hex_ntm
          obtain ⟨h1, h2⟩ := isNonTrivialVertexCut_iff.mp (isNonTrivialMinCut_iff.mp hS).1
          have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
          rw [Finset.card_univ] at this
          omega
        simpa [hcard] using exists_cactus_all_crossing hW hV4 hpos hex_ntm huncross

/-- **Dinits–Karzanov–Lomonosov (1976) existence theorem**: every finite multigraph `(V, W)` on
`|V| ≥ 2` vertices admits a cactus representation `(R, φ)` on at most `2 * |V|` nodes. -/
theorem exists_cactusRepresentation {V : Type} [Fintype V] [DecidableEq V]
    (W : V → V → ℕ) (hW : IsMultigraph W) (hV : 2 ≤ Fintype.card V) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : V → K),
      IsCactusRepresentation W R φ ∧ Fintype.card K ≤ 2 * Fintype.card V := by
  by_cases h0 : minCut W = 0
  · exact exists_cactus_of_minCut_zero hW hV h0
  · have hpos : 0 < minCut W := Nat.pos_of_ne_zero h0
    by_cases h2 : Fintype.card V = 2
    · exact exists_cactus_card_two hW h2 hpos
    · obtain ⟨K, _, _, R, φ, hcac, hbd⟩ :=
        exists_cactus_pos_ge_three (Fintype.card V) (by omega) V W hW rfl hpos
      exact ⟨K, inferInstance, inferInstance, R, φ, hcac, by omega⟩

/-- Unconditional non-vacuity of `StaticCactusSolver`: there exists a static cactus solver
returning a cactus representation on `≤ 2 * |U|` nodes for every finite multigraph `W`
(`|U| ≥ 2`). -/
theorem staticCactusSolver_nonempty : Nonempty (StaticCactusSolver (fun _ => 1)) := by
  refine ⟨⟨fun W hW hU => ?_⟩⟩
  obtain ⟨K, _, _, R, φ, hcac, hbd⟩ := exists_cactusRepresentation W hW hU
  exact ⟨K, inferInstance, inferInstance, R, φ, 0, hcac, hbd, Nat.zero_le _⟩

/-- Unconditional joint non-vacuity witness for `theorem_cactus` (proving that all type-family
hypotheses — `DynamicTreeFamily`, `EulerTourFamily`, `StaticCactusSolver`,
`DynamicMSFWorstCaseFamily`, and `DynamicMSFAmortizedFamily` — are simultaneously satisfiable
under standard Lean axioms). -/
theorem theorem_cactus_nonempty_witness :
    ∃ (U_Tree T_cac U_MSF : ℕ → ℕ),
      IsPolyLog U_Tree ∧ IsPolyLog T_cac ∧ IsPolyLog U_MSF ∧ IsSubPoly U_MSF ∧
      Nonempty (DynamicTreeFamily U_Tree) ∧
      Nonempty (EulerTourFamily U_Tree) ∧
      Nonempty (StaticCactusSolver T_cac) ∧
      Nonempty (DynamicMSFWorstCaseFamily U_MSF) ∧
      Nonempty (DynamicMSFAmortizedFamily U_MSF) := by
  obtain ⟨h1, h2, h3, h4⟩ := families_nonempty
  exact ⟨fun _ => 1, fun _ => 1, fun _ => 1,
    isPolyLog_const 1, isPolyLog_const 1, isPolyLog_const 1, (isPolyLog_const 1).isSubPoly,
    h3, h4, staticCactusSolver_nonempty, h1, h2⟩

end MainDKL

end Papers.arxiv_2509_05157
