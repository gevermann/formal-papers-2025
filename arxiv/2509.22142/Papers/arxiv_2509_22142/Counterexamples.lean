module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.Defs
public import PaperLib.Combinatorics.Hypergraph.ExteriorPolynomial
public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Compiled Counterexamples to Source Discrepancies in `arxiv-2509.22142`

Concrete, verified counterexamples disproving each source discrepancy in Guan–Jin–Ma–Yang
(`arXiv:2509.22142`, `The_coefficients_of_interior_and_exterior_polynomials.tex`):

1. **Proposition `\ref{P+P*}` (i) second half (`L284`) without colooplessness**:
   `counterexampleDualityUniform` (`U_{2,2}` on `Fin 2`) and `counterexampleDualityFinite`
   (`U_{1,1} ⊕ U_{1,2}` on `Fin 3`).
2. **Remark `L411` matroid loop discrepancies**:
   `loopyTwoMatroid` (`U_{0,2}` on `Fin 2`) and `twoLoopsPlusParallelThreeMatroid`
   (`U_{0,2} ⊕ U_{1,3}` on `Fin 5`).
3. **Remarks `L412` and `L442` (and Corollary `\ref{connected-interior}`) non-unit step jumps**:
   `twoUniformTwoPolymatroid` (`2 * U_{2,2}` on `Fin 2`) and `twoUniformOneThreePolymatroid`
   (`2 * U_{1,3}` on `Fin 3`).
4. **Hypergraphical Corollaries (`L424–431` and `L449–451`)**:
   `MultiHypergraph.completeTwoThree` (`K_{2, 3}`) and `fourVertexTwoEdgeHypergraph` (`H₄`).
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2509_22142

/-! ### 1. Proposition `\ref{P+P*}` (i) Second Half Without Colooplessness (`L284`) -/

section DualityFailure

/-- The free matroid / uniform `(1, 2)`-polymatroid `U_{2,2}` on `Fin 2` (`rk S = |S|`). -/
noncomputable def counterexampleDualityUniform : Polymatroid (Fin 2) :=
  Polymatroid.uniformOn Set.univ Set.finite_univ 1 2

private lemma card_fin2_le_two (S : Set (Fin 2)) : S.ncard ≤ 2 := by
  have hle := Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ
  rwa [Set.ncard_univ, Nat.card_fin] at hle

private lemma counterexampleDualityUniform_rk (S : Set (Fin 2)) :
    counterexampleDualityUniform.rk S = S.ncard := by
  rw [counterexampleDualityUniform, Polymatroid.uniformOn_rk_of_subset _ _ _ (Set.subset_univ S),
    one_mul]
  exact min_eq_left (card_fin2_le_two S)

private lemma counterexampleDualityUniform_r : counterexampleDualityUniform.r = 2 := by
  rw [Polymatroid.r_def, counterexampleDualityUniform_rk, counterexampleDualityUniform,
    Polymatroid.uniformOn_ground, Set.ncard_univ, Nat.card_fin]

private lemma counterexampleDualityUniform_excess_dual :
    excess counterexampleDualityUniform.dual = 0 := by
  have hex : excess counterexampleDualityUniform = 0 := by
    rw [excess_def, counterexampleDualityUniform_r]
    have hto : counterexampleDualityUniform.finite_ground.toFinset = {0, 1} := by
      ext x; fin_cases x <;> simp [counterexampleDualityUniform]
    rw [hto, Finset.sum_pair (by decide), counterexampleDualityUniform_rk,
      counterexampleDualityUniform_rk, Set.ncard_singleton, Set.ncard_singleton]; decide
  have hdual_r : counterexampleDualityUniform.dual.r = 0 := by rw [← excess_eq_dual_r, hex]
  have hadd := excess_add_r counterexampleDualityUniform.dual
  have hsum0 : ∑ i ∈ counterexampleDualityUniform.dual.finite_ground.toFinset,
      counterexampleDualityUniform.dual.rk {i} = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero
      (hdual_r ▸ counterexampleDualityUniform.dual.rk_le_r {i})
  omega

/-- **Disproof of Proposition `\ref{P+P*}` (i) second half (`L284`) on `U_{2,2}` (`Fin 2`)**. -/
theorem counterexampleDualityUniform_fails_eRCut_eq_eRPrimeCut :
    eRCut counterexampleDualityUniform 1 = 1 ∧
      eRPrimeCut counterexampleDualityUniform.dual 1 = ⊤ ∧
      rCut counterexampleDualityUniform 1 = 1 ∧
      eRCut counterexampleDualityUniform 1 ≠ eRPrimeCut counterexampleDualityUniform.dual 1 := by
  have hr : counterexampleDualityUniform.r = 2 := counterexampleDualityUniform_r
  have hcut_le : eRCut counterexampleDualityUniform 1 ≤ (1 : ℕ) := by
    refine eRCut_le_iff.mpr ⟨{0}, Set.subset_univ _, ?_, ?_⟩
    · rw [counterexampleDualityUniform_rk, Set.ncard_singleton, hr]
    · have hsdiff : counterexampleDualityUniform.E \ ({0} : Set (Fin 2)) = {1} := by
        ext x; fin_cases x <;> simp [counterexampleDualityUniform]
      rw [hsdiff, Set.ncard_singleton]
  have hle_cut : ((1 : ℕ) : ℕ∞) ≤ eRCut counterexampleDualityUniform 1 := by
    refine le_eRCut_iff.mpr fun F _ hrk ↦ ?_
    rw [counterexampleDualityUniform_rk, hr] at hrk
    have hu : F ∪ (counterexampleDualityUniform.E \ F) = Set.univ := by
      ext x; simp [counterexampleDualityUniform]
    have hcard := Set.ncard_union_eq Set.disjoint_sdiff_right
      (Set.toFinite F) (Set.toFinite (counterexampleDualityUniform.E \ F))
    rw [hu, Set.ncard_univ, Nat.card_fin] at hcard; omega
  have her : eRCut counterexampleDualityUniform 1 = 1 := le_antisymm hcut_le hle_cut
  have hrc : rCut counterexampleDualityUniform 1 = 1 :=
    Nat.cast_injective ((coe_rCut_of_le (by omega : 1 ≤ counterexampleDualityUniform.r)).trans her)
  have herp : eRPrimeCut counterexampleDualityUniform.dual 1 = ⊤ :=
    eRPrimeCut_eq_top_iff.mpr (by rw [counterexampleDualityUniform_excess_dual]; omega)
  refine ⟨her, herp, hrc, ?_⟩; rw [her, herp]; exact ENat.one_ne_top

private lemma disjoint_zero_pair_fin3 :
    Disjoint ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) := by
  rw [Set.disjoint_left]; intro x hx0 hx12; fin_cases x <;> simp at hx0 hx12

/-- Direct sum `U_{1,1} ⊕ U_{1,2}` on `Fin 3` (`rk S = [0 ∈ S] + [1 ∈ S ∨ 2 ∈ S]`). -/
noncomputable def counterexampleDualityFinite : Polymatroid (Fin 3) :=
  (Polymatroid.uniformOn ({0} : Set (Fin 3)) (Set.finite_singleton 0) 1 1).disjointSum
    (Polymatroid.uniformOn ({1, 2} : Set (Fin 3)) ((Set.finite_singleton 2).insert 1) 1 1)
    (by rw [Polymatroid.uniformOn_ground, Polymatroid.uniformOn_ground]
        exact disjoint_zero_pair_fin3)

private lemma counterexampleDualityFinite_ground : counterexampleDualityFinite.E = Set.univ := by
  ext x; dsimp only [counterexampleDualityFinite]
  rw [Polymatroid.disjointSum_ground, Polymatroid.uniformOn_ground, Polymatroid.uniformOn_ground]
  fin_cases x <;> simp

private lemma counterexampleDualityFinite_r : counterexampleDualityFinite.r = 2 := by
  dsimp only [counterexampleDualityFinite]
  rw [Polymatroid.disjointSum_r, Polymatroid.uniformOn_r, Polymatroid.uniformOn_r,
    Set.ncard_singleton, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]; decide

private lemma counterexampleDualityFinite_rk_sing (e : Fin 3) :
    counterexampleDualityFinite.rk {e} = 1 := by
  dsimp only [counterexampleDualityFinite]
  rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk]
  fin_cases e <;> simp [Set.ncard_singleton]

private lemma counterexampleDualityFinite_rk_pair12 :
    counterexampleDualityFinite.rk ({1, 2} : Set (Fin 3)) = 1 := by
  dsimp only [counterexampleDualityFinite]
  rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk]
  have hi0 : (({1, 2} : Set (Fin 3)) ∩ {0}) = ∅ := by ext x; fin_cases x <;> simp
  rw [hi0, Set.inter_self, Set.ncard_empty, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]; decide

private lemma counterexampleDualityFinite_rk_sdiff_sing (e : Fin 3) :
    counterexampleDualityFinite.rk (counterexampleDualityFinite.E \ {e}) =
      if e = 0 then 1 else 2 := by
  rw [counterexampleDualityFinite_ground]
  rcases e with ⟨_ | _ | _ | n, hn⟩
  · have hs : (Set.univ : Set (Fin 3)) \ {⟨0, hn⟩} = {1, 2} := by ext x; fin_cases x <;> simp
    rw [hs, counterexampleDualityFinite_rk_pair12]; rfl
  · have hs : (Set.univ : Set (Fin 3)) \ {⟨1, hn⟩} = {0, 2} := by ext x; fin_cases x <;> simp
    rw [hs]; dsimp only [counterexampleDualityFinite]
    rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk]
    have hi0 : (({0, 2} : Set (Fin 3)) ∩ {0}) = {0} := by ext x; fin_cases x <;> simp
    have hi12 : (({0, 2} : Set (Fin 3)) ∩ {1, 2}) = {2} := by ext x; fin_cases x <;> simp
    rw [hi0, hi12, Set.ncard_singleton, Set.ncard_singleton]; simp
  · have hs : (Set.univ : Set (Fin 3)) \ {⟨2, hn⟩} = {0, 1} := by ext x; fin_cases x <;> simp
    rw [hs]; dsimp only [counterexampleDualityFinite]
    rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk]
    have hi0 : (({0, 1} : Set (Fin 3)) ∩ {0}) = {0} := by ext x; fin_cases x <;> simp
    have hi12 : (({0, 1} : Set (Fin 3)) ∩ {1, 2}) = {1} := by ext x; fin_cases x <;> simp
    rw [hi0, hi12, Set.ncard_singleton, Set.ncard_singleton]; simp
  · omega

private lemma counterexampleDualityFinite_dual_rk_sing (e : Fin 3) :
    counterexampleDualityFinite.dual.rk {e} = if e = 0 then 0 else 1 := by
  have he : e ∈ counterexampleDualityFinite.E := by simp [counterexampleDualityFinite_ground]
  rw [counterexampleDualityFinite.dual_rk_singleton he,
    counterexampleDualityFinite_rk_sdiff_sing, counterexampleDualityFinite_rk_sing,
    counterexampleDualityFinite_r]
  fin_cases e <;> rfl

private lemma counterexampleDualityFinite_excess_dual :
    excess counterexampleDualityFinite.dual = 1 := by
  have hto3 : ∀ P : Polymatroid (Fin 3), P.E = Set.univ →
      P.finite_ground.toFinset = {0, 1, 2} := fun P hE ↦ by
    ext x; rw [P.finite_ground.mem_toFinset, hE]; fin_cases x <;> simp
  have hex : excess counterexampleDualityFinite = 1 := by
    rw [excess_def, counterexampleDualityFinite_r, hto3 _ counterexampleDualityFinite_ground,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      counterexampleDualityFinite_rk_sing 0, counterexampleDualityFinite_rk_sing 1,
      counterexampleDualityFinite_rk_sing 2]; decide
  have hdual_r : counterexampleDualityFinite.dual.r = 1 := by rw [← excess_eq_dual_r, hex]
  have hdual_E : counterexampleDualityFinite.dual.E = Set.univ := by
    rw [Polymatroid.dual_ground, counterexampleDualityFinite_ground]
  rw [excess_def, hdual_r, hto3 _ hdual_E, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), counterexampleDualityFinite_dual_rk_sing 0,
    counterexampleDualityFinite_dual_rk_sing 1, counterexampleDualityFinite_dual_rk_sing 2]; rfl

/-- **Disproof of Proposition `\ref{P+P*}` (i) second half (`L284`) with finite invariants**. -/
theorem counterexampleDualityFinite_fails_rCut_eq_rPrimeCut :
    1 ≤ counterexampleDualityFinite.r ∧
      1 ≤ excess counterexampleDualityFinite.dual ∧
      eRCut counterexampleDualityFinite 1 = 1 ∧
      eRPrimeCut counterexampleDualityFinite.dual 1 = 2 ∧
      rCut counterexampleDualityFinite 1 = 1 ∧
      rPrimeCut counterexampleDualityFinite.dual 1 = 2 ∧
      rCut counterexampleDualityFinite 1 ≠ rPrimeCut counterexampleDualityFinite.dual 1 := by
  have hr : counterexampleDualityFinite.r = 2 := counterexampleDualityFinite_r
  have hex_d : excess counterexampleDualityFinite.dual = 1 :=
    counterexampleDualityFinite_excess_dual
  have hcut_le : eRCut counterexampleDualityFinite 1 ≤ (1 : ℕ) := by
    refine eRCut_le_iff.mpr
      ⟨{1, 2}, by rw [counterexampleDualityFinite_ground]; exact Set.subset_univ _, ?_, ?_⟩
    · rw [counterexampleDualityFinite_rk_pair12, hr]
    · have hsdiff : counterexampleDualityFinite.E \ ({1, 2} : Set (Fin 3)) = {0} := by
        rw [counterexampleDualityFinite_ground]; ext x; fin_cases x <;> simp
      rw [hsdiff, Set.ncard_singleton]
  have hle_cut : ((1 : ℕ) : ℕ∞) ≤ eRCut counterexampleDualityFinite 1 := by
    refine le_eRCut_iff.mpr fun F _ hrk ↦ ?_
    have hne : F ≠ Set.univ := fun hF ↦ by
      rw [hF, ← counterexampleDualityFinite_ground, Polymatroid.rk_ground] at hrk; omega
    obtain ⟨x, hx⟩ : (counterexampleDualityFinite.E \ F).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty, counterexampleDualityFinite_ground]
        at hemp
      exact hne (Set.Subset.antisymm (Set.subset_univ F) hemp)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  have her : eRCut counterexampleDualityFinite 1 = 1 := le_antisymm hcut_le hle_cut
  have hrc : rCut counterexampleDualityFinite 1 = 1 :=
    Nat.cast_injective ((coe_rCut_of_le (by omega : 1 ≤ counterexampleDualityFinite.r)).trans her)
  have h1_lt : ((1 : ℕ) : ℕ∞) < eRPrimeCut counterexampleDualityFinite.dual 1 := by
    refine lt_eRPrimeCut_iff.mpr fun F _ hcard ↦ ?_
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨e, hFe⟩
    rcases Finset.subset_singleton_iff.mp hFe with rfl | rfl <;> simp
  have hcutp_le : eRPrimeCut counterexampleDualityFinite.dual 1 ≤ (2 : ℕ) := by
    refine eRPrimeCut_le_iff.mpr ⟨{1, 2},
      by rw [Polymatroid.dual_ground, counterexampleDualityFinite_ground]; exact subset_univ _,
      ?_, by decide⟩
    have hsdiff : counterexampleDualityFinite.E \ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) =
        {0} := by rw [counterexampleDualityFinite_ground]; ext x; fin_cases x <;> simp
    have hdual_rk : counterexampleDualityFinite.dual.rk
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) = 1 := by
      have h := counterexampleDualityFinite.dual_rk_finset_add_r (S := {1, 2})
        (by rw [counterexampleDualityFinite_ground]; exact Set.subset_univ _)
      rw [hsdiff, counterexampleDualityFinite_rk_sing 0, hr,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        counterexampleDualityFinite_rk_sing 1, counterexampleDualityFinite_rk_sing 2] at h; omega
    rw [hdual_rk, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      counterexampleDualityFinite_dual_rk_sing 1, counterexampleDualityFinite_dual_rk_sing 2]; rfl
  have herp : eRPrimeCut counterexampleDualityFinite.dual 1 = 2 :=
    le_antisymm hcutp_le (Order.add_one_le_of_lt h1_lt)
  have hrp : rPrimeCut counterexampleDualityFinite.dual 1 = 2 := Nat.cast_injective
    ((coe_rPrimeCut_of_le (by omega : 1 ≤ excess counterexampleDualityFinite.dual)).trans herp)
  exact ⟨by omega, by omega, her, herp, hrc, hrp, by omega⟩

end DualityFailure

/-! ### 2. Remark `L411` Matroid Loop Discrepancies -/

section MatroidLoopDiscrepancy

/-- Two-loop matroid `U_{0,2}` on `Fin 2`. -/
noncomputable def loopyTwoMatroid : Matroid (Fin 2) :=
  Matroid.loopyOn (Set.univ : Set (Fin 2))

private instance instFiniteLoopyTwoMatroid : loopyTwoMatroid.Finite :=
  Matroid.Finite.loopyOn_finite Set.finite_univ

private lemma circuitsOfCard_one_eq_empty {α : Type*} (P : Polymatroid α) :
    circuitsOfCard P 1 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
  obtain ⟨hcirc, hcard⟩ := mem_circuitsOfCard_iff.mp hC
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [isCircuit_finset_iff] at hcirc; simp at hcirc

/-- **Disproof of Remark `L411` (`C_j(P(M)) = C_j(M)` and `r'_2(P(M)) = f'_2(M)`) on `U_{0,2}`**. -/
theorem loopyTwoMatroid_fails_circuits_and_rPrimeCut :
    loopyTwoMatroid.IsCircuit ({0} : Set (Fin 2)) ∧
      (circuitsOfCard (Polymatroid.ofMatroid loopyTwoMatroid) 1).card = 0 ∧
      (∃ F : Finset (Fin 2), (F : Set (Fin 2)) ⊆ loopyTwoMatroid.E ∧
        loopyTwoMatroid.rk (F : Set (Fin 2)) + 2 ≤ F.card ∧ F.card = 2) ∧
      eRPrimeCut (Polymatroid.ofMatroid loopyTwoMatroid) 2 = ⊤ := by
  have hloop : loopyTwoMatroid.IsLoop 0 := Matroid.loopyOn_isLoop_iff.mpr (Set.mem_univ 0)
  have hrk_all : ∀ S : Set (Fin 2), loopyTwoMatroid.rk S = 0 := fun S ↦ by
    have h0 : loopyTwoMatroid.eRk S = 0 :=
      (Matroid.eRk_eq_zero_iff (by simp [loopyTwoMatroid])).mpr fun e _ ↦
        Matroid.loopyOn_isLoop_iff.mpr (Set.mem_univ e)
    rw [Matroid.rk_def, h0]; rfl
  have hex : excess (Polymatroid.ofMatroid loopyTwoMatroid) = 0 := by
    rw [excess_def, Polymatroid.r_def]; simp [Polymatroid.ofMatroid_rk, hrk_all]
  refine ⟨hloop.isCircuit, by rw [circuitsOfCard_one_eq_empty, Finset.card_empty], ?_,
    eRPrimeCut_eq_top_iff.mpr (by rw [hex]; omega)⟩
  refine ⟨Finset.univ, Set.subset_univ _, ?_, by decide⟩; rw [hrk_all]; decide

private lemma disjoint_pair_triple_fin5 :
    Disjoint ({0, 1} : Set (Fin 5)) ({2, 3, 4} : Set (Fin 5)) := by
  rw [Set.disjoint_left]; intro x hx01 hx234; fin_cases x <;> simp at hx01 hx234

private noncomputable def twoLoopsPlusParallelThreePoly : Polymatroid (Fin 5) :=
  (Polymatroid.uniformOn ({0, 1} : Set (Fin 5)) ((Set.finite_singleton 1).insert 0) 1 0).disjointSum
    (Polymatroid.uniformOn ({2, 3, 4} : Set (Fin 5))
      (((Set.finite_singleton 4).insert 3).insert 2) 1 1)
    (by rw [Polymatroid.uniformOn_ground, Polymatroid.uniformOn_ground]
        exact disjoint_pair_triple_fin5)

private lemma twoLoopsPlusParallelThreePoly_isOne :
    twoLoopsPlusParallelThreePoly.IsKPolymatroid 1 :=
  Polymatroid.IsKPolymatroid.disjointSum
    (Polymatroid.uniformOn_isKPolymatroid _ _ 1 0)
    (Polymatroid.uniformOn_isKPolymatroid _ _ 1 1) _

/-- Matroid `U_{0,2} ⊕ U_{1,3}` on `Fin 5` (two loops `0, 1` plus three parallel nonloops). -/
noncomputable def twoLoopsPlusParallelThreeMatroid : Matroid (Fin 5) :=
  twoLoopsPlusParallelThreePoly.toMatroid twoLoopsPlusParallelThreePoly_isOne

private instance instFiniteTwoLoopsPlusParallelThreeMatroid :
    twoLoopsPlusParallelThreeMatroid.Finite :=
  Polymatroid.instFiniteToMatroid _ _

private lemma twoLoopsPlusParallelThreePoly_ground :
    twoLoopsPlusParallelThreePoly.E = Set.univ := by
  ext x; dsimp only [twoLoopsPlusParallelThreePoly]
  rw [Polymatroid.disjointSum_ground, Polymatroid.uniformOn_ground, Polymatroid.uniformOn_ground]
  fin_cases x <;> simp

private lemma twoLoopsPlusParallelThreePoly_rk_of_disjoint {S : Set (Fin 5)}
    (hd : Disjoint S {2, 3, 4}) : twoLoopsPlusParallelThreePoly.rk S = 0 := by
  dsimp only [twoLoopsPlusParallelThreePoly]
  rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk,
    Set.disjoint_iff_inter_eq_empty.mp hd, Set.ncard_empty]; simp

private lemma twoLoopsPlusParallelThreePoly_rk_of_not_disjoint {S : Set (Fin 5)}
    (hx : ∃ x ∈ S, x ∈ ({2, 3, 4} : Set (Fin 5))) : twoLoopsPlusParallelThreePoly.rk S = 1 := by
  dsimp only [twoLoopsPlusParallelThreePoly]
  rw [Polymatroid.disjointSum_rk, Polymatroid.uniformOn_rk, Polymatroid.uniformOn_rk]
  have hpos : 1 ≤ (S ∩ ({2, 3, 4} : Set (Fin 5))).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hx
  simp; omega

private lemma twoLoopsPlusParallelThreePoly_r : twoLoopsPlusParallelThreePoly.r = 1 := by
  rw [Polymatroid.r_def, twoLoopsPlusParallelThreePoly_ground]
  exact twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨2, Set.mem_univ 2, by simp⟩

private lemma twoLoopsPlusParallelThreePoly_rk_sing_le_one (x : Fin 5) :
    twoLoopsPlusParallelThreePoly.rk {x} ≤ 1 := by
  rcases x with ⟨_ | _ | _ | _ | _ | n, hn⟩
  · exact le_of_eq_of_le (twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp)) (by decide)
  · exact le_of_eq_of_le (twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp)) (by decide)
  · exact le_of_eq (twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨_, rfl, by simp⟩)
  · exact le_of_eq (twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨_, rfl, by simp⟩)
  · exact le_of_eq (twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨_, rfl, by simp⟩)
  · omega

/-- **Finite-`r'_2` disproof of Remark `L411` on `U_{0,2} ⊕ U_{1,3}` (`Fin 5`)**. -/
theorem twoLoopsPlusParallelThreeMatroid_fails_circuits_and_rPrimeCut :
    twoLoopsPlusParallelThreeMatroid.IsCircuit ({0} : Set (Fin 5)) ∧
      (circuitsOfCard (Polymatroid.ofMatroid twoLoopsPlusParallelThreeMatroid) 1).card = 0 ∧
      (∃ F : Finset (Fin 5), (F : Set (Fin 5)) ⊆ twoLoopsPlusParallelThreeMatroid.E ∧
        twoLoopsPlusParallelThreeMatroid.rk (F : Set (Fin 5)) + 2 ≤ F.card ∧ F.card = 2) ∧
      eRPrimeCut (Polymatroid.ofMatroid twoLoopsPlusParallelThreeMatroid) 2 = 3 ∧
      rPrimeCut (Polymatroid.ofMatroid twoLoopsPlusParallelThreeMatroid) 2 = 3 := by
  have hof : Polymatroid.ofMatroid twoLoopsPlusParallelThreeMatroid =
      twoLoopsPlusParallelThreePoly := Polymatroid.ofMatroid_toMatroid _ _
  have h0E : (0 : Fin 5) ∈ twoLoopsPlusParallelThreeMatroid.E := by
    rw [twoLoopsPlusParallelThreeMatroid, Polymatroid.toMatroid_ground,
      twoLoopsPlusParallelThreePoly_ground]; exact Set.mem_univ 0
  have hnot_indep : ¬ twoLoopsPlusParallelThreeMatroid.Indep ({0} : Set (Fin 5)) := fun hind ↦ by
    have hr := hind.rk_eq_ncard
    rw [twoLoopsPlusParallelThreeMatroid, Polymatroid.toMatroid_rk,
      twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp), Set.ncard_singleton] at hr; omega
  have hloop : twoLoopsPlusParallelThreeMatroid.IsLoop 0 :=
    (twoLoopsPlusParallelThreeMatroid.singleton_not_indep h0E).mp hnot_indep
  have hf2 : ∃ F : Finset (Fin 5), (F : Set (Fin 5)) ⊆ twoLoopsPlusParallelThreeMatroid.E ∧
      twoLoopsPlusParallelThreeMatroid.rk (F : Set (Fin 5)) + 2 ≤ F.card ∧ F.card = 2 := by
    refine ⟨{0, 1}, ?_, ?_, by decide⟩
    · rw [twoLoopsPlusParallelThreeMatroid, Polymatroid.toMatroid_ground,
        twoLoopsPlusParallelThreePoly_ground]; exact Set.subset_univ _
    · rw [twoLoopsPlusParallelThreeMatroid, Polymatroid.toMatroid_rk, Finset.coe_pair,
        twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp)]; decide
  rw [hof]
  have her_le : eRPrimeCut twoLoopsPlusParallelThreePoly 2 ≤ (3 : ℕ) := by
    refine eRPrimeCut_le_iff.mpr ⟨{2, 3, 4}, ?_, ?_, by decide⟩
    · rw [twoLoopsPlusParallelThreePoly_ground]; exact Set.subset_univ _
    · have hrk_le : twoLoopsPlusParallelThreePoly.rk
          (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) ≤ 1 :=
        twoLoopsPlusParallelThreePoly_r ▸ twoLoopsPlusParallelThreePoly.rk_le_r _
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨2, Set.mem_singleton 2, by simp⟩,
        twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨3, Set.mem_singleton 3, by simp⟩,
        twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨4, Set.mem_singleton 4, by simp⟩]; omega
  have h2_lt : ((2 : ℕ) : ℕ∞) < eRPrimeCut twoLoopsPlusParallelThreePoly 2 := by
    refine lt_eRPrimeCut_iff.mpr fun F _ hcard ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | ⟨y, hyF⟩
    · simp
    · by_cases hy_loop : y = 0 ∨ y = 1
      · have hrk_y : twoLoopsPlusParallelThreePoly.rk {y} = 0 :=
          twoLoopsPlusParallelThreePoly_rk_of_disjoint (by rcases hy_loop with rfl | rfl <;> simp)
        have hle := Finset.sum_le_sum (s := F.erase y) fun x _ ↦
          twoLoopsPlusParallelThreePoly_rk_sing_le_one x
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hyF] at hle
        rw [← Finset.add_sum_erase F _ hyF, hrk_y, zero_add]; omega
      · have hy234 : y ∈ ({2, 3, 4} : Set (Fin 5)) := by fin_cases y <;> simp at hy_loop ⊢
        have hrk_pos : 1 ≤ twoLoopsPlusParallelThreePoly.rk (F : Set (Fin 5)) := by
          rw [twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨y, Finset.mem_coe.mpr hyF, hy234⟩]
        have hle := Finset.sum_le_sum (s := F) fun x _ ↦
          twoLoopsPlusParallelThreePoly_rk_sing_le_one x
        rw [Finset.sum_const, smul_eq_mul, mul_one] at hle; omega
  have her : eRPrimeCut twoLoopsPlusParallelThreePoly 2 = 3 :=
    le_antisymm her_le (Order.add_one_le_of_lt h2_lt)
  have hex : 2 ≤ excess twoLoopsPlusParallelThreePoly := by
    have hadd := excess_add_r twoLoopsPlusParallelThreePoly
    have hto : twoLoopsPlusParallelThreePoly.finite_ground.toFinset = {0, 1, 2, 3, 4} := by
      ext x; rw [twoLoopsPlusParallelThreePoly.finite_ground.mem_toFinset,
        twoLoopsPlusParallelThreePoly_ground]; fin_cases x <;> simp
    rw [twoLoopsPlusParallelThreePoly_r, hto, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp),
      twoLoopsPlusParallelThreePoly_rk_of_disjoint (by simp),
      twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨2, rfl, by simp⟩,
      twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨3, rfl, by simp⟩,
      twoLoopsPlusParallelThreePoly_rk_of_not_disjoint ⟨4, rfl, by simp⟩] at hadd; omega
  have hrp : rPrimeCut twoLoopsPlusParallelThreePoly 2 = 3 :=
    Nat.cast_injective ((coe_rPrimeCut_of_le hex).trans her)
  exact ⟨hloop.isCircuit, by rw [circuitsOfCard_one_eq_empty, Finset.card_empty], hf2, her, hrp⟩

end MatroidLoopDiscrepancy

/-! ### 3. Remarks `L412` and `L442` Non-Unit Step Jump `iff` Failures -/

section NonUnitStepFailures

/-- The uniform `(2, 4)`-polymatroid `2 * U_{2,2}` on `Fin 2` (`rk S = 2 * |S|`). -/
noncomputable def twoUniformTwoPolymatroid : Polymatroid (Fin 2) :=
  Polymatroid.uniformOn Set.univ Set.finite_univ 2 4

private lemma twoUniformTwoPolymatroid_rk (S : Set (Fin 2)) :
    twoUniformTwoPolymatroid.rk S = 2 * S.ncard := by
  rw [twoUniformTwoPolymatroid, Polymatroid.uniformOn_rk_of_subset _ _ _ (Set.subset_univ S)]
  have hle := card_fin2_le_two S; omega

private lemma twoUniformTwoPolymatroid_r : twoUniformTwoPolymatroid.r = 4 := by
  rw [Polymatroid.r_def, twoUniformTwoPolymatroid_rk, twoUniformTwoPolymatroid,
    Polymatroid.uniformOn_ground, Set.ncard_univ, Nat.card_fin]

/-- **Disproof of Remark `L412` on `2 * U_{2,2}` (`Fin 2`, `k = 1`)**. -/
theorem twoUniformTwoPolymatroid_fails_remark_L412 :
    (∀ j ≤ 1, (hyperplanesOfCorank twoUniformTwoPolymatroid j).card = 0) ∧
      (∃ J : Set (Fin 2), J ⊆ twoUniformTwoPolymatroid.E ∧ J.ncard = 1 ∧
        twoUniformTwoPolymatroid.rk (twoUniformTwoPolymatroid.E \ J) ≠
          twoUniformTwoPolymatroid.r) ∧
      twoUniformTwoPolymatroid.toBasePolymatroid.exteriorPoly.coeff 1 ≠
        (Nat.choose (twoUniformTwoPolymatroid.r + 1 - 1) 1 : ℤ) := by
  have hr : twoUniformTwoPolymatroid.r = 4 := twoUniformTwoPolymatroid_r
  have hH_empty : ∀ j : ℕ, hyperplanesOfCorank twoUniformTwoPolymatroid j = ∅ := fun j ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]; intro H hH
    obtain ⟨_, _, hrk, _⟩ := mem_hyperplanesOfCorank_iff.mp hH
    rw [twoUniformTwoPolymatroid_rk, hr] at hrk; omega
  have hE_to : twoUniformTwoPolymatroid.toBasePolymatroid.E = Finset.univ := by
    ext x; simp [twoUniformTwoPolymatroid]
  have hcoeff1 : twoUniformTwoPolymatroid.toBasePolymatroid.exteriorPoly.coeff 1 = 0 := by
    rw [BasePolymatroid.coeff_one_exteriorPoly (by rw [hE_to]; exact Finset.univ_nonempty), hE_to]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hs0 : ((({0, 1} : Finset (Fin 2)) \ {0} : Finset (Fin 2)) : Set (Fin 2)) = {1} := by
      ext x; fin_cases x <;> simp
    have hs1 : ((({0, 1} : Finset (Fin 2)) \ {1} : Finset (Fin 2)) : Set (Fin 2)) = {0} := by
      ext x; fin_cases x <;> simp
    rw [huniv, Finset.sum_pair (by decide), Polymatroid.toBasePolymatroid_rk,
      Polymatroid.toBasePolymatroid_rk, Polymatroid.toBasePolymatroid_rk, Finset.coe_pair, hs0,
      hs1, twoUniformTwoPolymatroid_rk, twoUniformTwoPolymatroid_rk, twoUniformTwoPolymatroid_rk,
      Set.ncard_singleton, Set.ncard_singleton, Set.ncard_pair (by decide)]; decide
  refine ⟨fun j _ ↦ by rw [hH_empty j, Finset.card_empty], ?_, ?_⟩
  · refine ⟨{0}, Set.subset_univ _, Set.ncard_singleton 0, ?_⟩
    have hs : twoUniformTwoPolymatroid.E \ ({0} : Set (Fin 2)) = {1} := by
      ext x; fin_cases x <;> simp [twoUniformTwoPolymatroid]
    rw [hs, twoUniformTwoPolymatroid_rk, Set.ncard_singleton, hr]; omega
  · rw [hcoeff1, hr]; decide

/-- The uniform `(2, 2)`-polymatroid `2 * U_{1,3}` on `Fin 3`. -/
noncomputable def twoUniformOneThreePolymatroid : Polymatroid (Fin 3) :=
  Polymatroid.uniformOn Set.univ Set.finite_univ 2 2

private lemma twoUniformOneThreePolymatroid_rk_of_nonempty {S : Set (Fin 3)} (hS : S.Nonempty) :
    twoUniformOneThreePolymatroid.rk S = 2 := by
  rw [twoUniformOneThreePolymatroid, Polymatroid.uniformOn_rk_of_subset _ _ _ (Set.subset_univ S)]
  have hpos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS; omega

private lemma twoUniformOneThreePolymatroid_r : twoUniformOneThreePolymatroid.r = 2 := by
  rw [Polymatroid.r_def, twoUniformOneThreePolymatroid, Polymatroid.uniformOn_ground]
  exact twoUniformOneThreePolymatroid_rk_of_nonempty ⟨0, Set.mem_univ 0⟩

/-- **Disproof of Remark `L442` and unguarded Corollary `\ref{connected-interior}` (`L444`)**. -/
theorem twoUniformOneThreePolymatroid_fails_remark_L442 :
    2 ≤ twoUniformOneThreePolymatroid.E.ncard - 1 ∧
      (∀ j ≤ 2, (circuitsOfCard twoUniformOneThreePolymatroid j).card = 0) ∧
      (∃ J : Finset (Fin 3), (J : Set (Fin 3)) ⊆ twoUniformOneThreePolymatroid.E ∧
        J.card = 2 ∧
        ∑ e ∈ J, twoUniformOneThreePolymatroid.rk {e} ≠
          twoUniformOneThreePolymatroid.rk (J : Set (Fin 3))) ∧
      twoUniformOneThreePolymatroid.toBasePolymatroid.interiorPoly.coeff 2 ≠
        (Nat.choose (excess twoUniformOneThreePolymatroid + 2 - 1) 2 : ℤ) := by
  have hr : twoUniformOneThreePolymatroid.r = 2 := twoUniformOneThreePolymatroid_r
  have hE_ncard : twoUniformOneThreePolymatroid.E.ncard = 3 := by
    change (Set.univ : Set (Fin 3)).ncard = 3; rw [Set.ncard_univ, Nat.card_fin]
  have hC_empty : ∀ j : ℕ, circuitsOfCard twoUniformOneThreePolymatroid j = ∅ := fun j ↦ by
    classical
    rw [Finset.eq_empty_iff_forall_notMem]; intro C hC
    obtain ⟨hcirc, _⟩ := mem_circuitsOfCard_iff.mp hC
    rw [isCircuit_finset_iff] at hcirc
    rcases C.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · simp at hcirc
    · have hrkC : twoUniformOneThreePolymatroid.rk (C : Set (Fin 3)) = 2 :=
        twoUniformOneThreePolymatroid_rk_of_nonempty ⟨e₀, Finset.mem_coe.mpr he₀⟩
      have hcongr : ∑ i ∈ C, twoUniformOneThreePolymatroid.rk {i} = ∑ _ ∈ C, 2 :=
        Finset.sum_congr rfl fun i _ ↦
          twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty i)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm] at hcirc; have h1 := hcirc.2.1; omega
  have hex : excess twoUniformOneThreePolymatroid = 4 := by
    rw [excess_def, hr]
    have hto : twoUniformOneThreePolymatroid.finite_ground.toFinset = {0, 1, 2} := by
      ext x; rw [twoUniformOneThreePolymatroid.finite_ground.mem_toFinset]
      fin_cases x <;> simp [twoUniformOneThreePolymatroid]
    rw [hto, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty 0),
      twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty 1),
      twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty 2)]; decide
  let B := twoUniformOneThreePolymatroid.toBasePolymatroid
  have hBE : B.E = Finset.univ := by ext x; simp [B, twoUniformOneThreePolymatroid]
  have hBrk : ∀ I : Finset (Fin 3), I ⊆ B.E → I.Nonempty → B.rk I = 2 := fun I _ ⟨x, hx⟩ ↦ by
    rw [Polymatroid.toBasePolymatroid_rk,
      twoUniformOneThreePolymatroid_rk_of_nonempty ⟨x, Finset.mem_coe.mpr hx⟩]; rfl
  have hBE_rk : B.rk B.E = 2 :=
    hBrk B.E Finset.Subset.rfl (by rw [hBE]; exact Finset.univ_nonempty)
  have hB_eq : B = BasePolymatroid.uniformTop B.E 2 (by omega) :=
    (BasePolymatroid.eq_uniformTop_of_rk_eq_ground (by omega) fun I hI hne ↦ by
      rw [hBrk I hI hne, hBE_rk]).trans (by congr 1)
  have hneg_cards : ((-B).basesFinset.card : ℤ) = 6 := by
    rw [BasePolymatroid.neg_basesFinset, Finset.card_map, hB_eq,
      BasePolymatroid.card_uniformTop_basesFinset (by omega)
        (by rw [hBE]; exact Finset.univ_nonempty), hBE]
    have hc : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [hc]; decide
  have hneg_c1 : (-B).exteriorPoly.coeff 1 = 4 := by
    have hnegE : (-B).E = Finset.univ := by rw [BasePolymatroid.neg_E, hBE]
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hrk_sdiff (e : Fin 3) : (-B).rk ({0, 1, 2} \ {e}) = 0 := by
      rw [← huniv, BasePolymatroid.neg_rk_of_subset B (by rw [hBE]; exact Finset.subset_univ _),
        hBE]
      have hss : (Finset.univ : Finset (Fin 3)) \ (Finset.univ \ {e}) = {e} := by
        ext x; fin_cases e <;> fin_cases x <;> simp
      rw [hss, hBrk {e} (by rw [hBE]; exact Finset.subset_univ _) (Finset.singleton_nonempty e),
        ← hBE, hBE_rk, sub_self]
    have hrk_top : (-B).rk Finset.univ = -2 := by
      rw [BasePolymatroid.neg_rk_of_subset B (by rw [hBE]), hBE, Finset.sdiff_self,
        B.rk_empty, ← hBE, hBE_rk]; rfl
    rw [BasePolymatroid.coeff_one_exteriorPoly (by rw [hnegE]; exact Finset.univ_nonempty), hnegE,
      hrk_top, huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hrk_sdiff 0, hrk_sdiff 1, hrk_sdiff 2]; decide
  have hneg_deg : (-B).exteriorPoly.natDegree ≤ 2 := by
    have h := (-B).natDegree_exteriorPoly_le; rw [BasePolymatroid.neg_E, hBE] at h
    have hc : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    omega
  have heval1 : (-B).exteriorPoly.eval 1 =
      (-B).exteriorPoly.coeff 0 + (-B).exteriorPoly.coeff 1 + (-B).exteriorPoly.coeff 2 := by
    rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega), Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [add_assoc]
  have hcoeff2 : B.interiorPoly.coeff 2 = 1 := by
    rw [← BasePolymatroid.neg_exteriorPoly]
    have h0 := BasePolymatroid.coeff_zero_exteriorPoly (-B)
    have hev := BasePolymatroid.eval_one_exteriorPoly (-B); omega
  refine ⟨by omega, fun j _ ↦ by rw [hC_empty j, Finset.card_empty], ?_, ?_⟩
  · refine ⟨{0, 1}, Set.subset_univ _, by decide, ?_⟩
    rw [Finset.sum_pair (by decide),
      twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty 0),
      twoUniformOneThreePolymatroid_rk_of_nonempty (Set.singleton_nonempty 1),
      Finset.coe_pair, twoUniformOneThreePolymatroid_rk_of_nonempty ⟨0, by simp⟩]; decide
  · change B.interiorPoly.coeff 2 ≠ _; rw [hcoeff2, hex]; decide

end NonUnitStepFailures

/-! ### 4. Hypergraphical Corollary Errata (`L424–431` and `L449–451`) -/

section HypergraphicalErrata

private lemma leviGraph_walk_parity {V E : Type*} (H : MultiHypergraph V E) :
    ∀ {a b : H.verts ⊕ H.edges} (w : H.leviGraph.Walk a b),
      ((match a with | Sum.inl _ => 0 | Sum.inr _ => 1) + w.length) % 2 =
        (match b with | Sum.inl _ => 0 | Sum.inr _ => 1) % 2
  | a, _, .nil => by cases a <;> simp
  | a, b, @SimpleGraph.Walk.cons _ _ _ c _ hadj rest => by
    have ih := leviGraph_walk_parity H rest
    rw [SimpleGraph.Walk.length_cons]
    cases a <;> cases c <;> simp at hadj
    · cases b <;> simp at ih ⊢ <;> omega
    · cases b <;> simp at ih ⊢ <;> omega

/-- **Disproof of the `g` formula and binomial shifts in `L425`, `L429`, and `L450` on
`K_{2,3}`**. -/
theorem completeTwoThree_fails_hypergraphical_corollaries :
    ((∑ e ∈ MultiHypergraph.completeTwoThree.edges,
        #(MultiHypergraph.completeTwoThree.inc e)) -
      #MultiHypergraph.completeTwoThree.edges -
      #MultiHypergraph.completeTwoThree.verts = 1) ∧
      excess MultiHypergraph.completeTwoThree.toPolymatroid = 2 ∧
      (2 * 1 + 2 : ℕ∞) ≤ MultiHypergraph.completeTwoThree.leviGraph.egirth ∧
      MultiHypergraph.completeTwoThree.interiorPoly.coeff 1 = 2 ∧
      (Nat.choose (1 + 1 - 2) 1 : ℤ) = 0 ∧
      (Nat.choose (6 - 3 - 2 + 1 - 2) 1 : ℤ) = 0 := by
  let H := MultiHypergraph.completeTwoThree
  have hsum_deg : ∑ e ∈ H.edges, #(H.inc e) = 6 := by decide
  have hE_card : #H.edges = 3 := by decide
  have hV_card : #H.verts = 2 := by decide
  have hconn : H.edgeCompCount (H.edges : Set (Fin 3)) = 1 := by
    rw [MultiHypergraph.edgeCompCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one]
    refine ⟨⟨0, Finset.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have he0 : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) ∈
        (H.edgeSub (H.edges : Set (Fin 3))).edgeSet := by
      rw [MultiHypergraph.edgeSub_edgeSet]; exact ⟨0, ⟨Finset.mem_univ 0, Finset.mem_univ 0⟩, rfl⟩
    exact Hypergraph.VertReachable.of_mem_edgeSet he0
      (Finset.mem_coe.mpr (Finset.mem_univ u)) (Finset.mem_coe.mpr (Finset.mem_univ v))
  have hPr : H.toPolymatroid.r = 1 := by rw [H.toPolymatroid_r, hV_card, hconn]
  have hex : excess H.toPolymatroid = 2 := by
    rw [excess_def, hPr]
    have hto : H.toPolymatroid.finite_ground.toFinset = H.edges := by ext e; simp [H]
    have hcongr : ∑ i ∈ H.edges, H.toPolymatroid.rk {i} = ∑ _ ∈ H.edges, 1 :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [H.toPolymatroid_rk_singleton_of_mem he, MultiHypergraph.completeTwoThree_inc]; decide
    rw [hto, hcongr, Finset.sum_const, hE_card]; rfl
  have hegirth : ((2 * 1 + 2 : ℕ) : ℕ∞) ≤ H.leviGraph.egirth := by
    rw [SimpleGraph.le_egirth]; intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have heven := leviGraph_walk_parity H w
    cases a <;> simp at heven <;> exact Nat.cast_le.mpr (by omega)
  have hcoeff1 : H.interiorPoly.coeff 1 = 2 := by
    dsimp only [H]; rw [MultiHypergraph.interiorPoly_completeTwoThree]; simp [Polynomial.coeff_one]
  refine ⟨?_, hex, hegirth, hcoeff1, by decide, by decide⟩
  change (∑ e ∈ H.edges, #(H.inc e)) - #H.edges - #H.verts = 1; omega

/-- The `4`-vertex, `2`-edge hypergraph `H₄` on `Fin 4` with `e₀ = {0, 1}` and `e₁ = {1, 2, 3}`. -/
def fourVertexTwoEdgeHypergraph : MultiHypergraph (Fin 4) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := if e = 0 then {0, 1} else {1, 2, 3}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Active vertex set `\bigcup_{e ∈ S} H.inc e` of a hyperedge subset `S`. -/
def activeVerts {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (S : Finset E) :
    Finset V :=
  S.biUnion H.inc

/-- The vertex-deleting induced bipartite graph `Bip H|_S` of `L150` on `\bigcup S ⊕ S`. -/
def vertexDeletedBipGraph {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (S : Finset E) :
    SimpleGraph (activeVerts H S ⊕ S) where
  Adj
    | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => (v : V) ∈ H.inc (e : E)
    | _, _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a ↦ by cases a <;> exact id⟩

/-- **Disproof of the vertex-deleting `Bip H|_{E \ H'}` definition in `L425` (`r_2(H)` and
`H_j(H)`)**. -/
theorem fourVertexTwoEdgeHypergraph_fails_vertexDeletedBip :
    fourVertexTwoEdgeHypergraph.edgeCompCount (Set.univ : Set (Fin 2)) = 1 ∧
      fourVertexTwoEdgeHypergraph.edgeCompCount ({1} : Set (Fin 2)) = 2 ∧
      (vertexDeletedBipGraph fourVertexTwoEdgeHypergraph {1}).Connected ∧
      fourVertexTwoEdgeHypergraph.edgeCompCount (∅ : Set (Fin 2)) = 4 ∧
      IsEmpty ((activeVerts fourVertexTwoEdgeHypergraph ∅) ⊕ (∅ : Finset (Fin 2))) := by
  let H := fourVertexTwoEdgeHypergraph
  have he0 : (({0, 1} : Set (Fin 4))) ∈ (H.edgeSub (Set.univ : Set (Fin 2))).edgeSet := by
    rw [MultiHypergraph.edgeSub_edgeSet]; refine ⟨0, ⟨Set.mem_univ 0, Finset.mem_univ 0⟩, ?_⟩
    ext x; fin_cases x <;> simp [H, fourVertexTwoEdgeHypergraph]
  have he1 : (({1, 2, 3} : Set (Fin 4))) ∈ (H.edgeSub (Set.univ : Set (Fin 2))).edgeSet := by
    rw [MultiHypergraph.edgeSub_edgeSet]; refine ⟨1, ⟨Set.mem_univ 1, Finset.mem_univ 1⟩, ?_⟩
    ext x; fin_cases x <;> simp [H, fourVertexTwoEdgeHypergraph]
  have hconn_all : H.edgeCompCount (Set.univ : Set (Fin 2)) = 1 := by
    rw [MultiHypergraph.edgeCompCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one]
    refine ⟨⟨1, Finset.mem_univ 1⟩, fun u _ v _ ↦ ?_⟩
    have h1x : ∀ x : Fin 4, (H.edgeSub (Set.univ : Set (Fin 2))).VertReachable 1 x := fun x ↦ by
      fin_cases x
      · exact Hypergraph.VertReachable.of_mem_edgeSet he0 (by simp) (by simp)
      · exact Hypergraph.VertReachable.refl (by simp [H, fourVertexTwoEdgeHypergraph])
      · exact Hypergraph.VertReachable.of_mem_edgeSet he1 (by simp) (by simp)
      · exact Hypergraph.VertReachable.of_mem_edgeSet he1 (by simp) (by simp)
    exact (h1x u).symm.trans (h1x v)
  have hcc1 : H.edgeCompCount ({1} : Set (Fin 2)) = 2 := by
    rw [MultiHypergraph.edgeCompCount_def]
    have hsub : H.edgeSub ({1} : Set (Fin 2)) =
        H.toHypergraph.spanningSub {({1, 2, 3} : Set (Fin 4))} := by
      rw [MultiHypergraph.edgeSub_def]; congr 1; ext s
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨e, ⟨rfl, _⟩, rfl⟩; ext x; fin_cases x <;> simp [H, fourVertexTwoEdgeHypergraph]
      · rintro rfl; refine ⟨1, ⟨rfl, Finset.mem_univ 1⟩, ?_⟩
        ext x; fin_cases x <;> simp [H, fourVertexTwoEdgeHypergraph]
    have he1_mem : (({1, 2, 3} : Set (Fin 4))) ∈ H.toHypergraph.edgeSet := by
      rw [MultiHypergraph.toHypergraph_edgeSet]; refine ⟨1, Finset.mem_univ 1, ?_⟩
      ext x; fin_cases x <;> simp [H, fourVertexTwoEdgeHypergraph]
    rw [hsub, H.toHypergraph.componentCount_spanningSub_singleton
      (by rw [MultiHypergraph.toHypergraph_vertexSet]; exact H.verts.finite_toSet)
      he1_mem ⟨1, by simp⟩]
    have hord : H.toHypergraph.order = 4 := by
      rw [Hypergraph.order_def, MultiHypergraph.toHypergraph_vertexSet, Set.ncard_coe_finset]
      decide
    have hnc : (({1, 2, 3} : Set (Fin 4))).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by decide) ((Set.finite_singleton 3).insert 2),
        Set.ncard_pair (by decide)]
    omega
  have hbip1_conn : (vertexDeletedBipGraph H {1}).Connected := by
    let e₁ : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
    have hto_e₁ : ∀ z : activeVerts H {1} ⊕ ({1} : Finset (Fin 2)),
        (vertexDeletedBipGraph H {1}).Reachable (Sum.inr e₁) z := fun z ↦ by
      cases z with
      | inr e => exact Subsingleton.elim e e₁ ▸ SimpleGraph.Reachable.refl _
      | inl v =>
        have hv : v.1 ∈ H.inc 1 := by simpa [activeVerts] using v.2
        exact SimpleGraph.Adj.reachable hv
    exact SimpleGraph.Connected.mk fun a b ↦ (hto_e₁ a).symm.trans (hto_e₁ b)
  have hcc0 : H.edgeCompCount (∅ : Set (Fin 2)) = 4 := by
    rw [MultiHypergraph.edgeCompCount_empty]; decide
  have hemp0 : IsEmpty ((activeVerts H ∅) ⊕ (∅ : Finset (Fin 2))) := by
    refine ⟨fun z ↦ ?_⟩
    cases z with
    | inl v => have hv := v.2; simp [activeVerts] at hv
    | inr e => exact Finset.notMem_empty _ e.2
  exact ⟨hconn_all, hcc1, hbip1_conn, hcc0, hemp0⟩

end HypergraphicalErrata

end Papers.arxiv_2509_22142
