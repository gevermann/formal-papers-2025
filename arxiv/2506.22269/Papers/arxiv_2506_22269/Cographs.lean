module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Dvořák, Dušan Knop, Michal Opler,
   Jan Pokorný, Ondřej Suchý, Krisztina Szilágyi, "Density of Traceable Graphs",
   arXiv:2506.22269v1, https://arxiv.org/abs/2506.22269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import PaperLib.Combinatorics.StructuralDecomposition.DistanceToClass
import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density of Traceable Cographs

This module formalizes Theorems 9 and 10 of *Density of Traceable Graphs* (`arXiv:2506.22269v1`,
Section 3):

1. `lower_bound_cograph` (`thm:lower_bound_cograph`, Theorem 9): every traceable finite cograph on
   `n` vertices has at least `(1 / 4) * n * Real.logb 2 n` edges.
2. `upper_bound_cograph` (`thm:upper_bound_cograph`, Theorem 10): for infinitely many `n`
   (specifically `n = 2^(m + 1) - 1` for `m ≥ 1`), there exists a traceable cograph on `n`
   vertices with at most `n * Real.logb 2 n` edges.

## Main declarations

- `Papers.arxiv_2506_22269.lower_bound_cograph`
- `Papers.arxiv_2506_22269.exists_traceable_cograph_pow_two_sub_one`
- `Papers.arxiv_2506_22269.upper_bound_cograph`
- `Papers.arxiv_2506_22269.not_cograph_pow_two_sub_one_proof_bound`

## Source correspondence

- `main.tex`:
  - `thm:lower_bound_cograph` (L323–335, Theorem 9): `lower_bound_cograph`.
  - `thm:upper_bound_cograph` (L337–346, Theorem 10):
    `exists_traceable_cograph_pow_two_sub_one`, `upper_bound_cograph`, and
    `not_cograph_pow_two_sub_one_proof_bound` (witnessing that `2^k * k ≤ (2^k - 1) * log₂(2^k - 1)`
    in L341 fails for all `k ≥ 1`, whereas the recursive join construction gives at most
    `(2^k - 1) * (k - 1) ≤ (2^k - 1) * log₂(2^k - 1)` edges).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the intermediate
proof-bound note on Theorem 10 (`thm:upper_bound_cograph`, `main.tex:341`), witnessed by
`not_cograph_pow_two_sub_one_proof_bound`.
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Lower Bound for Traceable Cographs -/

section LowerBound

private lemma two_mul_add_one_le_four_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k + 1 ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    omega

private lemma logb_two_two_mul_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 (2 * (k : ℝ) + 1) ≤ 2 * (k : ℝ) := by
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hrpow : (2 * (k : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
    have h4nat : 4 ^ k = 2 ^ (2 * k) := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    have hnat : 2 * (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * k) := by
      exact_mod_cast (two_mul_add_one_le_four_pow hk).trans_eq h4nat
    rwa [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at hnat
  exact (Real.logb_le_iff_le_rpow h1 hpos).mpr hrpow

private lemma list_count_map_eq_card_filter_fin {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (b : β) :
    (l.map f).count b =
      ((Finset.univ : Finset (Fin l.length)).filter fun i ↦ f l[i] = b).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.count_cons, ih, Fin.univ_succ, Finset.filter_cons]
    by_cases hfa : f a = b
    · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hfa,
        ↓reduceIte]
      rw [Finset.card_cons, Finset.filter_map, Finset.card_map]
      simp
    · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, beq_iff_eq, hfa,
        ↓reduceIte, add_zero]
      rw [Finset.filter_map, Finset.card_map]
      simp

private theorem lower_bound_cograph_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.HasHamiltonianPath → G.IsCograph →
      (1 / 4 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard hham hcog
    by_cases hn5 : n < 5
    · rcases le_or_gt n 1 with hn1 | hn2
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
      · have hedge : n - 1 ≤ G.edgeFinset.card := by
          rw [← hcard]
          exact card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath hham
        have hedgeR : (n : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
        have hlog : Real.logb 2 (n : ℝ) ≤ 2 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
            have : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
            linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          exact (Real.logb_le_iff_le_rpow (by norm_num) hn_pos).mpr hn_le
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
    · have hn : 5 ≤ n := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hconn : G.Connected := hham.connected
      have hnot_compl_conn : ¬ Gᶜ.Connected := by
        rcases hcog.not_connected_or_not_connected_compl with h1 | h2
        · exact (h1 hconn).elim
        · exact h2
      have hnot_pre : ¬ Gᶜ.Preconnected := fun h ↦ hnot_compl_conn ⟨h⟩
      let u₀ : V := Classical.arbitrary V
      classical
      let B : Finset V := Finset.univ.filter fun v ↦ Gᶜ.Reachable u₀ v
      have hB_ne : B.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩⟩
      have hBc_ne : (Finset.univ \ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine hnot_pre fun x y ↦ ?_
        have hx : x ∈ B := by
          by_contra hxB
          have : x ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
          rw [hempty] at this
          exact Finset.notMem_empty _ this
        have hy : y ∈ B := by
          by_contra hyB
          have : y ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyB⟩
          rw [hempty] at this
          exact Finset.notMem_empty _ this
        exact ((Finset.mem_filter.mp hx).2.symm).trans (Finset.mem_filter.mp hy).2
      have hB_all : ∀ x ∈ B, ∀ y ∈ Finset.univ \ B, G.Adj x y := by
        intro x hx y hy
        have hxR : Gᶜ.Reachable u₀ x := (Finset.mem_filter.mp hx).2
        have hyR : ¬ Gᶜ.Reachable u₀ y := fun h ↦ (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hne : x ≠ y := fun h ↦ hyR (h ▸ hxR)
        by_contra hna
        exact hyR (hxR.trans (Adj.reachable (by simp [compl_adj, hne, hna])))
      let A : Finset V := if B.card ≤ (Finset.univ \ B).card then B else Finset.univ \ B
      let Ac : Finset V := Finset.univ \ A
      have hA_ne : A.Nonempty := by dsimp [A]; split_ifs <;> assumption
      have hAc_ne : Ac.Nonempty := by
        dsimp [Ac, A]
        split_ifs
        · exact hBc_ne
        · convert hB_ne using 1
          ext v; simp
      have hA_le : 2 * A.card ≤ n := by
        have hsum : B.card + (Finset.univ \ B).card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcard]
          have : B.card ≤ n := hcard ▸ Finset.card_le_univ B
          omega
        dsimp [A]
        split_ifs <;> omega
      have hAc_card : Ac.card = n - A.card := by
        dsimp [Ac]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard]
      have hcross_adj : ∀ x ∈ A, ∀ y ∈ Ac, G.Adj x y := by
        intro x hx y hy
        dsimp [Ac, A] at hx hy
        split_ifs at hx hy
        · exact hB_all x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp hy).2⟩)
        · have hyB : y ∈ B := by
            have := (Finset.mem_sdiff.mp hy).2
            simpa [Finset.mem_sdiff] using this
          exact (hB_all y hyB x hx).symm
      -- Split Hamiltonian path into maximal runs inside A and Ac
      obtain ⟨u₁, v₁, p, hp⟩ := hham
      let c : V → Bool := fun x ↦ decide (x ∈ A)
      let runs := contiguousRuns c p.support
      let ℓ := runs.length
      have hp_ne : p.support ≠ [] := Walk.support_ne_nil p
      have hruns_ne : runs ≠ [] := contiguousRuns_ne_nil c hp_ne
      have hℓ_pos : 0 < ℓ := List.length_pos_of_ne_nil hruns_ne
      have hmem_all : ∀ v : V, ∃ i : Fin ℓ, v ∈ runs[i].2 := by
        intro v
        have hv_supp : v ∈ p.support := hp.mem_support v
        rw [← mem_biUnion_contiguousRuns_iff c p.support v, Finset.mem_biUnion] at hv_supp
        obtain ⟨i, _, hi⟩ := hv_supp
        exact ⟨i, List.mem_toFinset.mp hi⟩
      obtain ⟨a₀, ha₀⟩ := hA_ne
      obtain ⟨b₀, hb₀⟩ := hAc_ne
      obtain ⟨iT, hiT⟩ := hmem_all a₀
      obtain ⟨iF, hiF⟩ := hmem_all b₀
      have hcol_T : runs[iT].1 = true := by
        have hspec := (contiguousRuns_mem_spec c p.support runs[iT] (List.getElem_mem _)).2 a₀ hiT
        simpa [c, ha₀] using hspec.symm
      have hcol_F : runs[iF].1 = false := by
        have hspec := (contiguousRuns_mem_spec c p.support runs[iF] (List.getElem_mem _)).2 b₀ hiF
        have hb₀' : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
        simpa [c, hb₀'] using hspec.symm
      have hiTF : iT ≠ iF := fun h ↦ by
        subst h
        exact absurd (hcol_T.symm.trans hcol_F) (by decide)
      have hℓ_ge_two : 2 ≤ ℓ := by
        have hne : iT.val ≠ iF.val := fun h ↦ hiTF (Fin.ext h)
        omega
      let k := A.card
      have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨a₀, ha₀⟩
      have htrue_le_k : (runs.map Prod.fst).count true ≤ k := by
        rw [list_count_map_eq_card_filter_fin]
        let trueSet := (Finset.univ : Finset (Fin ℓ)).filter fun i ↦ runs[i].1 = true
        let pick : Fin ℓ → V := fun i ↦
          runs[i].2.head (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).1
        have hinj : Set.InjOn pick trueSet := by
          intro i _ j _ hij_eq
          by_contra hne
          have hdisj := contiguousRuns_blocks_disjoint_fin c hp.isPath.support_nodup hne
          have hi_mem : pick i ∈ runs[i].2.toFinset :=
            List.mem_toFinset.mpr (List.head_mem _)
          have hj_mem : pick j ∈ runs[j].2.toFinset :=
            List.mem_toFinset.mpr (List.head_mem _)
          exact Finset.disjoint_left.mp hdisj hi_mem (hij_eq ▸ hj_mem)
        have himg : trueSet.image pick ⊆ A := by
          intro v hv
          rw [Finset.mem_image] at hv
          obtain ⟨i, hi, rfl⟩ := hv
          have hi_true : runs[i].1 = true := (Finset.mem_filter.mp hi).2
          have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
            (pick i) (List.head_mem _)
          rw [hi_true] at hspec
          simpa [c] using hspec
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      have hchain_bool : (runs.map Prod.fst).IsChain (· ≠ ·) :=
        (List.isChain_map Prod.fst).mpr (contiguousRuns_isChain_ne c p.support)
      have hcount_rel := list_isChain_ne_count_bool (runs.map Prod.fst) hchain_bool
      have hℓ_sum : (runs.map Prod.fst).count true + (runs.map Prod.fst).count false = ℓ := by
        have hlen : (runs.map Prod.fst).length = ℓ := List.length_map _
        rw [← hlen]
        clear hlen
        induction (runs.map Prod.fst) with
        | nil => simp
        | cons b tl ih_list =>
          cases b <;> simp <;> omega
      have hℓ_le : ℓ ≤ 2 * k + 1 := by omega
      -- Partition vertices into disjoint blocks B_i, apply IH on each B_i
      let B_of : Fin ℓ → Finset V := fun i ↦ runs[i].2.toFinset
      have hB_disj : Pairwise fun i j : Fin ℓ ↦ Disjoint (B_of i) (B_of j) :=
        contiguousRuns_blocks_disjoint_fin c hp.isPath.support_nodup
      have hB_biUnion : (Finset.univ : Finset (Fin ℓ)).biUnion B_of = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rw [mem_biUnion_contiguousRuns_iff]
        exact hp.mem_support v
      have hsum_card : ∑ i : Fin ℓ, (B_of i).card = n := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hB_disj hij), hB_biUnion, Finset.card_univ,
          hcard]
      have hB_pos : ∀ i : Fin ℓ, 1 ≤ (B_of i).card := fun i ↦ by
        have hne : runs[i].2 ≠ [] :=
          (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).1
        exact Finset.card_pos.mpr (by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
          exact ⟨x, List.mem_toFinset.mpr hx⟩)
      have hB_lt : ∀ i : Fin ℓ, (B_of i).card < n := fun i ↦ by
        obtain ⟨j, hij⟩ : ∃ j : Fin ℓ, j ≠ i := by
          by_cases h0 : i.val = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, h0] at h⟩
          · exact ⟨⟨0, hℓ_pos⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
        have hsum_ge : (B_of i).card + (B_of j).card ≤ ∑ m : Fin ℓ, (B_of m).card := by
          have hsub : ({i, j} : Finset (Fin ℓ)) ⊆ Finset.univ := Finset.subset_univ _
          have h := Finset.sum_le_sum_of_subset (f := fun m : Fin ℓ ↦ (B_of m).card) hsub
          rw [Finset.sum_pair hij.symm] at h
          exact h
        have hjpos := hB_pos j
        omega
      have hB_ih : ∀ i : Fin ℓ,
          (1 / 4 : ℝ) * ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) ≤
            ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) := by
        intro i
        have hspec_ne := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).1
        have hnd := (contiguousRuns_blocks_nodup c hp.isPath.support_nodup).1
          runs[i] (List.getElem_mem _)
        have hch := (contiguousRuns_blocks_isChain c p.isChain_adj_support).1
          runs[i] (List.getElem_mem _)
        have hham_i : (G.induce (B_of i : Set V)).HasHamiltonianPath :=
          hasHamiltonianPath_induce_of_isChain runs[i].2 hspec_ne hnd hch
        have hcog_i : (G.induce (B_of i : Set V)).IsCograph := hcog.induce _
        have hcard_i : Fintype.card ↥(B_of i : Set V) = (B_of i).card := Fintype.card_coe _
        exact ih (B_of i).card (hB_lt i) hcard_i hham_i hcog_i
      -- Disjoint edge sets: crossEdges + union of blockEdges i ⊆ G.edgeFinset
      let crossEdges : Finset (Sym2 V) :=
        (A ×ˢ Ac).image fun uv ↦ s(uv.1, uv.2)
      let blockEdges : Fin ℓ → Finset (Sym2 V) := fun i ↦
        (G.induce (B_of i : Set V)).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have hcross_sub : crossEdges ⊆ G.edgeFinset := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
        rw [Finset.mem_product] at hxy
        exact (mem_edgeFinset).mpr ((G.mem_edgeSet).mpr (hcross_adj x hxy.1 y hxy.2))
      have hblock_sub : ∀ i : Fin ℓ, blockEdges i ⊆ G.edgeFinset := by
        intro i e he
        rw [Finset.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
            at he' ⊢
          exact he'
      have hcross_card : crossEdges.card = k * (n - k) := by
        have hinj : Set.InjOn (fun uv : V × V ↦ s(uv.1, uv.2))
            ((A ×ˢ Ac : Finset (V × V)) : Set (V × V)) := by
          rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
          rw [Finset.mem_coe, Finset.mem_product] at h1 h2
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact ((Finset.mem_sdiff.mp h1.2).2 h2.1).elim
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, hAc_card]
      have hblock_card : ∀ i : Fin ℓ,
          (blockEdges i).card = (G.induce (B_of i : Set V)).edgeFinset.card := fun i ↦
        Finset.card_map _
      have hdisj_cross_block : ∀ i : Fin ℓ, Disjoint crossEdges (blockEdges i) := by
        intro i
        rw [Finset.disjoint_left]
        intro e he_cross he_blk
        rw [Finset.mem_image] at he_cross
        rw [Finset.mem_map] at he_blk
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he_cross
        obtain ⟨e', _, he'_eq⟩ := he_blk
        rw [Finset.mem_product] at hxy
        induction e' using Sym2.ind with
        | _ a b =>
          have ha_mem : a.1 ∈ runs[i].2 := List.mem_toFinset.mp a.2
          have hb_mem : b.1 ∈ runs[i].2 := List.mem_toFinset.mp b.2
          have hspec := (contiguousRuns_mem_spec c p.support runs[i] (List.getElem_mem _)).2
          have hca : c a.1 = runs[i].1 := hspec a.1 ha_mem
          have hcb : c b.1 = runs[i].1 := hspec b.1 hb_mem
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at he'_eq
          rcases Sym2.eq_iff.mp he'_eq with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · have hcx : c x = true := by simp [c, hxy.1]
            have hcy : c y = false := by simp [c, (Finset.mem_sdiff.mp hxy.2).2]
            have hT : runs[i].1 = true := hca.symm.trans ((congrArg c hxa).trans hcx)
            have hF : runs[i].1 = false := hcb.symm.trans ((congrArg c hyb).trans hcy)
            exact absurd (hT.symm.trans hF) (by decide)
          · have hcx : c x = true := by simp [c, hxy.1]
            have hcy : c y = false := by simp [c, (Finset.mem_sdiff.mp hxy.2).2]
            have hT : runs[i].1 = true := hcb.symm.trans ((congrArg c hya).trans hcx)
            have hF : runs[i].1 = false := hca.symm.trans ((congrArg c hxb).trans hcy)
            exact absurd (hT.symm.trans hF) (by decide)
      have hdisj_block : Pairwise fun i j : Fin ℓ ↦ Disjoint (blockEdges i) (blockEdges j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro e hei hej
        rw [Finset.mem_map] at hei hej
        obtain ⟨e₁, _, rfl⟩ := hei
        obtain ⟨e₂, _, heq⟩ := hej
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
            have ha₁ : a₁.1 ∈ B_of i := a₁.2
            have ha₂ : a₁.1 ∈ B_of j := by
              rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
              · exact h ▸ a₂.2
              · exact h ▸ b₂.2
            exact Finset.disjoint_left.mp (hB_disj hij) ha₁ ha₂
      have hedge_nat :
          k * (n - k) + ∑ i : Fin ℓ, (G.induce (B_of i : Set V)).edgeFinset.card ≤
            G.edgeFinset.card := by
        have hsub : crossEdges ∪ Finset.univ.biUnion blockEdges ⊆ G.edgeFinset :=
          Finset.union_subset hcross_sub (Finset.biUnion_subset.mpr fun i _ ↦ hblock_sub i)
        have hdisj_cb : Disjoint crossEdges (Finset.univ.biUnion blockEdges) := by
          rw [Finset.disjoint_left]
          intro e he hmem
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨i, _, hi⟩ := hmem
          exact Finset.disjoint_left.mp (hdisj_cross_block i) he hi
        have hcard_un := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_cb,
          Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_block hij), hcross_card] at hcard_un
        simpa [hblock_card] using hcard_un
      have hedge_R :
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) +
              ∑ i : Fin ℓ, (1 / 4 : ℝ) * ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) ≤
            (G.edgeFinset.card : ℝ) := by
        have hcast :
            ((k * (n - k) + ∑ i : Fin ℓ, (G.induce (B_of i : Set V)).edgeFinset.card : ℕ) : ℝ) ≤
              (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge_nat
        have hnk : k ≤ n := by omega
        push_cast [Nat.cast_sub hnk] at hcast
        have hsum_le :
            ∑ i : Fin ℓ, (1 / 4 : ℝ) * ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) ≤
              ∑ i : Fin ℓ, ((G.induce (B_of i : Set V)).edgeFinset.card : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hB_ih i
        linarith
      -- Apply Jensen to x ↦ x * logb 2 x and finish algebraically
      have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ_pos⟩⟩
      have hjensen := jensen_mul_logb (by norm_num : (1 : ℝ) < 2)
        (Finset.univ : Finset (Fin ℓ)) Finset.univ_nonempty
        (fun i : Fin ℓ ↦ ((B_of i).card : ℝ)) (fun _ _ ↦ by positivity)
      have hsum_R : (∑ i : Fin ℓ, ((B_of i).card : ℝ)) = (n : ℝ) := by
        exact_mod_cast hsum_card
      rw [hsum_R] at hjensen
      simp only [Finset.card_univ, Fintype.card_fin] at hjensen
      have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hj_simp : (n : ℝ) * Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) ≤
          ∑ i : Fin ℓ, ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) := by
        calc
          (n : ℝ) * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))
              = (ℓ : ℝ) * (((n : ℝ) / (ℓ : ℝ)) * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) := by
                field_simp
          _ ≤ ∑ i : Fin ℓ, ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) := hjensen
      have hlog_mono :
          Real.logb 2 ((n : ℝ) / (2 * (k : ℝ) + 1)) ≤ Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        have hℓ_leR : (ℓ : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hℓ_le
        exact div_le_div_of_nonneg_left hnR_pos.le hℓR_pos hℓ_leR
      have hlog_split :
          Real.logb 2 ((n : ℝ) / (2 * (k : ℝ) + 1)) =
            Real.logb 2 (n : ℝ) - Real.logb 2 (2 * (k : ℝ) + 1) :=
        Real.logb_div hnR_pos.ne' (by positivity)
      have hcross_R : (k : ℝ) * (n : ℝ) / 2 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        have hk2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_le
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
      have hlogk := logb_two_two_mul_add_one_le hk_pos
      have hsum_factor :
          ∑ i : Fin ℓ, (1 / 4 : ℝ) * ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) =
            (1 / 4 : ℝ) * ∑ i : Fin ℓ, ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_factor] at hedge_R
      have hfinal_sum : (1 / 4 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) - (k : ℝ) * (n : ℝ) / 2 ≤
          (1 / 4 : ℝ) *
            ∑ i : Fin ℓ, ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) := by
        calc
          (1 / 4 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) - (k : ℝ) * (n : ℝ) / 2
              = (1 / 4 : ℝ) * ((n : ℝ) * (Real.logb 2 (n : ℝ) - 2 * (k : ℝ))) := by ring
          _ ≤ (1 / 4 : ℝ) * ((n : ℝ) * Real.logb 2 ((n : ℝ) / (2 * (k : ℝ) + 1))) := by
                rw [hlog_split]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (by linarith only [hlogk]) hnR_pos.le)
                  (by norm_num)
          _ ≤ (1 / 4 : ℝ) * ((n : ℝ) * Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlog_mono hnR_pos.le) (by norm_num)
          _ ≤ (1 / 4 : ℝ) *
                ∑ i : Fin ℓ, ((B_of i).card : ℝ) * Real.logb 2 ((B_of i).card : ℝ) :=
                mul_le_mul_of_nonneg_left hj_simp (by norm_num)
      linarith only [hedge_R, hcross_R, hfinal_sum]

/-- **Theorem 9** (`thm:lower_bound_cograph`, `arXiv:2506.22269v1`, Section 3):
Every traceable finite cograph `G` on `n` vertices has at least `(1 / 4) * n * log₂ n` edges. -/
theorem lower_bound_cograph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hham : G.HasHamiltonianPath) (hcog : G.IsCograph) :
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) ≤
      (G.edgeFinset.card : ℝ) :=
  lower_bound_cograph_aux (Fintype.card V) rfl hham hcog

end LowerBound

/-! ### 2. Upper Bound via Recursive Join of Two Disjoint Copies with an Apex -/

section UpperBound

private def cographUpperV : ℕ → Type
  | 0 => Fin 1
  | m + 1 => (cographUpperV m ⊕ cographUpperV m) ⊕ Unit

private instance instFintypeCographUpperV : ∀ m : ℕ, Fintype (cographUpperV m)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | m + 1 =>
    let _ := instFintypeCographUpperV m
    inferInstanceAs (Fintype ((cographUpperV m ⊕ cographUpperV m) ⊕ Unit))

private instance instDecidableEqCographUpperV : ∀ m : ℕ, DecidableEq (cographUpperV m)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | m + 1 =>
    let _ := instDecidableEqCographUpperV m
    inferInstanceAs (DecidableEq ((cographUpperV m ⊕ cographUpperV m) ⊕ Unit))

private def cographUpperGraph : ∀ m : ℕ, SimpleGraph (cographUpperV m)
  | 0 => ⊤
  | m + 1 => ((cographUpperGraph m) ⊕g (cographUpperGraph m)).join (⊤ : SimpleGraph Unit)

private instance instDecidableRelCographUpperGraph :
    ∀ m : ℕ, DecidableRel (cographUpperGraph m).Adj
  | 0 => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 1)).Adj)
  | m + 1 =>
    let _ := instDecidableRelCographUpperGraph m
    inferInstanceAs (DecidableRel
      (((cographUpperGraph m) ⊕g (cographUpperGraph m)).join (⊤ : SimpleGraph Unit)).Adj)

private lemma cographUpperV_card : ∀ m : ℕ, Fintype.card (cographUpperV m) = 2 ^ (m + 1) - 1
  | 0 => (Fintype.card_congr (Equiv.refl (Fin 1) : cographUpperV 0 ≃ Fin 1)).trans
    (Fintype.card_fin 1)
  | m + 1 => by
    have ih := cographUpperV_card m
    have hcongr : Fintype.card (cographUpperV (m + 1)) =
        Fintype.card ((cographUpperV m ⊕ cographUpperV m) ⊕ Unit) :=
      Fintype.card_congr (Equiv.refl _)
    rw [hcongr, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ih, pow_succ]
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    omega

private lemma cographUpperGraph_isCograph : ∀ m : ℕ, (cographUpperGraph m).IsCograph
  | 0 => isCograph_top
  | m + 1 =>
    let ih := cographUpperGraph_isCograph m
    (ih.sum ih).join isCograph_top

private lemma cographUpperGraph_hasHamiltonianPath :
    ∀ m : ℕ, (cographUpperGraph m).HasHamiltonianPath
  | 0 => by
    have : Nonempty (cographUpperV 0) := ⟨(0 : Fin 1)⟩
    exact hasHamiltonianPath_top
  | m + 1 => by
    obtain ⟨u, v, p, hp⟩ := cographUpperGraph_hasHamiltonianPath m
    let G := cographUpperGraph (m + 1)
    let L₁ : List (cographUpperV (m + 1)) := p.support.map (Sum.inl ∘ Sum.inl)
    let L₂ : List (cographUpperV (m + 1)) := p.support.map (Sum.inl ∘ Sum.inr)
    let apex : cographUpperV (m + 1) := Sum.inr ()
    let l : List (cographUpperV (m + 1)) := L₁ ++ (apex :: L₂)
    have hne : l ≠ [] := by simp [l]
    have hnd_p : p.support.Nodup := hp.isPath.support_nodup
    have hnd₁ : L₁.Nodup := hnd_p.map fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)
    have hnd₂ : L₂.Nodup := hnd_p.map fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)
    have hnd_r : (apex :: L₂).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hnd₂⟩
      intro hmem
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
      change Sum.inl (Sum.inr a) = Sum.inr () at ha
      cases ha
    have hnd : l.Nodup := by
      refine List.nodup_append.mpr ⟨hnd₁, hnd_r, ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp hy with hy' | hy'
      · change Sum.inl (Sum.inl a) = Sum.inr () at hy'
        cases hy'
      · obtain ⟨b, _, hb⟩ := List.mem_map.mp hy'
        change Sum.inl (Sum.inr b) = Sum.inl (Sum.inl a) at hb
        injection hb with h'
        cases h'
    have hch₁ : L₁.IsChain G.Adj := by
      refine (List.isChain_map (Sum.inl ∘ Sum.inl)).mpr ?_
      refine p.isChain_adj_support.imp ?_
      intro a b hab
      simpa [G, cographUpperGraph, join_adj_inl, sum_adj_inl] using hab
    have hch₂ : L₂.IsChain G.Adj := by
      refine (List.isChain_map (Sum.inl ∘ Sum.inr)).mpr ?_
      refine p.isChain_adj_support.imp ?_
      intro a b hab
      simpa [G, cographUpperGraph, join_adj_inl, sum_adj_inr] using hab
    have hch_r : (apex :: L₂).IsChain G.Adj := by
      have hhead : ∀ y ∈ L₂.head?, G.Adj apex y := by
        intro y hy
        simp only [L₂, List.head?_map] at hy
        obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hy
        exact join_adj_inr_inl (G := cographUpperGraph m ⊕g cographUpperGraph m)
          (H := (⊤ : SimpleGraph Unit)) () (Sum.inr a)
      exact List.isChain_cons.mpr ⟨hhead, hch₂⟩
    have hch : l.IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨hch₁, hch_r, ?_⟩
      intro x hx y hy
      simp only [L₁, List.getLast?_map] at hx
      obtain ⟨a, _, rfl⟩ := Option.mem_map.mp hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hy]
      exact join_adj_inl_inr (G := cographUpperGraph m ⊕g cographUpperGraph m)
        (H := (⊤ : SimpleGraph Unit)) (Sum.inl a) ()
    let q := Walk.ofSupport l hne hch
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def, Walk.support_ofSupport]
      exact hnd
    refine ⟨l.head hne, l.getLast hne, q, hq_path.isHamiltonian_of_mem fun x ↦ ?_⟩
    rw [Walk.support_ofSupport]
    rcases x with (x | x) | ⟨⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hp.mem_support x, rfl⟩)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨x, hp.mem_support x, rfl⟩))
    · exact List.mem_append_right _ List.mem_cons_self

private lemma cographUpperGraph_card_edgeFinset_le :
    ∀ m : ℕ, (cographUpperGraph m).edgeFinset.card ≤ m * (2 ^ (m + 1) - 1)
  | 0 => by
    have : Subsingleton (cographUpperV 0) := inferInstanceAs (Subsingleton (Fin 1))
    have hempty : (cographUpperGraph 0).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.notMem_empty, iff_false]
        exact fun h ↦ h.ne (Subsingleton.elim x y)
    simp [hempty]
  | m + 1 => by
    have ih := cographUpperGraph_card_edgeFinset_le m
    have hcard_sum : Fintype.card (cographUpperV m ⊕ cographUpperV m) =
        2 * (2 ^ (m + 1) - 1) := by
      rw [Fintype.card_sum, cographUpperV_card m]
      ring
    have hedge_eq : (cographUpperGraph (m + 1)).edgeFinset.card =
        ((cographUpperGraph m ⊕g cographUpperGraph m).join
          (⊤ : SimpleGraph Unit)).edgeFinset.card := by
      let eV : cographUpperV (m + 1) ≃ (cographUpperV m ⊕ cographUpperV m) ⊕ Unit :=
        Equiv.refl _
      refine Finset.card_bij (fun s _ ↦ s.map eV) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_)
        (fun s hs ↦ ⟨s.map eV.symm, ?_, ?_⟩)
      · induction s using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at hs ⊢
          exact hs
      · have h' := congrArg (Sym2.map eV.symm) h
        simpa [Sym2.map_map, Function.comp_def] using h'
      · induction s using Sym2.ind with
        | _ x y =>
          simp only [Sym2.map_mk, mem_edgeFinset, mem_edgeSet] at hs ⊢
          exact hs
      · simp [Sym2.map_map]
    have hedge : (cographUpperGraph (m + 1)).edgeFinset.card =
        2 * (cographUpperGraph m).edgeFinset.card + 2 * (2 ^ (m + 1) - 1) := by
      rw [hedge_eq, card_edgeFinset_join, card_edgeFinset_sum, Fintype.card_unit, mul_one,
        hcard_sum]
      have htop1 : (⊤ : SimpleGraph Unit).edgeFinset.card = 0 := by decide
      omega
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    have hnext : 2 ^ (m + 2) - 1 = 2 * (2 ^ (m + 1) - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [hedge, hnext]
    nlinarith

/-- For every `m : ℕ`, there exists a traceable cograph on `n = 2 ^ (m + 1) - 1` vertices with
at most `n * m` edges (`thm:upper_bound_cograph`, `arXiv:2506.22269v1`, Section 3). -/
theorem exists_traceable_cograph_pow_two_sub_one (m : ℕ) :
    ∃ (G : SimpleGraph (Fin (2 ^ (m + 1) - 1))) (_ : DecidableRel G.Adj),
      G.HasHamiltonianPath ∧ G.IsCograph ∧
        G.edgeFinset.card ≤ m * (2 ^ (m + 1) - 1) := by
  let e : cographUpperV m ≃ Fin (2 ^ (m + 1) - 1) :=
    Fintype.equivFinOfCardEq (cographUpperV_card m)
  let G : SimpleGraph (Fin (2 ^ (m + 1) - 1)) := (cographUpperGraph m).comap e.symm
  let instDec : DecidableRel G.Adj := fun a b ↦
    decidable_of_iff ((cographUpperGraph m).Adj (e.symm a) (e.symm b)) (by simp [G])
  let eIso : cographUpperGraph m ≃g G :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (cographUpperGraph_hasHamiltonianPath m)
  have hcog : G.IsCograph :=
    eIso.isCograph_iff.mp (cographUpperGraph_isCograph m)
  have hedge_eq : G.edgeFinset.card = (cographUpperGraph m).edgeFinset.card := by
    let fSym : Sym2 (cographUpperV m) ≃ Sym2 (Fin (2 ^ (m + 1) - 1)) :=
      { toFun := Sym2.map e
        invFun := Sym2.map e.symm
        left_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp
        right_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun s _ ↦ fSym.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun s hs ↦ ⟨fSym s, ?_, fSym.symm_apply_apply s⟩)
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
  refine ⟨G, instDec, hham, hcog, ?_⟩
  rw [hedge_eq]
  exact cographUpperGraph_card_edgeFinset_le m

/-- **Theorem 10** (`thm:upper_bound_cograph`, `arXiv:2506.22269v1`, Section 3):
For infinitely many `n`, there exists a traceable cograph `G` on `n` vertices with at most
`n * log₂ n` edges. -/
theorem upper_bound_cograph (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.IsCograph ∧
        (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
  let m := max 1 N
  have hmN : N ≤ m := le_max_right 1 N
  obtain ⟨G, instDec, hham, hcog, hedge⟩ := exists_traceable_cograph_pow_two_sub_one m
  let n := 2 ^ (m + 1) - 1
  have hpow : 2 ^ m ≤ n := by
    dsimp [n]
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ']
    omega
  have hnN : N ≤ n := by
    have hmn : m < 2 ^ m := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega
  have hlog : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpowR : (2 : ℝ) ^ m ≤ (n : ℝ) := by
      have hcast : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpow
      simpa using hcast
    have hm_eq : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
      rw [Real.logb, Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowR
    exact hm_eq.symm.trans_le hle
  have hedgeR : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
    have hcast : (G.edgeFinset.card : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hedge
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  exact ⟨n, G, instDec, hnN, hham, hcog, hedgeR⟩

/-- Witness showing that the intermediate proof inequality `2^k * k ≤ (2^k - 1) * log₂ (2^k - 1)`
in the proof of `thm:upper_bound_cograph` (`main.tex:341`) fails for every `k ≥ 1` (since
`2^k - 1 < 2^k` and `log₂ (2^k - 1) < k`). Meanwhile, the recursive join construction yields at
most `(2^k - 1) * (k - 1) ≤ (2^k - 1) * log₂ (2^k - 1)` edges (`upper_bound_cograph`). -/
theorem not_cograph_pow_two_sub_one_proof_bound (k : ℕ) (hk : 1 ≤ k) :
    let n : ℕ := 2 ^ k - 1
    ¬ ((2 : ℝ) ^ k * (k : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  intro n hle
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [n] at hle
    norm_num at hle
  · have hpow_ge : 4 ≤ 2 ^ k := by
      have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      linarith [show 2 ^ 2 = 4 by norm_num]
    have hn_ge : 1 ≤ n := by dsimp [n]; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ k := by
      have hnat : n < 2 ^ k := by dsimp [n]; omega
      exact_mod_cast hnat
    have hlog_lt : Real.logb 2 (n : ℝ) < (k : ℝ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ k) := Real.log_lt_log hn_pos hn_lt
      have h2 : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
      rw [Real.logb, div_lt_iff₀ hlog2_pos]
      linarith
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := by
      have hle1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn_one
      simpa using hle1
    have hmul_lt : (n : ℝ) * Real.logb 2 (n : ℝ) < (2 : ℝ) ^ k * (k : ℝ) :=
      mul_lt_mul' hn_lt.le hlog_lt hlog_nonneg (by positivity)
    linarith

end UpperBound

end Papers.arxiv_2506_22269
