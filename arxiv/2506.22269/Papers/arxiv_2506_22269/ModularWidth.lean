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
public import PaperLib.Combinatorics.StructuralDecomposition.ModularWidth
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Combinatorics.StructuralDecomposition.DistanceToClass
import Papers.arxiv_2506_22269.Cographs
import Papers.arxiv_2506_22269.Preliminaries
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edge Density of Traceable Graphs with Bounded Modular-Width

This module formalizes Theorems 11 and 12 of *Density of Traceable Graphs* (`arXiv:2506.22269v1`,
Section 3):

1. `lower_bound_hasModularWidth` and `lower_bound_modular_width`
   (`thm:lower_bound_modular_width`, Theorem 11): every traceable finite graph `G` on `n` vertices
   of modular-width at most `d` (`2 ≤ d`) has at least `(1 / 4) * n * Real.logb d n` edges;
   we also deduce the `G.modularWidth` formulation (`2 ≤ G.modularWidth`), the non-cograph
   corollaries (`lower_bound_modular_width_of_not_isCograph`), and the universal guarded bound
   `lower_bound_modular_width_max` with base `max G.modularWidth 2`.
2. `upper_bound_modular_width` (`thm:upper_bound_modular_width`, Theorem 12): for every `d ≥ 2`
   and infinitely many `n`, there exists a traceable graph `G` on `n` vertices with
   `G.modularWidth ≤ 2 * d` and at most `2 * n * Real.logb d n` edges.

## Main declarations

- `Papers.arxiv_2506_22269.lower_bound_hasModularWidth`
- `Papers.arxiv_2506_22269.lower_bound_modular_width`
- `Papers.arxiv_2506_22269.lower_bound_modular_width_of_not_isCograph`
- `Papers.arxiv_2506_22269.lower_bound_modular_width_max`
- `Papers.arxiv_2506_22269.upper_bound_modular_width`

## Source correspondence

- `main.tex`:
  - `thm:lower_bound_modular_width` (L349–376, Theorem 11):
    `lower_bound_hasModularWidth`, `lower_bound_modular_width`,
    `lower_bound_modular_width_of_not_isCograph`, and `lower_bound_modular_width_max`. (Since
    cographs have `G.modularWidth = 0`, where `log_0(n)` is degenerate, we state the general
    modular-width bound via `HasModularWidth d` with `2 ≤ d`, via `2 ≤ G.modularWidth`, and via
    `max G.modularWidth 2`.)
  - `thm:upper_bound_modular_width` (L378–391, Theorem 12): `upper_bound_modular_width`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the cograph base `mw(G) = 0` domain guard in
Theorem 11 (`thm:lower_bound_modular_width`, `main.tex:238-241, 349-354`).
-/

public section

namespace Papers.arxiv_2506_22269

open Finset SimpleGraph

/-! ### 1. Lower Bound via Modular Partitions and Jensen -/

section LowerBound

private lemma mem_le_two_pow_two_mul_sub_three {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 ^ (2 * m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hexp : 2 * (k + 1) - 3 = (2 * k - 3) + 2 := by omega
    rw [hexp, pow_add]
    norm_num
    omega

private lemma logb_le_two_mul_sub_three {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Real.logb (d : ℝ) (m : ℝ) ≤ 2 * (m : ℝ) - 3 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_m : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd2
  have hbase : Real.logb (d : ℝ) (m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_left hlog_m hlog2_pos hlog2_le
  have hlog2_bound : Real.logb 2 (m : ℝ) ≤ 2 * (m : ℝ) - 3 := by
    refine (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr ?_
    have hexp : (2 * (m : ℝ) - 3 : ℝ) = ((2 * m - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 ≤ 2 * m)]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
    have hnat : (m : ℝ) ≤ ((2 ^ (2 * m - 3) : ℕ) : ℝ) :=
      by exact_mod_cast mem_le_two_pow_two_mul_sub_three hm
    simpa using hnat
  exact hbase.trans hlog2_bound

private lemma two_mul_max_sub_logb_nonneg {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    0 ≤ 2 * ((max 1 (ℓ - 1) : ℕ) : ℝ) - Real.logb (d : ℝ) ((d : ℝ) * (ℓ : ℝ)) := by
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hsplit :
      Real.logb (d : ℝ) ((d : ℝ) * (ℓ : ℝ)) = 1 + Real.logb (d : ℝ) (ℓ : ℝ) := by
    rw [Real.logb_mul hd0 hℓ0, Real.logb_self_eq_one hd1]
  rw [hsplit]
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · simp
  · have hℓ2' : 2 ≤ ℓ := hℓ2
    have hmax : max 1 (ℓ - 1) = ℓ - 1 := Nat.max_eq_right (by omega)
    rw [hmax, Nat.cast_sub hℓ, Nat.cast_one]
    linarith [logb_le_two_mul_sub_three hd hℓ2']

private lemma exists_cross_adj_of_walk {V : Type*} {G : SimpleGraph V} {M : Finset V}
    {u v : V} (hu : u ∈ M) (hv : v ∉ M) (w : G.Walk u v) :
    ∃ x ∈ M, ∃ y, y ∉ M ∧ G.Adj x y := by
  induction w with
  | nil => exact absurd hu hv
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ M
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hadj⟩

private theorem lower_bound_hasModularWidth_aux {d : ℕ} (hd : 2 ≤ d) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.HasModularWidth d → G.HasHamiltonianPath →
      (1 / 4 : ℝ) * (n : ℝ) * Real.logb (d : ℝ) (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard hmw hham
    by_cases hn5 : n < 5
    · rcases le_or_gt n 1 with hn1 | hn2
      · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
      · have hedge : n - 1 ≤ G.edgeFinset.card := by
          rw [← hcard]
          exact card_sub_one_le_card_edgeFinset_of_hasHamiltonianPath hham
        have hedgeR : (n : ℝ) - 1 ≤ (G.edgeFinset.card : ℝ) := by
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge
          rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
        have hlog : Real.logb (d : ℝ) (n : ℝ) ≤ 2 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hn_le : (n : ℝ) ≤ (d : ℝ) ^ (2 : ℝ) := by
            have hn4 : n ≤ 4 := by omega
            have h4d : 4 ≤ d * d := by nlinarith
            have hnat : (n : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by
              exact_mod_cast (hn4.trans (by simpa [sq] using h4d))
            rwa [← Real.rpow_natCast, Nat.cast_ofNat] at hnat
          exact (Real.logb_le_iff_le_rpow hd1 hn_pos).mpr hn_le
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
    · classical
      have hn : 5 ≤ n := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hcard2 : 2 ≤ Nat.card V := by
        rw [Nat.card_eq_fintype_card, hcard]
        omega
      have hconn : G.Connected := hham.connected
      obtain ⟨p, P, hp2, hpd_max, hP⟩ :=
        hmw.exists_isModularPartition_of_connected hcard2 hconn
      have hpd : p ≤ d := by
        rw [Nat.max_eq_left hd] at hpd_max
        exact hpd_max
      let M : Fin p → Finset V := fun i ↦ (P i).toFinset
      have hM_coe : ∀ i : Fin p, (M i : Set V) = P i := fun i ↦ Set.coe_toFinset (P i)
      have hM_ne : ∀ i : Fin p, (M i).Nonempty := fun i ↦
        Set.toFinset_nonempty.mpr (hP.nonempty i)
      have hM_disj : Pairwise fun i j : Fin p ↦ Disjoint (M i) (M j) := fun i j hij ↦ by
        dsimp only
        rw [← Finset.disjoint_coe, hM_coe i, hM_coe j]
        exact hP.disjoint hij
      have hM_biUnion : (Finset.univ : Finset (Fin p)).biUnion M = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        obtain ⟨i, hi, _⟩ := hP.exists_unique_mem v
        exact ⟨i, Set.mem_toFinset.mpr hi⟩
      have hsum_card : ∑ i : Fin p, (M i).card = n := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hM_disj hij), hM_biUnion, Finset.card_univ,
          hcard]
      have hM_lt : ∀ i : Fin p, (M i).card < n := fun i ↦ by
        obtain ⟨j, hij⟩ : ∃ j : Fin p, j ≠ i := by
          by_cases h0 : i.val = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, h0] at h⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
        have hsub : ({i, j} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun m : Fin p ↦ (M m).card) hsub
        rw [Finset.sum_pair hij.symm, hsum_card] at hsum_ge
        have hj_pos : 1 ≤ (M j).card := (hM_ne j).card_pos
        omega
      obtain ⟨u₀, v₀, p_ham, hp_ham⟩ := hham
      let internalEdges : Fin p → Finset (Sym2 V) := fun i ↦
        G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ M i
      let crossEdges : Fin p → Finset (Sym2 V) := fun i ↦
        G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ M i) ∧ (∃ y ∈ e, y ∉ M i)
      have hedge_double_count :
          2 * ∑ i : Fin p, (internalEdges i).card + ∑ i : Fin p, (crossEdges i).card ≤
            2 * G.edgeFinset.card := by
        let E_int : Finset (Sym2 V) := Finset.univ.biUnion internalEdges
        let E_cross : Finset (Sym2 V) := Finset.univ.biUnion crossEdges
        have hE_int_sub : E_int ⊆ G.edgeFinset :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
        have hE_cross_sub : E_cross ⊆ G.edgeFinset :=
          Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
        have hdisj_ic : Disjoint E_int E_cross := by
          rw [Finset.disjoint_left]
          intro e he_int he_cross
          rw [Finset.mem_biUnion] at he_int he_cross
          obtain ⟨i, _, hi⟩ := he_int
          obtain ⟨j, _, hj⟩ := he_cross
          rw [Finset.mem_filter] at hi hj
          obtain ⟨x, hx_e, hx_j⟩ := hj.2.1
          obtain ⟨y, hy_e, hy_nj⟩ := hj.2.2
          by_cases hij : i = j
          · subst hij
            exact hy_nj (hi.2 y hy_e)
          · exact Finset.disjoint_left.mp (hM_disj hij) (hi.2 x hx_e) hx_j
        have hsum_un : E_int.card + E_cross.card ≤ G.edgeFinset.card := by
          rw [← Finset.card_union_of_disjoint hdisj_ic]
          exact Finset.card_le_card (Finset.union_subset hE_int_sub hE_cross_sub)
        have hdisj_int : Pairwise fun i j : Fin p ↦
            Disjoint (internalEdges i) (internalEdges j) := by
          intro i j hij
          rw [Finset.disjoint_left]
          intro e hei hej
          induction e using Sym2.ind with
          | _ a b =>
            rw [Finset.mem_filter] at hei hej
            exact Finset.disjoint_left.mp (hM_disj hij)
              (hei.2 a (Sym2.mem_mk_left _ _)) (hej.2 a (Sym2.mem_mk_left _ _))
        have hcard_int : ∑ i : Fin p, (internalEdges i).card = E_int.card :=
          (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_int hij)).symm
        have hcard_cross : ∑ i : Fin p, (crossEdges i).card ≤ 2 * E_cross.card := by
          have hrewrite : ∀ i : Fin p,
              (crossEdges i).card = ∑ e ∈ E_cross, if e ∈ crossEdges i then 1 else 0 := by
            intro i
            have hsub : crossEdges i ⊆ E_cross :=
              Finset.subset_biUnion_of_mem crossEdges (Finset.mem_univ i)
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const,
              smul_eq_mul, mul_one]
          simp_rw [hrewrite]
          rw [Finset.sum_comm]
          calc
            ∑ e ∈ E_cross, ∑ i : Fin p, (if e ∈ crossEdges i then 1 else 0)
                ≤ ∑ _e ∈ E_cross, 2 := by
                  refine Finset.sum_le_sum fun e _ ↦ ?_
                  induction e using Sym2.ind with
                  | _ u v =>
                    obtain ⟨iu, hiu, _⟩ := hP.exists_unique_mem u
                    obtain ⟨iv, hiv, _⟩ := hP.exists_unique_mem v
                    have hu_mem : u ∈ M iu := Set.mem_toFinset.mpr hiu
                    have hv_mem : v ∈ M iv := Set.mem_toFinset.mpr hiv
                    have hfilt_sub :
                        (Finset.univ.filter fun i : Fin p ↦ s(u, v) ∈ crossEdges i) ⊆
                          ({iu, iv} : Finset (Fin p)) := by
                      intro i hi
                      rw [Finset.mem_filter] at hi
                      have hcross := (Finset.mem_filter.mp hi.2).2.1
                      obtain ⟨x, hx_e, hx_i⟩ := hcross
                      rcases Sym2.mem_iff.mp hx_e with rfl | rfl
                      · have : i = iu := hP.eq_of_mem (Set.mem_toFinset.mp hx_i) hiu
                        simp [this]
                      · have : i = iv := hP.eq_of_mem (Set.mem_toFinset.mp hx_i) hiv
                        simp [this]
                    have hsum_filt :
                        ∑ i : Fin p, (if s(u, v) ∈ crossEdges i then 1 else 0) =
                          (Finset.univ.filter fun i : Fin p ↦ s(u, v) ∈ crossEdges i).card := by
                      rw [Finset.card_filter]
                    rw [hsum_filt]
                    exact (Finset.card_le_card hfilt_sub).trans Finset.card_le_two
            _ = 2 * E_cross.card := by simp [mul_comm]
        omega
      -- For each part i, bound internal edges via IH + Jensen and cross edges via runs
      have hpart_bound : ∀ i : Fin p,
          (1 / 4 : ℝ) * ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) ≤
            ((internalEdges i).card : ℝ) + (1 / 2 : ℝ) * ((crossEdges i).card : ℝ) := by
        intro i
        let c : V → Bool := fun v ↦ decide (v ∈ M i)
        let runs := contiguousRuns c p_ham.support
        let B_of : Fin runs.length → Finset V := fun k ↦ runs[k].2.toFinset
        let trueIdx : Finset (Fin runs.length) :=
          Finset.univ.filter fun k ↦ runs[k].1 = true
        have hp_ne : p_ham.support ≠ [] := Walk.support_ne_nil p_ham
        have hruns_ne : runs ≠ [] := contiguousRuns_ne_nil c hp_ne
        have htrue_ne : trueIdx.Nonempty := by
          obtain ⟨w₀, hw₀⟩ := hM_ne i
          have hw₀_supp : w₀ ∈ p_ham.support := hp_ham.mem_support w₀
          rw [← mem_biUnion_contiguousRuns_iff c p_ham.support w₀, Finset.mem_biUnion] at hw₀_supp
          obtain ⟨k, _, hk⟩ := hw₀_supp
          have hspec :=
            (contiguousRuns_mem_spec c p_ham.support runs[k] (List.getElem_mem _)).2
              w₀ (List.mem_toFinset.mp hk)
          have hcw : c w₀ = true := by simp [c, hw₀]
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm.trans hcw⟩⟩
        have hB_disj : Pairwise fun k₁ k₂ : Fin runs.length ↦ Disjoint (B_of k₁) (B_of k₂) :=
          contiguousRuns_blocks_disjoint_fin c hp_ham.isPath.support_nodup
        have hB_sub : ∀ k ∈ trueIdx, B_of k ⊆ M i := by
          intro k hk v hv
          have hk_true : runs[k].1 = true := (Finset.mem_filter.mp hk).2
          have hspec :=
            (contiguousRuns_mem_spec c p_ham.support runs[k] (List.getElem_mem _)).2
              v (List.mem_toFinset.mp hv)
          rw [hk_true] at hspec
          simpa [c] using hspec
        have hB_biUnion : trueIdx.biUnion B_of = M i := by
          ext v
          simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨k, hk, hv⟩
            exact hB_sub k hk hv
          · intro hv
            have hv_supp : v ∈ p_ham.support := hp_ham.mem_support v
            rw [← mem_biUnion_contiguousRuns_iff c p_ham.support v,
              Finset.mem_biUnion] at hv_supp
            obtain ⟨k, _, hk⟩ := hv_supp
            have hspec :=
              (contiguousRuns_mem_spec c p_ham.support runs[k] (List.getElem_mem _)).2
                v (List.mem_toFinset.mp hk)
            have hcv : c v = true := by simp [c, hv]
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.symm.trans hcv⟩, hk⟩
        have hsum_B : ∑ k ∈ trueIdx, (B_of k).card = (M i).card := by
          rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hB_disj hne), hB_biUnion]
        have hB_ih : ∀ k ∈ trueIdx,
            (1 / 4 : ℝ) * ((B_of k).card : ℝ) * Real.logb (d : ℝ) ((B_of k).card : ℝ) ≤
              ((G.induce (B_of k : Set V)).edgeFinset.card : ℝ) := by
          intro k hk
          have hne_blk :=
            (contiguousRuns_mem_spec c p_ham.support runs[k] (List.getElem_mem _)).1
          have hnd_blk :=
            (contiguousRuns_blocks_nodup c hp_ham.isPath.support_nodup).1
              runs[k] (List.getElem_mem _)
          have hch_blk :=
            (contiguousRuns_blocks_isChain c p_ham.isChain_adj_support).1
              runs[k] (List.getElem_mem _)
          have hham_k : (G.induce (B_of k : Set V)).HasHamiltonianPath :=
            hasHamiltonianPath_induce_of_isChain runs[k].2 hne_blk hnd_blk hch_blk
          have hB_ne : (B_of k : Set V).Nonempty := by
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_blk
            exact ⟨x, List.mem_toFinset.mpr hx⟩
          have hmw_k : (G.induce (B_of k : Set V)).HasModularWidth d := hmw.induce hB_ne
          have hcard_k : Fintype.card ↥(B_of k : Set V) = (B_of k).card := Fintype.card_coe _
          have hlt_k : (B_of k).card < n :=
            (Finset.card_le_card (hB_sub k hk)).trans_lt (hM_lt i)
          exact ih (B_of k).card hlt_k hcard_k hmw_k hham_k
        have hint_sum_le :
            ∑ k ∈ trueIdx, (G.induce (B_of k : Set V)).edgeFinset.card ≤
              (internalEdges i).card := by
          let blkEdges : Fin runs.length → Finset (Sym2 V) := fun k ↦
            (G.induce (B_of k : Set V)).edgeFinset.map
              ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
          have hsub : trueIdx.biUnion blkEdges ⊆ internalEdges i := by
            refine Finset.biUnion_subset.mpr fun k hk e he ↦ ?_
            rw [Finset.mem_map] at he
            obtain ⟨e', he', rfl⟩ := he
            induction e' using Sym2.ind with
            | _ a b =>
              simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, internalEdges,
                Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he' ⊢
              refine ⟨he', fun x hx ↦ ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact hB_sub k hk a.2
              · exact hB_sub k hk b.2
          have hdisj_blk : Pairwise fun k₁ k₂ : Fin runs.length ↦
              Disjoint (blkEdges k₁) (blkEdges k₂) := by
            intro k₁ k₂ hne
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            rw [Finset.mem_map] at he₁ he₂
            obtain ⟨e₁, _, rfl⟩ := he₁
            obtain ⟨e₂, _, heq⟩ := he₂
            induction e₁ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with
              | _ a₂ b₂ =>
                simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
                have ha₁ : a₁.1 ∈ B_of k₁ := a₁.2
                have ha₂ : a₁.1 ∈ B_of k₂ := by
                  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
                  · exact h ▸ a₂.2
                  · exact h ▸ b₂.2
                exact Finset.disjoint_left.mp (hB_disj hne) ha₁ ha₂
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj_blk hne)] at hcard
          simpa [blkEdges, Finset.card_map] using hcard
        let ℓ_i := trueIdx.card
        have hℓ_pos : 1 ≤ ℓ_i := htrue_ne.card_pos
        have hint_lb :
            (1 / 4 : ℝ) * ((M i).card : ℝ) *
                Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) ≤
              ((internalEdges i).card : ℝ) := by
          have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
          have hj := jensen_mul_logb hd1 trueIdx htrue_ne
            (fun k ↦ ((B_of k).card : ℝ)) (fun _ _ ↦ by positivity)
          have hsum_R : ∑ k ∈ trueIdx, ((B_of k).card : ℝ) = ((M i).card : ℝ) := by
            exact_mod_cast hsum_B
          rw [hsum_R] at hj
          have hℓ_posR : (0 : ℝ) < (ℓ_i : ℝ) := by exact_mod_cast hℓ_pos
          have hj_simp :
              ((M i).card : ℝ) * Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) ≤
                ∑ k ∈ trueIdx, ((B_of k).card : ℝ) * Real.logb (d : ℝ) ((B_of k).card : ℝ) := by
            calc
              ((M i).card : ℝ) * Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ))
                  = (ℓ_i : ℝ) * (((M i).card : ℝ) / (ℓ_i : ℝ) *
                      Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ))) := by field_simp
              _ ≤ ∑ k ∈ trueIdx,
                    ((B_of k).card : ℝ) * Real.logb (d : ℝ) ((B_of k).card : ℝ) := hj
          have hsum_ih :
              (1 / 4 : ℝ) *
                  ∑ k ∈ trueIdx, ((B_of k).card : ℝ) * Real.logb (d : ℝ) ((B_of k).card : ℝ) ≤
                ∑ k ∈ trueIdx, ((G.induce (B_of k : Set V)).edgeFinset.card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [← mul_assoc]
            exact hB_ih k hk
          have hint_R :
              ∑ k ∈ trueIdx, ((G.induce (B_of k : Set V)).edgeFinset.card : ℝ) ≤
                ((internalEdges i).card : ℝ) := by
            exact_mod_cast hint_sum_le
          have hquarter :
              (1 / 4 : ℝ) * (((M i).card : ℝ) *
                  Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ))) ≤
                (1 / 4 : ℝ) *
                  ∑ k ∈ trueIdx, ((B_of k).card : ℝ) * Real.logb (d : ℝ) ((B_of k).card : ℝ) :=
            mul_le_mul_of_nonneg_left hj_simp (by norm_num)
          rw [mul_assoc]
          exact (hquarter.trans hsum_ih).trans hint_R
        -- Cross-edge lower bound for part i
        let W_i : Finset V :=
          Finset.univ.filter fun w : V ↦ w ∉ M i ∧ ∃ u ∈ M i, G.Adj u w
        have hW_mul_le : (M i).card * W_i.card ≤ (crossEdges i).card := by
          have hsub : (M i ×ˢ W_i).image (fun uw ↦ s(uw.1, uw.2)) ⊆ crossEdges i := by
            intro e he
            rw [Finset.mem_image] at he
            obtain ⟨⟨u, w⟩, huw, rfl⟩ := he
            rw [Finset.mem_product] at huw
            obtain ⟨hu, hw⟩ := huw
            rw [Finset.mem_filter] at hw
            obtain ⟨_, hw_out, u₀', hu₀', hadj₀⟩ := hw
            have hadj : G.Adj u w := by
              have hmod := hP.isModule i
              have hwP : w ∉ P i := by rwa [← hM_coe i]
              have huP : u ∈ P i := by rwa [← hM_coe i]
              have hu₀P : u₀' ∈ P i := by rwa [← hM_coe i]
              exact (hmod.adj_iff_left hwP hu₀P huP).mp hadj₀
            dsimp only [crossEdges]
            rw [Finset.mem_filter, mem_edgeFinset]
            exact ⟨hadj, ⟨u, Sym2.mem_mk_left _ _, hu⟩, ⟨w, Sym2.mem_mk_right _ _, hw_out⟩⟩
          have hinj : Set.InjOn (fun uw : V × V ↦ s(uw.1, uw.2))
              ((M i ×ˢ W_i : Finset (V × V)) : Set (V × V)) := by
            rintro ⟨u₁, w₁⟩ h1 ⟨u₂, w₂⟩ h2 heq
            rw [Finset.mem_coe, Finset.mem_product] at h1 h2
            have hw₁ : w₁ ∉ M i := (Finset.mem_filter.mp h1.2).2.1
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd h2.1 hw₁
          have hcard_img :
              ((M i ×ˢ W_i).image (fun uw ↦ s(uw.1, uw.2))).card = (M i).card * W_i.card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_product]
          exact hcard_img ▸ Finset.card_le_card hsub
        have hW_ge_one : 1 ≤ W_i.card := by
          obtain ⟨j, hij⟩ : ∃ j : Fin p, j ≠ i := by
            by_cases h0 : i.val = 0
            · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, h0] at h⟩
            · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
          obtain ⟨u₁, hu₁⟩ := hM_ne i
          obtain ⟨w₀, hw₀⟩ := hM_ne j
          have hw₀_out : w₀ ∉ M i := Finset.disjoint_left.mp (hM_disj hij) hw₀
          obtain ⟨w⟩ := hconn.preconnected u₁ w₀
          obtain ⟨x, hx, y, hy, hadj⟩ := exists_cross_adj_of_walk hu₁ hw₀_out w
          exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, x, hx, hadj⟩⟩
        have hW_ge_pred : ℓ_i - 1 ≤ W_i.card := by
          have hruns_pos : 0 < runs.length := List.length_pos_of_ne_nil hruns_ne
          let lastIdx : Fin runs.length := ⟨runs.length - 1, Nat.sub_lt hruns_pos Nat.zero_lt_one⟩
          let trueNonLast : Finset (Fin runs.length) :=
            trueIdx.filter fun k ↦ k.val + 1 < runs.length
          have hsub_erase : trueIdx.erase lastIdx ⊆ trueNonLast := by
            intro k hk
            rw [Finset.mem_erase] at hk
            refine Finset.mem_filter.mpr ⟨hk.2, ?_⟩
            have hne_val : k.val ≠ runs.length - 1 := fun h ↦
              hk.1 (Fin.ext (by simpa [lastIdx] using h))
            omega
          have hcard_erase : ℓ_i - 1 ≤ trueNonLast.card := by
            have h1 : ℓ_i - 1 ≤ (trueIdx.erase lastIdx).card := by
              have := Finset.pred_card_le_card_erase (s := trueIdx) (a := lastIdx)
              simpa [ℓ_i] using this
            exact h1.trans (Finset.card_le_card hsub_erase)
          let nextHead : Fin runs.length → V := fun k ↦
            if hk : k.val + 1 < runs.length then
              runs[k.val + 1].2.head
                (contiguousRuns_mem_spec c p_ham.support runs[k.val + 1]
                  (List.getElem_mem _)).1
            else u₀
          have hnext_mem : ∀ k ∈ trueNonLast, nextHead k ∈ W_i := by
            intro k hk
            have hk_true : runs[k].1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
            have hk_lt : k.val + 1 < runs.length := (Finset.mem_filter.mp hk).2
            have hnext_eq : nextHead k =
                runs[k.val + 1].2.head
                  (contiguousRuns_mem_spec c p_ham.support runs[k.val + 1]
                    (List.getElem_mem _)).1 := by
              dsimp only [nextHead]
              split_ifs
              rfl
            rw [hnext_eq]
            have hne_col :=
              (List.isChain_iff_getElem.mp (contiguousRuns_isChain_ne c p_ham.support)) k.val hk_lt
            have hcol_next : runs[k.val + 1].1 = false := by
              change runs[k.val].1 ≠ runs[k.val + 1].1 at hne_col
              have hkt : runs[k.val].1 = true := hk_true
              cases hcn : runs[k.val + 1].1 <;> simp_all
            have hne_next : runs[k.val + 1].2 ≠ [] :=
              (contiguousRuns_mem_spec c p_ham.support runs[k.val + 1] (List.getElem_mem _)).1
            have hmem_next : runs[k.val + 1].2.head hne_next ∉ M i := by
              have hspec :=
                (contiguousRuns_mem_spec c p_ham.support runs[k.val + 1] (List.getElem_mem _)).2
                  (runs[k.val + 1].2.head hne_next) (List.head_mem hne_next)
              change c _ = runs[k.val + 1].1 at hspec
              rw [hcol_next] at hspec
              simpa [c] using hspec
            have hadj_chain :=
              (List.isChain_iff_getElem.mp
                (contiguousRuns_blocks_isChain c p_ham.isChain_adj_support).2) k.val hk_lt
            obtain ⟨h₁, h₂, hadj⟩ := hadj_chain
            have hu_mem : runs[k.val].2.getLast h₁ ∈ M i := by
              have hspec :=
                (contiguousRuns_mem_spec c p_ham.support runs[k.val] (List.getElem_mem _)).2
                  _ (List.getLast_mem h₁)
              have hkt : runs[k.val].1 = true := hk_true
              rw [hkt] at hspec
              simpa [c] using hspec
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hmem_next, runs[k.val].2.getLast h₁, hu_mem, hadj⟩
          have hinj_next : Set.InjOn nextHead (trueNonLast : Set (Fin runs.length)) := by
            intro k₁ hk₁ k₂ hk₂ heq
            have hk₁_lt : k₁.val + 1 < runs.length :=
              (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
            have hk₂_lt : k₂.val + 1 < runs.length :=
              (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
            have h1_mem : nextHead k₁ ∈ B_of ⟨k₁.val + 1, hk₁_lt⟩ := by
              dsimp only [nextHead]
              split_ifs
              exact List.mem_toFinset.mpr (List.head_mem _)
            have h2_mem : nextHead k₂ ∈ B_of ⟨k₂.val + 1, hk₂_lt⟩ := by
              dsimp only [nextHead]
              split_ifs
              exact List.mem_toFinset.mpr (List.head_mem _)
            by_contra hne
            have hne' : (⟨k₁.val + 1, hk₁_lt⟩ : Fin runs.length) ≠ ⟨k₂.val + 1, hk₂_lt⟩ := by
              intro heq'
              exact hne (Fin.ext (by have := congrArg Fin.val heq'; dsimp at this; omega))
            exact Finset.disjoint_left.mp (hB_disj hne') h1_mem (heq ▸ h2_mem)
          have himg_sub : trueNonLast.image nextHead ⊆ W_i := by
            intro w hw
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
            exact hnext_mem k hk
          calc
            ℓ_i - 1 ≤ trueNonLast.card := hcard_erase
            _ = (trueNonLast.image nextHead).card := (Finset.card_image_of_injOn hinj_next).symm
            _ ≤ W_i.card := Finset.card_le_card himg_sub
        have hcross_nat : (M i).card * max 1 (ℓ_i - 1) ≤ (crossEdges i).card :=
          (Nat.mul_le_mul_left _ (max_le hW_ge_one hW_ge_pred)).trans hW_mul_le
        have hcross_lb :
            (1 / 2 : ℝ) * ((M i).card : ℝ) * ((max 1 (ℓ_i - 1) : ℕ) : ℝ) ≤
              (1 / 2 : ℝ) * ((crossEdges i).card : ℝ) := by
          have hcast : ((M i).card : ℝ) * ((max 1 (ℓ_i - 1) : ℕ) : ℝ) ≤
              ((crossEdges i).card : ℝ) := by exact_mod_cast hcross_nat
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcast (by norm_num)
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hℓ0 : (ℓ_i : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ_i ≠ 0)
        have hMi0 : ((M i).card : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (hM_ne i).card_pos)
        have hlog_eq :
            Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) -
                Real.logb (d : ℝ) ((d : ℝ) * (ℓ_i : ℝ)) =
              Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) := by
          have hdl0 : (d : ℝ) * (ℓ_i : ℝ) ≠ 0 := by positivity
          rw [← Real.logb_div (by positivity) hdl0, mul_div_mul_left _ _ hd0]
        have hnonneg_tail := two_mul_max_sub_logb_nonneg hd hℓ_pos
        have halg :
            (1 / 4 : ℝ) * ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) ≤
              (1 / 4 : ℝ) * ((M i).card : ℝ) *
                  Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) +
                (1 / 2 : ℝ) * ((M i).card : ℝ) * ((max 1 (ℓ_i - 1) : ℕ) : ℝ) := by
          have hle_tail :
              Real.logb (d : ℝ) ((d : ℝ) * (ℓ_i : ℝ)) ≤ 2 * ((max 1 (ℓ_i - 1) : ℕ) : ℝ) :=
            sub_nonneg.mp hnonneg_tail
          have hmul :
              (1 / 4 : ℝ) * ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * (ℓ_i : ℝ)) ≤
                (1 / 4 : ℝ) * ((M i).card : ℝ) * (2 * ((max 1 (ℓ_i - 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_tail (by positivity)
          calc
            (1 / 4 : ℝ) * ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ))
                = (1 / 4 : ℝ) * ((M i).card : ℝ) *
                      (Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) -
                        Real.logb (d : ℝ) ((d : ℝ) * (ℓ_i : ℝ))) +
                    (1 / 4 : ℝ) * ((M i).card : ℝ) *
                      Real.logb (d : ℝ) ((d : ℝ) * (ℓ_i : ℝ)) := by ring
            _ ≤ (1 / 4 : ℝ) * ((M i).card : ℝ) *
                    Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) +
                  (1 / 4 : ℝ) * ((M i).card : ℝ) * (2 * ((max 1 (ℓ_i - 1) : ℕ) : ℝ)) := by
                rw [hlog_eq]
                exact add_le_add_right hmul _
            _ = (1 / 4 : ℝ) * ((M i).card : ℝ) *
                    Real.logb (d : ℝ) (((M i).card : ℝ) / (ℓ_i : ℝ)) +
                  (1 / 2 : ℝ) * ((M i).card : ℝ) * ((max 1 (ℓ_i - 1) : ℕ) : ℝ) := by ring
        exact halg.trans (add_le_add hint_lb hcross_lb)
      -- Sum part bounds and apply Jensen one final time
      have htotal_R :
          (1 / 4 : ℝ) *
              ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) ≤
            (G.edgeFinset.card : ℝ) := by
        have hsum_parts := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpart_bound i
        simp_rw [mul_assoc] at hsum_parts
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_parts
        have hdcR :
            2 * ∑ i : Fin p, ((internalEdges i).card : ℝ) +
                ∑ i : Fin p, ((crossEdges i).card : ℝ) ≤
              2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge_double_count
        have hdc_half :
            ∑ i : Fin p, ((internalEdges i).card : ℝ) +
                (1 / 2 : ℝ) * ∑ i : Fin p, ((crossEdges i).card : ℝ) ≤
              (G.edgeFinset.card : ℝ) := by
          linarith only [hdcR]
        exact hsum_parts.trans hdc_half
      have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hsum_split :
          ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) =
            (n : ℝ) + ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((M i).card : ℝ) := by
        have hterm : ∀ i : Fin p,
            ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) =
              ((M i).card : ℝ) + ((M i).card : ℝ) * Real.logb (d : ℝ) ((M i).card : ℝ) := by
          intro i
          have hMi0 : ((M i).card : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt (hM_ne i).card_pos)
          rw [Real.logb_mul hd0 hMi0, Real.logb_self_eq_one hd1]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsum_n : ∑ i : Fin p, ((M i).card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
        rw [hsum_n]
      have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
      have hj := jensen_mul_logb hd1 (Finset.univ : Finset (Fin p)) Finset.univ_nonempty
        (fun i : Fin p ↦ ((M i).card : ℝ)) (fun _ _ ↦ by positivity)
      have hsum_n : ∑ i : Fin p, ((M i).card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
      rw [hsum_n] at hj
      simp only [Finset.card_univ, Fintype.card_fin] at hj
      have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hj_simp :
          (n : ℝ) * Real.logb (d : ℝ) ((n : ℝ) / (p : ℝ)) ≤
            ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((M i).card : ℝ) := by
        calc
          (n : ℝ) * Real.logb (d : ℝ) ((n : ℝ) / (p : ℝ))
              = (p : ℝ) * (((n : ℝ) / (p : ℝ)) * Real.logb (d : ℝ) ((n : ℝ) / (p : ℝ))) := by
                field_simp
          _ ≤ ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((M i).card : ℝ) := hj
      have hcombine :
          (n : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((n : ℝ) / (p : ℝ))) ≤
            (n : ℝ) + ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((M i).card : ℝ) := by
        have hmul_log :
            (n : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((n : ℝ) / (p : ℝ))) =
              (n : ℝ) + (n : ℝ) * Real.logb (d : ℝ) ((n : ℝ) / (p : ℝ)) := by
          rw [Real.logb_mul hd0 (by positivity), Real.logb_self_eq_one hd1]
          ring
        rw [hmul_log]
        exact add_le_add le_rfl hj_simp
      have hlog_mono :
          Real.logb (d : ℝ) (n : ℝ) ≤ Real.logb (d : ℝ) ((d : ℝ) * ((n : ℝ) / (p : ℝ))) := by
        refine Real.logb_le_logb_of_le hd1 hnR_pos ?_
        have hpdR : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpd
        rw [mul_div_assoc', le_div_iff₀ hpR_pos, mul_comm (d : ℝ) (n : ℝ)]
        exact mul_le_mul_of_nonneg_left hpdR hnR_pos.le
      have hquarter_final :
          (1 / 4 : ℝ) * (n : ℝ) * Real.logb (d : ℝ) (n : ℝ) ≤
            (1 / 4 : ℝ) *
              ∑ i : Fin p, ((M i).card : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((M i).card : ℝ)) := by
        rw [hsum_split]
        have h1 : (n : ℝ) * Real.logb (d : ℝ) (n : ℝ) ≤
            (n : ℝ) * Real.logb (d : ℝ) ((d : ℝ) * ((n : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_mono hnR_pos.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1.trans hcombine) (by norm_num)
      exact hquarter_final.trans htotal_R

/-- Traceable graphs of modular-width at most `d` (`2 ≤ d`) on `n` vertices contain at least
`(1 / 4) * n * Real.logb d n` edges (`thm:lower_bound_modular_width`, `arXiv:2506.22269v1`,
Section 3). -/
theorem lower_bound_hasModularWidth {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmw : G.HasModularWidth d)
    (hham : G.HasHamiltonianPath) :
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) * Real.logb (d : ℝ) (Fintype.card V : ℝ) ≤
      (G.edgeFinset.card : ℝ) :=
  lower_bound_hasModularWidth_aux hd (Fintype.card V) rfl hmw hham

/-- **Theorem 11** (`thm:lower_bound_modular_width`, `arXiv:2506.22269v1`, Section 3):
Every traceable finite simple graph `G` on `n` vertices with `2 ≤ G.modularWidth` has at least
`(1 / 4) * n * Real.logb G.modularWidth n` edges. -/
theorem lower_bound_modular_width {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : 2 ≤ G.modularWidth)
    (hham : G.HasHamiltonianPath) :
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) *
        Real.logb (G.modularWidth : ℝ) (Fintype.card V : ℝ) ≤
      (G.edgeFinset.card : ℝ) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero]
  · exact lower_bound_hasModularWidth hd G.hasModularWidth_modularWidth hham

/-- Non-cograph form of **Theorem 11** (`thm:lower_bound_modular_width`, `arXiv:2506.22269v1`,
Section 3): every traceable finite non-cograph `G` satisfies `4 ≤ G.modularWidth` and hence has at
least `(1 / 4) * n * Real.logb G.modularWidth n` edges. -/
theorem lower_bound_modular_width_of_not_isCograph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcog : ¬ G.IsCograph)
    (hham : G.HasHamiltonianPath) :
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) *
        Real.logb (G.modularWidth : ℝ) (Fintype.card V : ℝ) ≤
      (G.edgeFinset.card : ℝ) :=
  lower_bound_modular_width
    (by have h4 := four_le_modularWidth_of_not_isCograph hcog; omega) hham

/-- Universal guarded form of **Theorem 11** (`thm:lower_bound_modular_width`,
`arXiv:2506.22269v1`, Section 3), covering both cographs (`G.modularWidth = 0`) and
non-cographs via base `max G.modularWidth 2`. -/
theorem lower_bound_modular_width_max {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hham : G.HasHamiltonianPath) :
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) *
        Real.logb ((max G.modularWidth 2 : ℕ) : ℝ) (Fintype.card V : ℝ) ≤
      (G.edgeFinset.card : ℝ) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero]
  · exact lower_bound_hasModularWidth (le_max_right _ _)
      (G.hasModularWidth_modularWidth.mono (le_max_left _ _)) hham

end LowerBound

/-! ### 2. Upper Bound via Iterated Substitution into `P_{2d}` -/

section UpperBound

@[reducible] private def mwUpperV (d : ℕ) : ℕ → Type
  | 0 => Fin d
  | m + 1 => (Fin d × mwUpperV d m) ⊕ Fin d

private instance instFintypeMwUpperV (d : ℕ) : ∀ m : ℕ, Fintype (mwUpperV d m)
  | 0 => inferInstanceAs (Fintype (Fin d))
  | m + 1 =>
    let _ := instFintypeMwUpperV d m
    inferInstanceAs (Fintype ((Fin d × mwUpperV d m) ⊕ Fin d))

private instance instDecidableEqMwUpperV (d : ℕ) : ∀ m : ℕ, DecidableEq (mwUpperV d m)
  | 0 => inferInstanceAs (DecidableEq (Fin d))
  | m + 1 =>
    let _ := instDecidableEqMwUpperV d m
    inferInstanceAs (DecidableEq ((Fin d × mwUpperV d m) ⊕ Fin d))

private def mwUpperGraph (d : ℕ) : ∀ m : ℕ, SimpleGraph (mwUpperV d m)
  | 0 => pathGraph d
  | m + 1 =>
    { Adj := fun a b ↦ match a, b with
        | .inl x, .inl y => x.1 = y.1 ∧ (mwUpperGraph d m).Adj x.2 y.2
        | .inl x, .inr j => x.1.val = j.val ∨ x.1.val = j.val + 1
        | .inr j, .inl y => y.1.val = j.val ∨ y.1.val = j.val + 1
        | .inr _, .inr _ => False
      symm.symm a b h := by
        cases a <;> cases b <;> simp only at h ⊢
        · exact ⟨h.1.symm, (mwUpperGraph d m).adj_symm h.2⟩
        · exact h
        · exact h
      loopless.irrefl a h := by
        cases a <;> simp only at h
        · exact (mwUpperGraph d m).loopless.irrefl _ h.2 }

private instance instDecidableRelMwUpperGraph (d : ℕ) :
    ∀ m : ℕ, DecidableRel (mwUpperGraph d m).Adj
  | 0 => inferInstanceAs (DecidableRel (pathGraph d).Adj)
  | m + 1 =>
    let _ := instDecidableRelMwUpperGraph d m
    fun a b ↦ by
      cases a <;> cases b <;> dsimp [mwUpperGraph] <;> exact inferInstance

private lemma mwUpperV_card_zero (d : ℕ) : Fintype.card (mwUpperV d 0) = d :=
  (Fintype.card_congr (Equiv.refl (Fin d) : mwUpperV d 0 ≃ Fin d)).trans (Fintype.card_fin d)

private lemma mwUpperV_card_succ (d m : ℕ) :
    Fintype.card (mwUpperV d (m + 1)) = d * Fintype.card (mwUpperV d m) + d := by
  have hcongr : Fintype.card (mwUpperV d (m + 1)) =
      Fintype.card ((Fin d × mwUpperV d m) ⊕ Fin d) := Fintype.card_congr (Equiv.refl _)
  rw [hcongr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

private lemma d_pow_succ_le_mwUpperV_card (d : ℕ) (hd : 1 ≤ d) :
    ∀ m : ℕ, d ^ (m + 1) ≤ Fintype.card (mwUpperV d m)
  | 0 => by rw [pow_one, mwUpperV_card_zero]
  | m + 1 => by
    have ih := d_pow_succ_le_mwUpperV_card d hd m
    rw [mwUpperV_card_succ, pow_succ']
    exact (Nat.mul_le_mul_left d ih).trans (Nat.le_add_right _ _)

@[reducible] private def mwFiberV (V : Type) : Bool → Type
  | true => V
  | false => Unit

private def mwFiberGraph {V : Type} (G : SimpleGraph V) :
    ∀ b : Bool, SimpleGraph (mwFiberV V b)
  | true => G
  | false => ⊤

private lemma mwFiberGraph_adj_cast_true {V : Type} (G : SimpleGraph V) {b : Bool}
    (hb : b = true) (h₁ h₂ : V = mwFiberV V b) (u₁ u₂ : V) :
    (mwFiberGraph G b).Adj (cast h₁ u₁) (cast h₂ u₂) ↔ G.Adj u₁ u₂ := by
  subst hb
  rfl

private lemma mwUpperGraph_hasModularWidth (d : ℕ) (hd : 2 ≤ d) :
    ∀ m : ℕ, (mwUpperGraph d m).HasModularWidth (2 * d)
  | 0 => by
    have : Nonempty (mwUpperV d 0) := ⟨(⟨0, by omega⟩ : Fin d)⟩
    have hcard : Nat.card (mwUpperV d 0) = d := by
      rw [Nat.card_eq_fintype_card, mwUpperV_card_zero]
    exact (mwUpperGraph d 0).hasModularWidth_card.mono (by omega)
  | m + 1 => by
    have ih := mwUpperGraph_hasModularWidth d hd m
    let p : Fin (2 * d) → Bool := fun i ↦ decide (i.val % 2 = 0)
    let W : Fin (2 * d) → Type := fun i ↦ mwFiberV (mwUpperV d m) (p i)
    let H : ∀ i : Fin (2 * d), SimpleGraph (W i) := fun i ↦
      mwFiberGraph (mwUpperGraph d m) (p i)
    have hH : ∀ i : Fin (2 * d), (H i).HasModularWidth (2 * d) := fun i ↦ by
      dsimp only [H, W]
      cases p i
      · exact (⊤ : SimpleGraph Unit).hasModularWidth_of_subsingleton (2 * d)
      · exact ih
    have hsubst : ((pathGraph (2 * d)).subst H).HasModularWidth (2 * d) := by
      simpa using HasModularWidth.subst (by omega : 0 < 2 * d) (pathGraph (2 * d)) H hH
    let toF : mwUpperV d (m + 1) → Σ i : Fin (2 * d), W i
      | .inl (j, u) =>
        ⟨⟨2 * j.val, by omega⟩,
          cast (by simp [W, p, mwFiberV]) u⟩
      | .inr j =>
        ⟨⟨2 * j.val + 1, by omega⟩,
          cast (by simp [W, p, mwFiberV]) ()⟩
    let invF : (Σ i : Fin (2 * d), W i) → mwUpperV d (m + 1)
      | ⟨i, x⟩ =>
        if h : i.val % 2 = 0 then
          .inl (⟨i.val / 2, by omega⟩,
            cast (by simp [W, p, h, mwFiberV]) x)
        else
          .inr ⟨i.val / 2, by omega⟩
    have hleft : Function.LeftInverse invF toF := fun x ↦ by
      rcases x with ⟨j, u⟩ | j
      · dsimp only [toF, invF]
        split_ifs with hmod
        · congr 1
          refine Prod.ext (Fin.ext (by dsimp; omega)) ?_
          apply eq_of_heq
          exact (cast_heq _ _).trans (cast_heq _ _)
        · exfalso
          exact hmod (by omega)
      · dsimp only [toF, invF]
        split_ifs with hmod
        · exfalso
          omega
        · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
    have hright : Function.RightInverse invF toF := fun ⟨i, x⟩ ↦ by
      dsimp only [invF]
      split_ifs with hmod
      · dsimp only [toF]
        refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
        exact (cast_heq _ _).trans (cast_heq _ _)
      · dsimp only [toF]
        refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
        have hpi : p i = false := by simp [p, hmod]
        have hUnit : Subsingleton (W i) := by
          dsimp only [W]
          rw [hpi]
          exact inferInstanceAs (Subsingleton Unit)
        have hx' : HEq (cast (by simp [W, p, mwFiberV]) () :
            W ⟨2 * (i.val / 2) + 1, by omega⟩)
            (cast (congrArg (mwFiberV (mwUpperV d m)) hpi).symm () : W i) :=
          (cast_heq _ ()).trans (cast_heq _ ()).symm
        exact hx'.trans (heq_of_eq (Subsingleton.elim _ x))
    have hmap_adj : ∀ {a b : mwUpperV d (m + 1)},
        ((pathGraph (2 * d)).subst H).Adj (toF a) (toF b) ↔
          (mwUpperGraph d (m + 1)).Adj a b := by
      intro a b
      rcases a with ⟨j₁, u₁⟩ | j₁ <;> rcases b with ⟨j₂, u₂⟩ | j₂
      · by_cases hj : j₁ = j₂
        · subst hj
          dsimp only [toF]
          rw [subst_adj_mk_same]
          have hp_eq : p ⟨2 * j₁.val, by omega⟩ = true := by simp [p]
          have hadj_iff : (H ⟨2 * j₁.val, by omega⟩).Adj
              (cast (by simp [W, p, mwFiberV]) u₁)
              (cast (by simp [W, p, mwFiberV]) u₂) ↔
              (mwUpperGraph d m).Adj u₁ u₂ :=
            mwFiberGraph_adj_cast_true (mwUpperGraph d m) hp_eq _ _ u₁ u₂
          rw [hadj_iff]
          simp [mwUpperGraph]
        · dsimp only [toF]
          have hne : (⟨2 * j₁.val, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j₂.val, by omega⟩ := by
            intro h
            exact hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          rw [subst_adj_mk_of_ne hne, pathGraph_adj]
          simp [mwUpperGraph, hj]
          omega
      · dsimp only [toF]
        have hne : (⟨2 * j₁.val, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j₂.val + 1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        rw [subst_adj_mk_of_ne hne, pathGraph_adj]
        simp only [mwUpperGraph]
        omega
      · dsimp only [toF]
        have hne : (⟨2 * j₁.val + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j₂.val, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          dsimp at this
          omega
        rw [subst_adj_mk_of_ne hne, pathGraph_adj]
        simp only [mwUpperGraph]
        omega
      · by_cases hj : j₁ = j₂
        · subst hj
          dsimp only [toF]
          rw [subst_adj_mk_same]
          simp [mwUpperGraph]
        · dsimp only [toF]
          have hne :
              (⟨2 * j₁.val + 1, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * j₂.val + 1, by omega⟩ := by
            intro h
            exact hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          rw [subst_adj_mk_of_ne hne, pathGraph_adj]
          simp [mwUpperGraph]
          omega
    let eIso : mwUpperGraph d (m + 1) ≃g (pathGraph (2 * d)).subst H :=
      ⟨⟨toF, invF, hleft, hright⟩, hmap_adj⟩
    exact eIso.hasModularWidth_iff.mpr hsubst

private def mwPrefixWalk (d m : ℕ) (sup : List (mwUpperV d m)) :
    ∀ k : ℕ, k ≤ d → List (mwUpperV d (m + 1))
  | 0, _ => []
  | k + 1, hk =>
    mwPrefixWalk d m sup k (by omega) ++
      (sup.map fun u ↦ .inl (⟨k, hk⟩, u)) ++ [.inr ⟨k, hk⟩]

private lemma mwUpperGraph_hasHamiltonianPath (d : ℕ) (hd : 2 ≤ d) :
    ∀ m : ℕ, (mwUpperGraph d m).HasHamiltonianPath
  | 0 => by
    let l : List (mwUpperV d 0) := List.finRange d
    have hne : l ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff]
      dsimp only [l]
      rw [List.length_finRange]
      omega
    have hnd : l.Nodup := List.nodup_finRange d
    have hch : l.IsChain (mwUpperGraph d 0).Adj := by
      dsimp only [l, mwUpperGraph]
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_finRange] at hi
      simp only [List.getElem_finRange, pathGraph_adj]
      left
      rfl
    let p := Walk.ofSupport l hne hch
    have hp_path : p.IsPath := by
      rw [Walk.isPath_def, Walk.support_ofSupport]
      exact hnd
    refine ⟨l.head hne, l.getLast hne, p, hp_path.isHamiltonian_of_mem fun x ↦ ?_⟩
    rw [Walk.support_ofSupport]
    exact List.mem_finRange x
  | m + 1 => by
    obtain ⟨uStart, uEnd, pH, hpH⟩ := mwUpperGraph_hasHamiltonianPath d hd m
    let block : Fin d → List (mwUpperV d (m + 1)) := fun j ↦
      pH.support.map fun u ↦ .inl (j, u)
    let l := mwPrefixWalk d m pH.support d (le_refl d)
    have hp_ne : pH.support ≠ [] := Walk.support_ne_nil pH
    have hp_nd : pH.support.Nodup := hpH.isPath.support_nodup
    have hblock_ne : ∀ j : Fin d, block j ≠ [] := fun j ↦ by
      dsimp only [block]
      rw [ne_eq, List.map_eq_nil_iff]
      exact hp_ne
    have hblock_nd : ∀ j : Fin d, (block j).Nodup := fun j ↦
      hp_nd.map fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
    have hblock_ch : ∀ j : Fin d, (block j).IsChain (mwUpperGraph d (m + 1)).Adj := fun j ↦ by
      dsimp only [block]
      rw [List.isChain_map]
      exact pH.isChain_adj_support.imp fun _ _ h ↦ ⟨rfl, h⟩
    have hp_head : pH.support.head? = some uStart := by
      rw [List.head?_eq_some_head hp_ne, Walk.head_support]
    have hp_last : pH.support.getLast? = some uEnd := by
      rw [List.getLast?_eq_some_getLast hp_ne, Walk.getLast_support]
    have hwalk_spec : ∀ k (hk : k ≤ d),
        (mwPrefixWalk d m pH.support k hk).Nodup ∧
        (mwPrefixWalk d m pH.support k hk).IsChain (mwUpperGraph d (m + 1)).Adj ∧
        (∀ hk1 : 1 ≤ k,
          mwPrefixWalk d m pH.support k hk ≠ [] ∧
          (mwPrefixWalk d m pH.support k hk).getLast? = some (.inr ⟨k - 1, by omega⟩)) ∧
        (∀ x : mwUpperV d (m + 1), x ∈ mwPrefixWalk d m pH.support k hk ↔
          (∃ j : Fin d, ∃ u : mwUpperV d m, j.val < k ∧ x = .inl (j, u)) ∨
          (∃ j : Fin d, j.val < k ∧ x = .inr j)) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨List.nodup_nil, .nil, fun hk1 ↦ (by omega), fun x ↦ ?_⟩
        simp [mwPrefixWalk]
      | succ k' ih =>
        obtain ⟨ih_nd, ih_ch, ih_last, ih_mem⟩ := ih (by omega)
        let cur := block ⟨k', hk⟩
        let mid : mwUpperV d (m + 1) := .inr ⟨k', hk⟩
        have hcur_ne := hblock_ne ⟨k', hk⟩
        have hcur_nd := hblock_nd ⟨k', hk⟩
        have hcur_ch := hblock_ch ⟨k', hk⟩
        have hcur_head : cur.head? = some (.inl (⟨k', hk⟩, uStart)) := by
          dsimp only [cur, block]
          rw [List.head?_map, hp_head]
          rfl
        have hcur_last : cur.getLast? = some (.inl (⟨k', hk⟩, uEnd)) := by
          dsimp only [cur, block]
          rw [List.getLast?_map, hp_last]
          rfl
        have hdisj_cur : ∀ a ∈ mwPrefixWalk d m pH.support k' (by omega), a ∉ cur := by
          intro a ha hac
          simp only [cur, block, List.mem_map] at hac
          obtain ⟨u, _, rfl⟩ := hac
          rcases (ih_mem _).mp ha with ⟨j, u', hj, heq⟩ | ⟨j, _, heq⟩
          · have hval : k' = j.val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
            omega
          · simp at heq
        have hnot_mid : mid ∉ mwPrefixWalk d m pH.support k' (by omega) ++ cur := by
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · rcases (ih_mem mid).mp h1 with ⟨j, u, _, heq⟩ | ⟨j, hj, heq⟩
            · simp [mid] at heq
            · have hval : k' = j.val := congrArg Fin.val (Sum.inr.inj heq)
              omega
          · simp only [cur, block, List.mem_map] at h2
            obtain ⟨u, _, heq⟩ := h2
            simp [mid] at heq
        have hnd_all :
            (mwPrefixWalk d m pH.support k' (by omega) ++ cur ++ [mid]).Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_append.mpr ⟨ih_nd, hcur_nd, fun a ha b hb hab ↦
            hdisj_cur a ha (hab ▸ hb)⟩, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          subst hab
          exact hnot_mid ha
        have hch_pref_cur :
            (mwPrefixWalk d m pH.support k' (by omega) ++ cur).IsChain
              (mwUpperGraph d (m + 1)).Adj := by
          refine List.isChain_append.mpr ⟨ih_ch, hcur_ch, ?_⟩
          intro x hx y hy
          cases k' with
          | zero =>
            simp [mwPrefixWalk] at hx
          | succ k'' =>
            obtain ⟨_, hlast_eq⟩ := ih_last (by omega)
            rw [hlast_eq, Option.mem_some_iff] at hx
            rw [hcur_head, Option.mem_some_iff] at hy
            rw [← hx, ← hy]
            dsimp [mwUpperGraph]
            right
            rfl
        have hch_all :
            (mwPrefixWalk d m pH.support k' (by omega) ++ cur ++ [mid]).IsChain
              (mwUpperGraph d (m + 1)).Adj := by
          refine List.isChain_append.mpr ⟨hch_pref_cur, .singleton _, ?_⟩
          intro x hx y hy
          rw [List.getLast?_append_of_ne_nil _ hcur_ne, hcur_last, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          rw [← hx, ← hy]
          dsimp [mwUpperGraph]
          left
          rfl
        have hne_all : mwPrefixWalk d m pH.support (k' + 1) hk ≠ [] := by
          change mwPrefixWalk d m pH.support k' (by omega) ++ cur ++ [mid] ≠ []
          simp
        have hlast_all :
            (mwPrefixWalk d m pH.support (k' + 1) hk).getLast? = some (.inr ⟨k', hk⟩) := by
          change (mwPrefixWalk d m pH.support k' (by omega) ++ cur ++ [mid]).getLast? = _
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        have hmem_all :
            ∀ x : mwUpperV d (m + 1), x ∈ mwPrefixWalk d m pH.support (k' + 1) hk ↔
              (∃ j : Fin d, ∃ u : mwUpperV d m, j.val < k' + 1 ∧ x = .inl (j, u)) ∨
              (∃ j : Fin d, j.val < k' + 1 ∧ x = .inr j) := by
          intro x
          change x ∈ mwPrefixWalk d m pH.support k' (by omega) ++ cur ++ [mid] ↔ _
          constructor
          · intro hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · rcases List.mem_append.mp hx1 with hx1a | hx1b
              · rcases (ih_mem _).mp hx1a with ⟨j, u, hj, rfl⟩ | ⟨j, hj, rfl⟩
                · exact Or.inl ⟨j, u, by omega, rfl⟩
                · exact Or.inr ⟨j, by omega, rfl⟩
              · simp only [cur, block, List.mem_map] at hx1b
                obtain ⟨u, _, rfl⟩ := hx1b
                exact Or.inl ⟨⟨k', hk⟩, u, by dsimp; omega, rfl⟩
            · rw [List.mem_singleton] at hx2
              subst hx2
              exact Or.inr ⟨⟨k', hk⟩, by dsimp; omega, rfl⟩
          · rintro (⟨j, u, hj, rfl⟩ | ⟨j, hj, rfl⟩)
            · by_cases hjk : j.val < k'
              · exact List.mem_append_left _ (List.mem_append_left _
                  ((ih_mem _).mpr (Or.inl ⟨j, u, hjk, rfl⟩)))
              · have hjeq : j = ⟨k', hk⟩ := Fin.ext (by dsimp; omega)
                subst hjeq
                exact List.mem_append_left _ (List.mem_append_right _
                  (List.mem_map.mpr ⟨u, hpH.mem_support u, rfl⟩))
            · by_cases hjk : j.val < k'
              · exact List.mem_append_left _ (List.mem_append_left _
                  ((ih_mem _).mpr (Or.inr ⟨j, hjk, rfl⟩)))
              · have hjeq : j = ⟨k', hk⟩ := Fin.ext (by dsimp; omega)
                rw [hjeq]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        exact ⟨hnd_all, hch_all, fun _ ↦ ⟨hne_all, hlast_all⟩, hmem_all⟩
    obtain ⟨hl_nd, hl_ch, hl_ne, hl_mem⟩ := hwalk_spec d (le_refl d)
    have hne : l ≠ [] := (hl_ne (by omega)).1
    let q := Walk.ofSupport l hne hl_ch
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def, Walk.support_ofSupport]
      exact hl_nd
    refine ⟨l.head hne, l.getLast hne, q, hq_path.isHamiltonian_of_mem fun x ↦ ?_⟩
    rw [Walk.support_ofSupport, hl_mem]
    cases x with
    | inl ju => exact Or.inl ⟨ju.1, ju.2, ju.1.isLt, rfl⟩
    | inr j => exact Or.inr ⟨j, j.isLt, rfl⟩

private lemma mwUpperGraph_card_edgeFinset_le (d : ℕ) (hd : 2 ≤ d) :
    ∀ m : ℕ, (mwUpperGraph d m).edgeFinset.card ≤ 2 * (m + 1) * Fintype.card (mwUpperV d m)
  | 0 => by
    let pathEdges : Finset (Sym2 (mwUpperV d 0)) :=
      (Finset.univ : Finset (Fin (d - 1))).image fun i ↦
        s((⟨i.val, by omega⟩ : Fin d), (⟨i.val + 1, by omega⟩ : Fin d))
    have hsub : (mwUpperGraph d 0).edgeFinset ⊆ pathEdges := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (pathGraph d).Adj a b :=
          ((mwUpperGraph d 0).mem_edgeSet).mp ((mem_edgeFinset).mp he)
        rw [pathGraph_adj] at hadj
        rcases hadj with h | h
        · refine Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
          exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
        · refine Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_swap]
          exact congrArg₂ (fun x y ↦ s(x, y)) (Fin.ext h) (Fin.ext rfl)
    have hcard : pathEdges.card ≤ d - 1 := (Finset.card_image_le).trans (by simp)
    have hle := (Finset.card_le_card hsub).trans hcard
    rw [mwUpperV_card_zero]
    omega
  | m + 1 => by
    have ih := mwUpperGraph_card_edgeFinset_le d hd m
    let G := mwUpperGraph d (m + 1)
    let copyPart : Fin d → Finset (Sym2 (mwUpperV d (m + 1))) := fun j ↦
      (mwUpperGraph d m).edgeFinset.map
        ⟨Sym2.map fun u ↦ .inl (j, u),
          Sym2.map.injective fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩
    let leftBridges : Finset (Sym2 (mwUpperV d (m + 1))) :=
      (Finset.univ : Finset (Fin d × mwUpperV d m)).image fun x ↦ s(.inl x, .inr x.1)
    let rightBridges : Finset (Sym2 (mwUpperV d (m + 1))) :=
      (Finset.univ : Finset (Fin d × mwUpperV d m)).image fun x ↦
        s(.inl x, .inr ⟨x.1.val - 1, by omega⟩)
    have hsub : G.edgeFinset ⊆ (Finset.univ.biUnion copyPart) ∪ leftBridges ∪ rightBridges := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := (G.mem_edgeSet).mp ((mem_edgeFinset).mp he)
        rcases a with x | i
        · rcases b with y | j
          · dsimp [G, mwUpperGraph] at hadj
            refine Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨x.1, Finset.mem_univ x.1, ?_⟩))
            refine Finset.mem_map.mpr ⟨s(x.2, y.2),
              by rw [mem_edgeFinset, mem_edgeSet]; exact hadj.2, ?_⟩
            dsimp only [Function.Embedding.coeFn_mk]
            rw [Sym2.map_mk]
            exact congrArg₂ (fun u v ↦ s(Sum.inl u, Sum.inl v))
              (Prod.ext rfl rfl) (Prod.ext hadj.1 rfl)
          · dsimp [G, mwUpperGraph] at hadj
            rcases hadj with h | h
            · refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩))
              exact congrArg (fun k ↦ s(Sum.inl x, Sum.inr k)) (Fin.ext h)
            · refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, ?_⟩)
              exact congrArg (fun k ↦ s(Sum.inl x, Sum.inr k)) (Fin.ext (by dsimp; omega))
        · rcases b with y | j
          · dsimp [G, mwUpperGraph] at hadj
            rcases hadj with h | h
            · refine Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩))
              rw [Sym2.eq_swap]
              exact congrArg (fun k ↦ s(Sum.inr k, Sum.inl y)) (Fin.ext h)
            · refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩)
              rw [Sym2.eq_swap]
              exact congrArg (fun k ↦ s(Sum.inr k, Sum.inl y)) (Fin.ext (by dsimp; omega))
          · exact False.elim hadj
    have hc_copy : ∀ j : Fin d, (copyPart j).card = (mwUpperGraph d m).edgeFinset.card :=
      fun j ↦ by dsimp only [copyPart]; exact Finset.card_map _
    have hc_union :
        (Finset.univ.biUnion copyPart).card ≤ d * (mwUpperGraph d m).edgeFinset.card := by
      calc
        (Finset.univ.biUnion copyPart).card ≤ ∑ j : Fin d, (copyPart j).card :=
          Finset.card_biUnion_le
        _ = ∑ _j : Fin d, (mwUpperGraph d m).edgeFinset.card :=
          Finset.sum_congr rfl fun j _ ↦ hc_copy j
        _ = d * (mwUpperGraph d m).edgeFinset.card := by simp
    have hc_left : leftBridges.card ≤ d * Fintype.card (mwUpperV d m) :=
      (Finset.card_image_le).trans (by simp [Fintype.card_prod, Fintype.card_fin])
    have hc_right : rightBridges.card ≤ d * Fintype.card (mwUpperV d m) :=
      (Finset.card_image_le).trans (by simp [Fintype.card_prod, Fintype.card_fin])
    have hcard_total :
        G.edgeFinset.card ≤
          d * (mwUpperGraph d m).edgeFinset.card + 2 * (d * Fintype.card (mwUpperV d m)) :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans
          ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans (by omega)))
    have hmul_ih :
        d * (mwUpperGraph d m).edgeFinset.card ≤
          d * (2 * (m + 1) * Fintype.card (mwUpperV d m)) :=
      Nat.mul_le_mul_left d ih
    rw [mwUpperV_card_succ]
    nlinarith

/-- **Theorem 12** (`thm:upper_bound_modular_width`, `arXiv:2506.22269v1`, Section 3):
For every `d ≥ 2` and infinitely many `n`, there exists a traceable finite simple graph `G` on `n`
vertices with `G.modularWidth ≤ 2 * d` and at most `2 * n * Real.logb d n` edges. -/
theorem upper_bound_modular_width (d : ℕ) (hd : 2 ≤ d) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧ G.HasHamiltonianPath ∧ G.modularWidth ≤ 2 * d ∧
        (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) * Real.logb (d : ℝ) (n : ℝ) := by
  let n := Fintype.card (mwUpperV d N)
  let G₀ := mwUpperGraph d N
  let eEquiv : mwUpperV d N ≃ Fin n := Fintype.equivFin (mwUpperV d N)
  let G : SimpleGraph (Fin n) := G₀.comap eEquiv.symm
  let instDec : DecidableRel G.Adj := fun a b ↦
    decidable_of_iff (G₀.Adj (eEquiv.symm a) (eEquiv.symm b)) (by simp [G])
  let eIso : G₀ ≃g G :=
    { toFun := eEquiv
      invFun := eEquiv.symm
      left_inv := eEquiv.symm_apply_apply
      right_inv := eEquiv.apply_symm_apply
      map_rel_iff' := by simp [G] }
  have hpow_le_n : d ^ (N + 1) ≤ n := d_pow_succ_le_mwUpperV_card d (by omega) N
  have hnN : N ≤ n := by
    have h1 : N < 2 ^ (N + 1) := (Nat.lt_succ_self N).trans (Nat.lt_pow_self (by norm_num : 1 < 2))
    have h2 : 2 ^ (N + 1) ≤ d ^ (N + 1) := Nat.pow_le_pow_left hd (N + 1)
    omega
  have hham : G.HasHamiltonianPath :=
    eIso.hasHamiltonianPath_iff.mp (mwUpperGraph_hasHamiltonianPath d hd N)
  have hmw : G.modularWidth ≤ 2 * d := by
    rw [← eIso.modularWidth_eq]
    exact (mwUpperGraph_hasModularWidth d hd N).modularWidth_le
  have hedge_eq : G.edgeFinset.card = G₀.edgeFinset.card := by
    let fSym : Sym2 (mwUpperV d N) ≃ Sym2 (Fin n) :=
      { toFun := Sym2.map eEquiv
        invFun := Sym2.map eEquiv.symm
        left_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp
        right_inv := fun s ↦ by induction s using Sym2.ind with | _ x y => simp }
    refine Finset.card_bij (fun s _ ↦ fSym.symm s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ fSym.symm.injective h)
      (fun s hs ↦ ⟨fSym s, ?_, fSym.symm_apply_apply s⟩)
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
    · induction s using Sym2.ind with
      | _ x y => rw [mem_edgeFinset] at hs ⊢; simpa [fSym, G] using hs
  have hedge_nat : G.edgeFinset.card ≤ 2 * (N + 1) * n := by
    rw [hedge_eq]
    exact mwUpperGraph_card_edgeFinset_le d hd N
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_ge : ((N : ℝ) + 1) ≤ Real.logb (d : ℝ) (n : ℝ) := by
    have hpowR : (d : ℝ) ^ (N + 1) ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    have hle := Real.logb_le_logb_of_le hd1 (pow_pos hd0 (N + 1)) hpowR
    have hlog_pow : Real.logb (d : ℝ) ((d : ℝ) ^ (N + 1)) = (N : ℝ) + 1 := by
      rw [Real.logb, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hld : Real.log (d : ℝ) ≠ 0 := (Real.log_pos hd1).ne'
      field_simp
    exact hlog_pow.symm.trans_le hle
  have hedge_R : (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) * Real.logb (d : ℝ) (n : ℝ) := by
    have hcast : (G.edgeFinset.card : ℝ) ≤ 2 * ((N : ℝ) + 1) * (n : ℝ) := by
      exact_mod_cast hedge_nat
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  exact ⟨n, G, instDec, hnN, hham, hmw, hedge_R⟩

end UpperBound

end Papers.arxiv_2506_22269
