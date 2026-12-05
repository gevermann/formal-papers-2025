module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_19681.Constructions
public import Papers.arxiv_2510_19681.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_19681.Appendix

/-!
# The Ahlswede--Katona Theorem and Asymptotic Cherry Density Bound

Complete proof of the classical Ahlswede--Katona theorem maximizing the number of 2-edge stars
(cherries) and the first Zagreb index among graphs with a prescribed number of vertices and edges,
together with exact edge-count and first Zagreb index formulas for the quasi-clique $C(n, m)$ and
quasi-star $S(n, m)$ constructions and the asymptotic cherry density upper bound, formalized under
standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* **Quasi-clique and quasi-star edge counts and first Zagreb indices**:
  `card_edgeFinset_quasiClique`, `quasiClique_mem_graphFamilyEdges`,
  `firstZagrebIndex_quasiClique`, `card_edgeFinset_quasiStar`, `quasiStar_mem_graphFamilyEdges`,
  `firstZagrebIndex_quasiStar`.
* **Exact Ahlswede--Katona theorem**:
  `firstZagrebIndex_le_max_quasiStar_quasiClique`,
  `copyCount_cherryGraph_le_max_quasiStar_quasiClique`,
  `copyCount_cherryGraph_le_max_of_fintype`.
* **Quantitative and asymptotic cherry density bounds**:
  `max_cherry_asymptotic_eq`, `cherryDensity_le_max_add_two_div_sub_two`,
  `eventually_cherryDensity_le_max_add`.

## Source correspondence

Corresponds to Section 1.1 (`Star_main_revision.tex`,
lines 141--185): `\label{THM:AK78S2}` and the asymptotic cherry density display on lines 176--184
(`arXiv:2510.19681`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Finset Filter

namespace Papers.arxiv_2510_19681

/-! ### 1. Edge Counts and First Zagreb Index of Quasi-Cliques and Quasi-Stars -/

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, mul_add, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma quasiCliqueK_le_of_pos {n m : ℕ} (hm0 : 0 < m) (hm : m ≤ n.choose 2) :
    quasiCliqueK m ≤ n := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hc0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  by_contra hgt
  have hc : (n + 1).choose 2 ≤ (quasiCliqueK m).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [choose_two_succ] at hc
  have hle := choose_two_quasiCliqueK_le m
  omega

private lemma quasiCliqueK_lt_of_quasiCliqueL_pos {n m : ℕ} (hl : 0 < quasiCliqueL m)
    (hm : m ≤ n.choose 2) : quasiCliqueK m < n := by
  have hm0 : 0 < m := by have := quasiCliqueK_choose_two_add_quasiCliqueL m; omega
  have hkle : quasiCliqueK m ≤ n := quasiCliqueK_le_of_pos hm0 hm
  by_contra hge
  have heq : quasiCliqueK m = n := by omega
  have hdecomp := quasiCliqueK_choose_two_add_quasiCliqueL m
  rw [heq] at hdecomp
  omega

private lemma card_filter_val_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ v.1 < a) = a := by
  let e : {v : Fin n // v.1 < a} ≃ Fin a :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩, fun i ↦ ⟨⟨i.1, i.2.trans_le ha⟩, i.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

private lemma card_filter_val_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b) = b - a := by
  have hsub : (Finset.univ.filter fun v : Fin n ↦ v.1 < a) ⊆
      (Finset.univ.filter fun v : Fin n ↦ v.1 < b) := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
  have hsdiff : (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b) =
      (Finset.univ.filter fun v : Fin n ↦ v.1 < b) \
        (Finset.univ.filter fun v : Fin n ↦ v.1 < a) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; omega
  rw [hsdiff, Finset.card_sdiff_of_subset hsub, card_filter_val_lt hb,
    card_filter_val_lt (hab.trans hb)]

private lemma degree_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) (u : Fin n) :
    (quasiClique n m).degree u =
      if u.1 < quasiCliqueL m then quasiCliqueK m
      else if u.1 < quasiCliqueK m then quasiCliqueK m - 1
      else if u.1 = quasiCliqueK m then quasiCliqueL m
      else 0 := by
  rw [← (quasiClique n m).card_neighborFinset_eq_degree]
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · have hempty : (quasiClique n 0).neighborFinset u = ∅ := by
      ext v; simp [quasiClique_zero_edges]
    rw [hempty, Finset.card_empty]
    simp only [quasiCliqueK_zero, quasiCliqueL_zero]
    split_ifs <;> omega
  · set k := quasiCliqueK m
    set l := quasiCliqueL m
    have hkle : k ≤ n := quasiCliqueK_le_of_pos hm0 hm
    have hlk : l < k := quasiCliqueL_lt_quasiCliqueK m
    split_ifs with hul huk hueq
    · have hkn : k < n := quasiCliqueK_lt_of_quasiCliqueL_pos (by omega) hm
      let vk : Fin n := ⟨k, hkn⟩
      have hnb : (quasiClique n m).neighborFinset u =
          insert vk ((Finset.univ.filter fun v : Fin n ↦ v.1 < k).erase u) := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, quasiClique_adj, Finset.mem_insert,
          Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, vk, Fin.ext_iff]
        omega
      have hmem : u ∈ Finset.univ.filter fun v : Fin n ↦ v.1 < k := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hnb, Finset.card_insert_of_notMem (by simp [vk]), Finset.card_erase_of_mem hmem,
        card_filter_val_lt hkle]
      omega
    · have hnb : (quasiClique n m).neighborFinset u =
          (Finset.univ.filter fun v : Fin n ↦ v.1 < k).erase u := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, quasiClique_adj, Finset.mem_erase,
          Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hmem : u ∈ Finset.univ.filter fun v : Fin n ↦ v.1 < k := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact huk
      rw [hnb, Finset.card_erase_of_mem hmem, card_filter_val_lt hkle]
    · have hnb : (quasiClique n m).neighborFinset u =
          Finset.univ.filter fun v : Fin n ↦ v.1 < l := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, quasiClique_adj, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      rw [hnb, card_filter_val_lt (by omega)]
    · have hnb : (quasiClique n m).neighborFinset u = ∅ := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, quasiClique_adj, Finset.notMem_empty,
          iff_false]
        omega
      rw [hnb, Finset.card_empty]

private lemma sum_quasiClique_piecewise {n m : ℕ} (hm : m ≤ n.choose 2) (f : ℕ → ℕ)
    (hf0 : f 0 = 0) :
    (∑ u : Fin n,
      f (if u.1 < quasiCliqueL m then quasiCliqueK m
         else if u.1 < quasiCliqueK m then quasiCliqueK m - 1
         else if u.1 = quasiCliqueK m then quasiCliqueL m
         else 0)) =
      quasiCliqueL m * f (quasiCliqueK m) +
        (quasiCliqueK m - quasiCliqueL m) * f (quasiCliqueK m - 1) +
        if 0 < quasiCliqueL m then f (quasiCliqueL m) else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · simp only [quasiCliqueK_zero, quasiCliqueL_zero, Nat.not_lt_zero, ↓reduceIte,
      Nat.sub_self, zero_mul, add_zero, zero_add, hf0]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs <;> exact hf0
  · set k := quasiCliqueK m
    set l := quasiCliqueL m
    have hkle : k ≤ n := quasiCliqueK_le_of_pos hm0 hm
    have hlk : l < k := quasiCliqueL_lt_quasiCliqueK m
    have hterm : ∀ u : Fin n,
        f (if u.1 < l then k else if u.1 < k then k - 1 else if u.1 = k then l else 0) =
          (if u.1 < l then f k else 0) +
          (if l ≤ u.1 ∧ u.1 < k then f (k - 1) else 0) +
          (if u.1 = k then f l else 0) := fun u ↦ by
      split_ifs <;> simp_all <;> omega
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ u : Fin n, if u.1 < l then f k else 0) = l * f k := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_filter_val_lt (by omega)]
    have hs2 : (∑ u : Fin n, if l ≤ u.1 ∧ u.1 < k then f (k - 1) else 0) =
        (k - l) * f (k - 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        card_filter_val_Ico hlk.le hkle]
    have hs3 : (∑ u : Fin n, if u.1 = k then f l else 0) =
        if 0 < l then f l else 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le l) with hl0 | hlpos
      · simp [← hl0, hf0]
      · have hkn : k < n := quasiCliqueK_lt_of_quasiCliqueL_pos hlpos hm
        have hflt : (Finset.univ.filter fun u : Fin n ↦ u.1 = k) = {⟨k, hkn⟩} := by
          ext u; simp [Fin.ext_iff]
        rw [← Finset.sum_filter, hflt, Finset.sum_singleton]
        simp [hlpos]
    rw [hs1, hs2, hs3]

/-- For `m ≤ n.choose 2`, the quasi-clique `quasiClique n m` has `m` edges. -/
theorem card_edgeFinset_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(quasiClique n m).edgeFinset = m := by
  have hdeg := (quasiClique n m).sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin n, (quasiClique n m).degree u = 2 * m := by
    simp_rw [degree_quasiClique hm]
    have h := sum_quasiClique_piecewise hm id rfl
    simp only [id_eq] at h
    rw [h]
    have hlk : quasiCliqueL m < quasiCliqueK m := quasiCliqueL_lt_quasiCliqueK m
    have h2 := two_mul_choose_two_eq_mul_pred (quasiCliqueK m)
    have hdecomp := quasiCliqueK_choose_two_add_quasiCliqueL m
    split_ifs with hlpos
    · zify [hlk.le, one_le_quasiCliqueK m] at h2 ⊢
      linarith
    · have hl0 : quasiCliqueL m = 0 := by omega
      rw [hl0, Nat.sub_zero, zero_mul, zero_add, add_zero, ← h2]
      omega
  omega

/-- For `m ≤ n.choose 2`, `quasiClique n m` belongs to `graphFamilyEdges n m`. -/
theorem quasiClique_mem_graphFamilyEdges {n m : ℕ} (hm : m ≤ n.choose 2) :
    quasiClique n m ∈ graphFamilyEdges n m := by
  rw [mem_graphFamilyEdges_iff_card_edgeFinset]
  exact card_edgeFinset_quasiClique hm

/-- Exact formula for the first Zagreb index of `quasiClique n m` when `m ≤ n.choose 2`. -/
theorem firstZagrebIndex_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) :
    (quasiClique n m).firstZagrebIndex =
      ((quasiCliqueL m * quasiCliqueK m ^ 2 +
        (quasiCliqueK m - quasiCliqueL m) * (quasiCliqueK m - 1) ^ 2 +
        quasiCliqueL m ^ 2 : ℕ) : ℝ) := by
  rw [(quasiClique n m).firstZagrebIndex_eq_sum_degree_sq]
  have hnat : ∑ u : Fin n, (quasiClique n m).degree u ^ 2 =
      quasiCliqueL m * quasiCliqueK m ^ 2 +
        (quasiCliqueK m - quasiCliqueL m) * (quasiCliqueK m - 1) ^ 2 +
        quasiCliqueL m ^ 2 := by
    simp_rw [degree_quasiClique hm]
    rw [sum_quasiClique_piecewise hm (fun d ↦ d ^ 2) (by simp)]
    split_ifs with hlpos
    · rfl
    · have hl0 : quasiCliqueL m = 0 := by omega
      simp [hl0]
  exact_mod_cast hnat

private lemma firstZagrebIndex_eq_of_adj_iff {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ u v, G.Adj u v ↔ H.Adj u v) :
    G.firstZagrebIndex = H.firstZagrebIndex :=
  SimpleGraph.Iso.firstZagrebIndex_eq ⟨Equiv.refl V, fun {a b} ↦ (h a b).symm⟩

private lemma card_edgeFinset_eq_of_adj_iff {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ u v, G.Adj u v ↔ H.Adj u v) :
    #G.edgeFinset = #H.edgeFinset := by
  congr 1; ext e; induction e using Sym2.ind with | _ u v => simp [h u v]

/-- For `m ≤ n.choose 2`, the quasi-star `quasiStar n m` has `m` edges. -/
theorem card_edgeFinset_quasiStar {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(quasiStar n m).edgeFinset = m := by
  have hsub : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
  have heq : #(quasiStar n m).edgeFinset = #(quasiClique n (n.choose 2 - m))ᶜ.edgeFinset :=
    card_edgeFinset_eq_of_adj_iff fun u v ↦ quasiStar_adj
  rw [heq, card_edgeFinset_compl, Fintype.card_fin, card_edgeFinset_quasiClique hsub]
  omega

/-- For `m ≤ n.choose 2`, `quasiStar n m` belongs to `graphFamilyEdges n m`. -/
theorem quasiStar_mem_graphFamilyEdges {n m : ℕ} (hm : m ≤ n.choose 2) :
    quasiStar n m ∈ graphFamilyEdges n m := by
  rw [mem_graphFamilyEdges_iff_card_edgeFinset]
  exact card_edgeFinset_quasiStar hm

/-- First Zagreb index of `quasiStar n m` in terms of `quasiClique n (n.choose 2 - m)` for
`1 ≤ n`. -/
theorem firstZagrebIndex_quasiStar {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (quasiStar n m).firstZagrebIndex =
      (quasiClique n (n.choose 2 - m)).firstZagrebIndex +
        (n : ℝ) * ((n : ℝ) - 1) ^ 2 -
        4 * ((n : ℝ) - 1) * ((n.choose 2 - m : ℕ) : ℝ) := by
  have hsub : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
  have heq : (quasiStar n m).firstZagrebIndex =
      (quasiClique n (n.choose 2 - m))ᶜ.firstZagrebIndex :=
    firstZagrebIndex_eq_of_adj_iff fun u v ↦ quasiStar_adj
  rw [heq, firstZagrebIndex_compl _ (by simpa using hn), Fintype.card_fin,
    card_edgeFinset_quasiClique hsub]

/-! ### 2. Exact Ahlswede--Katona Theorem -/

private def z1QcNat (m : ℕ) : ℕ :=
  quasiCliqueL m * quasiCliqueK m ^ 2 +
    (quasiCliqueK m - quasiCliqueL m) * (quasiCliqueK m - 1) ^ 2 +
    quasiCliqueL m ^ 2

private def z1QcR (m : ℕ) : ℝ := (z1QcNat m : ℝ)


private lemma firstZagrebIndex_quasiClique_eq_z1QcR {n m : ℕ} (hm : m ≤ n.choose 2) :
    (quasiClique n m).firstZagrebIndex = z1QcR m :=
  firstZagrebIndex_quasiClique hm

private lemma two_mul_edges_eq_quasiCliqueKL (m : ℕ) :
    2 * (m : ℝ) =
      (quasiCliqueK m : ℝ) * ((quasiCliqueK m : ℝ) - 1) + 2 * (quasiCliqueL m : ℝ) := by
  have hdecomp := quasiCliqueK_choose_two_add_quasiCliqueL m
  have h2 := two_mul_choose_two_eq_mul_pred (quasiCliqueK m)
  have hk1 : 1 ≤ quasiCliqueK m := one_le_quasiCliqueK m
  have hnat : 2 * m = quasiCliqueK m * (quasiCliqueK m - 1) + 2 * quasiCliqueL m := by omega
  have hcast : ((2 * m : ℕ) : ℝ) =
      ((quasiCliqueK m * (quasiCliqueK m - 1) + 2 * quasiCliqueL m : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  simpa [Nat.cast_sub hk1] using hcast

private lemma z1QcR_eq_poly (m : ℕ) :
    z1QcR m =
      (quasiCliqueK m : ℝ) * ((quasiCliqueK m : ℝ) - 1) ^ 2 +
        (quasiCliqueL m : ℝ) * (2 * (quasiCliqueK m : ℝ) - 1 + (quasiCliqueL m : ℝ)) := by
  have hk1 : 1 ≤ quasiCliqueK m := one_le_quasiCliqueK m
  have hlk : quasiCliqueL m ≤ quasiCliqueK m := (quasiCliqueL_lt_quasiCliqueK m).le
  unfold z1QcR z1QcNat
  push_cast [Nat.cast_sub hlk, Nat.cast_sub hk1]
  ring

private lemma z1QcR_eq_two_mul_add_rem (m : ℕ) :
    z1QcR m =
      2 * (m : ℝ) * ((quasiCliqueK m : ℝ) - 1) +
        (quasiCliqueL m : ℝ) * ((quasiCliqueL m : ℝ) + 1) := by
  rw [z1QcR_eq_poly, two_mul_edges_eq_quasiCliqueKL m]
  ring

private lemma z1QcR_le_mul_succ (m : ℕ) :
    z1QcR m ≤ (m : ℝ) * ((m : ℝ) + 1) := by
  have hk1 : 1 ≤ quasiCliqueK m := one_le_quasiCliqueK m
  have hlk : quasiCliqueL m < quasiCliqueK m := quasiCliqueL_lt_quasiCliqueK m
  have h2m := two_mul_edges_eq_quasiCliqueKL m
  rw [z1QcR_eq_poly]
  rcases lt_trichotomy (quasiCliqueK m) 2 with hklt | hkeq | hkgt
  · have hk_eq : quasiCliqueK m = 1 := by omega
    have hl_eq : quasiCliqueL m = 0 := by omega
    have hm0 : m = 0 := by
      have hd := quasiCliqueK_choose_two_add_quasiCliqueL m
      rw [hk_eq, hl_eq] at hd; simpa using hd.symm
    rw [hk_eq, hl_eq, hm0]; norm_num
  · have hk_eq : (quasiCliqueK m : ℝ) = 2 := by exact_mod_cast hkeq
    rw [hk_eq] at h2m ⊢
    nlinarith
  · set c : ℝ := (quasiCliqueK m : ℝ) - 2
    have hc1 : 1 ≤ c := by
      have hR : (3 : ℝ) ≤ quasiCliqueK m := by exact_mod_cast (by omega : 3 ≤ quasiCliqueK m)
      linarith
    have hl0 : (0 : ℝ) ≤ quasiCliqueL m := Nat.cast_nonneg _
    have hk_sub : (quasiCliqueK m : ℝ) = c + 2 := by simp [c]
    rw [hk_sub] at h2m ⊢
    have hid : 4 * ((m : ℝ) * ((m : ℝ) + 1) -
        ((c + 2) * (c + 2 - 1) ^ 2 + (quasiCliqueL m : ℝ) *
          (2 * (c + 2) - 1 + (quasiCliqueL m : ℝ)))) =
        (2 * (m : ℝ)) * (2 * (m : ℝ) + 2) -
          4 * ((c + 2) * (c + 1) ^ 2 + (quasiCliqueL m : ℝ) *
            (2 * c + 3 + (quasiCliqueL m : ℝ))) := by ring
    have hid2 : ((c + 2) * (c + 1) + 2 * (quasiCliqueL m : ℝ)) *
          ((c + 2) * (c + 1) + 2 * (quasiCliqueL m : ℝ) + 2) -
          4 * ((c + 2) * (c + 1) ^ 2 + (quasiCliqueL m : ℝ) *
            (2 * c + 3 + (quasiCliqueL m : ℝ))) =
        c * (c + 1) * (c * (c + 1) + 4 * (quasiCliqueL m : ℝ) - 2) := by ring
    have hprod_ge : 2 ≤ c * (c + 1) := by nlinarith
    have hpos : 0 ≤ c * (c + 1) * (c * (c + 1) + 4 * (quasiCliqueL m : ℝ) - 2) :=
      mul_nonneg (by linarith) (by linarith)
    rw [h2m] at hid
    linarith

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have ha : 0 < a := lt_of_le_of_lt hb hlt
  have hpos : 0 < (a - b) * (a + b) := mul_pos (by linarith) (by linarith)
  have heq : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
  linarith

private lemma z1QcR_le_mul_sqrt (m : ℕ) :
    z1QcR m ≤ (m : ℝ) * (Real.sqrt (8 * (m : ℝ) + 1) - 1) := by
  have hk1 : 1 ≤ quasiCliqueK m := one_le_quasiCliqueK m
  have hlk : quasiCliqueL m < quasiCliqueK m := quasiCliqueL_lt_quasiCliqueK m
  have h2m := two_mul_edges_eq_quasiCliqueKL m
  rw [z1QcR_eq_two_mul_add_rem]
  rcases eq_or_lt_of_le (Nat.zero_le (quasiCliqueL m)) with hl0 | hlpos
  · have hlR : (quasiCliqueL m : ℝ) = 0 := by exact_mod_cast hl0.symm
    rw [hlR] at h2m ⊢
    have h8m : 8 * (m : ℝ) + 1 = (2 * (quasiCliqueK m : ℝ) - 1) ^ 2 := by linarith
    have hk_pos : (0 : ℝ) ≤ 2 * (quasiCliqueK m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ quasiCliqueK m := by exact_mod_cast hk1
      linarith
    rw [h8m, Real.sqrt_sq hk_pos]
    ring_nf; linarith
  · set d : ℝ := (quasiCliqueL m : ℝ) - 1
    set c : ℝ := (quasiCliqueK m : ℝ) - (quasiCliqueL m : ℝ) - 1
    have hd0 : 0 ≤ d := by
      have : (1 : ℝ) ≤ quasiCliqueL m := by exact_mod_cast hlpos
      linarith
    have hc0 : 0 ≤ c := by
      have : (quasiCliqueL m : ℝ) + 1 ≤ quasiCliqueK m := by exact_mod_cast hlk
      linarith
    have hl_eq : (quasiCliqueL m : ℝ) = d + 1 := by simp [d]
    have hk_eq : (quasiCliqueK m : ℝ) = d + 2 + c := by simp [d, c]; ring
    set A : ℝ := 2 * (m : ℝ)
    set B : ℝ := 2 * (quasiCliqueK m : ℝ) - 1
    have hA_eq : A = (d + 2 + c) * (d + 1 + c) + 2 * (d + 1) := by
      rw [h2m, hk_eq, hl_eq]; ring
    have hB_eq : B = 2 * d + 2 * c + 3 := by dsimp only [B]; rw [hk_eq]; ring
    have h8m : 8 * (m : ℝ) + 1 = B ^ 2 + 8 * (d + 1) := by
      have : 8 * (m : ℝ) + 1 = 4 * A + 1 := by dsimp only [A]; ring
      rw [this, hA_eq, hB_eq]; ring
    have hsq_rhs : 0 ≤ A * Real.sqrt (8 * (m : ℝ) + 1) := by dsimp only [A]; positivity
    suffices hle : A * B + 2 * (d + 1) * (d + 2) ≤ A * Real.sqrt (8 * (m : ℝ) + 1) by
      have hgoal : 2 * (2 * (m : ℝ) * ((quasiCliqueK m : ℝ) - 1) +
          (quasiCliqueL m : ℝ) * ((quasiCliqueL m : ℝ) + 1) + (m : ℝ)) =
          A * B + 2 * (d + 1) * (d + 2) := by
        dsimp only [A, B]; rw [hl_eq]; ring
      linarith
    refine le_of_sq_le_sq_of_nonneg hsq_rhs ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), h8m]
    have hdiff : A ^ 2 * (B ^ 2 + 8 * (d + 1)) - (A * B + 2 * (d + 1) * (d + 2)) ^ 2 =
        8 * c ^ 4 * d + 8 * c ^ 4 + 24 * c ^ 3 * d ^ 2 + 56 * c ^ 3 * d + 32 * c ^ 3 +
          24 * c ^ 2 * d ^ 3 + 116 * c ^ 2 * d ^ 2 + 156 * c ^ 2 * d + 64 * c ^ 2 +
          8 * c * d ^ 4 + 80 * c * d ^ 3 + 196 * c * d ^ 2 + 180 * c * d + 56 * c +
          8 * d ^ 4 + 56 * d ^ 3 + 104 * d ^ 2 + 72 * d + 16 := by
      rw [hA_eq, hB_eq]; ring
    have hpos : 0 ≤ A ^ 2 * (B ^ 2 + 8 * (d + 1)) - (A * B + 2 * (d + 1) * (d + 2)) ^ 2 := by
      rw [hdiff]; positivity
    linarith

private lemma mul_sqrt_sub_half_le_z1QcR (m : ℕ) :
    (m : ℝ) * (Real.sqrt (8 * (m : ℝ) + 1) - 1) - (m : ℝ) / 2 ≤ z1QcR m := by
  have hlk : quasiCliqueL m < quasiCliqueK m := quasiCliqueL_lt_quasiCliqueK m
  have h2m := two_mul_edges_eq_quasiCliqueKL m
  rw [z1QcR_eq_two_mul_add_rem]
  set l : ℝ := (quasiCliqueL m : ℝ)
  set c : ℝ := (quasiCliqueK m : ℝ) - (quasiCliqueL m : ℝ) - 1
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by
    have : (quasiCliqueL m : ℝ) + 1 ≤ quasiCliqueK m := by exact_mod_cast hlk
    linarith
  have hk_eq : (quasiCliqueK m : ℝ) = l + 1 + c := by simp [l, c]
  set A : ℝ := 2 * (m : ℝ)
  set B : ℝ := 2 * (quasiCliqueK m : ℝ) - 1
  have hA_eq : A = (l + 1 + c) * (l + c) + 2 * l := by rw [h2m, hk_eq]; ring
  have hB_eq : B = 2 * l + 2 * c + 1 := by dsimp only [B]; rw [hk_eq]; ring
  have h8m : 8 * (m : ℝ) + 1 = B ^ 2 + 8 * l := by
    have : 8 * (m : ℝ) + 1 = 4 * A + 1 := by dsimp only [A]; ring
    rw [this, hA_eq, hB_eq]; ring
  have hrhs_nn : 0 ≤ A * (B + 1 / 2) + 2 * l * (l + 1) := by
    rw [hA_eq, hB_eq]; positivity
  suffices hle : A * Real.sqrt (8 * (m : ℝ) + 1) ≤ A * (B + 1 / 2) + 2 * l * (l + 1) by
    have hgoal : 2 * (2 * (m : ℝ) * ((quasiCliqueK m : ℝ) - 1) + l * (l + 1) +
        (m : ℝ) + (m : ℝ) / 2) = A * (B + 1 / 2) + 2 * l * (l + 1) := by
      dsimp only [A, B]; ring
    linarith
  refine le_of_sq_le_sq_of_nonneg hrhs_nn ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), h8m]
  have hdiff : (A * (B + 1 / 2) + 2 * l * (l + 1)) ^ 2 - A ^ 2 * (B ^ 2 + 8 * l) =
      2 * (c + l) * (c ^ 2 - l ^ 2) ^ 2 + 21 / 4 * c ^ 4 + 21 * c ^ 3 * l +
        9 / 2 * c ^ 3 + 27 / 2 * c ^ 2 * l ^ 2 + 65 / 2 * c ^ 2 * l + 5 / 4 * c ^ 2 +
        c * l ^ 3 + 99 / 2 * c * l ^ 2 + 27 / 2 * c * l + 29 / 4 * l ^ 4 +
        19 / 2 * l ^ 3 + 133 / 4 * l ^ 2 := by
    rw [hA_eq, hB_eq]; ring
  have hpos : 0 ≤ (A * (B + 1 / 2) + 2 * l * (l + 1)) ^ 2 - A ^ 2 * (B ^ 2 + 8 * l) := by
    rw [hdiff]; positivity
  linarith

private lemma firstZagrebIndex_eq_zero_of_card_edgeFinset_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : #G.edgeFinset = 0) :
    G.firstZagrebIndex = 0 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [h0, mul_zero] at hsum
  have hdeg : ∀ u : V, G.degree u = 0 :=
    fun u ↦ (Finset.sum_eq_zero_iff.mp hsum) u (Finset.mem_univ u)
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  simp [hdeg]

private lemma z1_quasiStar_pred_le_quasiStar_of_two_mul_le {s m : ℕ} (hs : 1 ≤ s)
    (hm : m ≤ s.choose 2) (h2m : 2 * m ≤ (s + 1).choose 2) :
    (quasiStar s m).firstZagrebIndex ≤ (quasiStar (s + 1) m).firstZagrebIndex := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
  · rw [firstZagrebIndex_eq_zero_of_card_edgeFinset_zero _ (card_edgeFinset_quasiStar hm),
      firstZagrebIndex_eq_zero_of_card_edgeFinset_zero _
        (card_edgeFinset_quasiStar (Nat.zero_le _))]
  · have hs2 : 2 ≤ s := by
      by_contra hlt
      have hc0 : s.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega
    set mp := s.choose 2 - m
    have hmp_lt : mp < s.choose 2 := by omega
    have hmp_le : mp ≤ s.choose 2 := hmp_lt.le
    have hcs : (s + 1).choose 2 - m = mp + s := by rw [choose_two_succ]; omega
    have hmps_le : mp + s ≤ (s + 1).choose 2 := by rw [← hcs]; exact Nat.sub_le _ _
    rw [firstZagrebIndex_quasiStar hs m, firstZagrebIndex_quasiStar (by omega) m]
    simp only [show s.choose 2 - m = mp from rfl, hcs]
    rw [firstZagrebIndex_quasiClique_eq_z1QcR hmp_le,
      firstZagrebIndex_quasiClique_eq_z1QcR hmps_le]
    suffices hgoal : (s : ℝ) * ((s : ℝ) + 1) + 4 * (mp : ℝ) ≤ z1QcR (mp + s) - z1QcR mp by
      push_cast at hgoal ⊢; linarith
    set k := quasiCliqueK mp
    set l := quasiCliqueL mp
    have hk1 : 1 ≤ k := one_le_quasiCliqueK mp
    have hlk : l < k := quasiCliqueL_lt_quasiCliqueK mp
    have hdecomp : k.choose 2 + l = mp := quasiCliqueK_choose_two_add_quasiCliqueL mp
    have hk_le_s : k ≤ s - 1 := by
      by_contra hgt
      have hc : s.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
      omega
    have h4mp : s * (s - 1) ≤ 4 * mp + 2 * s := by
      have hchoose := two_mul_choose_two_eq_mul_pred s
      have h2m' : 2 * m ≤ s.choose 2 + s := by rw [choose_two_succ] at h2m; exact h2m
      omega
    have h2mp : 2 * mp = k * (k - 1) + 2 * l := by
      have hk2 := two_mul_choose_two_eq_mul_pred k
      omega
    have hs_le : s ≤ 2 * k + 1 := by
      by_contra hgt
      have hgt' : 2 * k + 2 ≤ s := by omega
      zify [hs, hk1] at h4mp h2mp hgt' hlk
      nlinarith
    set k2 := quasiCliqueK (mp + s)
    set l2 := quasiCliqueL (mp + s)
    have hk2_ge : k + 1 ≤ k2 := by
      have hc : (k + 1).choose 2 ≤ mp + s := by rw [choose_two_succ]; omega
      exact le_quasiCliqueK_iff.mpr hc
    have hk2_lt : k2 < k + 3 := by
      by_contra hge
      have hc : (k + 3).choose 2 ≤ mp + s :=
        (Nat.choose_le_choose 2 (by omega)).trans (choose_two_quasiCliqueK_le (mp + s))
      have hc2 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := two_mul_choose_two_eq_mul_pred (k + 3)
      zify [hk1] at hc hc2 h2mp hs_le hlk
      nlinarith
    have hdecomp2 : k2.choose 2 + l2 = mp + s :=
      quasiCliqueK_choose_two_add_quasiCliqueL (mp + s)
    rw [z1QcR_eq_poly (mp + s), z1QcR_eq_poly mp]
    have hk2_cases : k2 = k + 1 ∨ k2 = k + 2 := by omega
    rcases hk2_cases with hk2_eq | hk2_eq
    · have hl2_eq : l2 = l + s - k := by
        have hc1 : k2.choose 2 = k.choose 2 + k := by rw [hk2_eq, choose_two_succ]
        omega
      have hk2R : (k2 : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk2_eq
      have hl2R : (l2 : ℝ) = (l : ℝ) + (s : ℝ) - (k : ℝ) := by
        rw [hl2_eq, Nat.cast_sub (by omega), Nat.cast_add]
      have hmpR : 4 * (mp : ℝ) = 2 * (k : ℝ) * ((k : ℝ) - 1) + 4 * (l : ℝ) := by
        linarith [two_mul_edges_eq_quasiCliqueKL mp]
      change _ ≤ (k2 : ℝ) * ((k2 : ℝ) - 1) ^ 2 +
        (l2 : ℝ) * (2 * (k2 : ℝ) - 1 + (l2 : ℝ)) -
        ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + (l : ℝ) * (2 * (k : ℝ) - 1 + (l : ℝ)))
      rw [hk2R, hl2R, hmpR]
      have hid : ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) ^ 2 +
            ((l : ℝ) + (s : ℝ) - (k : ℝ)) *
              (2 * ((k : ℝ) + 1) - 1 + ((l : ℝ) + (s : ℝ) - (k : ℝ))) -
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2 +
              (l : ℝ) * (2 * (k : ℝ) - 1 + (l : ℝ))) -
            ((s : ℝ) * ((s : ℝ) + 1) +
              (2 * (k : ℝ) * ((k : ℝ) - 1) + 4 * (l : ℝ))) =
          2 * (l : ℝ) * ((s : ℝ) - 1 - (k : ℝ)) := by ring
      have hksR : (k : ℝ) ≤ (s : ℝ) - 1 := by
        have hR : (k : ℝ) + 1 ≤ s := by exact_mod_cast (by omega : k + 1 ≤ s)
        linarith
      have hl0R : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith
    · have hc2 : k2.choose 2 = k.choose 2 + 2 * k + 1 := by
        rw [hk2_eq, show k + 2 = (k + 1) + 1 from rfl, choose_two_succ, choose_two_succ]; ring
      have hl2_ge : 2 * k + 1 ≤ l + s := by omega
      have hl2_eq : l2 = l + s - (2 * k + 1) := by omega
      have hk2R : (k2 : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hk2_eq
      have hl2R : (l2 : ℝ) = (l : ℝ) + (s : ℝ) - (2 * (k : ℝ) + 1) := by
        rw [hl2_eq, Nat.cast_sub hl2_ge]; push_cast; ring
      have hmpR : 4 * (mp : ℝ) = 2 * (k : ℝ) * ((k : ℝ) - 1) + 4 * (l : ℝ) := by
        linarith [two_mul_edges_eq_quasiCliqueKL mp]
      change _ ≤ (k2 : ℝ) * ((k2 : ℝ) - 1) ^ 2 +
        (l2 : ℝ) * (2 * (k2 : ℝ) - 1 + (l2 : ℝ)) -
        ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + (l : ℝ) * (2 * (k : ℝ) - 1 + (l : ℝ)))
      rw [hk2R, hl2R, hmpR]
      have hid : ((k : ℝ) + 2) * ((k : ℝ) + 2 - 1) ^ 2 +
            ((l : ℝ) + (s : ℝ) - (2 * (k : ℝ) + 1)) *
              (2 * ((k : ℝ) + 2) - 1 + ((l : ℝ) + (s : ℝ) - (2 * (k : ℝ) + 1))) -
            ((k : ℝ) * ((k : ℝ) - 1) ^ 2 +
              (l : ℝ) * (2 * (k : ℝ) - 1 + (l : ℝ))) -
            ((s : ℝ) * ((s : ℝ) + 1) +
              (2 * (k : ℝ) * ((k : ℝ) - 1) + 4 * (l : ℝ))) =
          2 * ((k : ℝ) - (l : ℝ)) * (2 * (k : ℝ) + 1 - (s : ℝ)) := by ring
      have hklR : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk.le
      have hsR : (s : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hs_le
      nlinarith

private lemma branchB_small_s :
    ∀ s ∈ List.range 18, 8 ≤ s →
      ∀ k1 ∈ List.range 18, 1 ≤ k1 →
        ∀ l1 ∈ List.range k1,
          let m := k1 * (k1 - 1) / 2 + l1
          m < (s - 1) * (s - 2) / 2 →
            s * (s - 1) / 2 + s + 1 ≤ 2 * m →
              let mp := s * (s - 1) / 2 - m
              ∀ k0 ∈ List.range k1,
                k0 * (k0 - 1) / 2 ≤ mp →
                  mp < (k0 + 1) * k0 / 2 →
                    let l0 := mp - k0 * (k0 - 1) / 2
                    l0 * k0 ^ 2 + (k0 - l0) * (k0 - 1) ^ 2 + l0 ^ 2 +
                      2 * (s - 1) * (m - mp) ≤
                      l1 * k1 ^ 2 + (k1 - l1) * (k1 - 1) ^ 2 + l1 ^ 2 := by
  decide

private lemma real_branchB_core {R w z : ℝ} (hR : 35 ≤ R) (hw : 0 < w) (hz : 0 ≤ z)
    (hwz : w ^ 2 + z ^ 2 = R ^ 2 + 1)
    (hX_ge : (7 * R ^ 2 + 36 * R + 43) / 14 ≤ w ^ 2)
    (hX_le : w ^ 2 ≤ R ^ 2 - 4 * R - 4) :
    R + z ≤ 2 * (w - z) * (R - w) := by
  set X₀ : ℝ := (7 * R ^ 2 + 36 * R + 43) / 14
  set X₁ : ℝ := R ^ 2 - 4 * R - 4
  have hX0_lt_X1 : X₀ < X₁ := by dsimp only [X₀, X₁]; nlinarith
  set u : ℝ := R - 35
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hR_u : R = 35 + u := by dsimp only [u]; ring
  have hq0 : 1445 / 686 * R ^ 3 ≤ (2 * X₀ - R ^ 2 - 1) * (R ^ 2 - X₀) := by
    dsimp only [X₀]
    have hid : (2 * ((7 * R ^ 2 + 36 * R + 43) / 14) - R ^ 2 - 1) *
          (R ^ 2 - (7 * R ^ 2 + 36 * R + 43) / 14) - 1445 / 686 * R ^ 3 =
        319 / 686 * u ^ 3 + 3741 / 98 * u ^ 2 + 91551 / 98 * u +
          573887 / 98 := by rw [hR_u]; ring
    have hpos : 0 ≤ 319 / 686 * u ^ 3 + 3741 / 98 * u ^ 2 + 91551 / 98 * u +
        573887 / 98 := by positivity
    linarith
  have hq1 : 1445 / 686 * R ^ 3 ≤ (2 * X₁ - R ^ 2 - 1) * (R ^ 2 - X₁) := by
    dsimp only [X₁]
    have hid : (2 * (R ^ 2 - 4 * R - 4) - R ^ 2 - 1) *
          (R ^ 2 - (R ^ 2 - 4 * R - 4)) - 1445 / 686 * R ^ 3 =
        1299 / 686 * u ^ 3 + 16741 / 98 * u ^ 2 + 69033 / 14 * u +
          88943 / 2 := by rw [hR_u]; ring
    have hpos : 0 ≤ 1299 / 686 * u ^ 3 + 16741 / 98 * u ^ 2 + 69033 / 14 * u +
        88943 / 2 := by positivity
    linarith
  have hqX : 1445 / 686 * R ^ 3 ≤ (w ^ 2 - z ^ 2) * (R ^ 2 - w ^ 2) := by
    have hrew : (w ^ 2 - z ^ 2) * (R ^ 2 - w ^ 2) =
        (2 * w ^ 2 - R ^ 2 - 1) * (R ^ 2 - w ^ 2) := by
      linear_combination (w ^ 2 - R ^ 2) * hwz
    rw [hrew]
    have hconc : (X₁ - X₀) * ((2 * w ^ 2 - R ^ 2 - 1) * (R ^ 2 - w ^ 2) - 1445 / 686 * R ^ 3) =
        (X₁ - w ^ 2) * ((2 * X₀ - R ^ 2 - 1) * (R ^ 2 - X₀) - 1445 / 686 * R ^ 3) +
          (w ^ 2 - X₀) * ((2 * X₁ - R ^ 2 - 1) * (R ^ 2 - X₁) - 1445 / 686 * R ^ 3) +
          2 * (X₁ - X₀) * (w ^ 2 - X₀) * (X₁ - w ^ 2) := by ring
    have hrhs_nn : 0 ≤
        (X₁ - w ^ 2) * ((2 * X₀ - R ^ 2 - 1) * (R ^ 2 - X₀) - 1445 / 686 * R ^ 3) +
          (w ^ 2 - X₀) * ((2 * X₁ - R ^ 2 - 1) * (R ^ 2 - X₁) - 1445 / 686 * R ^ 3) +
          2 * (X₁ - X₀) * (w ^ 2 - X₀) * (X₁ - w ^ 2) :=
      add_nonneg
        (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have hmul_nn : 0 ≤ (X₁ - X₀) *
        ((2 * w ^ 2 - R ^ 2 - 1) * (R ^ 2 - w ^ 2) - 1445 / 686 * R ^ 3) := by linarith
    have hpos_X : 0 < X₁ - X₀ := by linarith
    have hdiv := nonneg_of_mul_nonneg_right hmul_nn hpos_X
    linarith
  have hS_pos : 0 < w + z := by linarith
  have hS_le : w + z ≤ 10 / 7 * R := by
    refine le_of_sq_le_sq_of_nonneg (by linarith) ?_
    have hcs : (w + z) ^ 2 ≤ 2 * (w ^ 2 + z ^ 2) := by
      have : 2 * (w ^ 2 + z ^ 2) - (w + z) ^ 2 = (w - z) ^ 2 := by ring
      linarith [sq_nonneg (w - z)]
    rw [hwz] at hcs
    nlinarith
  have hprod_le : (R + z) * (R + w) ≤ 289 / 98 * R ^ 2 := by
    have hid : 2 * ((R + z) * (R + w)) =
        2 * R ^ 2 + 2 * R * (w + z) + (w + z) ^ 2 - (w ^ 2 + z ^ 2) := by ring
    have hS2 : (w + z) ^ 2 ≤ 100 / 49 * R ^ 2 := by
      have h0 : 0 ≤ w + z := hS_pos.le
      nlinarith
    linarith [hwz, mul_le_mul_of_nonneg_left hS_le (by linarith : 0 ≤ 2 * R)]
  have hcub_le : (R + z) * (w + z) * (R + w) ≤ 2 * (1445 / 686 * R ^ 3) := by
    have h1 : (R + z) * (w + z) * (R + w) = (w + z) * ((R + z) * (R + w)) := by ring
    have h2 : (w + z) * ((R + z) * (R + w)) ≤ (10 / 7 * R) * (289 / 98 * R ^ 2) :=
      mul_le_mul hS_le hprod_le (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h3 : (10 / 7 * R) * (289 / 98 * R ^ 2) = 2 * (1445 / 686 * R ^ 3) := by ring
    linarith
  have hdenom_pos : 0 < (w + z) * (R + w) := mul_pos hS_pos (by linarith)
  have hprod_ge : (R + z) * ((w + z) * (R + w)) ≤
      (2 * (w - z) * (R - w)) * ((w + z) * (R + w)) := by
    have hlhs : (R + z) * ((w + z) * (R + w)) = (R + z) * (w + z) * (R + w) := by ring
    have hrhs : (2 * (w - z) * (R - w)) * ((w + z) * (R + w)) =
        2 * ((w ^ 2 - z ^ 2) * (R ^ 2 - w ^ 2)) := by ring
    rw [hlhs, hrhs]; linarith
  exact le_of_mul_le_mul_right hprod_ge hdenom_pos

private lemma nat_k0_lower_bound {s d k0 : ℕ} (hs18 : 18 ≤ s) (hd_lt : 7 * d < 9 * s)
    (h2ds : 2 * d ≤ s * (s - 1)) (h4mp : s * (s - 1) - 2 * d + 4 ≤ 2 * ((k0 + 1) * k0)) :
    9 * s ≤ 14 * k0 + 8 := by
  by_contra hlt9
  have hk0_up : 14 * k0 ≤ 9 * s - 9 := by omega
  have hs1 : 1 ≤ s := by omega
  have hs9 : 9 ≤ 9 * s := by omega
  have hs1' : 1 ≤ 9 * s := by omega
  have hd_le : 7 * d ≤ 9 * s - 1 := by omega
  zify [hs1, h2ds, hs9, hs1'] at hk0_up h4mp hd_le hs18
  set u : ℤ := (s : ℤ) - 18
  have hu0 : 0 ≤ u := by omega
  have hs_u : (s : ℤ) = 18 + u := by omega
  have hquad : 196 * ((s : ℤ) * ((s : ℤ) - 1) - 2 * (d : ℤ) + 4) ≤
      2 * (14 * (k0 : ℤ) + 14) * (14 * (k0 : ℤ)) := by linarith
  have hup_k : 2 * (14 * (k0 : ℤ) + 14) * (14 * (k0 : ℤ)) ≤
      2 * (9 * (s : ℤ) + 5) * (9 * (s : ℤ) - 9) :=
    mul_le_mul (by linarith) hk0_up (by positivity) (by linarith)
  have hdiff_id : 196 * ((18 + u) * ((18 + u) - 1) - 2 * (d : ℤ) + 4) -
      2 * (9 * (18 + u) + 5) * (9 * (18 + u) - 9) =
      34 * u ^ 2 + 596 * u + 642 + 56 * (9 * (18 + u) - 1 - 7 * (d : ℤ)) := by ring
  rw [hs_u] at hquad hup_k hd_le
  nlinarith [sq_nonneg u]

private lemma z1_quasiStar_pred_le_quasiClique_of_lt_two_mul {s m : ℕ} (hs : 1 ≤ s)
    (hm : m ≤ s.choose 2) (h2m : (s + 1).choose 2 < 2 * m) :
    (quasiStar s m).firstZagrebIndex ≤ (quasiClique (s + 1) m).firstZagrebIndex := by
  have hm_succ : m ≤ (s + 1).choose 2 := hm.trans (Nat.choose_le_choose 2 (by omega))
  have hs_choose : (s + 1).choose 2 = s.choose 2 + s := choose_two_succ s
  have hs4 : 4 ≤ s := by
    by_contra hlt
    interval_cases s <;> simp_all <;> omega
  set mp := s.choose 2 - m
  have hmp_le : mp ≤ s.choose 2 := Nat.sub_le _ _
  have hm_add_mp : m + mp = s.choose 2 := by omega
  have hm_sub_mp : s + 1 ≤ m - mp := by omega
  rw [firstZagrebIndex_quasiStar hs m, firstZagrebIndex_quasiClique_eq_z1QcR hmp_le,
    firstZagrebIndex_quasiClique_eq_z1QcR hm_succ]
  have hsumR : 2 * ((m : ℝ) + (mp : ℝ)) = (s : ℝ) * ((s : ℝ) - 1) := by
    have h2c := two_mul_choose_two_eq_mul_pred s
    have hnat : 2 * (m + mp) = s * (s - 1) := by omega
    have hcast : ((2 * (m + mp) : ℕ) : ℝ) = ((s * (s - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    simpa [Nat.cast_sub hs] using hcast
  have hs_lin : (s : ℝ) * ((s : ℝ) - 1) ^ 2 - 4 * ((s : ℝ) - 1) * (mp : ℝ) =
      2 * ((s : ℝ) - 1) * ((m : ℝ) - (mp : ℝ)) := by
    linear_combination ((s : ℝ) - 1) * hsumR.symm
  simp only [show s.choose 2 - m = mp from rfl]
  rw [add_sub_assoc, hs_lin]
  by_cases hm_high : (s - 1).choose 2 ≤ m
  · rcases eq_or_lt_of_le hm with rfl | hm_lt
    · have hmp0 : mp = 0 := by omega
      have huniq := quasiCliqueK_unique (m := s.choose 2) (k := s) (l := 0) hs
        (by simp) (by omega)
      rw [hmp0, Nat.cast_zero, sub_zero]
      have hz0 : z1QcR 0 = 0 := by simp [z1QcR, z1QcNat]
      rw [hz0, zero_add, z1QcR_eq_poly, ← huniq.1, ← huniq.2]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hsc : 2 * (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
        simpa [hmp0] using hsumR
      nlinarith only [hsc]
    · have hpred_choose : s.choose 2 = (s - 1).choose 2 + (s - 1) := by
        simpa [Nat.sub_add_cancel hs] using choose_two_succ (s - 1)
      have hl_lt : s - 1 - mp < s - 1 := by omega
      have hm_decomp : m = (s - 1).choose 2 + (s - 1 - mp) := by omega
      have huniq := quasiCliqueK_unique (by omega : 1 ≤ s - 1) hm_decomp hl_lt
      have hz_mp := z1QcR_le_mul_succ mp
      rw [z1QcR_eq_poly m, ← huniq.1, ← huniq.2]
      have hmp_le_s1 : mp ≤ s - 1 := by omega
      have hcast1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by simp [Nat.cast_sub hs]
      have hcast2 : ((s - 1 - mp : ℕ) : ℝ) = (s : ℝ) - 1 - (mp : ℝ) := by
        rw [Nat.cast_sub hmp_le_s1, hcast1]
      rw [hcast1, hcast2]
      nlinarith only [hz_mp, hsumR]
  · push Not at hm_high
    by_cases hs18 : s < 18
    · have hs8 : 8 ≤ s := by
        have h2s := two_mul_choose_two_eq_mul_pred s
        have h2s1 := two_mul_choose_two_eq_mul_pred (s - 1)
        have hs2_sub : s - 1 - 1 = s - 2 := by omega
        rw [hs2_sub] at h2s1
        by_contra hlt8
        interval_cases s <;> omega
      set k1 := quasiCliqueK m
      set l1 := quasiCliqueL m
      set k0 := quasiCliqueK mp
      set l0 := quasiCliqueL mp
      have hk1_1 : 1 ≤ k1 := one_le_quasiCliqueK m
      have hl1_lt : l1 < k1 := quasiCliqueL_lt_quasiCliqueK m
      have hdec1 : k1.choose 2 + l1 = m := quasiCliqueK_choose_two_add_quasiCliqueL m
      have hk0_1 : 1 ≤ k0 := one_le_quasiCliqueK mp
      have hl0_lt : l0 < k0 := quasiCliqueL_lt_quasiCliqueK mp
      have hdec0 : k0.choose 2 + l0 = mp := quasiCliqueK_choose_two_add_quasiCliqueL mp
      have hk1_le : k1 ≤ s - 1 := quasiCliqueK_le_of_pos (by omega) hm_high.le
      have hk0_lt_k1 : k0 < k1 := by
        by_contra hge
        have hc : k1.choose 2 ≤ k0.choose 2 := Nat.choose_le_choose 2 (by omega)
        omega
      have hc_s : s * (s - 1) / 2 = s.choose 2 := by
        have := two_mul_choose_two_eq_mul_pred s; omega
      have hc_s1 : (s - 1) * (s - 2) / 2 = (s - 1).choose 2 := by
        have h := two_mul_choose_two_eq_mul_pred (s - 1)
        rw [show s - 1 - 1 = s - 2 by omega] at h; omega
      have hc_k1 : k1 * (k1 - 1) / 2 = k1.choose 2 := by
        have := two_mul_choose_two_eq_mul_pred k1; omega
      have hc_k0 : k0 * (k0 - 1) / 2 = k0.choose 2 := by
        have := two_mul_choose_two_eq_mul_pred k0; omega
      have hc_k0_succ : (k0 + 1) * k0 / 2 = (k0 + 1).choose 2 := by
        have h := two_mul_choose_two_eq_mul_pred (k0 + 1)
        simp only [Nat.add_sub_cancel] at h; omega
      have hm_eq_div : k1 * (k1 - 1) / 2 + l1 = m := by omega
      have hmp_eq_div : s * (s - 1) / 2 - (k1 * (k1 - 1) / 2 + l1) = mp := by omega
      have hl0_eq_div : mp - k0 * (k0 - 1) / 2 = l0 := by omega
      have hmp_lt_succ : mp < (k0 + 1) * k0 / 2 := by
        rw [hc_k0_succ, choose_two_succ]; omega
      have hnat := branchB_small_s s (List.mem_range.mpr hs18) hs8
        k1 (List.mem_range.mpr (by omega)) hk1_1
        l1 (List.mem_range.mpr hl1_lt)
        (by omega) (by omega)
        k0 (List.mem_range.mpr hk0_lt_k1)
        (by rw [hmp_eq_div]; omega) (by rw [hmp_eq_div]; exact hmp_lt_succ)
      dsimp only at hnat
      rw [hmp_eq_div, hm_eq_div, hl0_eq_div] at hnat
      have hnat' : z1QcNat mp + 2 * (s - 1) * (m - mp) ≤ z1QcNat m := by
        simpa only [z1QcNat, k0, l0, k1, l1] using hnat
      have hcast : ((z1QcNat mp + 2 * (s - 1) * (m - mp) : ℕ) : ℝ) ≤ (z1QcNat m : ℝ) := by
        exact_mod_cast hnat'
      have hle : mp ≤ m := by omega
      push_cast [Nat.cast_sub hs, Nat.cast_sub hle] at hcast
      unfold z1QcR
      linarith only [hcast]
    · push Not at hs18
      by_cases hgap : 9 * s ≤ 7 * (m - mp)
      · have hz_low := mul_sqrt_sub_half_le_z1QcR m
        have hz_up := z1QcR_le_mul_sqrt mp
        let R : ℝ := 2 * (s : ℝ) - 1
        let w : ℝ := Real.sqrt (8 * (m : ℝ) + 1)
        let z : ℝ := Real.sqrt (8 * (mp : ℝ) + 1)
        have hw_pos : 0 < w := Real.sqrt_pos.mpr (by positivity)
        have hz_nn : 0 ≤ z := Real.sqrt_nonneg _
        have hw_sq : w ^ 2 = 8 * (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hz_sq : z ^ 2 = 8 * (mp : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hR35 : 35 ≤ R := by
          have : (18 : ℝ) ≤ s := by exact_mod_cast hs18
          dsimp only [R]; linarith only [this]
        have hwz_sum : w ^ 2 + z ^ 2 = R ^ 2 + 1 := by
          rw [hw_sq, hz_sq]; dsimp only [R]; linear_combination 4 * hsumR
        have hfactor : 8 * ((m : ℝ) * (w - 1) - (mp : ℝ) * (z - 1) -
            2 * ((s : ℝ) - 1) * ((m : ℝ) - (mp : ℝ))) =
            (w - z) * (R - w) * (R - z) := by
          have hm_eq : (m : ℝ) = (w ^ 2 - 1) / 8 := by linarith only [hw_sq]
          have hmp_eq : (mp : ℝ) = (z ^ 2 - 1) / 8 := by linarith only [hz_sq]
          dsimp only [R] at hwz_sum ⊢
          rw [hm_eq, hmp_eq]
          linear_combination (w - z) * hwz_sum
        have hRz_prod : (R - z) * (R + z) = 8 * (m : ℝ) := by linarith only [hwz_sum, hw_sq]
        have hw_ge : (7 * R ^ 2 + 36 * R + 43) / 14 ≤ w ^ 2 := by
          have hle : mp ≤ m := by omega
          have hgapR : 9 * (s : ℝ) ≤ 7 * ((m : ℝ) - (mp : ℝ)) := by
            have hc : ((9 * s : ℕ) : ℝ) ≤ ((7 * (m - mp) : ℕ) : ℝ) := by exact_mod_cast hgap
            simpa [Nat.cast_sub hle] using hc
          have hwz_diff : 36 / 7 * (R + 1) ≤ w ^ 2 - z ^ 2 := by
            rw [hw_sq, hz_sq]; dsimp only [R]; linarith only [hgapR]
          linarith only [hwz_sum, hwz_diff]
        have hw_le : w ^ 2 ≤ R ^ 2 - 4 * R - 4 := by
          have h2s1 := two_mul_choose_two_eq_mul_pred (s - 1)
          have hs2_sub : s - 1 - 1 = s - 2 := by omega
          rw [hs2_sub] at h2s1
          have hm_le_nat : 2 * m ≤ (s - 1) * (s - 2) - 2 := by omega
          have hm_leR : 2 * (m : ℝ) ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) - 2 := by
            have hge2 : 2 ≤ (s - 1) * (s - 2) :=
              Nat.mul_le_mul (by omega : 2 ≤ s - 1) (by omega : 1 ≤ s - 2)
            have hc : ((2 * m : ℕ) : ℝ) ≤ (((s - 1) * (s - 2) - 2 : ℕ) : ℝ) := by
              exact_mod_cast hm_le_nat
            simpa [Nat.cast_sub hge2, Nat.cast_sub hs,
              Nat.cast_sub (by omega : 2 ≤ s)] using hc
          rw [hw_sq]; dsimp only [R]; linarith only [hm_leR]
        have hcore := real_branchB_core hR35 hw_pos hz_nn hwz_sum hw_ge hw_le
        have hRz_nn : 0 ≤ R - z := by
          have hprod_nn : 0 ≤ (R - z) * (R + z) := by rw [hRz_prod]; positivity
          have hpos_Rz : 0 < R + z := by linarith only [hR35, hz_nn]
          exact nonneg_of_mul_nonneg_left hprod_nn hpos_Rz
        have hmul := mul_le_mul_of_nonneg_right hcore hRz_nn
        have h8m : (R + z) * (R - z) = 8 * (m : ℝ) := by
          linarith only [hRz_prod, show (R + z) * (R - z) = (R - z) * (R + z) by ring]
        have h4 : 4 * (m : ℝ) ≤ (w - z) * (R - w) * (R - z) := by
          have hr : 2 * (w - z) * (R - w) * (R - z) = 2 * ((w - z) * (R - w) * (R - z)) := by
            ring
          linarith only [hmul, h8m, hr]
        change z1QcR mp + 2 * ((s : ℝ) - 1) * ((m : ℝ) - (mp : ℝ)) ≤ z1QcR m
        dsimp only [w, z] at hfactor h4
        linarith only [hz_low, hz_up, hfactor, h4]
      · push Not at hgap
        set d := m - mp
        set k0 := quasiCliqueK mp
        set l0 := quasiCliqueL mp
        have hk0_1 : 1 ≤ k0 := one_le_quasiCliqueK mp
        have hl0_lt : l0 < k0 := quasiCliqueL_lt_quasiCliqueK mp
        have hdecomp0 : k0.choose 2 + l0 = mp := quasiCliqueK_choose_two_add_quasiCliqueL mp
        have hk0_le_s1 : k0 ≤ s - 1 := by
          by_contra hgt
          have hc : s.choose 2 ≤ k0.choose 2 := Nat.choose_le_choose 2 (by omega)
          omega
        have h2ds : 2 * d ≤ s * (s - 1) := by
          have h2s := two_mul_choose_two_eq_mul_pred s; omega
        have h4mp_eq : 2 * (k0 * (k0 - 1)) + 4 * l0 = s * (s - 1) - 2 * d := by
          have h2s := two_mul_choose_two_eq_mul_pred s
          have h2k0 := two_mul_choose_two_eq_mul_pred k0
          omega
        have h4mp_lt : s * (s - 1) - 2 * d + 4 ≤ 2 * ((k0 + 1) * k0) := by
          have hmp_gt : mp + 1 ≤ (k0 + 1).choose 2 := by rw [choose_two_succ]; omega
          have h2k1 := two_mul_choose_two_eq_mul_pred (k0 + 1)
          have h2s := two_mul_choose_two_eq_mul_pred s
          simp only [Nat.add_sub_cancel] at h2k1
          omega
        have hk0_low : 9 * s ≤ 14 * k0 + 8 := nat_k0_lower_bound hs18 hgap h2ds h4mp_lt
        have h2k0_ge_d : d ≤ 2 * k0 + 1 := by omega
        set k1 := quasiCliqueK m
        set l1 := quasiCliqueL m
        have hk1_ge : k0 + 1 ≤ k1 := by
          have hc : (k0 + 1).choose 2 ≤ m := by rw [choose_two_succ]; omega
          exact le_quasiCliqueK_iff.mpr hc
        have hk1_lt : k1 < k0 + 3 := by
          by_contra hge
          have hc : (k0 + 3).choose 2 ≤ m :=
            (Nat.choose_le_choose 2 (by omega)).trans (choose_two_quasiCliqueK_le m)
          have hc3 : (k0 + 3).choose 2 = k0.choose 2 + 3 * k0 + 3 := by
            rw [show k0 + 3 = (k0 + 2) + 1 from rfl, choose_two_succ,
              show k0 + 2 = (k0 + 1) + 1 from rfl, choose_two_succ, choose_two_succ]
            ring
          omega
        have hdecomp1 : k1.choose 2 + l1 = m := quasiCliqueK_choose_two_add_quasiCliqueL m
        have hrelR : 2 * (k0 : ℝ) * ((k0 : ℝ) - 1) + 4 * (l0 : ℝ) =
            (s : ℝ) * ((s : ℝ) - 1) - 2 * (d : ℝ) := by
          have hc : ((2 * (k0 * (k0 - 1)) + 4 * l0 : ℕ) : ℝ) =
              ((s * (s - 1) - 2 * d : ℕ) : ℝ) := congrArg Nat.cast h4mp_eq
          simpa [Nat.cast_sub hk0_1, Nat.cast_sub hs, Nat.cast_sub h2ds, mul_assoc] using hc
        have hdR : (m : ℝ) - (mp : ℝ) = (d : ℝ) := by
          have hle : mp ≤ m := by omega
          simpa [d] using (Nat.cast_sub hle).symm
        rw [hdR, z1QcR_eq_poly m, z1QcR_eq_poly mp]
        change (k0 : ℝ) * ((k0 : ℝ) - 1) ^ 2 +
            (l0 : ℝ) * (2 * (k0 : ℝ) - 1 + (l0 : ℝ)) +
            2 * ((s : ℝ) - 1) * (d : ℝ) ≤
          (k1 : ℝ) * ((k1 : ℝ) - 1) ^ 2 +
            (l1 : ℝ) * (2 * (k1 : ℝ) - 1 + (l1 : ℝ))
        have hk1_cases : k1 = k0 + 1 ∨ k1 = k0 + 2 := by omega
        rcases hk1_cases with hk1_eq | hk1_eq
        · have hl1_eq : l1 = l0 + d - k0 := by
            have hc1 : k1.choose 2 = k0.choose 2 + k0 := by rw [hk1_eq, choose_two_succ]
            omega
          have hk1R : (k1 : ℝ) = (k0 : ℝ) + 1 := by exact_mod_cast hk1_eq
          have hl1R : (l1 : ℝ) = (l0 : ℝ) + (d : ℝ) - (k0 : ℝ) := by
            rw [hl1_eq, Nat.cast_sub (by omega), Nat.cast_add]
          rw [hk1R, hl1R]
          have hid : ((k0 : ℝ) + 1) * ((k0 : ℝ) + 1 - 1) ^ 2 +
                ((l0 : ℝ) + (d : ℝ) - (k0 : ℝ)) *
                  (2 * ((k0 : ℝ) + 1) - 1 + ((l0 : ℝ) + (d : ℝ) - (k0 : ℝ))) -
                ((k0 : ℝ) * ((k0 : ℝ) - 1) ^ 2 +
                  (l0 : ℝ) * (2 * (k0 : ℝ) - 1 + (l0 : ℝ))) -
                2 * ((s : ℝ) - 1) * (d : ℝ) =
              ((s : ℝ) - (d : ℝ)) ^ 2 + ((d : ℝ) - (s : ℝ)) +
                2 * (l0 : ℝ) * ((d : ℝ) - (k0 : ℝ) - 1) := by
            linear_combination hrelR
          have hd_gt_s : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hm_sub_mp
          have hk0_lt_d : (k0 : ℝ) + 1 ≤ (d : ℝ) := by
            exact_mod_cast (by omega : k0 + 1 ≤ d)
          have hterm_nn : 0 ≤ 2 * (l0 : ℝ) * ((d : ℝ) - (k0 : ℝ) - 1) :=
            mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith only [hk0_lt_d])
          have hsq_nn : 0 ≤ ((s : ℝ) - (d : ℝ)) ^ 2 := sq_nonneg _
          linarith only [hid, hd_gt_s, hterm_nn, hsq_nn]
        · have hc2 : k1.choose 2 = k0.choose 2 + 2 * k0 + 1 := by
            rw [hk1_eq, show k0 + 2 = (k0 + 1) + 1 from rfl, choose_two_succ, choose_two_succ]
            ring
          have hl1_ge : 2 * k0 + 1 ≤ l0 + d := by omega
          have hl1_eq : l1 = l0 + d - (2 * k0 + 1) := by omega
          have hk1R : (k1 : ℝ) = (k0 : ℝ) + 2 := by exact_mod_cast hk1_eq
          have hl1R : (l1 : ℝ) = (l0 : ℝ) + (d : ℝ) - (2 * (k0 : ℝ) + 1) := by
            rw [hl1_eq, Nat.cast_sub hl1_ge]; push_cast; ring
          rw [hk1R, hl1R]
          have hid : ((k0 : ℝ) + 2) * ((k0 : ℝ) + 2 - 1) ^ 2 +
                ((l0 : ℝ) + (d : ℝ) - (2 * (k0 : ℝ) + 1)) *
                  (2 * ((k0 : ℝ) + 2) - 1 +
                    ((l0 : ℝ) + (d : ℝ) - (2 * (k0 : ℝ) + 1))) -
                ((k0 : ℝ) * ((k0 : ℝ) - 1) ^ 2 +
                  (l0 : ℝ) * (2 * (k0 : ℝ) - 1 + (l0 : ℝ))) -
                2 * ((s : ℝ) - 1) * (d : ℝ) =
              ((d : ℝ) - (s : ℝ)) ^ 2 + (4 * (k0 : ℝ) + 2 - (d : ℝ) - (s : ℝ)) +
                2 * ((k0 : ℝ) - 1 - (l0 : ℝ)) * (2 * (k0 : ℝ) + 1 - (d : ℝ)) := by
            linear_combination hrelR
          have hc0_nn : 0 ≤ (k0 : ℝ) - 1 - (l0 : ℝ) := by
            have : (l0 : ℝ) + 1 ≤ k0 := by exact_mod_cast hl0_lt
            linarith only [this]
          have h2k0R : (d : ℝ) ≤ 2 * (k0 : ℝ) + 1 := by exact_mod_cast h2k0_ge_d
          have h4k0R : (d : ℝ) + (s : ℝ) ≤ 4 * (k0 : ℝ) + 2 := by
            exact_mod_cast (by omega : d + s ≤ 4 * k0 + 2)
          have hterm_nn : 0 ≤ 2 * ((k0 : ℝ) - 1 - (l0 : ℝ)) * (2 * (k0 : ℝ) + 1 - (d : ℝ)) :=
            mul_nonneg (mul_nonneg (by norm_num) hc0_nn) (by linarith only [h2k0R])
          have hsq_nn : 0 ≤ ((d : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
          linarith only [hid, h4k0R, hterm_nn, hsq_nn]

private lemma z1_quasiStar_pred_le_max {s m : ℕ} (hs : 1 ≤ s) (hm : m ≤ s.choose 2) :
    (quasiStar s m).firstZagrebIndex ≤
      max (quasiStar (s + 1) m).firstZagrebIndex (quasiClique (s + 1) m).firstZagrebIndex := by
  by_cases h2m : 2 * m ≤ (s + 1).choose 2
  · exact (z1_quasiStar_pred_le_quasiStar_of_two_mul_le hs hm h2m).trans (le_max_left _ _)
  · push Not at h2m
    exact (z1_quasiStar_pred_le_quasiClique_of_lt_two_mul hs hm h2m).trans (le_max_right _ _)

private noncomputable def z1Val {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ v : V, ((G.neighborSet v).ncard : ℝ) ^ 2

private lemma firstZagrebIndex_eq_z1Val {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.firstZagrebIndex = z1Val G := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  simp [z1Val, SimpleGraph.ncard_neighborSet]

private lemma firstZagrebIndex_fin_le_max :
    ∀ (n : ℕ) {m : ℕ} (G : SimpleGraph (Fin n)),
      G ∈ graphFamilyEdges n m →
      z1Val G ≤
        max (quasiStar n m).firstZagrebIndex (quasiClique n m).firstZagrebIndex
  | 0, m, G, hG => by
      classical
      have hm : #G.edgeFinset = m := mem_graphFamilyEdges_iff_card_edgeFinset.mp hG
      have hle := G.card_edgeFinset_le_card_choose_two
      rw [hm, Fintype.card_fin] at hle
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hle
      subst hm0
      rw [← firstZagrebIndex_eq_z1Val G,
        firstZagrebIndex_eq_zero_of_card_edgeFinset_zero G hm,
        firstZagrebIndex_quasiClique (Nat.zero_le _)]
      simp
  | s + 1, m, G, hG => by
      classical
      have hm : #G.edgeFinset = m := mem_graphFamilyEdges_iff_card_edgeFinset.mp hG
      rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs
      · have hle := G.card_edgeFinset_le_card_choose_two
        rw [hm, Fintype.card_fin] at hle
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hle
        subst hm0
        rw [← firstZagrebIndex_eq_z1Val G,
          firstZagrebIndex_eq_zero_of_card_edgeFinset_zero G hm,
          firstZagrebIndex_quasiClique (Nat.zero_le _)]
        simp
      · have hiso_zero : ∀ {m' : ℕ} (H : SimpleGraph (Fin (s + 1))) [DecidableRel H.Adj]
            (v₀ : Fin (s + 1)), #H.edgeFinset = m' → H.degree v₀ = 0 →
            H.firstZagrebIndex ≤
              max (quasiStar (s + 1) m').firstZagrebIndex
                (quasiClique (s + 1) m').firstZagrebIndex := by
          intro m' H _ v₀ hm' hv₀
          have hnot_adj : ∀ w : Fin (s + 1), ¬ H.Adj v₀ w := by
            intro w hadj
            have hmem : w ∈ H.neighborFinset v₀ := (H.mem_neighborFinset v₀ w).mpr hadj
            have hpos : 0 < #(H.neighborFinset v₀) := Finset.card_pos.mpr ⟨w, hmem⟩
            rw [H.card_neighborFinset_eq_degree, hv₀] at hpos
            omega
          let H' : SimpleGraph (Fin s) := H.comap v₀.succAboveOrderEmb.toEmbedding
          have hdeg_eq : ∀ i : Fin s, H'.degree i = H.degree (v₀.succAbove i) := by
            intro i
            rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun j _ ↦ v₀.succAbove j) ?_ ?_ ?_
            · intro j hj
              simp only [SimpleGraph.mem_neighborFinset] at hj ⊢
              exact hj
            · intro j₁ _ j₂ _ h; exact Fin.succAbove_right_injective h
            · intro w hw
              simp only [SimpleGraph.mem_neighborFinset] at hw
              have hw_ne : w ≠ v₀ := fun h ↦ hnot_adj (v₀.succAbove i) (h ▸ hw.symm)
              obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hw_ne
              exact ⟨j, (H'.mem_neighborFinset i j).mpr hw, rfl⟩
          have hm'_eq : #H'.edgeFinset = m' := by
            have hs1 := H'.sum_degrees_eq_twice_card_edges
            have hs2 := H.sum_degrees_eq_twice_card_edges
            rw [Fin.sum_univ_succAbove _ v₀, hv₀, zero_add] at hs2
            simp_rw [← hdeg_eq] at hs2
            omega
          have hm'_le : m' ≤ s.choose 2 := by
            simpa [hm'_eq, Fintype.card_fin] using H'.card_edgeFinset_le_card_choose_two
          have hm'_le_succ : m' ≤ (s + 1).choose 2 :=
            hm'_le.trans (Nat.choose_le_choose 2 (by omega))
          have hz_eq : H.firstZagrebIndex = z1Val H' := by
            rw [← firstZagrebIndex_eq_z1Val H', H.firstZagrebIndex_eq_sum_degree_sq,
              H'.firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_succAbove _ v₀, hv₀]
            simp [hdeg_eq]
          have hih := firstZagrebIndex_fin_le_max s H'
            (mem_graphFamilyEdges_iff_card_edgeFinset.mpr hm'_eq)
          rw [hz_eq]
          refine hih.trans (max_le (z1_quasiStar_pred_le_max hs hm'_le) ?_)
          rw [firstZagrebIndex_quasiClique_eq_z1QcR hm'_le,
            firstZagrebIndex_quasiClique_eq_z1QcR hm'_le_succ]
          exact le_max_right _ _
        let fam : Finset (SimpleGraph (Fin (s + 1))) :=
          Finset.univ.filter fun K : SimpleGraph (Fin (s + 1)) ↦ K ∈ graphFamilyEdges (s + 1) m
        have hG_mem : G ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
        obtain ⟨G₁, hG₁_mem, hG₁_max⟩ :=
          fam.exists_max_image z1Val ⟨G, hG_mem⟩
        have hG₁_edges : #G₁.edgeFinset = m :=
          mem_graphFamilyEdges_iff_card_edgeFinset.mp (Finset.mem_filter.mp hG₁_mem).2
        let σ : Equiv.Perm (Fin (s + 1)) :=
          Tuple.sort fun i : Fin (s + 1) ↦ OrderDual.toDual (G₁.degree i)
        let G₂ : SimpleGraph (Fin (s + 1)) := G₁.comap σ
        have hG₂_deg : ∀ i : Fin (s + 1), G₂.degree i = G₁.degree (σ i) :=
          degree_comap_equiv G₁ σ
        have hG₂_antitone : ∀ {i i' : Fin (s + 1)}, i ≤ i' → G₂.degree i' ≤ G₂.degree i := by
          intro i i' hii'
          rw [hG₂_deg i', hG₂_deg i]
          exact Tuple.monotone_sort (fun k : Fin (s + 1) ↦ OrderDual.toDual (G₁.degree k)) hii'
        have hG₂_edges : #G₂.edgeFinset = m := by
          rw [card_edgeFinset_comap_equiv G₁ σ, hG₁_edges]
        have hG₂_z1 : G₂.firstZagrebIndex = z1Val G₁ := by
          rw [← firstZagrebIndex_eq_z1Val G₁]
          exact SimpleGraph.Iso.firstZagrebIndex_eq ⟨σ, fun {_ _} ↦ Iff.rfl⟩
        have hG_le_G₂ : z1Val G ≤ G₂.firstZagrebIndex := by
          rw [hG₂_z1]; exact hG₁_max G hG_mem
        refine hG_le_G₂.trans ?_
        have hshift : ∀ {i i' j : Fin (s + 1)},
            i.1 < i'.1 → i ≠ j → G₂.Adj i' j → G₂.Adj i j := by
          intro i i' j hlt hij hadj
          by_contra hnot
          let G' := edgeSwapGraph G₂ i' j i j
          have hG'_edges : #G'.edgeFinset = m := by
            rw [card_edgeFinset_edgeSwapGraph G₂ hadj hij hnot, hG₂_edges]
          have hinter : ({i', j} : Set (Fin (s + 1))) ∩ {i, j} ≠ ∅ :=
            Set.nonempty_iff_ne_empty.mp ⟨j, by simp⟩
          have hdiff := firstZagrebIndex_edgeSwapGraph_of_not_disjoint G₂ hadj hij hnot hinter
          have hG'_mem : G' ∈ fam := Finset.mem_filter.mpr
            ⟨Finset.mem_univ G', mem_graphFamilyEdges_iff_card_edgeFinset.mpr hG'_edges⟩
          have hle_max : G'.firstZagrebIndex ≤ G₂.firstZagrebIndex := by
            rw [firstZagrebIndex_eq_z1Val G', hG₂_z1]
            exact hG₁_max G' hG'_mem
          have hdeg_le : (G₂.degree i' : ℝ) ≤ G₂.degree i := by
            exact_mod_cast hG₂_antitone (Fin.le_def.mpr hlt.le)
          linarith
        by_cases hlast : G₂.degree (Fin.last s) = 0
        · exact hiso_zero G₂ (Fin.last s) hG₂_edges hlast
        · have hdeg0 : G₂.degree 0 = s := by
            have hne : (G₂.neighborFinset (Fin.last s)).Nonempty := by
              rw [← Finset.card_pos, G₂.card_neighborFinset_eq_degree]
              omega
            obtain ⟨j, hj⟩ := hne
            have hadj_last_j : G₂.Adj (Fin.last s) j :=
              (G₂.mem_neighborFinset _ _).mp hj
            have hadj_0_last : G₂.Adj 0 (Fin.last s) := by
              by_cases hj0 : j = 0
              · subst hj0; exact hadj_last_j.symm
              · have hj_pos : (0 : Fin (s + 1)).1 < j.1 := by
                  have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
                  simp only [Fin.val_zero]; omega
                have h0_ne_last : (0 : Fin (s + 1)) ≠ Fin.last s := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                exact hshift hj_pos h0_ne_last hadj_last_j.symm
            have huniv : G₂.neighborFinset 0 = Finset.univ.erase 0 := by
              ext t
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
                and_true]
              refine ⟨fun h ↦ h.ne.symm, fun ht0 ↦ ?_⟩
              by_cases htl : t = Fin.last s
              · subst htl; exact hadj_0_last
              · have ht_lt : t.1 < (Fin.last s).1 := by
                  have : t.1 ≠ s := fun h ↦ htl (Fin.ext h)
                  have := t.2; simp [Fin.last] at *; omega
                exact (hshift ht_lt ht0 hadj_0_last.symm).symm
            rw [← G₂.card_neighborFinset_eq_degree, huniv,
              Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
            omega
          have hm_le : m ≤ (s + 1).choose 2 := by
            simpa [hG₂_edges, Fintype.card_fin] using G₂.card_edgeFinset_le_card_choose_two
          set mp := (s + 1).choose 2 - m
          have hcompl_edges : #G₂ᶜ.edgeFinset = mp := by
            rw [card_edgeFinset_compl, Fintype.card_fin, hG₂_edges]
          have hcompl_deg0 : G₂ᶜ.degree 0 = 0 := by
            rw [G₂.degree_compl 0, Fintype.card_fin, hdeg0]; omega
          have hcompl_bound := hiso_zero G₂ᶜ 0 hcompl_edges hcompl_deg0
          have hn1 : 1 ≤ Fintype.card (Fin (s + 1)) := by simp
          have hz_G2c := firstZagrebIndex_compl G₂ hn1
          rw [Fintype.card_fin, hG₂_edges] at hz_G2c
          have hz_S_mp : (quasiStar (s + 1) mp).firstZagrebIndex =
              (quasiClique (s + 1) m).firstZagrebIndex +
                ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) ^ 2 -
                4 * (((s + 1 : ℕ) : ℝ) - 1) * (m : ℝ) := by
            have hsub : (s + 1).choose 2 - mp = m := by omega
            have heq : (quasiStar (s + 1) mp).firstZagrebIndex =
                (quasiClique (s + 1) m)ᶜ.firstZagrebIndex :=
              firstZagrebIndex_eq_of_adj_iff fun u v ↦ by simp [quasiStar_adj, hsub]
            rw [heq, firstZagrebIndex_compl _ hn1, Fintype.card_fin,
              card_edgeFinset_quasiClique hm_le]
          have hz_C_mp : (quasiClique (s + 1) mp).firstZagrebIndex =
              (quasiStar (s + 1) m).firstZagrebIndex +
                ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) ^ 2 -
                4 * (((s + 1 : ℕ) : ℝ) - 1) * (m : ℝ) := by
            have heq : (quasiClique (s + 1) mp).firstZagrebIndex =
                (quasiStar (s + 1) m)ᶜ.firstZagrebIndex :=
              firstZagrebIndex_eq_of_adj_iff fun u v ↦ by
                simp only [SimpleGraph.compl_adj, quasiStar_adj]
                exact ⟨fun h ↦ ⟨h.ne, fun ⟨_, hn⟩ ↦ hn h⟩,
                  fun ⟨hne, h⟩ ↦ by by_contra hn; exact h ⟨hne, hn⟩⟩
            rw [heq, firstZagrebIndex_compl _ hn1, Fintype.card_fin,
              card_edgeFinset_quasiStar hm_le]
          rw [hz_G2c, hz_S_mp, hz_C_mp] at hcompl_bound
          rcases le_max_iff.mp hcompl_bound with h1 | h2
          · exact le_max_of_le_right (by linarith)
          · exact le_max_of_le_left (by linarith)

/-- First Zagreb index form of the Ahlswede--Katona theorem: for every finite simple graph `G`,
`G.firstZagrebIndex` is at most the maximum of the first Zagreb indices of the quasi-star and
quasi-clique with the same vertex and edge counts. -/
theorem firstZagrebIndex_le_max_quasiStar_quasiClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex ≤
      max (quasiStar (Fintype.card V) #G.edgeFinset).firstZagrebIndex
        (quasiClique (Fintype.card V) #G.edgeFinset).firstZagrebIndex := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hm : #H.edgeFinset = #G.edgeFinset := card_edgeFinset_comap_equiv G e
  have hz : G.firstZagrebIndex = z1Val H := by
    rw [← firstZagrebIndex_eq_z1Val H]
    exact SimpleGraph.Iso.firstZagrebIndex_eq ⟨e.symm, fun {a b} ↦ by simp [H]⟩
  rw [hz]
  exact firstZagrebIndex_fin_le_max (Fintype.card V) H
    (mem_graphFamilyEdges_iff_card_edgeFinset.mpr hm)

/-- Cherry copy-count form of the Ahlswede--Katona theorem for any finite simple graph `G`. -/
theorem copyCount_cherryGraph_le_max_of_fintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.copyCount cherryGraph ≤
      max ((quasiStar (Fintype.card V) #G.edgeFinset).copyCount cherryGraph)
        ((quasiClique (Fintype.card V) #G.edgeFinset).copyCount cherryGraph) := by
  have hm : #G.edgeFinset ≤ (Fintype.card V).choose 2 := G.card_edgeFinset_le_card_choose_two
  have hS : #G.edgeFinset = #(quasiStar (Fintype.card V) #G.edgeFinset).edgeFinset :=
    (card_edgeFinset_quasiStar hm).symm
  have hC : #G.edgeFinset = #(quasiClique (Fintype.card V) #G.edgeFinset).edgeFinset :=
    (card_edgeFinset_quasiClique hm).symm
  rcases le_max_iff.mp (firstZagrebIndex_le_max_quasiStar_quasiClique G) with h | h
  · exact le_max_of_le_left ((copyCount_cherryGraph_le_iff_firstZagrebIndex_le hS).mpr h)
  · exact le_max_of_le_right ((copyCount_cherryGraph_le_iff_firstZagrebIndex_le hC).mpr h)

/-- Classical Ahlswede--Katona theorem on `graphFamilyEdges n m`: every graph on `Fin n` with `m`
edges has cherry count at most `max (N(S₂, S(n, m))) (N(S₂, C(n, m)))`. -/
theorem copyCount_cherryGraph_le_max_quasiStar_quasiClique {n m : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ graphFamilyEdges n m) :
    G.copyCount cherryGraph ≤
      max ((quasiStar n m).copyCount cherryGraph) ((quasiClique n m).copyCount cherryGraph) := by
  classical
  have hm : #G.edgeFinset = m := mem_graphFamilyEdges_iff_card_edgeFinset.mp hG
  have h := copyCount_cherryGraph_le_max_of_fintype G
  rwa [Fintype.card_fin, hm] at h

/-! ### 3. Quantitative and Asymptotic Cherry Density Bounds -/

/-- Exact piecewise form of the asymptotic Ahlswede--Katona upper-bound function on `[0, 1]`,
switching from the quasi-star branch `2x - 1 + (1 - x)^(3/2)` on `[0, 1/2]` to the quasi-clique
branch `x^(3/2)` on `(1/2, 1]`. -/
theorem max_cherry_asymptotic_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    max (2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) (x ^ ((3 : ℝ) / 2)) =
      if x ≤ 1 / 2 then 2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2) else x ^ ((3 : ℝ) / 2) := by
  rw [rpow_three_div_two_eq_mul_sqrt hx0, one_sub_rpow_three_div_two hx1]
  set a : ℝ := Real.sqrt x
  set b : ℝ := Real.sqrt (1 - x)
  have ha_sq : a ^ 2 = x := Real.sq_sqrt hx0
  have hb_sq : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have ha1 : a ≤ 1 := le_of_sq_le_sq_of_nonneg zero_le_one (by linarith)
  have hb1 : b ≤ 1 := le_of_sq_le_sq_of_nonneg zero_le_one (by linarith)
  have hid : (2 * x - 1 + (1 - x) * b) - x * a = (b - a) * (1 - a) * (1 - b) := by
    have h1 : (1 - x) * b = b ^ 3 := by rw [← hb_sq]; ring
    have h2 : x * a = a ^ 3 := by rw [← ha_sq]; ring
    have h3 : 2 * x - 1 = a ^ 2 - b ^ 2 := by linarith
    have hab : a ^ 2 + b ^ 2 = 1 := by linarith
    rw [h1, h2, h3]
    linear_combination (b - a) * hab
  split_ifs with hhalf
  · refine max_eq_left ?_
    have hab_le : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hprod : 0 ≤ (b - a) * (1 - a) * (1 - b) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · refine max_eq_right ?_
    have hba_le : b ≤ a := Real.sqrt_le_sqrt (by linarith)
    have hprod : (b - a) * (1 - a) * (1 - b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

private lemma z1QcR_le_rpow_mul_card {n t : ℕ} {y : ℝ} (hn : 1 ≤ n) (hy0 : 0 ≤ y)
    (ht : 2 * (t : ℝ) = y * (n : ℝ) * ((n : ℝ) - 1)) :
    z1QcR t ≤ y ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  have hz := z1QcR_le_mul_sqrt t
  have hsqrt1 : Real.sqrt (8 * (t : ℝ) + 1) - 1 ≤ Real.sqrt (8 * (t : ℝ)) := by
    have hle : Real.sqrt (8 * (t : ℝ) + 1) ≤ Real.sqrt (8 * (t : ℝ)) + 1 := by
      refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
      rw [Real.sq_sqrt (by positivity)]
      have hsq : (Real.sqrt (8 * (t : ℝ)) + 1) ^ 2 =
          8 * (t : ℝ) + 2 * Real.sqrt (8 * (t : ℝ)) + 1 := by
        have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * (t : ℝ))
        nlinarith
      linarith [Real.sqrt_nonneg (8 * (t : ℝ))]
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt2 : Real.sqrt (8 * (t : ℝ)) ≤ 2 * Real.sqrt y * (n : ℝ) := by
    refine le_of_sq_le_sq_of_nonneg (by positivity) ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hy0]
    have h8t : 8 * (t : ℝ) = 4 * y * (n : ℝ) * ((n : ℝ) - 1) := by linarith
    have hle : 4 * y * (n : ℝ) * ((n : ℝ) - 1) ≤ 4 * y * (n : ℝ) ^ 2 := by
      have : 4 * y * (n : ℝ) ^ 2 - 4 * y * (n : ℝ) * ((n : ℝ) - 1) = 4 * y * (n : ℝ) := by ring
      have h4yn : 0 ≤ 4 * y * (n : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hy0) (Nat.cast_nonneg n)
      linarith
    linarith
  have ht_eq : (t : ℝ) = y * (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
  calc z1QcR t
      ≤ (t : ℝ) * (Real.sqrt (8 * (t : ℝ) + 1) - 1) := hz
    _ ≤ (t : ℝ) * (2 * Real.sqrt y * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsqrt1.trans hsqrt2) (Nat.cast_nonneg t)
    _ = (y * Real.sqrt y) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by rw [ht_eq]; ring
    _ = y ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
        rw [rpow_three_div_two_eq_mul_sqrt hy0]

/-- Quantitative non-asymptotic cherry density bound for any finite simple graph `G` with at least
`3` vertices: $\rho(S_2, G) \le \max\{2x - 1 + (1 - x)^{3/2},\, x^{3/2}\} + \frac{2}{|V| - 2}$
where $x = \rho(G)$ is the edge density. -/
theorem cherryDensity_le_max_add_two_div_sub_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) :
    cherryDensity G ≤
      max (2 * graphEdgeDensity G - 1 + (1 - graphEdgeDensity G) ^ ((3 : ℝ) / 2))
        (graphEdgeDensity G ^ ((3 : ℝ) / 2)) +
        2 / ((Fintype.card V : ℝ) - 2) := by
  classical
  set n := Fintype.card V
  set m := #G.edgeFinset
  set x := graphEdgeDensity G
  have hx0 : 0 ≤ x := graphEdgeDensity_nonneg G
  have hx1 : x ≤ 1 := graphEdgeDensity_le_one G
  have hm_le : m ≤ n.choose 2 := G.card_edgeFinset_le_card_choose_two
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hdenom_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hc2_pos : 0 < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2_eq : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h2 := two_mul_choose_two_eq_mul_pred n
    have hc : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
    simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hc
  have hm_eq : (m : ℝ) = x * (n.choose 2 : ℝ) := by
    have hx_def : x = (m : ℝ) / (n.choose 2 : ℝ) := graphEdgeDensity_eq_card_edgeFinset_div G
    exact (div_eq_iff hc2_pos.ne').mp hx_def.symm
  have h2m_eq : 2 * (m : ℝ) = x * (n : ℝ) * ((n : ℝ) - 1) := by
    linear_combination 2 * hm_eq + x * hc2_eq
  set mp := n.choose 2 - m
  have hmp_le : mp ≤ n.choose 2 := Nat.sub_le _ _
  have hmp_eq : (mp : ℝ) = (1 - x) * (n.choose 2 : ℝ) := by
    have hc : (mp : ℝ) = (n.choose 2 : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
    rw [hc, hm_eq]; ring
  have h2mp_eq : 2 * (mp : ℝ) = (1 - x) * (n : ℝ) * ((n : ℝ) - 1) := by
    linear_combination 2 * hmp_eq + (1 - x) * hc2_eq
  have hbridge := mul_cherryDensity_eq_firstZagrebIndex_sub G hn
  change ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * cherryDensity G =
    G.firstZagrebIndex - 2 * (m : ℝ) at hbridge
  have hak := firstZagrebIndex_le_max_quasiStar_quasiClique G
  change G.firstZagrebIndex ≤
    max (quasiStar n m).firstZagrebIndex (quasiClique n m).firstZagrebIndex at hak
  have hrpow_le_one : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → y ^ ((3 : ℝ) / 2) ≤ 1 := by
    intro y hy0 hy1
    rw [rpow_three_div_two_eq_mul_sqrt hy0]
    have hsy : Real.sqrt y ≤ 1 := le_of_sq_le_sq_of_nonneg zero_le_one
      (by rw [Real.sq_sqrt hy0]; linarith)
    nlinarith [Real.sqrt_nonneg y]
  suffices hmul_le : G.firstZagrebIndex - 2 * (m : ℝ) ≤
      (max (2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) (x ^ ((3 : ℝ) / 2)) +
        2 / ((n : ℝ) - 2)) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) by
    rw [← hbridge, mul_comm _ (cherryDensity G)] at hmul_le
    exact le_of_mul_le_mul_right hmul_le hdenom_pos
  rcases le_max_iff.mp hak with hS | hC
  · have hz_mp := z1QcR_le_rpow_mul_card (by omega) (by linarith : 0 ≤ 1 - x) h2mp_eq
    have hS_eq : (quasiStar n m).firstZagrebIndex - 2 * (m : ℝ) =
        z1QcR mp + (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * x - 1) -
          (n : ℝ) * ((n : ℝ) - 1) * (1 - x) := by
      rw [firstZagrebIndex_quasiStar (by omega) m,
        show n.choose 2 - m = mp from rfl,
        firstZagrebIndex_quasiClique_eq_z1QcR hmp_le]
      have h4mp : 4 * ((n : ℝ) - 1) * (mp : ℝ) =
          2 * (1 - x) * (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
        linear_combination 2 * ((n : ℝ) - 1) * h2mp_eq
      rw [h4mp, h2m_eq]; ring
    have hr1 : (1 - x) ^ ((3 : ℝ) / 2) ≤ 1 := hrpow_le_one (by linarith) (by linarith)
    have hsub_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * (1 - x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hmax1 : 2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2) ≤
        max (2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) (x ^ ((3 : ℝ) / 2)) := le_max_left _ _
    have hprod_id : ((2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) + 2 / ((n : ℝ) - 2)) *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 * x - 1) +
          (1 - x) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
          2 * (1 - (1 - x) ^ ((3 : ℝ) / 2)) * (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hn2_ne]; ring
    have hextra_nn : 0 ≤ 2 * (1 - (1 - x) ^ ((3 : ℝ) / 2)) * (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
        (by linarith)
    have hstep1 : G.firstZagrebIndex - 2 * (m : ℝ) ≤
        ((2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) + 2 / ((n : ℝ) - 2)) *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith) hdenom_pos.le)
  · have hz_m := z1QcR_le_rpow_mul_card (by omega) hx0 h2m_eq
    have hC_eq : (quasiClique n m).firstZagrebIndex = z1QcR m :=
      firstZagrebIndex_quasiClique_eq_z1QcR hm_le
    have hr2 : x ^ ((3 : ℝ) / 2) ≤ 1 := hrpow_le_one hx0 hx1
    have hmax2 : x ^ ((3 : ℝ) / 2) ≤
        max (2 * x - 1 + (1 - x) ^ ((3 : ℝ) / 2)) (x ^ ((3 : ℝ) / 2)) := le_max_right _ _
    have hprod_id : (x ^ ((3 : ℝ) / 2) + 2 / ((n : ℝ) - 2)) *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) =
        x ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) +
          2 * (1 - x ^ ((3 : ℝ) / 2)) * (n : ℝ) * ((n : ℝ) - 1) := by
      have hn2_ne : (n : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hn2_ne]; ring
    have hextra_nn : 0 ≤ 2 * (1 - x ^ ((3 : ℝ) / 2)) * (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
        (by linarith)
    have h2m_nn : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    have hstep2 : G.firstZagrebIndex - 2 * (m : ℝ) ≤
        (x ^ ((3 : ℝ) / 2) + 2 / ((n : ℝ) - 2)) *
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by linarith
    exact hstep2.trans (mul_le_mul_of_nonneg_right (by linarith) hdenom_pos.le)

/-- Asymptotic Ahlswede--Katona cherry density theorem: for every `ε > 0`, eventually for all
sufficiently large `n`, every graph `G` on `Fin n` satisfies
$\rho(S_2, G) \le \max\{2 \rho(G) - 1 + (1 - \rho(G))^{3/2},\, \rho(G)^{3/2}\} + \varepsilon$. -/
theorem eventually_cherryDensity_le_max_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (G : SimpleGraph (Fin n)),
      cherryDensity G ≤
        max (2 * graphEdgeDensity G - 1 + (1 - graphEdgeDensity G) ^ ((3 : ℝ) / 2))
          (graphEdgeDensity G ^ ((3 : ℝ) / 2)) + ε := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈2 / ε⌉₊ + 3, fun n hn G ↦ ?_⟩
  have hn3 : 3 ≤ Fintype.card (Fin n) := by simp; omega
  have hquant := cherryDensity_le_max_add_two_div_sub_two G hn3
  simp only [Fintype.card_fin] at hquant
  have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil (2 / ε)
  have hn_ge : (⌈2 / ε⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) - 2 := by
    have : (0 : ℝ) ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have herr : 2 / ((n : ℝ) - 2) ≤ ε := by
    rw [div_le_iff₀ hn2_pos]
    have hmul : (2 / ε) * ε ≤ ((n : ℝ) - 2) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε.le
    rw [div_mul_cancel₀ 2 hε.ne'] at hmul
    linarith
  linarith

end Papers.arxiv_2510_19681
