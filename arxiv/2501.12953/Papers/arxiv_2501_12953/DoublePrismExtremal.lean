module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Papers.arxiv_2501_12953.Defs
public import Papers.arxiv_2501_12953.PrismGraphs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2501_12953.AlmostRegularThreeHalves
import Papers.arxiv_2501_12953.BasicLemmas
import Papers.arxiv_2501_12953.HomCycles

/-!
# Extremal Number of Edge-Glued Double Prisms and Critical 2-Degenerate Graphs

This module formalizes Section 3.1 and Section 1 (critical `2`-degenerate construction) of
Zichao Dong, Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing*
(`arXiv:2501.12953`):
1. The `O(n^{3/2})` extremal upper bound for the edge-glued double prism `C^{\Join}_{2\ell}` and
   deleted double prism `C^{\Join-}_{2\ell}` for every `ℓ ≥ 7`.
2. Infinitely many pairwise non-isomorphic critical `2`-degenerate bipartite graphs `H` with
   `ex(n, H) = O(n^{3/2})`.

## Main declarations

- `SimpleGraph.isBigO_extremalNumber_doublePrismGraph`: `ex(n, C^{\Join}_{2\ell}) = O(n^{3/2})`
  for all `ℓ ≥ 7`.
- `SimpleGraph.isBigO_extremalNumber_doublePrismMinusGraph`:
  `ex(n, C^{\Join-}_{2\ell}) = O(n^{3/2})` for all `ℓ ≥ 7`.
- `SimpleGraph.doublePrismMinusGraph_isCriticalDegenerate_two`: `C^{\Join-}_{2\ell}` is critical
  `2`-degenerate for all `ℓ ≥ 2`.
- `SimpleGraph.doublePrismMinusGraph_main_three`: combined bipartiteness, critical `2`-degeneracy,
  and `O(n^{3/2})` extremal bound for `C^{\Join-}_{2\ell}` (`ℓ ≥ 7`).
- `SimpleGraph.exists_infinitely_many_critical_two_degenerate`: arbitrarily large critical
  `2`-degenerate bipartite graphs on `Fin n` with `ex(m, H) = O(m^{3/2})`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
- `\label{thm: 2-de}`, `\label{claim: beta good}`, `\label{claim: goodcycle}`,
  `\label{claim bata good2}`: `Papers.arxiv_2501_12953.isBigO_extremalNumber_doublePrismGraph`,
  `Papers.arxiv_2501_12953.isBigO_extremalNumber_doublePrismMinusGraph`.
- `\label{thm: main 3}`: `Papers.arxiv_2501_12953.doublePrismMinusGraph_isCriticalDegenerate_two`,
  `Papers.arxiv_2501_12953.doublePrismMinusGraph_main_three`,
  `Papers.arxiv_2501_12953.exists_infinitely_many_critical_two_degenerate`.
-/

@[expose] public section

open Finset Filter SimpleGraph
open scoped SimpleGraph

namespace Papers.arxiv_2501_12953

/-! ### 1. Analytic and Auxiliary Lemmas for Theorem 3.1 -/

section DoublePrismAnalytic

private lemma exists_nat_rpow_log_bound {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {A : ℝ} (hA : 0 < A) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      A * (m : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log (m : ℝ)) ^ 4 < 1 := by
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h17 : (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hℓR
  let B : ℝ := max 1 ((A * (336 : ℝ) ^ 4) ^ (84 : ℕ))
  refine ⟨max 2 (Nat.ceil B + 1), le_max_left _ _, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left 2 _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_le : Real.log (m : ℝ) ≤ 336 * (m : ℝ) ^ ((1 : ℝ) / 336) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 336))
    rw [Real.log_rpow hm_pos] at h1; linarith
  have hlog4 : (Real.log (m : ℝ)) ^ 4 ≤ (336 : ℝ) ^ 4 * (m : ℝ) ^ ((1 : ℝ) / 84) := by
    have h1 := pow_le_pow_left₀ hlog_pos.le hlog_le 4
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 336)) 4, ← Real.rpow_mul hm_pos.le,
      show ((1 : ℝ) / 336) * ((4 : ℕ) : ℝ) = (1 : ℝ) / 84 by norm_num] at h1
    exact h1
  have hm_gt_B : B < (m : ℝ) := by
    have hceil : (Nat.ceil B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (le_max_right 2 _).trans hm
    linarith [Nat.le_ceil B]
  have hm_pow : A * (336 : ℝ) ^ 4 < (m : ℝ) ^ ((1 : ℝ) / 84) := by
    have h1 := Real.rpow_lt_rpow (by positivity) ((le_max_right 1 _).trans_lt hm_gt_B)
      (by norm_num : (0 : ℝ) < 1 / 84)
    rw [← Real.rpow_natCast (A * (336 : ℝ) ^ 4) 84, ← Real.rpow_mul (by positivity),
      show ((84 : ℕ) : ℝ) * ((1 : ℝ) / 84) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hrpow_le : (m : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) ≤ (m : ℝ) ^ (-(1 : ℝ) / 42) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hprod_pow : (m : ℝ) ^ (-(1 : ℝ) / 42) * (m : ℝ) ^ ((1 : ℝ) / 84) =
      ((m : ℝ) ^ ((1 : ℝ) / 84))⁻¹ := by
    rw [← Real.rpow_add hm_pos, ← Real.rpow_neg hm_pos.le]; congr 1; norm_num
  calc A * (m : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log (m : ℝ)) ^ 4
      ≤ A * (m : ℝ) ^ (-(1 : ℝ) / 42) * ((336 : ℝ) ^ 4 * (m : ℝ) ^ ((1 : ℝ) / 84)) := by gcongr
    _ = (A * (336 : ℝ) ^ 4) * ((m : ℝ) ^ (-(1 : ℝ) / 42) * (m : ℝ) ^ ((1 : ℝ) / 84)) := by ring
    _ = (A * (336 : ℝ) ^ 4) * ((m : ℝ) ^ ((1 : ℝ) / 84))⁻¹ := by rw [hprod_pow]
    _ < (m : ℝ) ^ ((1 : ℝ) / 84) * ((m : ℝ) ^ ((1 : ℝ) / 84))⁻¹ :=
        mul_lt_mul_of_pos_right hm_pow (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

private lemma mem_bipartite_endpoints {V : Type*} {G : SimpleGraph V} {AG BG : Set V}
    (hBip : G.IsBipartiteWith AG BG) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ a b : V, a ∈ AG ∧ b ∈ BG ∧ G.Adj a b ∧ e = s(a, b) := by
  induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    exact (hBip.mem_of_adj he).elim (fun ⟨hu, hv⟩ ↦ ⟨u, v, hu, hv, he, rfl⟩)
      (fun ⟨hu, hv⟩ ↦ ⟨v, u, hv, hu, he.symm, Sym2.eq_swap⟩)

private noncomputable def thinFourCycleTuples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) : Finset (V × V × V × V) :=
  (fourCycleTuples G).filter fun p ↦
    ((G.neighborFinset p.1 ∩ G.neighborFinset p.2.2.1).card : ℝ) ≤ B ∧
    ((G.neighborFinset p.2.1 ∩ G.neighborFinset p.2.2.2).card : ℝ) ≤ B

private noncomputable def thickFourCycleTuples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) : Finset (V × V × V × V) :=
  (fourCycleTuples G).filter fun p ↦
    ¬ (((G.neighborFinset p.1 ∩ G.neighborFinset p.2.2.1).card : ℝ) ≤ B ∧
       ((G.neighborFinset p.2.1 ∩ G.neighborFinset p.2.2.2).card : ℝ) ≤ B)

private lemma card_thin_add_thick {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) :
    (thinFourCycleTuples G B).card + (thickFourCycleTuples G B).card =
      (fourCycleTuples G).card :=
  Finset.card_filter_add_card_filter_not _

private lemma avgDegree_ge_two_mul_sqrt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℝ} (hn : 1 ≤ Fintype.card V)
    (hedges : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ)) :
    2 * C * Real.sqrt (Fintype.card V : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hpow : (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) =
      (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow] at hedges; rw [le_div_iff₀ hn_pos]; nlinarith

/-! #### Case 1: Many thick `4`-cycles -/

private lemma exists_edge_many_thick_fourCycles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {C : ℝ}
    (hC : 10 ^ 5 * (ℓ : ℝ) ≤ C) (hn : 1 ≤ Fintype.card V)
    (hedges : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ))
    (hthick : 4 * ((2⁻¹ : ℝ) ^ 5 *
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 4) ≤
      ((thickFourCycleTuples G (10 ^ 6 * (ℓ : ℝ) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)))).card : ℝ)) :
    let d : ℝ := 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
    let T : ℝ := 10 ^ 6 * (ℓ : ℝ)
    let B : ℝ := T * Real.sqrt d
    ∃ x y : V, G.Adj x y ∧
      T * d ≤ (((fourCycleTuples G).filter fun p ↦
        B < ((G.neighborFinset p.2.1 ∩ G.neighborFinset p.2.2.2).card : ℝ) ∧
        (p.1, p.2.1) = (x, y)).card : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  set eG : ℕ := G.edgeFinset.card
  set d : ℝ := 2 * (eG : ℝ) / (n : ℝ)
  set T : ℝ := 10 ^ 6 * (ℓ : ℝ)
  set B : ℝ := T * Real.sqrt d
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_ge_2C : 2 * C * Real.sqrt (n : ℝ) ≤ d := avgDegree_ge_two_mul_sqrt G hn hedges
  have hd_pos : 0 < d := by have := Real.sqrt_pos.mpr hn_pos; nlinarith
  have heG_pos : 0 < eG := Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hedges)
  let Fyw := (fourCycleTuples G).filter fun p ↦
    B < ((G.neighborFinset p.2.1 ∩ G.neighborFinset p.2.2.2).card : ℝ)
  let Fxz := (fourCycleTuples G).filter fun p ↦
    B < ((G.neighborFinset p.1 ∩ G.neighborFinset p.2.2.1).card : ℝ)
  have hF_eq : Fxz.card = Fyw.card :=
    Finset.card_bij (fun p _ ↦ (p.2.2.2, p.1, p.2.1, p.2.2.1))
      (fun ⟨x, y, z, w⟩ hp ↦ by
        rcases mem_filter.mp hp with ⟨h4, hgt⟩
        rcases (mem_fourCycleTuples G).mp h4 with ⟨hxz, hyw, hxy, hyz, hzw, hwx⟩
        exact mem_filter.mpr ⟨(mem_fourCycleTuples G).mpr ⟨hyw.symm, hxz, hwx, hxy, hyz, hzw⟩, hgt⟩)
      (fun ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
      (fun ⟨w, x, y, z⟩ hp ↦ by
        rcases mem_filter.mp hp with ⟨h4, hgt⟩
        rcases (mem_fourCycleTuples G).mp h4 with ⟨hwy, hxz, hwx, hxy, hyz, hzw⟩
        exact ⟨(x, y, z, w), mem_filter.mpr ⟨(mem_fourCycleTuples G).mpr
          ⟨hxz, hwy.symm, hxy, hyz, hzw, hwx⟩, hgt⟩, rfl⟩)
  have hthick_sub : thickFourCycleTuples G B ⊆ Fxz ∪ Fyw := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨h4, hnot⟩; rw [not_and_or, not_le, not_le] at hnot
    exact mem_union.mpr (hnot.imp (fun h ↦ mem_filter.mpr ⟨h4, h⟩) fun h ↦ mem_filter.mpr ⟨h4, h⟩)
  have hFyw_ge : 2 * ((2⁻¹ : ℝ) ^ 5 * d ^ 4) ≤ (Fyw.card : ℝ) := by
    have hcard : (thickFourCycleTuples G B).card ≤ 2 * Fyw.card := by
      have := (card_le_card hthick_sub).trans (card_union_le Fxz Fyw); omega
    linarith
      [show ((thickFourCycleTuples G B).card : ℝ) ≤ 2 * (Fyw.card : ℝ) by exact_mod_cast hcard]
  let OE : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  have hOE_card : OE.card = 2 * eG := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    have hsum : ∑ x : V, G.degree x =
        ((Finset.univ : Finset V).sigma fun x ↦ G.neighborFinset x).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦ (card_neighborFinset_eq_degree G x).symm
    rw [hsum]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun ⟨x, y⟩ hp ↦
        mem_sigma.mpr ⟨mem_univ _, (G.mem_neighborFinset x y).mpr (mem_filter.mp hp).2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
      (fun ⟨x, y⟩ hp ↦ ⟨(x, y),
        mem_filter.mpr ⟨mem_univ _, (G.mem_neighborFinset x y).mp (mem_sigma.mp hp).2⟩, rfl⟩)
  have hfib_sum : Fyw.card = ∑ e ∈ OE, (Fyw.filter fun p ↦ (p.1, p.2.1) = e).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp ↦
      mem_filter.mpr ⟨mem_univ _, ((mem_fourCycleTuples G).mp (mem_filter.mp hp).1).2.2.1⟩
  have hsum_le : ∑ _e ∈ OE, (T * d) ≤
      ∑ e ∈ OE, ((Fyw.filter fun p ↦ (p.1, p.2.1) = e).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← hfib_sum, hOE_card]
    have hOE_R : ((2 * eG : ℕ) : ℝ) = d * (n : ℝ) := by
      push_cast; dsimp only [d]; field_simp [hn_pos.ne']
    rw [hOE_R]
    have hd2_ge : 4 * C ^ 2 * (n : ℝ) ≤ d ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hd_ge_2C 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1; linarith
    have h1 := mul_le_mul_of_nonneg_right
      (show T ≤ (1 / 4 : ℝ) * C ^ 2 by dsimp only [T]; nlinarith)
      (by positivity : (0 : ℝ) ≤ d ^ 2 * (n : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hd2_ge (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) * d ^ 2)
    nlinarith [show (1 / 16 : ℝ) * d ^ 4 = 2 * ((2⁻¹ : ℝ) ^ 5 * d ^ 4) by ring]
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_ge⟩ :=
    exists_le_of_sum_le (card_pos.mp (by rw [hOE_card]; omega)) hsum_le
  refine ⟨x, y, (mem_filter.mp hxy_mem).2, ?_⟩
  simpa [Fyw, filter_filter] using hxy_ge

private lemma doublePrism_of_many_thick {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {C : ℝ} (hC : 10 ^ 5 * (ℓ : ℝ) ≤ C) (hn : 1 ≤ Fintype.card V)
    (hreg : G.maxDegree ≤ 1000 * G.minDegree)
    (hedges : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ))
    (hthick : 4 * ((2⁻¹ : ℝ) ^ 5 *
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 4) ≤
      ((thickFourCycleTuples G (10 ^ 6 * (ℓ : ℝ) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)))).card : ℝ)) :
    doublePrismGraph ℓ ⊑ G := by
  classical
  set n : ℕ := Fintype.card V
  set eG : ℕ := G.edgeFinset.card
  set d : ℝ := 2 * (eG : ℝ) / (n : ℝ)
  set T : ℝ := 10 ^ 6 * (ℓ : ℝ)
  set B : ℝ := T * Real.sqrt d
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_ge_2C : 2 * C * Real.sqrt (n : ℝ) ≤ d := avgDegree_ge_two_mul_sqrt G hn hedges
  have hsqn_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hd_pos : 0 < d := by nlinarith
  have hsqd_ge : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨x, y, hxy, hxy_ge⟩ := exists_edge_many_thick_fourCycles G hℓ hC hn hedges hthick
  let Fxy := (fourCycleTuples G).filter fun p ↦
    B < ((G.neighborFinset p.2.1 ∩ G.neighborFinset p.2.2.2).card : ℝ) ∧ (p.1, p.2.1) = (x, y)
  let X : Finset V := ((G.neighborFinset x).erase y).filter fun w ↦
    B ≤ ((G.neighborFinset y ∩ G.neighborFinset w).card : ℝ)
  let Y : Finset V := (G.neighborFinset y).erase x
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]; intro w hwX hwY
    have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (mem_of_mem_erase (mem_filter.mp hwX).1)
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (mem_of_mem_erase hwY)
    exact (hBip.mem_of_adj hxy).elim
      (fun ⟨hxA, hyB⟩ ↦ Set.disjoint_left.mp hBip.disjoint
        (hBip.mem_of_mem_adj' hyB hyw.symm) (hBip.mem_of_mem_adj hxA hxw))
      (fun ⟨hxB, hyA⟩ ↦ Set.disjoint_left.mp hBip.disjoint
        (hBip.mem_of_mem_adj' hxB hxw.symm) (hBip.mem_of_mem_adj hyA hyw))
  let H : SimpleGraph V := G.between (X : Set V) (Y : Set V)
  have hH_edges_ge : Fxy.card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.2.2.2, p.2.2.1)) ?_ ?_
    · rintro ⟨x', y', z, w⟩ hp
      rcases mem_filter.mp hp with ⟨h4, hgt, heq⟩
      have hx' : x' = x := (Prod.mk.inj heq).1; have hy' : y' = y := (Prod.mk.inj heq).2
      rcases (mem_fourCycleTuples G).mp h4 with ⟨hxz, hyw, _, hyz, hzw, hwx⟩
      change B < ((G.neighborFinset y' ∩ G.neighborFinset w).card : ℝ) at hgt
      rw [hx'] at hxz hwx; rw [hy'] at hyw hyz hgt
      exact mem_edgeFinset.mpr (between_adj.mpr ⟨hzw.symm, Or.inl
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hyw.symm, (G.mem_neighborFinset x w).mpr hwx.symm⟩, hgt.le⟩,
          mem_erase.mpr ⟨hxz.symm, (G.mem_neighborFinset y z).mpr hyz⟩⟩⟩)
    · rintro ⟨x₁, y₁, z₁, w₁⟩ hp₁ ⟨x₂, y₂, z₂, w₂⟩ hp₂ hsym
      rcases mem_filter.mp hp₁ with ⟨h4₁, hgt₁, heq₁⟩
      rcases mem_filter.mp hp₂ with ⟨h4₂, _, heq₂⟩
      have hx₁ : x₁ = x := (Prod.mk.inj heq₁).1; have hy₁ : y₁ = y := (Prod.mk.inj heq₁).2
      have hx₂ : x₂ = x := (Prod.mk.inj heq₂).1; have hy₂ : y₂ = y := (Prod.mk.inj heq₂).2
      rcases (mem_fourCycleTuples G).mp h4₁ with ⟨_, hyw₁, _, _, _, hwx₁⟩
      rcases (mem_fourCycleTuples G).mp h4₂ with ⟨hxz₂, _, _, hyz₂, _, _⟩
      change B < ((G.neighborFinset y₁ ∩ G.neighborFinset w₁).card : ℝ) at hgt₁
      rw [hx₁] at hwx₁; rw [hy₁] at hyw₁ hgt₁; rw [hx₂] at hxz₂; rw [hy₂] at hyz₂
      change s(w₁, z₁) = s(w₂, z₂) at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨hw, hz⟩ | ⟨hwz, _⟩
      · exact Prod.ext (hx₁.trans hx₂.symm) (Prod.ext (hy₁.trans hy₂.symm) (Prod.ext hz hw))
      · exact False.elim (Finset.disjoint_left.mp hXY_disj
          (mem_filter.mpr ⟨mem_erase.mpr ⟨hyw₁.symm, (G.mem_neighborFinset x w₁).mpr hwx₁.symm⟩,
            hgt₁.le⟩)
          (mem_erase.mpr ⟨hwz ▸ hxz₂.symm, (G.mem_neighborFinset y w₁).mpr (hwz ▸ hyz₂)⟩))
  have hH_edges_R : T * d ≤ (H.edgeFinset.card : ℝ) :=
    hxy_ge.trans (by exact_mod_cast hH_edges_ge : (Fxy.card : ℝ) ≤ (H.edgeFinset.card : ℝ))
  have hY_ne : Y.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hH0 : H.edgeFinset = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        rcases (between_adj.mp (mem_edgeFinset.mp he)).2 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [hemp] at h
    rw [hH0, card_empty, Nat.cast_zero] at hH_edges_R
    linarith [show 0 < T * d by positivity]
  have hY_le : (Y.card : ℝ) ≤ 1000 * d := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have h1 : n * G.minDegree ≤ 2 * eG := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc n * G.minDegree = ∑ _v : V, G.minDegree := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
    have hmin_le_d : (G.minDegree : ℝ) ≤ d := by
      dsimp only [d]; rw [le_div_iff₀ hn_pos]
      have h1R : (n : ℝ) * (G.minDegree : ℝ) ≤ 2 * (eG : ℝ) := by exact_mod_cast h1
      linarith
    have hY_le_max : Y.card ≤ G.maxDegree := (card_le_card (erase_subset _ _)).trans
      ((card_neighborFinset_eq_degree G y).le.trans (G.degree_le_maxDegree y))
    linarith [show (G.maxDegree : ℝ) ≤ 1000 * (G.minDegree : ℝ) by exact_mod_cast hreg,
      show (Y.card : ℝ) ≤ (G.maxDegree : ℝ) by exact_mod_cast hY_le_max]
  have hH_edges_Y : 20 * ((4 * ℓ : ℕ) : ℝ) * (Y.card : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
    push_cast; dsimp only [T] at hH_edges_R; nlinarith
  have hH_degX : ∀ w ∈ X, 20 * ((4 * ℓ : ℕ) : ℝ) * Real.sqrt (Y.card : ℝ) ≤ (H.degree w : ℝ) := by
    intro w hwX
    have hsub : (G.neighborFinset y ∩ G.neighborFinset w).erase x ⊆ H.neighborFinset w := by
      intro z hz; rcases mem_erase.mp hz with ⟨hzx, hzin⟩; rcases mem_inter.mp hzin with ⟨hzy, hzw⟩
      exact (H.mem_neighborFinset w z).mpr (between_adj.mpr ⟨(G.mem_neighborFinset w z).mp hzw,
        Or.inl ⟨hwX, mem_erase.mpr ⟨hzx, hzy⟩⟩⟩)
    have hdeg_ge : (G.neighborFinset y ∩ G.neighborFinset w).card - 1 ≤ H.degree w := by
      have := card_le_card hsub; rw [card_neighborFinset_eq_degree] at this
      by_cases hx : x ∈ G.neighborFinset y ∩ G.neighborFinset w
      · rwa [card_erase_of_mem hx] at this
      · rw [erase_eq_of_notMem hx] at this; omega
    have hdegR : B - 1 ≤ (H.degree w : ℝ) := by
      have hnat : ((G.neighborFinset y ∩ G.neighborFinset w).card : ℝ) - 1 ≤
          (((G.neighborFinset y ∩ G.neighborFinset w).card - 1 : ℕ) : ℝ) := by
        cases (G.neighborFinset y ∩ G.neighborFinset w).card with
        | zero => norm_num
        | succ k => push_cast; linarith
      linarith [(mem_filter.mp hwX).2,
        show (((G.neighborFinset y ∩ G.neighborFinset w).card - 1 : ℕ) : ℝ) ≤ (H.degree w : ℝ) by
          exact_mod_cast hdeg_ge]
    have hsqrtY : Real.sqrt (Y.card : ℝ) ≤ 32 * Real.sqrt d := by
      have h1 : Real.sqrt (Y.card : ℝ) ≤ Real.sqrt (1000 * d) := Real.sqrt_le_sqrt hY_le
      rw [Real.sqrt_mul (by norm_num)] at h1
      have h1000 : Real.sqrt 1000 ≤ 32 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.sqrt_nonneg d]
    push_cast; dsimp only [B, T] at hdegR; nlinarith
  exact doublePrismGraph_isContained_of_copy_pathProdK2 (by omega) hxy
    (Finset.disjoint_coe.mpr hXY_disj)
    (fun w hw ↦ (G.mem_neighborFinset x w).mp (mem_of_mem_erase (mem_filter.mp hw).1))
    (fun z hz ↦ (G.mem_neighborFinset y z).mp (mem_of_mem_erase hz))
    (fun hyX ↦ (mem_erase.mp (mem_filter.mp hyX).1).1 rfl)
    (fun hxY ↦ (mem_erase.mp hxY).1 rfl)
    (exists_copy_pathProdK2 H hXY_disj (fun _ _ h ↦ (between_adj.mp h).2)
      (by omega : 1 ≤ 4 * ℓ) hY_ne hH_edges_Y hH_degX)

/-! #### Case 2: Many thin `4`-cycles, auxiliary edge graph `Γ`, and prism gluing -/

private noncomputable def thinAuxGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) : SimpleGraph G.edgeFinset where
  Adj e₁ e₂ :=
    ∃ x y z w : V, e₁.1 = s(x, y) ∧ e₂.1 = s(z, w) ∧ (x, y, z, w) ∈ thinFourCycleTuples G B
  symm := ⟨fun _ _ ⟨x, y, z, w, h1, h2, hthin⟩ ↦ by
    rcases mem_filter.mp hthin with ⟨h4, hxz_le, hyw_le⟩
    rcases (mem_fourCycleTuples G).mp h4 with ⟨hxz, hyw, hxy, hyz, hzw, hwx⟩
    refine ⟨z, w, x, y, h2, h1, mem_filter.mpr ⟨(mem_fourCycleTuples G).mpr
      ⟨hxz.symm, hyw.symm, hzw, hwx, hxy, hyz⟩,
      by simpa [Finset.inter_comm] using hxz_le, by simpa [Finset.inter_comm] using hyw_le⟩⟩⟩
  loopless := ⟨fun _ ⟨x, y, z, w, h1, h2, hthin⟩ ↦ by
    rcases (mem_fourCycleTuples G).mp (mem_filter.mp hthin).1 with ⟨hxz, _, _, _, _, hwx⟩
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxz rfl
    · exact hwx.ne rfl⟩

private lemma card_edgeFinset_thinAuxGraph_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ) [DecidableRel (thinAuxGraph G B).Adj] :
    (thinFourCycleTuples G B).card ≤ 8 * (thinAuxGraph G B).edgeFinset.card := by
  classical
  let E_Γ := (thinAuxGraph G B).edgeFinset
  let φ : V × V × V × V → Sym2 (Sym2 V) := fun p ↦ s(s(p.1, p.2.1), s(p.2.2.1, p.2.2.2))
  let T_img : Finset (Sym2 (Sym2 V)) := E_Γ.image fun e ↦ e.map Subtype.val
  have hmap : ∀ p ∈ thinFourCycleTuples G B, φ p ∈ T_img := fun ⟨x, y, z, w⟩ hp ↦ by
    have h4 := (mem_fourCycleTuples G).mp (mem_filter.mp hp).1
    exact mem_image.mpr ⟨s(⟨s(x, y), mem_edgeFinset.mpr h4.2.2.1⟩,
      ⟨s(z, w), mem_edgeFinset.mpr h4.2.2.2.2.1⟩),
      mem_edgeFinset.mpr ⟨x, y, z, w, rfl, rfl, hp⟩, rfl⟩
  have hfib : ∀ q ∈ T_img, ((thinFourCycleTuples G B).filter fun p ↦ φ p = q).card ≤ 8 := by
    intro q hq; rcases mem_image.mp hq with ⟨e, _, rfl⟩
    induction e using Sym2.ind with | _ e₁ e₂ =>
      rcases e₁ with ⟨s₁, _⟩; rcases e₂ with ⟨s₂, _⟩
      induction s₁ using Sym2.ind with | _ a b =>
        induction s₂ using Sym2.ind with | _ c d =>
          let S8 : Finset (V × V × V × V) :=
            {(a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c),
             (c, d, a, b), (c, d, b, a), (d, c, a, b), (d, c, b, a)}
          have hsub : ((thinFourCycleTuples G B).filter
              fun p ↦ φ p = s(s(a, b), s(c, d))) ⊆ S8 := fun ⟨x, y, z, w⟩ hp ↦ by
            have heq : s(s(x, y), s(z, w)) = s(s(a, b), s(c, d)) := (mem_filter.mp hp).2
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S8]
          have hS8 : S8.card ≤ 8 := by
            repeat refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
            simp
          exact (card_le_card hsub).trans hS8
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc ∑ q ∈ T_img, ((thinFourCycleTuples G B).filter fun p ↦ φ p = q).card
      ≤ ∑ _q ∈ T_img, 8 := Finset.sum_le_sum hfib
    _ = T_img.card * 8 := by rw [sum_const, smul_eq_mul]
    _ ≤ 8 * E_Γ.card := by rw [mul_comm]; exact Nat.mul_le_mul_left 8 card_image_le

private lemma thinAuxGraph_adj_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} {e₁ e₂ : G.edgeFinset} (hadj : (thinAuxGraph G B).Adj e₁ e₂)
    {a₁ a₂ b₁ b₂ : V} (ha₁ : a₁ ∈ AG) (hb₁ : b₁ ∈ BG) (ha₂ : a₂ ∈ AG) (hb₂ : b₂ ∈ BG)
    (he₁ : e₁.1 = s(a₁, b₁)) (he₂ : e₂.1 = s(a₂, b₂)) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ G.Adj a₁ b₂ ∧ G.Adj b₁ a₂ ∧
      ((G.neighborFinset a₁ ∩ G.neighborFinset a₂).card : ℝ) ≤ B ∧
      ((G.neighborFinset b₁ ∩ G.neighborFinset b₂).card : ℝ) ≤ B := by
  rcases hadj with ⟨x, y, z, w, h1, h2, hthin⟩
  rcases mem_filter.mp hthin with ⟨h4, hxz_le, hyw_le⟩
  rcases (mem_fourCycleTuples G).mp h4 with ⟨hxz, hyw, _, hyz, _, hwx⟩
  rcases Sym2.eq_iff.mp (h1.symm.trans he₁) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.mp (h2.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hxz, hyw, hwx.symm, hyz, hxz_le, hyw_le⟩
  · exact False.elim (Set.disjoint_left.mp hBip.disjoint (hBip.mem_of_mem_adj' hb₁ hyz.symm) hb₂)
  · exact False.elim (Set.disjoint_left.mp hBip.disjoint ha₂ (hBip.mem_of_mem_adj ha₁ hyz))
  · exact ⟨hyw, hxz, hyz, hwx.symm, hyw_le, hxz_le⟩

private lemma card_thinAux_neighbors_containing_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} (hB : 0 ≤ B) (e₂ : G.edgeFinset) [DecidableRel (thinAuxGraph G B).Adj] (u : V) :
    ((((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ : G.edgeFinset ↦ u ∈ e₃.1).card : ℝ) ≤
      B := by
  classical
  let Nu := ((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ : G.edgeFinset ↦ u ∈ e₃.1
  by_cases hne : Nu.Nonempty
  · obtain ⟨a₂, b₂, ha₂, hb₂, _, he₂⟩ := mem_bipartite_endpoints hBip (mem_edgeFinset.mp e₂.2)
    obtain ⟨e₀, he₀⟩ := hne; rcases mem_filter.mp he₀ with ⟨he₀N, hue₀⟩
    obtain ⟨a₀, b₀, ha₀, hb₀, _, he₀eq⟩ := mem_bipartite_endpoints hBip (mem_edgeFinset.mp e₀.2)
    have h0 := thinAuxGraph_adj_bipartite G hBip
      ((mem_neighborFinset (thinAuxGraph G B) e₂ e₀).mp he₀N) ha₂ hb₂ ha₀ hb₀ he₂ he₀eq
    let pick : G.edgeFinset → V := fun e₃ ↦ if h : ∃ v : V, e₃.1 = s(u, v) then h.choose else u
    have hpick_spec : ∀ e₃ ∈ Nu, e₃.1 = s(u, pick e₃) := fun e₃ he₃ ↦ by
      have hue₃ : u ∈ e₃.1 := (mem_filter.mp he₃).2
      have hex : ∃ v : V, e₃.1 = s(u, v) := by
        obtain ⟨x, y, _, _, _, he₃eq⟩ := mem_bipartite_endpoints hBip (mem_edgeFinset.mp e₃.2)
        rcases Sym2.mem_iff.mp (he₃eq ▸ hue₃) with rfl | rfl
        · exact ⟨y, he₃eq⟩
        · exact ⟨x, he₃eq.trans Sym2.eq_swap⟩
      change e₃.1 = s(u, if h : ∃ v : V, e₃.1 = s(u, v) then h.choose else u)
      rw [dite_eq_left hex]; exact hex.choose_spec
    have hinj : Set.InjOn pick Nu := fun e₃ he₃ e₄ he₄ hpeq ↦
      Subtype.ext ((hpick_spec e₃ he₃).trans (hpeq ▸ (hpick_spec e₄ he₄).symm))
    rcases Sym2.mem_iff.mp (he₀eq ▸ hue₀) with hu_eq | hu_eq
    · refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn pick (fun e₃ he₃ ↦ ?_) hinj)).trans
        h0.2.2.2.2.1
      have heq_e₃ : e₃.1 = s(a₀, pick e₃) := hu_eq ▸ hpick_spec e₃ he₃
      have hadjG : G.Adj a₀ (pick e₃) := by
        have := mem_edgeFinset.mp e₃.2; rwa [heq_e₃, mem_edgeSet] at this
      have h3 := thinAuxGraph_adj_bipartite G hBip
        ((mem_neighborFinset (thinAuxGraph G B) e₂ e₃).mp (mem_filter.mp he₃).1)
        ha₂ hb₂ ha₀ (hBip.mem_of_mem_adj ha₀ hadjG) he₂ heq_e₃
      exact mem_inter.mpr ⟨(G.mem_neighborFinset a₂ _).mpr h3.2.2.1,
        (G.mem_neighborFinset a₀ _).mpr hadjG⟩
    · refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn pick (fun e₃ he₃ ↦ ?_) hinj)).trans
        h0.2.2.2.2.2
      have heq_e₃ : e₃.1 = s(pick e₃, b₀) := (hu_eq ▸ hpick_spec e₃ he₃).trans Sym2.eq_swap
      have hadjG : G.Adj (pick e₃) b₀ := by
        have := mem_edgeFinset.mp e₃.2; rwa [heq_e₃, mem_edgeSet] at this
      have h3 := thinAuxGraph_adj_bipartite G hBip
        ((mem_neighborFinset (thinAuxGraph G B) e₂ e₃).mp (mem_filter.mp he₃).1)
        ha₂ hb₂ (hBip.mem_of_mem_adj' hb₀ hadjG) hb₀ he₂ heq_e₃
      exact mem_inter.mpr ⟨(G.mem_neighborFinset b₂ _).mpr h3.2.2.2.1,
        (G.mem_neighborFinset b₀ _).mpr hadjG.symm⟩
  · change (Nu.card : ℝ) ≤ B
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]; exact hB

private lemma card_thinAux_neighbors_inter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} (hB : 0 ≤ B) (X : Finset V) (e₂ : G.edgeFinset)
    [DecidableRel (thinAuxGraph G B).Adj] :
    ((((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ : G.edgeFinset ↦
        ∃ u ∈ X, u ∈ e₃.1).card : ℝ) ≤ (X.card : ℝ) * B := by
  let N := ((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ : G.edgeFinset ↦ ∃ u ∈ X, u ∈ e₃.1
  have hcov : N ⊆ X.biUnion fun u ↦
      ((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ ↦ u ∈ e₃.1 := fun e₃ he₃ ↦ by
    rcases mem_filter.mp he₃ with ⟨he₃N, ⟨u, huX, hue₃⟩⟩
    exact mem_biUnion.mpr ⟨u, huX, mem_filter.mpr ⟨he₃N, hue₃⟩⟩
  have hcard_le : (N.card : ℝ) ≤
      ∑ u ∈ X, ((((thinAuxGraph G B).neighborFinset e₂).filter fun e₃ ↦ u ∈ e₃.1).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans Finset.card_biUnion_le
  exact hcard_le.trans ((Finset.sum_le_sum fun u _ ↦
    card_thinAux_neighbors_containing_le G hBip hB e₂ u).trans (by rw [sum_const, nsmul_eq_mul]))

private noncomputable def prismCopyOfGoodThinCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} {ℓ : ℕ} (x : Fin (2 * ℓ) → G.edgeFinset)
    (hcyc : ∀ i j : Fin (2 * ℓ), (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x i) (x j))
    (hdisj : ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u : V, ¬ (u ∈ (x i).1 ∧ u ∈ (x j).1)) :
    Copy (prismGraph (2 * ℓ)) G := by
  classical
  let ep : G.edgeFinset → V × V := fun e ↦
    let hex := mem_bipartite_endpoints hBip (mem_edgeFinset.mp e.2)
    (hex.choose, hex.choose_spec.choose)
  have hep : ∀ e : G.edgeFinset, (ep e).1 ∈ AG ∧ (ep e).2 ∈ BG ∧ G.Adj (ep e).1 (ep e).2 ∧
      e.1 = s((ep e).1, (ep e).2) := fun e ↦
    (mem_bipartite_endpoints hBip (mem_edgeFinset.mp e.2)).choose_spec.choose_spec
  let φ : Fin (2 * ℓ) × Fin 2 → V := fun p ↦
    if (p.1.val + p.2.val) % 2 = 0 then (ep (x p.1)).1 else (ep (x p.1)).2
  have hφ_mem : ∀ p : Fin (2 * ℓ) × Fin 2, φ p ∈ (x p.1).1 := fun ⟨i, b⟩ ↦ by
    dsimp only [φ]; rw [(hep (x i)).2.2.2]; split_ifs <;> simp
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
    have hi : i₁ = i₂ := by
      by_contra hne; exact hdisj i₁ i₂ hne (φ (i₁, b₁)) ⟨hφ_mem (i₁, b₁), hEq ▸ hφ_mem (i₂, b₂)⟩
    subst hi
    have hb₁ : b₁.val < 2 := b₁.isLt; have hb₂ : b₂.val < 2 := b₂.isLt
    change (if (i₁.val + b₁.val) % 2 = 0 then (ep (x i₁)).1 else (ep (x i₁)).2) =
      (if (i₁.val + b₂.val) % 2 = 0 then (ep (x i₁)).1 else (ep (x i₁)).2) at hEq
    split_ifs at hEq with h1 h2
    · exact Prod.ext rfl (Fin.ext (by omega : b₁.val = b₂.val))
    · exact False.elim ((hep (x i₁)).2.2.1.ne hEq)
    · exact False.elim ((hep (x i₁)).2.2.1.ne hEq.symm)
    · exact Prod.ext rfl (Fin.ext (by omega : b₁.val = b₂.val))
  refine ⟨⟨φ, fun {p q} hpq ↦ ?_⟩, hφ_inj⟩
  rcases p with ⟨i, b⟩; rcases q with ⟨j, c⟩
  rw [prismGraph_adj] at hpq; dsimp only at hpq
  rcases hpq with ⟨hcycij, rfl⟩ | ⟨hbc, rfl⟩
  · have hpar : (i.val + b.val) % 2 ≠ (j.val + b.val) % 2 := by
      have hp' : (prismGraph (2 * ℓ)).Adj (i, b) (j, b) := prismGraph_adj.mpr (Or.inl ⟨hcycij, rfl⟩)
      rcases (prismGraph_isBipartiteWith_of_even ℓ).mem_of_adj hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (change ((i.val + b.val) % 2 = _) at h1; change ((j.val + b.val) % 2 = _) at h2; omega)
    have hadj := thinAuxGraph_adj_bipartite G hBip (hcyc i j hcycij)
      (hep (x i)).1 (hep (x i)).2.1 (hep (x j)).1 (hep (x j)).2.1
      (hep (x i)).2.2.2 (hep (x j)).2.2.2
    change G.Adj (if (i.val + b.val) % 2 = 0 then (ep (x i)).1 else (ep (x i)).2)
      (if (j.val + b.val) % 2 = 0 then (ep (x j)).1 else (ep (x j)).2)
    split_ifs with h1 h2
    · exact False.elim (hpar (h1.trans h2.symm))
    · exact hadj.2.2.1
    · exact hadj.2.2.2.1
    · exact False.elim (hpar (by omega))
  · have hpar : (i.val + b.val) % 2 ≠ (i.val + c.val) % 2 := by
      have hb := b.isLt; have hc := c.isLt
      have hne : b.val ≠ c.val := fun hv ↦ hbc (Fin.ext hv)
      omega
    change G.Adj (if (i.val + b.val) % 2 = 0 then (ep (x i)).1 else (ep (x i)).2)
      (if (i.val + c.val) % 2 = 0 then (ep (x i)).1 else (ep (x i)).2)
    split_ifs with h1 h2
    · exact False.elim (hpar (h1.trans h2.symm))
    · exact (hep (x i)).2.2.1
    · exact (hep (x i)).2.2.1.symm
    · exact False.elim (hpar (by omega))

private lemma prismCopyOfGoodThinCycle_mem_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} {ℓ : ℕ} (x : Fin (2 * ℓ) → G.edgeFinset)
    (hcyc : ∀ i j : Fin (2 * ℓ), (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x i) (x j))
    (hdisj : ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u : V, ¬ (u ∈ (x i).1 ∧ u ∈ (x j).1))
    (p : Fin (2 * ℓ) × Fin 2) :
    prismCopyOfGoodThinCycle G hBip x hcyc hdisj p ∈ (x p.1).1 := by
  classical
  rcases p with ⟨i, b⟩
  change (if (i.val + b.val) % 2 = 0 then _ else _) ∈ (x i).1
  rw [(mem_bipartite_endpoints hBip (mem_edgeFinset.mp (x i).2)).choose_spec.choose_spec.2.2.2]
  split_ifs <;> simp

private lemma prismCopyOfGoodThinCycle_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x₁ x₂ : Fin (2 * ℓ) → G.edgeFinset)
    (hcyc₁ : ∀ i j, (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x₁ i) (x₁ j))
    (hdisj₁ : ∀ i j, i ≠ j → ∀ u : V, ¬ (u ∈ (x₁ i).1 ∧ u ∈ (x₁ j).1))
    (hcyc₂ : ∀ i j, (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x₂ i) (x₂ j))
    (hdisj₂ : ∀ i j, i ≠ j → ∀ u : V, ¬ (u ∈ (x₂ i).1 ∧ u ∈ (x₂ j).1))
    (h0 : x₁ ⟨0, by omega⟩ = x₂ ⟨0, by omega⟩)
    (p : Fin (2 * ℓ) × Fin 2) (hp0 : p.1.val = 0) :
    prismCopyOfGoodThinCycle G hBip x₁ hcyc₁ hdisj₁ p =
      prismCopyOfGoodThinCycle G hBip x₂ hcyc₂ hdisj₂ p := by
  rcases p with ⟨i, b⟩
  have hi : i = ⟨0, by omega⟩ := Fin.ext hp0
  rw [hi]
  change (if (0 + b.val) % 2 = 0 then _ else _) = (if (0 + b.val) % 2 = 0 then _ else _)
  rw [h0]

private lemma rotate_cycleGraph_adj {m : ℕ} [NeZero m] (r i j : Fin m)
    (h : (cycleGraph m).Adj i j) : (cycleGraph m).Adj (r + i) (r + j) := by
  rw [cycleGraph_adj'] at h ⊢
  rw [add_sub_add_left_eq_sub i j r, add_sub_add_left_eq_sub j i r]; exact h

private lemma exists_good_thin_cycle_of_sub {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} (hB : 0 ≤ B) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ι : W → G.edgeFinset) (hι : Function.Injective ι)
    (H' : SimpleGraph W) [DecidableRel H'.Adj]
    (hH'_le : ∀ u v : W, H'.Adj u v → (thinAuxGraph G B).Adj (ι u) (ι v))
    (hH'_edges : 0 < H'.edgeFinset.card)
    (Xmap : W → Finset V) {K : ℝ} (hK : 0 < K) (hXcard : ∀ u : W, ((Xmap u).card : ℝ) ≤ K)
    {δmin : ℝ} (hδ_pos : 0 < δmin) (hδ_le : ∀ v : W, δmin ≤ (H'.degree v : ℝ))
    (hbeta_lt : K * B / δmin <
      (10 ^ 7 * (ℓ : ℝ) ^ 3 * (Fintype.card W : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
        (Real.log (Fintype.card W : ℝ)) ^ 4)⁻¹) :
    ∃ x : cycleGraph (2 * ℓ) →g H',
      ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u ∈ Xmap (x i), u ∉ (ι (x j)).1 := by
  classical
  let R : W → W → Prop := fun a b ↦ ∃ u ∈ Xmap a, u ∈ (ι b).1
  have hnice : IsBetaNice H' R (K * B / δmin) := fun a b ↦ by
    have hsub : ((H'.neighborFinset b).filter (R a ·)).card ≤
        (((thinAuxGraph G B).neighborFinset (ι b)).filter
          fun e₃ ↦ ∃ u ∈ Xmap a, u ∈ e₃.1).card :=
      Finset.card_le_card_of_injOn ι
        (fun c hc ↦ by
          rcases mem_filter.mp hc with ⟨hcN, hR⟩
          exact mem_filter.mpr ⟨(mem_neighborFinset (thinAuxGraph G B) (ι b) (ι c)).mpr
            (hH'_le b c ((H'.mem_neighborFinset b c).mp hcN)), hR⟩)
        (fun _ _ _ _ h ↦ hι h)
    have h1 := (Nat.cast_le.mpr hsub).trans
      (card_thinAux_neighbors_inter_le G hBip hB (Xmap a) (ι b))
    have h2 : ((Xmap a).card : ℝ) * B ≤ K * B := mul_le_mul_of_nonneg_right (hXcard a) hB
    have h3 : K * B ≤ K * B / δmin * (H'.degree b : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_mul_of_nonneg_left (hδ_le b) (by positivity)
    linarith
  obtain ⟨x, hx⟩ := exists_good_homEvenCycle_of_isBetaNice (H := H') (R := R) hℓ hH'_edges hnice
    hbeta_lt
  exact ⟨x, fun i j hij u huX hue ↦ hx i j hij ⟨u, huX, hue⟩⟩

private lemma greedy_disjoint_good_cycles {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (L R : Finset W)
    (hLR : Disjoint L R) (hH_bip : ∀ u v, H.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    {ℓ : ℕ} (P : (cycleGraph (2 * ℓ) →g H) → Prop)
    (hstep : ∀ S : Finset W, S ⊆ L →
      H.edgeFinset.card ≤ 2 * (H.between ((L \ S : Finset W) : Set W) (R : Set W)).edgeFinset.card →
      ∃ c : cycleGraph (2 * ℓ) →g H, P c ∧
        (∀ i : Fin (2 * ℓ), c i ∈ L → c i ∉ S) ∧
        ∃ i : Fin (2 * ℓ), c i ∈ L) :
    ∃ (S : Finset W) (assign : W → (cycleGraph (2 * ℓ) →g H)),
      S ⊆ L ∧
      H.edgeFinset.card ≤ 2 * (H.between (S : Set W) (R : Set W)).edgeFinset.card ∧
      ∀ v ∈ S, P (assign v) ∧ ∃ i : Fin (2 * ℓ), assign v i = v := by
  classical
  have hbetween_full : H.between ((L \ ∅ : Finset W) : Set W) (R : Set W) = H := by
    ext u v; simp only [sdiff_empty, between_adj, mem_coe]
    exact ⟨And.left, fun h ↦ ⟨h, hH_bip u v h⟩⟩
  have hstep0 : H.edgeFinset.card ≤
      2 * (H.between ((L \ ∅ : Finset W) : Set W) (R : Set W)).edgeFinset.card := by
    have hEq : (H.between ((L \ ∅ : Finset W) : Set W) (R : Set W)).edgeFinset.card =
        H.edgeFinset.card := by congr 1; ext e; simp only [mem_edgeFinset, hbetween_full]
    omega
  obtain ⟨c₀, _, _, _⟩ := hstep ∅ (empty_subset _) hstep0
  suffices hrec : ∀ k : ℕ, ∀ (S : Finset W) (assign : W → (cycleGraph (2 * ℓ) →g H)),
      S ⊆ L → (L \ S).card = k →
      (∀ v ∈ S, P (assign v) ∧ ∃ i : Fin (2 * ℓ), assign v i = v) →
      ∃ (S' : Finset W) (assign' : W → (cycleGraph (2 * ℓ) →g H)),
        S' ⊆ L ∧
        H.edgeFinset.card ≤ 2 * (H.between (S' : Set W) (R : Set W)).edgeFinset.card ∧
        ∀ v ∈ S', P (assign' v) ∧ ∃ i : Fin (2 * ℓ), assign' v i = v from
    hrec L.card ∅ (fun _ ↦ c₀) (empty_subset _) (by simp) (by simp)
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S assign hSL hk hinv
    by_cases hge : H.edgeFinset.card ≤
        2 * (H.between ((L \ S : Finset W) : Set W) (R : Set W)).edgeFinset.card
    · obtain ⟨c, hPc, hnotS, ⟨i₀, hi₀L⟩⟩ := hstep S hSL hge
      let newL : Finset W := (Finset.univ.image c).filter (· ∈ L)
      have hnewL_sub : newL ⊆ L \ S := fun v hv ↦ by
        rcases mem_filter.mp hv with ⟨himg, hvL⟩; rcases mem_image.mp himg with ⟨i, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hvL, hnotS i hvL⟩
      let S₁ : Finset W := S ∪ newL
      have hS₁L : S₁ ⊆ L := union_subset hSL (hnewL_sub.trans sdiff_subset)
      have hcard_lt : (L \ S₁).card < k := by
        have h1 : (L \ S₁).card + S₁.card = L.card := by
          rw [← card_union_of_disjoint disjoint_sdiff.symm, sdiff_union_of_subset hS₁L]
        have h2 : (L \ S).card + S.card = L.card := by
          rw [← card_union_of_disjoint disjoint_sdiff.symm, sdiff_union_of_subset hSL]
        rw [card_union_of_disjoint (disjoint_sdiff.mono_right hnewL_sub)] at h1
        have hpos : 0 < newL.card := card_pos.mpr
          ⟨c i₀, mem_filter.mpr ⟨mem_image.mpr ⟨i₀, mem_univ _, rfl⟩, hi₀L⟩⟩
        omega
      refine ih (L \ S₁).card hcard_lt S₁ (fun v ↦ if v ∈ S then assign v else c) hS₁L rfl
        fun v hv ↦ ?_
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]; exact hinv v hvS
      · simp only [hvS, ↓reduceIte]
        rcases mem_image.mp (mem_filter.mp ((mem_union.mp hv).resolve_left hvS)).1 with ⟨i, _, rfl⟩
        exact ⟨hPc, i, rfl⟩
    · have hpart : (H.between (S : Set W) (R : Set W)).edgeFinset.card +
          (H.between ((L \ S : Finset W) : Set W) (R : Set W)).edgeFinset.card =
          H.edgeFinset.card := by
        have hEq : (H.between (S : Set W) (R : Set W)).edgeFinset ∪
            (H.between ((L \ S : Finset W) : Set W) (R : Set W)).edgeFinset = H.edgeFinset := by
          ext e; induction e using Sym2.ind with | _ u v =>
            simp only [mem_union, mem_edgeFinset, mem_edgeSet, between_adj, mem_coe,
              Finset.mem_sdiff]
            refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
            rcases hH_bip u v h with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
            · by_cases huS : u ∈ S
              · exact Or.inl ⟨h, Or.inl ⟨huS, hvR⟩⟩
              · exact Or.inr ⟨h, Or.inl ⟨⟨huL, huS⟩, hvR⟩⟩
            · by_cases hvS : v ∈ S
              · exact Or.inl ⟨h, Or.inr ⟨huR, hvS⟩⟩
              · exact Or.inr ⟨h, Or.inr ⟨huR, ⟨hvL, hvS⟩⟩⟩
        have hdisjE : Disjoint (H.between (S : Set W) (R : Set W)).edgeFinset
            (H.between ((L \ S : Finset W) : Set W) (R : Set W)).edgeFinset := by
          rw [Finset.disjoint_left]; intro e h1 h2
          induction e using Sym2.ind with | _ u v =>
            simp only [mem_edgeFinset, mem_edgeSet, between_adj, mem_coe,
              Finset.mem_sdiff] at h1 h2
            rcases h1.2 with ⟨huS, _⟩ | ⟨_, hvS⟩ <;>
              rcases h2.2 with ⟨⟨_, huNS⟩, hvR'⟩ | ⟨huR', ⟨_, hvNS⟩⟩
            · exact huNS huS
            · exact Finset.disjoint_left.mp hLR (hSL huS) huR'
            · exact Finset.disjoint_left.mp hLR (hSL hvS) hvR'
            · exact hvNS hvS
        rw [← card_union_of_disjoint hdisjE, hEq]
      exact ⟨S, assign, hSL, by omega, hinv⟩

private lemma beta_bound_step {ℓ : ℕ} {C d m₂ : ℝ} (hC : 0 < C) (hd : 0 < d) (hm₂ : 0 < m₂)
    (hm₂_ge2 : (2 : ℝ) ≤ m₂) (hℓ : 0 < (ℓ : ℝ))
    (hm₂_le_d3 : m₂ ≤ d ^ 3 / (2 * C ^ 2))
    (hm_bound : 10 ^ 7 * (ℓ : ℝ) ^ 3 *
      (4 * (ℓ : ℝ) * (10 ^ 6 * (ℓ : ℝ)) * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) *
      m₂ ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log m₂) ^ 4 < 1) :
    4 * (ℓ : ℝ) * (10 ^ 6 * (ℓ : ℝ) * Real.sqrt d) / (C ^ 2 * d / 256) <
      (10 ^ 7 * (ℓ : ℝ) ^ 3 * m₂ ^ ((1 : ℝ) / (ℓ : ℝ)) * (Real.log m₂) ^ 4)⁻¹ := by
  set T : ℝ := 10 ^ 6 * (ℓ : ℝ)
  have hlog_pos : 0 < Real.log m₂ := Real.log_pos (by linarith)
  have hdenom_pos : 0 < 10 ^ 7 * (ℓ : ℝ) ^ 3 * m₂ ^ ((1 : ℝ) / (ℓ : ℝ)) * (Real.log m₂) ^ 4 := by
    positivity
  rw [← one_div, lt_div_iff₀ hdenom_pos]
  have hd_inv_sqrt : (Real.sqrt d)⁻¹ ≤ ((2 * C ^ 2) ^ ((1 : ℝ) / 6))⁻¹ * m₂ ^ (-(1 : ℝ) / 6) := by
    have h1 : (2 * C ^ 2) * m₂ ≤ d ^ 3 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C ^ 2)).mp hm₂_le_d3; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (by positivity) hm₂.le, ← Real.rpow_natCast d 3,
      ← Real.rpow_mul hd.le, show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow] at h2
    have h3 := inv_anti₀ (by positivity) h2
    rw [mul_inv, ← Real.rpow_neg hm₂.le] at h3; simpa [neg_div] using h3
  have hsimp : 4 * (ℓ : ℝ) * (T * Real.sqrt d) / (C ^ 2 * d / 256) =
      (4 * (ℓ : ℝ) * T * 256 / C ^ 2) * (Real.sqrt d)⁻¹ := by
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    field_simp [hC.ne', hd.ne', hsqd_pos.ne']; rw [Real.sq_sqrt hd.le]
  have hbeta_ub : 4 * (ℓ : ℝ) * (T * Real.sqrt d) / (C ^ 2 * d / 256) ≤
      (4 * (ℓ : ℝ) * T * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) * m₂ ^ (-(1 : ℝ) / 6) := by
    rw [hsimp]
    exact (mul_le_mul_of_nonneg_left hd_inv_sqrt (by positivity)).trans_eq (by ring)
  have hpow_comb : m₂ ^ (-(1 : ℝ) / 6) * m₂ ^ ((1 : ℝ) / (ℓ : ℝ)) =
      m₂ ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) := by rw [← Real.rpow_add hm₂]; congr 1; ring
  calc 4 * (ℓ : ℝ) * (T * Real.sqrt d) / (C ^ 2 * d / 256) *
        (10 ^ 7 * (ℓ : ℝ) ^ 3 * m₂ ^ ((1 : ℝ) / (ℓ : ℝ)) * (Real.log m₂) ^ 4)
      ≤ (4 * (ℓ : ℝ) * T * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) * m₂ ^ (-(1 : ℝ) / 6) *
          (10 ^ 7 * (ℓ : ℝ) ^ 3 * m₂ ^ ((1 : ℝ) / (ℓ : ℝ)) * (Real.log m₂) ^ 4) :=
        mul_le_mul_of_nonneg_right hbeta_ub hdenom_pos.le
    _ = 10 ^ 7 * (ℓ : ℝ) ^ 3 * (4 * (ℓ : ℝ) * T * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) *
          (m₂ ^ (-(1 : ℝ) / 6) * m₂ ^ ((1 : ℝ) / (ℓ : ℝ))) * (Real.log m₂) ^ 4 := by ring
    _ = 10 ^ 7 * (ℓ : ℝ) ^ 3 * (4 * (ℓ : ℝ) * T * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) *
          m₂ ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log m₂) ^ 4 := by rw [hpow_comb]
    _ < 1 := hm_bound

private lemma good_thin_cycle_in_dense_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {C : ℝ} (hC : 10 ^ 5 * (ℓ : ℝ) ≤ C) (hn : 1 ≤ Fintype.card V)
    (hedges : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ))
    (SH : Finset G.edgeFinset) (H : SimpleGraph SH) [DecidableRel H.Adj]
    (hH_le : ∀ u v : SH, H.Adj u v →
      (thinAuxGraph G (10 ^ 6 * (ℓ : ℝ) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)))).Adj u.1 v.1)
    (hH_edges : (1 / 256 : ℝ) * (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 4 ≤
      (H.edgeFinset.card : ℝ))
    (hm_bound : ∀ m' : ℕ, (G.edgeFinset.card : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (m' : ℝ) →
      10 ^ 7 * (ℓ : ℝ) ^ 3 *
        (4 * (ℓ : ℝ) * (10 ^ 6 * (ℓ : ℝ)) * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) *
        (m' : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log (m' : ℝ)) ^ 4 < 1)
    (Ksub : SimpleGraph SH) [DecidableRel Ksub.Adj]
    (hKsub_le : ∀ u v : SH, Ksub.Adj u v → H.Adj u v)
    (hKsub_edges : H.edgeFinset.card ≤ 2 * Ksub.edgeFinset.card)
    (Xmap : SH → Finset V) (hXcard : ∀ u : SH, ((Xmap u).card : ℝ) ≤ 4 * (ℓ : ℝ)) :
    ∃ x : cycleGraph (2 * ℓ) →g Ksub,
      ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u ∈ Xmap (x i), u ∉ (x j).1.1 := by
  classical
  set n : ℕ := Fintype.card V; set eG : ℕ := G.edgeFinset.card
  set d : ℝ := 2 * (eG : ℝ) / (n : ℝ); set B : ℝ := 10 ^ 6 * (ℓ : ℝ) * Real.sqrt d
  set m : ℕ := SH.card
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_ge_2C : 2 * C * Real.sqrt (n : ℝ) ≤ d := avgDegree_ge_two_mul_sqrt G hn hedges
  have hd_pos : 0 < d := by have := Real.sqrt_pos.mpr hn_pos; nlinarith
  have hB_nn : 0 ≤ B := by positivity
  have heG_eq : (eG : ℝ) = d * (n : ℝ) / 2 := by dsimp only [d]; field_simp [hn_pos.ne']
  have hd2_ge : 4 * C ^ 2 * (n : ℝ) ≤ d ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hd_ge_2C 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1; linarith
  have heG_le_d3 : (eG : ℝ) ≤ d ^ 3 / (8 * C ^ 2) := by
    rw [heG_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd2_ge hd_pos.le,
      show d * (4 * C ^ 2 * (n : ℝ)) = d * (n : ℝ) * (4 * C ^ 2) by ring,
      show d * d ^ 2 = d ^ 3 by ring]
  have hm_le_eG : (m : ℝ) ≤ (eG : ℝ) := by
    have h1 : m ≤ Fintype.card G.edgeFinset := card_le_univ SH
    rw [Fintype.card_coe] at h1; exact_mod_cast h1
  have hm_le_d3 : (m : ℝ) ≤ d ^ 3 / (2 * C ^ 2) := by
    have h1 : d ^ 3 / (8 * C ^ 2) ≤ d ^ 3 / (2 * C ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hd_pos 3]
    linarith
  have hH_pos : 0 < H.edgeFinset.card :=
    Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hd_pos 4)) hH_edges)
  obtain ⟨U, hU_ne, hU_edges, hU_deg⟩ :=
    exists_subgraph_card_edgeFinset_ge_half_and_minDegree Ksub (by omega)
  let H₂ := Ksub.induce (U : Set SH)
  have hU_edges' : Ksub.edgeFinset.card ≤ 2 * H₂.edgeFinset.card := hU_edges
  set m₂ : ℕ := U.card
  have hH₂_pos : 0 < H₂.edgeFinset.card := by omega
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast card_pos.mpr hU_ne
  have hm₂_le_m : (m₂ : ℝ) ≤ (m : ℝ) := by
    have h1 : U.card ≤ Fintype.card SH := card_le_univ U
    rw [Fintype.card_coe] at h1; exact_mod_cast h1
  have hm₂_lb : (eG : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (m₂ : ℝ) := by
    have h1 : (H.edgeFinset.card : ℝ) ≤ 4 * (H₂.edgeFinset.card : ℝ) := by
      exact_mod_cast (show H.edgeFinset.card ≤ 4 * H₂.edgeFinset.card by omega)
    have hH₂_ub : (H₂.edgeFinset.card : ℝ) ≤ (m₂ : ℝ) ^ 2 / 2 := by
      have h2e : 2 * H₂.edgeFinset.card ≤ m₂ * m₂ := by
        calc 2 * H₂.edgeFinset.card = ∑ v : U, H₂.degree v :=
              H₂.sum_degrees_eq_twice_card_edges.symm
          _ ≤ ∑ _v : U, m₂ := Finset.sum_le_sum fun v _ ↦ by
              have hlt := H₂.degree_lt_card_verts v
              have hc : Fintype.card (U : Set SH) = m₂ := Fintype.card_coe U; omega
          _ = m₂ * m₂ := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
      have h2eR : 2 * (H₂.edgeFinset.card : ℝ) ≤ (m₂ : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast h2e
      linarith
    have hd_ge_1 : (1 : ℝ) ≤ d := by
      have hsq := Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
      rw [Real.sqrt_one] at hsq; nlinarith
    have hd4_ge_eG : (8 * C ^ 2) * (eG : ℝ) ≤ d ^ 4 := by
      have he1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C ^ 2)).mp heG_le_d3
      have he2 : d ^ 3 ≤ d ^ 4 := by
        calc d ^ 3 = d ^ 3 * 1 := (mul_one _).symm
          _ ≤ d ^ 3 * d := mul_le_mul_of_nonneg_left hd_ge_1 (pow_nonneg hd_pos.le 3)
          _ = d ^ 4 := by ring
      linarith
    have hm₂_sq : (eG : ℝ) / 256 ≤ (m₂ : ℝ) ^ 2 := by
      have hC_sq : (512 : ℝ) ≤ 8 * C ^ 2 := by nlinarith
      linarith [(mul_le_mul_of_nonneg_right hC_sq (Nat.cast_nonneg _)).trans hd4_ge_eG]
    have hsqrt := Real.sqrt_le_sqrt hm₂_sq
    rw [Real.sqrt_sq hm₂_pos.le, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_eq_rpow] at hsqrt
    rwa [show Real.sqrt 256 = 16 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hsqrt
  set δmin : ℝ := C ^ 2 * d / 256
  have hδ_pos : 0 < δmin := div_pos (mul_pos (sq_pos_of_pos hC_pos) hd_pos) (by norm_num)
  have hH₂_deg : ∀ v : U, δmin ≤ (H₂.degree v : ℝ) := fun v ↦ by
    have h1 : Ksub.edgeFinset.card ≤ 2 * m * H₂.degree v := by
      have hv := hU_deg v; rwa [Fintype.card_coe] at hv
    have h2nat : H.edgeFinset.card ≤ 4 * m * H₂.degree v :=
      hKsub_edges.trans ((Nat.mul_le_mul_left 2 h1).trans_eq (by ring))
    have h2R : (H.edgeFinset.card : ℝ) ≤ 4 * (m : ℝ) * (H₂.degree v : ℝ) := by exact_mod_cast h2nat
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hstep1 : 4 * (m : ℝ) * δmin ≤ (2 * (d * (n : ℝ))) * δmin :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    have hstep2 : (2 * (d * (n : ℝ))) * δmin = (4 * C ^ 2 * (n : ℝ)) * (d ^ 2 / 512) := by
      dsimp only [δmin]; ring
    have hstep3 := mul_le_mul_of_nonneg_right hd2_ge
      (div_nonneg (sq_nonneg d) (by norm_num : (0 : ℝ) ≤ 512))
    have hchain : 4 * (m : ℝ) * δmin ≤ (H.edgeFinset.card : ℝ) := by
      have hd4 : (0 : ℝ) ≤ d ^ 4 := pow_nonneg hd_pos.le 4
      linarith [show d ^ 2 * (d ^ 2 / 512) = (1 / 512 : ℝ) * d ^ 4 by ring]
    exact le_of_mul_le_mul_left (hchain.trans h2R) (mul_pos (by norm_num) hm_pos)
  have hm₂_ge_2 : 2 ≤ m₂ := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hH₂_pos
    induction e using Sym2.ind with | _ u v =>
      have hne : u.1 ≠ v.1 := (mem_edgeFinset.mp he).ne
      have hpair : ({u.1, v.1} : Finset SH) ⊆ U := fun w hw ↦
        (mem_insert.mp hw).elim (· ▸ u.2) (fun h ↦ (mem_singleton.mp h) ▸ v.2)
      have hcard := card_le_card hpair; rwa [card_pair hne] at hcard
  have hbeta_lt : 4 * (ℓ : ℝ) * B / δmin <
      (10 ^ 7 * (ℓ : ℝ) ^ 3 * (Fintype.card U : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) *
        (Real.log (Fintype.card U : ℝ)) ^ 4)⁻¹ := by
    rw [Fintype.card_coe]
    exact beta_bound_step hC_pos hd_pos hm₂_pos (by exact_mod_cast hm₂_ge_2) (by linarith)
      (hm₂_le_m.trans hm_le_d3) (hm_bound m₂ hm₂_lb)
  obtain ⟨x', hx'⟩ := exists_good_thin_cycle_of_sub G hBip hB_nn (ℓ := ℓ) (by omega)
    (fun u : U ↦ u.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) H₂
    (fun u v huv ↦ hH_le u.1 v.1 (hKsub_le u.1 v.1 huv)) hH₂_pos (fun u ↦ Xmap u.1)
    (by positivity) (fun u ↦ hXcard u.1) hδ_pos hH₂_deg hbeta_lt
  exact ⟨⟨fun i ↦ (x' i).1, fun {i j} hij ↦ x'.map_rel hij⟩, hx'⟩

private lemma doublePrism_of_glued_thin_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {B : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x₁ x₂ : Fin (2 * ℓ) → G.edgeFinset)
    (hcyc₁ : ∀ i j, (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x₁ i) (x₁ j))
    (hdisj₁ : ∀ i j, i ≠ j → ∀ u : V, ¬ (u ∈ (x₁ i).1 ∧ u ∈ (x₁ j).1))
    (hcyc₂ : ∀ i j, (cycleGraph (2 * ℓ)).Adj i j → (thinAuxGraph G B).Adj (x₂ i) (x₂ j))
    (hdisj₂ : ∀ i j, i ≠ j → ∀ u : V, ¬ (u ∈ (x₂ i).1 ∧ u ∈ (x₂ j).1))
    (h0eq : x₁ ⟨0, by omega⟩ = x₂ ⟨0, by omega⟩)
    (hcross : ∀ i j : Fin (2 * ℓ), j.val ≠ 0 → ∀ u : V, u ∈ (x₁ i).1 → u ∉ (x₂ j).1) :
    doublePrismGraph ℓ ⊑ G := by
  let f₁ := prismCopyOfGoodThinCycle G hBip x₁ hcyc₁ hdisj₁
  let f₂ := prismCopyOfGoodThinCycle G hBip x₂ hcyc₂ hdisj₂
  refine doublePrismGraph_isContained_of_copies f₁ f₂
    (prismCopyOfGoodThinCycle_zero_eq G hBip hℓ x₁ x₂ hcyc₁ hdisj₁ hcyc₂ hdisj₂ h0eq) ?_
  intro p q heq
  have hp_mem := prismCopyOfGoodThinCycle_mem_edge G hBip x₁ hcyc₁ hdisj₁ p
  have hq_mem := prismCopyOfGoodThinCycle_mem_edge G hBip x₂ hcyc₂ hdisj₂ q
  have hq0 : q.1.val = 0 := by
    by_contra hqne; exact hcross p.1 q.1 hqne (f₁ p) hp_mem (heq ▸ hq_mem)
  have hp0 : p.1.val = 0 := by
    by_contra hpne
    have hmem0 : f₁ p ∈ (x₁ ⟨0, by omega⟩).1 := by
      rw [h0eq, ← (Fin.ext hq0 : q.1 = ⟨0, by omega⟩), heq]; exact hq_mem
    exact hdisj₁ p.1 ⟨0, by omega⟩ (fun h ↦ hpne (congrArg Fin.val h)) (f₁ p) ⟨hp_mem, hmem0⟩
  have hagree := prismCopyOfGoodThinCycle_zero_eq G hBip hℓ x₁ x₂ hcyc₁ hdisj₁ hcyc₂ hdisj₂ h0eq
    p hp0
  exact ⟨hp0, hq0, (Prod.mk.inj (f₂.injective (hagree.symm.trans heq))).2⟩

private lemma doublePrism_of_many_thin_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {B : ℝ}
    (SH : Finset G.edgeFinset) (H : SimpleGraph SH) [DecidableRel H.Adj]
    (L R : Finset SH) (hLR : Disjoint L R)
    (hH_bip : ∀ u v : SH, H.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (hH_le_Γ : ∀ u v : SH, H.Adj u v → (thinAuxGraph G B).Adj u.1 v.1)
    (hbeta_for_sub : ∀ (Ksub : SimpleGraph SH) [DecidableRel Ksub.Adj],
      (∀ u v : SH, Ksub.Adj u v → H.Adj u v) →
      H.edgeFinset.card ≤ 2 * Ksub.edgeFinset.card →
      ∀ (Xmap : SH → Finset V), (∀ u : SH, ((Xmap u).card : ℝ) ≤ 4 * (ℓ : ℝ)) →
      ∃ x : cycleGraph (2 * ℓ) →g Ksub,
        ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u ∈ Xmap (x i), u ∉ (x j).1.1) :
    doublePrismGraph ℓ ⊑ G := by
  classical
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  let P : (cycleGraph (2 * ℓ) →g H) → Prop := fun c ↦
    ∀ i j : Fin (2 * ℓ), i ≠ j → ∀ u : V, ¬ (u ∈ (c i).1.1 ∧ u ∈ (c j).1.1)
  have hpair_card : ∀ e : G.edgeFinset, (Finset.univ.filter (· ∈ e.1)).card ≤ 2 := fun e ↦ by
    obtain ⟨a, b, _, _, _, heq⟩ := mem_bipartite_endpoints hBip (mem_edgeFinset.mp e.2)
    have hsub : Finset.univ.filter (· ∈ e.1) ⊆ {a, b} := fun u hu ↦ by
      have := (mem_filter.mp hu).2; rw [heq, Sym2.mem_iff] at this
      rcases this with rfl | rfl <;> simp
    exact (card_le_card hsub).trans card_le_two
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  have hcyc_succ : ∀ i : Fin (2 * ℓ), (cycleGraph (2 * ℓ)).Adj i (i + 1) := fun i ↦ by
    rw [cycleGraph_adj']; right; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ)]
  have hstep : ∀ S : Finset SH, S ⊆ L →
      H.edgeFinset.card ≤
        2 * (H.between ((L \ S : Finset SH) : Set SH) (R : Set SH)).edgeFinset.card →
      ∃ c : cycleGraph (2 * ℓ) →g H, P c ∧
        (∀ i : Fin (2 * ℓ), c i ∈ L → c i ∉ S) ∧ ∃ i : Fin (2 * ℓ), c i ∈ L := by
    intro S _ hS_edges
    let Ksub := H.between ((L \ S : Finset SH) : Set SH) (R : Set SH)
    let Xedge : SH → Finset V := fun w ↦ Finset.univ.filter (· ∈ w.1.1)
    have hXedge_card : ∀ w : SH, ((Xedge w).card : ℝ) ≤ 4 * (ℓ : ℝ) := fun w ↦ by
      have h2R : ((Xedge w).card : ℝ) ≤ 2 := by exact_mod_cast hpair_card w.1
      linarith
    obtain ⟨c, hc_good⟩ := hbeta_for_sub Ksub (fun _ _ h ↦ between_le h) hS_edges Xedge hXedge_card
    have hc_notS : ∀ i : Fin (2 * ℓ), c i ∈ L → c i ∉ S := fun i hiL ↦
      (between_adj.mp (c.map_rel (hcyc_succ i))).2.elim (fun h1 ↦ (Finset.mem_sdiff.mp h1.1).2)
        (fun h1 ↦ False.elim (Finset.disjoint_left.mp hLR hiL h1.1))
    have hexL : ∃ i : Fin (2 * ℓ), c i ∈ L :=
      (between_adj.mp (c.map_rel (hcyc_succ 0))).2.elim
        (fun h1 ↦ ⟨0, (Finset.mem_sdiff.mp h1.1).1⟩)
        (fun h2 ↦ ⟨0 + 1, (Finset.mem_sdiff.mp h2.2).1⟩)
    exact ⟨{ toFun := fun i ↦ c i, map_rel' := fun hij ↦ between_le (c.map_rel hij) },
      fun i j hij u ⟨hu1, hu2⟩ ↦ hc_good i j hij u (mem_filter.mpr ⟨mem_univ _, hu1⟩) hu2,
      hc_notS, hexL⟩
  obtain ⟨S, assign, _, hSR_edges, hassign⟩ := greedy_disjoint_good_cycles H L R hLR hH_bip P hstep
  let Xmap : SH → Finset V := fun w ↦
    if w ∈ S then
      (Finset.univ : Finset (Fin (2 * ℓ))).biUnion fun i ↦
        Finset.univ.filter (· ∈ ((assign w) i).1.1)
    else Finset.univ.filter (· ∈ w.1.1)
  have hXmap_card : ∀ w : SH, ((Xmap w).card : ℝ) ≤ 4 * (ℓ : ℝ) := fun w ↦ by
    dsimp only [Xmap]; split_ifs
    · have h1 : ((Finset.univ : Finset (Fin (2 * ℓ))).biUnion
          fun i ↦ Finset.univ.filter (· ∈ ((assign w) i).1.1)).card ≤ 4 * ℓ :=
        Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun i _ ↦ hpair_card ((assign w) i).1).trans
            (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega))
      exact_mod_cast h1
    · have h1 : ((Finset.univ.filter (· ∈ w.1.1)).card : ℝ) ≤ 2 := by exact_mod_cast hpair_card w.1
      linarith
  obtain ⟨cStar, hcStar_good⟩ :=
    hbeta_for_sub (H.between (S : Set SH) (R : Set SH)) (fun _ _ h ↦ between_le h) hSR_edges
      Xmap hXmap_card
  have hexS : ∃ i₀ : Fin (2 * ℓ), cStar i₀ ∈ S :=
    (between_adj.mp (cStar.map_rel (hcyc_succ 0))).2.elim (fun h1 ↦ ⟨0, h1.1⟩)
      (fun h2 ↦ ⟨0 + 1, h2.2⟩)
  obtain ⟨i₀, hi₀S⟩ := hexS
  obtain ⟨hP_assign, ⟨j₀, hj₀eq⟩⟩ := hassign (cStar i₀) hi₀S
  let x₁ : Fin (2 * ℓ) → G.edgeFinset := fun i ↦ ((assign (cStar i₀)) (j₀ + i)).1
  let x₂ : Fin (2 * ℓ) → G.edgeFinset := fun i ↦ (cStar (i₀ + i)).1
  have hXmap_self : ∀ w : SH, ∀ u ∈ w.1.1, u ∈ Xmap w := fun w u hu ↦ by
    dsimp only [Xmap]; split_ifs with hwS
    · obtain ⟨_, ⟨j, hjeq⟩⟩ := hassign w hwS
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, by rw [hjeq]; exact hu⟩⟩
    · exact mem_filter.mpr ⟨mem_univ _, hu⟩
  have h0eq : x₁ ⟨0, by omega⟩ = x₂ ⟨0, by omega⟩ := by
    dsimp only [x₁, x₂]
    have hz : (⟨0, by omega⟩ : Fin (2 * ℓ)) = 0 := rfl
    rw [hz, add_zero, add_zero, hj₀eq]
  refine doublePrism_of_glued_thin_cycles G hBip (by omega) x₁ x₂
    (fun i j hij ↦ hH_le_Γ _ _ ((assign (cStar i₀)).map_rel (rotate_cycleGraph_adj j₀ i j hij)))
    (fun i j hij ↦ hP_assign (j₀ + i) (j₀ + j) (fun h ↦ hij (add_left_cancel h)))
    (fun i j hij ↦ hH_le_Γ _ _ (between_le (cStar.map_rel (rotate_cycleGraph_adj i₀ i j hij))))
    (fun i j hij u ⟨hu1, hu2⟩ ↦ hcStar_good (i₀ + i) (i₀ + j) (fun h ↦ hij (add_left_cancel h)) u
      (hXmap_self (cStar (i₀ + i)) u hu1) hu2)
    h0eq (fun i j hj0 u hu1 ↦ ?_)
  have hmemX : u ∈ Xmap (cStar i₀) := by
    dsimp only [Xmap]; rw [ite_eq_left hi₀S]
    exact mem_biUnion.mpr ⟨j₀ + i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hu1⟩⟩
  have hne : i₀ ≠ i₀ + j := fun h ↦ hj0 (by
    have h0 : (0 : Fin (2 * ℓ)) = j := add_left_cancel ((add_zero i₀).trans h)
    rw [← h0]; rfl)
  exact hcStar_good i₀ (i₀ + j) hne u hmemX

private lemma doublePrism_of_many_thin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {AG BG : Set V} (hBip : G.IsBipartiteWith AG BG)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {C : ℝ} (hC : 10 ^ 5 * (ℓ : ℝ) ≤ C) (hn : 1 ≤ Fintype.card V)
    (hedges : C * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ))
    (hthin : 4 * ((2⁻¹ : ℝ) ^ 5 *
        (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 4) ≤
      ((thinFourCycleTuples G (10 ^ 6 * (ℓ : ℝ) *
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)))).card : ℝ))
    (hm_bound : ∀ m' : ℕ, (G.edgeFinset.card : ℝ) ^ ((1 : ℝ) / 2) / 16 ≤ (m' : ℝ) →
      10 ^ 7 * (ℓ : ℝ) ^ 3 *
        (4 * (ℓ : ℝ) * (10 ^ 6 * (ℓ : ℝ)) * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6))) *
        (m' : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ) - (1 : ℝ) / 6) * (Real.log (m' : ℝ)) ^ 4 < 1) :
    doublePrismGraph ℓ ⊑ G := by
  classical
  set d : ℝ := 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
  set B : ℝ := 10 ^ 6 * (ℓ : ℝ) * Real.sqrt d
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hC_pos : 0 < C := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hd_ge_2C := avgDegree_ge_two_mul_sqrt G hn hedges
  have hd_pos : 0 < d := by have := Real.sqrt_pos.mpr hn_pos; nlinarith
  let Γ := thinAuxGraph G B
  have hΓ_edges : (1 / 64 : ℝ) * d ^ 4 ≤ (Γ.edgeFinset.card : ℝ) := by
    have h8 : ((thinFourCycleTuples G B).card : ℝ) ≤ 8 * (Γ.edgeFinset.card : ℝ) := by
      exact_mod_cast card_edgeFinset_thinAuxGraph_ge G B
    linarith [show 4 * ((2⁻¹ : ℝ) ^ 5 * d ^ 4) = (1 / 8 : ℝ) * d ^ 4 by ring]
  have hΓ_pos : 0 < Γ.edgeFinset.card :=
    Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hd_pos 4)) hΓ_edges)
  obtain ⟨L₀, R₀, hL₀R₀, _, _, hΓ₁_edges⟩ := exists_balanced_bipartite_subgraph Γ
  let Γ₁ := Γ.between (L₀ : Set G.edgeFinset) (R₀ : Set G.edgeFinset)
  have hΓ₁_edges' : Γ.edgeFinset.card ≤ 2 * Γ₁.edgeFinset.card := hΓ₁_edges
  obtain ⟨SH, _, hSH_edges, _⟩ :=
    exists_subgraph_card_edgeFinset_ge_half_and_minDegree Γ₁ (by omega)
  let H := Γ₁.induce (SH : Set G.edgeFinset)
  have hSH_edges' : Γ₁.edgeFinset.card ≤ 2 * H.edgeFinset.card := hSH_edges
  have hH_edges_ge : (1 / 256 : ℝ) * d ^ 4 ≤ (H.edgeFinset.card : ℝ) := by
    have h1 : (Γ.edgeFinset.card : ℝ) ≤ 4 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast (show Γ.edgeFinset.card ≤ 4 * H.edgeFinset.card by omega)
    linarith
  have hH_le_Γ : ∀ u v : SH, H.Adj u v → Γ.Adj u.1 v.1 := fun _ _ h ↦ between_le h
  let L : Finset SH := Finset.univ.filter fun u : SH ↦ u.1 ∈ L₀
  let R : Finset SH := Finset.univ.filter fun u : SH ↦ u.1 ∈ R₀
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun u huL huR ↦
    Finset.disjoint_left.mp hL₀R₀ (mem_filter.mp huL).2 (mem_filter.mp huR).2
  have hH_bip : ∀ u v : SH, H.Adj u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L) := fun u v huv ↦
    (between_adj.mp huv).2.imp
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
  exact doublePrism_of_many_thin_bipartite G hBip hℓ SH H L R hLR hH_bip hH_le_Γ
    (good_thin_cycle_in_dense_sub G hBip hℓ hC hn hedges SH H hH_le_Γ hH_edges_ge hm_bound)

end DoublePrismAnalytic

/-! ### 3. Main Extremal Theorems -/

section MainTheorems

/-- **Extremal bound for edge-glued double prisms**: for every `ℓ ≥ 7`,
`ex(n, C^{\Join}_{2\ell}) = O(n^{3/2})`. -/
theorem isBigO_extremalNumber_doublePrismGraph {ℓ : ℕ} (hℓ : 7 ≤ ℓ) :
    (fun n : ℕ ↦ (extremalNumber n (doublePrismGraph ℓ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  set C : ℝ := 10 ^ 5 * (ℓ : ℝ)
  have hℓR : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  set A : ℝ := 10 ^ 7 * (ℓ : ℝ) ^ 3 *
    (4 * (ℓ : ℝ) * (10 ^ 6 * (ℓ : ℝ)) * 256 / (C ^ 2 * (2 * C ^ 2) ^ ((1 : ℝ) / 6)))
  obtain ⟨M, _, hM⟩ := exists_nat_rpow_log_bound hℓ (by positivity : 0 < A)
  obtain ⟨N₀, hN₀⟩ := exists_almostRegular_subgraph_three_halves (C := 3 * C) (by linarith)
  let N : ℕ := max (max N₀ 2) ((16 * M) ^ 16)
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * C, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_right N₀ 2).trans ((le_max_left _ _).trans hn)
    exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity),
    ← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  by_contra hgt; push Not at hgt; rw [Fintype.card_fin] at hgt
  obtain ⟨L, R, hLR, _, _, hG₀_edges⟩ := exists_balanced_bipartite_subgraph G
  let G₀ := G.between (L : Set (Fin n)) (R : Set (Fin n))
  have hG₀_dense :
      3 * C * (Fintype.card (Fin n) : ℝ) ^ ((3 : ℝ) / 2) ≤ (G₀.edgeFinset.card : ℝ) := by
    rw [Fintype.card_fin]
    linarith
      [show (G.edgeFinset.card : ℝ) ≤ 2 * (G₀.edgeFinset.card : ℝ) by exact_mod_cast hG₀_edges]
  have hnN₀ : N₀ ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_left N₀ 2).trans ((le_max_left _ _).trans hn)
  obtain ⟨S, hSne, hS_card_lb, hS_dense, hS_reg⟩ := hN₀ G₀ hnN₀ hG₀_dense
  let G₁ := G₀.induce (S : Set (Fin n))
  have hG₁_dense : C * (Fintype.card S : ℝ) ^ ((3 : ℝ) / 2) ≤ (G₁.edgeFinset.card : ℝ) := by
    rw [Fintype.card_coe]; linarith [show 3 * C / 3 = C by ring]
  have hG₁_card_pos : 1 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact card_pos.mpr hSne
  have hG₁_bip : G₁.IsBipartiteWith {v : S | v.1 ∈ L} {v : S | v.1 ∈ R} :=
    ⟨Set.disjoint_left.mpr fun _ hvL hvR ↦ Finset.disjoint_left.mp hLR hvL hvR,
      fun _ _ huv ↦ (between_adj.mp huv).2⟩
  set d₁ : ℝ := 2 * (G₁.edgeFinset.card : ℝ) / (Fintype.card S : ℝ)
  have hd₁_ge20 : 20 * Real.sqrt (Fintype.card S : ℝ) ≤ d₁ := by
    have hd₁_2C : 2 * C * Real.sqrt (Fintype.card S : ℝ) ≤ d₁ :=
      avgDegree_ge_two_mul_sqrt G₁ hG₁_card_pos hG₁_dense
    have : (10 : ℝ) ≤ C := by dsimp only [C]; linarith
    nlinarith [Real.sqrt_nonneg (Fintype.card S : ℝ)]
  have h4c : 8 * ((2⁻¹ : ℝ) ^ 5 * d₁ ^ 4) ≤ ((fourCycleTuples G₁).card : ℝ) := by
    simpa [d₁, Fintype.card_coe] using card_fourCycleTuples_ge_of_avgDegree G₁ hd₁_ge20
  set B₁ : ℝ := 10 ^ 6 * (ℓ : ℝ) * Real.sqrt d₁
  have hsplit : ((thinFourCycleTuples G₁ B₁).card : ℝ) + ((thickFourCycleTuples G₁ B₁).card : ℝ) =
      ((fourCycleTuples G₁).card : ℝ) := by exact_mod_cast card_thin_add_thick G₁ B₁
  have hsub : doublePrismGraph ℓ ⊑ G₁ := by
    by_cases hthick : 4 * ((2⁻¹ : ℝ) ^ 5 * d₁ ^ 4) ≤ ((thickFourCycleTuples G₁ B₁).card : ℝ)
    · exact doublePrism_of_many_thick G₁ hG₁_bip hℓ le_rfl hG₁_card_pos hS_reg hG₁_dense hthick
    · have hthin : 4 * ((2⁻¹ : ℝ) ^ 5 * d₁ ^ 4) ≤ ((thinFourCycleTuples G₁ B₁).card : ℝ) := by
        linarith
      refine doublePrism_of_many_thin G₁ hG₁_bip hℓ le_rfl hG₁_card_pos hG₁_dense hthin ?_
      intro m' hm'
      have hM_le_n16 : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 16) / 16 := by
        have hn16R : (16 * (M : ℝ)) ^ (16 : ℕ) ≤ (n : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hn
        have hr := Real.rpow_le_rpow (by positivity) hn16R (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul (by positivity),
          show ((16 : ℕ) : ℝ) * ((1 : ℝ) / 16) = 1 by norm_num, Real.rpow_one] at hr
        linarith
      have hn18_le_e1 : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (G₁.edgeFinset.card : ℝ) := by
        have hS_lb : (n : ℝ) ^ ((1 : ℝ) / 12) ≤ (Fintype.card S : ℝ) := by
          rw [Fintype.card_coe]; simpa [Fintype.card_fin] using hS_card_lb
        have hpow := Real.rpow_le_rpow (by positivity) hS_lb (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 12) * ((3 : ℝ) / 2) = 1 / 8 by norm_num] at hpow
        have : (1 : ℝ) ≤ C := by dsimp only [C]; linarith
        have : (0 : ℝ) ≤ (Fintype.card S : ℝ) ^ ((3 : ℝ) / 2) := by positivity
        nlinarith
      have hn16_le_e12 : (n : ℝ) ^ ((1 : ℝ) / 16) ≤ (G₁.edgeFinset.card : ℝ) ^ ((1 : ℝ) / 2) := by
        have hr := Real.rpow_le_rpow (by positivity) hn18_le_e1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 8) * ((1 : ℝ) / 2) = 1 / 16 by norm_num] at hr
      exact hM m' (by exact_mod_cast (by linarith : (M : ℝ) ≤ (m' : ℝ)))
  have h10 : G₁ ⊑ G₀ := ⟨Copy.induce G₀ (S : Set (Fin n))⟩
  exact hfree (hsub.trans (h10.trans (IsContained.of_le between_le)))

/-- **Extremal bound for deleted double prisms**: for every `ℓ ≥ 7`,
`ex(n, C^{\Join-}_{2\ell}) = O(n^{3/2})`. -/
theorem isBigO_extremalNumber_doublePrismMinusGraph {ℓ : ℕ} (hℓ : 7 ≤ ℓ) :
    (fun n : ℕ ↦ (extremalNumber n (doublePrismMinusGraph ℓ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hle : (fun n : ℕ ↦ (extremalNumber n (doublePrismMinusGraph ℓ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (doublePrismGraph ℓ) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_natCast, Real.norm_natCast, one_mul]
    exact_mod_cast extremalNumber_doublePrismMinusGraph_le n ℓ
  exact hle.trans (isBigO_extremalNumber_doublePrismGraph hℓ)

/-- For every `2 ≤ ℓ`, the deleted double prism `C^{\Join-}_{2\ell}` is critical `2`-degenerate. -/
theorem doublePrismMinusGraph_isCriticalDegenerate_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsCriticalDegenerate (doublePrismMinusGraph ℓ) 2 :=
  ⟨doublePrismMinusGraph_isSubgraphDegenerate_two hℓ,
    doublePrismInl ℓ (⟨1, by omega⟩, 0),
    doublePrismMinusGraph_degree_one_zero hℓ,
    fun _ hv ↦ doublePrismMinusGraph_three_le_degree_of_ne hℓ hv⟩

/-- For every `ℓ ≥ 7`, `C^{\Join-}_{2\ell}` is bipartite, critical `2`-degenerate, and satisfies
`ex(n, C^{\Join-}_{2\ell}) = O(n^{3/2})`. -/
theorem doublePrismMinusGraph_main_three {ℓ : ℕ} (hℓ : 7 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).IsBipartite ∧
      IsCriticalDegenerate (doublePrismMinusGraph ℓ) 2 ∧
      ((fun n : ℕ ↦ (extremalNumber n (doublePrismMinusGraph ℓ) : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2))) :=
  ⟨doublePrismMinusGraph_isBipartite ℓ,
    doublePrismMinusGraph_isCriticalDegenerate_two (by omega),
    isBigO_extremalNumber_doublePrismMinusGraph hℓ⟩

/-- **Infinitely many critical `2`-degenerate graphs with `O(m^{3/2})` Turán number**: for every
`k : ℕ`, there exists a bipartite critical `2`-degenerate simple graph `H` on `Fin n` with `k ≤ n`
and `ex(m, H) = O(m^{3/2})`. -/
theorem exists_infinitely_many_critical_two_degenerate (k : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      k ≤ n ∧ H.IsBipartite ∧ IsCriticalDegenerate H 2 ∧
      ((fun m : ℕ ↦ (extremalNumber m H : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ ((3 : ℝ) / 2))) := by
  classical
  set ℓ : ℕ := max 7 (k + 1)
  have hℓ7 : 7 ≤ ℓ := le_max_left _ _
  let e : DoublePrismVertex ℓ ≃ Fin (8 * ℓ - 2) :=
    Fintype.equivFinOfCardEq (doublePrismGraph_card (by omega))
  let H : SimpleGraph (Fin (8 * ℓ - 2)) := (doublePrismMinusGraph ℓ).map e.toEmbedding
  have hiso : doublePrismMinusGraph ℓ ≃g H := Iso.map e (doublePrismMinusGraph ℓ)
  obtain ⟨hbip, hcrit, hbigO⟩ := doublePrismMinusGraph_main_three hℓ7
  have hH_bip : H.IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨Coloring.mk (c ∘ hiso.symm) fun h ↦ c.valid (hiso.symm.map_rel_iff.mpr h)⟩
  have hH_bigO : (fun m : ℕ ↦ (extremalNumber m H : ℝ)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ ((3 : ℝ) / 2)) := by
    have heq : (fun m : ℕ ↦ (extremalNumber m H : ℝ)) =
        (fun m : ℕ ↦ (extremalNumber m (doublePrismMinusGraph ℓ) : ℝ)) := by
      ext m; exact congrArg Nat.cast (extremalNumber_congr rfl hiso.symm)
    rwa [heq]
  exact ⟨8 * ℓ - 2, H, inferInstance, by omega, hH_bip,
    (Iso.isCriticalDegenerate_iff hiso).mp hcrit, hH_bigO⟩

end MainTheorems

end Papers.arxiv_2501_12953
