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

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_19681.Appendix

/-!
# Extremal Constructions, Sharp Asymptotic Lower Bounds, and Feasibility Bounds

Finite-graph membership and first Zagreb index lower bounds for the quasi-star $S(n, m)$ and the
constrained constructions $G_1(n, m, \ell, k)$ and $G_2(n, m, \ell, k)$, sharp asymptotic cherry
density lower bounds for $I(S_2, \rho, \alpha, \beta)$, and upper-density feasibility bounds with
a genuine-carrier interior counterexample, formalized under standard Lean axioms
(`arXiv:2510.19681`).

## Main declarations

* **Finite edge counts, Zagreb bounds, and membership**: `le_firstZagrebIndex_quasiClique`,
  `le_firstZagrebIndex_quasiStar`, `quasiStar_mem_constrainedGraphFamily`,
  `card_edgeFinset_extremalGraphG1`, `extremalGraphG1_mem_constrainedGraphFamily`,
  `le_firstZagrebIndex_extremalGraphG1`, `card_edgeFinset_extremalGraphG2`,
  `extremalGraphG2_mem_constrainedGraphFamily`, `le_firstZagrebIndex_extremalGraphG2`.
* **Sharp asymptotic lower bounds**: `two_mul_sub_one_add_rpow_le_asymptoticCherryDensity`,
  `alpha_cube_add_sqrt_le_asymptoticCherryDensity`, `max_two_le_asymptoticCherryDensity`,
  `g1_bound_le_asymptoticCherryDensity`, `max_three_le_asymptoticCherryDensity`.
* **Upper-density feasibility and interior counterexample**:
  `constrainedGraphFamily_eq_empty_of_gt_one_sub_sq`,
  `nonempty_constrainedGraphFamily_counterexample`,
  `asymptoticCherryDensity_counterexample_le`, `not_unguarded_fact_lower_bound`.

## Source correspondence

Corresponds to Section 1.1 (`Star_main_revision.tex`,
lines 221--248): `\label{FACT:lower-bound}` (`arXiv:2510.19681`).

## Formalization Notes

In `arXiv:2510.19681` (`\label{FACT:lower-bound}`, lines 241--248), the three-branch lower
bound is stated under $\alpha + \beta \le 1$ and $\rho \ge 2\beta - \beta^2$ without upper edge
density hypotheses. For $\rho > 1 - \alpha^2$, every graph on $n$ vertices with an independent
set of size $\ell = \lfloor \alpha n \rfloor$ has at most $\binom{n}{2} - \binom{\ell}{2}$
edges, so $\mathcal{G}(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor,
\lfloor \beta n \rfloor)$ is eventually empty (`constrainedGraphFamily_eq_empty_of_gt_one_sub_sq`).
Moreover, in the interior regime $(1 - \alpha)^2 + 2\alpha\beta < \rho \le 1 - \alpha^2$, the
clique $[a]$ and independent part $[n - \ell + 1, n]$ of $G_1(n, m, \ell, k)$ overlap; at the
interior point $(\rho, \alpha, \beta) = (74/100, 1/2, 1/100)$, the family is nonempty for all
$n \ge 10$ (`nonempty_constrainedGraphFamily_counterexample`), yet $I(S_2, \rho, \alpha, \beta)
\le 5/8$ whereas the $G_1$ branch exceeds $5/8$ (`not_unguarded_fact_lower_bound`). Adding
$\rho \le 1 - \alpha^2$ for the $S$ and $G_2$ branches (`max_two_le_asymptoticCherryDensity`,
which suffices for the main theorems) and $\rho \le (1 - \alpha)^2 + 2\alpha\beta$ for the full
three-branch bound (`max_three_le_asymptoticCherryDensity`) yields sharp unconditional theorems.
-/

public section

open Finset Filter

namespace Papers.arxiv_2510_19681

/-! ### 1. Finite Edge Counts, Zagreb Bounds, and Constrained-Family Membership -/

private lemma degree_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) (v : V) :
    G.degree v = H.degree v := by subst h; congr!

private lemma card_edgeFinset_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    #G.edgeFinset = #H.edgeFinset := by subst h; congr!

private lemma firstZagrebIndex_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.firstZagrebIndex = H.firstZagrebIndex := by subst h; congr!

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

private lemma card_fin_lt {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_fin_Ico {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < a)
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) := by
    rw [Finset.disjoint_filter]; intro _ _ _ _; omega
  have hunion : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) ∪
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) =
        (Finset.univ.filter fun u : Fin n ↦ u.1 < b) := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_lt (hab.trans hb), card_fin_lt hb] at hc; omega

private lemma card_fin_lt_ne {n a : ℕ} (ha : a ≤ n) {v : Fin n} (hv : v.1 < a) :
    #(Finset.univ.filter fun u : Fin n ↦ u ≠ v ∧ u.1 < a) = a - 1 := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u ≠ v ∧ u.1 < a) =
      (Finset.univ.filter fun u : Fin n ↦ u.1 < a).erase v := by ext u; simp
  rw [heq, Finset.card_erase_of_mem (by simp [hv]), card_fin_lt ha]

private lemma card_fin_ge {n l : ℕ} (hl : l ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) = l := by
  have hc := card_fin_Ico (Nat.sub_le n l) le_rfl
  have heq : (Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) =
      (Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1 ∧ u.1 < n) := by ext u; simp
  rw [heq, hc]; omega

private lemma card_fin_eq {n a : ℕ} (ha : a < n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 = a) = 1 := by
  have heq : (Finset.univ.filter fun u : Fin n ↦ u.1 = a) = {⟨a, ha⟩} := by
    ext u; simp [Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma degree_eq_card_filter_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (P : Fin n → Prop) [DecidablePred P] (h : ∀ u, G.Adj v u ↔ P u) :
    G.degree v = #(Finset.univ.filter P) := by
  rw [← G.card_neighborFinset_eq_degree]; congr 1; ext u; simp [h u]

private lemma sum_ite_fin {M : Type*} [AddCommMonoid M] {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (c : M) :
    (∑ v : Fin n, if P v then c else 0) = #(Finset.univ.filter P) • c := by
  rw [← Finset.sum_filter, Finset.sum_const]

private lemma sum_ite_pos_and_eq {M : Type*} [AddCommMonoid M] {n b a : ℕ}
    (hab : 0 < b → a < n) (c : M) (hc0 : b = 0 → c = 0) :
    (∑ v : Fin n, if 0 < b ∧ v.1 = a then c else 0) = c := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [hc0 rfl]
  · simp_rw [show ∀ v : Fin n, (0 < b ∧ v.1 = a) ↔ v.1 = a from fun _ ↦ and_iff_right hb]
    rw [sum_ite_fin, card_fin_eq (hab hb), one_smul]

private lemma quasiCliqueK_le_of_le_choose_two {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n.choose 2) :
    quasiCliqueK m ≤ n ∧ (0 < quasiCliqueL m → quasiCliqueK m < n) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt; have : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega); omega
  have hdecomp := quasiCliqueK_choose_two_add_quasiCliqueL m
  have ha : quasiCliqueK m ≤ n := by
    by_contra hgt
    have hc : (n + 1).choose 2 ≤ (quasiCliqueK m).choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [choose_two_succ] at hc; omega
  refine ⟨ha, fun hb ↦ ?_⟩
  by_contra hge; have heq : quasiCliqueK m = n := by omega
  rw [heq] at hdecomp; omega

private lemma degree_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) (v : Fin n) :
    (quasiClique n m).degree v =
      if v.1 < quasiCliqueL m then quasiCliqueK m
      else if v.1 < quasiCliqueK m then quasiCliqueK m - 1
      else if v.1 = quasiCliqueK m then quasiCliqueL m else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [degree_eq_of_eq (quasiClique_zero_edges n) v, SimpleGraph.bot_degree,
      quasiCliqueK_zero, quasiCliqueL_zero]; split_ifs <;> omega
  · obtain ⟨ha, hab⟩ := quasiCliqueK_le_of_le_choose_two hm1 hm
    have hba := quasiCliqueL_lt_quasiCliqueK m
    split_ifs with h1 h2 h3
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ u ≠ v ∧ u.1 < quasiCliqueK m + 1) fun u ↦ by
        rw [quasiClique_adj, ne_comm]; exact and_congr_right fun _ ↦ by omega]
      rw [card_fin_lt_ne (hab (by omega)) (by omega)]; omega
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ u ≠ v ∧ u.1 < quasiCliqueK m) fun u ↦ by
        rw [quasiClique_adj, ne_comm]; exact and_congr_right fun _ ↦ by omega]
      exact card_fin_lt_ne ha h2
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ u.1 < quasiCliqueL m) fun u ↦ by
        rw [quasiClique_adj]
        exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨fun h ↦ by subst h; omega, by omega⟩⟩]
      exact card_fin_lt (by omega)
    · rw [degree_eq_card_filter_adj _ v (fun _ ↦ False) fun u ↦ by
        rw [quasiClique_adj]; exact ⟨fun ⟨_, _⟩ ↦ by omega, False.elim⟩]; simp

private lemma card_edgeFinset_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(quasiClique n m).edgeFinset = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [card_edgeFinset_eq_of_eq (quasiClique_zero_edges n)]; simp
  · obtain ⟨ha, hab⟩ := quasiCliqueK_le_of_le_choose_two hm1 hm
    have hba := (quasiCliqueL_lt_quasiCliqueK m).le; have h1 := one_le_quasiCliqueK m
    have hsum := (quasiClique n m).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin n, (quasiClique n m).degree v =
        (if v.1 < quasiCliqueK m then quasiCliqueK m - 1 else 0) +
          (if v.1 < quasiCliqueL m then 1 else 0) +
          (if 0 < quasiCliqueL m ∧ v.1 = quasiCliqueK m then quasiCliqueL m else 0) := fun v ↦ by
      rw [degree_quasiClique hm v]; split_ifs <;> omega
    simp_rw [hdeg, Finset.sum_add_distrib, sum_ite_fin (fun v : Fin n ↦ v.1 < quasiCliqueK m),
      sum_ite_fin (fun v : Fin n ↦ v.1 < quasiCliqueL m),
      sum_ite_pos_and_eq hab (quasiCliqueL m) (fun h ↦ h),
      card_fin_lt ha, card_fin_lt (hba.trans ha), smul_eq_mul] at hsum
    have := two_mul_choose_two_eq_mul_pred (quasiCliqueK m)
    have := quasiCliqueK_choose_two_add_quasiCliqueL m; omega

private lemma firstZagrebIndex_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) :
    (quasiClique n m).firstZagrebIndex =
      (quasiCliqueK m : ℝ) * ((quasiCliqueK m : ℝ) - 1) ^ 2 +
        (quasiCliqueL m : ℝ) * (2 * (quasiCliqueK m : ℝ) - 1 + (quasiCliqueL m : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [firstZagrebIndex_eq_of_eq (quasiClique_zero_edges n)]
    simp [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  · obtain ⟨ha, hab⟩ := quasiCliqueK_le_of_le_choose_two hm1 hm
    have hba := (quasiCliqueL_lt_quasiCliqueK m).le; have h1 := one_le_quasiCliqueK m
    rw [(quasiClique n m).firstZagrebIndex_eq_sum_degree_sq]
    have hterm : ∀ v : Fin n, ((quasiClique n m).degree v : ℝ) ^ 2 =
        (if v.1 < quasiCliqueL m then (quasiCliqueK m : ℝ) ^ 2 else 0) +
          (if quasiCliqueL m ≤ v.1 ∧ v.1 < quasiCliqueK m then
            ((quasiCliqueK m - 1 : ℕ) : ℝ) ^ 2 else 0) +
          (if 0 < quasiCliqueL m ∧ v.1 = quasiCliqueK m then (quasiCliqueL m : ℝ) ^ 2 else 0) :=
      fun v ↦ by
        rw [degree_quasiClique hm v]
        rcases eq_or_ne (quasiCliqueL m) 0 with hb0 | hb0 <;> split_ifs <;> simp_all <;> omega
    simp_rw [hterm, Finset.sum_add_distrib, sum_ite_fin (fun v : Fin n ↦ v.1 < quasiCliqueL m),
      sum_ite_fin (fun v : Fin n ↦ quasiCliqueL m ≤ v.1 ∧ v.1 < quasiCliqueK m),
      sum_ite_pos_and_eq hab ((quasiCliqueL m : ℝ) ^ 2) (fun h ↦ by simp [h]),
      card_fin_lt (hba.trans ha), card_fin_Ico hba ha, nsmul_eq_mul,
      Nat.cast_sub hba, Nat.cast_sub h1, Nat.cast_one]; ring

/-- Lower bound on the first Zagreb index of `quasiClique n m` for `m ≤ n.choose 2`. -/
theorem le_firstZagrebIndex_quasiClique {n m : ℕ} (hm : m ≤ n.choose 2) :
    (quasiCliqueK m : ℝ) * ((quasiCliqueK m : ℝ) - 1) ^ 2 ≤
      (quasiClique n m).firstZagrebIndex := by
  rw [firstZagrebIndex_quasiClique hm]
  nlinarith [show (1 : ℝ) ≤ quasiCliqueK m from mod_cast one_le_quasiCliqueK m,
    Nat.cast_nonneg (α := ℝ) (quasiCliqueL m)]

private lemma card_edgeFinset_quasiStar {n m : ℕ} (hm : m ≤ n.choose 2) :
    #(quasiStar n m).edgeFinset = m := by
  rw [card_edgeFinset_eq_of_eq (quasiStar_def n m), card_edgeFinset_compl, Fintype.card_fin,
    card_edgeFinset_quasiClique (Nat.sub_le _ _)]; omega

/-- Lower bound on the first Zagreb index of `quasiStar n m` for `1 ≤ n`. -/
theorem le_firstZagrebIndex_quasiStar {n m : ℕ} (hn : 1 ≤ n) :
    (quasiCliqueK (n.choose 2 - m) : ℝ) * ((quasiCliqueK (n.choose 2 - m) : ℝ) - 1) ^ 2 +
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 - 4 * ((n : ℝ) - 1) * ((n.choose 2 - m : ℕ) : ℝ) ≤
        (quasiStar n m).firstZagrebIndex := by
  have hm' : n.choose 2 - m ≤ n.choose 2 := Nat.sub_le _ _
  rw [firstZagrebIndex_eq_of_eq (quasiStar_def n m), firstZagrebIndex_compl _ (by simpa using hn),
    Fintype.card_fin, card_edgeFinset_quasiClique hm']
  linarith [le_firstZagrebIndex_quasiClique (n := n) hm']

private lemma choose_two_partition {n k : ℕ} (hk : k ≤ n) :
    k.choose 2 + k * (n - k) + (n - k).choose 2 = n.choose 2 := by
  have h1 := two_mul_choose_two_eq_mul_pred k; have h2 := two_mul_choose_two_eq_mul_pred (n - k)
  have h3 := two_mul_choose_two_eq_mul_pred n
  have hcalc : k * (k - 1) + 2 * (k * (n - k)) + (n - k) * (n - k - 1) = n * (n - 1) := by
    rcases k with _ | k'
    · simp
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · simp
      · zify [hk, show 1 ≤ k' + 1 by omega, show 1 ≤ n - (k' + 1) by omega,
          show 1 ≤ n by omega]; ring
  omega

/-- Finite membership of `quasiStar n m` in `constrainedGraphFamily n m l k`. -/
theorem quasiStar_mem_constrainedGraphFamily {n m l k : ℕ} (hm : m ≤ n.choose 2)
    (hkl : k + l ≤ n) (hk : k.choose 2 + k * (n - k) ≤ m) (hl : l.choose 2 ≤ n.choose 2 - m) :
    quasiStar n m ∈ constrainedGraphFamily n m l k := by
  rw [mem_constrainedGraphFamily_iff_degree]
  refine ⟨card_edgeFinset_quasiStar hm, Finset.univ.filter fun v : Fin n ↦ v.1 < l, ?_,
    card_fin_lt (by omega), ?_⟩
  · intro u hu v hv huv
    have hu' := lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (le_quasiCliqueK_iff.mpr hl)
    have hv' := lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (le_quasiCliqueK_iff.mpr hl)
    rw [quasiStar_adj, quasiClique_adj]; exact fun ⟨_, hnot⟩ ↦ hnot ⟨huv, Or.inl ⟨hu', hv'⟩⟩
  · intro v hv
    have hm'_ub : n.choose 2 - m ≤ (n - k).choose 2 := by
      have := choose_two_partition (show k ≤ n by omega); omega
    rw [degree_eq_of_eq (quasiStar_def n m) v, SimpleGraph.degree_compl, Fintype.card_fin]
    have hdeg_ub : (quasiClique n (n.choose 2 - m)).degree v ≤ n - 1 - k := by
      rw [degree_quasiClique (Nat.sub_le _ _)]
      rcases Nat.eq_zero_or_pos (n.choose 2 - m) with hm0 | hmpos
      · rw [hm0, quasiCliqueK_zero, quasiCliqueL_zero]; split_ifs <;> omega
      · have hnk2 : 2 ≤ n - k := by
          by_contra hlt; have : (n - k).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega); omega
        have hq_le : quasiCliqueK (n.choose 2 - m) ≤ n - k := by
          by_contra hgt
          have hc : (n - k + 1).choose 2 ≤ (quasiCliqueK (n.choose 2 - m)).choose 2 :=
            Nat.choose_le_choose 2 (by omega)
          rw [choose_two_succ] at hc; have := choose_two_quasiCliqueK_le (n.choose 2 - m); omega
        rcases Nat.eq_or_lt_of_le hq_le with hq_eq | hq_lt
        · have hd := quasiCliqueK_choose_two_add_quasiCliqueL (n.choose 2 - m)
          rw [hq_eq] at hd; rw [show quasiCliqueL (n.choose 2 - m) = 0 by omega]
          split_ifs <;> omega
        · have := quasiCliqueL_lt_quasiCliqueK (n.choose 2 - m); split_ifs <;> omega
    have := (Finset.mem_filter.mp hv).2; omega

private lemma degree_le_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H) (v : V) :
    G.degree v ≤ H.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun u hu ↦
    (H.mem_neighborFinset v u).mpr (hle ((G.mem_neighborFinset v u).mp hu))

private lemma quasiClique_adj_lt_of_le_choose_two {n N m' : ℕ} (hm' : m' ≤ N.choose 2)
    {u v : Fin n} (huv : (quasiClique n m').Adj u v) : u.1 < N ∧ v.1 < N := by
  rcases Nat.eq_zero_or_pos m' with rfl | hm1
  · rw [quasiClique_zero_edges] at huv; exact False.elim huv
  · obtain ⟨_, hab⟩ := quasiCliqueK_le_of_le_choose_two hm1 hm'
    have := quasiCliqueL_lt_quasiCliqueK m'; rw [quasiClique_adj] at huv
    rcases huv with ⟨_, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩
    · exact ⟨by omega, by omega⟩
    · have := hab (by omega); exact ⟨by omega, by omega⟩
    · have := hab (by omega); exact ⟨by omega, by omega⟩

private lemma degree_quasiClique_eq_zero_of_ge {n N m' : ℕ} (hm' : m' ≤ N.choose 2)
    {v : Fin n} (hv : N ≤ v.1) : (quasiClique n m').degree v = 0 := by
  rw [← (quasiClique n m').card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]; intro u hu
  have := (quasiClique_adj_lt_of_le_choose_two hm' ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).1
  omega

private lemma extremalGraphG1_adj_iff_quasiClique {n m l k : ℕ} (hkl : k + l ≤ n) {u v : Fin n} :
    (extremalGraphG1 n m l k).Adj u v ↔
      (quasiClique n (m - k * l)).Adj u v ∨
        (u.1 < k ∧ n - l ≤ v.1) ∨ (v.1 < k ∧ n - l ≤ u.1) := by
  rw [extremalGraphG1_adj, quasiClique_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Or.inl ⟨hne, Or.inl h⟩, Or.inr (Or.inl h), Or.inr (Or.inr h),
      Or.inl ⟨hne, Or.inr (Or.inr ⟨h2, h1⟩)⟩, Or.inl ⟨hne, Or.inr (Or.inl ⟨h2, h1⟩)⟩]
  · rcases h with ⟨hne, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | h | h
    · exact ⟨hne, Or.inl h⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
    · exact ⟨fun huv ↦ by subst huv; omega, Or.inr (Or.inl h)⟩
    · exact ⟨fun huv ↦ by subst huv; omega, Or.inr (Or.inr (Or.inl h))⟩

private lemma degree_extremalGraphG1 {n m l k : ℕ} (hkl : k + l ≤ n)
    (hm_ub : m - k * l ≤ (n - l).choose 2) (v : Fin n) :
    (extremalGraphG1 n m l k).degree v =
      (quasiClique n (m - k * l)).degree v +
        (if v.1 < k then l else if n - l ≤ v.1 then k else 0) := by
  by_cases hvl : v.1 < n - l
  · by_cases hvk : v.1 < k
    · rw [← (extremalGraphG1 n m l k).card_neighborFinset_eq_degree]
      have hdisj : Disjoint ((quasiClique n (m - k * l)).neighborFinset v)
          (Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) := by
        rw [Finset.disjoint_left]; intro u hu hge
        have := (quasiClique_adj_lt_of_le_choose_two hm_ub
          ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).2
        have := (Finset.mem_filter.mp hge).2; omega
      have heq : (extremalGraphG1 n m l k).neighborFinset v =
          (quasiClique n (m - k * l)).neighborFinset v ∪
            (Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1) := by
        ext u; simp only [SimpleGraph.mem_neighborFinset,
          extremalGraphG1_adj_iff_quasiClique hkl, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (Or.inr ∘ And.right) (by omega),
          fun h ↦ h.elim Or.inl fun hge ↦ Or.inr (Or.inl ⟨hvk, hge⟩)⟩
      rw [heq, Finset.card_union_of_disjoint hdisj,
        (quasiClique n (m - k * l)).card_neighborFinset_eq_degree, card_fin_ge (by omega)]
      simp [hvk]
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ (quasiClique n (m - k * l)).Adj v u) fun u ↦ by
        rw [extremalGraphG1_adj_iff_quasiClique hkl]
        exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun h1 ↦ False.elim (hvk h1.1)) (by omega),
          Or.inl⟩]
      rw [← degree_eq_card_filter_adj _ v _ fun _ ↦ Iff.rfl]; simp [hvk, Nat.not_le.mpr hvl]
  · have hvge : n - l ≤ v.1 := Nat.le_of_not_lt hvl
    rw [degree_eq_card_filter_adj _ v (fun u ↦ u.1 < k) fun u ↦ by
      rw [extremalGraphG1_adj_iff_quasiClique hkl]
      refine ⟨fun h ↦ ?_, fun huk ↦ Or.inr (Or.inr ⟨huk, hvge⟩)⟩
      rcases h with h | _ | h
      · have := (quasiClique_adj_lt_of_le_choose_two hm_ub h).1; omega
      · omega
      · exact h.1]
    rw [card_fin_lt (by omega), degree_quasiClique_eq_zero_of_ge hm_ub hvge]
    simp [show ¬ v.1 < k by omega, hvge]

/-- Edge count of `extremalGraphG1 n m l k` when `k + l ≤ n`, `k * l ≤ m`, and
`m - k * l ≤ (n - l).choose 2`. -/
theorem card_edgeFinset_extremalGraphG1 {n m l k : ℕ} (hkl : k + l ≤ n) (hm_lb : k * l ≤ m)
    (hm_ub : m - k * l ≤ (n - l).choose 2) :
    #(extremalGraphG1 n m l k).edgeFinset = m := by
  have hm_n : m - k * l ≤ n.choose 2 := hm_ub.trans (Nat.choose_le_choose 2 (Nat.sub_le n l))
  have hsum := (extremalGraphG1 n m l k).sum_degrees_eq_twice_card_edges
  have hsplit : ∀ v : Fin n, (if v.1 < k then l else if n - l ≤ v.1 then k else 0) =
      (if v.1 < k then l else 0) + (if n - l ≤ v.1 then k else 0) := fun v ↦ by split_ifs <;> omega
  simp_rw [degree_extremalGraphG1 hkl hm_ub, hsplit, Finset.sum_add_distrib,
    (quasiClique n (m - k * l)).sum_degrees_eq_twice_card_edges, card_edgeFinset_quasiClique hm_n,
    sum_ite_fin, card_fin_lt (show k ≤ n by omega), card_fin_ge (show l ≤ n by omega),
    smul_eq_mul, Nat.mul_comm l k] at hsum; omega

/-- Finite membership of `extremalGraphG1 n m l k` in `constrainedGraphFamily n m l k`. -/
theorem extremalGraphG1_mem_constrainedGraphFamily {n m l k : ℕ} (hkl : k + l ≤ n)
    (hm_lb : k * l ≤ m) (hm_ub : m - k * l ≤ (n - l).choose 2) :
    extremalGraphG1 n m l k ∈ constrainedGraphFamily n m l k := by
  rw [mem_constrainedGraphFamily_iff_degree]
  refine ⟨card_edgeFinset_extremalGraphG1 hkl hm_lb hm_ub,
    Finset.univ.filter fun v : Fin n ↦ n - l ≤ v.1, ?_, card_fin_ge (by omega), ?_⟩
  · intro u hu v hv _
    have hu' := (Finset.mem_filter.mp hu).2; have hv' := (Finset.mem_filter.mp hv).2
    rw [extremalGraphG1_adj_iff_quasiClique hkl]; rintro (h | _ | _)
    · have := (quasiClique_adj_lt_of_le_choose_two hm_ub h).1; omega
    · omega
    · omega
  · intro v hv; have hv' := (Finset.mem_filter.mp hv).2
    rw [degree_extremalGraphG1 hkl hm_ub v]; simp [show ¬ v.1 < k by omega, hv']

/-- Lower bound on the first Zagreb index of `extremalGraphG1 n m l k`. -/
theorem le_firstZagrebIndex_extremalGraphG1 {n m l k : ℕ} (hkl : k + l ≤ n)
    (hm_lb : k * l + k.choose 2 ≤ m) (hm_ub : m - k * l ≤ (n - l).choose 2) :
    (quasiCliqueK (m - k * l) : ℝ) * ((quasiCliqueK (m - k * l) : ℝ) - 1) ^ 2 +
      2 * (k : ℝ) * (l : ℝ) * ((quasiCliqueK (m - k * l) : ℝ) - 1) +
        (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 ≤
          (extremalGraphG1 n m l k).firstZagrebIndex := by
  have hm_n : m - k * l ≤ n.choose 2 := hm_ub.trans (Nat.choose_le_choose 2 (Nat.sub_le n l))
  have hka : k ≤ quasiCliqueK (m - k * l) := le_quasiCliqueK_iff.mpr (by omega)
  have ha1 := one_le_quasiCliqueK (m - k * l)
  rw [(extremalGraphG1 n m l k).firstZagrebIndex_eq_sum_degree_sq]
  have hpoint : ∀ v : Fin n,
      ((quasiClique n (m - k * l)).degree v : ℝ) ^ 2 +
        (if v.1 < k then
          2 * (l : ℝ) * ((quasiCliqueK (m - k * l) : ℝ) - 1) + (l : ℝ) ^ 2 else 0) +
        (if n - l ≤ v.1 then (k : ℝ) ^ 2 else 0) ≤
        ((extremalGraphG1 n m l k).degree v : ℝ) ^ 2 := fun v ↦ by
    rw [degree_extremalGraphG1 hkl hm_ub v]
    by_cases hvk : v.1 < k
    · simp only [hvk, show ¬ n - l ≤ v.1 by omega, ↓reduceIte, Nat.cast_add, add_zero]
      have hd_ge : quasiCliqueK (m - k * l) - 1 ≤ (quasiClique n (m - k * l)).degree v := by
        rw [degree_quasiClique hm_n v]; have := lt_of_lt_of_le hvk hka; split_ifs <;> omega
      have hd_geR : (quasiCliqueK (m - k * l) : ℝ) - 1 ≤
          ((quasiClique n (m - k * l)).degree v : ℝ) := by
        simpa [Nat.cast_sub ha1] using (Nat.cast_le (α := ℝ)).mpr hd_ge
      nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · by_cases hvge : n - l ≤ v.1
      · rw [degree_quasiClique_eq_zero_of_ge hm_ub hvge]; simp [hvk, hvge]
      · simp [hvk, hvge]
  have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpoint v
  simp_rw [Finset.sum_add_distrib, ← (quasiClique n (m - k * l)).firstZagrebIndex_eq_sum_degree_sq,
    sum_ite_fin, card_fin_lt (show k ≤ n by omega), card_fin_ge (show l ≤ n by omega),
    nsmul_eq_mul] at hsum_le
  linarith [le_firstZagrebIndex_quasiClique hm_n]

private lemma zagreb_sub_le_mul_maxCherryDensity {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn3 : 3 ≤ n) (hmem : G ∈ constrainedGraphFamily n m l k)
    {z : ℝ} (hz : z ≤ G.firstZagrebIndex) :
    z - 2 * (m : ℝ) ≤ ((n : ℝ) * (n - 1) * (n - 2)) * maxCherryDensity n m l k := by
  have hnR : (3 : ℝ) ≤ n := mod_cast hn3
  have hpos : (0 : ℝ) ≤ (n : ℝ) * (n - 1) * (n - 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hm_eq : #G.edgeFinset = m :=
    mem_graphFamilyEdges_iff_card_edgeFinset.mp (mem_constrainedGraphFamily_iff.mp hmem).1
  have hbridge := mul_cherryDensity_eq_firstZagrebIndex_sub G (by simpa using hn3)
  simp only [Fintype.card_fin, hm_eq] at hbridge
  linarith [mul_le_mul_of_nonneg_left (cherryDensity_le_maxCherryDensity hmem) hpos]

private lemma g1_zagreb_sub_le_mul_maxCherryDensity {n m l k : ℕ} (hn3 : 3 ≤ n)
    (hkl : k + l ≤ n) (hm_lb : k * l + k.choose 2 ≤ m) (hm_ub : m + l.choose 2 ≤ n.choose 2) :
    (extremalGraphG1 n (min m ((n - l).choose 2 + k * l)) l k).firstZagrebIndex - 2 * (m : ℝ) ≤
      ((n : ℝ) * (n - 1) * (n - 2)) * maxCherryDensity n m l k := by
  set m₁ := min m ((n - l).choose 2 + k * l)
  have hm₁_ub : m₁ - k * l ≤ (n - l).choose 2 := by
    have : m₁ ≤ (n - l).choose 2 + k * l := min_le_right _ _; omega
  have hextra_le : m - m₁ ≤ (n - l - k) * l := by
    rcases le_total m ((n - l).choose 2 + k * l) with hle | hge
    · have : m₁ = m := min_eq_left hle; omega
    · have hm₁_eq : m₁ = (n - l).choose 2 + k * l := min_eq_right hge
      have hp := choose_two_partition (show l ≤ n by omega)
      have hmul : k * l + (n - l - k) * l = l * (n - l) := by
        zify [show k ≤ n - l by omega]; ring
      omega
  let U := Finset.univ.filter fun u : Fin n ↦ k ≤ u.1 ∧ u.1 < n - l
  let I := Finset.univ.filter fun v : Fin n ↦ n - l ≤ v.1
  let P := U ×ˢ I
  have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ s(p.1, p.2)) P := by
    rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq; dsimp only at heq
    have hu₁ : k ≤ u₁.1 ∧ u₁.1 < n - l := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hv₂ : n - l ≤ v₂.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  have hcard_img : #(P.image fun p : Fin n × Fin n ↦ s(p.1, p.2)) = (n - l - k) * l := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      card_fin_Ico (by omega) (Nat.sub_le n l), card_fin_ge (by omega)]
  obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq (hcard_img ▸ hextra_le)
  let H₀ := extremalGraphG1 n m₁ l k
  let H := H₀ ⊔ SimpleGraph.fromEdgeSet (E' : Set (Sym2 (Fin n)))
  have hE'_nondiag : ∀ e ∈ E', ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp (hE'_sub he); dsimp only
    have hu : k ≤ u.1 ∧ u.1 < n - l := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hv : n - l ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    rw [Sym2.mk_isDiag_iff]; intro h; subst h; omega
  have hdisj_edges : Disjoint H₀.edgeFinset E' := Finset.disjoint_right.mpr fun e he hmem ↦ by
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := Finset.mem_image.mp (hE'_sub he); dsimp only at hmem
    have hu : k ≤ u.1 ∧ u.1 < n - l := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hv : n - l ≤ v.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hadj : H₀.Adj u v := H₀.mem_edgeFinset.mp hmem
    rw [extremalGraphG1_adj_iff_quasiClique hkl] at hadj; rcases hadj with h | _ | _
    · have := (quasiClique_adj_lt_of_le_choose_two hm₁_ub h).2; omega
    · omega
    · omega
  have hedge_union : H.edgeFinset = H₀.edgeFinset ∪ E' := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [H, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
      SimpleGraph.fromEdgeSet_adj, Finset.mem_union, Finset.mem_coe]
    exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ Or.inr h'.1,
      fun h ↦ h.elim Or.inl fun h' ↦ Or.inr ⟨h', Sym2.mk_isDiag_iff.not.mp (hE'_nondiag _ h')⟩⟩
  have hm₁_lb : k * l ≤ m₁ := le_min (by omega) (Nat.le_add_left _ _)
  have hncard : H.edgeSet.ncard = m := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, hedge_union,
      Finset.card_union_of_disjoint hdisj_edges,
      card_edgeFinset_extremalGraphG1 hkl hm₁_lb hm₁_ub, hE'_card]
    have : m₁ ≤ m := min_le_left _ _; omega
  classical
  have hle : H₀ ≤ H := le_sup_left
  have hmem : H ∈ constrainedGraphFamily n m l k := by
    rw [mem_constrainedGraphFamily_iff, mem_graphFamilyEdges_iff]
    refine ⟨hncard, I, ?_, card_fin_ge (by omega), le_minDegreeOn_iff.mpr ?_⟩
    · intro x hx y hy _
      simp only [H, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      have hx' : n - l ≤ x.1 := (Finset.mem_filter.mp hx).2
      have hy' : n - l ≤ y.1 := (Finset.mem_filter.mp hy).2
      rintro (hadj0 | ⟨he, _⟩)
      · rw [extremalGraphG1_adj_iff_quasiClique hkl] at hadj0; rcases hadj0 with h | _ | _
        · have := (quasiClique_adj_lt_of_le_choose_two hm₁_ub h).1; omega
        · omega
        · omega
      · obtain ⟨⟨u, v⟩, hp, heq⟩ := Finset.mem_image.mp (hE'_sub he); dsimp only at heq
        have hu : k ≤ u.1 ∧ u.1 < n - l := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro v hv; have hv' : n - l ≤ v.1 := (Finset.mem_filter.mp hv).2
      have hdeg0 : H₀.degree v = k := by
        rw [degree_extremalGraphG1 hkl hm₁_ub v, degree_quasiClique_eq_zero_of_ge hm₁_ub hv']
        simp [show ¬ v.1 < k by omega, hv']
      exact (le_of_eq hdeg0.symm).trans (degree_le_of_le hle v)
  have hZ : H₀.firstZagrebIndex ≤ H.firstZagrebIndex := by
    rw [H₀.firstZagrebIndex_eq_sum_degree_sq, H.firstZagrebIndex_eq_sum_degree_sq]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hd : (H₀.degree v : ℝ) ≤ (H.degree v : ℝ) := mod_cast degree_le_of_le hle v
    nlinarith [Nat.cast_nonneg (α := ℝ) (H₀.degree v)]
  exact zagreb_sub_le_mul_maxCherryDensity hn3 hmem hZ

private lemma degree_extremalGraphG2 {n m l k : ℕ} (hn : extremalGraphG2A m l + l ≤ n)
    (hb : 0 < extremalGraphG2B m l → extremalGraphG2A m l + l + 1 ≤ n) (v : Fin n) :
    (extremalGraphG2 n m l k).degree v =
      (if v.1 < extremalGraphG2A m l then extremalGraphG2A m l + l - 1
        else if v.1 < extremalGraphG2A m l + l then extremalGraphG2A m l else 0) +
      (if v.1 < extremalGraphG2B m l then 1
        else if v.1 = extremalGraphG2A m l + l then extremalGraphG2B m l else 0) := by
  have hblt := extremalGraphG2B_lt m l
  by_cases hva : v.1 < extremalGraphG2A m l
  · by_cases hvb : v.1 < extremalGraphG2B m l
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ u ≠ v ∧ u.1 < extremalGraphG2A m l + l + 1)
        fun u ↦ by rw [extremalGraphG2_adj, ne_comm]; exact and_congr_right fun _ ↦ by omega]
      rw [card_fin_lt_ne (hb (by omega)) (by omega)]; simp only [hva, hvb, ↓reduceIte]; omega
    · rw [degree_eq_card_filter_adj _ v (fun u ↦ u ≠ v ∧ u.1 < extremalGraphG2A m l + l)
        fun u ↦ by rw [extremalGraphG2_adj, ne_comm]; exact and_congr_right fun _ ↦ by omega]
      rw [card_fin_lt_ne hn (by omega)]
      simp [hva, hvb, show v.1 ≠ extremalGraphG2A m l + l by omega]
  · by_cases hval : v.1 < extremalGraphG2A m l + l
    · by_cases hvb : v.1 < extremalGraphG2B m l
      · have hal1 : extremalGraphG2A m l + l + 1 ≤ n := hb (by omega)
        rw [← (extremalGraphG2 n m l k).card_neighborFinset_eq_degree]
        have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < extremalGraphG2A m l)
            {⟨extremalGraphG2A m l + l, by omega⟩} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]
          rintro ⟨_, hlt⟩; dsimp at hlt; omega
        have heq : (extremalGraphG2 n m l k).neighborFinset v =
            (Finset.univ.filter fun u : Fin n ↦ u.1 < extremalGraphG2A m l) ∪
              {⟨extremalGraphG2A m l + l, by omega⟩} := by
          ext u; simp only [SimpleGraph.mem_neighborFinset, extremalGraphG2_adj, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨fun huv ↦ by subst huv; omega, by omega⟩⟩
        rw [heq, Finset.card_union_of_disjoint hdisj, card_fin_lt (by omega),
          Finset.card_singleton]; simp [hva, hval, hvb]
      · rw [degree_eq_card_filter_adj _ v (fun u ↦ u.1 < extremalGraphG2A m l) fun u ↦ by
          rw [extremalGraphG2_adj]
          exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨fun h ↦ by subst h; omega, by omega⟩⟩]
        rw [card_fin_lt (by omega)]
        simp [hva, hval, hvb, show v.1 ≠ extremalGraphG2A m l + l by omega]
    · by_cases hveq : v.1 = extremalGraphG2A m l + l
      · rw [degree_eq_card_filter_adj _ v (fun u ↦ u.1 < extremalGraphG2B m l) fun u ↦ by
          rw [extremalGraphG2_adj]
          exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨fun h ↦ by subst h; omega, by omega⟩⟩]
        rw [card_fin_lt (by omega)]; split_ifs <;> omega
      · rw [degree_eq_card_filter_adj _ v (fun _ ↦ False) fun u ↦ by
          rw [extremalGraphG2_adj]; exact ⟨fun ⟨_, _⟩ ↦ by omega, False.elim⟩]
        simp; split_ifs <;> omega

/-- Edge count of `extremalGraphG2 n m l k`. -/
theorem card_edgeFinset_extremalGraphG2 {n m l k : ℕ} (hn : extremalGraphG2A m l + l ≤ n)
    (hb : 0 < extremalGraphG2B m l → extremalGraphG2A m l + l + 1 ≤ n) :
    #(extremalGraphG2 n m l k).edgeFinset = m := by
  have hblt := (extremalGraphG2B_lt m l).le
  have hsum := (extremalGraphG2 n m l k).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin n, (extremalGraphG2 n m l k).degree v =
      (if v.1 < extremalGraphG2A m l then extremalGraphG2A m l + l - 1 else 0) +
        (if extremalGraphG2A m l ≤ v.1 ∧ v.1 < extremalGraphG2A m l + l then
          extremalGraphG2A m l else 0) +
        (if v.1 < extremalGraphG2B m l then 1 else 0) +
        (if 0 < extremalGraphG2B m l ∧ v.1 = extremalGraphG2A m l + l then
          extremalGraphG2B m l else 0) := fun v ↦ by
    rw [degree_extremalGraphG2 hn hb v]; split_ifs <;> omega
  simp_rw [hdeg, Finset.sum_add_distrib,
    sum_ite_fin (fun v : Fin n ↦ v.1 < extremalGraphG2A m l),
    sum_ite_fin (fun v : Fin n ↦ extremalGraphG2A m l ≤ v.1 ∧ v.1 < extremalGraphG2A m l + l),
    sum_ite_fin (fun v : Fin n ↦ v.1 < extremalGraphG2B m l),
    sum_ite_pos_and_eq hb (extremalGraphG2B m l) (fun h ↦ h),
    card_fin_lt (by omega : extremalGraphG2A m l ≤ n),
    card_fin_Ico (Nat.le_add_right _ l) hn, Nat.add_sub_cancel_left,
    card_fin_lt (hblt.trans hn), smul_eq_mul] at hsum
  have h2 := two_mul_choose_two_eq_mul_pred (extremalGraphG2A m l)
  have hd := extremalGraphG2A_mul_add_choose_two_add_extremalGraphG2B m l
  have hal_eq : extremalGraphG2A m l * (extremalGraphG2A m l + l - 1) + l * extremalGraphG2A m l =
      extremalGraphG2A m l * (extremalGraphG2A m l - 1) + 2 * (extremalGraphG2A m l * l) := by
    rcases extremalGraphG2A m l with _ | a'
    · simp
    · zify [show 1 ≤ a' + 1 by omega, show 1 ≤ a' + 1 + l by omega]; ring
  omega

/-- Finite membership of `extremalGraphG2 n m l k` in `constrainedGraphFamily n m l k`. -/
theorem extremalGraphG2_mem_constrainedGraphFamily {n m l k : ℕ} (hm_lb : k * l + k.choose 2 ≤ m)
    (hn : extremalGraphG2A m l + l ≤ n)
    (hb : 0 < extremalGraphG2B m l → extremalGraphG2A m l + l + 1 ≤ n) :
    extremalGraphG2 n m l k ∈ constrainedGraphFamily n m l k := by
  have hka : k ≤ extremalGraphG2A m l := le_extremalGraphG2A_iff.mpr hm_lb
  rw [mem_constrainedGraphFamily_iff_degree]
  refine ⟨card_edgeFinset_extremalGraphG2 hn hb,
    Finset.univ.filter fun v : Fin n ↦
      extremalGraphG2A m l ≤ v.1 ∧ v.1 < extremalGraphG2A m l + l,
    ?_, (card_fin_Ico (Nat.le_add_right _ l) hn).trans (Nat.add_sub_cancel_left _ l), ?_⟩
  · intro u hu v hv _; have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2; rw [extremalGraphG2_adj]; rintro ⟨_, _⟩; omega
  · intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨hav, hval⟩
    rw [degree_extremalGraphG2 hn hb v]; simp only [Nat.not_lt.mpr hav, hval, ↓reduceIte]; omega

/-- Lower bound on the first Zagreb index of `extremalGraphG2 n m l k`. -/
theorem le_firstZagrebIndex_extremalGraphG2 {n m l k : ℕ} (hn : extremalGraphG2A m l + l ≤ n)
    (hb : 0 < extremalGraphG2B m l → extremalGraphG2A m l + l + 1 ≤ n) :
    (extremalGraphG2A m l : ℝ) * ((extremalGraphG2A m l : ℝ) + (l : ℝ) - 1) ^ 2 +
      (l : ℝ) * (extremalGraphG2A m l : ℝ) ^ 2 ≤
        (extremalGraphG2 n m l k).firstZagrebIndex := by
  rw [(extremalGraphG2 n m l k).firstZagrebIndex_eq_sum_degree_sq]
  have hpoint : ∀ v : Fin n,
      (if v.1 < extremalGraphG2A m l then ((extremalGraphG2A m l + l - 1 : ℕ) : ℝ) ^ 2 else 0) +
        (if extremalGraphG2A m l ≤ v.1 ∧ v.1 < extremalGraphG2A m l + l then
          (extremalGraphG2A m l : ℝ) ^ 2 else 0) ≤
        ((extremalGraphG2 n m l k).degree v : ℝ) ^ 2 := fun v ↦ by
    let d₀ := if v.1 < extremalGraphG2A m l then extremalGraphG2A m l + l - 1
      else if v.1 < extremalGraphG2A m l + l then extremalGraphG2A m l else 0
    have hd_ge : d₀ ≤ (extremalGraphG2 n m l k).degree v := by
      rw [degree_extremalGraphG2 hn hb v]; exact Nat.le_add_right _ _
    have hsq : (d₀ : ℝ) ^ 2 ≤ ((extremalGraphG2 n m l k).degree v : ℝ) ^ 2 := by
      nlinarith [show (d₀ : ℝ) ≤ (extremalGraphG2 n m l k).degree v from mod_cast hd_ge,
        Nat.cast_nonneg (α := ℝ) d₀]
    refine le_trans ?_ hsq; dsimp only [d₀]; split_ifs <;> simp <;> omega
  have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpoint v
  simp_rw [Finset.sum_add_distrib, sum_ite_fin, card_fin_lt (by omega : extremalGraphG2A m l ≤ n),
    card_fin_Ico (Nat.le_add_right _ l) hn, Nat.add_sub_cancel_left, nsmul_eq_mul] at hsum_le
  have hcast : (extremalGraphG2A m l : ℝ) * ((extremalGraphG2A m l + l - 1 : ℕ) : ℝ) ^ 2 =
      (extremalGraphG2A m l : ℝ) * ((extremalGraphG2A m l : ℝ) + (l : ℝ) - 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos (extremalGraphG2A m l) with ha0 | hapos
    · simp [ha0]
    · rw [Nat.cast_sub (by omega : 1 ≤ extremalGraphG2A m l + l), Nat.cast_add, Nat.cast_one]
  linarith

/-! ### 2. Sharp Asymptotic Lower Bounds -/

private lemma two_mul_cast_choose_two (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  rcases d with _ | k
  · simp
  · simpa [Nat.cast_mul, Nat.cast_add] using
      congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq_mul_pred (k + 1))

private lemma floor_add_floor_le_self {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (n : ℕ) : ⌊β * (n : ℝ)⌋₊ + ⌊α * (n : ℝ)⌋₊ ≤ n := by
  have hkR : (⌊β * (n : ℝ)⌋₊ : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
  have hlR : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  exact_mod_cast (show ((⌊β * (n : ℝ)⌋₊ + ⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ n by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma tendsto_one_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun n ↦ lt_of_lt_of_le hc (by positivity),
    fun c hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_lt_iff₀ hn_pos]
  have h1 : (1 : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).mp hN
  nlinarith [show (N : ℝ) ≤ n from mod_cast (by omega : N ≤ n)]

private lemma tendsto_sub_one_div_nat {f : ℕ → ℝ} {a : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) :
    Filter.Tendsto (fun n ↦ f n - (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds a) := by
  simpa only [sub_zero] using hf.sub tendsto_one_div_nat

private lemma tendsto_add_one_div_nat {f : ℕ → ℝ} {a : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) :
    Filter.Tendsto (fun n ↦ f n + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds a) := by
  simpa only [add_zero] using hf.add tendsto_one_div_nat

private lemma le_asymptoticCherryDensity_of_tendsto_of_frequently {ρ α β B : ℝ} {L : ℕ → ℝ}
    (hL : Filter.Tendsto L Filter.atTop (nhds B))
    (hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      L n ≤ maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊) :
    B ≤ asymptoticCherryDensity ρ α β := by
  by_contra hlt; push Not at hlt
  let c := (B + asymptoticCherryDensity ρ α β) / 2
  have hcB : c < B := by dsimp [c]; linarith
  have hfreq_c : ∃ᶠ n : ℕ in Filter.atTop,
      c ≤ maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ :=
    (hfreq.and_eventually ((tendsto_order.mp hL).1 c hcB)).mono fun _ ⟨h1, h2⟩ ↦ h2.le.trans h1
  have hle := le_asymptoticCherryDensity_of_frequently hfreq_c
  dsimp [c] at hle; linarith

private lemma asymptoticCherryDensity_le_of_tendsto_of_eventually {ρ α β B : ℝ} {U : ℕ → ℝ}
    (hU : Filter.Tendsto U Filter.atTop (nhds B))
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ ≤ U n) :
    asymptoticCherryDensity ρ α β ≤ B := by
  by_contra hgt; push Not at hgt
  let c := (B + asymptoticCherryDensity ρ α β) / 2
  have hBc : B < c := by dsimp [c]; linarith
  have hev_c : ∀ᶠ n : ℕ in Filter.atTop,
      maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ ≤ c :=
    (hev.and ((tendsto_order.mp hU).2 c hBc)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.le
  have hge := asymptoticCherryDensity_le_of_eventually hev_c
  dsimp [c] at hge; linarith

private lemma tendsto_floor_mul_div {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ ↦ (⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sub_one_div_nat tendsto_const_nhds) tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith [Nat.lt_floor_add_one (x * (n : ℝ))]
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))⟩

private lemma tendsto_two_mul_floor_choose_two_div {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds ρ) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ρ - ρ * ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds ρ) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := ρ)).sub ((tendsto_const_nhds (x := ρ)).mul tendsto_one_div_nat)
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ ρ - ρ * ((1 : ℝ) / (n : ℝ)) - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2)
      Filter.atTop (nhds ρ) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] using
      h1.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_one_div_nat.pow 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ (pow_pos hn_pos 2)]
    have hcalc : (ρ - ρ * ((1 : ℝ) / (n : ℝ)) - 2 * ((1 : ℝ) / (n : ℝ)) ^ 2) * (n : ℝ) ^ 2 =
        2 * (ρ * (n.choose 2 : ℝ)) - 2 := by
      rw [show 2 * (ρ * (n.choose 2 : ℝ)) = ρ * (2 * (n.choose 2 : ℝ)) by ring,
        two_mul_cast_choose_two n]; field_simp [hn_pos.ne']
    linarith [Nat.lt_floor_add_one (ρ * (n.choose 2 : ℝ))]
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2)]
    nlinarith [Nat.floor_le (by positivity : 0 ≤ ρ * (n.choose 2 : ℝ)), two_mul_cast_choose_two n]

private lemma tendsto_denom_div_cube :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) / (n : ℝ) ^ 3)
      Filter.atTop (nhds 1) := by
  have h1 := tendsto_sub_one_div_nat (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_nat)
  have h := by simpa only [mul_one] using h1.mul h2
  refine h.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; field_simp [hn_pos.ne']

private lemma le_asymptoticCherryDensity_of_zagreb_tendsto {ρ α β B : ℝ} (hρ0 : 0 ≤ ρ)
    {Z : ℕ → ℝ} (hZ : Filter.Tendsto (fun n : ℕ ↦ Z n / (n : ℝ) ^ 3) Filter.atTop (nhds B))
    (hfreq : ∃ᶠ n : ℕ in Filter.atTop, 3 ≤ n ∧ Z n - 2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) ≤
      ((n : ℝ) * (n - 1) * (n - 2)) *
        maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊) :
    B ≤ asymptoticCherryDensity ρ α β := by
  let m (n : ℕ) := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  have hm_cube : Filter.Tendsto (fun n : ℕ ↦ 2 * (m n : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds 0) := by
    have hp := by simpa only [mul_zero] using
      (tendsto_two_mul_floor_choose_two_div hρ0).mul tendsto_one_div_nat
    exact hp.congr fun _ ↦ by ring
  have hnum : Filter.Tendsto (fun n : ℕ ↦ (Z n - 2 * (m n : ℝ)) / (n : ℝ) ^ 3)
      Filter.atTop (nhds B) := by simpa only [sub_zero, ← sub_div] using hZ.sub hm_cube
  let L (n : ℕ) : ℝ := ((Z n - 2 * (m n : ℝ)) / (n : ℝ) ^ 3) /
    (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) / (n : ℝ) ^ 3)
  have hL : Filter.Tendsto L Filter.atTop (nhds B) := by
    rw [← div_one B]; exact hnum.div tendsto_denom_div_cube one_ne_zero
  refine le_asymptoticCherryDensity_of_tendsto_of_frequently hL (hfreq.mono fun n ⟨hn3, hi⟩ ↦ ?_)
  have hnR : (3 : ℝ) ≤ n := mod_cast hn3
  have hpos : (0 : ℝ) < (n : ℝ) * (n - 1) * (n - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  dsimp only [L, m]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 3 (by linarith : (n : ℝ) ≠ 0)), div_le_iff₀ hpos]
  linarith

private lemma tendsto_quasiCliqueK_div {m' : ℕ → ℕ} {c : ℝ}
    (hm' : Filter.Tendsto (fun n : ℕ ↦ 2 * (m' n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ ↦ (quasiCliqueK (m' n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.sqrt c)) := by
  have hsqrt := (Real.continuous_sqrt.tendsto c).comp hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_sub_one_div_nat hsqrt) (tendsto_add_one_div_nat hsqrt) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    set a := quasiCliqueK (m' n)
    have hlt : m' n < (a + 1).choose 2 := by
      by_contra hge; have := le_quasiCliqueK_iff.mpr (Nat.le_of_not_lt hge); omega
    have hsq : 2 * (m' n : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by
      have h1 : 2 * (m' n : ℝ) ≤ 2 * (((a + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      rw [two_mul_cast_choose_two] at h1; push_cast at h1; nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have hsq_div : 2 * (m' n : ℝ) / (n : ℝ) ^ 2 ≤
        ((a : ℝ) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) ^ 2 := by
      rw [← add_div, div_pow]; exact div_le_div_of_nonneg_right hsq (by positivity)
    dsimp only [Function.comp_apply]; linarith [(Real.sqrt_le_iff).mpr ⟨by positivity, hsq_div⟩]
  · refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
    set a := quasiCliqueK (m' n)
    have hle_m : a.choose 2 ≤ m' n := choose_two_quasiCliqueK_le (m' n)
    have hsq : ((a : ℝ) - 1) ^ 2 ≤ 2 * (m' n : ℝ) := by
      have h1 : 2 * (a.choose 2 : ℝ) ≤ 2 * (m' n : ℝ) := by exact_mod_cast (by omega)
      rw [two_mul_cast_choose_two] at h1
      nlinarith [show (1 : ℝ) ≤ a from mod_cast one_le_quasiCliqueK (m' n)]
    have hsq_div : ((a : ℝ) / (n : ℝ) - (1 : ℝ) / (n : ℝ)) ^ 2 ≤
        2 * (m' n : ℝ) / (n : ℝ) ^ 2 := by
      rw [← sub_div, div_pow]; exact div_le_div_of_nonneg_right hsq (by positivity)
    dsimp only [Function.comp_apply]; linarith [Real.le_sqrt_of_sq_le hsq_div]

private lemma floor_add_choose_two_le_choose_two {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hα : α ∈ Set.Icc 0 1)
    (hρ_ub : ρ ≤ 1 - α ^ 2) (n : ℕ) :
    ⌊ρ * (n.choose 2 : ℝ)⌋₊ + ⌊α * (n : ℝ)⌋₊.choose 2 ≤ n.choose 2 := by
  rcases hα with ⟨hα0, hα1⟩
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hc0 := Nat.choose_eq_zero_of_lt hn2
    have hl1 := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : α * (n : ℝ) ≤ n)
    simp [hc0, Nat.choose_eq_zero_of_lt (show ⌊α * (n : ℝ)⌋₊ < 2 by omega)]
  · set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊; set l := ⌊α * (n : ℝ)⌋₊
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · rw [hl0]; simp only [Nat.choose_zero_succ, add_zero]
      exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)])
    · have hmR := (Nat.floor_le (by positivity : 0 ≤ ρ * (n.choose 2 : ℝ))).trans
        (mul_le_mul_of_nonneg_right hρ_ub (Nat.cast_nonneg _))
      have hlR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
      have hl1 : (1 : ℝ) ≤ l := mod_cast hlpos
      have hlcR : 2 * (l.choose 2 : ℝ) ≤ (α * (n : ℝ)) * (α * (n : ℝ) - 1) := by
        rw [two_mul_cast_choose_two]; nlinarith
      have h2R : 2 * ((m + l.choose 2 : ℕ) : ℝ) ≤ 2 * (n.choose 2 : ℝ) := by
        push_cast; nlinarith [two_mul_cast_choose_two n, show 0 ≤ α * (1 - α) * n by positivity]
      exact_mod_cast (by linarith : ((m + l.choose 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ))

private noncomputable def natFract (x : ℝ) : ℝ := x - (⌊x⌋₊ : ℝ)

private lemma natFract_def (x : ℝ) : natFract x = x - (⌊x⌋₊ : ℝ) := rfl

private lemma natFract_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ natFract x :=
  sub_nonneg.mpr (Nat.floor_le hx)

private lemma natFract_lt_one (x : ℝ) : natFract x < 1 :=
  sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)

private lemma natFract_add_of_lt_one {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 ≤ β)
    (hlt : natFract x + β < 1) : natFract (x + β) = natFract x + β := by
  have hf_eq : ⌊x + β⌋₊ = ⌊x⌋₊ := by
    refine le_antisymm ?_ (Nat.floor_le_floor (by linarith))
    rw [← Nat.lt_succ_iff]; by_contra hge
    have hle := (Nat.cast_le.mpr (Nat.le_of_not_lt hge)).trans (Nat.floor_le (by linarith))
    push_cast at hle; rw [natFract_def] at hlt; linarith
  rw [natFract_def, natFract_def, hf_eq]; ring

private lemma natFract_add_of_one_le {x β : ℝ} (hβ1 : β < 1)
    (hge : 1 ≤ natFract x + β) : natFract (x + β) = natFract x + β - 1 := by
  have hlt2 : natFract x + β < 2 := by linarith [natFract_lt_one x]
  have hf_eq : ⌊x + β⌋₊ = ⌊x⌋₊ + 1 := by
    refine le_antisymm ?_ (by refine Nat.le_floor ?_; push_cast; rw [natFract_def] at hge; linarith)
    rw [← Nat.lt_succ_iff]; by_contra hge2
    have hle := (Nat.cast_le.mpr (Nat.le_of_not_lt hge2)).trans (Nat.floor_le (by
      rw [natFract_def] at hge; linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊]))
    push_cast at hle; rw [natFract_def] at hlt2; linarith
  rw [natFract_def, natFract_def, hf_eq]; push_cast; ring

private lemma frequently_le_natFract {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ᶠ n : ℕ in Filter.atTop, β ≤ natFract (β * (n : ℝ)) := by
  rw [Filter.frequently_atTop]; intro N; by_contra hnone; push Not at hnone
  have hstep : ∀ n ≥ N,
      natFract (β * ((n + 1 : ℕ) : ℝ)) = natFract (β * (n : ℝ)) - (1 - β) := fun n hn ↦ by
    have hmul : β * ((n + 1 : ℕ) : ℝ) = β * (n : ℝ) + β := by push_cast; ring
    rw [hmul]
    by_cases hlt1 : natFract (β * (n : ℝ)) + β < 1
    · exfalso
      have heq := natFract_add_of_lt_one (by positivity) hβ0.le hlt1
      have hltβ := hnone (n + 1) (by omega)
      rw [hmul, heq] at hltβ; linarith [natFract_nonneg (by positivity : 0 ≤ β * (n : ℝ))]
    · rw [natFract_add_of_one_le hβ1 (le_of_not_gt hlt1)]; ring
  have hind : ∀ t : ℕ,
      natFract (β * ((N + t : ℕ) : ℝ)) = natFract (β * (N : ℝ)) - (t : ℝ) * (1 - β) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N + (t + 1) = (N + t) + 1 by omega, hstep (N + t) (by omega), ih]; push_cast; ring
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / (1 - β))
  have ht_gt : 1 < (t : ℝ) * (1 - β) := (div_lt_iff₀ (by linarith : 0 < 1 - β)).mp ht
  have hnonneg := natFract_nonneg (by positivity : 0 ≤ β * ((N + t : ℕ) : ℝ))
  rw [hind t] at hnonneg; linarith [natFract_lt_one (β * (N : ℝ))]

private lemma frequently_choose_two_add_mul_le_floor {ρ β : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      ⌊β * (n : ℝ)⌋₊.choose 2 + ⌊β * (n : ℝ)⌋₊ * (n - ⌊β * (n : ℝ)⌋₊) ≤
        ⌊ρ * (n.choose 2 : ℝ)⌋₊ := by
  rcases hρ with ⟨hρ0, hρ1⟩; rcases hβ with ⟨hβ0, hβ1⟩
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact Filter.Frequently.of_forall fun _ ↦ by simp
  · rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt1
    · obtain rfl : ρ = 1 := by linarith
      exact Filter.Frequently.of_forall fun _ ↦ by simp
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ((1 - β) * β))
      refine ((frequently_le_natFract hβ_pos hβ_lt1).and_eventually
        (Filter.eventually_atTop.mpr ⟨N₀ + 1, fun _ h ↦ h⟩)).mono fun n ⟨hf_ge, hnN⟩ ↦ ?_
      set k := ⌊β * (n : ℝ)⌋₊; set f := natFract (β * (n : ℝ))
      have hk_le : k ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hkR : (k : ℝ) = β * (n : ℝ) - f := by dsimp [k, f]; rw [natFract_def]; ring
      have hf1 : f < 1 := natFract_lt_one _; have hf0 : 0 ≤ f := le_trans hβ_pos.le hf_ge
      have hpos : 0 < (1 - β) * β := mul_pos (by linarith) hβ_pos
      have hprod_gt : 1 < (1 - β) * β * (n : ℝ) := by
        have h1 : 1 < (N₀ : ℝ) * ((1 - β) * β) := (div_lt_iff₀ hpos).mp hN₀
        linarith [mul_le_mul_of_nonneg_right (mod_cast (by omega : N₀ ≤ n) : (N₀ : ℝ) ≤ n) hpos.le]
      refine Nat.le_floor ?_
      have h2lhs : 2 * ((k.choose 2 + k * (n - k) : ℕ) : ℝ) =
          2 * (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 - (k : ℝ) := by
        push_cast [Nat.cast_sub hk_le]; linarith [two_mul_cast_choose_two k]
      have h2rhs : (2 * β - β ^ 2) * ((n : ℝ) ^ 2 - (n : ℝ)) ≤ 2 * (ρ * (n.choose 2 : ℝ)) := by
        have hc2 := two_mul_cast_choose_two n
        have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
        nlinarith [mul_le_mul_of_nonneg_right hρ_lb (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) by nlinarith)]
      have hid : (2 * β - β ^ 2) * ((n : ℝ) ^ 2 - (n : ℝ)) -
          (2 * (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 - (k : ℝ)) =
          (1 - β) * (2 * f - β) * (n : ℝ) + f ^ 2 - f := by rw [hkR]; ring
      have hmain : (1 - β) * β * (n : ℝ) ≤ (1 - β) * (2 * f - β) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (Nat.cast_nonneg n)
      linarith [show -1 ≤ f ^ 2 - f by nlinarith]

/-- Asymptotic cherry density lower bound from the quasi-star construction $S(n, m)$:
$2 \rho - 1 + (1 - \rho)^{3/2} \le I(S_2, \rho, \alpha, \beta)$ for
$\rho \in [2 \beta - \beta^2, 1 - \alpha^2]$ and $\alpha + \beta \le 1$. -/
theorem two_mul_sub_one_add_rpow_le_asymptoticCherryDensity {ρ α β : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hαβ : α + β ≤ 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ) (hρ_ub : ρ ≤ 1 - α ^ 2) :
    2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2) ≤ asymptoticCherryDensity ρ α β := by
  let m (n : ℕ) := ⌊ρ * (n.choose 2 : ℝ)⌋₊; let m' (n : ℕ) := n.choose 2 - m n
  let a (n : ℕ) := quasiCliqueK (m' n)
  let Z (n : ℕ) : ℝ := (a n : ℝ) * ((a n : ℝ) - 1) ^ 2 + (n : ℝ) * ((n : ℝ) - 1) ^ 2 -
    4 * ((n : ℝ) - 1) * (m' n : ℝ)
  have hm_le : ∀ n : ℕ, m n ≤ n.choose 2 := fun n ↦
    Nat.floor_le_of_le (by nlinarith [hρ.2, Nat.cast_nonneg (α := ℝ) (n.choose 2)])
  have hm'_lim : Filter.Tendsto (fun n : ℕ ↦ 2 * (m' n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 - ρ)) := by
    have hc := (tendsto_sub_one_div_nat (tendsto_const_nhds (x := (1 : ℝ)))).sub
      (tendsto_two_mul_floor_choose_two_div hρ.1)
    refine hc.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (m' n : ℝ) = (n.choose 2 : ℝ) - (m n : ℝ) from Nat.cast_sub (hm_le n)]
    have hc2 := two_mul_cast_choose_two n; field_simp [hn_pos.ne']; linarith
  have ha_lim := tendsto_quasiCliqueK_div hm'_lim
  have h1_lim := tendsto_sub_one_div_nat (tendsto_const_nhds (x := (1 : ℝ)))
  have hZ_lim : Filter.Tendsto (fun n : ℕ ↦ Z n / (n : ℝ) ^ 3)
      Filter.atTop (nhds (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2))) := by
    have hrew := ((ha_lim.mul ((tendsto_sub_one_div_nat ha_lim).pow 2)).add (h1_lim.pow 2)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul h1_lim).mul hm'_lim)
    rw [show Real.sqrt (1 - ρ) * Real.sqrt (1 - ρ) ^ 2 + 1 ^ 2 - 2 * 1 * (1 - ρ) =
        2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2) by
      rw [one_sub_rpow_three_div_two hρ.2, Real.sq_sqrt (by linarith [hρ.2])]; ring] at hrew
    refine hrew.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [Z, a]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']; ring
  refine le_asymptoticCherryDensity_of_zagreb_tendsto hρ.1 hZ_lim ?_
  refine ((frequently_choose_two_add_mul_le_floor hρ hβ hρ_lb).and_eventually
    (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)).mono fun n ⟨hk_cond, hn3⟩ ↦ ?_
  have hl_cond : ⌊α * (n : ℝ)⌋₊.choose 2 ≤ n.choose 2 - m n := by
    have := floor_add_choose_two_le_choose_two hρ.1 hα hρ_ub n; dsimp only [m]; omega
  exact ⟨hn3, zagreb_sub_le_mul_maxCherryDensity hn3
    (quasiStar_mem_constrainedGraphFamily (hm_le n) (floor_add_floor_le_self hα.1 hβ.1 hαβ n)
      hk_cond hl_cond) (le_firstZagrebIndex_quasiStar (by omega))⟩

private lemma tendsto_extremalGraphG2A_div {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 ≤ α) :
    Filter.Tendsto
      (fun n : ℕ ↦ (extremalGraphG2A ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.sqrt (ρ + α ^ 2) - α)) := by
  let m (n : ℕ) := ⌊ρ * (n.choose 2 : ℝ)⌋₊; let l (n : ℕ) := ⌊α * (n : ℝ)⌋₊
  let a (n : ℕ) := extremalGraphG2A (m n) (l n)
  have hrad_lo := (tendsto_two_mul_floor_choose_two_div hρ).add ((tendsto_floor_mul_div hα).pow 2)
  have hrad_hi : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (m n : ℝ) / (n : ℝ) ^ 2 + ((l n : ℝ) / (n : ℝ)) ^ 2 +
        ((1 : ℝ) / (n : ℝ)) ^ 2)
      Filter.atTop (nhds (ρ + α ^ 2)) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      hrad_lo.add (tendsto_one_div_nat.pow 2)
  have hal_lim : Filter.Tendsto (fun n : ℕ ↦ ((a n : ℝ) + (l n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds (Real.sqrt (ρ + α ^ 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_sub_one_div_nat ((Real.continuous_sqrt.tendsto _).comp hrad_lo))
      (tendsto_add_one_div_nat ((Real.continuous_sqrt.tendsto _).comp hrad_hi)) ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩
      have hnot : ¬ a n + 1 ≤ a n := by omega
      rw [le_extremalGraphG2A_iff] at hnot
      have hlt : 2 * (m n : ℝ) + (l n : ℝ) ^ 2 ≤ ((a n : ℝ) + (l n : ℝ) + 1) ^ 2 := by
        have h1 : 2 * (m n : ℝ) ≤ 2 * (((a n + 1) * l n + (a n + 1).choose 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        push_cast at h1; rw [mul_add, two_mul_cast_choose_two] at h1; push_cast at h1
        nlinarith [Nat.cast_nonneg (α := ℝ) (a n)]
      have hsq_div : 2 * (m n : ℝ) / (n : ℝ) ^ 2 + ((l n : ℝ) / (n : ℝ)) ^ 2 ≤
          (((a n : ℝ) + (l n : ℝ)) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) ^ 2 := by
        have h2 := div_le_div_of_nonneg_right hlt (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
        have heq1 : (2 * (m n : ℝ) + (l n : ℝ) ^ 2) / (n : ℝ) ^ 2 =
            2 * (m n : ℝ) / (n : ℝ) ^ 2 + ((l n : ℝ) / (n : ℝ)) ^ 2 := by rw [add_div, div_pow]
        have heq2 : ((a n : ℝ) + (l n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 =
            (((a n : ℝ) + (l n : ℝ)) / (n : ℝ) + (1 : ℝ) / (n : ℝ)) ^ 2 := by
          rw [← add_div, div_pow]
        linarith
      dsimp only [Function.comp_apply]; linarith [(Real.sqrt_le_iff).mpr ⟨by positivity, hsq_div⟩]
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle_m : a n * l n + (a n).choose 2 ≤ m n :=
        extremalGraphG2A_mul_add_choose_two_le (m n) (l n)
      have hsq : ((a n : ℝ) + (l n : ℝ) - 1) ^ 2 ≤ 2 * (m n : ℝ) + (l n : ℝ) ^ 2 + 1 := by
        have h1 : 2 * ((a n * l n + (a n).choose 2 : ℕ) : ℝ) ≤ 2 * (m n : ℝ) := by
          exact_mod_cast (by omega)
        push_cast at h1; rw [mul_add, two_mul_cast_choose_two] at h1
        nlinarith [Nat.cast_nonneg (α := ℝ) (a n), Nat.cast_nonneg (α := ℝ) (l n)]
      have hsq_div : (((a n : ℝ) + (l n : ℝ)) / (n : ℝ) - (1 : ℝ) / (n : ℝ)) ^ 2 ≤
          2 * (m n : ℝ) / (n : ℝ) ^ 2 + ((l n : ℝ) / (n : ℝ)) ^ 2 +
            ((1 : ℝ) / (n : ℝ)) ^ 2 := by
        have h2 := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
        have heq1 : ((a n : ℝ) + (l n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 =
            (((a n : ℝ) + (l n : ℝ)) / (n : ℝ) - (1 : ℝ) / (n : ℝ)) ^ 2 := by
          rw [← sub_div, div_pow]
        have heq2 : (2 * (m n : ℝ) + (l n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 =
            2 * (m n : ℝ) / (n : ℝ) ^ 2 + ((l n : ℝ) / (n : ℝ)) ^ 2 +
              ((1 : ℝ) / (n : ℝ)) ^ 2 := by field_simp [hn_pos.ne']
        linarith
      dsimp only [Function.comp_apply]; linarith [Real.le_sqrt_of_sq_le hsq_div]
  exact (hal_lim.sub (tendsto_floor_mul_div hα)).congr fun n ↦ by dsimp only [a, l]; ring

private lemma eventually_k_mul_l_add_choose_two_le_floor {ρ α β : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ_lt : α + β < 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ⌊β * (n : ℝ)⌋₊ * ⌊α * (n : ℝ)⌋₊ + ⌊β * (n : ℝ)⌋₊.choose 2 ≤ ⌊ρ * (n.choose 2 : ℝ)⌋₊ := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact Filter.Eventually.of_forall fun _ ↦ by simp
  · have hgap : 2 * α * β + β ^ 2 < ρ := by
      nlinarith [mul_pos (show 0 < 2 * β by linarith) (show 0 < 1 - α - β by linarith)]
    set δ := ρ - (2 * α * β + β ^ 2); have hδ : 0 < δ := sub_pos.mpr hgap
    obtain ⟨N, hN⟩ := exists_nat_gt ((ρ + 2) / δ)
    refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
    set k := ⌊β * (n : ℝ)⌋₊; set l := ⌊α * (n : ℝ)⌋₊
    have hkR : (k : ℝ) ≤ β * (n : ℝ) := Nat.floor_le (by positivity)
    have hlR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
    have h2lhs : 2 * ((k * l + k.choose 2 : ℕ) : ℝ) ≤ (2 * α * β + β ^ 2) * (n : ℝ) ^ 2 := by
      push_cast; rw [mul_add, two_mul_cast_choose_two]
      nlinarith [mul_le_mul hkR hlR (Nat.cast_nonneg _) (by positivity),
        pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 2, Nat.cast_nonneg (α := ℝ) k]
    have hfl := Nat.lt_floor_add_one (ρ * (n.choose 2 : ℝ))
    have h2m : ρ * ((n : ℝ) ^ 2 - (n : ℝ)) < 2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) + 2 := by
      have hmul : 2 * (ρ * (n.choose 2 : ℝ)) = ρ * ((n : ℝ) ^ 2 - (n : ℝ)) := by
        rw [show 2 * (ρ * (n.choose 2 : ℝ)) = ρ * (2 * (n.choose 2 : ℝ)) by ring,
          two_mul_cast_choose_two]; ring
      linarith
    have hδn : ρ * (n : ℝ) + 2 < δ * (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
      have h1 : ρ + 2 < (n : ℝ) * δ := ((div_lt_iff₀ hδ).mp hN).trans_le
        (mul_le_mul_of_nonneg_right (mod_cast (by omega : N ≤ n)) hδ.le)
      have h3 : (n : ℝ) * δ * (n : ℝ) = δ * (n : ℝ) ^ 2 := by ring
      linarith [mul_lt_mul_of_pos_right h1 hn_pos]
    have hltR : ((k * l + k.choose 2 : ℕ) : ℝ) < (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) + 1 := by
      dsimp only [δ] at hδn; linarith
    exact Nat.lt_succ_iff.mp (mod_cast hltR)

/-- Asymptotic cherry density lower bound from construction $G_2(n, m, \ell, k)$:
$\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2} \le I(S_2, \rho, \alpha, \beta)$ for
$\rho \in [2 \beta - \beta^2, 1 - \alpha^2]$ and $\alpha + \beta \le 1$. -/
theorem alpha_cube_add_sqrt_le_asymptoticCherryDensity {ρ α β : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hαβ : α + β ≤ 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ) (hρ_ub : ρ ≤ 1 - α ^ 2) :
    α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2) ≤ asymptoticCherryDensity ρ α β := by
  rcases eq_or_lt_of_le hρ_ub with hρ_eq | hρ_lt
  · have hsame : α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2) =
        2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2) := by
      rw [hρ_eq, one_sub_rpow_three_div_two (by nlinarith : 1 - α ^ 2 ≤ 1),
        show 1 - α ^ 2 + α ^ 2 = (1 : ℝ) by ring, show 1 - (1 - α ^ 2) = α ^ 2 by ring,
        Real.sqrt_one, Real.sqrt_sq hα.1]; ring
    rw [hsame]; exact two_mul_sub_one_add_rpow_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub
  · have hαβ_lt : α + β < 1 := by
      by_contra hge; have heq : β = 1 - α := by linarith
      rw [heq] at hρ_lb; nlinarith
    let m (n : ℕ) := ⌊ρ * (n.choose 2 : ℝ)⌋₊; let l (n : ℕ) := ⌊α * (n : ℝ)⌋₊
    let a (n : ℕ) := extremalGraphG2A (m n) (l n)
    let Z (n : ℕ) : ℝ := (a n : ℝ) * ((a n : ℝ) + (l n : ℝ) - 1) ^ 2 + (l n : ℝ) * (a n : ℝ) ^ 2
    have ha_lim := tendsto_extremalGraphG2A_div hρ.1 hα.1
    have hl_lim := tendsto_floor_mul_div hα.1; set s := Real.sqrt (ρ + α ^ 2)
    have hZ_lim : Filter.Tendsto (fun n : ℕ ↦ Z n / (n : ℝ) ^ 3)
        Filter.atTop (nhds (α ^ 3 + (ρ - α ^ 2) * s)) := by
      have hrew := (ha_lim.mul ((tendsto_sub_one_div_nat (ha_lim.add hl_lim)).pow 2)).add
        (hl_lim.mul (ha_lim.pow 2))
      have htarget : (s - α) * (s - α + α) ^ 2 + α * (s - α) ^ 2 = α ^ 3 + (ρ - α ^ 2) * s := by
        have hs2 : s ^ 2 = ρ + α ^ 2 := Real.sq_sqrt (by positivity [hρ.1])
        calc (s - α) * (s - α + α) ^ 2 + α * (s - α) ^ 2
            = s ^ 2 * s - 2 * α ^ 2 * s + α ^ 3 := by ring
          _ = (ρ + α ^ 2) * s - 2 * α ^ 2 * s + α ^ 3 := by rw [hs2]
          _ = α ^ 3 + (ρ - α ^ 2) * s := by ring
      rw [htarget] at hrew
      refine hrew.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [Z, a, l, m]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne']
    have hs_lt1 : s < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity [hρ.1]) (by linarith)
    have hal1_lim : Filter.Tendsto
        (fun n : ℕ ↦ ((a n : ℝ) + (l n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds s) := by
      have h1 := tendsto_add_one_div_nat (ha_lim.add hl_lim)
      rw [show s - α + α = s by ring] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [a, l, m]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne']
    have hev_fit : ∀ᶠ n : ℕ in Filter.atTop, a n + l n + 1 ≤ n := by
      refine (((tendsto_order.mp hal1_lim).2 1 hs_lt1).and
        (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)).mono fun n ⟨hlt, _⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hltR : ((a n + l n + 1 : ℕ) : ℝ) < (n : ℝ) := by
        push_cast; linarith [(div_lt_iff₀ hn_pos).mp hlt]
      exact Nat.le_of_lt (mod_cast hltR)
    have hev_lb := eventually_k_mul_l_add_choose_two_le_floor hα.1 hβ.1 hαβ_lt hρ_lb
    refine le_asymptoticCherryDensity_of_zagreb_tendsto hρ.1 hZ_lim ?_
    refine (((hev_fit.and hev_lb).and
      (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)).mono fun n ⟨⟨hfit, hlb⟩, hn3⟩ ↦ ?_).frequently
    have hn_le : a n + l n ≤ n := by omega
    exact ⟨hn3, zagreb_sub_le_mul_maxCherryDensity hn3
      (extremalGraphG2_mem_constrainedGraphFamily hlb hn_le (fun _ ↦ hfit))
      (le_firstZagrebIndex_extremalGraphG2 hn_le (fun _ ↦ hfit))⟩

/-- Combined two-branch asymptotic cherry density lower bound from $S(n, m)$ and
$G_2(n, m, \ell, k)$ for $\rho \in [2 \beta - \beta^2, 1 - \alpha^2]$ and $\alpha + \beta \le 1$. -/
theorem max_two_le_asymptoticCherryDensity {ρ α β : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hαβ : α + β ≤ 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ) (hρ_ub : ρ ≤ 1 - α ^ 2) :
    max (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2))
      (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) ≤ asymptoticCherryDensity ρ α β :=
  max_le (two_mul_sub_one_add_rpow_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub)
    (alpha_cube_add_sqrt_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub)

/-- Asymptotic cherry density lower bound from construction $G_1(n, m, \ell, k)$:
$\alpha^2 \beta + \beta^2 \alpha + \rho \sqrt{\rho - 2 \alpha \beta} \le
I(S_2, \rho, \alpha, \beta)$ for $\rho \in [2 \beta - \beta^2, (1 - \alpha)^2 + 2 \alpha \beta]$
and $\alpha + \beta \le 1$. -/
theorem g1_bound_le_asymptoticCherryDensity {ρ α β : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hαβ : α + β ≤ 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ)
    (hρ_ub : ρ ≤ (1 - α) ^ 2 + 2 * α * β) :
    α ^ 2 * β + β ^ 2 * α + ρ * Real.sqrt (ρ - 2 * α * β) ≤ asymptoticCherryDensity ρ α β := by
  have hρ_ub_sq : ρ ≤ 1 - α ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * α by linarith [hα.1]) (show 0 ≤ 1 - α - β by linarith)]
  rcases eq_or_lt_of_le hαβ with hαβ_eq | hαβ_lt
  · have hβ_eq : β = 1 - α := by linarith
    have hρ_eq : ρ = 1 - α ^ 2 := by rw [hβ_eq] at hρ_lb hρ_ub; nlinarith
    have hsame : α ^ 2 * β + β ^ 2 * α + ρ * Real.sqrt (ρ - 2 * α * β) =
        2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2) := by
      rw [hβ_eq, hρ_eq, one_sub_rpow_three_div_two (by nlinarith : 1 - α ^ 2 ≤ 1),
        show 1 - α ^ 2 - 2 * α * (1 - α) = (1 - α) ^ 2 by ring,
        show 1 - (1 - α ^ 2) = α ^ 2 by ring,
        Real.sqrt_sq (by linarith [hα.2] : 0 ≤ 1 - α), Real.sqrt_sq hα.1]; ring
    rw [hsame]
    exact two_mul_sub_one_add_rpow_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub_sq
  · let m (n : ℕ) := ⌊ρ * (n.choose 2 : ℝ)⌋₊; let l (n : ℕ) := ⌊α * (n : ℝ)⌋₊
    let k (n : ℕ) := ⌊β * (n : ℝ)⌋₊
    let m₁ (n : ℕ) := min (m n) ((n - l n).choose 2 + k n * l n)
    let m' (n : ℕ) := m₁ n - k n * l n; let a (n : ℕ) := quasiCliqueK (m' n)
    let Z (n : ℕ) : ℝ := (a n : ℝ) * ((a n : ℝ) - 1) ^ 2 +
      2 * (k n : ℝ) * (l n : ℝ) * ((a n : ℝ) - 1) +
      (k n : ℝ) * (l n : ℝ) ^ 2 + (l n : ℝ) * (k n : ℝ) ^ 2
    have hl_lim := tendsto_floor_mul_div hα.1; have hk_lim := tendsto_floor_mul_div hβ.1
    have hnl_lim : Filter.Tendsto
        (fun n : ℕ ↦ 2 * (((n - l n).choose 2 : ℕ) : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds ((1 - α) ^ 2)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hl_lim).mul
        (tendsto_sub_one_div_nat ((tendsto_const_nhds (x := (1 : ℝ))).sub hl_lim))
      rw [show (1 - α) * (1 - α) = (1 - α) ^ 2 by ring] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [l]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hl_le : ⌊α * (n : ℝ)⌋₊ ≤ n :=
        Nat.floor_le_of_le (by nlinarith [hα.2, Nat.cast_nonneg (α := ℝ) n])
      rw [two_mul_cast_choose_two, Nat.cast_sub hl_le]; field_simp [hn_pos.ne']
    have hm₁_lim : Filter.Tendsto (fun n : ℕ ↦ 2 * (m₁ n : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds ρ) := by
      have hcap : Filter.Tendsto
          (fun n : ℕ ↦ 2 * (((n - l n).choose 2 + k n * l n : ℕ) : ℝ) / (n : ℝ) ^ 2)
          Filter.atTop (nhds ((1 - α) ^ 2 + 2 * α * β)) := by
        have h2 := hnl_lim.add (((tendsto_const_nhds (x := (2 : ℝ))).mul hl_lim).mul hk_lim)
        refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        dsimp only [l, k]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        push_cast; field_simp [hn_pos.ne']
      have hmin := (tendsto_two_mul_floor_choose_two_div hρ.1).min hcap
      rw [min_eq_left hρ_ub] at hmin
      refine hmin.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
      dsimp only [m₁, m, l, k]
      rw [Nat.cast_min, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        min_div_div_right (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
    have hev_lb := eventually_k_mul_l_add_choose_two_le_floor hα.1 hβ.1 hαβ_lt hρ_lb
    have hm'_lim : Filter.Tendsto (fun n : ℕ ↦ 2 * (m' n : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (ρ - 2 * α * β)) := by
      have hsub := hm₁_lim.sub (((tendsto_const_nhds (x := (2 : ℝ))).mul hk_lim).mul hl_lim)
      rw [show ρ - 2 * β * α = ρ - 2 * α * β by ring] at hsub
      refine hsub.congr' ((hev_lb.and (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono ?_)
      rintro n ⟨hlb, hn⟩; dsimp only [m', m₁, m, l, k]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hkl_le := le_min
        (show ⌊β * (n : ℝ)⌋₊ * ⌊α * (n : ℝ)⌋₊ ≤ ⌊ρ * (n.choose 2 : ℝ)⌋₊ by omega)
        (Nat.le_add_left _ ((n - ⌊α * (n : ℝ)⌋₊).choose 2))
      rw [Nat.cast_sub hkl_le, Nat.cast_mul]; field_simp [hn_pos.ne']
    have ha_lim := tendsto_quasiCliqueK_div hm'_lim; set s := Real.sqrt (ρ - 2 * α * β)
    have hρ_2αβ : 0 ≤ ρ - 2 * α * β := by
      nlinarith [mul_nonneg hβ.1 (show 0 ≤ 1 - α - β by linarith), sq_nonneg β]
    have hZ_lim : Filter.Tendsto (fun n : ℕ ↦ Z n / (n : ℝ) ^ 3)
        Filter.atTop (nhds (α ^ 2 * β + β ^ 2 * α + ρ * s)) := by
      have hrew := (((ha_lim.mul ((tendsto_sub_one_div_nat ha_lim).pow 2)).add
        ((((tendsto_const_nhds (x := (2 : ℝ))).mul hk_lim).mul hl_lim).mul
          (tendsto_sub_one_div_nat ha_lim))).add
        (hk_lim.mul (hl_lim.pow 2))).add (hl_lim.mul (hk_lim.pow 2))
      have htarget : s * s ^ 2 + 2 * β * α * s + β * α ^ 2 + α * β ^ 2 =
          α ^ 2 * β + β ^ 2 * α + ρ * s := by
        have hs2 : s ^ 2 = ρ - 2 * α * β := Real.sq_sqrt hρ_2αβ
        calc s * s ^ 2 + 2 * β * α * s + β * α ^ 2 + α * β ^ 2
            = (s ^ 2 + 2 * α * β) * s + α ^ 2 * β + β ^ 2 * α := by ring
          _ = α ^ 2 * β + β ^ 2 * α + ρ * s := by rw [hs2]; ring
      rw [htarget] at hrew
      refine hrew.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [Z, a, m', m₁, m, l, k]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp [hn_pos.ne']
    refine le_asymptoticCherryDensity_of_zagreb_tendsto hρ.1 hZ_lim ?_
    refine ((hev_lb.and (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)).mono ?_).frequently
    rintro n ⟨hlb, hn3⟩
    have hkl : k n + l n ≤ n := floor_add_floor_le_self hα.1 hβ.1 hαβ n
    have hm_ub := floor_add_choose_two_le_choose_two hρ.1 hα hρ_ub_sq n
    have hm₁_lb : k n * l n + (k n).choose 2 ≤ m₁ n :=
      le_min hlb (by have := Nat.choose_le_choose 2 (show k n ≤ n - l n by omega); omega)
    have hm₁_ub : m₁ n - k n * l n ≤ (n - l n).choose 2 := by
      have : m₁ n ≤ (n - l n).choose 2 + k n * l n := min_le_right _ _; omega
    have hZ := le_firstZagrebIndex_extremalGraphG1 hkl hm₁_lb hm₁_ub
    have hmax := g1_zagreb_sub_le_mul_maxCherryDensity hn3 hkl hlb hm_ub
    refine ⟨hn3, ?_⟩; dsimp only [Z, a, m', m₁, m, l, k] at hZ hmax ⊢; linarith

/-- Full three-branch asymptotic cherry density lower bound from $S(n, m)$,
$G_1(n, m, \ell, k)$, and $G_2(n, m, \ell, k)$ for
$\rho \in [2 \beta - \beta^2, (1 - \alpha)^2 + 2 \alpha \beta]$ and $\alpha + \beta \le 1$. -/
theorem max_three_le_asymptoticCherryDensity {ρ α β : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (hαβ : α + β ≤ 1) (hρ_lb : 2 * β - β ^ 2 ≤ ρ)
    (hρ_ub : ρ ≤ (1 - α) ^ 2 + 2 * α * β) :
    max (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2))
      (max (α ^ 2 * β + β ^ 2 * α + ρ * Real.sqrt (ρ - 2 * α * β))
        (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2))) ≤
      asymptoticCherryDensity ρ α β := by
  have hρ_ub_sq : ρ ≤ 1 - α ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * α by linarith [hα.1]) (show 0 ≤ 1 - α - β by linarith)]
  exact max_le (two_mul_sub_one_add_rpow_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub_sq)
    (max_le (g1_bound_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub)
      (alpha_cube_add_sqrt_le_asymptoticCherryDensity hρ hα hβ hαβ hρ_lb hρ_ub_sq))

/-! ### 3. Upper-Density Feasibility Bounds and Interior Counterexample -/

private lemma add_choose_two_le_of_mem_constrainedGraphFamily {n m l k : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G ∈ constrainedGraphFamily n m l k) :
    m + l.choose 2 ≤ n.choose 2 := by
  classical
  obtain ⟨hm, I, hI, hcard, _⟩ := mem_constrainedGraphFamily_iff_degree.mp hG
  let K : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v ↦ u ∈ I ∧ v ∈ I
  have hK_deg : ∀ v : Fin n, K.degree v = if v ∈ I then #I - 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ I
    · rw [degree_eq_card_filter_adj K v (fun u ↦ u ≠ v ∧ u ∈ I) fun u ↦ by
        simp only [K, SimpleGraph.fromRel_adj, ne_comm (a := v)]
        exact ⟨fun ⟨hne, _⟩ ↦ ⟨hne, by tauto⟩, fun ⟨hne, hu⟩ ↦ ⟨hne, Or.inl ⟨hv, hu⟩⟩⟩]
      have heq : (Finset.univ.filter fun u : Fin n ↦ u ≠ v ∧ u ∈ I) = I.erase v := by ext u; simp
      rw [heq, Finset.card_erase_of_mem hv]; simp [hv]
    · rw [degree_eq_card_filter_adj K v (fun _ ↦ False) fun u ↦ by simp [K, hv]]; simp [hv]
  have hK_sum := K.sum_degrees_eq_twice_card_edges
  simp_rw [hK_deg, sum_ite_fin (· ∈ I), Finset.filter_univ_mem, smul_eq_mul,
    ← two_mul_choose_two_eq_mul_pred, hcard] at hK_sum
  have hK_le : K ≤ Gᶜ := fun u v huv ↦ by
    simp only [K, SimpleGraph.fromRel_adj] at huv
    rcases huv with ⟨hne, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ <;>
      exact (SimpleGraph.compl_adj G u v).mpr ⟨hne, hI hu hv hne⟩
  have hsub : K.edgeFinset ⊆ Gᶜ.edgeFinset := fun e he ↦
    Gᶜ.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hK_le (K.mem_edgeFinset.mp he))
  have hc := (Finset.card_le_card hsub).trans_eq (card_edgeFinset_compl G)
  rw [show #K.edgeFinset = l.choose 2 by omega, Fintype.card_fin, hm] at hc
  have hm_le : m ≤ n.choose 2 := hm ▸ (by simpa using G.card_edgeFinset_le_card_choose_two)
  omega

/-- For $\alpha \in [0, 1]$ and $\rho > 1 - \alpha^2$, the constrained graph family
$\mathcal{G}(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor,
\lfloor \beta n \rfloor)$ is eventually empty. -/
theorem constrainedGraphFamily_eq_empty_of_gt_one_sub_sq {ρ α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hρ : 1 - α ^ 2 < ρ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      constrainedGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ = ∅ := by
  rcases hα with ⟨hα0, hα1⟩; have hρ_pos : 0 < ρ := by nlinarith
  set δ := ρ + α ^ 2 - 1; have hδ : 0 < δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((ρ + 5) / δ)
  refine Filter.eventually_atTop.mpr ⟨N + 2, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro G hG; have hle := add_choose_two_le_of_mem_constrainedGraphFamily hG
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊; set l := ⌊α * (n : ℝ)⌋₊
  have hm_gt := Nat.lt_floor_add_one (ρ * (n.choose 2 : ℝ))
  have hl_gt := Nat.lt_floor_add_one (α * (n : ℝ))
  have hl_le : (l : ℝ) ≤ n := by
    nlinarith [Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]
  have hlsq : α ^ 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1 ≤ (l : ℝ) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hl_gt.le 2]
  have h2m : ρ * ((n : ℝ) ^ 2 - (n : ℝ)) - 2 < 2 * (m : ℝ) := by
    have hmul : 2 * (ρ * (n.choose 2 : ℝ)) = ρ * ((n : ℝ) ^ 2 - (n : ℝ)) := by
      rw [show 2 * (ρ * (n.choose 2 : ℝ)) = ρ * (2 * (n.choose 2 : ℝ)) by ring,
        two_mul_cast_choose_two]; ring
    linarith
  have h2ml : (ρ + α ^ 2) * (n : ℝ) ^ 2 - (ρ + 3) * (n : ℝ) - 3 <
      2 * ((m + l.choose 2 : ℕ) : ℝ) := by
    push_cast; rw [mul_add, two_mul_cast_choose_two]; linarith
  have hδn : (ρ + 2) * (n : ℝ) + 3 < δ * (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
    have h1 : ρ + 5 < (n : ℝ) * δ := ((div_lt_iff₀ hδ).mp hN).trans_le
      (mul_le_mul_of_nonneg_right (mod_cast (by omega : N ≤ n)) hδ.le)
    have h3 : (n : ℝ) * δ * (n : ℝ) = δ * (n : ℝ) ^ 2 := by ring
    linarith [mul_lt_mul_of_pos_right h1 hn_pos]
  have hnc := two_mul_cast_choose_two n
  have hleR : 2 * ((m + l.choose 2 : ℕ) : ℝ) ≤ 2 * (n.choose 2 : ℝ) := by exact_mod_cast (by omega)
  dsimp only [δ] at hδn; linarith

/-- Nonemptiness of the constrained graph family at the interior parameter triple
$(\rho, \alpha, \beta) = (74/100, 1/2, 1/100)$ for every $n \ge 10$. -/
theorem nonempty_constrainedGraphFamily_counterexample {n : ℕ} (hn : 10 ≤ n) :
    (constrainedGraphFamily n ⌊(74 / 100 : ℝ) * (n.choose 2 : ℝ)⌋₊
      ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ ⌊(1 / 100 : ℝ) * (n : ℝ)⌋₊).Nonempty := by
  set m := ⌊(74 / 100 : ℝ) * (n.choose 2 : ℝ)⌋₊
  set l := ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊; set k := ⌊(1 / 100 : ℝ) * (n : ℝ)⌋₊
  refine ⟨quasiStar n m, quasiStar_mem_constrainedGraphFamily ?_
    (floor_add_floor_le_self (by norm_num) (by norm_num) (by norm_num) n) ?_ ?_⟩
  · exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2)])
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; simp
    · refine Nat.le_floor ?_
      have hk_le : k ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hkR : (k : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      have hnR : (10 : ℝ) ≤ n := mod_cast hn
      have h2lhs : 2 * ((k.choose 2 + k * (n - k) : ℕ) : ℝ) ≤ (2 / 100 : ℝ) * (n : ℝ) ^ 2 := by
        push_cast [Nat.cast_sub hk_le]; rw [mul_add, two_mul_cast_choose_two]
        nlinarith [show (1 : ℝ) ≤ k from mod_cast hkpos]
      nlinarith [two_mul_cast_choose_two n]
  · have h := floor_add_choose_two_le_choose_two (ρ := 74 / 100) (α := 1 / 2)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) n
    dsimp only [l, m]; omega

private lemma asymptoticCherryDensity_le_split_bound {ρ α β : ℝ} (hα : α ∈ Set.Icc 0 1) :
    asymptoticCherryDensity ρ α β ≤ 1 - 2 * α ^ 2 + α ^ 3 := by
  let l (n : ℕ) := ⌊α * (n : ℝ)⌋₊
  let U (n : ℕ) : ℝ :=
    (((l n : ℝ) * ((n : ℝ) - (l n : ℝ)) ^ 2 + ((n : ℝ) - (l n : ℝ)) * ((n : ℝ) - 1) ^ 2) /
      (n : ℝ) ^ 3) / (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) / (n : ℝ) ^ 3)
  have hl_lim := tendsto_floor_mul_div hα.1
  have h1l := (tendsto_const_nhds (x := (1 : ℝ))).sub hl_lim
  have hnum_lim : Filter.Tendsto
      (fun n : ℕ ↦ ((l n : ℝ) * ((n : ℝ) - (l n : ℝ)) ^ 2 +
        ((n : ℝ) - (l n : ℝ)) * ((n : ℝ) - 1) ^ 2) / (n : ℝ) ^ 3)
      Filter.atTop (nhds (1 - 2 * α ^ 2 + α ^ 3)) := by
    have hrew := (hl_lim.mul (h1l.pow 2)).add
      (h1l.mul ((tendsto_sub_one_div_nat (tendsto_const_nhds (x := (1 : ℝ)))).pow 2))
    rw [show α * (1 - α) ^ 2 + (1 - α) * 1 ^ 2 = 1 - 2 * α ^ 2 + α ^ 3 by ring] at hrew
    refine hrew.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only [l]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; field_simp [hn_pos.ne']
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (1 - 2 * α ^ 2 + α ^ 3)) := by
    rw [← div_one (1 - 2 * α ^ 2 + α ^ 3)]
    exact hnum_lim.div tendsto_denom_div_cube one_ne_zero
  refine asymptoticCherryDensity_le_of_tendsto_of_eventually hU_lim
    (Filter.eventually_atTop.mpr ⟨3, fun n hn3 ↦ ?_⟩)
  have hl_le : l n ≤ n := Nat.floor_le_of_le (by nlinarith [hα.2, Nat.cast_nonneg (α := ℝ) n])
  have hnR : (3 : ℝ) ≤ n := mod_cast hn3
  have hpos : (0 : ℝ) < (n : ℝ) * (n - 1) * (n - 2) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hU_eq : U n = ((l n : ℝ) * ((n : ℝ) - (l n : ℝ)) ^ 2 +
      ((n : ℝ) - (l n : ℝ)) * ((n : ℝ) - 1) ^ 2) / ((n : ℝ) * (n - 1) * (n - 2)) := by
    dsimp only [U]; rw [div_div_div_cancel_right₀ (pow_ne_zero 3 (by linarith : (n : ℝ) ≠ 0))]
  have hU_nonneg : 0 ≤ U n := by
    rw [hU_eq]; have : (0 : ℝ) ≤ (n : ℝ) - (l n : ℝ) := sub_nonneg.mpr (mod_cast hl_le); positivity
  refine maxCherryDensity_le_of_forall hU_nonneg fun G hG ↦ ?_
  classical
  obtain ⟨_, I, hI, hcard, _⟩ := mem_constrainedGraphFamily_iff_degree.mp hG
  rw [hU_eq, le_div_iff₀ hpos]
  have hbridge := mul_cherryDensity_eq_firstZagrebIndex_sub G (by simpa using hn3)
  simp only [Fintype.card_fin] at hbridge
  have hZ_ub : G.firstZagrebIndex ≤
      (l n : ℝ) * ((n : ℝ) - (l n : ℝ)) ^ 2 + ((n : ℝ) - (l n : ℝ)) * ((n : ℝ) - 1) ^ 2 := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, ← Finset.sum_add_sum_compl I]
    have hsumI : (∑ v ∈ I, (G.degree v : ℝ) ^ 2) ≤ (l n : ℝ) * ((n : ℝ) - (l n : ℝ)) ^ 2 := by
      have hdegI : ∀ v ∈ I, (G.degree v : ℝ) ^ 2 ≤ ((n : ℝ) - (l n : ℝ)) ^ 2 := fun v hv ↦ by
        have hsub : G.neighborFinset v ⊆ Iᶜ := fun u hu ↦ Finset.mem_compl.mpr fun huI ↦ by
          have hadj := (G.mem_neighborFinset v u).mp hu; exact hI hv huI hadj.ne hadj
        have hd_le : G.degree v ≤ n - l n := by
          rw [← G.card_neighborFinset_eq_degree]; have hc := Finset.card_le_card hsub
          rwa [Finset.card_compl, Fintype.card_fin, hcard] at hc
        have hdR : (G.degree v : ℝ) ≤ (n : ℝ) - (l n : ℝ) := by
          simpa [Nat.cast_sub hl_le] using (Nat.cast_le (α := ℝ)).mpr hd_le
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
      exact (Finset.sum_le_sum hdegI).trans_eq (by simp [l, hcard, nsmul_eq_mul])
    have hsumIc : (∑ v ∈ Iᶜ, (G.degree v : ℝ) ^ 2) ≤
        ((n : ℝ) - (l n : ℝ)) * ((n : ℝ) - 1) ^ 2 := by
      have hdegIc : ∀ v ∈ Iᶜ, (G.degree v : ℝ) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := fun v _ ↦ by
        have hd_lt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hd_lt
        have hdR : (G.degree v : ℝ) ≤ (n : ℝ) - 1 := by
          simpa [Nat.cast_sub (by omega : 1 ≤ n)] using
            (Nat.cast_le (α := ℝ)).mpr (show G.degree v ≤ n - 1 by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
      have hcardIc : (#(Iᶜ) : ℝ) = (n : ℝ) - (l n : ℝ) := by
        rw [Finset.card_compl, Fintype.card_fin, hcard, Nat.cast_sub hl_le]
      exact (Finset.sum_le_sum hdegIc).trans_eq (by simp [hcardIc, nsmul_eq_mul])
    linarith
  linarith [Nat.cast_nonneg (α := ℝ) #G.edgeFinset]

/-- Upper bound $I(S_2, 74/100, 1/2, 1/100) \le 5/8$ at the interior counterexample. -/
theorem asymptoticCherryDensity_counterexample_le :
    asymptoticCherryDensity (74 / 100) (1 / 2) (1 / 100) ≤ 5 / 8 :=
  (asymptoticCherryDensity_le_split_bound (ρ := 74 / 100) (α := 1 / 2) (β := 1 / 100)
    ⟨by norm_num, by norm_num⟩).trans (by norm_num)

/-- Explicit refutation of the unguarded three-branch lower bound at the interior parameter triple
$(\rho, \alpha, \beta) = (74/100, 1/2, 1/100)$. -/
theorem not_unguarded_fact_lower_bound :
    let ρ : ℝ := 74 / 100
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 100
    ρ ∈ Set.Icc 0 1 ∧ α ∈ Set.Icc 0 1 ∧ β ∈ Set.Icc 0 1 ∧
      α + β ≤ 1 ∧ 2 * β - β ^ 2 ≤ ρ ∧ asymptoticCherryDensity ρ α β ≤ 5 / 8 ∧
      5 / 8 < α ^ 2 * β + β ^ 2 * α + ρ * Real.sqrt (ρ - 2 * α * β) ∧
      ¬ (max (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2))
          (max (α ^ 2 * β + β ^ 2 * α + ρ * Real.sqrt (ρ - 2 * α * β))
            (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2))) ≤
          asymptoticCherryDensity ρ α β) := by
  dsimp only
  have hsqrt : (17 / 20 : ℝ) ≤
      Real.sqrt ((74 / 100 : ℝ) - 2 * (1 / 2 : ℝ) * (1 / 100 : ℝ)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hgt : (5 / 8 : ℝ) < (1 / 2 : ℝ) ^ 2 * (1 / 100 : ℝ) + (1 / 100 : ℝ) ^ 2 * (1 / 2 : ℝ) +
      (74 / 100 : ℝ) * Real.sqrt ((74 / 100 : ℝ) - 2 * (1 / 2 : ℝ) * (1 / 100 : ℝ)) := by linarith
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, asymptoticCherryDensity_counterexample_le, hgt, fun hmax ↦ ?_⟩
  linarith [asymptoticCherryDensity_counterexample_le,
    (le_max_left _ _).trans ((le_max_right _ _).trans hmax)]

end Papers.arxiv_2510_19681
