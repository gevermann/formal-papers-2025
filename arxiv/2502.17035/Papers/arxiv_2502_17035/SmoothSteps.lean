module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karine Altisen, Marius Bozga, "Revisited
   Convergence of Dolev et al BFS Spanning Tree Algorithm", arXiv:2502.17035,
   https://arxiv.org/abs/2502.17035. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2502_17035.Bounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Push

/-!
# Smooth and Non-Smooth `d`-Steps

This module formalizes Section 5.2 (`sec:dstep-potential:smooth`, `main.tex:836-1020`) of
Karine Altisen and Marius Bozga, *Revisited Convergence of Dolev et al.'s BFS Spanning Tree
Algorithm* (`arXiv:2502.17035`).

## Main definitions

- `edgeSmooth`: smoothness predicate `|γ.d p - γ.d q| ≤ 1` on unordered edges `Sym2 V`.
- `edgeRank`: edge rank `min (γ.d p) (γ.d q)` on unordered edges `Sym2 V`.
- `IsSmoothStep`: smoothness predicate on a `d`-step `γ →_d γ'`.
- `minActiveNonSmoothRank`: minimal rank `k*` among active non-smooth edges in a non-smooth step.
- `nonSmoothEdges`: the finite set `E_{γ, k}` of non-smooth edges of rank `k` in `γ`.

## Main results

- `smoothStep_not_edgeSmooth_iff`, `smoothStep_edgeRank_eq`, `smoothStep_sumD_lt`: Lemma 5
  (`lemma:dsteps:smooth`, `main.tex:890-899`).
- `nonSmoothStep_le_rank`, `nonSmoothStep_lt_rank`, `nonSmoothStep_exists_rank_eq`: Lemma 6
  (`lemma:dsteps:nonsmooth`, `main.tex:936-950`).
- `nonSmoothEdges_eq_of_smoothStep`, `nonSmoothEdges_eq_of_nonSmoothStep_lt`,
  `nonSmoothEdges_ssubset_of_nonSmoothStep`: Lemma 7 (`lemma:dsteps`, `main.tex:1009-1019`).
-/

public section

namespace Papers.arxiv_2502_17035

section EdgeDefinitions

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- An edge `e = {p, q}` is smooth for distance assignment `d` iff `|d p - d q| ≤ 1`
(`main.tex:839-845`). -/
public def edgeSmooth (d : V → ℕ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun p q ↦ Nat.dist (d p) (d q) ≤ 1, fun p q ↦ by simp only [Nat.dist_comm]⟩

/-- Smoothness of `s(p, q)` unfolds to `Nat.dist (d p) (d q) ≤ 1`. -/
@[simp]
public theorem edgeSmooth_mk (d : V → ℕ) (p q : V) :
    edgeSmooth d s(p, q) ↔ Nat.dist (d p) (d q) ≤ 1 := by
  rfl

/-- Arithmetic characterization of `edgeSmooth d s(p, q)` without subtraction. -/
public theorem edgeSmooth_iff_le (d : V → ℕ) (p q : V) :
    edgeSmooth d s(p, q) ↔ d p ≤ d q + 1 ∧ d q ≤ d p + 1 := by
  simp only [edgeSmooth_mk, Nat.dist]
  omega

/-- The rank of an edge `e = {p, q}` for distance assignment `d` is `min (d p) (d q)`
(`main.tex:857-859`). -/
public def edgeRank (d : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun p q ↦ min (d p) (d q), fun p q ↦ min_comm (d p) (d q)⟩

/-- The rank of `s(p, q)` is `min (d p) (d q)`. -/
@[simp]
public theorem edgeRank_mk (d : V → ℕ) (p q : V) :
    edgeRank d s(p, q) = min (d p) (d q) := by
  rfl

/-- A `d`-step `γ →_d γ'` is smooth iff every node changing its `d`-value is incident only to
smooth edges in `γ` (`main.tex:847-855`). -/
public def IsSmoothStep (G : SimpleGraph V) (r : V) (γ γ' : Config G r) : Prop :=
  ∀ p : V, γ'.d p ≠ γ.d p → ∀ q : V, G.Adj p q → edgeSmooth γ.d s(p, q)

/-- Characterization of `IsSmoothStep`. -/
public theorem isSmoothStep_iff {γ γ' : Config G r} :
    IsSmoothStep G r γ γ' ↔
      ∀ p : V, γ'.d p ≠ γ.d p → ∀ q : V, G.Adj p q → edgeSmooth γ.d s(p, q) :=
  Iff.rfl

/-- The minimal rank `k*` among non-smooth edges having at least one endpoint whose `d`-value
changes during a non-smooth step `γ →_d γ'` (`main.tex:937-940`). -/
public noncomputable def minActiveNonSmoothRank (G : SimpleGraph V) (r : V)
    (γ γ' : Config G r) : ℕ :=
  sInf { k : ℕ | ∃ p q : V, G.Adj p q ∧ ¬ edgeSmooth γ.d s(p, q) ∧
    (γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q) ∧ k = edgeRank γ.d s(p, q) }

/-- In a non-smooth step, `minActiveNonSmoothRank` is attained by some active non-smooth edge. -/
public theorem exists_active_nonSmooth_edge_rank_eq {γ γ' : Config G r}
    (hns : ¬ IsSmoothStep G r γ γ') :
    ∃ p q : V, G.Adj p q ∧ ¬ edgeSmooth γ.d s(p, q) ∧
      (γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q) ∧
      edgeRank γ.d s(p, q) = minActiveNonSmoothRank G r γ γ' := by
  have hne_exists : ∃ p q : V, G.Adj p q ∧ ¬ edgeSmooth γ.d s(p, q) ∧ γ'.d p ≠ γ.d p := by
    unfold IsSmoothStep at hns
    push Not at hns
    obtain ⟨p, hchg, q, hadj, hns_e⟩ := hns
    exact ⟨p, q, hadj, hns_e, hchg⟩
  obtain ⟨p₀, q₀, hadj₀, hns₀, hchg₀⟩ := hne_exists
  set S : Set ℕ := { k : ℕ | ∃ p q : V, G.Adj p q ∧ ¬ edgeSmooth γ.d s(p, q) ∧
    (γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q) ∧ k = edgeRank γ.d s(p, q) }
  have hne : S.Nonempty := ⟨edgeRank γ.d s(p₀, q₀), p₀, q₀, hadj₀, hns₀, Or.inl hchg₀, rfl⟩
  obtain ⟨p, q, hadj, hns_e, hchg, hmin⟩ := Nat.sInf_mem hne
  exact ⟨p, q, hadj, hns_e, hchg, hmin.symm⟩

/-- `minActiveNonSmoothRank` is at most the rank of any active non-smooth edge. -/
public theorem minActiveNonSmoothRank_le {γ γ' : Config G r} {p q : V}
    (hadj : G.Adj p q) (hns : ¬ edgeSmooth γ.d s(p, q))
    (hchg : γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q) :
    minActiveNonSmoothRank G r γ γ' ≤ edgeRank γ.d s(p, q) :=
  Nat.sInf_le ⟨p, q, hadj, hns, hchg, rfl⟩

/-- If `γ ∈ B(γ₀)` and `γ →_d γ'` is non-smooth, then `k*` lies in
`[minD (dbot γ₀), maxD (dtop γ₀)]`. -/
public theorem minActiveNonSmoothRank_mem_Icc [Fintype V] {γ₀ γ γ' : Config G r}
    (hγ : γ ∈ boundSet γ₀) (hns : ¬ IsSmoothStep G r γ γ') :
    minD (dbot γ₀) ≤ minActiveNonSmoothRank G r γ γ' ∧
      minActiveNonSmoothRank G r γ γ' ≤ maxD (dtop γ₀) := by
  obtain ⟨p, q, _, _, _, hrank⟩ := exists_active_nonSmooth_edge_rank_eq hns
  have hp := d_mem_Icc_of_mem_boundSet hγ p
  have hq := d_mem_Icc_of_mem_boundSet hγ q
  rw [← hrank, edgeRank_mk]
  exact ⟨le_min hp.1 hq.1, le_trans (min_le_left _ _) hp.2⟩

/-- The finite set `E_{γ, k}` of non-smooth edges of rank `k` in `γ` (`main.tex:1000-1001`). -/
public noncomputable def nonSmoothEdges (G : SimpleGraph V) [Fintype V] (d : V → ℕ) (k : ℕ) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ¬ edgeSmooth d e ∧ edgeRank d e = k

/-- Membership characterization for `nonSmoothEdges`. -/
public theorem mem_nonSmoothEdges [Fintype V] {d : V → ℕ} {k : ℕ} {e : Sym2 V} :
    e ∈ nonSmoothEdges G d k ↔ e ∈ G.edgeSet ∧ ¬ edgeSmooth d e ∧ edgeRank d e = k := by
  classical
  simp only [nonSmoothEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]

end EdgeDefinitions

section SmoothAndNonSmoothLemmas

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- Key local behavior of any node `p` that changes its `d`-value during a `d`-step while all its
incident edges in `γ` are smooth: every neighbor has `d`-value `γ.d p` or `γ.d p + 1`, and
`γ'.d p ∈ {γ.d p + 1, γ.d p + 2}` (specifically `γ.d p + 1` if any neighbor equals `γ.d p`). -/
private lemma smooth_moving_node_bounds (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') {p : V} (hchg : γ'.d p ≠ γ.d p)
    (hinc : ∀ q : V, G.Adj p q → edgeSmooth γ.d s(p, q)) :
    (∀ q : V, G.Adj p q → γ.d p ≤ γ.d q ∧ γ.d q ≤ γ.d p + 1) ∧
    γ.d p + 1 ≤ γ'.d p ∧ γ'.d p ≤ γ.d p + 2 ∧
    (∀ q : V, G.Adj p q → γ.d q = γ.d p → γ'.d p = γ.d p + 1) := by
  obtain ⟨hp, hd'⟩ := dStep_ne_root_of_d_ne hstep hchg
  have hge_dist : γ.d p ≤ minNeighborDist G γ.d p := by
    rw [le_minNeighborDist_iff hconn hp]
    intro q hadj
    exact ((edgeSmooth_iff_le γ.d p q).mp (hinc q hadj)).1
  have hgt : γ.d p + 1 ≤ γ'.d p := by
    rw [hd']
    omega
  have hnbr : ∀ q : V, G.Adj p q → γ.d p ≤ γ.d q ∧ γ.d q ≤ γ.d p + 1 := by
    intro q hadj
    have hsm := (edgeSmooth_iff_le γ.d p q).mp (hinc q hadj)
    have hle : γ'.d p ≤ γ.d q + 1 := by
      rw [hd']
      exact minNeighborDist_le hadj
    omega
  have hle2 : γ'.d p ≤ γ.d p + 2 := by
    obtain ⟨q₀, hq₀_adj⟩ := exists_adj_of_ne hconn hp
    have hq₀ := hnbr q₀ hq₀_adj
    have hmin : γ'.d p ≤ γ.d q₀ + 1 := by
      rw [hd']
      exact minNeighborDist_le hq₀_adj
    omega
  refine ⟨hnbr, hgt, hle2, ?_⟩
  intro q hadj hq_eq
  have hmin : γ'.d p ≤ γ.d q + 1 := by
    rw [hd']
    exact minNeighborDist_le hadj
  omega

/-- Key lower bound for a moving node `p` in a non-smooth step: if `γ.d p ≥ k*`, then
`γ'.d p ≥ k* + 1`. -/
private lemma nonSmooth_moving_node_ge (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') {p : V} (hchg : γ'.d p ≠ γ.d p)
    (hge : minActiveNonSmoothRank G r γ γ' ≤ γ.d p) :
    minActiveNonSmoothRank G r γ γ' + 1 ≤ γ'.d p := by
  set kStar := minActiveNonSmoothRank G r γ γ'
  obtain ⟨hp, hd'⟩ := dStep_ne_root_of_d_ne hstep hchg
  have hge_k : kStar ≤ γ'.d p := by
    rw [hd', le_minNeighborDist_iff hconn hp]
    intro q hadj
    by_cases hsm : edgeSmooth γ.d s(p, q)
    · have h1 := ((edgeSmooth_iff_le γ.d p q).mp hsm).1
      omega
    · have hrank := minActiveNonSmoothRank_le hadj hsm (Or.inl hchg)
      rw [edgeRank_mk] at hrank
      have hq : kStar ≤ γ.d q := le_trans hrank (min_le_right _ _)
      omega
  by_cases hgt : kStar < γ.d p
  · rw [hd', le_minNeighborDist_iff hconn hp]
    intro q hadj
    by_cases hsm : edgeSmooth γ.d s(p, q)
    · have h1 := ((edgeSmooth_iff_le γ.d p q).mp hsm).1
      omega
    · have hrank := minActiveNonSmoothRank_le hadj hsm (Or.inl hchg)
      rw [edgeRank_mk] at hrank
      have hq : kStar ≤ γ.d q := le_trans hrank (min_le_right _ _)
      omega
  · have heq : γ.d p = kStar := by omega
    omega

/-! ### Lemma 5 (`lemma:dsteps:smooth`, `main.tex:890-899`) -/

/-- **Lemma 5(i)** (`lemma:dsteps:smooth`): in a smooth `d`-step `γ →_d γ'`, an edge `e` is
non-smooth in `γ` iff it is non-smooth in `γ'`. -/
public theorem smoothStep_not_edgeSmooth_iff (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') (hsmooth : IsSmoothStep G r γ γ') {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ edgeSmooth γ.d e ↔ ¬ edgeSmooth γ'.d e := by
  induction e using Sym2.ind with
  | _ p q =>
    have hadj : G.Adj p q := he
    constructor
    · intro hns
      have hp_eq : γ'.d p = γ.d p := by
        by_contra hchg
        exact hns (hsmooth p hchg q hadj)
      have hq_eq : γ'.d q = γ.d q := by
        by_contra hchg
        have hsm := hsmooth q hchg p hadj.symm
        rw [Sym2.eq_swap] at hsm
        exact hns hsm
      simpa only [edgeSmooth_mk, hp_eq, hq_eq] using hns
    · intro hns' hsm
      apply hns'
      by_cases hp_chg : γ'.d p = γ.d p
      · by_cases hq_chg : γ'.d q = γ.d q
        · simpa only [edgeSmooth_mk, hp_chg, hq_chg] using hsm
        · obtain ⟨hnbr, hge1, hle2, heq1⟩ :=
            smooth_moving_node_bounds hconn hstep hq_chg (hsmooth q hq_chg)
          have hp_b := hnbr p hadj.symm
          rw [edgeSmooth_iff_le, hp_chg]
          by_cases hpeq : γ.d p = γ.d q
          · have hq' := heq1 p hadj.symm hpeq
            omega
          · omega
      · by_cases hq_chg : γ'.d q = γ.d q
        · obtain ⟨hnbr, hge1, hle2, heq1⟩ :=
            smooth_moving_node_bounds hconn hstep hp_chg (hsmooth p hp_chg)
          have hq_b := hnbr q hadj
          rw [edgeSmooth_iff_le, hq_chg]
          by_cases hqeq : γ.d q = γ.d p
          · have hp' := heq1 q hadj hqeq
            omega
          · omega
        · obtain ⟨hnbr_p, _, _, heq1_p⟩ :=
            smooth_moving_node_bounds hconn hstep hp_chg (hsmooth p hp_chg)
          obtain ⟨hnbr_q, _, _, heq1_q⟩ :=
            smooth_moving_node_bounds hconn hstep hq_chg (hsmooth q hq_chg)
          have h1 := (hnbr_p q hadj).1
          have h2 := (hnbr_q p hadj.symm).1
          have hpq : γ.d p = γ.d q := by omega
          have hp' := heq1_p q hadj hpq.symm
          have hq' := heq1_q p hadj.symm hpq
          rw [edgeSmooth_iff_le]
          omega

/-- **Lemma 5(ii)** (`lemma:dsteps:smooth`): in a smooth `d`-step `γ →_d γ'`, every non-smooth
edge preserves its rank. -/
public theorem smoothStep_edgeRank_eq {γ γ' : Config G r}
    (hsmooth : IsSmoothStep G r γ γ') {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hns : ¬ edgeSmooth γ.d e) :
    edgeRank γ.d e = edgeRank γ'.d e := by
  induction e using Sym2.ind with
  | _ p q =>
    have hadj : G.Adj p q := he
    have hp_eq : γ'.d p = γ.d p := by
      by_contra hchg
      exact hns (hsmooth p hchg q hadj)
    have hq_eq : γ'.d q = γ.d q := by
      by_contra hchg
      have hsm := hsmooth q hchg p hadj.symm
      rw [Sym2.eq_swap] at hsm
      exact hns hsm
    simp only [edgeRank_mk, hp_eq, hq_eq]

/-- **Lemma 5(iii)** (`lemma:dsteps:smooth`): in a smooth `d`-step `γ →_d γ'`, the sum of
`d`-values strictly increases (`sumD γ < sumD γ'`). -/
public theorem smoothStep_sumD_lt [Fintype V] (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') (hsmooth : IsSmoothStep G r γ γ') :
    sumD γ < sumD γ' := by
  obtain ⟨p₀, hp₀_ne⟩ := dStep_exists_d_ne hstep
  refine sumD_lt_sumD (dLe_iff.mpr fun p ↦ ?_) ⟨p₀, ?_⟩
  · by_cases hchg : γ'.d p = γ.d p
    · exact le_of_eq hchg.symm
    · have hb := smooth_moving_node_bounds hconn hstep hchg (hsmooth p hchg)
      omega
  · have hb := smooth_moving_node_bounds hconn hstep hp₀_ne.symm (hsmooth p₀ hp₀_ne.symm)
    omega

/-! ### Lemma 6 (`lemma:dsteps:nonsmooth`, `main.tex:936-950`) -/

/-- Helper for Lemma 6(i): in an oriented non-smooth edge `(p, q)` in `γ'` with
`γ'.d p ≤ γ'.d q` and `γ'.d p ≤ k*`, neither `p` nor `q` changed its `d`-value. -/
private lemma nonSmoothStep_endpoints_unchanged (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') {p q : V} (hadj : G.Adj p q)
    (hle : γ'.d p ≤ γ'.d q) (hle_k : γ'.d p ≤ minActiveNonSmoothRank G r γ γ')
    (hns' : ¬ edgeSmooth γ'.d s(p, q)) :
    γ'.d p = γ.d p ∧ γ'.d q = γ.d q := by
  set kStar := minActiveNonSmoothRank G r γ γ'
  have hgap : γ'.d p + 2 ≤ γ'.d q := by
    rw [edgeSmooth_iff_le] at hns'
    omega
  have hp_eq : γ'.d p = γ.d p := by
    by_contra hp_chg
    have hp_lt : γ.d p < kStar := by
      by_contra hge
      have h1 := nonSmooth_moving_node_ge hconn hstep hp_chg (by omega)
      omega
    have hp_inc : ∀ u : V, G.Adj p u → edgeSmooth γ.d s(p, u) := by
      intro u hadj_u
      by_contra hns_u
      have hr := minActiveNonSmoothRank_le hadj_u hns_u (Or.inl hp_chg)
      rw [edgeRank_mk] at hr
      have : kStar ≤ γ.d p := le_trans hr (min_le_left _ _)
      omega
    obtain ⟨hnbr_p, hp_ge1, hp_le2, hp_eq1⟩ :=
      smooth_moving_node_bounds hconn hstep hp_chg hp_inc
    have hq_b := hnbr_p q hadj
    by_cases hq_chg : γ'.d q = γ.d q
    · by_cases hqp : γ.d q = γ.d p
      · have hp' := hp_eq1 q hadj hqp
        omega
      · omega
    · obtain ⟨_, hq_d'⟩ := dStep_ne_root_of_d_ne hstep hq_chg
      have hq_le : γ'.d q ≤ γ.d p + 1 := by
        rw [hq_d']
        exact minNeighborDist_le hadj.symm
      omega
  have hq_eq : γ'.d q = γ.d q := by
    by_contra hq_chg
    obtain ⟨_, hq_d'⟩ := dStep_ne_root_of_d_ne hstep hq_chg
    have hq_le : γ'.d q ≤ γ.d p + 1 := by
      rw [hq_d']
      exact minNeighborDist_le hadj.symm
    omega
  exact ⟨hp_eq, hq_eq⟩

/-- **Lemma 6(i)** (`lemma:dsteps:nonsmooth`): in a non-smooth `d`-step `γ →_d γ'`, every edge
that is non-smooth in `γ'` with rank `≤ k*` was already non-smooth with the same rank in `γ`. -/
public theorem nonSmoothStep_le_rank (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hrank : edgeRank γ'.d e ≤ minActiveNonSmoothRank G r γ γ') (hns' : ¬ edgeSmooth γ'.d e) :
    edgeRank γ.d e = edgeRank γ'.d e ∧ ¬ edgeSmooth γ.d e := by
  induction e using Sym2.ind with
  | _ p q =>
    have hadj : G.Adj p q := he
    rw [edgeRank_mk] at hrank ⊢
    rcases le_total (γ'.d p) (γ'.d q) with hle | hle
    · have hle_k : γ'.d p ≤ minActiveNonSmoothRank G r γ γ' := by
        rwa [min_eq_left hle] at hrank
      obtain ⟨hp_eq, hq_eq⟩ :=
        nonSmoothStep_endpoints_unchanged hconn hstep hadj hle hle_k hns'
      exact ⟨by simp only [edgeRank_mk, hp_eq, hq_eq],
        by simpa only [edgeSmooth_mk, hp_eq, hq_eq] using hns'⟩
    · have hle_k : γ'.d q ≤ minActiveNonSmoothRank G r γ γ' := by
        rwa [min_eq_right hle] at hrank
      have hns'_sw : ¬ edgeSmooth γ'.d s(q, p) := by
        rwa [Sym2.eq_swap]
      obtain ⟨hq_eq, hp_eq⟩ :=
        nonSmoothStep_endpoints_unchanged hconn hstep hadj.symm hle hle_k hns'_sw
      exact ⟨by simp only [edgeRank_mk, hp_eq, hq_eq],
        by simpa only [edgeSmooth_mk, hp_eq, hq_eq] using hns'⟩

/-- **Lemma 6(ii)** (`lemma:dsteps:nonsmooth`): in a non-smooth `d`-step `γ →_d γ'`, every edge
that is non-smooth in `γ` with rank `< k*` remains non-smooth with the same rank in `γ'`. -/
public theorem nonSmoothStep_lt_rank {γ γ' : Config G r} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hrank : edgeRank γ.d e < minActiveNonSmoothRank G r γ γ') (hns : ¬ edgeSmooth γ.d e) :
    edgeRank γ'.d e = edgeRank γ.d e ∧ ¬ edgeSmooth γ'.d e := by
  induction e using Sym2.ind with
  | _ p q =>
    have hadj : G.Adj p q := he
    have hno_chg : ¬ (γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q) := by
      intro hchg
      have hle := minActiveNonSmoothRank_le hadj hns hchg
      omega
    have hp_eq : γ'.d p = γ.d p := by_contra fun h ↦ hno_chg (Or.inl h)
    have hq_eq : γ'.d q = γ.d q := by_contra fun h ↦ hno_chg (Or.inr h)
    exact ⟨by simp only [edgeRank_mk, hp_eq, hq_eq],
      by simpa only [edgeSmooth_mk, hp_eq, hq_eq] using hns⟩

/-- Helper for Lemma 6(iii): for an active non-smooth edge `(p, q)` with `γ.d p = k* ≤ γ.d q`,
if it remains non-smooth in `γ'`, its rank strictly increases. -/
private lemma active_min_rank_edge_improves (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') {p q : V} (hadj : G.Adj p q)
    (hns : ¬ edgeSmooth γ.d s(p, q)) (hchg : γ'.d p ≠ γ.d p ∨ γ'.d q ≠ γ.d q)
    (hp_k : γ.d p = minActiveNonSmoothRank G r γ γ') (hle : γ.d p ≤ γ.d q)
    (hns' : ¬ edgeSmooth γ'.d s(p, q)) :
    edgeRank γ.d s(p, q) < edgeRank γ'.d s(p, q) := by
  set kStar := minActiveNonSmoothRank G r γ γ'
  have hgap : kStar + 2 ≤ γ.d q := by
    rw [edgeSmooth_iff_le] at hns
    omega
  have hq'_ge : kStar + 1 ≤ γ'.d q := by
    by_cases hq_chg : γ'.d q = γ.d q
    · omega
    · exact nonSmooth_moving_node_ge hconn hstep hq_chg (by omega)
  have hp'_ge : kStar + 1 ≤ γ'.d p := by
    by_cases hp_chg : γ'.d p = γ.d p
    · have hq_chg : γ'.d q ≠ γ.d q := by
        rcases hchg with h | h
        · exact absurd hp_chg h
        · exact h
      obtain ⟨_, hq_d'⟩ := dStep_ne_root_of_d_ne hstep hq_chg
      have hq'_le : γ'.d q ≤ kStar + 1 := by
        rw [hq_d', ← hp_k]
        exact minNeighborDist_le hadj.symm
      rw [edgeSmooth_iff_le] at hns'
      omega
    · exact nonSmooth_moving_node_ge hconn hstep hp_chg (by omega)
  rw [edgeRank_mk, edgeRank_mk, min_eq_left hle, hp_k]
  exact lt_min (by omega) (by omega)

/-- **Lemma 6(iii)** (`lemma:dsteps:nonsmooth`): in a non-smooth `d`-step `γ →_d γ'`, there exists
an edge `e` that is non-smooth of rank `k*` in `γ` and either becomes smooth in `γ'` or attains
strictly larger rank in `γ'`. -/
public theorem nonSmoothStep_exists_rank_eq (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') (hns_step : ¬ IsSmoothStep G r γ γ') :
    ∃ e ∈ G.edgeSet, edgeRank γ.d e = minActiveNonSmoothRank G r γ γ' ∧ ¬ edgeSmooth γ.d e ∧
      (¬ edgeSmooth γ'.d e → edgeRank γ.d e < edgeRank γ'.d e) := by
  obtain ⟨p, q, hadj, hns, hchg, hrank⟩ := exists_active_nonSmooth_edge_rank_eq hns_step
  refine ⟨s(p, q), hadj, hrank, hns, fun hns' ↦ ?_⟩
  rw [edgeRank_mk] at hrank
  rcases le_total (γ.d p) (γ.d q) with hle | hle
  · have hp_k : γ.d p = minActiveNonSmoothRank G r γ γ' := by
      rwa [min_eq_left hle] at hrank
    exact active_min_rank_edge_improves hconn hstep hadj hns hchg hp_k hle hns'
  · have hq_k : γ.d q = minActiveNonSmoothRank G r γ γ' := by
      rwa [min_eq_right hle] at hrank
    have hns_sw : ¬ edgeSmooth γ.d s(q, p) := by rwa [Sym2.eq_swap]
    have hns'_sw : ¬ edgeSmooth γ'.d s(q, p) := by rwa [Sym2.eq_swap]
    have h := active_min_rank_edge_improves hconn hstep hadj.symm hns_sw hchg.symm hq_k hle hns'_sw
    simpa only [Sym2.eq_swap] using h

/-! ### Lemma 7 (`lemma:dsteps`, `main.tex:1009-1019`) -/

/-- **Lemma 7(i)** (`lemma:dsteps`): in a smooth `d`-step `γ →_d γ'`, `E_{γ, k} = E_{γ', k}`
for every `k : ℕ`. -/
public theorem nonSmoothEdges_eq_of_smoothStep [Fintype V] (hconn : G.Connected)
    {γ γ' : Config G r} (hstep : DStep G r γ γ') (hsmooth : IsSmoothStep G r γ γ') (k : ℕ) :
    nonSmoothEdges G γ.d k = nonSmoothEdges G γ'.d k := by
  ext e
  simp only [mem_nonSmoothEdges]
  constructor
  · rintro ⟨he, hns, hr⟩
    refine ⟨he, (smoothStep_not_edgeSmooth_iff hconn hstep hsmooth he).mp hns, ?_⟩
    rw [← smoothStep_edgeRank_eq hsmooth he hns, hr]
  · rintro ⟨he, hns', hr'⟩
    have hns : ¬ edgeSmooth γ.d e :=
      (smoothStep_not_edgeSmooth_iff hconn hstep hsmooth he).mpr hns'
    refine ⟨he, hns, ?_⟩
    rw [smoothStep_edgeRank_eq hsmooth he hns, hr']

/-- **Lemma 7(ii.a)** (`lemma:dsteps`): in a non-smooth `d`-step `γ →_d γ'`,
`E_{γ, k} = E_{γ', k}` for every `k < k*`. -/
public theorem nonSmoothEdges_eq_of_nonSmoothStep_lt [Fintype V] (hconn : G.Connected)
    {γ γ' : Config G r} (hstep : DStep G r γ γ') {k : ℕ}
    (hk : k < minActiveNonSmoothRank G r γ γ') :
    nonSmoothEdges G γ.d k = nonSmoothEdges G γ'.d k := by
  ext e
  simp only [mem_nonSmoothEdges]
  constructor
  · rintro ⟨he, hns, hr⟩
    have hlt : edgeRank γ.d e < minActiveNonSmoothRank G r γ γ' := hr ▸ hk
    obtain ⟨hr', hns'⟩ := nonSmoothStep_lt_rank he hlt hns
    exact ⟨he, hns', hr'.trans hr⟩
  · rintro ⟨he, hns', hr'⟩
    have hle : edgeRank γ'.d e ≤ minActiveNonSmoothRank G r γ γ' := hr' ▸ le_of_lt hk
    obtain ⟨hr, hns⟩ := nonSmoothStep_le_rank hconn hstep he hle hns'
    exact ⟨he, hns, hr.trans hr'⟩

/-- **Lemma 7(ii.b)** (`lemma:dsteps`): in a non-smooth `d`-step `γ →_d γ'`,
`E_{γ', k*} ⊂ E_{γ, k*}`. -/
public theorem nonSmoothEdges_ssubset_of_nonSmoothStep [Fintype V] (hconn : G.Connected)
    {γ γ' : Config G r} (hstep : DStep G r γ γ') (hns_step : ¬ IsSmoothStep G r γ γ') :
    nonSmoothEdges G γ'.d (minActiveNonSmoothRank G r γ γ') ⊂
      nonSmoothEdges G γ.d (minActiveNonSmoothRank G r γ γ') := by
  set kStar := minActiveNonSmoothRank G r γ γ'
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro e he'
    rw [mem_nonSmoothEdges] at he' ⊢
    obtain ⟨he, hns', hr'⟩ := he'
    obtain ⟨hr, hns⟩ := nonSmoothStep_le_rank hconn hstep he (le_of_eq hr') hns'
    exact ⟨he, hns, hr.trans hr'⟩
  · intro heq
    obtain ⟨e, he, hr, hns, himp⟩ := nonSmoothStep_exists_rank_eq hconn hstep hns_step
    have hmem : e ∈ nonSmoothEdges G γ.d kStar := mem_nonSmoothEdges.mpr ⟨he, hns, hr⟩
    rw [← heq, mem_nonSmoothEdges] at hmem
    have hgt := himp hmem.2.1
    omega

end SmoothAndNonSmoothLemmas

end Papers.arxiv_2502_17035
