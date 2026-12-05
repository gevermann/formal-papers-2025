module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Martin Milanič, Paweł Rzążewski,
   "Induced matching treewidth and tree-independence number, revisited", arXiv:2511.03864 (v1),
   https://arxiv.org/abs/2511.03864v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching

import PaperLib.Combinatorics.SimpleGraph.DegeneracyRatio
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Auxiliary Ramsey-Type Extraction Lemmas via Kővári–Sós–Turán

This module formalizes all results and proofs of Section 3 of
Noga Alon, Martin Milanič, and Paweł Rzążewski, *Induced matching treewidth and
tree-independence number, revisited*, `arXiv:2511.03864v1`:

1. **Kővári–Sós–Turán upper bound and threshold corollary**: every `n`-vertex graph with no
   subgraph copy of $K_{t,t}$ (`1 ≤ t`) has at most `((t - 1)^(1/t) / 2) * n^(2 - 1/t) + t*n/2`
   edges (`kovari_sos_turan`), and at most `n^(2 - 1/t)` edges whenever `n ≥ kstThreshold t`
   with `kstThreshold t = 4 * t ^ 2` (`card_edgeFinset_le_rpow_of_ge_kstThreshold`,
   `exists_kst_threshold`).
2. **Turán independent-set bound**: every `n`-vertex graph `Q` with at most `σ * n` edges (`1 ≤ σ`)
   contains an independent set of size at least `n / (2 * σ + 1) ≥ n / (3 * σ)`
   (`turan_indepNum_bound`, `exists_indepSet_of_edgeFinset_le`).
3. **Bipartite subgraph vs. induced $K_{t,t}$-freeness**: in any bipartite graph, excluding
   $K_{t,t}$ (`1 ≤ t`) as an induced subgraph excludes $K_{t,t}$ as a subgraph
   (`free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree`).
4. **Polynomial induced-matching extraction**: from any matching of size at least
   `extractMatchingBound s t = max (kstThreshold t) ((12 * (s + 1)) ^ t)` in a bipartite graph,
   either $K_{t,t}$ embeds as an induced subgraph or there is a sub-matching of size `s + 1` that
   is an induced matching (`extract_induced_matching_of_bipartite`,
   `exists_extract_induced_matching`).
5. **Polynomial simultaneous independent-set extraction**: given `m` independent sets in an
   induced-$K_{t,t}$-free graph, each of size at least
   `extractIndepBound s t m = max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t))`,
   there exists a single independent set meeting each of the `m` sets in at least `s` vertices
   (`extract_independent_set_finset`, `extract_independent_set`,
   `exists_extract_independent_set`).

## Main declarations

- `Papers.arxiv_2511_03864.kovari_sos_turan`
- `Papers.arxiv_2511_03864.kstThreshold`,
  `Papers.arxiv_2511_03864.card_edgeFinset_le_rpow_of_ge_kstThreshold`,
  `Papers.arxiv_2511_03864.exists_kst_threshold`
- `Papers.arxiv_2511_03864.turan_indepNum_bound`,
  `Papers.arxiv_2511_03864.exists_indepSet_of_edgeFinset_le`
- `Papers.arxiv_2511_03864.free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree`
- `Papers.arxiv_2511_03864.extractMatchingBound`,
  `Papers.arxiv_2511_03864.exists_const_extractMatchingBound_le`,
  `Papers.arxiv_2511_03864.extract_induced_matching_of_bipartite`,
  `Papers.arxiv_2511_03864.exists_extract_induced_matching`
- `Papers.arxiv_2511_03864.extractIndepBound`,
  `Papers.arxiv_2511_03864.exists_const_extractIndepBound_le`,
  `Papers.arxiv_2511_03864.extract_independent_set_finset`,
  `Papers.arxiv_2511_03864.extract_independent_set`,
  `Papers.arxiv_2511_03864.exists_extract_independent_set`

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2511.03864v1`,
Section `\label{sec:auxiliary-lemmas}`):
- `\label{thm:kst}`: `kovari_sos_turan`.
- `\label{cor:kst}`: `kstThreshold`, `card_edgeFinset_le_rpow_of_ge_kstThreshold`,
  `exists_kst_threshold`.
- `\label{lem:extractis}`: `turan_indepNum_bound`, `exists_indepSet_of_edgeFinset_le`.
- `\label{lem:extract-induced-matching}`: `extractMatchingBound`,
  `exists_const_extractMatchingBound_le`, `extract_induced_matching_of_bipartite`,
  `exists_extract_induced_matching`, supported by
  `free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree`.
- `\label{lem:extract-independent-set}`: `extractIndepBound`,
  `exists_const_extractIndepBound_le`, `extract_independent_set_finset`,
  `extract_independent_set`, `exists_extract_independent_set`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03864

open Finset SimpleGraph

/-! ### 1. Kővári–Sós–Turán Bound and Threshold Corollary -/

private lemma mul_rpow_one_sub_inv_eq {x : ℝ} (hx : 0 < x) (t : ℕ) :
    x * x ^ (1 - (1 : ℝ) / (t : ℝ)) = x ^ (2 - (1 : ℝ) / (t : ℝ)) := by
  conv_lhs => arg 1; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  congr 1
  ring

private lemma rpow_pow_inv_natCast {a : ℝ} (ha : 0 ≤ a) {t : ℕ} (ht : 1 ≤ t) :
    (a ^ t) ^ ((1 : ℝ) / (t : ℝ)) = a := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [← Real.rpow_natCast a t, ← Real.rpow_mul ha, mul_one_div_cancel ht_pos.ne', Real.rpow_one]

private lemma two_pow_mul_le_three_pow : ∀ t : ℕ, 2 ^ t * t ≤ 3 ^ t
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have ih := two_pow_mul_le_three_pow (k + 2)
    have hlin : 2 * (k + 3) ≤ 3 * (k + 2) := by omega
    calc
      2 ^ (k + 3) * (k + 3) = 2 ^ (k + 2) * (2 * (k + 3)) := by ring
      _ ≤ 2 ^ (k + 2) * (3 * (k + 2)) := Nat.mul_le_mul_left _ hlin
      _ = 3 * (2 ^ (k + 2) * (k + 2)) := by ring
      _ ≤ 3 * 3 ^ (k + 2) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (k + 3) := by ring

private lemma sub_one_rpow_inv_le_three_halves {t : ℕ} (ht : 1 ≤ t) :
    ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) ≤ 3 / 2 := by
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  have hpow_nat : ((2 ^ t * t : ℕ) : ℝ) ≤ ((3 ^ t : ℕ) : ℝ) :=
    Nat.cast_le.mpr (two_pow_mul_le_three_pow t)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hpow_nat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hbase : (t : ℝ) - 1 ≤ (3 / 2 : ℝ) ^ t := by
    rw [div_pow, le_div_iff₀' h2pos]
    linarith
  calc
    ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ))
      ≤ ((3 / 2 : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
        Real.rpow_le_rpow ht_sub hbase (by positivity)
    _ = 3 / 2 := rpow_pow_inv_natCast (by positivity) ht

private lemma two_mul_rpow_two_sub_inv_lt {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (2 * (n : ℝ)) ^ (2 - (1 : ℝ) / (t : ℝ)) < 4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hexp_lt : 2 - (1 : ℝ) / (t : ℝ) < 2 := by
    have hinv_pos : (0 : ℝ) < 1 / (t : ℝ) := by positivity
    linarith
  have h2_lt : (2 : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) < 4 := by
    calc
      (2 : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) < (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
      _ = 4 := by norm_num
  have hn_rpow_pos : 0 < (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  rw [Real.mul_rpow (by positivity) hn_pos.le]
  exact mul_lt_mul_of_pos_right h2_lt hn_rpow_pos

/-- **Kővári–Sós–Turán upper bound**: for `1 ≤ t`, every finite simple graph `G` with no subgraph
copy of `completeBipartiteGraph (Fin t) (Fin t)` satisfies
`#G.edgeFinset ≤ ((t - 1) ^ (1 / t) / 2) * |V| ^ (2 - 1 / t) + t * |V| / 2`. -/
theorem kovari_sos_turan {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) / 2 *
        (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) +
        (t : ℝ) * (Fintype.card V : ℝ) / 2 := by
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith
  set n : ℕ := Fintype.card V
  by_cases hn : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hedge0 : #G.edgeFinset = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [hedge0, Nat.cast_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    have hex : #G.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin t) (Fin t)) :=
      card_edgeFinset_le_extremalNumber hfree
    have hzar_nat :
        2 * #G.edgeFinset ≤ zarankiewicz n n t t :=
      (Nat.mul_le_mul_left 2 hex).trans
        (two_mul_extremalNumber_le_zarankiewicz_symm (Fintype.card_fin t) (Fintype.card_fin t))
    have hzar_cast : 2 * (#G.edgeFinset : ℝ) ≤ (zarankiewicz n n t t : ℝ) := by
      exact_mod_cast hzar_nat
    have hzar_le := zarankiewicz_le n n t t ht ht
    have hmul :
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) *
            (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) =
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
      rw [mul_assoc, mul_rpow_one_sub_inv_eq hn_pos t]
    have hlin : ((t : ℝ) - 1) * (n : ℝ) ≤ (t : ℝ) * (n : ℝ) := by nlinarith
    linarith

/-- Explicit polynomial vertex-count threshold `4 * t ^ 2` above which a $K_{t,t}$-subgraph-free
graph on `n` vertices has at most `n ^ (2 - 1 / t)` edges. -/
def kstThreshold (t : ℕ) : ℕ := 4 * t ^ 2

lemma kstThreshold_def : kstThreshold = fun t ↦ 4 * t ^ 2 := by rfl

@[simp, grind =]
lemma kstThreshold_apply (t : ℕ) : kstThreshold t = 4 * t ^ 2 := by rfl

/-- For `1 ≤ t`, the Kővári–Sós–Turán vertex threshold `kstThreshold t` is positive. -/
lemma kstThreshold_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ kstThreshold t := by
  rw [kstThreshold_apply]
  nlinarith

/-- `kstThreshold` is monotone on `ℕ`. -/
lemma kstThreshold_mono : Monotone kstThreshold := fun _ _ h ↦ by
  rw [kstThreshold_apply, kstThreshold_apply]
  gcongr

private lemma card_edgeFinset_eq_zero_of_free_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : (completeBipartiteGraph (Fin 1) (Fin 1)).Free G) :
    #G.edgeFinset = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hne : u ≠ v := G.ne_of_adj huv
    let f : Fin 1 ⊕ Fin 1 → V
      | Sum.inl _ => u
      | Sum.inr _ => v
    have hhom : ∀ {x y : Fin 1 ⊕ Fin 1},
        (completeBipartiteGraph (Fin 1) (Fin 1)).Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      cases x with
      | inl _ =>
        cases y with
        | inl _ => simp [completeBipartiteGraph_adj] at hxy
        | inr _ => exact huv
      | inr _ =>
        cases y with
        | inl _ => exact huv.symm
        | inr _ => simp [completeBipartiteGraph_adj] at hxy
    have hinj : Function.Injective f := by
      intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
        | inr j => exact absurd hxy hne
      | inr i =>
        cases y with
        | inl j => exact absurd hxy.symm hne
        | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)
    exact hfree ⟨⟨⟨f, hhom⟩, hinj⟩⟩

/-- Every `n`-vertex graph with `kstThreshold t ≤ n` (`1 ≤ t`) and no subgraph copy of
`completeBipartiteGraph (Fin t) (Fin t)` has at most `n ^ (2 - 1 / t)` edges. -/
theorem card_edgeFinset_le_rpow_of_ge_kstThreshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hn : kstThreshold t ≤ Fintype.card V)
    (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [card_edgeFinset_eq_zero_of_free_one G hfree, Nat.cast_zero]
    positivity
  · set n : ℕ := Fintype.card V
    have ht2' : 2 ≤ t := ht2
    have hn16 : 16 ≤ n := by
      rw [kstThreshold_apply] at hn
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hkst := kovari_sos_turan G ht hfree
    have hcoeff : ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) / 2 ≤ 3 / 4 := by
      linarith [sub_one_rpow_inv_le_three_halves ht]
    have hterm1 :
        ((t : ℝ) - 1) ^ ((1 : ℝ) / (t : ℝ)) / 2 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) ≤
          (3 / 4 : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hexp_half : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (t : ℝ) := by
      have ht_ge : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht2'
      have hdiv : (1 : ℝ) / (t : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by positivity) ht_ge
      linarith
    have h2t_sq : (2 * (t : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have hcast : ((4 * t ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast at hcast
      linarith
    have h2t_le_half : 2 * (t : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        2 * (t : ℝ) = ((2 * (t : ℝ)) ^ (2 : ℕ)) ^ ((1 : ℝ) / (2 : ℕ)) := by
          symm
          exact rpow_pow_inv_natCast (by positivity) (by decide)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) :=
          Real.rpow_le_rpow (by positivity) h2t_sq (by positivity)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have h2t_le : 2 * (t : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) :=
      h2t_le_half.trans (Real.rpow_le_rpow_of_exponent_le hn_one hexp_half)
    have hterm2 :
        (t : ℝ) * (n : ℝ) / 2 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
      calc
        (t : ℝ) * (n : ℝ) / 2 = (n : ℝ) * ((1 / 4 : ℝ) * (2 * (t : ℝ))) := by ring
        _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) := by gcongr
        _ = (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) := by ring
        _ = (1 / 4 : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
          rw [mul_rpow_one_sub_inv_eq hn_pos t]
    linarith

/-- For every `1 ≤ t`, there exists a threshold `n_t` such that every `n`-vertex graph with
`n_t ≤ n` and no subgraph copy of `completeBipartiteGraph (Fin t) (Fin t)` has at most
`n ^ (2 - 1 / t)` edges. -/
theorem exists_kst_threshold {t : ℕ} (ht : 1 ≤ t) :
    ∃ n_t : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n_t ≤ Fintype.card V → (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) :=
  ⟨kstThreshold t, fun G _ hn hfree ↦
    card_edgeFinset_le_rpow_of_ge_kstThreshold G ht hn hfree⟩

/-! ### 2. Turán Independent-Set Bound -/

/-- **Turán independent-set lower bound**: if `1 ≤ σ` and a finite simple graph `Q` on `n`
vertices has at most `σ * n` edges, then `n / (3 * σ) ≤ n / (2 * σ + 1) ≤ Q.indepNum`. -/
theorem turan_indepNum_bound {V : Type*} [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    {σ : ℝ} (hσ : 1 ≤ σ) (hedge : (#Q.edgeFinset : ℝ) ≤ σ * (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) / (3 * σ) ≤ (Fintype.card V : ℝ) / (2 * σ + 1) ∧
      (Fintype.card V : ℝ) / (2 * σ + 1) ≤ (Q.indepNum : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hden1 : 0 < 2 * σ + 1 := by linarith
  have hleft : n / (3 * σ) ≤ n / (2 * σ + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden1 (by linarith)
  refine ⟨hleft, ?_⟩
  by_cases hn0 : Fintype.card V = 0
  · simp [n, hn0]
  · have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let f : V → ℝ := fun v ↦ Real.sqrt ((Q.degree v : ℝ) + 1)
    let g : V → ℝ := fun v ↦ 1 / Real.sqrt ((Q.degree v : ℝ) + 1)
    have hfg : ∑ v : V, f v * g v = n := by
      have hterm : ∀ v : V, f v * g v = 1 := fun v ↦ by
        have hpos : 0 < Real.sqrt ((Q.degree v : ℝ) + 1) :=
          Real.sqrt_pos.mpr (by positivity)
        dsimp only [f, g]
        exact mul_one_div_cancel hpos.ne'
      simp [hterm, n]
    have hf2 : ∑ v : V, f v ^ 2 = ∑ v : V, ((Q.degree v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (by positivity)
    have hg2 : ∑ v : V, g v ^ 2 = ∑ v : V, (1 : ℝ) / ((Q.degree v : ℝ) + 1) :=
      Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [g]
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) f g
    rw [hfg, hf2, hg2] at hcs
    have hhand_nat := Q.sum_degrees_eq_twice_card_edges
    have hhand : ∑ v : V, (Q.degree v : ℝ) = 2 * (#Q.edgeFinset : ℝ) := by
      exact_mod_cast hhand_nat
    have hsum_deg : ∑ v : V, ((Q.degree v : ℝ) + 1) ≤ (2 * σ + 1) * n := by
      have hsplit : ∑ v : V, ((Q.degree v : ℝ) + 1) = (∑ v : V, (Q.degree v : ℝ)) + n := by
        simp [Finset.sum_add_distrib, n]
      linarith
    have hcw : ∑ v : V, (1 : ℝ) / ((Q.degree v : ℝ) + 1) ≤ (Q.indepNum : ℝ) :=
      Q.sum_inv_degree_add_one_le_indepNum
    have hsum_inv_nonneg : 0 ≤ ∑ v : V, (1 : ℝ) / ((Q.degree v : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hprod : n ^ 2 ≤ ((2 * σ + 1) * n) * (Q.indepNum : ℝ) :=
      hcs.trans (mul_le_mul hsum_deg hcw hsum_inv_nonneg (by positivity))
    rw [div_le_iff₀ hden1]
    nlinarith

/-- Explicit independent-set witness version of `turan_indepNum_bound`: every finite simple graph
`Q` with at most `σ * |V|` edges (`1 ≤ σ`) contains a finite independent set `I` of cardinality
at least `|V| / (2 * σ + 1)` and at least `|V| / (3 * σ)`. -/
theorem exists_indepSet_of_edgeFinset_le {V : Type*} [Fintype V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] {σ : ℝ} (hσ : 1 ≤ σ)
    (hedge : (#Q.edgeFinset : ℝ) ≤ σ * (Fintype.card V : ℝ)) :
    ∃ I : Finset V, Q.IsIndepSet (I : Set V) ∧
      (Fintype.card V : ℝ) / (2 * σ + 1) ≤ (#I : ℝ) ∧
      (Fintype.card V : ℝ) / (3 * σ) ≤ (#I : ℝ) := by
  obtain ⟨I, hI⟩ := Q.exists_isNIndepSet_indepNum
  obtain ⟨h3, h2⟩ := turan_indepNum_bound Q hσ hedge
  refine ⟨I, hI.isIndepSet, ?_, ?_⟩
  · rwa [hI.card_eq]
  · rw [hI.card_eq]
    exact h3.trans h2

/-! ### 3. Bipartite Subgraph vs. Induced Biclique Freeness -/

private lemma fin_two_eq_of_ne_of_ne {a b d : Fin 2} (ha : a ≠ d) (hb : b ≠ d) : a = b := by
  have ha' : a.val ≠ d.val := fun h ↦ ha (Fin.ext h)
  have hb' : b.val ≠ d.val := fun h ↦ hb (Fin.ext h)
  exact Fin.ext (by omega)

/-- In any bipartite graph `G`, excluding `completeBipartiteGraph (Fin t) (Fin t)` (`1 ≤ t`) as an
induced subgraph excludes it as a subgraph as well. -/
theorem free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree {V : Type*}
    {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) (hbip : G.IsBipartite)
    (hind : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) :
    (completeBipartiteGraph (Fin t) (Fin t)).Free G := by
  rintro ⟨f⟩
  obtain ⟨c⟩ := hbip
  let i₀ : Fin t := ⟨0, ht⟩
  have hcol_inr_ne : ∀ j : Fin t, c (f (Sum.inl i₀)) ≠ c (f (Sum.inr j)) := fun j ↦
    c.valid (f.toHom.map_adj (by simp [completeBipartiteGraph_adj]))
  have hcol_inl_ne : ∀ i : Fin t, c (f (Sum.inl i)) ≠ c (f (Sum.inr i₀)) := fun i ↦
    c.valid (f.toHom.map_adj (by simp [completeBipartiteGraph_adj]))
  have hinl_eq : ∀ i : Fin t, c (f (Sum.inl i)) = c (f (Sum.inl i₀)) := fun i ↦
    fin_two_eq_of_ne_of_ne (hcol_inl_ne i) (hcol_inl_ne i₀)
  have hinr_eq : ∀ j : Fin t, c (f (Sum.inr j)) = c (f (Sum.inr i₀)) := fun j ↦
    fin_two_eq_of_ne_of_ne (hcol_inr_ne j).symm (hcol_inr_ne i₀).symm
  let emb : completeBipartiteGraph (Fin t) (Fin t) ↪g G :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := by
        intro x y
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩
        cases x with
        | inl i =>
          cases y with
          | inl i' =>
            exfalso
            exact c.valid hadj ((hinl_eq i).trans (hinl_eq i').symm)
          | inr j => simp [completeBipartiteGraph_adj]
        | inr j =>
          cases y with
          | inl i => simp [completeBipartiteGraph_adj]
          | inr j' =>
            exfalso
            exact c.valid hadj ((hinr_eq j).trans (hinr_eq j').symm) }
  exact hind ⟨emb⟩

private lemma isBipartite_induce {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (U : Set V) : (G.induce U).IsBipartite := by
  obtain ⟨c⟩ := hbip
  exact ⟨c.comp (Embedding.induce U).toHom⟩

private lemma isBipartite_induce_of_subset_union {V : Type*} {G : SimpleGraph V}
    {S A B : Set V} (hsub : S ⊆ A ∪ B) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce S).IsBipartite := by
  classical
  refine ⟨Coloring.mk (fun x ↦ if x.1 ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro x y hadj
  have hxy_adj : G.Adj x.1 y.1 := hadj
  have hxy_ne : x.1 ≠ y.1 := G.ne_of_adj hxy_adj
  by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
  · exact absurd hxy_adj (hA hxA hyA hxy_ne)
  · simp [hxA, hyA]
  · simp [hxA, hyA]
  · have hxB : x.1 ∈ B := (hsub x.2).resolve_left hxA
    have hyB : y.1 ∈ B := (hsub y.2).resolve_left hyA
    exact absurd hxy_adj (hB hxB hyB hxy_ne)

/-! ### 4. Polynomial Extraction of an Induced Matching -/

/-- Explicit polynomial matching-size bound `max (kstThreshold t) ((12 * (s + 1)) ^ t)` above
which every bipartite graph with no induced $K_{t,t}$ contains an induced matching of size
`s + 1`. -/
def extractMatchingBound (s t : ℕ) : ℕ :=
  max (kstThreshold t) ((12 * (s + 1)) ^ t)

lemma extractMatchingBound_def :
    extractMatchingBound = fun s t ↦ max (kstThreshold t) ((12 * (s + 1)) ^ t) := by rfl

@[simp, grind =]
lemma extractMatchingBound_apply (s t : ℕ) :
    extractMatchingBound s t = max (kstThreshold t) ((12 * (s + 1)) ^ t) := by rfl

/-- `extractMatchingBound s t` is always at least `1`. -/
lemma extractMatchingBound_pos (s t : ℕ) : 1 ≤ extractMatchingBound s t := by
  rw [extractMatchingBound_apply]
  exact le_trans (Nat.one_le_pow t _ (by omega)) (le_max_right _ _)

/-- `extractMatchingBound s t` is monotone in its first argument `s`. -/
lemma extractMatchingBound_mono_left {t : ℕ} :
    Monotone (fun s ↦ extractMatchingBound s t) := fun _ _ hs ↦ by
  dsimp only
  rw [extractMatchingBound_apply, extractMatchingBound_apply]
  exact max_le_max le_rfl (Nat.pow_le_pow_left (by omega) t)

/-- `extractMatchingBound s t` is monotone in both arguments `(s, t)`. -/
lemma extractMatchingBound_mono {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    extractMatchingBound s₁ t₁ ≤ extractMatchingBound s₂ t₂ := by
  rw [extractMatchingBound_apply, extractMatchingBound_apply]
  refine max_le_max (kstThreshold_mono ht) ?_
  calc
    (12 * (s₁ + 1)) ^ t₁ ≤ (12 * (s₂ + 1)) ^ t₁ := Nat.pow_le_pow_left (by omega) t₁
    _ ≤ (12 * (s₂ + 1)) ^ t₂ := Nat.pow_le_pow_right (by omega) ht

/-- For every fixed `t`, `extractMatchingBound s t` is bounded by `C * s ^ t` for all `1 ≤ s`. -/
theorem exists_const_extractMatchingBound_le (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, 1 ≤ s → extractMatchingBound s t ≤ C * s ^ t := by
  refine ⟨kstThreshold t + 24 ^ t, ?_, fun s hs ↦ ?_⟩
  · have h24 : 1 ≤ 24 ^ t := Nat.one_le_pow t 24 (by decide)
    omega
  · rw [extractMatchingBound_apply]
    have hs_pow : 1 ≤ s ^ t := Nat.one_le_pow t s hs
    have h24 : 1 ≤ 24 ^ t := Nat.one_le_pow t 24 (by decide)
    have h1 : kstThreshold t ≤ (kstThreshold t + 24 ^ t) * s ^ t := by
      calc
        kstThreshold t = kstThreshold t * 1 := (Nat.mul_one _).symm
        _ ≤ (kstThreshold t + 24 ^ t) * s ^ t := Nat.mul_le_mul (by omega) hs_pow
    have h2 : (12 * (s + 1)) ^ t ≤ (kstThreshold t + 24 ^ t) * s ^ t := by
      calc
        (12 * (s + 1)) ^ t ≤ (24 * s) ^ t := Nat.pow_le_pow_left (by omega) t
        _ = 24 ^ t * s ^ t := Nat.mul_pow 24 s t
        _ ≤ (kstThreshold t + 24 ^ t) * s ^ t := Nat.mul_le_mul_right _ (by omega)
    exact max_le h1 h2

private lemma card_biUnion_toFinset_of_isMatchingSet {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    #(M.biUnion Sym2.toFinset) = 2 * #M := by
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [← Finset.disjoint_coe]
    have hcoe : ∀ e : Sym2 V, (e.toFinset : Set V) = (e : Set V) := fun e ↦ by
      ext v
      simp [Sym2.mem_toFinset]
    rw [hcoe, hcoe]
    exact hM.2 he₁ he₂ hne
  rw [Finset.card_biUnion hdisj]
  have hcard2 : ∀ e ∈ M, #e.toFinset = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 he))
  rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Polynomial induced-matching extraction in bipartite graphs**: for `1 ≤ t`, if a bipartite
graph `G` contains a matching `M` of size at least `extractMatchingBound s t`, then either `G`
contains `completeBipartiteGraph (Fin t) (Fin t)` as an induced subgraph, or `M` contains a
subset `M' ⊆ M` of cardinality `s + 1` that is an induced matching in `G`. -/
theorem extract_induced_matching_of_bipartite {V : Type*} {G : SimpleGraph V} {s t : ℕ}
    (ht : 1 ≤ t) (hbip : G.IsBipartite) {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hcard : extractMatchingBound s t ≤ #M) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
      ∃ M' ⊆ M, #M' = s + 1 ∧ G.IsInducedMatching (M' : Set (Sym2 V)) := by
  by_cases hind : completeBipartiteGraph (Fin t) (Fin t) ⊴ G
  · exact Or.inl hind
  · right
    classical
    have hfree_ind : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) := hind
    set n : ℕ := #M
    have hkst_le_n : kstThreshold t ≤ n :=
      (le_max_left _ _).trans (by rwa [extractMatchingBound_apply] at hcard)
    have hpow_le_n : (12 * (s + 1)) ^ t ≤ n :=
      (le_max_right _ _).trans (by rwa [extractMatchingBound_apply] at hcard)
    have hn1 : 1 ≤ n := (kstThreshold_pos ht).trans hkst_le_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let U : Finset V := M.biUnion Sym2.toFinset
    have hU_card : #U = 2 * n := card_biUnion_toFinset_of_isMatchingSet hM
    let G_U : SimpleGraph ↥U := G.induce (U : Set V)
    have hGU_card : Fintype.card ↥U = 2 * n := (Fintype.card_coe U).trans hU_card
    have hGU_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G_U :=
      free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree ht
        (isBipartite_induce hbip (U : Set V)) (hfree_ind.induce (U : Set V))
    have hGU_kst : kstThreshold t ≤ Fintype.card ↥U := by omega
    have hGU_edges : (#G_U.edgeFinset : ℝ) < 4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
      have h1 := card_edgeFinset_le_rpow_of_ge_kstThreshold G_U ht hGU_kst hGU_free
      rw [hGU_card, Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1.trans_lt (two_mul_rpow_two_sub_inv_lt hn1 ht)
    let Q : SimpleGraph ↥M :=
      { Adj := fun x y ↦ x ≠ y ∧ ∃ u ∈ x.1, ∃ v ∈ y.1, G.Adj u v
        symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    have huniq : ∀ {x y : ↥M} {w : V}, w ∈ x.1 → w ∈ y.1 → x = y := by
      intro x y w hwx hwy
      by_contra hne
      have hdisj := hM.2 x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
      exact Set.disjoint_left.mp hdisj hwx hwy
    have hQ_witness : ∀ E : Q.edgeFinset,
        ∃ p : ↥U × ↥U, G_U.Adj p.1 p.2 ∧
          ∃ x y : ↥M, E.1 = s(x, y) ∧ x ≠ y ∧ p.1.1 ∈ x.1 ∧ p.2.1 ∈ y.1 := by
      intro ⟨e, he⟩
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hne, u, hu, v, hv, hadj⟩ := he
        have huU : u ∈ U := Finset.mem_biUnion.mpr ⟨x.1, x.2, Sym2.mem_toFinset.mpr hu⟩
        have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨y.1, y.2, Sym2.mem_toFinset.mpr hv⟩
        exact ⟨(⟨u, huU⟩, ⟨v, hvU⟩), hadj, x, y, rfl, hne, hu, hv⟩
    let φ : Q.edgeFinset → G_U.edgeFinset := fun E ↦
      ⟨s((hQ_witness E).choose.1, (hQ_witness E).choose.2),
        G_U.mem_edgeFinset.mpr (hQ_witness E).choose_spec.1⟩
    have hφ_inj : Function.Injective φ := by
      intro E₁ E₂ hEq
      have hsym : s((hQ_witness E₁).choose.1, (hQ_witness E₁).choose.2) =
          s((hQ_witness E₂).choose.1, (hQ_witness E₂).choose.2) :=
        Subtype.ext_iff.mp hEq
      obtain ⟨_, x₁, y₁, hE₁, _, hu₁, hv₁⟩ := (hQ_witness E₁).choose_spec
      obtain ⟨_, x₂, y₂, hE₂, _, hu₂, hv₂⟩ := (hQ_witness E₂).choose_spec
      rcases Sym2.eq_iff.mp hsym with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · have hx : x₁ = x₂ := huniq hu₁ (hp1 ▸ hu₂)
        have hy : y₁ = y₂ := huniq hv₁ (hp2 ▸ hv₂)
        exact Subtype.ext (by rw [hE₁, hE₂, hx, hy])
      · have hx : x₁ = y₂ := huniq hu₁ (hp1 ▸ hv₂)
        have hy : y₁ = x₂ := huniq hv₁ (hp2 ▸ hu₂)
        exact Subtype.ext (by rw [hE₁, hE₂, hx, hy, Sym2.eq_swap])
    have hQ_le_GU : #Q.edgeFinset ≤ #G_U.edgeFinset := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective φ hφ_inj
    set σ : ℝ := 4 * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))
    have hσ1 : 1 ≤ σ := by
      have hexp0 : 0 ≤ 1 - (1 : ℝ) / (t : ℝ) := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
        have : (1 : ℝ) / (t : ℝ) ≤ 1 := div_le_one_of_le₀ ht1 (by positivity)
        linarith
      have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hn1) hexp0
      dsimp only [σ]
      linarith
    have hQ_card : Fintype.card ↥M = n := Fintype.card_coe M
    have hQ_edges : (#Q.edgeFinset : ℝ) ≤ σ * (Fintype.card ↥M : ℝ) := by
      have hcast : (#Q.edgeFinset : ℝ) ≤ (#G_U.edgeFinset : ℝ) := Nat.cast_le.mpr hQ_le_GU
      have hσn : σ * (Fintype.card ↥M : ℝ) = 4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
        rw [hQ_card]
        dsimp only [σ]
        calc
          4 * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) * (n : ℝ)
            = 4 * ((n : ℝ) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ))) := by ring
          _ = 4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
            rw [mul_rpow_one_sub_inv_eq hn_pos t]
      rw [hσn]
      exact hcast.trans hGU_edges.le
    obtain ⟨I, hI_indep, _, hI_bound⟩ := exists_indepSet_of_edgeFinset_le Q hσ1 hQ_edges
    rw [hQ_card] at hI_bound
    have hs1_le_I : s + 1 ≤ #I := by
      have hn_split :
          (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        have hexp : (1 : ℝ) / (t : ℝ) + (1 - (1 : ℝ) / (t : ℝ)) = 1 := by ring
        rw [hexp, Real.rpow_one]
      have hdiv_eq : (n : ℝ) / (3 * σ) = (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) / 12 := by
        have hr_pos : 0 < (n : ℝ) ^ (1 - (1 : ℝ) / (t : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        dsimp only [σ]
        conv_lhs => arg 1; rw [hn_split]
        field_simp [hr_pos.ne']
        ring
      have h12s_le : 12 * ((s : ℝ) + 1) ≤ (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) := by
        have hcast : ((12 * ((s : ℝ) + 1)) ^ t) ≤ (n : ℝ) := by
          exact_mod_cast hpow_le_n
        calc
          12 * ((s : ℝ) + 1) = ((12 * ((s : ℝ) + 1)) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
            (rpow_pow_inv_natCast (by positivity) ht).symm
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hcast (by positivity)
      have hcast_le : ((s + 1 : ℕ) : ℝ) ≤ (#I : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact Nat.cast_le.mp hcast_le
    obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hs1_le_I
    let M' : Finset (Sym2 V) := I'.map ⟨Subtype.val, Subtype.coe_injective⟩
    refine ⟨M', ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
      exact x.2
    · rw [Finset.card_map, hI'_card]
    · rw [isInducedMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
        exact hM.1 x.2
      · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
        have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg Subtype.val h)
        have hdisj := hM.2 x₁.2 x₂.2 hne
        refine ⟨fun huv ↦ Set.disjoint_left.mp hdisj hu (huv ▸ hv), fun hadj ↦ ?_⟩
        exact hI_indep (hI'_sub hx₁) (hI'_sub hx₂) hx_ne ⟨hx_ne, u, hu, v, hv, hadj⟩

/-- Existential formulation of the bipartite induced-matching extraction lemma with explicit
$\mathcal{O}_t(s^t)$ growth in `s` for every fixed `1 ≤ t`. -/
theorem exists_extract_induced_matching :
    ∃ M_bound : ℕ → ℕ → ℕ,
      (∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, ∀ s : ℕ, 1 ≤ s → M_bound s t ≤ C * s ^ t) ∧
      ∀ {V : Type*} {G : SimpleGraph V} {s t : ℕ}, 1 ≤ t → G.IsBipartite →
        ∀ (M : Finset (Sym2 V)), G.IsMatchingSet (M : Set (Sym2 V)) → M_bound s t ≤ #M →
          completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
            ∃ M' ⊆ M, #M' = s + 1 ∧ G.IsInducedMatching (M' : Set (Sym2 V)) := by
  refine ⟨extractMatchingBound, fun t _ ↦ ?_, fun ht hbip _ hM hcard ↦
    extract_induced_matching_of_bipartite ht hbip hM hcard⟩
  obtain ⟨C, _, hC⟩ := exists_const_extractMatchingBound_le t
  exact ⟨C, hC⟩

/-! ### 5. Polynomial Simultaneous Extraction of Independent Sets -/

/-- Explicit polynomial independent-set threshold
`max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t))` for simultaneous extraction of
`s` vertices from each of `m` independent sets in an induced-$K_{t,t}$-free graph. -/
def extractIndepBound (s t m : ℕ) : ℕ :=
  max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t))

lemma extractIndepBound_def :
    extractIndepBound =
      fun s t m ↦ max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t)) := by rfl

@[simp, grind =]
lemma extractIndepBound_apply (s t m : ℕ) :
    extractIndepBound s t m =
      max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t)) := by rfl

/-- For `1 ≤ t`, `extractIndepBound s t m` is positive. -/
lemma extractIndepBound_pos {s t m : ℕ} (ht : 1 ≤ t) : 1 ≤ extractIndepBound s t m := by
  rw [extractIndepBound_apply]
  exact (kstThreshold_pos ht).trans (le_max_left _ _)

/-- `extractIndepBound s t m` is monotone in its first argument `s`. -/
lemma extractIndepBound_mono_left {t m : ℕ} :
    Monotone (fun s ↦ extractIndepBound s t m) := fun s₁ s₂ hs ↦ by
  dsimp only
  rw [extractIndepBound_apply, extractIndepBound_apply]
  refine max_le_max le_rfl (max_le_max (by omega) ?_)
  have hmul : 8 * s₁ * m * (m - 1) ≤ 8 * s₂ * m * (m - 1) := by gcongr
  exact Nat.pow_le_pow_left hmul t

/-- `extractIndepBound s t m` is monotone in its third argument `m`. -/
lemma extractIndepBound_mono_right {s t : ℕ} :
    Monotone (fun m ↦ extractIndepBound s t m) := fun m₁ m₂ hm ↦ by
  dsimp only
  rw [extractIndepBound_apply, extractIndepBound_apply]
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  have hmul : 8 * s * m₁ * (m₁ - 1) ≤ 8 * s * m₂ * (m₂ - 1) := by gcongr
  exact Nat.pow_le_pow_left hmul t

/-- `extractIndepBound s t m` is monotone in all three arguments `(s, t, m)`. -/
lemma extractIndepBound_mono {s₁ s₂ t₁ t₂ m₁ m₂ : ℕ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (hm : m₁ ≤ m₂) :
    extractIndepBound s₁ t₁ m₁ ≤ extractIndepBound s₂ t₂ m₂ := by
  have hsm : extractIndepBound s₁ t₁ m₁ ≤ extractIndepBound s₂ t₁ m₂ :=
    (extractIndepBound_mono_left hs).trans (extractIndepBound_mono_right hm)
  refine hsm.trans ?_
  rw [extractIndepBound_apply, extractIndepBound_apply]
  rcases eq_or_ne t₁ 0 with rfl | ht₁_ne
  · rcases eq_or_ne t₂ 0 with rfl | ht₂_ne
    · exact le_rfl
    · have hk0 : kstThreshold 0 = 0 := by simp
      have hk_pos : 1 ≤ kstThreshold t₂ := kstThreshold_pos (Nat.pos_of_ne_zero ht₂_ne)
      rw [hk0, pow_zero]
      exact max_le (Nat.zero_le _)
        (max_le ((le_max_left _ _).trans (le_max_right _ _))
          (hk_pos.trans (le_max_left _ _)))
  · refine max_le_max (kstThreshold_mono ht) (max_le_max le_rfl ?_)
    set b : ℕ := 8 * s₂ * m₂ * (m₂ - 1)
    rcases eq_or_ne b 0 with hb0 | hb_pos
    · rw [hb0, Nat.zero_pow (Nat.pos_of_ne_zero ht₁_ne),
        Nat.zero_pow (lt_of_lt_of_le (Nat.pos_of_ne_zero ht₁_ne) ht)]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb_pos) ht

/-- For every fixed `1 ≤ t`, `extractIndepBound s t m` is bounded by `C * (s * m ^ 2) ^ t` for all
positive integers `s` and `m`. -/
theorem exists_const_extractIndepBound_le {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s m : ℕ, 1 ≤ s → 1 ≤ m → extractIndepBound s t m ≤ C * (s * m ^ 2) ^ t := by
  have h8 : 1 ≤ 8 ^ t := Nat.one_le_pow t 8 (by decide)
  refine ⟨kstThreshold t + 2 + 8 ^ t, by omega, fun s m hs hm ↦ ?_⟩
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  set P : ℕ := s * m ^ 2
  have hP1 : 1 ≤ P := Nat.mul_pos hs hm2
  have hPt1 : 1 ≤ P ^ t := Nat.one_le_pow t P hP1
  have hs_le_Pt : s ≤ P ^ t := by
    calc
      s ≤ P := Nat.le_mul_of_pos_right s hm2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ t := Nat.pow_le_pow_right hP1 ht
  rw [extractIndepBound_apply]
  refine max_le ?_ (max_le ?_ ?_)
  · calc
      kstThreshold t = kstThreshold t * 1 := (Nat.mul_one _).symm
      _ ≤ (kstThreshold t + 2 + 8 ^ t) * P ^ t := Nat.mul_le_mul (by omega) hPt1
  · calc
      2 * s ≤ 2 * P ^ t := Nat.mul_le_mul_left 2 hs_le_Pt
      _ ≤ (kstThreshold t + 2 + 8 ^ t) * P ^ t := Nat.mul_le_mul_right _ (by omega)
  · have hbase : 8 * s * m * (m - 1) ≤ 8 * P := by
      have hm_le : m - 1 ≤ m := Nat.sub_le m 1
      calc
        8 * s * m * (m - 1) ≤ 8 * s * m * m := Nat.mul_le_mul_left _ hm_le
        _ = 8 * (s * m ^ 2) := by ring
    calc
      (8 * s * m * (m - 1)) ^ t ≤ (8 * P) ^ t := Nat.pow_le_pow_left hbase t
      _ = 8 ^ t * P ^ t := Nat.mul_pow 8 P t
      _ ≤ (kstThreshold t + 2 + 8 ^ t) * P ^ t := Nat.mul_le_mul_right _ (by omega)

private noncomputable def inducedEdges {V : Type*} (G : SimpleGraph V)
    (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact (G.induce (S : Set V)).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.coe_injective⟩

private lemma mem_inducedEdges_iff {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
  classical
  simp only [inducedEdges, Finset.mem_map, mem_edgeFinset, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      refine ⟨he₀, fun v hv ↦ ?_⟩
      simp only [Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · rintro ⟨he, hS⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := hS u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hS v (Sym2.mem_mk_right u v)
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩

private lemma card_inducedEdges_eq {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    #(inducedEdges G S) = #(G.induce (S : Set V)).edgeFinset := by
  classical
  rw [inducedEdges, Finset.card_map]
  congr 1
  ext e
  simp [mem_edgeFinset]

private lemma card_filter_powersetCard_mem {V : Type*} [DecidableEq V] {S : Finset V} {a : V}
    (ha : a ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    #((S.powersetCard k).filter (a ∈ ·)) = (#S - 1).choose (k - 1) := by
  have hsub : ({a} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr ha
  have h1 : #({a} : Finset V) ≤ k := by simpa using hk
  have hfilt : (S.powersetCard k).filter (a ∈ ·) = (S.powersetCard k).filter ({a} ⊆ ·) := by
    ext X
    simp [Finset.singleton_subset_iff]
  rw [hfilt, Finset.card_filter_powersetCard_subset ({a} : Finset V) S k hsub h1,
    Finset.card_singleton]

private lemma mul_card_filter_pi_pair {V : Type*} [DecidableEq V] {m n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (I' : Fin m → Finset V) (hI'_card : ∀ i, #(I' i) = n) {i j : Fin m}
    (hij : i ≠ j) {a b : V} (ha : a ∈ I' i) (hb : b ∈ I' j) :
    n ^ 2 *
        #(Finset.univ.filter fun ω : (∀ r : Fin m, ↥((I' r).powersetCard k)) ↦
          a ∈ (ω i).1 ∧ b ∈ (ω j).1) =
      k ^ 2 * Fintype.card (∀ r : Fin m, ↥((I' r).powersetCard k)) := by
  let B : Fin m → Finset (Finset V) := fun r ↦ (I' r).powersetCard k
  let Bf : Fin m → Finset (Finset V) := fun r ↦
    if r = i then (B r).filter (a ∈ ·)
    else if r = j then (B r).filter (b ∈ ·)
    else B r
  let Ω := ∀ r : Fin m, ↥(B r)
  have hbij : #(Finset.univ.filter fun ω : Ω ↦ a ∈ (ω i).1 ∧ b ∈ (ω j).1) =
      ∏ r : Fin m, #(Bf r) := by
    rw [← Fintype.card_coe]
    have hequiv :
        { ω : Ω // ω ∈ Finset.univ.filter fun ω : Ω ↦ a ∈ (ω i).1 ∧ b ∈ (ω j).1 } ≃
          ∀ r : Fin m, ↥(Bf r) :=
      { toFun := fun ⟨ω, hω⟩ r ↦
          ⟨(ω r).1, by
            have hab := (Finset.mem_filter.mp hω).2
            dsimp only [Bf]
            split_ifs with hri hrj
            · subst hri
              exact Finset.mem_filter.mpr ⟨(ω r).2, hab.1⟩
            · subst hrj
              exact Finset.mem_filter.mpr ⟨(ω r).2, hab.2⟩
            · exact (ω r).2⟩
        invFun := fun φ ↦
          ⟨fun r ↦ ⟨(φ r).1, by
              have hφ := (φ r).2
              dsimp only [Bf] at hφ
              split_ifs at hφ
              · exact (Finset.mem_filter.mp hφ).1
              · exact (Finset.mem_filter.mp hφ).1
              · exact hφ⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hi : (φ i).1 ∈ (B i).filter (a ∈ ·) := by simpa [Bf] using (φ i).2
              have hj : (φ j).1 ∈ (B j).filter (b ∈ ·) := by simpa [Bf, hij.symm] using (φ j).2
              exact ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_pi]
    exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe (Bf r)
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hbinom : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hk1] at h
    linarith
  have hBf_i_eq : Bf i = (B i).filter (a ∈ ·) := by simp [Bf]
  have hBf_j_eq : Bf j = (B j).filter (b ∈ ·) := by simp [Bf, hij.symm]
  have hBf_i : n * #(Bf i) = k * #(B i) := by
    rw [hBf_i_eq]
    dsimp only [B]
    rw [card_filter_powersetCard_mem ha hk1, Finset.card_powersetCard, hI'_card i, hbinom]
  have hBf_j : n * #(Bf j) = k * #(B j) := by
    rw [hBf_j_eq]
    dsimp only [B]
    rw [card_filter_powersetCard_mem hb hk1, Finset.card_powersetCard, hI'_card j, hbinom]
  have hBf_other : ∀ r : Fin m, r ≠ i → r ≠ j → #(Bf r) = #(B r) := fun r hri hrj ↦ by
    simp [Bf, hri, hrj]
  have hcard_Ω : Fintype.card Ω = ∏ r : Fin m, #(B r) := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun r _ ↦ Fintype.card_coe (B r)
  rw [hbij, hcard_Ω]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit_Bf :
      ∏ r : Fin m, #(Bf r) =
        #(Bf i) * (#(Bf j) * ∏ r ∈ (Finset.univ.erase i).erase j, #(Bf r)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
  have hsplit_B :
      ∏ r : Fin m, #(B r) =
        #(B i) * (#(B j) * ∏ r ∈ (Finset.univ.erase i).erase j, #(B r)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
  have hprod_rest :
      ∏ r ∈ (Finset.univ.erase i).erase j, #(Bf r) =
        ∏ r ∈ (Finset.univ.erase i).erase j, #(B r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact hBf_other r hri hrj
  rw [hsplit_Bf, hsplit_B, hprod_rest]
  calc
    n ^ 2 * (#(Bf i) * (#(Bf j) * ∏ r ∈ (Finset.univ.erase i).erase j, #(B r)))
      = (n * #(Bf i)) * (n * #(Bf j)) * ∏ r ∈ (Finset.univ.erase i).erase j, #(B r) := by ring
    _ = (k * #(B i)) * (k * #(B j)) * ∏ r ∈ (Finset.univ.erase i).erase j, #(B r) := by
      rw [hBf_i, hBf_j]
    _ = k ^ 2 * (#(B i) * (#(B j) * ∏ r ∈ (Finset.univ.erase i).erase j, #(B r))) := by ring

private lemma two_mul_card_strictPairs (m : ℕ) :
    2 * #((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2) = m * (m - 1) := by
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let P_gt : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 < p.1
  let Q_ne : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let D : Finset (Fin m × Fin m) :=
    Finset.univ.map ⟨fun i : Fin m ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hswap : P.map ⟨Prod.swap, Prod.swap_injective⟩ = P_gt := by
    ext ⟨a, b⟩
    simp [P, P_gt]
  have hdisj_P : Disjoint P P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hunion_P : P ∪ P_gt = Q_ne := by
    ext ⟨a, b⟩
    simp only [P, P_gt, Q_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  have h2P : 2 * #P = #Q_ne := by
    have hcard_gt : #P_gt = #P := by rw [← hswap, Finset.card_map]
    have hu := Finset.card_union_of_disjoint hdisj_P
    rw [hunion_P, hcard_gt] at hu
    omega
  have hdisj_D : Disjoint Q_ne D := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hq hd
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hd
    cases hi
    exact (Finset.mem_filter.mp hq).2 rfl
  have hunion_D : Q_ne ∪ D = Finset.univ := by
    ext ⟨a, b⟩
    simp only [Q_ne, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    by_cases hab : a = b
    · subst hab
      exact iff_of_true (Or.inr ⟨a, rfl⟩) trivial
    · exact iff_of_true (Or.inl hab) trivial
  have hcard_D : #D = m := by simp [D]
  have hcard_univ : #(Finset.univ : Finset (Fin m × Fin m)) = m * m := by simp
  have huD := Finset.card_union_of_disjoint hdisj_D
  rw [hunion_D, hcard_D, hcard_univ] at huD
  rw [h2P]
  rcases m with _ | k
  · omega
  · have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub]
    nlinarith

private lemma exists_indep_subset_of_sum_edges_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s m : ℕ} (I I' : Fin m → Finset V) (hI'_sub : ∀ i, I' i ⊆ I i)
    (hI'_indep : ∀ i, G.IsIndepSet (I' i : Set V))
    (ω : ∀ i : Fin m, ↥((I' i).powersetCard (2 * s)))
    (hω : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2),
      #(inducedEdges G ((ω p.1).1 ∪ (ω p.2).1)) ≤ s) :
    ∃ J : Finset V, J ⊆ Finset.univ.biUnion I ∧ G.IsIndepSet (J : Set V) ∧
      ∀ i : Fin m, s ≤ #(J ∩ I i) := by
  let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let U : Finset V := Finset.univ.biUnion fun i ↦ (ω i).1
  have hU_edges_sub :
      inducedEdges G U ⊆ P.biUnion fun p ↦ inducedEdges G ((ω p.1).1 ∪ (ω p.2).1) := by
    intro e he
    rw [mem_inducedEdges_iff] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he.1
      have huU : u ∈ U := he.2 u (Sym2.mem_mk_left u v)
      have hvU : v ∈ U := he.2 v (Sym2.mem_mk_right u v)
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huU
      obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvU
      have hij_ne : i ≠ j := by
        intro hij
        subst hij
        have hui' : u ∈ I' i := (Finset.mem_powersetCard.mp (ω i).2).1 hui
        have hvj' : v ∈ I' i := (Finset.mem_powersetCard.mp (ω i).2).1 hvj
        exact hI'_indep i hui' hvj' (G.ne_of_adj hadj) hadj
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · refine Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
        rw [mem_inducedEdges_iff]
        refine ⟨he.1, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Finset.mem_union_left _ hui
        · exact Finset.mem_union_right _ hvj
      · refine Finset.mem_biUnion.mpr
          ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, ?_⟩
        rw [mem_inducedEdges_iff]
        refine ⟨he.1, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact Finset.mem_union_right _ hui
        · exact Finset.mem_union_left _ hvj
  have hU_edges_le : #(inducedEdges G U) ≤ s :=
    ((Finset.card_le_card hU_edges_sub).trans Finset.card_biUnion_le).trans hω
  let D : Finset V := (inducedEdges G U).image fun e ↦ e.out.1
  have hD_card : #D ≤ s := Finset.card_image_le.trans hU_edges_le
  let J : Finset V := U \ D
  refine ⟨J, ?_, ?_, fun i ↦ ?_⟩
  · refine Finset.sdiff_subset.trans fun v hv ↦ ?_
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, hI'_sub i ((Finset.mem_powersetCard.mp (ω i).2).1 hvi)⟩
  · intro u hu v hv _ hadj
    obtain ⟨huU, huD⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)
    obtain ⟨hvU, hvD⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
    have he_mem : s(u, v) ∈ inducedEdges G U := by
      rw [mem_inducedEdges_iff]
      refine ⟨hadj, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact huU
      · exact hvU
    have hout_D : (s(u, v) : Sym2 V).out.1 ∈ D := Finset.mem_image_of_mem _ he_mem
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem (s(u, v) : Sym2 V)) with hout_eq | hout_eq
    · exact huD (hout_eq ▸ hout_D)
    · exact hvD (hout_eq ▸ hout_D)
  · have hsub_inter : (ω i).1 \ D ⊆ J ∩ I i := by
      intro v hv
      obtain ⟨hvi, hvD⟩ := Finset.mem_sdiff.mp hv
      have hvU : v ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
      have hvIi : v ∈ I i := hI'_sub i ((Finset.mem_powersetCard.mp (ω i).2).1 hvi)
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hvD⟩, hvIi⟩
    have hωi_card : #(ω i).1 = 2 * s := (Finset.mem_powersetCard.mp (ω i).2).2
    have hsdiff : s ≤ #((ω i).1 \ D) := by
      have hle := Finset.le_card_sdiff D (ω i).1
      omega
    exact hsdiff.trans (Finset.card_le_card hsub_inter)

private lemma sum_pair_inducedEdges_omega_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s m n : ℕ} (hs1 : 1 ≤ s) (h2s_le_n : 2 * s ≤ n)
    (I' : Fin m → Finset V) (hI'_card : ∀ i, #(I' i) = n)
    (hI'_indep : ∀ i, G.IsIndepSet (I' i : Set V)) {i j : Fin m} (hij : i ≠ j) :
    n ^ 2 *
        (∑ ω : (∀ r : Fin m, ↥((I' r).powersetCard (2 * s))),
          #(inducedEdges G ((ω i).1 ∪ (ω j).1))) =
      4 * s ^ 2 * Fintype.card (∀ r : Fin m, ↥((I' r).powersetCard (2 * s))) *
        #(inducedEdges G (I' i ∪ I' j)) := by
  let Ω := ∀ r : Fin m, ↥((I' r).powersetCard (2 * s))
  set E_ij : Finset (Sym2 V) := inducedEdges G (I' i ∪ I' j)
  have hsub_E : ∀ ω : Ω, inducedEdges G ((ω i).1 ∪ (ω j).1) ⊆ E_ij := by
    intro ω e he
    rw [mem_inducedEdges_iff] at he ⊢
    refine ⟨he.1, fun w hw ↦ ?_⟩
    rcases Finset.mem_union.mp (he.2 w hw) with hwi | hwj
    · exact Finset.mem_union_left _ ((Finset.mem_powersetCard.mp (ω i).2).1 hwi)
    · exact Finset.mem_union_right _ ((Finset.mem_powersetCard.mp (ω j).2).1 hwj)
  have hsum_swap :
      ∑ ω : Ω, #(inducedEdges G ((ω i).1 ∪ (ω j).1)) =
        ∑ e ∈ E_ij,
          #(Finset.univ.filter fun ω : Ω ↦ e ∈ inducedEdges G ((ω i).1 ∪ (ω j).1)) := by
    calc
      ∑ ω : Ω, #(inducedEdges G ((ω i).1 ∪ (ω j).1))
        = ∑ ω : Ω, ∑ e ∈ E_ij,
            if e ∈ inducedEdges G ((ω i).1 ∪ (ω j).1) then 1 else 0 := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub_E ω),
                Finset.card_eq_sum_ones]
      _ = ∑ e ∈ E_ij, ∑ ω : Ω,
            if e ∈ inducedEdges G ((ω i).1 ∪ (ω j).1) then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E_ij,
            #(Finset.univ.filter fun ω : Ω ↦ e ∈ inducedEdges G ((ω i).1 ∪ (ω j).1)) :=
            Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
  have hedge_count : ∀ e ∈ E_ij,
      n ^ 2 * #(Finset.univ.filter fun ω : Ω ↦ e ∈ inducedEdges G ((ω i).1 ∪ (ω j).1)) =
        4 * s ^ 2 * Fintype.card Ω := by
    intro e he
    rw [mem_inducedEdges_iff] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he.1
      have hu_mem := Finset.mem_union.mp (he.2 u (Sym2.mem_mk_left u v))
      have hv_mem := Finset.mem_union.mp (he.2 v (Sym2.mem_mk_right u v))
      have hnot_both_i : ¬ (u ∈ I' i ∧ v ∈ I' i) := fun ⟨hui, hvi⟩ ↦
        hI'_indep i hui hvi (G.ne_of_adj hadj) hadj
      have hnot_both_j : ¬ (u ∈ I' j ∧ v ∈ I' j) := fun ⟨huj, hvj⟩ ↦
        hI'_indep j huj hvj (G.ne_of_adj hadj) hadj
      have hex_ab : ∃ a b : V, s(u, v) = s(a, b) ∧
          a ∈ I' i ∧ a ∉ I' j ∧ b ∈ I' j ∧ b ∉ I' i := by
        by_cases hui : u ∈ I' i
        · have hvi : v ∉ I' i := fun hvi ↦ hnot_both_i ⟨hui, hvi⟩
          have hvj : v ∈ I' j := hv_mem.resolve_left hvi
          have huj : u ∉ I' j := fun huj ↦ hnot_both_j ⟨huj, hvj⟩
          exact ⟨u, v, rfl, hui, huj, hvj, hvi⟩
        · have huj : u ∈ I' j := hu_mem.resolve_left hui
          have hvj : v ∉ I' j := fun hvj ↦ hnot_both_j ⟨huj, hvj⟩
          have hvi : v ∈ I' i := hv_mem.resolve_right hvj
          exact ⟨v, u, Sym2.eq_swap, hvi, hvj, huj, hui⟩
      obtain ⟨a, b, hsym_eq, hai, haj, hbj, hbi⟩ := hex_ab
      have hab_mem : s(a, b) ∈ G.edgeSet := by
        rw [← hsym_eq]
        exact he.1
      have hab_adj : G.Adj a b := hab_mem
      have hfilt_eq :
          (Finset.univ.filter fun ω : Ω ↦
              s(u, v) ∈ inducedEdges G ((ω i).1 ∪ (ω j).1)) =
            Finset.univ.filter fun ω : Ω ↦ a ∈ (ω i).1 ∧ b ∈ (ω j).1 := by
        ext ω
        rw [hsym_eq, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, mem_inducedEdges_iff]
        have hai_sub := (Finset.mem_powersetCard.mp (ω i).2).1
        have hbj_sub := (Finset.mem_powersetCard.mp (ω j).2).1
        constructor
        · intro ⟨_, hsub⟩
          have ha_u := Finset.mem_union.mp (hsub a (Sym2.mem_mk_left a b))
          have hb_u := Finset.mem_union.mp (hsub b (Sym2.mem_mk_right a b))
          exact ⟨ha_u.resolve_right fun h ↦ haj (hbj_sub h),
            hb_u.resolve_left fun h ↦ hbi (hai_sub h)⟩
        · intro ⟨haω, hbω⟩
          refine ⟨hab_adj, fun w hw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · exact Finset.mem_union_left _ haω
          · exact Finset.mem_union_right _ hbω
      rw [hfilt_eq]
      have hmul := mul_card_filter_pi_pair (by omega : 1 ≤ 2 * s) h2s_le_n
        I' hI'_card hij hai hbj
      have h4s : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
      rwa [h4s] at hmul
  rw [hsum_swap, Finset.mul_sum, Finset.sum_congr rfl hedge_count, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma mul_card_inducedEdges_union_le_sq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t m n : ℕ} (hs1 : 1 ≤ s) (ht : 1 ≤ t) (hm2 : 2 ≤ m)
    (hkst_le_n : kstThreshold t ≤ n) (hpow_le_n : (8 * s * m * (m - 1)) ^ t ≤ n)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    {A B : Finset V} (hA_card : #A = n) (hB_card : #B = n)
    (hA_indep : G.IsIndepSet (A : Set V)) (hB_indep : G.IsIndepSet (B : Set V)) :
    2 * s * m * (m - 1) * #(inducedEdges G (A ∪ B)) ≤ n ^ 2 := by
  by_contra hlt
  push Not at hlt
  classical
  have hn1 : 1 ≤ n := (kstThreshold_pos ht).trans hkst_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let W : Finset V := A ∪ B
  let G_W : SimpleGraph ↥W := G.induce (W : Set V)
  have hGW_bip : G_W.IsBipartite :=
    isBipartite_induce_of_subset_union (by simp [W]) hA_indep hB_indep
  have hGW_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G_W :=
    free_completeBipartiteGraph_of_isBipartite_of_isInducedSubgraphFree ht hGW_bip
      (hfree.induce (W : Set V))
  have hW_ge : n ≤ #W := hA_card ▸ Finset.card_le_card Finset.subset_union_left
  have hW_le : #W ≤ 2 * n := by
    calc
      #W ≤ #A + #B := Finset.card_union_le _ _
      _ = 2 * n := by rw [hA_card, hB_card]; ring
  have hGW_kst : kstThreshold t ≤ Fintype.card ↥W := by
    rw [Fintype.card_coe]
    exact hkst_le_n.trans hW_ge
  have hGW_edges : (#(inducedEdges G W) : ℝ) < 4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
    rw [card_inducedEdges_eq G W]
    have h1 := card_edgeFinset_le_rpow_of_ge_kstThreshold G_W ht hGW_kst hGW_free
    rw [Fintype.card_coe] at h1
    have hexp_nonneg : 0 ≤ 2 - (1 : ℝ) / (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
      have : (1 : ℝ) / (t : ℝ) ≤ 1 := div_le_one_of_le₀ ht1 (by positivity)
      linarith
    have hW_cast : (#W : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hW_le
    have h2 : (#W : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) ≤
        (2 * (n : ℝ)) ^ (2 - (1 : ℝ) / (t : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hW_cast hexp_nonneg
    exact (h1.trans h2).trans_lt (two_mul_rpow_two_sub_inv_lt hn1 ht)
  set B_num : ℕ := 8 * s * m * (m - 1)
  have hgt_real :
      ((n ^ 2 : ℕ) : ℝ) < ((2 * s * m * (m - 1) : ℕ) : ℝ) * (#(inducedEdges G W) : ℝ) := by
    exact_mod_cast hlt
  have hB_pos : 0 < ((2 * s * m * (m - 1) : ℕ) : ℝ) := by
    have hm_sub : 0 < m - 1 := by omega
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hs1) (by omega)) hm_sub
  have hn2_lt : (n : ℝ) ^ 2 < (B_num : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
    calc
      (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := (Nat.cast_pow n 2).symm
      _ < ((2 * s * m * (m - 1) : ℕ) : ℝ) * (#(inducedEdges G W) : ℝ) := hgt_real
      _ < ((2 * s * m * (m - 1) : ℕ) : ℝ) * (4 * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ))) :=
        mul_lt_mul_of_pos_left hGW_edges hB_pos
      _ = (B_num : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
        dsimp only [B_num]; push_cast; ring
  have hn2_split :
      (n : ℝ) ^ 2 =
        (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) * (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := by
    rw [← Real.rpow_add hn_pos]
    have hexp : (1 : ℝ) / (t : ℝ) + (2 - (1 : ℝ) / (t : ℝ)) = (2 : ℕ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hn2_split] at hn2_lt
  have hr_pos : 0 < (n : ℝ) ^ (2 - (1 : ℝ) / (t : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_lt : (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) < (B_num : ℝ) :=
    lt_of_mul_lt_mul_right hn2_lt hr_pos.le
  have hrpow_ge : (B_num : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) := by
    have hcast : (B_num : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    calc
      (B_num : ℝ) = ((B_num : ℝ) ^ t) ^ ((1 : ℝ) / (t : ℝ)) :=
        (rpow_pow_inv_natCast (Nat.cast_nonneg _) ht).symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (t : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hcast (by positivity)
  linarith

/-- **Finset form of simultaneous independent-set extraction**: in an induced-$K_{t,t}$-free graph
`G` (`1 ≤ t`), given `m` independent finsets `I i` each of cardinality at least
`extractIndepBound s t m`, there exists an independent finset `J ⊆ Finset.univ.biUnion I` such that
`s ≤ #(J ∩ I i)` for every `i : Fin m`. -/
theorem extract_independent_set_finset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t m : ℕ} (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (I : Fin m → Finset V) (hI_indep : ∀ i, G.IsIndepSet (I i : Set V))
    (hI_card : ∀ i, extractIndepBound s t m ≤ #(I i)) :
    ∃ J : Finset V, J ⊆ Finset.univ.biUnion I ∧ G.IsIndepSet (J : Set V) ∧
      ∀ i : Fin m, s ≤ #(J ∩ I i) := by
  have hempty : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp
  rcases eq_or_ne s 0 with rfl | hs_ne
  · exact ⟨∅, Finset.empty_subset _, hempty, fun _ ↦ Nat.zero_le _⟩
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨∅, Finset.empty_subset _, hempty, fun i ↦ Fin.elim0 i⟩
    · by_cases hm1 : m = 1
      · subst hm1
        let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
        refine ⟨I i₀, Finset.subset_biUnion_of_mem I (Finset.mem_univ i₀), hI_indep i₀, fun i ↦ ?_⟩
        have hi : i = i₀ := Subsingleton.elim i i₀
        rw [hi, Finset.inter_self]
        have h2s : 2 * s ≤ extractIndepBound s t 1 := by
          rw [extractIndepBound_apply]
          exact (le_max_left _ _).trans (le_max_right _ _)
        exact (by omega : s ≤ 2 * s).trans (h2s.trans (hI_card i₀))
      · have hm2 : 2 ≤ m := by omega
        set n : ℕ := extractIndepBound s t m
        have hn_def : n = max (kstThreshold t) (max (2 * s) ((8 * s * m * (m - 1)) ^ t)) :=
          extractIndepBound_apply s t m
        have hkst_le_n : kstThreshold t ≤ n := hn_def ▸ le_max_left _ _
        have h2s_le_n : 2 * s ≤ n := hn_def ▸ (le_max_left _ _).trans (le_max_right _ _)
        have hpow_le_n : (8 * s * m * (m - 1)) ^ t ≤ n :=
          hn_def ▸ (le_max_right _ _).trans (le_max_right _ _)
        have hn1 : 1 ≤ n := (kstThreshold_pos ht).trans hkst_le_n
        have hex : ∀ i : Fin m, ∃ S ⊆ I i, #S = n :=
          fun i ↦ Finset.exists_subset_card_eq (hI_card i)
        let I' : Fin m → Finset V := fun i ↦ (hex i).choose
        have hI'_sub : ∀ i, I' i ⊆ I i := fun i ↦ (hex i).choose_spec.1
        have hI'_card : ∀ i, #(I' i) = n := fun i ↦ (hex i).choose_spec.2
        have hI'_indep : ∀ i, G.IsIndepSet (I' i : Set V) := fun i ↦
          (hI_indep i).mono (Finset.coe_subset.mpr (hI'_sub i))
        let Ω := ∀ i : Fin m, ↥((I' i).powersetCard (2 * s))
        let P : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
        let Z : Ω → ℕ := fun ω ↦ ∑ p ∈ P, #(inducedEdges G ((ω p.1).1 ∪ (ω p.2).1))
        by_cases hgood : ∃ ω : Ω, Z ω ≤ s
        · obtain ⟨ω, hω⟩ := hgood
          exact exists_indep_subset_of_sum_edges_le I I' hI'_sub hI'_indep ω hω
        · exfalso
          push Not at hgood
          have hcard_Ω_pos : 0 < Fintype.card Ω := by
            rw [Fintype.card_pi]
            refine Finset.prod_pos fun i _ ↦ ?_
            rw [Fintype.card_coe, Finset.card_powersetCard, hI'_card i]
            exact Nat.choose_pos h2s_le_n
          have htotal_eq :
              n ^ 2 * ∑ ω : Ω, Z ω =
                4 * s ^ 2 * Fintype.card Ω *
                  ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2)) := by
            dsimp only [Z]
            rw [Finset.sum_comm, Finset.mul_sum]
            have hterm : ∀ p ∈ P,
                n ^ 2 * (∑ ω : Ω, #(inducedEdges G ((ω p.1).1 ∪ (ω p.2).1))) =
                  4 * s ^ 2 * Fintype.card Ω * #(inducedEdges G (I' p.1 ∪ I' p.2)) :=
              fun ⟨i, j⟩ hp ↦ sum_pair_inducedEdges_omega_eq hs1 h2s_le_n I' hI'_card hI'_indep
                (Finset.mem_filter.mp hp).2.ne
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hsum_Z_ge : Fintype.card Ω * (s + 1) ≤ ∑ ω : Ω, Z ω := by
            calc
              Fintype.card Ω * (s + 1) = ∑ _ω : Ω, (s + 1) := by simp
              _ ≤ ∑ ω : Ω, Z ω := Finset.sum_le_sum fun ω _ ↦ hgood ω
          have hstrict_sum : n ^ 2 < 4 * s * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2)) := by
            have h1 : Fintype.card Ω * (n ^ 2 * (s + 1)) ≤
                Fintype.card Ω * (4 * s ^ 2 * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2))) := by
              calc
                Fintype.card Ω * (n ^ 2 * (s + 1))
                  = n ^ 2 * (Fintype.card Ω * (s + 1)) := by ring
                _ ≤ n ^ 2 * ∑ ω : Ω, Z ω := Nat.mul_le_mul_left (n ^ 2) hsum_Z_ge
                _ = 4 * s ^ 2 * Fintype.card Ω *
                    ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2)) := htotal_eq
                _ = Fintype.card Ω *
                    (4 * s ^ 2 * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2))) := by ring
            have h2 := Nat.le_of_mul_le_mul_left h1 hcard_Ω_pos
            have hn2_pos : 0 < n ^ 2 := by positivity
            nlinarith
          have hsum_le :
              2 * s * m * (m - 1) * (∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2))) ≤
                #P * n ^ 2 := by
            rw [Finset.mul_sum]
            calc
              ∑ p ∈ P, 2 * s * m * (m - 1) * #(inducedEdges G (I' p.1 ∪ I' p.2))
                ≤ ∑ _p ∈ P, n ^ 2 := Finset.sum_le_sum fun ⟨i, j⟩ _ ↦
                  mul_card_inducedEdges_union_le_sq hs1 ht hm2 hkst_le_n hpow_le_n hfree
                    (hI'_card i) (hI'_card j) (hI'_indep i) (hI'_indep j)
              _ = #P * n ^ 2 := by simp
          have h2P := two_mul_card_strictPairs m
          have hmul2 :
              m * (m - 1) * (4 * s * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2))) ≤
                m * (m - 1) * n ^ 2 := by
            calc
              m * (m - 1) * (4 * s * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2)))
                = 2 * (2 * s * m * (m - 1) *
                    ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2))) := by ring
              _ ≤ 2 * (#P * n ^ 2) := Nat.mul_le_mul_left 2 hsum_le
              _ = (2 * #P) * n ^ 2 := by ring
              _ = m * (m - 1) * n ^ 2 := by rw [h2P]
          have hm_pos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
          have hcontra : 4 * s * ∑ p ∈ P, #(inducedEdges G (I' p.1 ∪ I' p.2)) ≤ n ^ 2 :=
            Nat.le_of_mul_le_mul_left hmul2 hm_pos
          omega

/-- **Simultaneous independent-set extraction**: in any finite induced-$K_{t,t}$-free graph `G`
(`1 ≤ t`), given `m` independent sets `I i : Set V` each of cardinality at least
`extractIndepBound s t m`, there exists an independent set `J ⊆ ⋃ i, I i` in `G` such that
`s ≤ (J ∩ I i).ncard` for every `i : Fin m`. -/
theorem extract_independent_set {V : Type*} [Finite V] {G : SimpleGraph V} {s t m : ℕ}
    (ht : 1 ≤ t)
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (I : Fin m → Set V) (hI_indep : ∀ i, G.IsIndepSet (I i))
    (hI_card : ∀ i, extractIndepBound s t m ≤ (I i).ncard) :
    ∃ J : Set V, J ⊆ (⋃ i, I i) ∧ G.IsIndepSet J ∧ ∀ i : Fin m, s ≤ (J ∩ I i).ncard := by
  classical
  let I_fin : Fin m → Finset V := fun i ↦ (Set.toFinite (I i)).toFinset
  have hcoe : ∀ i, (I_fin i : Set V) = I i := fun i ↦ Set.Finite.coe_toFinset _
  have hfin_indep : ∀ i, G.IsIndepSet (I_fin i : Set V) := fun i ↦ by
    rw [hcoe i]
    exact hI_indep i
  have hfin_card : ∀ i, extractIndepBound s t m ≤ #(I_fin i) := fun i ↦ by
    rw [← Set.ncard_coe_finset, hcoe i]
    exact hI_card i
  obtain ⟨J, hJ_sub, hJ_indep, hJ_inter⟩ :=
    extract_independent_set_finset ht hfree I_fin hfin_indep hfin_card
  refine ⟨(J : Set V), ?_, hJ_indep, fun i ↦ ?_⟩
  · intro v hv
    have hv' : v ∈ Finset.univ.biUnion I_fin := hJ_sub hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv'
    exact Set.mem_iUnion.mpr ⟨i, by rw [← hcoe i]; exact hvi⟩
  · rw [← hcoe i, ← Finset.coe_inter, Set.ncard_coe_finset]
    exact hJ_inter i

/-- Existential formulation of the simultaneous independent-set extraction lemma with explicit
$\mathcal{O}_t((s m^2)^t)$ growth for every fixed `1 ≤ t`. -/
theorem exists_extract_independent_set :
    ∃ N_bound : ℕ → ℕ → ℕ → ℕ,
      (∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, ∀ s m : ℕ, 1 ≤ s → 1 ≤ m →
        N_bound s t m ≤ C * (s * m ^ 2) ^ t) ∧
      ∀ {V : Type*} [Finite V] {G : SimpleGraph V} {s t m : ℕ}, 1 ≤ t →
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        ∀ (I : Fin m → Set V), (∀ i, G.IsIndepSet (I i)) →
          (∀ i, N_bound s t m ≤ (I i).ncard) →
          ∃ J : Set V, J ⊆ (⋃ i, I i) ∧ G.IsIndepSet J ∧ ∀ i : Fin m, s ≤ (J ∩ I i).ncard := by
  refine ⟨extractIndepBound, fun t ht ↦ ?_,
    fun ht hfree I hI_indep hI_card ↦ extract_independent_set ht hfree I hI_indep hI_card⟩
  obtain ⟨C, _, hC⟩ := exists_const_extractIndepBound_le ht
  exact ⟨C, hC⟩

end Papers.arxiv_2511_03864
