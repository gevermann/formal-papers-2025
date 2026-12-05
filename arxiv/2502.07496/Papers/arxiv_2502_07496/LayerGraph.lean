module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07496.Defs
public import Papers.arxiv_2502_07496.PathLowerBounds
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 2): Theorem 3, Layer Construction, Lemmas 10–11, and Corollary 5

This module formalizes the shared layered block-potential bound, **Theorem 3**, and the static
layer-graph characterization (**Lemmas 10–11** and **Corollary 5**) of Section 4.1 of Duncan
Adamson, *Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`). **Theorem 4** is
completed in `Papers.arxiv_2502_07496.LayerLowerBounds`:

## Main definitions
- `literalLayerWord2x2`: concrete `d = 2, n = 4` instance of the literal parity-ordered layer
  construction showing unwanted intra-layer edges in the final layer.
- `LayerVertex`, `layerBlock`, `repairedLayerWord`: repaired general `L`-layer word construction
  emitting each layer's first occurrence in increasing order and second occurrence in decreasing
  order (valid for arbitrary layer sizes `sizes : Fin L → ℕ`).

## Main results
- `layered_period_stepCount_bound`, `layered_duration_mul_bound`, `path_duration_sq_bound`:
  shared block-potential lower bound showing any temporal walk on a period-`p` layered graph with
  interior layer window `[2s - 3, 2s + 2]` takes at most `6` steps per period.
- **Theorem 3 (`\label{thm:paths_worst_case}`, `paths_worst_case`)**: for every `n ≥ 2`,
  `wordPow (pathWord n) (2 * n)` has length `4 * n ^ 2`, represents `SimpleGraph.pathGraph n`, is
  explorable from every vertex, and satisfies `n ^ 2 ≤ 24 * W.duration` for every exploring walk.
- **Counterexample to literal Section 4.1 layer construction**
  (`not_literal_layer_graph_avoids_fake_edges`).
- **Lemma 10 (`\label{lem:layer_graph_avoids_fake_edges}`, `layer_graph_avoids_fake_edges`)**,
  **Lemma 11 (`\label{lem:layer_graph_has_real_edges}`, `layer_graph_has_real_edges`)**, and
  **Corollary 5 (`\label{col:general_good_edge_behavior}`, `general_good_edge_behavior`)**:
  exact adjacent-layer characterization of `repairedLayerWord` and all of its powers `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2502_07496

/-! ### 1. Shared Layered Block-Potential Bound and Theorem 3 -/

section LayeredPotentialAndTheorem3

/-- **Shared Layered Block-Potential Bound**:
Let `TG` be a temporal graph on `V` equipped with a layer map `layer : V → ℕ` and period `p ≥ 2`
such that:
1. Every active edge `(u, v)` at any timestep satisfies `|layer u - layer v| = 1`, and
2. Every active edge `(u, v)` at an interior timestep `t` (`t % p ≠ 0`) has both endpoints in
   `[2 * (t % p) - 3, 2 * (t % p) + 2]`.

Then any temporal walk `W` takes at most `6` steps per period block, so whenever `0 < W.duration`:
`W.stepCount ≤ 6 * ((W.duration - 1) / p + 1)`. -/
theorem layered_period_stepCount_bound {V : Type*} (TG : TemporalGraph V)
    (layer : V → ℕ) {p : ℕ} (hp : 2 ≤ p)
    (hstep_layer : ∀ (t : Fin TG.lifetime) (u v : V), (TG.snapshot t).Adj u v →
      layer u + 1 = layer v ∨ layer v + 1 = layer u)
    (hwindow : ∀ (t : Fin TG.lifetime) (u v : V), (TG.snapshot t).Adj u v →
      t.val % p ≠ 0 →
      2 * (t.val % p) ≤ layer u + 3 ∧ layer u ≤ 2 * (t.val % p) + 2 ∧
      2 * (t.val % p) ≤ layer v + 3 ∧ layer v ≤ 2 * (t.val % p) + 2)
    (W : TemporalWalk TG) (hpos : 0 < W.duration) :
    W.stepCount ≤ 6 * ((W.duration - 1) / p + 1) := by
  classical
  have hlayer_diff : ∀ (a b : Fin (W.stepCount + 1)), a.val ≤ b.val →
      layer (W.vertex b) ≤ layer (W.vertex a) + (b.val - a.val) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
    have haux : ∀ d : ℕ, ∀ (b : Fin (W.stepCount + 1)), b.val = a.val + d →
        layer (W.vertex b) ≤ layer (W.vertex a) + d := by
      intro d
      induction d with
      | zero =>
        intro b hb
        have heq : b = a := Fin.ext (by omega)
        subst heq; simp
      | succ d ih =>
        intro b hb
        let s : Fin W.stepCount := ⟨a.val + d, by omega⟩
        have hs_succ : s.succ = b := Fin.ext (by change a.val + d + 1 = b.val; omega)
        have hprev := ih s.castSucc rfl
        have hadj := hstep_layer (W.time s) _ _ (W.adj_step s)
        rw [hs_succ] at hadj
        omega
    have := haux d b hd
    omega
  have hblock_le_six : ∀ q : ℕ,
      ((Finset.univ : Finset (Fin W.stepCount)).filter
        fun i ↦ (W.time i).val / p = q).card ≤ 6 := by
    intro q
    let S0 : Finset (Fin W.stepCount) :=
      Finset.univ.filter fun i ↦ (W.time i).val / p = q ∧ (W.time i).val % p = 0
    let Sint : Finset (Fin W.stepCount) :=
      Finset.univ.filter fun i ↦ (W.time i).val / p = q ∧ (W.time i).val % p ≠ 0
    have hunion :
        (Finset.univ.filter fun i : Fin W.stepCount ↦ (W.time i).val / p = q) = S0 ∪ Sint := by
      ext i
      simp only [S0, Sint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hS0_le : S0.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hteq : (W.time i).val = (W.time j).val := by
        have hi_eq := (Nat.div_add_mod (W.time i).val p).symm
        have hj_eq := (Nat.div_add_mod (W.time j).val p).symm
        rw [hi.1, hi.2] at hi_eq
        rw [hj.1, hj.2] at hj_eq
        omega
      exact W.strictMono_time.injective (Fin.ext hteq)
    have hSint_le : Sint.card ≤ 5 := by
      by_contra hgt
      have hge6 : 6 ≤ Sint.card := by omega
      let emb : Fin Sint.card ↪o Fin W.stepCount := Sint.orderEmbOfFin rfl
      let i0 : Fin W.stepCount := emb ⟨0, by omega⟩
      let i5 : Fin W.stepCount := emb ⟨5, by omega⟩
      have hi0_mem : i0 ∈ Sint := Finset.orderEmbOfFin_mem Sint rfl ⟨0, by omega⟩
      have hi5_mem : i5 ∈ Sint := Finset.orderEmbOfFin_mem Sint rfl ⟨5, by omega⟩
      simp only [Sint, Finset.mem_filter, Finset.mem_univ, true_and] at hi0_mem hi5_mem
      have hi0_lt_i5 : i0.val + 5 ≤ i5.val := by
        have hmono : ∀ (m : ℕ) (hm : m < Sint.card),
            i0.val + m ≤ (emb ⟨m, hm⟩).val := by
          intro m
          induction m with
          | zero => intro _; simp [i0]
          | succ m ih =>
            intro hm
            have hprev := ih (by omega)
            have hlt : emb ⟨m, by omega⟩ < emb ⟨m + 1, hm⟩ :=
              emb.strictMono (by change m < m + 1; omega)
            have : (emb ⟨m, by omega⟩).val < (emb ⟨m + 1, hm⟩).val := hlt
            omega
        exact hmono 5 (by omega)
      have hgap_time : (W.time i0).val + 5 ≤ (W.time i5).val := by
        have hmono : ∀ (m : ℕ) (hm : m < Sint.card),
            (W.time i0).val + m ≤ (W.time (emb ⟨m, hm⟩)).val := by
          intro m
          induction m with
          | zero => intro _; simp [i0]
          | succ m ih =>
            intro hm
            have hprev := ih (by omega)
            have hlt : emb ⟨m, by omega⟩ < emb ⟨m + 1, hm⟩ :=
              emb.strictMono (by change m < m + 1; omega)
            have htlt : (W.time (emb ⟨m, by omega⟩)).val < (W.time (emb ⟨m + 1, hm⟩)).val :=
              W.strictMono_time hlt
            omega
        exact hmono 5 (by omega)
      have hmod_gap : (W.time i0).val % p + 5 ≤ (W.time i5).val % p := by
        have h0 := (Nat.div_add_mod (W.time i0).val p).symm
        have h5 := (Nat.div_add_mod (W.time i5).val p).symm
        rw [hi0_mem.1] at h0
        rw [hi5_mem.1] at h5
        omega
      have hwin0 := hwindow (W.time i0) _ _ (W.adj_step i0) hi0_mem.2
      have hwin5 := hwindow (W.time i5) _ _ (W.adj_step i5) hi5_mem.2
      have hdiff := hlayer_diff i0.succ i5.castSucc (by change i0.val + 1 ≤ i5.val; omega)
      have hall_int : ∀ k : Fin W.stepCount, i0.val ≤ k.val → k.val ≤ i5.val → k ∈ Sint := by
        intro k hk0 hk5
        have htk0 : (W.time i0).val ≤ (W.time k).val :=
          W.strictMono_time.monotone (by change i0.val ≤ k.val; exact hk0)
        have htk5 : (W.time k).val ≤ (W.time i5).val :=
          W.strictMono_time.monotone (by change k.val ≤ i5.val; exact hk5)
        have hdivk : (W.time k).val / p = q := by
          have h0 := (Nat.div_add_mod (W.time i0).val p).symm
          have h5 := (Nat.div_add_mod (W.time i5).val p).symm
          have hk_dm := (Nat.div_add_mod (W.time k).val p).symm
          rw [hi0_mem.1] at h0
          rw [hi5_mem.1] at h5
          have hmod5_lt := Nat.mod_lt (W.time i5).val (show 0 < p by omega)
          have hle1 : q ≤ (W.time k).val / p := by
            have : q * p ≤ (W.time k).val := by rw [Nat.mul_comm]; omega
            exact (Nat.le_div_iff_mul_le (by omega)).mpr this
          have hle2 : (W.time k).val / p ≤ q := by
            by_contra hgt_q
            have hmul : (q + 1) * p ≤ ((W.time k).val / p) * p :=
              Nat.mul_le_mul_right p (by omega)
            rw [Nat.succ_mul] at hmul
            rw [Nat.mul_comm p] at hk_dm h5
            omega
          omega
        have hmodk : (W.time k).val % p ≠ 0 := by
          have h0 := (Nat.div_add_mod (W.time i0).val p).symm
          have hk_dm := (Nat.div_add_mod (W.time k).val p).symm
          rw [hi0_mem.1] at h0
          rw [hdivk] at hk_dm
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdivk, hmodk⟩
      have hcont : ∀ (r : ℕ) (hr : r ≤ 5), (emb ⟨r, by omega⟩).val = i0.val + r := by
        intro r hr
        induction r with
        | zero => simp [i0]
        | succ r ih =>
          have hprev := ih (by omega)
          have hlt : (emb ⟨r, by omega⟩).val < (emb ⟨r + 1, by omega⟩).val :=
            emb.strictMono (by change r < r + 1; omega)
          by_contra hne
          have hgt_r : i0.val + r + 1 < (emb ⟨r + 1, by omega⟩).val := by omega
          let k : Fin W.stepCount := ⟨i0.val + r + 1, by omega⟩
          have hk_in : k ∈ Sint := hall_int k (by change i0.val ≤ i0.val + r + 1; omega)
            (by
              have hle5 : (emb ⟨r + 1, by omega⟩).val ≤ i5.val :=
                emb.monotone (by change r + 1 ≤ 5; omega)
              change i0.val + r + 1 ≤ i5.val; omega)
          have hsurj : ∃ idx : Fin Sint.card, emb idx = k := by
            have hrange : Set.range emb = (Sint : Set (Fin W.stepCount)) :=
              Finset.range_orderEmbOfFin Sint rfl
            have : k ∈ Set.range emb := by rw [hrange]; exact hk_in
            exact this
          obtain ⟨idx, hidx⟩ := hsurj
          have h1 : (⟨r, by omega⟩ : Fin Sint.card) < idx := by
            rw [← emb.lt_iff_lt, hidx]
            change (emb ⟨r, by omega⟩).val < i0.val + r + 1; omega
          have h2 : idx < (⟨r + 1, by omega⟩ : Fin Sint.card) := by
            rw [← emb.lt_iff_lt, hidx]
            change i0.val + r + 1 < (emb ⟨r + 1, by omega⟩).val; omega
          have : r < idx.val := h1
          have : idx.val < r + 1 := h2
          omega
      have hi5_eq : i5.val = i0.val + 5 := hcont 5 le_rfl
      have hdiff4 : layer (W.vertex i5.castSucc) ≤ layer (W.vertex i0.succ) + 4 := by
        simpa [hi5_eq] using hdiff
      omega
    rw [hunion]
    exact (Finset.card_union_le S0 Sint).trans (by omega)
  have hcover :
      (Finset.univ : Finset (Fin W.stepCount)) =
        (Finset.range ((W.duration - 1) / p + 1)).biUnion
          fun q ↦ Finset.univ.filter fun i : Fin W.stepCount ↦ (W.time i).val / p = q := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨(W.time i).val / p, ?_, rfl⟩
    have hlt_dur : (W.time i).val < W.duration := by
      have hsc_pos : 0 < W.stepCount := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      rw [W.duration_of_pos hsc_pos]
      have hle : i ≤ ⟨W.stepCount - 1, by omega⟩ := by change i.val ≤ W.stepCount - 1; omega
      have hmono : (W.time i).val ≤ (W.time ⟨W.stepCount - 1, by omega⟩).val :=
        W.strictMono_time.monotone hle
      omega
    have hdiv_le : (W.time i).val / p ≤ (W.duration - 1) / p :=
      Nat.div_le_div_right (by omega)
    omega
  calc W.stepCount
      = (Finset.univ : Finset (Fin W.stepCount)).card := (Fintype.card_fin W.stepCount).symm
    _ = ((Finset.range ((W.duration - 1) / p + 1)).biUnion
          fun q ↦ Finset.univ.filter fun i : Fin W.stepCount ↦ (W.time i).val / p = q).card := by
        conv_lhs => rw [hcover]
    _ ≤ ∑ q ∈ Finset.range ((W.duration - 1) / p + 1),
          (Finset.univ.filter fun i : Fin W.stepCount ↦ (W.time i).val / p = q).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range ((W.duration - 1) / p + 1), 6 :=
        Finset.sum_le_sum fun q _ ↦ hblock_le_six q
    _ = 6 * ((W.duration - 1) / p + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]

/-- Arithmetic deduction from `layered_period_stepCount_bound`:
whenever `n - 1 ≤ E`, `E ≤ D`, `E ≤ 6 * ((D - 1) / p + 1)` (for `D > 0`), and `2 ≤ d < n` with
`d + 1 ≤ 2 * p`, we have `d * n ≤ 24 * D`. -/
theorem layered_duration_mul_bound {n d p D E : ℕ} (hd : 2 ≤ d) (hdn : d < n)
    (hp : d + 1 ≤ 2 * p) (hE_lo : n - 1 ≤ E) (hE_D : E ≤ D)
    (hE_hi : 0 < D → E ≤ 6 * ((D - 1) / p + 1)) :
    d * n ≤ 24 * D := by
  by_cases hn7 : n ≤ 7
  · have hdn1 : d * n ≤ 24 * (n - 1) := by
      have : d ≤ n - 1 := by omega
      have h1 : d * n ≤ (n - 1) * n := Nat.mul_le_mul_right n this
      have h2 : (n - 1) * n ≤ (n - 1) * 24 := Nat.mul_le_mul_left (n - 1) (by omega)
      omega
    omega
  · have hDpos : 0 < D := by omega
    have hblock := hE_hi hDpos
    set q := (D - 1) / p
    have hq1 : 1 ≤ q := by omega
    have hqp : q * p ≤ D - 1 := Nat.div_mul_le_self (D - 1) p
    have h12q : n - 1 ≤ 12 * q := by omega
    have h12qp : (n - 1) * p ≤ 12 * (q * p) := by
      have := Nat.mul_le_mul_right p h12q
      rw [Nat.mul_assoc] at this
      exact this
    have h12D : (n - 1) * p + 12 ≤ 12 * D := by omega
    have h24D : (n - 1) * (2 * p) + 24 ≤ 24 * D := by
      have : (n - 1) * (2 * p) = 2 * ((n - 1) * p) := by ring_nf
      omega
    have hdn_le : d * n ≤ (n - 1) * (d + 1) + 24 := by
      have : (n - 1) * (d + 1) + d = n * d + (n - 1) := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hn1]
        rw [Nat.add_mul, Nat.mul_add]
        omega
      have : d * n = n * d := Nat.mul_comm d n
      omega
    have hmono : (n - 1) * (d + 1) ≤ (n - 1) * (2 * p) := Nat.mul_le_mul_left (n - 1) hp
    omega

/-- Arithmetic deduction for the path-graph quadratic lower bound `n ^ 2 ≤ 24 * D` for all `n ≥ 2`.
-/
theorem path_duration_sq_bound {n p D E : ℕ} (hn : 2 ≤ n) (hp : n ≤ 2 * p)
    (hE_lo : n - 1 ≤ E) (hE_D : E ≤ D)
    (hE_hi : 0 < D → E ≤ 6 * ((D - 1) / p + 1)) :
    n ^ 2 ≤ 24 * D := by
  by_cases hn13 : n ≤ 13
  · have hsq : n ^ 2 ≤ 24 * (n - 1) := by
      rw [pow_two]
      have : n = (n - 1) + 1 := by omega
      nlinarith
    omega
  · have hDpos : 0 < D := by omega
    have hblock := hE_hi hDpos
    set q := (D - 1) / p
    have hq2 : 2 ≤ q := by omega
    have hqp : q * p ≤ D - 1 := Nat.div_mul_le_self (D - 1) p
    have h9q : n - 1 ≤ 9 * q := by omega
    have h9qp : (n - 1) * p ≤ 9 * (q * p) := by
      have := Nat.mul_le_mul_right p h9q
      rw [Nat.mul_assoc] at this
      exact this
    have h18D : (n - 1) * (2 * p) ≤ 18 * D := by
      have : (n - 1) * (2 * p) = 2 * ((n - 1) * p) := by ring_nf
      omega
    have h6D : 6 * (n - 1) ≤ 6 * D := by omega
    have hmono : (n - 1) * n ≤ (n - 1) * (2 * p) := Nat.mul_le_mul_left (n - 1) hp
    have hsq : n ^ 2 ≤ (n - 1) * n + 6 * (n - 1) := by
      rw [pow_two]
      have : n = (n - 1) + 1 := by omega
      nlinarith
    omega

private lemma pathWord_pow_explorable {n k : ℕ} (hn : 2 ≤ n) (hk : 2 * n ≤ k) (u : Fin n) :
    (wordTemporalGraph (wordPow (pathWord n) k)).Explorable u := by
  have hk1 : 1 ≤ k := by omega
  by_cases hn2 : n = 2
  · subst hn2
    have hfac2 := timestepFactors_pathWord_two_pow hk1
    have hlife : (wordTemporalGraph (wordPow (pathWord 2) k)).lifetime = 2 * k := by
      rw [lifetime_wordTemporalGraph, hfac2]; simp
    have hgraph : (wordTemporalGraph (wordPow (pathWord 2) k)).underlyingGraph =
        SimpleGraph.pathGraph 2 := by
      rw [underlyingGraph_wordTemporalGraph, wordGraph_pathWord_pow_eq_pathGraph (by omega) hk1]
    let other : Fin 2 := if u = 0 then 1 else 0
    have hadj : (SimpleGraph.pathGraph 2).Adj u other := by fin_cases u <;> decide
    let hom : SimpleGraph.pathGraph 2 →g
        (wordTemporalGraph (wordPow (pathWord 2) k)).underlyingGraph :=
      SimpleGraph.Hom.ofLE (le_of_eq hgraph.symm)
    let pFull : (wordTemporalGraph (wordPow (pathWord 2) k)).underlyingGraph.Walk u other :=
      (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).map hom
    obtain ⟨W, hstart, _, hvis, _⟩ :=
      TemporalWalk.ofStaticWalk_blocks pFull (P := 2) (fun q hq {a b} hab ↦ by
        have hlen : pFull.length = 1 := by simp [pFull]
        have hlt : 2 * q < (wordTemporalGraph (wordPow (pathWord 2) k)).lifetime := by
          rw [hlife]; omega
        refine ⟨⟨2 * q, hlt⟩, by change q * 2 ≤ 2 * q; omega,
          by change 2 * q < (q + 1) * 2; omega, ?_⟩
        rw [wordTemporalGraph_snapshot_adj_iff]
        refine ⟨(underlyingGraph_wordTemporalGraph (wordPow (pathWord 2) k)).symm ▸ hab, Or.inl ?_⟩
        have hget : (timestepFactors (wordPow (pathWord 2) k))[2 * q]'(by
            rw [← lifetime_wordTemporalGraph]; exact hlt) = [0, 1] := by
          simp [hfac2]
        rw [hget]; fin_cases a <;> decide)
    exact (TemporalGraph.explorable_iff _ _).mpr ⟨W, hstart, (TemporalWalk.explores_iff W).mpr
      fun v ↦ hvis v (by
        have hsup : v ∈ (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).support := by
          fin_cases u <;> fin_cases v <;> simp [other]
        simpa [pFull, hom, SimpleGraph.Walk.support_map] using hsup)⟩
  · have hn3 : 3 ≤ n := by omega
    let p := (n + 1) / 2
    have hlife : (wordTemporalGraph (wordPow (pathWord n) k)).lifetime = k * p + 1 := by
      rw [lifetime_wordTemporalGraph, timestepFactors_pathWord_pow hn3 hk1]; simp [p]
    have hgraph : (wordTemporalGraph (wordPow (pathWord n) k)).underlyingGraph =
        SimpleGraph.pathGraph n := by
      rw [underlyingGraph_wordTemporalGraph, wordGraph_pathWord_pow_eq_pathGraph hn hk1]
    have hwalk_path : ∀ (a b : Fin n), ∃ w : (SimpleGraph.pathGraph n).Walk a b,
        w.length ≤ n - 1 ∧
        ∀ x : Fin n, (a.val ≤ x.val ∧ x.val ≤ b.val) ∨ (b.val ≤ x.val ∧ x.val ≤ a.val) →
          x ∈ w.support := by
      have hup : ∀ (d : ℕ) (a b : Fin n), b.val = a.val + d →
          ∃ w : (SimpleGraph.pathGraph n).Walk a b,
            w.length = d ∧ ∀ x : Fin n, a.val ≤ x.val → x.val ≤ b.val → x ∈ w.support := by
        intro d
        induction d with
        | zero =>
          intro a b hab
          have heq : a = b := Fin.ext (by omega)
          subst heq
          refine ⟨.nil, rfl, fun x hx1 hx2 ↦ ?_⟩
          have hxa : x = a := Fin.ext (by omega)
          subst hxa; simp
        | succ d ih =>
          intro a b hab
          let a' : Fin n := ⟨a.val + 1, by omega⟩
          have hadj : (SimpleGraph.pathGraph n).Adj a a' := by
            rw [SimpleGraph.pathGraph_adj]; left; rfl
          obtain ⟨q, hq_len, hq_sup⟩ := ih a' b (by change b.val = a.val + 1 + d; omega)
          refine ⟨.cons hadj q, by simp [hq_len], fun x hx1 hx2 ↦ ?_⟩
          by_cases hxa : x.val = a.val
          · have hxe : x = a := Fin.ext hxa; subst hxe; simp
          · exact List.mem_cons_of_mem _ (hq_sup x (by change a.val + 1 ≤ x.val; omega) hx2)
      intro a b
      by_cases hab : a.val ≤ b.val
      · obtain ⟨w, hw_len, hw_sup⟩ := hup (b.val - a.val) a b (by omega)
        exact ⟨w, by omega, fun x hx ↦ by
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hw_sup x h1 h2
          · exact hw_sup x (by omega) (by omega)⟩
      · obtain ⟨w, hw_len, hw_sup⟩ := hup (a.val - b.val) b a (by omega)
        refine ⟨w.reverse, by simp [hw_len]; omega, fun x hx ↦ ?_⟩
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hw_sup x (by omega) (by omega)
        · exact hw_sup x h1 h2
    obtain ⟨p1, hp1_len, _⟩ := hwalk_path u ⟨0, by omega⟩
    obtain ⟨p2, hp2_len, hp2_sup⟩ := hwalk_path ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    let hom : SimpleGraph.pathGraph n →g
        (wordTemporalGraph (wordPow (pathWord n) k)).underlyingGraph :=
      SimpleGraph.Hom.ofLE (le_of_eq hgraph.symm)
    let pFull : (wordTemporalGraph (wordPow (pathWord n) k)).underlyingGraph.Walk u
        ⟨n - 1, by omega⟩ :=
      (p1.append p2).map hom
    have hpFull_len : pFull.length ≤ 2 * n - 2 := by
      simp only [pFull, SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_append]
      omega
    have hpFull_sup : ∀ v : Fin n, v ∈ pFull.support := by
      intro v
      have hv_orig : v ∈ (p1.append p2).support :=
        (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
          (Or.inr (hp2_sup v (Or.inl ⟨Nat.zero_le _, by dsimp only; omega⟩)))
      simpa [pFull, hom, SimpleGraph.Walk.support_map] using hv_orig
    obtain ⟨W, hstart, _, hvis, _⟩ :=
      TemporalWalk.ofStaticWalk_blocks pFull (P := p) (fun q hq {a b} hab ↦ by
        have hq_k : q < k := by omega
        obtain ⟨s, hs⟩ := exists_mem_pathFactor_in_period hn3 hq_k a
        have hlt : q * p + s.val < (wordTemporalGraph (wordPow (pathWord n) k)).lifetime := by
          rw [hlife]
          have hmul : (q + 1) * p ≤ k * p := Nat.mul_le_mul_right p hq_k
          rw [Nat.succ_mul] at hmul; omega
        refine ⟨⟨q * p + s.val, hlt⟩,
          by change q * p ≤ q * p + s.val; omega,
          by change q * p + s.val < (q + 1) * p; rw [Nat.succ_mul]; omega, ?_⟩
        rw [wordTemporalGraph_snapshot_adj_iff]
        refine ⟨(underlyingGraph_wordTemporalGraph (wordPow (pathWord n) k)).symm ▸ hab, Or.inl ?_⟩
        have hfac := timestepFactors_pathWord_pow hn3 hk1
        have hget : (timestepFactors (wordPow (pathWord n) k))[q * p + s.val]'(by
            rw [← lifetime_wordTemporalGraph]; exact hlt) = pathFactor hn3 k (q * p + s.val) := by
          simp [hfac]
        rw [hget]
        exact hs)
    exact (TemporalGraph.explorable_iff _ _).mpr
      ⟨W, hstart, (TemporalWalk.explores_iff W).mpr fun v ↦ hvis v (hpFull_sup v)⟩

/-- **Theorem 3**:
For every `n ≥ 2`, the word `w = wordPow (pathWord n) (2 * n)` over `Fin n` satisfies:
1. `w.length = 4 * n ^ 2`,
2. `wordGraph w = SimpleGraph.pathGraph n` and `(wordGraph w).Represents w`,
3. `wordTemporalGraph w` is explorable from every starting vertex `u : Fin n`, and
4. Every exploring temporal walk `W` on `wordTemporalGraph w` satisfies
   `n ^ 2 ≤ 24 * W.duration`. -/
theorem paths_worst_case {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : List (Fin n),
      w.length = 4 * n ^ 2 ∧
      wordGraph w = SimpleGraph.pathGraph n ∧
      (wordGraph w).Represents w ∧
      (∀ u : Fin n, (wordTemporalGraph w).Explorable u) ∧
      ∀ W : TemporalWalk (wordTemporalGraph w), W.Explores → n ^ 2 ≤ 24 * W.duration := by
  refine ⟨wordPow (pathWord n) (2 * n), ?_,
    wordGraph_pathWord_pow_eq_pathGraph hn (by omega),
    pathWord_pow_represents hn (by omega),
    pathWord_pow_explorable hn le_rfl, ?_⟩
  · rw [length_wordPow, length_pathWord (by omega), pow_two]
    ring_nf
  · intro W hexp
    have hE_lo : n - 1 ≤ W.stepCount := by
      have := W.card_le_stepCount_add_one hexp
      rw [Fintype.card_fin] at this
      omega
    have hE_D : W.stepCount ≤ W.duration := W.stepCount_le_duration
    by_cases hn2 : n = 2
    · subst hn2; omega
    · have hn3 : 3 ≤ n := by omega
      have hfac := timestepFactors_pathWord_pow (k := 2 * n) hn3 (by omega)
      refine path_duration_sq_bound hn (p := (n + 1) / 2) (by omega) hE_lo hE_D (fun hDpos ↦ ?_)
      refine layered_period_stepCount_bound (wordTemporalGraph (wordPow (pathWord n) (2 * n)))
        (fun x : Fin n ↦ x.val) (p := (n + 1) / 2) (by omega) ?_ ?_ W hDpos
      · intro t u v hadj
        rw [wordTemporalGraph_snapshot_adj_iff, wordGraph_pathWord_pow_eq_pathGraph hn (by omega),
          SimpleGraph.pathGraph_adj] at hadj
        exact hadj.1
      · intro t u v hadj htmod
        rw [wordTemporalGraph_snapshot_adj_iff, wordGraph_pathWord_pow_eq_pathGraph hn (by omega),
          SimpleGraph.pathGraph_adj] at hadj
        have hget : (timestepFactors (wordPow (pathWord n) (2 * n)))[t.val]'(by
            rw [← lifetime_wordTemporalGraph]; exact t.isLt) = pathFactor hn3 (2 * n) t.val := by
          simp [hfac]
        rw [hget] at hadj
        rcases hadj.2 with hu_mem | hv_mem
        · have hb := pathFactor_mem_interior_bounds hn3 (2 * n) t.val htmod hu_mem
          rcases hadj.1 with h1 | h2 <;> omega
        · have hb := pathFactor_mem_interior_bounds hn3 (2 * n) t.val htmod hv_mem
          rcases hadj.1 with h1 | h2 <;> omega

end LayeredPotentialAndTheorem3

/-! ### 2. Layer Graph Construction, Lemmas 10–11, and Corollary 5 -/

section LayerGraphStatic

/-- Concrete word on `Fin 2 × Fin 2` (`d = 2, n = 4`, 2 vertices per layer) following the literal
even-increasing / odd-decreasing block-parity rule of Section 4.1 (`L523–525`, extended to `2 * d`
blocks without the stray `0`s): both occurrences of layer `1` appear at even positions (`2` and
`4`), creating a spurious intra-layer edge `((0, 1), (1, 1))`. -/
def literalLayerWord2x2 : List (Fin 2 × Fin 2) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (1, 0), (0, 0), (0, 1), (1, 1)]

/-- **Counterexample to the literal parity-ordered layer construction** (Section 4.1, L523–525 &
Lemma 10 `\label{lem:layer_graph_avoids_fake_edges}`): in `literalLayerWord2x2`, vertices `(0, 1)`
and `(1, 1)` lie in the same layer (`1`), yet they are adjacent in `wordGraph literalLayerWord2x2`
and active in a timestep of `wordTemporalGraph literalLayerWord2x2`. -/
theorem not_literal_layer_graph_avoids_fake_edges :
    (wordGraph literalLayerWord2x2).Adj (0, 1) (1, 1) ∧
    ∃ t : Fin (wordTemporalGraph literalLayerWord2x2).lifetime,
      ((wordTemporalGraph literalLayerWord2x2).snapshot t).Adj (0, 1) (1, 1) := by
  have hadj : (wordGraph literalLayerWord2x2).Adj (0, 1) (1, 1) := by
    rw [wordGraph_adj_iff, SimpleGraph.alternatesIn_def]
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro i j hi hj hij hwi hwj
      have hi8 : i < 8 := hi
      have hj8 : j < 8 := hj
      have hi_val : i = 2 ∨ i = 6 := by
        interval_cases i <;> simp [literalLayerWord2x2] at hwi ⊢
      have hj_val : j = 2 ∨ j = 6 := by
        interval_cases j <;> simp [literalLayerWord2x2] at hwj ⊢
      refine ⟨3, by simp [literalLayerWord2x2], by omega, by omega, rfl⟩
    · intro i j hi hj hij hwi hwj
      have hi8 : i < 8 := hi
      have hj8 : j < 8 := hj
      have hi_val : i = 3 ∨ i = 7 := by
        interval_cases i <;> simp [literalLayerWord2x2] at hwi ⊢
      have hj_val : j = 3 ∨ j = 7 := by
        interval_cases j <;> simp [literalLayerWord2x2] at hwj ⊢
      refine ⟨6, by simp [literalLayerWord2x2], by omega, by omega, rfl⟩
  refine ⟨hadj, ?_⟩
  have hmem : ((0, 1) : Fin 2 × Fin 2) ∈ (timestepFactors literalLayerWord2x2).flatten := by
    rw [flatten_timestepFactors]; decide
  obtain ⟨f, hf_mem, hxf⟩ := List.mem_flatten.mp hmem
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf_mem
  refine ⟨⟨t, by rw [lifetime_wordTemporalGraph]; exact ht⟩, ?_⟩
  rw [wordTemporalGraph_snapshot_adj_iff]
  exact ⟨hadj, Or.inl hxf⟩

/-- Vertex type of an `L`-layer graph whose `j`-th layer (`j : Fin L`) has `sizes j` vertices. -/
abbrev LayerVertex (L : ℕ) (sizes : Fin L → ℕ) := Σ j : Fin L, Fin (sizes j)

/-- The `p`-th block (`p < 2 * L`) of the repaired `L`-layer word: emits the layer
`j = pathLetter p` in increasing order on its first occurrence (`p = pathFirstPos j`) and in
decreasing order on its second occurrence (`p = pathSecondPos j`). -/
def layerBlock {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ) (p : ℕ) : List (LayerVertex L sizes) :=
  let j : Fin L := pathLetter (by omega) p
  let asc : List (LayerVertex L sizes) :=
    (List.finRange (sizes j)).map fun i ↦ (⟨j, i⟩ : LayerVertex L sizes)
  if p = pathFirstPos j then asc else asc.reverse

/-- The repaired `L`-layer period word over `LayerVertex L sizes`, obtained by expanding each
occurrence of layer `j` in `pathWord L` to `layerBlock hL sizes p`. -/
def repairedLayerWord {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ) : List (LayerVertex L sizes) :=
  ((List.finRange (2 * L)).map fun p ↦ layerBlock hL sizes p.val).flatten

/-- Expansion of `repairedLayerWord` as the concatenation of `layerBlock` over `0 .. 2 * L - 1`. -/
theorem repairedLayerWord_eq_flatten {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ) :
    repairedLayerWord hL sizes =
      ((List.finRange (2 * L)).map fun p ↦ layerBlock hL sizes p.val).flatten := by
  rfl

/-- Explicit expression of `layerBlock hL sizes p` when `pathLetter p = j`. -/
theorem layerBlock_eq_of_pathLetter {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ) {p : ℕ} {j : Fin L}
    (hpl : pathLetter (n := L) (by omega) p = j) :
    layerBlock hL sizes p =
      if p = pathFirstPos j then
        (List.finRange (sizes j)).map fun i ↦ (⟨j, i⟩ : LayerVertex L sizes)
      else
        ((List.finRange (sizes j)).map fun i ↦ (⟨j, i⟩ : LayerVertex L sizes)).reverse := by
  unfold layerBlock; dsimp only; subst hpl; rfl

private lemma wordProj_idempotent {V : Type*} [DecidableEq V] (S : Finset V) (w : List V) :
    wordProj S (wordProj S w) = wordProj S w := by
  induction w with
  | nil => simp
  | cons a as ih =>
    by_cases ha : a ∈ S
    · rw [wordProj_cons_of_mem ha, wordProj_cons_of_mem ha, ih]
    · rw [wordProj_cons_of_not_mem ha, ih]

private lemma wordProj_flatten {V : Type*} [DecidableEq V] (S : Finset V) (ls : List (List V)) :
    wordProj S ls.flatten = (ls.map fun l ↦ wordProj S l).flatten := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [wordProj_append, ih]

private lemma mem_wordProj_iff {V : Type*} [DecidableEq V] {S : Finset V} {w : List V} {x : V} :
    x ∈ wordProj S w ↔ x ∈ w ∧ x ∈ S := by
  induction w with
  | nil => simp
  | cons a as ih =>
    by_cases ha : a ∈ S
    · rw [wordProj_cons_of_mem ha]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [wordProj_cons_of_not_mem ha]
      simp only [List.mem_cons, ih]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 ha
        · exact ⟨h1, h2⟩

private lemma alternatesIn_iff_alternatesIn_wordProj {V : Type*} [DecidableEq V]
    (w : List V) {x y : V} (hxy : x ≠ y) (hx : x ∈ w) (hy : y ∈ w) :
    SimpleGraph.AlternatesIn w x y ↔ SimpleGraph.AlternatesIn (wordProj {x, y} w) x y := by
  have hx' : x ∈ wordProj {x, y} w := mem_wordProj_iff.mpr ⟨hx, by simp⟩
  have hy' : y ∈ wordProj {x, y} w := mem_wordProj_iff.mpr ⟨hy, by simp⟩
  rw [alternatesIn_iff_wordProj_isAlternatingPairWord hxy hx hy,
    alternatesIn_iff_wordProj_isAlternatingPairWord hxy hx' hy',
    wordProj_idempotent]

private lemma alternatesIn_map_iff {α β : Type*} {f : α → β} {u : List α} {a b : α}
    (hmem_u : ∀ x ∈ u, x = a ∨ x = b)
    (hfab : f a ≠ f b) :
    SimpleGraph.AlternatesIn (u.map f) (f a) (f b) ↔ SimpleGraph.AlternatesIn u a b := by
  have hab : a ≠ b := fun h ↦ hfab (congrArg f h)
  rw [SimpleGraph.alternatesIn_def, SimpleGraph.alternatesIn_def]
  have hiff : ∀ (i : ℕ) (hi : i < u.length) (c : α), c = a ∨ c = b →
      ((u.map f)[i]'(by simp [hi]) = f c ↔ u[i]'hi = c) := by
    intro i hi c hc
    rw [List.getElem_map]
    constructor
    · intro h
      rcases hmem_u (u[i]'hi) (List.getElem_mem hi) with h1 | h1 <;>
        rcases hc with rfl | rfl
      · exact h1
      · rw [h1] at h; exact absurd h hfab
      · rw [h1] at h; exact absurd h.symm hfab
      · exact h1
    · intro h; rw [h]
  have hmem_iff : ∀ c : α, c = a ∨ c = b → (f c ∈ u.map f ↔ c ∈ u) := by
    intro c hc
    constructor
    · intro h
      obtain ⟨x, hxu, hfx⟩ := List.mem_map.mp h
      rcases hmem_u x hxu with rfl | rfl <;> rcases hc with rfl | rfl
      · exact hxu
      · exact absurd hfx hfab
      · exact absurd hfx.symm hfab
      · exact hxu
    · exact List.mem_map_of_mem
  constructor
  · rintro ⟨_, hfa, hfb, h1, h2⟩
    refine ⟨hab, (hmem_iff a (Or.inl rfl)).mp hfa, (hmem_iff b (Or.inr rfl)).mp hfb,
      fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
    · obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 i j (by simp [hi]) (by simp [hj]) hij
        ((hiff i hi a (Or.inl rfl)).mpr hwi) ((hiff j hj a (Or.inl rfl)).mpr hwj)
      have hk' : k < u.length := by simpa using hk
      exact ⟨k, hk', hik, hkj, (hiff k hk' b (Or.inr rfl)).mp hwk⟩
    · obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 i j (by simp [hi]) (by simp [hj]) hij
        ((hiff i hi b (Or.inr rfl)).mpr hwi) ((hiff j hj b (Or.inr rfl)).mpr hwj)
      have hk' : k < u.length := by simpa using hk
      exact ⟨k, hk', hik, hkj, (hiff k hk' a (Or.inl rfl)).mp hwk⟩
  · rintro ⟨_, ha, hb, h1, h2⟩
    refine ⟨hfab, List.mem_map_of_mem ha, List.mem_map_of_mem hb,
      fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
    · have hi' : i < u.length := by simpa using hi
      have hj' : j < u.length := by simpa using hj
      obtain ⟨k, hk, hik, hkj, hwk⟩ := h1 i j hi' hj' hij
        ((hiff i hi' a (Or.inl rfl)).mp hwi) ((hiff j hj' a (Or.inl rfl)).mp hwj)
      exact ⟨k, by simp [hk], hik, hkj, (hiff k hk b (Or.inr rfl)).mpr hwk⟩
    · have hi' : i < u.length := by simpa using hi
      have hj' : j < u.length := by simpa using hj
      obtain ⟨k, hk, hik, hkj, hwk⟩ := h2 i j hi' hj' hij
        ((hiff i hi' b (Or.inr rfl)).mp hwi) ((hiff j hj' b (Or.inr rfl)).mp hwj)
      exact ⟨k, by simp [hk], hik, hkj, (hiff k hk a (Or.inl rfl)).mpr hwk⟩

private lemma count_layerBlock {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ)
    (p : ℕ) (v : LayerVertex L sizes) :
    (layerBlock hL sizes p).count v = if pathLetter (n := L) (by omega) p = v.1 then 1 else 0 := by
  unfold layerBlock
  dsimp only
  set j : Fin L := pathLetter (n := L) (by omega) p
  set asc : List (LayerVertex L sizes) := (List.finRange (sizes j)).map fun i ↦ ⟨j, i⟩
  have hcount_rev : asc.reverse.count v = asc.count v := List.count_reverse
  have hcount_asc : asc.count v = if j = v.1 then 1 else 0 := by
    by_cases hj : j = v.1
    · simp only [hj, ↓reduceIte]
      have hnd : asc.Nodup :=
        (List.nodup_finRange (sizes j)).map fun i₁ i₂ h ↦ by
          cases h; rfl
      have hmem : v ∈ asc := by
        rcases v with ⟨jv, iv⟩
        dsimp only at hj
        subst hj
        exact List.mem_map.mpr ⟨iv, List.mem_finRange iv, rfl⟩
      exact List.count_eq_one_of_mem hnd hmem
    · simp only [hj, ↓reduceIte]
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
      exact hj (congrArg Sigma.fst hi)
  by_cases hp : p = pathFirstPos j
  · simp only [hp, ↓reduceIte, hcount_asc]
  · simp only [hp, ↓reduceIte, hcount_rev, hcount_asc]

/-- Every vertex of `LayerVertex L sizes` appears exactly twice in `repairedLayerWord hL sizes`. -/
theorem count_repairedLayerWord {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ)
    (v : LayerVertex L sizes) :
    (repairedLayerWord hL sizes).count v = 2 := by
  unfold repairedLayerWord
  have hflat : ∀ (ls : List (List (LayerVertex L sizes))),
      ls.flatten.count v = (ls.map fun l ↦ l.count v).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls ih => simp [List.count_append, ih]
  rw [hflat, List.map_map]
  have hmap :
      ((List.finRange (2 * L)).map
        ((fun l : List (LayerVertex L sizes) ↦ l.count v) ∘ fun p : Fin (2 * L) ↦
          layerBlock hL sizes p.val)) =
      (pathWord L).map (fun j ↦ if j = v.1 then 1 else 0) := by
    apply List.ext_getElem
    · simp [length_pathWord (n := L) (by omega)]
    · intro idx h1 h2
      simp only [List.length_map, List.length_finRange] at h1
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange,
        getElem_pathWord (n := L) (by omega) h1]
      exact count_layerBlock hL sizes idx v
  rw [hmap]
  have hsum : ∀ (w : List (Fin L)),
      (w.map fun j ↦ if j = v.1 then 1 else 0).sum = w.count v.1 := by
    intro w
    induction w with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
  rw [hsum, count_pathWord hL v.1]

private lemma wordProj_finRange_pair {m : ℕ} (a b : Fin m) (hab : a.val < b.val) :
    wordProj ({a, b} : Finset (Fin m)) (List.finRange m) = [a, b] := by
  have hsub : ∀ (k : ℕ) (hk : k ≤ m),
      wordProj ({a, b} : Finset (Fin m))
        ((List.finRange k).map fun i ↦ (⟨i.val, by have := i.isLt; omega⟩ : Fin m)) =
      (if a.val < k then [a] else []) ++ (if b.val < k then [b] else []) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map (Fin.castLE (Nat.le_succ k)) ++ [⟨k, Nat.lt_succ_self k⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_finRange] at h1
          simp only [List.getElem_finRange]
          by_cases hlt : idx < k
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hsub0 : idx - ((List.finRange k).map (Fin.castLE (Nat.le_succ k))).length = 0 := by
              simp; omega
            simp only [hsub0, List.getElem_singleton]
            exact Fin.ext (by simp only [Fin.val_cast]; omega)
      rw [hfr, List.map_append, wordProj_append, List.map_map]
      have hleft :
          ((List.finRange k).map ((fun i : Fin (k + 1) ↦ (⟨i.val, by omega⟩ : Fin m)) ∘
            Fin.castLE (Nat.le_succ k))) =
          (List.finRange k).map fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin m) := rfl
      rw [hleft, ih (by omega)]
      simp only [List.map_cons, List.map_nil]
      let x : Fin m := ⟨k, by omega⟩
      by_cases hxa : x = a
      · have hmem : x ∈ ({a, b} : Finset (Fin m)) := by simp [hxa]
        rw [wordProj_cons_of_mem hmem, wordProj_nil, hxa]
        have hak : a.val = k := congrArg Fin.val hxa.symm
        split_ifs <;> simp <;> omega
      · by_cases hxb : x = b
        · have hmem : x ∈ ({a, b} : Finset (Fin m)) := by simp [hxb]
          rw [wordProj_cons_of_mem hmem, wordProj_nil, hxb]
          have hbk : b.val = k := congrArg Fin.val hxb.symm
          split_ifs <;> simp <;> omega
        · have hnot : x ∉ ({a, b} : Finset (Fin m)) := by simp [hxa, hxb]
          rw [wordProj_cons_of_not_mem hnot, wordProj_nil]
          have hne_a : a.val ≠ k := fun h ↦ hxa (Fin.ext h.symm)
          have hne_b : b.val ≠ k := fun h ↦ hxb (Fin.ext h.symm)
          split_ifs <;> simp <;> omega
  have hfull := hsub m le_rfl
  have hid : ((List.finRange m).map fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin m)) =
      List.finRange m := by
    apply List.ext_getElem <;> simp
  rw [hid] at hfull
  rw [hfull]
  have ha := a.isLt
  have hb := b.isLt
  simp [ha, hb]

private lemma wordProj_reverse {V : Type*} [DecidableEq V] (S : Finset V) (w : List V) :
    wordProj S w.reverse = (wordProj S w).reverse := by
  induction w with
  | nil => simp
  | cons a as ih =>
    rw [List.reverse_cons, wordProj_append, ih]
    by_cases ha : a ∈ S
    · rw [wordProj_cons_of_mem ha, wordProj_cons_of_mem ha, wordProj_nil, List.reverse_cons]
    · rw [wordProj_cons_of_not_mem ha, wordProj_cons_of_not_mem ha, wordProj_nil, List.append_nil]

private lemma wordProj_eq_nil_of_disjoint {V : Type*} [DecidableEq V] {S : Finset V}
    {l : List V} (hdisj : ∀ y ∈ l, y ∉ S) :
    wordProj S l = [] := by
  induction l with
  | nil => exact wordProj_nil S
  | cons a as ih =>
    rw [wordProj_cons_of_not_mem (hdisj a List.mem_cons_self)]
    exact ih (fun y hy ↦ hdisj y (List.mem_cons_of_mem a hy))

private lemma wordProj_singleton_eq_of_mem {V : Type*} [DecidableEq V] {S : Finset V}
    {l : List V} (hnd : l.Nodup) {x : V} (hx : x ∈ l) (hxS : x ∈ S)
    (honly : ∀ y ∈ l, y ∈ S → y = x) :
    wordProj S l = [x] := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxas
    · rw [wordProj_cons_of_mem hxS]
      have hrest : wordProj S as = [] :=
        wordProj_eq_nil_of_disjoint fun y hy hyS ↦
          hnd.1 (honly y (List.mem_cons_of_mem x hy) hyS ▸ hy)
      rw [hrest]
    · have ha_not : a ∉ S := fun haS ↦ hnd.1 (honly a List.mem_cons_self haS ▸ hxas)
      rw [wordProj_cons_of_not_mem ha_not]
      exact ih hnd.2 hxas (fun y hy hyS ↦ honly y (List.mem_cons_of_mem a hy) hyS)

private lemma wordProj_map_sigma {L : ℕ} {sizes : Fin L → ℕ} (j : Fin L)
    (a b : Fin (sizes j)) (hab : a.val < b.val) :
    wordProj ({⟨j, a⟩, ⟨j, b⟩} : Finset (LayerVertex L sizes))
      ((List.finRange (sizes j)).map fun i ↦ (⟨j, i⟩ : LayerVertex L sizes)) =
    [⟨j, a⟩, ⟨j, b⟩] := by
  have hcomm : ∀ l : List (Fin (sizes j)),
      wordProj ({⟨j, a⟩, ⟨j, b⟩} : Finset (LayerVertex L sizes))
        (l.map fun i ↦ (⟨j, i⟩ : LayerVertex L sizes)) =
      (wordProj ({a, b} : Finset (Fin (sizes j))) l).map fun i ↦ ⟨j, i⟩ := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons]
      by_cases hx : x ∈ ({a, b} : Finset (Fin (sizes j)))
      · have hx' : (⟨j, x⟩ : LayerVertex L sizes) ∈ ({⟨j, a⟩, ⟨j, b⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        rw [wordProj_cons_of_mem hx', wordProj_cons_of_mem hx, List.map_cons, ih]
      · have hx' : (⟨j, x⟩ : LayerVertex L sizes) ∉ ({⟨j, a⟩, ⟨j, b⟩} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          exact ⟨fun h ↦ hx.1 (by cases h; rfl), fun h ↦ hx.2 (by cases h; rfl)⟩
        rw [wordProj_cons_of_not_mem hx', wordProj_cons_of_not_mem hx, ih]
  rw [hcomm, wordProj_finRange_pair a b hab]
  rfl

/-- Exact adjacency characterization of `wordGraph (repairedLayerWord hL sizes)`:
two vertices are adjacent if and only if they lie in adjacent layers (`|u.1 - v.1| = 1`). -/
theorem wordGraph_repairedLayerWord_adj_iff {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ)
    (u v : LayerVertex L sizes) :
    (wordGraph (repairedLayerWord hL sizes)).Adj u v ↔
      u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rw [wordGraph_adj_iff]
  have hu_mem_w : u ∈ repairedLayerWord hL sizes :=
    List.count_pos_iff.mp (by rw [count_repairedLayerWord hL]; omega)
  have hv_mem_w : v ∈ repairedLayerWord hL sizes :=
    List.count_pos_iff.mp (by rw [count_repairedLayerWord hL]; omega)
  by_cases hsame : u.1 = v.1
  · constructor
    · intro halt
      exfalso
      have huv : u ≠ v := (SimpleGraph.alternatesIn_def _ _ _).mp halt |>.1
      rw [alternatesIn_iff_alternatesIn_wordProj _ huv hu_mem_w hv_mem_w] at halt
      rcases u with ⟨j, iu⟩
      rcases v with ⟨jv, iv⟩
      dsimp only at hsame
      subst hsame
      have hne_i : iu ≠ iv := fun h ↦ huv (by subst h; rfl)
      have hproj_block : ∀ (p : Fin (2 * L)),
          wordProj ({⟨j, iu⟩, ⟨j, iv⟩} : Finset (LayerVertex L sizes))
            (layerBlock hL sizes p.val) =
          if p.val = pathFirstPos j then
            if iu.val < iv.val then [⟨j, iu⟩, ⟨j, iv⟩] else [⟨j, iv⟩, ⟨j, iu⟩]
          else if p.val = pathSecondPos j then
            if iu.val < iv.val then [⟨j, iv⟩, ⟨j, iu⟩] else [⟨j, iu⟩, ⟨j, iv⟩]
          else [] := by
        intro p
        have hlb : ∀ (q : ℕ) (j0 : Fin L), pathLetter (n := L) (by omega) q = j0 →
            layerBlock hL sizes q =
              if q = pathFirstPos j0 then
                (List.finRange (sizes j0)).map fun i ↦ (⟨j0, i⟩ : LayerVertex L sizes)
              else
                ((List.finRange (sizes j0)).map fun i ↦ (⟨j0, i⟩ : LayerVertex L sizes)).reverse :=
          fun q j0 hpl ↦ by unfold layerBlock; dsimp only; subst hpl; rfl
        by_cases hp1 : p.val = pathFirstPos j
        · have hpl : pathLetter (n := L) (by omega) p.val = j :=
            (pathLetter_eq_iff hL p.isLt j).mpr (Or.inl hp1)
          rw [hlb p.val j hpl]
          simp only [hp1, ↓reduceIte]
          by_cases hlt : iu.val < iv.val
          · simp only [hlt, ↓reduceIte]; exact wordProj_map_sigma j iu iv hlt
          · simp only [hlt, ↓reduceIte]
            have hgt : iv.val < iu.val := by
              have : iu.val ≠ iv.val := fun h ↦ hne_i (Fin.ext h)
              omega
            have hset : ({⟨j, iu⟩, ⟨j, iv⟩} : Finset (LayerVertex L sizes)) = {⟨j, iv⟩, ⟨j, iu⟩} :=
              Finset.pair_comm _ _
            rw [hset]
            exact wordProj_map_sigma j iv iu hgt
        · by_cases hp2 : p.val = pathSecondPos j
          · have hpl : pathLetter (n := L) (by omega) p.val = j :=
              (pathLetter_eq_iff hL p.isLt j).mpr (Or.inr hp2)
            rw [hlb p.val j hpl]
            have hne12 : pathSecondPos j ≠ pathFirstPos j := by
              have := pathFirstPos_lt_pathSecondPos hL j; omega
            simp only [hp2, hne12, ↓reduceIte]
            rw [wordProj_reverse]
            by_cases hlt : iu.val < iv.val
            · simp only [hlt, ↓reduceIte]; rw [wordProj_map_sigma j iu iv hlt]; rfl
            · simp only [hlt, ↓reduceIte]
              have hgt : iv.val < iu.val := by
                have : iu.val ≠ iv.val := fun h ↦ hne_i (Fin.ext h)
                omega
              have hset : ({⟨j, iu⟩, ⟨j, iv⟩} : Finset (LayerVertex L sizes)) =
                  {⟨j, iv⟩, ⟨j, iu⟩} := Finset.pair_comm _ _
              rw [hset, wordProj_map_sigma j iv iu hgt]; rfl
          · have hne_j : pathLetter (n := L) (by omega) p.val ≠ j := by
              intro heq
              rcases (pathLetter_eq_iff hL p.isLt j).mp heq with h1 | h2
              · exact hp1 h1
              · exact hp2 h2
            simp only [hp1, hp2, ↓reduceIte]
            apply wordProj_eq_nil_of_disjoint
            intro y hy hyS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
            have hy1 : y.1 = pathLetter (n := L) (by omega) p.val := by
              unfold layerBlock at hy; dsimp only at hy
              split_ifs at hy
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; rfl
              · rw [List.mem_reverse] at hy
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; rfl
            rcases hyS with rfl | rfl <;> exact hne_j hy1.symm
      have hproj : wordProj ({⟨j, iu⟩, ⟨j, iv⟩} : Finset (LayerVertex L sizes))
            (repairedLayerWord hL sizes) =
          if iu.val < iv.val then [⟨j, iu⟩, ⟨j, iv⟩, ⟨j, iv⟩, ⟨j, iu⟩]
          else [⟨j, iv⟩, ⟨j, iu⟩, ⟨j, iu⟩, ⟨j, iv⟩] := by
        unfold repairedLayerWord
        rw [wordProj_flatten, List.map_map]
        have hlt1 : pathFirstPos j < pathSecondPos j := pathFirstPos_lt_pathSecondPos hL j
        have hlt2 : pathSecondPos j < 2 * L := pathSecondPos_lt hL j
        have hflat_two : ∀ (A B : List (LayerVertex L sizes)) (k : ℕ) (hk : k ≤ 2 * L),
            ((List.finRange k).map fun p ↦
              if p.val = pathFirstPos j then A
              else if p.val = pathSecondPos j then B else []).flatten =
            (if pathFirstPos j < k then A else []) ++ (if pathSecondPos j < k then B else []) := by
          intro A B k hk
          induction k with
          | zero => simp
          | succ k ih =>
            have hfr : List.finRange (k + 1) =
                (List.finRange k).map (Fin.castLE (Nat.le_succ k)) ++
                  [⟨k, Nat.lt_succ_self k⟩] := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                simp only [List.length_finRange] at h1
                simp only [List.getElem_finRange]
                by_cases hlt : idx < k
                · rw [List.getElem_append_left (by simp [hlt])]; simp
                · rw [List.getElem_append_right (by simp; omega)]
                  have hsub0 : idx - ((List.finRange k).map
                      (Fin.castLE (Nat.le_succ k))).length = 0 := by simp; omega
                  simp only [hsub0, List.getElem_singleton]
                  exact Fin.ext (by simp only [Fin.val_cast]; omega)
            rw [hfr, List.map_append, List.flatten_append, List.map_map]
            have hleft :
                ((List.finRange k).map
                  ((fun p : Fin (k + 1) ↦ if p.val = pathFirstPos j then A
                    else if p.val = pathSecondPos j then B else []) ∘
                    Fin.castLE (Nat.le_succ k))).flatten =
                ((List.finRange k).map fun p : Fin k ↦ if p.val = pathFirstPos j then A
                  else if p.val = pathSecondPos j then B else []).flatten := rfl
            rw [hleft, ih (by omega)]
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil]
            by_cases hk1 : k = pathFirstPos j
            · subst hk1; split_ifs <;> simp <;> omega
            · by_cases hk2 : k = pathSecondPos j
              · subst hk2; split_ifs <;> simp <;> omega
              · split_ifs <;> simp <;> omega
        have hrew :
            ((List.finRange (2 * L)).map
              ((fun l ↦ wordProj ({⟨j, iu⟩, ⟨j, iv⟩} : Finset (LayerVertex L sizes)) l) ∘
                fun p : Fin (2 * L) ↦ layerBlock hL sizes p.val)) =
            (List.finRange (2 * L)).map fun p ↦
              if p.val = pathFirstPos j then
                (if iu.val < iv.val then [⟨j, iu⟩, ⟨j, iv⟩] else [⟨j, iv⟩, ⟨j, iu⟩])
              else if p.val = pathSecondPos j then
                (if iu.val < iv.val then [⟨j, iv⟩, ⟨j, iu⟩] else [⟨j, iu⟩, ⟨j, iv⟩])
              else [] := by
          apply List.map_congr_left
          intro p _
          exact hproj_block p
        rw [hrew, hflat_two _ _ (2 * L) le_rfl]
        have h1 : pathFirstPos j < 2 * L := by omega
        simp only [h1, hlt2, ↓reduceIte]
        split_ifs <;> rfl
      rw [hproj] at halt
      rw [SimpleGraph.alternatesIn_def] at halt
      split_ifs at halt
      · obtain ⟨k, hk, hk1, hk2, _⟩ := halt.2.2.2.2 1 2 (by simp) (by simp) (by omega) rfl rfl
        omega
      · obtain ⟨k, hk, hk1, hk2, _⟩ := halt.2.2.2.1 1 2 (by simp) (by simp) (by omega) rfl rfl
        omega
    · intro h; omega
  · have huv : u ≠ v := fun h ↦ hsame (congrArg Sigma.fst h)
    have hproj_eq :
        wordProj ({u, v} : Finset (LayerVertex L sizes)) (repairedLayerWord hL sizes) =
        (wordProj ({u.1, v.1} : Finset (Fin L)) (pathWord L)).map
          (fun j ↦ if j = u.1 then u else v) := by
      unfold repairedLayerWord
      rw [wordProj_flatten, List.map_map]
      have hblock_eq : ∀ (p : Fin (2 * L)),
          wordProj ({u, v} : Finset (LayerVertex L sizes)) (layerBlock hL sizes p.val) =
          if pathLetter (n := L) (by omega) p.val = u.1 then [u]
          else if pathLetter (n := L) (by omega) p.val = v.1 then [v] else [] := by
        intro p
        unfold layerBlock; dsimp only
        set j : Fin L := pathLetter (n := L) (by omega) p.val
        set asc : List (LayerVertex L sizes) := (List.finRange (sizes j)).map fun i ↦ ⟨j, i⟩
        have hnd : asc.Nodup :=
          (List.nodup_finRange (sizes j)).map fun i₁ i₂ h ↦ by cases h; rfl
        by_cases hju : j = u.1
        · simp only [hju, ↓reduceIte]
          have hu_mem : u ∈ asc := by
            rcases u with ⟨ju, iu⟩; dsimp only at hju; subst hju
            exact List.mem_map.mpr ⟨iu, List.mem_finRange iu, rfl⟩
          have honly : ∀ y ∈ asc, y ∈ ({u, v} : Finset _) → y = u := by
            intro y hy hyS
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
            rcases hyS with h1 | h2
            · exact h1
            · exfalso; exact hsame (hju.symm.trans (congrArg Sigma.fst h2))
          split_ifs
          · exact wordProj_singleton_eq_of_mem hnd hu_mem (by simp) honly
          · rw [wordProj_reverse, wordProj_singleton_eq_of_mem hnd hu_mem (by simp) honly]; rfl
        · by_cases hjv : j = v.1
          · have hvu : v.1 ≠ u.1 := Ne.symm hsame
            simp only [hjv, hvu, ↓reduceIte]
            have hv_mem : v ∈ asc := by
              rcases v with ⟨jv, iv⟩; dsimp only at hjv; subst hjv
              exact List.mem_map.mpr ⟨iv, List.mem_finRange iv, rfl⟩
            have honly : ∀ y ∈ asc, y ∈ ({u, v} : Finset _) → y = v := by
              intro y hy hyS
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
              rcases hyS with h1 | h2
              · exfalso; exact hju (congrArg Sigma.fst h1)
              · exact h2
            by_cases hp1 : p.val = pathFirstPos v.1
            · simp only [hp1, ↓reduceIte]
              exact wordProj_singleton_eq_of_mem hnd hv_mem (by simp) honly
            · simp only [hp1, ↓reduceIte, wordProj_reverse]
              rw [wordProj_singleton_eq_of_mem hnd hv_mem (by simp) honly]; rfl
          · simp only [hju, hjv, ↓reduceIte]
            apply wordProj_eq_nil_of_disjoint
            intro y hy hyS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
            have hy1 : y.1 = j := by
              split_ifs at hy
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; rfl
              · rw [List.mem_reverse] at hy
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; rfl
            rcases hyS with rfl | rfl
            · exact hju hy1.symm
            · exact hjv hy1.symm
      have hpath_flat : ∀ (w : List (Fin L)),
          (w.map fun j ↦ if j = u.1 then [u] else if j = v.1 then [v] else []).flatten =
          (wordProj ({u.1, v.1} : Finset (Fin L)) w).map (fun j ↦ if j = u.1 then u else v) := by
        intro w
        induction w with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.flatten_cons]
          by_cases hau : a = u.1
          · have hmem : a ∈ ({u.1, v.1} : Finset (Fin L)) := by simp [hau]
            rw [wordProj_cons_of_mem hmem, List.map_cons, ih]
            simp only [hau, ↓reduceIte]; rfl
          · by_cases hav : a = v.1
            · have hmem : a ∈ ({u.1, v.1} : Finset (Fin L)) := by simp [hav]
              have hvu : v.1 ≠ u.1 := Ne.symm hsame
              rw [wordProj_cons_of_mem hmem, List.map_cons, ih]
              simp only [hav, hvu, ↓reduceIte]; rfl
            · have hnot : a ∉ ({u.1, v.1} : Finset (Fin L)) := by simp [hau, hav]
              rw [wordProj_cons_of_not_mem hnot, ih]
              simp only [hau, hav, ↓reduceIte, List.nil_append]
      rw [← hpath_flat (pathWord L)]
      congr 1
      apply List.ext_getElem
      · simp [length_pathWord (n := L) (by omega)]
      · intro idx h1 h2
        simp only [List.length_map, List.length_finRange] at h1
        simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange,
          getElem_pathWord (n := L) (by omega) h1]
        exact hblock_eq ⟨idx, h1⟩
    have hu1_mem : u.1 ∈ pathWord L :=
      List.count_pos_iff.mp (by rw [count_pathWord hL]; omega)
    have hv1_mem : v.1 ∈ pathWord L :=
      List.count_pos_iff.mp (by rw [count_pathWord hL]; omega)
    have hstep : SimpleGraph.AlternatesIn (repairedLayerWord hL sizes) u v ↔
        SimpleGraph.AlternatesIn (pathWord L) u.1 v.1 := by
      rw [alternatesIn_iff_alternatesIn_wordProj _ huv hu_mem_w hv_mem_w,
        alternatesIn_iff_alternatesIn_wordProj (pathWord L) hsame hu1_mem hv1_mem, hproj_eq]
      let f : Fin L → LayerVertex L sizes := fun j ↦ if j = u.1 then u else v
      have hfu : f u.1 = u := by simp [f]
      have hfv : f v.1 = v := by simp [f, Ne.symm hsame]
      have hmem_p : ∀ x ∈ wordProj ({u.1, v.1} : Finset (Fin L)) (pathWord L),
          x = u.1 ∨ x = v.1 := fun x hx ↦ by
        have := (mem_wordProj_iff.mp hx).2
        simpa using this
      have hmap_alt := alternatesIn_map_iff (f := f) (a := u.1) (b := v.1)
        hmem_p (by rw [hfu, hfv]; exact huv)
      simpa [hfu, hfv] using hmap_alt
    rw [hstep]
    have hpath := congrFun (congrFun (congrArg SimpleGraph.Adj
      (wordGraph_pathWord_eq_pathGraph hL)) u.1) v.1
    rw [wordGraph_adj_iff, SimpleGraph.pathGraph_adj] at hpath
    exact Eq.to_iff hpath

/-- Every vertex of `LayerVertex L sizes` appears in `wordPow (repairedLayerWord hL sizes) k`
(`L ≥ 2, k ≥ 1`). -/
theorem repairedLayerWord_pow_represents {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k)
    (sizes : Fin L → ℕ) :
    (wordGraph (wordPow (repairedLayerWord hL sizes) k)).Represents
      (wordPow (repairedLayerWord hL sizes) k) :=
  wordGraph_represents fun v ↦
    (mem_wordPow_iff hk).mpr (List.count_pos_iff.mp (by rw [count_repairedLayerWord hL]; omega))

/-- **Lemma 10 (repaired)**:
In `wordTemporalGraph (repairedLayerWord hL sizes)` (`L ≥ 2`, arbitrary layer sizes), no pair of
vertices in non-adjacent layers (including pairs in the same layer) is adjacent in any timestep
snapshot `t`. -/
theorem layer_graph_avoids_fake_edges {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ)
    {u v : LayerVertex L sizes}
    (hne1 : u.1.val + 1 ≠ v.1.val) (hne2 : v.1.val + 1 ≠ u.1.val)
    (t : Fin (wordTemporalGraph (repairedLayerWord hL sizes)).lifetime) :
    ¬ ((wordTemporalGraph (repairedLayerWord hL sizes)).snapshot t).Adj u v := by
  intro hadj
  rw [wordTemporalGraph_snapshot_adj_iff, wordGraph_repairedLayerWord_adj_iff hL] at hadj
  rcases hadj.1 with h1 | h2
  · exact hne1 h1
  · exact hne2 h2

/-- **Lemma 11 (repaired)**:
In `wordTemporalGraph (repairedLayerWord hL sizes)` (`L ≥ 2`, arbitrary layer sizes), every pair
of vertices in adjacent layers (`|u.1 - v.1| = 1`) is adjacent in at least one timestep snapshot.
-/
theorem layer_graph_has_real_edges {L : ℕ} (hL : 2 ≤ L) (sizes : Fin L → ℕ)
    {u v : LayerVertex L sizes}
    (hadj : u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) :
    ∃ t : Fin (wordTemporalGraph (repairedLayerWord hL sizes)).lifetime,
      ((wordTemporalGraph (repairedLayerWord hL sizes)).snapshot t).Adj u v := by
  have hmem : u ∈ (timestepFactors (repairedLayerWord hL sizes)).flatten := by
    rw [flatten_timestepFactors]
    exact List.count_pos_iff.mp (by rw [count_repairedLayerWord hL]; omega)
  obtain ⟨f, hf, huf⟩ := List.mem_flatten.mp hmem
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
  refine ⟨⟨t, by rw [lifetime_wordTemporalGraph]; exact ht⟩, ?_⟩
  rw [wordTemporalGraph_snapshot_adj_iff, wordGraph_repairedLayerWord_adj_iff hL]
  exact ⟨hadj, Or.inl huf⟩

/-- **Corollary 5 (repaired)**:
For every `L ≥ 2`, arbitrary layer sizes `sizes : Fin L → ℕ`, and every power `k ≥ 1`, a pair of
vertices `(u, v)` is active in some timestep of
`wordTemporalGraph (wordPow (repairedLayerWord hL sizes) k)` if and only if they lie in adjacent
layers (`u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val`). -/
theorem general_good_edge_behavior {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) (sizes : Fin L → ℕ)
    (u v : LayerVertex L sizes) :
    (∃ t : Fin (wordTemporalGraph (wordPow (repairedLayerWord hL sizes) k)).lifetime,
      ((wordTemporalGraph (wordPow (repairedLayerWord hL sizes) k)).snapshot t).Adj u v) ↔
    u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  have hunif : ∀ x y : LayerVertex L sizes,
      (repairedLayerWord hL sizes).count x = (repairedLayerWord hL sizes).count y :=
    fun x y ↦ by rw [count_repairedLayerWord hL, count_repairedLayerWord hL]
  have hwg : wordGraph (wordPow (repairedLayerWord hL sizes) k) =
      wordGraph (repairedLayerWord hL sizes) :=
    wordGraph_wordPow_eq hk hunif
  constructor
  · rintro ⟨t, hadj⟩
    rw [wordTemporalGraph_snapshot_adj_iff, hwg, wordGraph_repairedLayerWord_adj_iff hL] at hadj
    exact hadj.1
  · intro hadj
    have hmem : u ∈ (timestepFactors (wordPow (repairedLayerWord hL sizes) k)).flatten := by
      rw [flatten_timestepFactors]
      exact (mem_wordPow_iff hk).mpr
        (List.count_pos_iff.mp (by rw [count_repairedLayerWord hL]; omega))
    obtain ⟨f, hf, huf⟩ := List.mem_flatten.mp hmem
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hf
    refine ⟨⟨t, by rw [lifetime_wordTemporalGraph]; exact ht⟩, ?_⟩
    rw [wordTemporalGraph_snapshot_adj_iff, hwg, wordGraph_repairedLayerWord_adj_iff hL]
    exact ⟨hadj, Or.inl huf⟩

end LayerGraphStatic

end Papers.arxiv_2502_07496
