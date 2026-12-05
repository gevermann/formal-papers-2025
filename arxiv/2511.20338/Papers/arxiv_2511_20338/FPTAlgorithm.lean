module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.Defs
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Parameterised Dynamic Programming for Bipartite Temporal Colourings

Formalizes the combinatorial structure and dynamic-programming correctness of Section 5
(`main.tex:437–575`) of *Maintaining Bipartite Colourings on Temporal Graphs on a Budget*
(`arXiv:2511.20338`):

* Canonical bijection `bipartiteColoringEquiv : H.Coloring Bool ≃ (H.ConnectedComponent → Bool)`
  and the exact count `|φ₂(H)| = 2 ^ |Components(H)| ≤ 2 ^ k` (`main.tex:441`).
* Exact dynamic-programming table `B[ψ, t]` (`dpTable`, `main.tex:451–455`), recurrence
  characterization (**Lemma 4**, `lem:table_B`, `main.tex:478–487`), and prefix-cost optimality
  invariant.
* Optimal temporal cost extraction (`minDP`, **Algorithm 1** / **Theorem 3**, `thm:fpt`,
  `main.tex:489–535`) proved equal to `𝒢.minCost Bool`.
* Backtracking reconstruction (`reconstructDP`, **Algorithm 2** / **Proposition 2**,
  `prop:getting_the_colouring_from_b`, `main.tex:540–574`) proved proper and minimum-cost.

The matching uniform Word-RAM implementations with explicit instruction-count bounds
`O((n + |E|) 2^k)`, `O(n 2^k)`, and `O(T |E| 2^k + n T 2^(2k))` live in
`Papers.arxiv_2511_20338.FPTWordRAM`.

## Main definitions

* `Papers.arxiv_2511_20338.bipartiteColoringEquiv`
* `Papers.arxiv_2511_20338.properColoringsFinset`
* `Papers.arxiv_2511_20338.dpTable`
* `Papers.arxiv_2511_20338.minDP`
* `Papers.arxiv_2511_20338.reconstructDP`

## Main results

* `Papers.arxiv_2511_20338.card_properColoringsFinset`
* `Papers.arxiv_2511_20338.card_properColoringsFinset_le`
* `Papers.arxiv_2511_20338.dpTable_le_prefixCost`
* `Papers.arxiv_2511_20338.exists_prefix_cost_eq_dpTable`
* `Papers.arxiv_2511_20338.minDP_eq_minCost`
* `Papers.arxiv_2511_20338.cost_reconstructDP_eq_minCost`
* `Papers.arxiv_2511_20338.reconstructDP_isMinCost`
-/

public section

namespace Papers.arxiv_2511_20338

universe u

/-! ### Bipartite `2`-Colouring Count (`|φ₂(H)| = 2 ^ |Components(H)| ≤ 2 ^ k`) -/

/-- Canonical bijection between all proper `2`-colourings of a bipartite graph `H` and Boolean
flip choices on its connected components (`main.tex:441`). -/
def bipartiteColoringEquiv {V : Type u} (H : SimpleGraph V) (φ : H.Coloring Bool) :
    H.Coloring Bool ≃ (H.ConnectedComponent → Bool) where
  toFun ψ K :=
    K.lift (fun v => xor (ψ v) (φ v)) fun u v w hpath => by
      clear hpath
      induction w with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        have hψ : ψ a ≠ ψ b := ψ.valid hadj
        have hφ : φ a ≠ φ b := φ.valid hadj
        have hstep : xor (ψ a) (φ a) = xor (ψ b) (φ b) := by
          cases ha : ψ a <;> cases hb : ψ b <;> cases hc : φ a <;> cases hd : φ b <;> simp_all
        exact hstep.trans ih
  invFun f :=
    SimpleGraph.Coloring.mk (fun v => xor (φ v) (f (H.connectedComponentMk v))) fun {u v} huv => by
      have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
      have hφ : φ u ≠ φ v := φ.valid huv
      rw [hcomp]
      cases ha : φ u <;> cases hb : φ v <;> cases f (H.connectedComponentMk v) <;> simp_all
  left_inv ψ := by
    ext v
    change xor (φ v) (xor (ψ v) (φ v)) = ψ v
    cases ψ v <;> cases φ v <;> decide
  right_inv f := by
    funext K
    refine K.ind fun v => ?_
    change xor (xor (φ v) (f (H.connectedComponentMk v))) (φ v) = f (H.connectedComponentMk v)
    cases φ v <;> cases f (H.connectedComponentMk v) <;> decide

/-- The finset `φ₂(H)` of all proper Boolean `2`-colourings of a finite graph `H`. -/
def properColoringsFinset {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : Finset (V → Bool) :=
  Finset.univ.filter fun c : V → Bool => ∀ u v : V, H.Adj u v → c u ≠ c v

/-- Membership characterization for `properColoringsFinset`. -/
theorem mem_properColoringsFinset_iff {V : Type u} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool} :
    c ∈ properColoringsFinset H ↔ ∀ u v : V, H.Adj u v → c u ≠ c v := by
  simp [properColoringsFinset]

/-- Equivalence between `H.Coloring Bool` and `{c // c ∈ properColoringsFinset H}`. -/
def coloringEquivProperFinset {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    H.Coloring Bool ≃ {c // c ∈ properColoringsFinset H} where
  toFun ψ := ⟨fun v => ψ v, mem_properColoringsFinset_iff.mpr fun _ _ huv => ψ.valid huv⟩
  invFun c := SimpleGraph.Coloring.mk c.1 fun {u v} huv =>
    (mem_properColoringsFinset_iff.mp c.2) u v huv
  left_inv _ := by ext _; rfl
  right_inv _ := rfl

/-- `properColoringsFinset H` is nonempty iff `H` is bipartite. -/
theorem properColoringsFinset_nonempty_iff {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (properColoringsFinset H).Nonempty ↔ H.IsBipartite := by
  rw [isBipartite_iff_nonempty_coloring_bool]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨(coloringEquivProperFinset H).symm ⟨c, hc⟩⟩
  · rintro ⟨ψ⟩
    exact ⟨fun v => ψ v, (coloringEquivProperFinset H ψ).2⟩

/-- Exact cardinality formula `|φ₂(H)| = 2 ^ |Components(H)|` for any finite bipartite graph `H`
(`main.tex:441`). -/
theorem card_properColoringsFinset {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [Fintype H.ConnectedComponent] (hBip : H.IsBipartite) :
    (properColoringsFinset H).card = 2 ^ Fintype.card H.ConnectedComponent := by
  classical
  obtain ⟨φ⟩ := isBipartite_iff_nonempty_coloring_bool.mp hBip
  let e : {c // c ∈ properColoringsFinset H} ≃ (H.ConnectedComponent → Bool) :=
    (coloringEquivProperFinset H).symm.trans (bipartiteColoringEquiv H φ)
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

/-- Upper bound `|φ₂(H)| ≤ 2 ^ k` when `H` is bipartite with at most `k` connected components
(`main.tex:441`). -/
theorem card_properColoringsFinset_le {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] [Fintype H.ConnectedComponent] {k : ℕ}
    (hBip : H.IsBipartite) (hcomp : Fintype.card H.ConnectedComponent ≤ k) :
    (properColoringsFinset H).card ≤ 2 ^ k := by
  rw [card_properColoringsFinset H hBip]
  exact Nat.pow_le_pow_right (by decide) hcomp

/-! ### Dynamic-Programming Table `B[ψ, t]` (Lemma 4 & Algorithm 1) -/

/-- Recolouring cost of a temporal colouring sequence `c : Fin T → V → Bool` restricted to the
first `t + 1` snapshots `0, …, t`. -/
def prefixSeqCost {V : Type u} [Fintype V] {T : ℕ} (c : Fin T → V → Bool) (t : ℕ)
    (ht : t < T) : ℕ :=
  ∑ i : Fin t, hammingDist (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩)

/-- `prefixSeqCost` at `t = 0` is `0`. -/
theorem prefixSeqCost_zero {V : Type u} [Fintype V] {T : ℕ} (c : Fin T → V → Bool)
    (h0 : 0 < T) : prefixSeqCost c 0 h0 = 0 := by
  simp [prefixSeqCost]

/-- One-step recurrence for `prefixSeqCost`. -/
theorem prefixSeqCost_succ {V : Type u} [Fintype V] {T : ℕ} (c : Fin T → V → Bool)
    (t : ℕ) (ht : t + 1 < T) :
    prefixSeqCost c (t + 1) ht =
      prefixSeqCost c t (by omega) +
        hammingDist (c ⟨t, by omega⟩) (c ⟨t + 1, ht⟩) := by
  simp only [prefixSeqCost, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]

/-- For `T > 0`, `prefixSeqCost` at the last snapshot `T - 1` equals `seqCost`. -/
theorem prefixSeqCost_last {V : Type u} [Fintype V] {T : ℕ} (c : Fin T → V → Bool)
    (hT : 0 < T) : prefixSeqCost c (T - 1) (by omega) = seqCost c := by
  rw [prefixSeqCost, seqCost_eq_sum]

/-- Dynamic-programming table `B[ψ, t]` of Section 5 (`main.tex:451–455`, Algorithm 1): minimum
recolouring cost of a proper temporal sequence `2`-colouring on snapshots `0, …, t` ending with
colouring `ψ` at snapshot `t`. -/
def dpTable {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} (𝒢 : TemporalGraph V T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite) :
    ∀ (t : ℕ) (_ : t < T), (V → Bool) → ℕ
  | 0, _, _ => 0
  | t + 1, ht, ψ =>
    let prev := properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)
    have hne : prev.Nonempty :=
      (properColoringsFinset_nonempty_iff _).mpr
        ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩)
    prev.inf' hne fun ψ' => dpTable 𝒢 hBip t (by omega) ψ' + hammingDist ψ' ψ

/-- Base case `B[ψ, 0] = 0` (`main.tex:452`). -/
theorem dpTable_zero {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} (𝒢 : TemporalGraph V T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite) (h0 : 0 < T)
    (ψ : V → Bool) :
    dpTable 𝒢 hBip 0 h0 ψ = 0 := by
  rfl

/-- Recurrence relation for `B[ψ, t + 1]` (**Lemma 4**, `lem:table_B`, `main.tex:455, 478–487`). -/
theorem dpTable_succ {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} (𝒢 : TemporalGraph V T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψ : V → Bool) :
    dpTable 𝒢 hBip (t + 1) ht ψ =
      (properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)).inf'
        ((properColoringsFinset_nonempty_iff _).mpr
          ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩))
        fun ψ' => dpTable 𝒢 hBip t (by omega) ψ' + hammingDist ψ' ψ := by
  rfl

/-- Lower bound of the DP invariant: every proper temporal sequence `2`-colouring ending at `ψ`
at snapshot `t` incurs prefix cost at least `dpTable 𝒢 hBip t ht ψ`. -/
theorem dpTable_le_prefixCost {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (Ψ : TemporalColoring 𝒢 Bool) :
    ∀ (t : ℕ) (ht : t < T),
      dpTable 𝒢 hBip t ht (fun v => Ψ.color ⟨t, ht⟩ v) ≤
        prefixSeqCost (fun i v => Ψ.color i v) t ht
  | 0, _ => Nat.zero_le _
  | t + 1, ht => by
    rw [dpTable_succ, prefixSeqCost_succ]
    have hmem : (fun v => Ψ.color ⟨t, by omega⟩ v) ∈
        properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩) :=
      mem_properColoringsFinset_iff.mpr fun _ _ huv => (Ψ.color ⟨t, by omega⟩).valid huv
    have hinf := Finset.inf'_le
      (f := fun ψ' => dpTable 𝒢 hBip t (by omega) ψ' +
        hammingDist ψ' (fun v => Ψ.color ⟨t + 1, ht⟩ v)) hmem
    have ih := dpTable_le_prefixCost 𝒢 hBip Ψ t (by omega)
    exact hinf.trans (Nat.add_le_add_right ih _)

/-- Upper bound (attainability) of the DP invariant: for every `t < T` and every proper
`2`-colouring `ψ` of snapshot `t`, there is a proper prefix colouring on snapshots `0, …, t`
ending at `ψ` whose recolouring cost equals `dpTable 𝒢 hBip t ht ψ`. -/
theorem exists_prefix_cost_eq_dpTable {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite) :
    ∀ (t : ℕ) (ht : t < T) (ψ : V → Bool),
      ψ ∈ properColoringsFinset (𝒢.snapshot ⟨t, ht⟩) →
      ∃ c : Fin (t + 1) → V → Bool,
        (∀ i : Fin (t + 1), c i ∈ properColoringsFinset (𝒢.snapshot ⟨i.1, by omega⟩)) ∧
        c ⟨t, Nat.lt_succ_self t⟩ = ψ ∧
        seqCost c = dpTable 𝒢 hBip t ht ψ
  | 0, ht, ψ, hψ => by
    refine ⟨fun _ => ψ, fun i => ?_, rfl, ?_⟩
    · have hi : i.1 = 0 := by omega
      have hfin : (⟨i.1, by omega⟩ : Fin T) = ⟨0, ht⟩ := Fin.ext hi
      rw [hfin]
      exact hψ
    · rw [seqCost_one, dpTable_zero]
  | t + 1, ht, ψ, hψ => by
    let prev := properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)
    have hne : prev.Nonempty :=
      (properColoringsFinset_nonempty_iff _).mpr
        ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩)
    obtain ⟨ψ', hψ'_mem, hψ'_min⟩ := Finset.exists_mem_eq_inf' hne
      fun φ => dpTable 𝒢 hBip t (by omega) φ + hammingDist φ ψ
    obtain ⟨cPrev, hPrev_prop, hPrev_last, hPrev_cost⟩ :=
      exists_prefix_cost_eq_dpTable 𝒢 hBip t (by omega) ψ' hψ'_mem
    let c : Fin (t + 2) → V → Bool := fun i =>
      if hi : i.1 < t + 1 then cPrev ⟨i.1, hi⟩ else ψ
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i
      dsimp only [c]
      split_ifs with hi
      · exact hPrev_prop ⟨i.1, hi⟩
      · have hti : i.1 = t + 1 := by omega
        have hfin : (⟨i.1, by omega⟩ : Fin T) = ⟨t + 1, ht⟩ := Fin.ext hti
        rw [hfin]
        exact hψ
    · simp [c]
    · rw [dpTable_succ, hψ'_min, ← hPrev_cost, seqCost_eq_sum, seqCost_eq_sum]
      change (∑ i : Fin (t + 1),
        hammingDist (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩)) = _
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : i.1 < t + 1 := by omega
        have h2 : i.1 + 1 < t + 1 := by omega
        simp only [c, Fin.val_castSucc, h1, h2, ↓reduceDIte]
      · simp only [Fin.val_last, c, Nat.lt_succ_self, ↓reduceDIte, lt_self_iff_false, hPrev_last]

/-! ### Minimum Cost (`minDP`, Algorithm 1) and Backtracking (`reconstructDP`, Algorithm 2) -/

/-- Minimum temporal recolouring cost extracted from the final column of `dpTable`
(**Algorithm 1** / **Theorem 3**, `thm:fpt`, `main.tex:533`). -/
def minDP {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} (𝒢 : TemporalGraph V T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite) (hT : 0 < T) : ℕ :=
  (properColoringsFinset (𝒢.snapshot ⟨T - 1, by omega⟩)).inf'
    ((properColoringsFinset_nonempty_iff _).mpr
      ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨T - 1, by omega⟩))
    (dpTable 𝒢 hBip (T - 1) (by omega))

/-- **Theorem 3 (`thm:fpt`, exact optimality of Algorithm 1, `main.tex:527–535`)**: `minDP`
equals the exact minimum temporal recolouring cost `𝒢.minCost Bool`. -/
theorem minDP_eq_minCost {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ} (𝒢 : TemporalGraph V T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite) (hT : 0 < T) :
    minDP 𝒢 hBip hT = 𝒢.minCost Bool := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Ψ, hΨ, -⟩ :=
      𝒢.exists_temporalColoring_cost_eq_minCost (TemporalGraph.nonempty_temporalColoring_bool hBip)
    have hmem : (fun v => Ψ.color ⟨T - 1, by omega⟩ v) ∈
        properColoringsFinset (𝒢.snapshot ⟨T - 1, by omega⟩) :=
      mem_properColoringsFinset_iff.mpr fun _ _ huv => (Ψ.color ⟨T - 1, by omega⟩).valid huv
    have h1 := Finset.inf'_le (f := dpTable 𝒢 hBip (T - 1) (by omega)) hmem
    have h2 := dpTable_le_prefixCost 𝒢 hBip Ψ (T - 1) (by omega)
    rw [prefixSeqCost_last _ hT, ← TemporalColoring.cost_eq_seqCost, hΨ] at h2
    exact h1.trans h2
  · let lastCols := properColoringsFinset (𝒢.snapshot ⟨T - 1, by omega⟩)
    have hne : lastCols.Nonempty :=
      (properColoringsFinset_nonempty_iff _).mpr
        ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨T - 1, by omega⟩)
    obtain ⟨ψ, hψ_mem, hψ_min⟩ :=
      Finset.exists_mem_eq_inf' hne (dpTable 𝒢 hBip (T - 1) (by omega))
    obtain ⟨c, hc_prop, _, hc_cost⟩ :=
      exists_prefix_cost_eq_dpTable 𝒢 hBip (T - 1) (by omega) ψ hψ_mem
    let Ψ : TemporalColoring 𝒢 Bool :=
      ⟨fun i => SimpleGraph.Coloring.mk (c ⟨i.1, by omega⟩) fun {u v} huv =>
        (mem_properColoringsFinset_iff.mp (hc_prop ⟨i.1, by omega⟩)) u v huv⟩
    have hcost_eq : Ψ.cost = seqCost c := by
      rw [TemporalColoring.cost_eq_seqCost, seqCost_eq_sum, seqCost_eq_sum]
      have hlen : T - 1 = (T - 1 + 1) - 1 := by omega
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
      rfl
    have hle := TemporalGraph.minCost_le Ψ
    rw [hcost_eq, hc_cost, ← hψ_min] at hle
    exact hle

/-- Single backtracking step of Algorithm 2 (`alg:get_colour`, `main.tex:563–570`): given a
proper colouring `ψNext` at snapshot `t + 1`, select a proper colouring `ψPrev` of snapshot `t`
satisfying `B[ψPrev, t] + Cost(ψPrev, ψNext) = B[ψNext, t + 1]`. -/
noncomputable def dpPredecessor {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (t : ℕ) (ht : t + 1 < T) (ψNext : V → Bool) :
    {ψPrev : V → Bool //
      ψPrev ∈ properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩) ∧
      dpTable 𝒢 hBip t (by omega) ψPrev + hammingDist ψPrev ψNext =
        dpTable 𝒢 hBip (t + 1) ht ψNext} :=
  let prev := properColoringsFinset (𝒢.snapshot ⟨t, by omega⟩)
  have hne : prev.Nonempty :=
    (properColoringsFinset_nonempty_iff _).mpr
      ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨t, by omega⟩)
  have hex := Finset.exists_mem_eq_inf' hne
    fun φ => dpTable 𝒢 hBip t (by omega) φ + hammingDist φ ψNext
  ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.symm⟩

/-- Backward chain produced by Algorithm 2 (`alg:get_colour`, `main.tex:555–574`): computes the
reconstructed colouring at snapshot `t` by backtracking `T - 1 - t` steps from the optimal final
snapshot colouring. -/
noncomputable def backtrackAt {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) :
    ∀ (stepsBack : ℕ) (_ : stepsBack < T),
      {ψ : V → Bool //
        ψ ∈ properColoringsFinset (𝒢.snapshot ⟨T - 1 - stepsBack, by omega⟩)}
  | 0, _ =>
    let lastCols := properColoringsFinset (𝒢.snapshot ⟨T - 1, by omega⟩)
    have hne : lastCols.Nonempty :=
      (properColoringsFinset_nonempty_iff _).mpr
        ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨T - 1, by omega⟩)
    have hex := Finset.exists_mem_eq_inf' hne (dpTable 𝒢 hBip (T - 1) (by omega))
    ⟨hex.choose, by simpa using hex.choose_spec.1⟩
  | d + 1, hd =>
    let next := backtrackAt 𝒢 hBip hT d (by omega)
    let pred := dpPredecessor 𝒢 hBip (T - 1 - (d + 1)) (by omega) next.1
    ⟨pred.1, pred.2.1⟩

/-- **Algorithm 2 (`alg:get_colour`, `main.tex:551–574`)**: the full temporal sequence
`2`-colouring reconstructed by backtracking through the DP table `B`. -/
noncomputable def reconstructDP {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) :
    TemporalColoring 𝒢 Bool where
  color i :=
    let res := backtrackAt 𝒢 hBip hT (T - 1 - i.1) (by omega)
    SimpleGraph.Coloring.mk res.1 fun {u v} huv => by
      have hprop : ∀ {a b : Fin T}, a = b →
          res.1 ∈ properColoringsFinset (𝒢.snapshot a) →
          res.1 ∈ properColoringsFinset (𝒢.snapshot b) := by
        rintro a b rfl h; exact h
      have hmem : res.1 ∈ properColoringsFinset (𝒢.snapshot i) :=
        hprop (Fin.ext (by change T - 1 - (T - 1 - i.1) = i.1; omega)) res.2
      exact (mem_properColoringsFinset_iff.mp hmem) u v huv

private theorem backtrackAt_step_eq {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) (d : ℕ) (hd : d + 1 < T) :
    dpTable 𝒢 hBip (T - 1 - (d + 1)) (by omega) (backtrackAt 𝒢 hBip hT (d + 1) hd).1 +
      hammingDist (backtrackAt 𝒢 hBip hT (d + 1) hd).1 (backtrackAt 𝒢 hBip hT d (by omega)).1 =
      dpTable 𝒢 hBip (T - 1 - d) (by omega) (backtrackAt 𝒢 hBip hT d (by omega)).1 := by
  have heq := (dpPredecessor 𝒢 hBip (T - 1 - (d + 1)) (by omega)
    (backtrackAt 𝒢 hBip hT d (by omega)).1).2.2
  have hdp : dpTable 𝒢 hBip (T - 1 - (d + 1) + 1) (by omega)
      (backtrackAt 𝒢 hBip hT d (by omega)).1 =
      dpTable 𝒢 hBip (T - 1 - d) (by omega) (backtrackAt 𝒢 hBip hT d (by omega)).1 := by
    congr 1; omega
  exact heq.trans hdp

private theorem backtrackAt_zero_dpTable {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) :
    dpTable 𝒢 hBip (T - 1) (by omega) (backtrackAt 𝒢 hBip hT 0 hT).1 = minDP 𝒢 hBip hT := by
  let lastCols := properColoringsFinset (𝒢.snapshot ⟨T - 1, by omega⟩)
  have hne : lastCols.Nonempty :=
    (properColoringsFinset_nonempty_iff _).mpr
      ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) ⟨T - 1, by omega⟩)
  exact (Finset.exists_mem_eq_inf' hne (dpTable 𝒢 hBip (T - 1) (by omega))).choose_spec.2.symm

/-- **Proposition 2 (`prop:getting_the_colouring_from_b`, correctness of Algorithm 2,
`main.tex:540–574`)**: `reconstructDP` attains the exact minimum temporal recolouring cost
`𝒢.minCost Bool`. -/
theorem cost_reconstructDP_eq_minCost {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) :
    (reconstructDP 𝒢 hBip hT).cost = 𝒢.minCost Bool := by
  rw [← minDP_eq_minCost 𝒢 hBip hT, ← backtrackAt_zero_dpTable 𝒢 hBip hT,
    TemporalColoring.cost_eq_seqCost, ← prefixSeqCost_last _ hT]
  have hcast : ∀ {a b : ℕ} (ha : a < T) (hb : b < T), a = b →
      (backtrackAt 𝒢 hBip hT a ha).1 = (backtrackAt 𝒢 hBip hT b hb).1 := by
    rintro a b ha hb rfl; rfl
  suffices ∀ (t : ℕ) (ht : t < T),
      prefixSeqCost (fun i v => (reconstructDP 𝒢 hBip hT).color i v) t ht =
        dpTable 𝒢 hBip t ht (fun v => (reconstructDP 𝒢 hBip hT).color ⟨t, ht⟩ v) by
    have hlast := this (T - 1) (by omega)
    refine hlast.trans ?_
    congr 1
    funext v
    change (backtrackAt 𝒢 hBip hT (T - 1 - (T - 1)) (by omega)).1 v =
      (backtrackAt 𝒢 hBip hT 0 hT).1 v
    exact congrFun (hcast (by omega) hT (Nat.sub_self _)) v
  intro t ht
  induction t with
  | zero => rw [prefixSeqCost_zero, dpTable_zero]
  | succ t ih =>
    rw [prefixSeqCost_succ, ih (by omega)]
    have hd_lt : T - 1 - (t + 1) + 1 < T := by omega
    have hstep := backtrackAt_step_eq 𝒢 hBip hT (T - 1 - (t + 1)) hd_lt
    have h1 : T - 1 - (T - 1 - (t + 1) + 1) = t := by omega
    have h2 : T - 1 - (T - 1 - (t + 1)) = t + 1 := by omega
    have h3 : T - 1 - t = T - 1 - (t + 1) + 1 := by omega
    have hcol_t : (fun v => (reconstructDP 𝒢 hBip hT).color ⟨t, by omega⟩ v) =
        (backtrackAt 𝒢 hBip hT (T - 1 - (t + 1) + 1) hd_lt).1 := by
      funext v
      change (backtrackAt 𝒢 hBip hT (T - 1 - t) (by omega)).1 v = _
      exact congrFun (hcast (by omega) hd_lt h3) v
    have hcol_t1 : (fun v => (reconstructDP 𝒢 hBip hT).color ⟨t + 1, ht⟩ v) =
        (backtrackAt 𝒢 hBip hT (T - 1 - (t + 1)) (by omega)).1 := rfl
    rw [hcol_t, hcol_t1]
    have hdp_eq : ∀ {a b : ℕ} (ha : a < T) (hb : b < T) (ψ : V → Bool), a = b →
        dpTable 𝒢 hBip a ha ψ = dpTable 𝒢 hBip b hb ψ := by
      rintro a b ha hb ψ rfl; rfl
    rw [hdp_eq (by omega) (by omega) _ h1.symm, hdp_eq ht (by omega) _ h2.symm]
    exact hstep

/-- `reconstructDP` is a minimum-cost temporal sequence `2`-colouring of `𝒢`. -/
theorem reconstructDP_isMinCost {V : Type u} [Fintype V] [DecidableEq V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [∀ t, DecidableRel (𝒢.snapshot t).Adj] (hBip : 𝒢.IsAlwaysBipartite)
    (hT : 0 < T) :
    (reconstructDP 𝒢 hBip hT).IsMinCost := by
  rw [TemporalColoring.isMinCost_iff]
  intro Ψ'
  rw [cost_reconstructDP_eq_minCost]
  exact TemporalGraph.minCost_le Ψ'

end Papers.arxiv_2511_20338
