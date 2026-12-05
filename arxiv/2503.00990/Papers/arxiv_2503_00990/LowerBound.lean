module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.SpreadSummary

/-!
# Recursive Lower Bounds for `M_q(n)`

Formalizes the base dimension evaluations and recursive lower bounds for the maximum `2`-neighbor
bootstrap percolation time `M_q(n)` on `Q_{n, q}` from Section 3 of Fengxing Zhu, *Maximum
Percolation Time on the q-ary Hypercube* (`arXiv:2503.00990`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `M_q(0) = 0`, `M_q(1) = 1`, `3 ≤ M_q(2)` (`3 ≤ q`), and
  `exists_isNeighborPercolating_zero_last`;
- Case 1 (`maxNeighborPercolationTime_caseOne_lower`): `M_q(n - 2) + n + 1 ≤ M_q(n)` (`2 ≤ n`,
  `3 ≤ q`);
- Case 2 (`maxNeighborPercolationTime_caseTwo_lower_three`,
  `maxNeighborPercolationTime_caseTwo_lower_ge_four`): `M_q(n - 3) + 2n - 1 ≤ M_q(n)` (`3 ≤ q`)
  and `M_q(n - 3) + 2n ≤ M_q(n)` (`4 ≤ q`), with the `claim:subset I` counterexample and sharp
  bounds.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 646--766).

## Formalization Notes

In `main.tex:692-710`, the positive claim that for `q ≥ 4` and
`1 ≤ k ≤ n - 1` every `k`-dimensional subcube in `[*]^{n-1} 2` is infected at `M_q(n - 3) + n + k`
is false for `k < n - 1`: at `n = 3, q = 4, k = 1`, `![3, 3, 2] ∉ A'_4`
(`claim_subset_I_pos_counterexample`). The sharp negative bounds hold and give `M_q(n - 3) + 2n`.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section SmallDimsAndHelpers

private lemma fin_ofNat_ne {q : ℕ} (a b : ℕ) [NeZero q] (ha : a < q) (hb : b < q)
    (hab : a ≠ b) : (Fin.ofNat q a) ≠ Fin.ofNat q b := fun h ↦ hab <| by
  have hv := congrArg Fin.val h
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

private lemma fin_one_ne_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) : (1 : Fin q) ≠ 0 :=
  fin_ofNat_ne 1 0 (by omega) (by omega) (by omega)
private lemma fin_two_ne_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q) : (2 : Fin q) ≠ 0 :=
  fin_ofNat_ne 2 0 (by omega) (by omega) (by omega)
private lemma fin_two_ne_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) : (2 : Fin q) ≠ 1 :=
  fin_ofNat_ne 2 1 (by omega) (by omega) (by omega)
private lemma fin_three_ne_zero {q : ℕ} [NeZero q] (hq : 4 ≤ q) : (3 : Fin q) ≠ 0 :=
  fin_ofNat_ne 3 0 (by omega) (by omega) (by omega)
private lemma fin_three_ne_one {q : ℕ} [NeZero q] (hq : 4 ≤ q) : (3 : Fin q) ≠ 1 :=
  fin_ofNat_ne 3 1 (by omega) (by omega) (by omega)
private lemma fin_three_ne_two {q : ℕ} [NeZero q] (hq : 4 ≤ q) : (3 : Fin q) ≠ 2 :=
  fin_ofNat_ne 3 2 (by omega) (by omega) (by omega)

private lemma neighborBootstrapSet_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset V) (a b : ℕ) :
    G.neighborBootstrapSet r S (a + b) =
      G.neighborBootstrapSet r (G.neighborBootstrapSet r S a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, neighborBootstrapSet_succ, neighborBootstrapSet_succ, ih]

private lemma not_mem_neighborBootstrapStep_of_subsingleton {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x : V} (hx : x ∉ S)
    (huniq : ∀ w₁ ∈ S, G.Adj x w₁ → ∀ w₂ ∈ S, G.Adj x w₂ → w₁ = w₂) :
    x ∉ G.neighborBootstrapStep 2 S := by
  classical
  rw [mem_neighborBootstrapStep]; push Not; refine ⟨hx, ?_⟩
  have hle : #{w ∈ S | G.Adj x w} ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    simp only [Finset.mem_filter] at hw₁ hw₂; exact huniq w₁ hw₁.1 hw₁.2 w₂ hw₂.1 hw₂.2
  omega

private lemma card_fin_filter_lt {m r : ℕ} (hr : r ≤ m) : #{i : Fin m | i.1 < r} = r := by
  refine (Finset.card_bij (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_).trans (Finset.card_range r)
  rw [Finset.mem_range] at hk
  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

private lemma dim_prefixStarCube {r d q : ℕ} [NeZero q] : (prefixStarCube r d q).dim = r := by
  have h : (prefixStarCube r d q).freeFinset =
      Finset.univ.filter fun i : Fin (r + d) ↦ i.1 < r := by
    ext i; simp [HammingSubcube.mem_freeFinset_iff]
  rw [HammingSubcube.dim_eq_card_freeFinset, h]; exact card_fin_filter_lt (Nat.le_add_right r d)

private lemma sup_prefixStarCube_vertex_eq_top {r d q : ℕ} [NeZero q]
    {pt : Fin (r + d) → Fin q} (hpt : ∀ i : Fin (r + d), r ≤ i.1 → pt i ≠ 0) :
    prefixStarCube r d q ⊔ HammingSubcube.vertex pt = ⊤ := by
  ext i; rw [HammingSubcube.sup_apply, HammingSubcube.top_apply]
  by_cases hi : i.1 < r
  · simp [hi]
  · simp [hi, (hpt i (Nat.le_of_not_lt hi)).symm]

private lemma subcubeDist_prefixStarCube_vertex {r d q : ℕ} [NeZero q]
    (pt : Fin (r + d) → Fin q) :
    (prefixStarCube r d q).subcubeDist (HammingSubcube.vertex pt) =
      #{i : Fin (r + d) | r ≤ i.1 ∧ pt i ≠ 0} := by
  rw [HammingSubcube.subcubeDist_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < r
  · simp [hi, Nat.not_le.mpr hi]
  · by_cases h0 : pt i = 0 <;> simp [hi, Nat.le_of_not_lt hi, h0, eq_comm]

private lemma subcubeDist_prefixStarCube_allTwo {k q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    (prefixStarCube (k + 2) 1 q).subcubeDist
        (HammingSubcube.vertex (fun _ : Fin (k + 3) ↦ (2 : Fin q))) = 1 := by
  rw [subcubeDist_prefixStarCube_vertex,
    show (Finset.univ.filter fun i : Fin (k + 3) ↦ k + 2 ≤ i.1 ∧ (2 : Fin q) ≠ 0) =
        {⟨k + 2, by omega⟩} by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      exact ⟨fun ⟨hi, _⟩ ↦ by have := i.isLt; omega, fun hi ↦ ⟨by omega, fin_two_ne_zero hq⟩⟩,
    Finset.card_singleton]

private lemma prefixStarCube_allTwo_time {k q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    let c₁ := prefixStarCube (k + 2) 1 q
    let c₂ := HammingSubcube.vertex (fun _ : Fin (k + 3) ↦ (2 : Fin q))
    (uniformHammingGraph (k + 3) q).IsNeighborPercolating 2 (c₁.vertFinset ∪ c₂.vertFinset) ∧
      (uniformHammingGraph (k + 3) q).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) =
        k + 3 := by
  let c₁ := prefixStarCube (k + 2) 1 q
  let c₂ := HammingSubcube.vertex (fun _ : Fin (k + 3) ↦ (2 : Fin q))
  have hsup : c₁ ⊔ c₂ = ⊤ := sup_prefixStarCube_vertex_eq_top fun _ _ ↦ fin_two_ne_zero hq
  have hdim : (c₁ ⊔ c₂).dim = k + 3 := by rw [hsup, HammingSubcube.dim_top, Fintype.card_fin]
  have hd1 : c₁.subcubeDist c₂ = 1 := subcubeDist_prefixStarCube_allTwo hq
  have hfree : #{i : Fin (k + 3) | c₁ i = none ∧ c₂ i = none} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [c₂]
  have htime := neighborBootstrapTime_union_subcube_eq_of_dist_one hq
    (by rw [hdim, dim_prefixStarCube]; omega) (by rw [hdim]; simp [c₂]) hd1
  rw [hdim, hfree, Nat.sub_zero] at htime
  refine ⟨?_, htime⟩
  rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ,
    neighborBootstrapClosure_union_subcube_eq_sup (show c₁.subcubeDist c₂ ≤ 2 by omega),
    hsup, HammingSubcube.vertFinset_top]

/-- Maximum `2`-neighbor percolation time in dimension `0` is `0` (`main.tex:647`). -/
theorem maxNeighborPercolationTime_uniformHammingGraph_zero (q : ℕ) :
    (uniformHammingGraph 0 q).maxNeighborPercolationTime 2 = 0 := by
  rw [← Nat.le_zero, maxNeighborPercolationTime_le_iff]; intro S ⟨t, ht⟩
  have huniv : S = Finset.univ := by
    ext x; refine iff_of_true ?_ (Finset.mem_univ x)
    have hne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, neighborBootstrapSet_eq_of_isNeighborClosed
        (isNeighborClosed_empty_of_pos (by decide))] at ht
      exact absurd (Finset.mem_univ (Fin.elim0 : Fin 0 → Fin q)) (by rw [← ht]; simp)
    obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim x y]
  rw [huniv, neighborBootstrapTime_univ]

/-- Maximum `2`-neighbor percolation time in dimension `1` for `3 ≤ q` is `1` (`main.tex:647`). -/
theorem maxNeighborPercolationTime_uniformHammingGraph_one {q : ℕ} (hq : 3 ≤ q) :
    (uniformHammingGraph 1 q).maxNeighborPercolationTime 2 = 1 := by
  have : NeZero q := ⟨by omega⟩
  have hadj_iff (x y : Fin 1 → Fin q) : (uniformHammingGraph 1 q).Adj x y ↔ x ≠ y := by
    rw [uniformHammingGraph_adj]
    refine ⟨fun ⟨i, hne, _⟩ h ↦ hne (congrFun h i), fun hxy ↦ ⟨0, fun h0 ↦ hxy ?_, fun j hj ↦ ?_⟩⟩
    · exact funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ h0
    · exact absurd (Fin.ext (by omega)) hj
  have hstep_of (S : Finset (Fin 1 → Fin q)) (hS : 2 ≤ S.card) :
      (uniformHammingGraph 1 q).neighborBootstrapStep 2 S = Finset.univ := by
    ext v; refine iff_of_true ?_ (Finset.mem_univ v); rw [mem_neighborBootstrapStep]
    by_cases hv : v ∈ S; · exact Or.inl hv
    right; have hfilt : (S.filter fun w ↦ (uniformHammingGraph 1 q).Adj v w) = S := by
      ext w; simp only [Finset.mem_filter, hadj_iff, and_iff_left_iff_imp]
      rintro hw rfl; exact hv hw
    rwa [hfilt]
  refine le_antisymm ?_ ?_
  · rw [maxNeighborPercolationTime_le_iff]; intro S ⟨_, ht⟩
    by_cases hle1 : S.card ≤ 1
    · have hclosed : (uniformHammingGraph 1 q).IsNeighborClosed 2 S := by
        rw [isNeighborClosed_iff_forall]; intro v _
        have := Finset.card_filter_le S (fun w ↦ (uniformHammingGraph 1 q).Adj v w); omega
      rw [neighborBootstrapSet_eq_of_isNeighborClosed hclosed] at ht
      have := congrArg Finset.card ht
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
        Fintype.card_fin, pow_one] at this; omega
    · refine neighborBootstrapTime_le_of_step_eq ?_
      rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero, hstep_of S (by omega),
        neighborBootstrapStep_univ]
  · rw [le_maxNeighborPercolationTime_iff]
    let S : Finset (Fin 1 → Fin q) := {fun _ ↦ 0, fun _ ↦ 1}
    have hstep : (uniformHammingGraph 1 q).neighborBootstrapStep 2 S = Finset.univ :=
      hstep_of S (by
        rw [Finset.card_pair fun h ↦ (fin_one_ne_zero (by omega)).symm (congrFun h 0)])
    refine ⟨S, ⟨1, hstep⟩, ?_⟩
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, neighborBootstrapTime_eq_zero_iff]
    intro hcl; rw [isNeighborClosed_iff, hstep] at hcl
    have hx2 : (fun _ : Fin 1 ↦ (2 : Fin q)) ∈ S := hcl ▸ Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with h | h <;> [exact fin_two_ne_zero hq (congrFun h 0);
      exact fin_two_ne_one hq (congrFun h 0)]

/-- Lower bound `3 ≤ M_q(2)` for `3 ≤ q` (`main.tex:647`). -/
theorem le_maxNeighborPercolationTime_uniformHammingGraph_two {q : ℕ} (hq : 3 ≤ q) :
    3 ≤ (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 := by
  have : NeZero q := ⟨by omega⟩
  let c₁ : HammingSubcube (Fin 2) (Fin q) := HammingSubcube.vertex ![0, 0]
  let c₂ : HammingSubcube (Fin 2) (Fin q) := HammingSubcube.vertex ![1, 1]
  have h10 : (1 : Fin q) ≠ 0 := fin_one_ne_zero (by omega)
  have hsup : c₁ ⊔ c₂ = ⊤ := by
    ext i; rw [HammingSubcube.sup_apply, HammingSubcube.top_apply]
    fin_cases i <;> simp [c₁, c₂, h10.symm]
  have hdim : (c₁ ⊔ c₂).dim = 2 := by rw [hsup, HammingSubcube.dim_top, Fintype.card_fin]
  have hfree : #{i : Fin 2 | c₁ i = none ∧ c₂ i = none} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [c₁]
  have hd2 : c₁.subcubeDist c₂ = 2 := by
    rw [HammingSubcube.subcubeDist_def, Fin.sum_univ_two]; simp [c₁, c₂, h10.symm]
  have htime := neighborBootstrapTime_union_subcube_eq_of_dist_two (c₁ := c₁) (c₂ := c₂) hq
    (by simp [c₁, hdim]) (by simp [c₂, hdim]) hd2
  rw [hdim, hfree] at htime
  rw [le_maxNeighborPercolationTime_iff]
  exact ⟨c₁.vertFinset ∪ c₂.vertFinset, by
    rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ,
      neighborBootstrapClosure_union_subcube_eq_sup (by omega), hsup,
      HammingSubcube.vertFinset_top], by omega⟩

/-- There exists a `2`-neighbor percolating seed `A` on `Q_{n, q}` attaining `M := M_q(n)` such
that when `0 < M`, the all-zero word `0` is not yet infected at time `M - 1`. -/
theorem exists_isNeighborPercolating_zero_last (n q : ℕ) [NeZero q] :
    ∃ A : Finset (Fin n → Fin q),
      (uniformHammingGraph n q).IsNeighborPercolating 2 A ∧
      (uniformHammingGraph n q).neighborBootstrapTime 2 A =
        (uniformHammingGraph n q).maxNeighborPercolationTime 2 ∧
      (0 < (uniformHammingGraph n q).maxNeighborPercolationTime 2 →
        (0 : Fin n → Fin q) ∉
          (uniformHammingGraph n q).neighborBootstrapSet 2 A
            ((uniformHammingGraph n q).maxNeighborPercolationTime 2 - 1)) := by
  obtain ⟨A₀, hA₀_perc, hA₀_time⟩ :=
    exists_isNeighborPercolating_neighborBootstrapTime_eq (G := uniformHammingGraph n q) 2
  by_cases hM : 0 < (uniformHammingGraph n q).maxNeighborPercolationTime 2
  · have hnot_univ : (uniformHammingGraph n q).neighborBootstrapSet 2 A₀
        ((uniformHammingGraph n q).maxNeighborPercolationTime 2 - 1) ≠ Finset.univ := by
      rw [← lt_neighborBootstrapTime_iff_of_isNeighborPercolating hA₀_perc, hA₀_time]; omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ (uniformHammingGraph n q).neighborBootstrapSet 2 A₀
        ((uniformHammingGraph n q).maxNeighborPercolationTime 2 - 1) := by
      by_contra hall; push Not at hall; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
    let φ := piAutIso (fun i : Fin n ↦ Equiv.swap (v i) (0 : Fin q))
    have hv0 : φ v = (0 : Fin n → Fin q) := by ext i; simp [φ]
    refine ⟨A₀.map φ.toEquiv.toEmbedding, φ.isNeighborPercolating_iff.mpr hA₀_perc,
      (φ.neighborBootstrapTime_eq 2 A₀).trans hA₀_time, fun _ h0 ↦ ?_⟩
    rw [← hv0, ← φ.map_neighborBootstrapSet, Finset.mem_map_equiv] at h0
    change φ.symm (φ v) ∈ _ at h0; rw [RelIso.symm_apply_apply] at h0; exact hv h0
  · exact ⟨A₀, hA₀_perc, hA₀_time, fun hpos ↦ False.elim (hM hpos)⟩

private def padZeroFun (r d q : ℕ) [NeZero q] (u : Fin r → Fin q) : Fin (r + d) → Fin q :=
  fun i ↦ if h : i.1 < r then u ⟨i.1, h⟩ else 0

private lemma padZeroFun_lt {r d q : ℕ} [NeZero q] (u : Fin r → Fin q) {i : Fin (r + d)}
    (hi : i.1 < r) : padZeroFun r d q u i = u ⟨i.1, hi⟩ := by simp [padZeroFun, hi]

private lemma padZeroFun_ge {r d q : ℕ} [NeZero q] (u : Fin r → Fin q) {i : Fin (r + d)}
    (hi : r ≤ i.1) : padZeroFun r d q u i = 0 := by simp [padZeroFun, Nat.not_lt.mpr hi]

private lemma padZeroFun_injective (r d q : ℕ) [NeZero q] :
    Function.Injective (padZeroFun r d q) := by
  intro u₁ u₂ h; funext i; have hi := congrFun h ⟨i.1, by omega⟩
  rwa [padZeroFun_lt u₁ i.isLt, padZeroFun_lt u₂ i.isLt] at hi

private lemma padZeroFun_adj_iff (r d q : ℕ) [NeZero q] {u₁ u₂ : Fin r → Fin q} :
    (uniformHammingGraph (r + d) q).Adj (padZeroFun r d q u₁) (padZeroFun r d q u₂) ↔
      (uniformHammingGraph r q).Adj u₁ u₂ := by
  rw [uniformHammingGraph_adj, uniformHammingGraph_adj]; constructor
  · rintro ⟨i, hne, heq⟩; by_cases hi : i.1 < r
    · refine ⟨⟨i.1, hi⟩, by rwa [padZeroFun_lt u₁ hi, padZeroFun_lt u₂ hi] at hne, fun j hj ↦ ?_⟩
      have h' := heq ⟨j.1, by omega⟩ (fun h ↦ hj (Fin.ext (congrArg Fin.val h : j.1 = i.1)))
      rwa [padZeroFun_lt u₁ j.isLt, padZeroFun_lt u₂ j.isLt] at h'
    · exact absurd ((padZeroFun_ge u₁ (Nat.le_of_not_lt hi)).trans
        (padZeroFun_ge u₂ (Nat.le_of_not_lt hi)).symm) hne
  · rintro ⟨i, hne, heq⟩
    refine ⟨⟨i.1, by omega⟩, by rwa [padZeroFun_lt u₁ i.isLt, padZeroFun_lt u₂ i.isLt],
      fun j hj ↦ ?_⟩
    by_cases hjr : j.1 < r
    · have h' := heq ⟨j.1, hjr⟩ (fun h ↦ hj (Fin.ext (congrArg Fin.val h : j.1 = i.1)))
      rwa [padZeroFun_lt u₁ hjr, padZeroFun_lt u₂ hjr]
    · rw [padZeroFun_ge u₁ (Nat.le_of_not_lt hjr), padZeroFun_ge u₂ (Nat.le_of_not_lt hjr)]

private def padZeroEmb (r d q : ℕ) [NeZero q] :
    uniformHammingGraph r q ↪g uniformHammingGraph (r + d) q where
  toFun := padZeroFun r d q
  inj' := padZeroFun_injective r d q
  map_rel_iff' := padZeroFun_adj_iff r d q

private lemma padZeroEmb_apply_lt {r d q : ℕ} [NeZero q] (u : Fin r → Fin q)
    {i : Fin (r + d)} (hi : i.1 < r) : padZeroEmb r d q u i = u ⟨i.1, hi⟩ := padZeroFun_lt u hi

private lemma padZeroEmb_apply_ge {r d q : ℕ} [NeZero q] (u : Fin r → Fin q)
    {i : Fin (r + d)} (hi : r ≤ i.1) : padZeroEmb r d q u i = 0 := padZeroFun_ge u hi

private lemma map_univ_padZeroEmb {r d q : ℕ} [NeZero q] :
    (Finset.univ : Finset (Fin r → Fin q)).map (padZeroEmb r d q).toEmbedding =
      (prefixStarCube r d q).vertFinset := by
  ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube]
  refine ⟨fun ⟨u, hu⟩ i hi ↦ hu ▸ padZeroEmb_apply_ge u hi, fun hy ↦
    ⟨fun i ↦ y ⟨i.1, by omega⟩, funext fun i ↦ ?_⟩⟩
  by_cases hir : i.1 < r
  · exact padZeroEmb_apply_lt _ hir
  · exact (padZeroEmb_apply_ge _ (Nat.le_of_not_lt hir)).trans (hy i (Nat.le_of_not_lt hir)).symm

private lemma isNeighborClosed_map_univ_padZeroEmb {r d q : ℕ} [NeZero q] :
    (uniformHammingGraph (r + d) q).IsNeighborClosed 2
      ((Finset.univ : Finset (Fin r → Fin q)).map (padZeroEmb r d q).toEmbedding) := by
  rw [map_univ_padZeroEmb, isNeighborClosed_iff, uniformHammingGraph_eq_hammingGraph]
  exact HammingSubcube.neighborBootstrapStep_two_vertFinset _

private lemma map_neighborBootstrapSet_padZeroEmb {r d q : ℕ} [NeZero q]
    (S : Finset (Fin r → Fin q)) (t : ℕ) :
    (uniformHammingGraph (r + d) q).neighborBootstrapSet 2
        (S.map (padZeroEmb r d q).toEmbedding) t =
      ((uniformHammingGraph r q).neighborBootstrapSet 2 S t).map
        (padZeroEmb r d q).toEmbedding :=
  Embedding.map_neighborBootstrapSet_of_isNeighborClosed (padZeroEmb r d q)
    isNeighborClosed_map_univ_padZeroEmb S t

private lemma padZeroEmb_adj_unique {r d q : ℕ} [NeZero q] {x : Fin (r + d) → Fin q}
    (hx : ∃ i₀ : Fin (r + d), r ≤ i₀.1 ∧ x i₀ ≠ 0) {u₁ u₂ : Fin r → Fin q}
    (h₁ : (uniformHammingGraph (r + d) q).Adj x (padZeroEmb r d q u₁))
    (h₂ : (uniformHammingGraph (r + d) q).Adj x (padZeroEmb r d q u₂)) :
    padZeroEmb r d q u₁ = padZeroEmb r d q u₂ := by
  obtain ⟨i₀, hi₀, hxi₀⟩ := hx
  rw [uniformHammingGraph_adj] at h₁ h₂
  obtain ⟨p₁, _, heq₁⟩ := h₁; obtain ⟨p₂, _, heq₂⟩ := h₂
  have hp₁ : p₁ = i₀ := by
    by_contra h; exact hxi₀ ((heq₁ i₀ (Ne.symm h)).trans (padZeroEmb_apply_ge u₁ hi₀))
  have hp₂ : p₂ = i₀ := by
    by_contra h; exact hxi₀ ((heq₂ i₀ (Ne.symm h)).trans (padZeroEmb_apply_ge u₂ hi₀))
  congr 1; funext j; let j' : Fin (r + d) := ⟨j.1, by omega⟩
  have hne : j' ≠ i₀ := Fin.ne_of_val_ne (by dsimp [j']; omega)
  have h12 := (heq₁ j' (hp₁ ▸ hne)).symm.trans (heq₂ j' (hp₂ ▸ hne))
  rwa [padZeroEmb_apply_lt u₁ j.isLt, padZeroEmb_apply_lt u₂ j.isLt] at h12

private lemma padZeroEmb_adj_pair_eq_zero {r d q : ℕ} [NeZero q]
    {x pt : Fin (r + d) → Fin q} {i₁ i₂ : Fin (r + d)} (hi₁ : r ≤ i₁.1) (hi₂ : r ≤ i₂.1)
    (hne : i₁ ≠ i₂) (hpre : ∀ j : Fin r, pt ⟨j.1, by omega⟩ = 0)
    (hpt₁ : pt i₁ ≠ 0) (hpt₂ : pt i₂ ≠ 0) {u : Fin r → Fin q}
    (hu : (uniformHammingGraph (r + d) q).Adj x (padZeroEmb r d q u))
    (hpt : (uniformHammingGraph (r + d) q).Adj x pt) : u = 0 := by
  rw [uniformHammingGraph_adj] at hu hpt
  obtain ⟨p₁, _, heq₁⟩ := hu; obtain ⟨p₂, _, heq₂⟩ := hpt
  have hdiff (i : Fin (r + d)) (hi : r ≤ i.1) (hpi : pt i ≠ 0) : p₁ = i ∨ p₂ = i := by
    by_contra hnot; push Not at hnot
    have h := (heq₁ i (Ne.symm hnot.1)).symm.trans (heq₂ i (Ne.symm hnot.2))
    rw [padZeroEmb_apply_ge u hi] at h; exact hpi h.symm
  have hd₁ := hdiff i₁ hi₁ hpt₁; have hd₂ := hdiff i₂ hi₂ hpt₂
  funext j
  let j' : Fin (r + d) := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right r d)⟩
  have hj1 : j' ≠ i₁ := Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le j.isLt hi₁))
  have hj2 : j' ≠ i₂ := Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le j.isLt hi₂))
  rcases hd₁ with hp₁ | hp₁ <;> rcases hd₂ with hp₂ | hp₂
  · exact False.elim (hne (hp₁.symm.trans hp₂))
  · have h' := (heq₁ j' (hp₁ ▸ hj1)).symm.trans (heq₂ j' (hp₂ ▸ hj2))
    rwa [padZeroEmb_apply_lt u j.isLt, hpre j] at h'
  · have h' := (heq₁ j' (hp₂ ▸ hj2)).symm.trans (heq₂ j' (hp₁ ▸ hj1))
    rwa [padZeroEmb_apply_lt u j.isLt, hpre j] at h'
  · exact False.elim (hne (hp₁.symm.trans hp₂))

private lemma phase1_of_zero_suffix {r d q : ℕ} [NeZero q] (A₀ : Finset (Fin r → Fin q)) {M : ℕ}
    (hzero : 0 < M → (0 : Fin r → Fin q) ∉ (uniformHammingGraph r q).neighborBootstrapSet 2 A₀
      (M - 1)) (Z : Finset (Fin (r + d) → Fin q))
    (hZ_two : ∀ pt ∈ Z, ∃ i₁ i₂ : Fin (r + d),
      r ≤ i₁.1 ∧ r ≤ i₂.1 ∧ i₁ ≠ i₂ ∧ pt i₁ ≠ 0 ∧ pt i₂ ≠ 0)
    (hZ_pair : ∀ t ≤ M - 1, ∀ y,
      y ∉ ((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
        (padZeroEmb r d q).toEmbedding ∪ Z →
      y ∈ (uniformHammingGraph (r + d) q).neighborBootstrapStep 2
        (((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
          (padZeroEmb r d q).toEmbedding ∪ Z) →
      ∀ u ∈ (uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t,
      (uniformHammingGraph (r + d) q).Adj y (padZeroEmb r d q u) →
      ∀ pt ∈ Z, (uniformHammingGraph (r + d) q).Adj y pt → u = 0)
    (hZ_single : ∀ t ≤ M - 1, ∀ y,
      y ∉ ((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
        (padZeroEmb r d q).toEmbedding ∪ Z →
      y ∈ (uniformHammingGraph (r + d) q).neighborBootstrapStep 2
        (((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
          (padZeroEmb r d q).toEmbedding ∪ Z) →
      ∀ w₁ ∈ Z, (uniformHammingGraph (r + d) q).Adj y w₁ →
      ∀ w₂ ∈ Z, (uniformHammingGraph (r + d) q).Adj y w₂ → w₁ = w₂) :
    ∀ t ≤ M,
      (uniformHammingGraph (r + d) q).neighborBootstrapSet 2
          (A₀.map (padZeroEmb r d q).toEmbedding ∪ Z) t =
        ((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
          (padZeroEmb r d q).toEmbedding ∪ Z := by
  intro t ht; induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le ht)
    have h0t : (0 : Fin r → Fin q) ∉ (uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t :=
      fun h ↦ hzero (by omega) (neighborBootstrapSet_mono_time 2 A₀ (by omega : t ≤ M - 1) h)
    let S := (uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t
    refine Finset.Subset.antisymm ?_ (Finset.union_subset ?_ fun w hw ↦
        subset_neighborBootstrapSet 2 _ (t + 1) (Finset.mem_union_right _ hw))
    · rw [neighborBootstrapSet_succ, ih']; intro y hy
      by_cases hy0 : y ∈ S.map (padZeroEmb r d q).toEmbedding ∪ Z
      · exact Finset.union_subset_union_left
          (Finset.map_subset_map.mpr (subset_neighborBootstrapStep 2 S)) hy0
      · by_cases hy_last : ∀ i : Fin (r + d), r ≤ i.1 → y i = 0
        · have hnot_Z (pt : Fin (r + d) → Fin q) (hpt : pt ∈ Z)
              (hadj : (uniformHammingGraph (r + d) q).Adj y pt) : False := by
            rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
            obtain ⟨i₁, i₂, hi₁, hi₂, h12, hpt₁, hpt₂⟩ := hZ_two pt hpt
            by_cases hp1 : p = i₁
            · exact hpt₂ ((heq i₂ (hp1 ▸ h12.symm)).symm.trans (hy_last i₂ hi₂))
            · exact hpt₁ ((heq i₁ (Ne.symm hp1)).symm.trans (hy_last i₁ hi₁))
          have hy_step : y ∈ (uniformHammingGraph (r + d) q).neighborBootstrapStep 2
              (S.map (padZeroEmb r d q).toEmbedding) := by
            rw [mem_neighborBootstrapStep]; refine Or.inr ?_
            have hfilt : (S.map (padZeroEmb r d q).toEmbedding ∪ Z).filter
                  ((uniformHammingGraph (r + d) q).Adj y) =
                (S.map (padZeroEmb r d q).toEmbedding).filter
                  ((uniformHammingGraph (r + d) q).Adj y) := Finset.ext fun w ↦ by
              simp only [Finset.mem_filter, Finset.mem_union]
              exact ⟨fun ⟨hw, ha⟩ ↦ ⟨hw.elim id (fun h ↦ absurd ha (hnot_Z w h)), ha⟩,
                fun ⟨hw, ha⟩ ↦ ⟨Or.inl hw, ha⟩⟩
            rw [← hfilt]; exact (mem_neighborBootstrapStep.mp hy).resolve_left hy0
          rw [Embedding.map_neighborBootstrapStep_of_isNeighborClosed (padZeroEmb r d q)
            isNeighborClosed_map_univ_padZeroEmb] at hy_step
          exact Finset.mem_union_left _ hy_step
        · exfalso; push Not at hy_last
          refine not_mem_neighborBootstrapStep_of_subsingleton hy0
            (fun w₁ hw₁ h₁ w₂ hw₂ h₂ ↦ ?_) hy
          simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hw₁ hw₂
          rcases hw₁ with ⟨u₁, hu₁, rfl⟩ | hw₁ <;> rcases hw₂ with ⟨u₂, hu₂, rfl⟩ | hw₂
          · exact padZeroEmb_adj_unique hy_last h₁ h₂
          · exact absurd (hZ_pair t (by omega) y hy0 hy u₁ hu₁ h₁ w₂ hw₂ h₂ ▸ hu₁) h0t
          · exact absurd (hZ_pair t (by omega) y hy0 hy u₂ hu₂ h₂ w₁ hw₁ h₁ ▸ hu₂) h0t
          · exact hZ_single t (by omega) y hy0 hy w₁ hw₁ h₁ w₂ hw₂ h₂
    · rw [← map_neighborBootstrapSet_padZeroEmb]
      exact neighborBootstrapSet_mono_set 2 Finset.subset_union_left (t + 1)

end SmallDimsAndHelpers

section CaseOne

private lemma caseOne_phase1 {r q : ℕ} [NeZero q] (hq : 3 ≤ q) (A₀ : Finset (Fin r → Fin q))
    {M : ℕ}
    (hzero : 0 < M → (0 : Fin r → Fin q) ∉ (uniformHammingGraph r q).neighborBootstrapSet 2 A₀
      (M - 1)) :
    ∀ t ≤ M,
      let pt11 : Fin (r + 2) → Fin q := fun i ↦ if i.1 < r then 0 else 1
      let A' : Finset (Fin (r + 2) → Fin q) := A₀.map (padZeroEmb r 2 q).toEmbedding ∪ {pt11}
      (uniformHammingGraph (r + 2) q).neighborBootstrapSet 2 A' t =
        ((uniformHammingGraph r q).neighborBootstrapSet 2 A₀ t).map
          (padZeroEmb r 2 q).toEmbedding ∪ {pt11} := by
  let pt11 : Fin (r + 2) → Fin q := fun i ↦ if i.1 < r then 0 else 1
  refine phase1_of_zero_suffix (r := r) (d := 2) A₀ hzero {pt11} (fun w hw ↦ ?_)
    (fun _ _ _ _ _ u _ h₁ w hw h₂ ↦ ?_)
    (fun _ _ _ _ _ w₁ hw₁ _ w₂ hw₂ _ ↦ by simp at hw₁ hw₂; exact hw₁.trans hw₂.symm)
  · rw [Finset.mem_singleton] at hw; subst hw
    refine ⟨⟨r, by omega⟩, ⟨r + 1, by omega⟩, by dsimp; omega, by dsimp; omega,
      Fin.ne_of_val_ne (by simp), by simp [pt11]; omega, by simp [pt11]; omega⟩
  · rw [Finset.mem_singleton] at hw; subst hw
    exact padZeroEmb_adj_pair_eq_zero (r := r) (d := 2) (q := q) (pt := pt11)
      (i₁ := ⟨r, by omega⟩) (i₂ := ⟨r + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      (Fin.ne_of_val_ne (by simp)) (fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h)
      (by simp [pt11]; omega) (by simp [pt11]; omega) h₁ h₂

/-- Case 1 lower bound (`main.tex:651--654`): for `2 ≤ n` and `3 ≤ q`,
`M_q(n - 2) + n + 1 ≤ M_q(n)`. -/
theorem maxNeighborPercolationTime_caseOne_lower {n q : ℕ} (hn : 2 ≤ n) (hq : 3 ≤ q) :
    (uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1 ≤
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [show r + 2 - 2 = r by omega]
  obtain ⟨A₀, hA₀_perc, hA₀_time, hA₀_zero⟩ := exists_isNeighborPercolating_zero_last r q
  let M := (uniformHammingGraph r q).maxNeighborPercolationTime 2
  let pt11 : Fin (r + 2) → Fin q := fun i ↦ if i.1 < r then 0 else 1
  let A' : Finset (Fin (r + 2) → Fin q) := A₀.map (padZeroEmb r 2 q).toEmbedding ∪ {pt11}
  have hc_eq : (prefixStarCube r 2 q).vertFinset ∪ (HammingSubcube.vertex pt11).vertFinset =
      (uniformHammingGraph (r + 2) q).neighborBootstrapSet 2 A' M := by
    rw [caseOne_phase1 hq A₀ hA₀_zero M le_rfl,
      show (uniformHammingGraph r q).neighborBootstrapSet 2 A₀ M = Finset.univ by
        dsimp [M]; rw [← hA₀_time]
        exact neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hA₀_perc,
      map_univ_padZeroEmb]
    congr 1; ext y; simp [HammingSubcube.mem_vertFinset_iff, HammingSubcube.verts_vertex, pt11]
  let c₁ := prefixStarCube r 2 q; let c₂ := HammingSubcube.vertex pt11
  have hpt_nz : ∀ i : Fin (r + 2), r ≤ i.1 → pt11 i ≠ 0 :=
    fun i hi ↦ by simp [pt11, Nat.not_lt.mpr hi]; omega
  have hsup : c₁ ⊔ c₂ = ⊤ := sup_prefixStarCube_vertex_eq_top hpt_nz
  have hdim : (c₁ ⊔ c₂).dim = r + 2 := by rw [hsup, HammingSubcube.dim_top, Fintype.card_fin]
  have hd2 : c₁.subcubeDist c₂ = 2 := by
    rw [subcubeDist_prefixStarCube_vertex,
      show (Finset.univ.filter fun i : Fin (r + 2) ↦ r ≤ i.1 ∧ pt11 i ≠ 0) =
          {⟨r, by omega⟩, ⟨r + 1, by omega⟩} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun ⟨hi, _⟩ ↦ by have := i.isLt; omega,
          fun hi ↦ by rcases hi with h | h <;> exact ⟨by omega, hpt_nz i (by omega)⟩⟩,
      Finset.card_pair (Fin.ne_of_val_ne (by simp))]
  have hfree : #{i : Fin (r + 2) | c₁ i = none ∧ c₂ i = none} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; simp [c₂]
  have htime := neighborBootstrapTime_union_subcube_eq_of_dist_two hq
    (by rw [hdim, dim_prefixStarCube]; omega) (by rw [hdim]; simp [c₂]) hd2
  rw [hdim, hfree, Nat.sub_zero] at htime
  have hperc_c : (uniformHammingGraph (r + 2) q).IsNeighborPercolating 2
      (c₁.vertFinset ∪ c₂.vertFinset) := by
    rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ,
      neighborBootstrapClosure_union_subcube_eq_sup (show c₁.subcubeDist c₂ ≤ 2 by omega),
      hsup, HammingSubcube.vertFinset_top]
  have hperc_A' : (uniformHammingGraph (r + 2) q).IsNeighborPercolating 2 A' :=
    ⟨M + (r + 2 + 1), by
      rw [neighborBootstrapSet_add, ← hc_eq, ← htime]
      exact neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hperc_c⟩
  have hlt := (lt_neighborBootstrapTime_iff_of_isNeighborPercolating hperc_A'
      (t := M + (r + 2))).mpr (by
    rw [neighborBootstrapSet_add, ← hc_eq,
      ← lt_neighborBootstrapTime_iff_of_isNeighborPercolating hperc_c, htime]; omega)
  have := neighborBootstrapTime_le_maxNeighborPercolationTime hperc_A'; omega

end CaseOne

section CaseTwo

private abbrev idxK (k : ℕ) : Fin (k + 2) := ⟨k, by omega⟩
private abbrev idxK1 (k : ℕ) : Fin (k + 2) := ⟨k + 1, by omega⟩
private abbrev idxLast (k : ℕ) : Fin (k + 3) := ⟨k + 2, by omega⟩

/-- Canonical Case-2 initial configuration `A' = embed(A₀) ∪ {[0]^{n-3} 1 1 0, [2]^n}`
(`main.tex:656`). -/
def caseTwoSeed (n q : ℕ) [NeZero q] (A₀ : Finset (Fin (n - 3) → Fin q)) :
    Finset (Fin n → Fin q) :=
  A₀.image (fun u i ↦ if h : i.1 < n - 3 then u ⟨i.1, h⟩ else 0) ∪
    {fun i : Fin n ↦ if i.1 = n - 3 ∨ i.1 = n - 2 then 1 else 0, fun _ ↦ 2}

/-- Definitional expansion of `caseTwoSeed`. -/
theorem caseTwoSeed_def (n q : ℕ) [NeZero q] (A₀ : Finset (Fin (n - 3) → Fin q)) :
    caseTwoSeed n q A₀ =
      A₀.image (fun u i ↦ if h : i.1 < n - 3 then u ⟨i.1, h⟩ else 0) ∪
        {fun i : Fin n ↦ if i.1 = n - 3 ∨ i.1 = n - 2 then 1 else 0, fun _ ↦ 2} := by rfl

/-- Canonical Case-2 Phase-2 iterate `C_s` inside `[*]^{n-1} 0` starting from
`[*]^{n-3} 0 0 ∪ {[0]^{n-3} 1 1}` (`main.tex:657--679`). -/
noncomputable def caseTwoStep2 (n q : ℕ) [NeZero q] (s : ℕ) : Finset (Fin (n - 1) → Fin q) :=
  (uniformHammingGraph (n - 1) q).neighborBootstrapSet 2
    ((⟨fun i : Fin (n - 1) ↦ if i.1 < n - 3 then none else some 0⟩ :
        HammingSubcube (Fin (n - 1)) (Fin q)).vertFinset ∪
      (⟨fun i : Fin (n - 1) ↦ if i.1 < n - 3 then some 0 else some 1⟩ :
        HammingSubcube (Fin (n - 1)) (Fin q)).vertFinset) s

/-- Definitional expansion of `caseTwoStep2`. -/
theorem caseTwoStep2_def (n q : ℕ) [NeZero q] (s : ℕ) :
    caseTwoStep2 n q s =
      (uniformHammingGraph (n - 1) q).neighborBootstrapSet 2
        ((⟨fun i : Fin (n - 1) ↦ if i.1 < n - 3 then none else some 0⟩ :
            HammingSubcube (Fin (n - 1)) (Fin q)).vertFinset ∪
          (⟨fun i : Fin (n - 1) ↦ if i.1 < n - 3 then some 0 else some 1⟩ :
            HammingSubcube (Fin (n - 1)) (Fin q)).vertFinset) s := by rfl

/-- Number of coordinates in `[0, n - 1)` violating the Condition(`k`) membership constraints
(`main.tex:695--702`). -/
def badCoordCount (n q : ℕ) [NeZero q] (x : Fin n → Fin q) : ℕ :=
  #{i : Fin n | (i.1 < n - 3 ∧ x i ≠ 0 ∧ x i ≠ 2) ∨
    ((i.1 = n - 3 ∨ i.1 = n - 2) ∧ x i ≠ 0 ∧ x i ≠ 1 ∧ x i ≠ 2)}

/-- Definitional expansion of `badCoordCount`. -/
theorem badCoordCount_def (n q : ℕ) [NeZero q] (x : Fin n → Fin q) :
    badCoordCount n q x =
      #{i : Fin n | (i.1 < n - 3 ∧ x i ≠ 0 ∧ x i ≠ 2) ∨
        ((i.1 = n - 3 ∨ i.1 = n - 2) ∧ x i ≠ 0 ∧ x i ≠ 1 ∧ x i ≠ 2)} := by rfl

private lemma badCoordCount_le_add_one {n q : ℕ} [NeZero q] {x w : Fin n → Fin q} {p : Fin n}
    (heq : ∀ j, j ≠ p → x j = w j) : badCoordCount n q x ≤ badCoordCount n q w + 1 := by
  classical
  rw [badCoordCount_def, badCoordCount_def]
  refine (Finset.card_le_card (t := insert p _) fun i hi ↦ ?_).trans (Finset.card_insert_le p _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
  by_cases hip : i = p <;> [exact Or.inl hip; exact Or.inr (by rwa [← heq i hip])]

private lemma badCoordCount_eq_of_eq_lt {n q : ℕ} [NeZero q] (hn : 3 ≤ n)
    {x w : Fin n → Fin q} (h : ∀ i : Fin n, i.1 < n - 1 → x i = w i) :
    badCoordCount n q x = badCoordCount n q w := by
  rw [badCoordCount_def, badCoordCount_def]; refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.1 < n - 1
  · rw [h i hi]
  · simp [show ¬ i.1 < n - 3 by omega, show ¬ (i.1 = n - 3 ∨ i.1 = n - 2) by omega]

private lemma caseTwoSeed_eq_map {k q : ℕ} [NeZero q] (A₀ : Finset (Fin k → Fin q)) :
    caseTwoSeed (k + 3) q A₀ = A₀.map (padZeroEmb k 3 q).toEmbedding ∪
      {fun i : Fin (k + 3) ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0, fun _ ↦ 2} := by
  rw [caseTwoSeed_def]; congr 1; ext y
  simp only [Finset.mem_image, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h⟩⟩

private lemma caseTwoStep2_eq_B₂ {k q : ℕ} [NeZero q] (s : ℕ) :
    caseTwoStep2 (k + 3) q s =
      (uniformHammingGraph (k + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k 2 q).vertFinset ∪ (middleStarCubeTwo k 0 q 1 1).vertFinset) s := by
  rw [caseTwoStep2_def]; congr 2
  · exact congrArg HammingSubcube.vertFinset <| by
      ext i; rw [HammingSubcube.coe_mk, prefixStarCube_apply, show k + 3 - 3 = k by omega]
  · exact congrArg HammingSubcube.vertFinset <| by
      ext i; rw [HammingSubcube.coe_mk, middleStarCubeTwo_apply, show k + 3 - 3 = k by omega]
      by_cases hik : i.1 < k; · simp [hik]
      · by_cases hieq : i.1 = k + 0 <;> simp [hik, hieq]

private lemma caseTwo_phase1_not_adj_allTwo {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {S : Finset (Fin k → Fin q)} {y : Fin (k + 3) → Fin q}
    (hy0 : y ∉ S.map (padZeroEmb k 3 q).toEmbedding ∪
      {fun i : Fin (k + 3) ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0, fun _ ↦ 2})
    (hy : y ∈ (uniformHammingGraph (k + 3) q).neighborBootstrapStep 2
      (S.map (padZeroEmb k 3 q).toEmbedding ∪
        {fun i : Fin (k + 3) ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0, fun _ ↦ 2})) :
    ¬ (uniformHammingGraph (k + 3) q).Adj y (fun _ ↦ 2) := by
  have h20 := fin_two_ne_zero hq; have h21 := fin_two_ne_one hq
  let pt0110 : Fin (k + 3) → Fin q := fun i ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0
  let ptAllTwo : Fin (k + 3) → Fin q := fun _ ↦ 2
  let i1 : Fin (k + 3) := ⟨k, by omega⟩; let i2 : Fin (k + 3) := ⟨k + 1, by omega⟩
  let i3 : Fin (k + 3) := idxLast k
  intro hadj2; rw [uniformHammingGraph_adj] at hadj2; obtain ⟨p, _, heq2⟩ := hadj2
  have hcard3 : ({i1, i2, i3} : Finset (Fin (k + 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem,
      Finset.card_pair (Fin.ne_of_val_ne (by dsimp [i2, i3]; omega))]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;> dsimp [i1, i2, i3] at hv <;> omega
  have hdisj (pw : Fin (k + 3)) :
      ∃ j : Fin (k + 3), (j = i1 ∨ j = i2 ∨ j = i3) ∧ y j = 2 ∧ j ≠ pw := by
    by_contra hnone; push Not at hnone
    have hsub : ({i1, i2, i3} : Finset (Fin (k + 3))) ⊆ {p, pw} := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      exact if hjp : j = p then Or.inl hjp else Or.inr (hnone j hj (heq2 j hjp))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le p ({pw} : Finset _))
    rw [Finset.card_singleton] at hle; omega
  have honly : ∀ w ∈ S.map (padZeroEmb k 3 q).toEmbedding ∪ {pt0110, ptAllTwo},
      (uniformHammingGraph (k + 3) q).Adj y w → w = ptAllTwo := by
    intro w hw hadj; simp only [Finset.mem_union, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨u, _, rfl⟩ | rfl | rfl
    · rw [uniformHammingGraph_adj] at hadj; obtain ⟨pw, _, heqw⟩ := hadj
      obtain ⟨j, hj123, hj2, hjpw⟩ := hdisj pw; have heqj := heqw j hjpw
      rw [hj2, padZeroEmb_apply_ge u (by rcases hj123 with rfl | rfl | rfl <;>
        dsimp [i1, i2, i3] <;> omega)] at heqj
      exact False.elim (h20 heqj)
    · rw [uniformHammingGraph_adj] at hadj; obtain ⟨pw, _, heqw⟩ := hadj
      obtain ⟨j, hj123, hj2, hjpw⟩ := hdisj pw; have heqj := heqw j hjpw; rw [hj2] at heqj
      rcases hj123 with rfl | rfl | rfl <;> dsimp [pt0110, i1, i2, i3] at heqj
      · exact False.elim (h21 (heqj.trans (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h)))
      · exact False.elim (h21 (heqj.trans (ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h)))
      · exact False.elim (h20 (heqj.trans (ite_eq_right_iff.mpr fun h ↦ by omega)))
    · rfl
  exact not_mem_neighborBootstrapStep_of_subsingleton hy0
    (fun w₁ hw₁ h₁ w₂ hw₂ h₂ ↦ (honly w₁ hw₁ h₁).trans (honly w₂ hw₂ h₂).symm) hy

private lemma caseTwo_phase1_aux {k q : ℕ} [NeZero q] (hq : 3 ≤ q) (A₀ : Finset (Fin k → Fin q))
    {M : ℕ}
    (hzero : 0 < M → (0 : Fin k → Fin q) ∉ (uniformHammingGraph k q).neighborBootstrapSet 2 A₀
      (M - 1)) :
    ∀ t ≤ M,
      (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 (caseTwoSeed (k + 3) q A₀) t =
        caseTwoSeed (k + 3) q ((uniformHammingGraph k q).neighborBootstrapSet 2 A₀ t) := by
  have h20 : (2 : Fin q) ≠ 0 := fin_two_ne_zero hq
  let pt0110 : Fin (k + 3) → Fin q := fun i ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0
  let ptAllTwo : Fin (k + 3) → Fin q := fun _ ↦ 2
  have h := phase1_of_zero_suffix (r := k) (d := 3) A₀ hzero {pt0110, ptAllTwo}
    (fun pt hpt ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hpt; rcases hpt with rfl | rfl
      · refine ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, by dsimp; omega, by dsimp; omega,
          Fin.ne_of_val_ne (by simp), by simp [pt0110]; omega, by simp [pt0110]; omega⟩
      · exact ⟨⟨k, by omega⟩, ⟨k + 1, by omega⟩, by dsimp; omega, by dsimp; omega,
          Fin.ne_of_val_ne (by simp), h20, h20⟩)
    (fun t _ y hy0 hy u _ hadj₁ pt hpt hadj₂ ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hpt; rcases hpt with rfl | rfl
      · exact padZeroEmb_adj_pair_eq_zero (r := k) (d := 3) (q := q) (pt := pt0110)
          (i₁ := ⟨k, by omega⟩) (i₂ := ⟨k + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
          (Fin.ne_of_val_ne (by simp)) (fun j ↦ ite_eq_right_iff.mpr fun h ↦ by
            dsimp at h; have := j.isLt; rcases h with h | h <;> omega)
          (by simp [pt0110]; omega) (by simp [pt0110]; omega) hadj₁ hadj₂
      · exact False.elim (caseTwo_phase1_not_adj_allTwo hq hy0 hy hadj₂))
    (fun t _ y hy0 hy w₁ hw₁ hadj₁ w₂ hw₂ hadj₂ ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;>
        first | rfl | exact False.elim (caseTwo_phase1_not_adj_allTwo hq hy0 hy hadj₁)
              | exact False.elim (caseTwo_phase1_not_adj_allTwo hq hy0 hy hadj₂))
  intro t ht; rw [caseTwoSeed_eq_map, caseTwoSeed_eq_map]; exact h t ht

/-- Phase 1 of Case 2 (`main.tex:656--658`): for `3 ≤ n`, `3 ≤ q`, and `t ≤ M`,
`neighborBootstrapSet 2 (caseTwoSeed n q A₀) t =`
`caseTwoSeed n q (neighborBootstrapSet 2 A₀ t)`. -/
theorem neighborBootstrapSet_caseTwoSeed_le {n q : ℕ} [NeZero q] (hn : 3 ≤ n) (hq : 3 ≤ q)
    (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1)) :
    ∀ t ≤ M,
      (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀) t =
        caseTwoSeed n q ((uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact caseTwo_phase1_aux hq A₀ hzero

private lemma not_mem_caseTwoStep2_one_of_lastTwo_ne {k q : ℕ} [NeZero q]
    {z : Fin (k + 2) → Fin q}
    (hz : (z (idxK k) ≠ 0 ∧ z (idxK k) ≠ 1) ∨ (z (idxK1 k) ≠ 0 ∧ z (idxK1 k) ≠ 1)) :
    z ∉ caseTwoStep2 (k + 3) q 1 := by
  rw [caseTwoStep2_eq_B₂]
  let C₀ := (prefixStarCube k 2 q).vertFinset ∪ (middleStarCubeTwo k 0 q 1 1).vertFinset
  have h12 : idxK k ≠ idxK1 k := Fin.ne_of_val_ne (by simp)
  have hC₀_eq : ∀ w ∈ C₀, w (idxK k) = w (idxK1 k) ∧ (w (idxK k) = 0 ∨ w (idxK k) = 1) := by
    intro w hw; simp only [C₀, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
      mem_verts_prefixStarCube, mem_verts_middleStarCubeTwo] at hw
    rcases hw with hw1 | ⟨_, hw1, hw2⟩
    · exact ⟨(hw1 (idxK k) le_rfl).trans (hw1 (idxK1 k) (Nat.le_succ k)).symm,
        Or.inl (hw1 (idxK k) le_rfl)⟩
    · exact ⟨hw1.trans hw2.symm, Or.inr hw1⟩
  have hhalf : ∀ a b : Fin (k + 2), a ≠ b →
      (∀ w ∈ C₀, w a = w b ∧ (w a = 0 ∨ w a = 1)) → z a ≠ 0 → z a ≠ 1 →
      z ∉ (uniformHammingGraph (k + 2) q).neighborBootstrapStep 2 C₀ := by
    intro a b hab hC ha0 ha1
    refine not_mem_neighborBootstrapStep_of_subsingleton (fun h ↦ (hC z h).2.elim ha0 ha1)
      fun w₁ hw₁ h₁ w₂ hw₂ h₂ ↦ ?_
    have honly (w : Fin (k + 2) → Fin q) (hw : w ∈ C₀)
        (hadj : (uniformHammingGraph (k + 2) q).Adj z w) : w = Function.update z a (z b) := by
      obtain ⟨heqw, hw01⟩ := hC w hw; rw [uniformHammingGraph_adj] at hadj
      obtain ⟨p, _, heq⟩ := hadj
      have hp : p = a := by
        by_contra hne; exact hw01.elim (fun h ↦ ha0 ((heq a (Ne.symm hne)).trans h))
          (fun h ↦ ha1 ((heq a (Ne.symm hne)).trans h))
      funext r; by_cases hr : r = a
      · rw [hr, Function.update_self, heqw, ← heq b (hp ▸ hab.symm)]
      · rw [Function.update_of_ne hr, ← heq r (hp ▸ hr)]
    exact (honly w₁ hw₁ h₁).trans (honly w₂ hw₂ h₂).symm
  rcases hz with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact hhalf (idxK k) (idxK1 k) h12 hC₀_eq h0 h1
  · exact hhalf (idxK1 k) (idxK k) h12.symm
      (fun w hw ↦ ⟨(hC₀_eq w hw).1.symm, (hC₀_eq w hw).1 ▸ (hC₀_eq w hw).2⟩) h0 h1

private lemma not_mem_caseTwoStep2_two_of_lastTwo_ne {k q : ℕ} [NeZero q]
    {y : Fin (k + 2) → Fin q} (hy10 : y (idxK k) ≠ 0) (hy11 : y (idxK k) ≠ 1)
    (hy20 : y (idxK1 k) ≠ 0) (hy21 : y (idxK1 k) ≠ 1) :
    y ∉ caseTwoStep2 (k + 3) q 2 := by
  have hy1 := not_mem_caseTwoStep2_one_of_lastTwo_ne (k := k) (z := y) (Or.inl ⟨hy10, hy11⟩)
  rw [caseTwoStep2_eq_B₂] at hy1 ⊢; rw [neighborBootstrapSet_succ]
  refine not_mem_neighborBootstrapStep_of_subsingleton hy1 fun w₁ hw₁ hadj₁ _ _ _ ↦ ?_
  exfalso; rw [uniformHammingGraph_adj] at hadj₁; obtain ⟨p, _, heq⟩ := hadj₁
  have h12 : idxK k ≠ idxK1 k := Fin.ne_of_val_ne (by simp)
  have hmem1 : w₁ ∈ caseTwoStep2 (k + 3) q 1 := by rwa [caseTwoStep2_eq_B₂]
  by_cases hp1 : p = idxK k
  · exact not_mem_caseTwoStep2_one_of_lastTwo_ne (Or.inr
      ⟨by rw [← heq (idxK1 k) (hp1 ▸ h12.symm)]; exact hy20,
       by rw [← heq (idxK1 k) (hp1 ▸ h12.symm)]; exact hy21⟩) hmem1
  · exact not_mem_caseTwoStep2_one_of_lastTwo_ne (Or.inl
      ⟨by rw [← heq (idxK k) (Ne.symm hp1)]; exact hy10,
       by rw [← heq (idxK k) (Ne.symm hp1)]; exact hy11⟩) hmem1

private lemma le_weightPrefixSuffix_two_of {k q : ℕ} [NeZero q] {u v : Fin q}
    {y : Fin (k + 2) → Fin q} {m : ℕ} (hpre : ∃ r : Fin (k + 2), r.1 < k ∧ y r ≠ 0)
    (hu : y (idxK k) = u) (hv : y (idxK1 k) = v)
    (hcard : m ≤ #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0}) :
    m ≤ weightPrefixSuffix (d := 2) (by omega) k ![u, v] y := by
  rw [weightPrefixSuffix_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpre,
    (suffix_two_iff (k := k) (l := 0)).mpr ⟨hu, hv⟩⟩ h, show (k + 2) - 2 = k by omega]
  exact hcard

private lemma card_prefix_nonzero_eq_of_forall {k q : ℕ} [NeZero q] {y : Fin (k + 2) → Fin q}
    (h : ∀ r : Fin (k + 2), r.1 < k → y r ≠ 0) :
    #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0} = k := by
  rw [show (Finset.univ.filter fun r : Fin (k + 2) ↦ r.1 < k ∧ y r ≠ 0) =
    Finset.univ.filter fun r : Fin (k + 2) ↦ r.1 < k by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hr, _⟩ ↦ hr, fun hr ↦ ⟨hr, h r hr⟩⟩]
  exact card_fin_filter_lt (by omega)

private lemma card_prefix_nonzero_ge_pred_of_ne {k q : ℕ} [NeZero q] (y : Fin (k + 2) → Fin q)
    (p : Fin (k + 2)) (h : ∀ r : Fin (k + 2), r.1 < k → r ≠ p → y r ≠ 0) :
    k - 1 ≤ #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0} := by
  have hsub : (Finset.univ.filter fun r : Fin (k + 2) ↦ r.1 < k).erase p ⊆
      Finset.univ.filter fun r : Fin (k + 2) ↦ r.1 < k ∧ y r ≠ 0 := fun r hr ↦ by
    rw [Finset.mem_erase] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨hr.2, h r hr.2 hr.1⟩
  have hcard : #{r : Fin (k + 2) | r.1 < k} = k := card_fin_filter_lt (by omega)
  have := Finset.card_le_card hsub
  have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun r : Fin (k + 2) ↦ r.1 < k)
    (a := p); omega

private lemma not_mem_caseTwoStep2_lastTwo_ne {k q : ℕ} [NeZero q] (hq : 3 ≤ q) {s : ℕ}
    {y : Fin (k + 2) → Fin q} (hy10 : y (idxK k) ≠ 0) (hy11 : y (idxK k) ≠ 1)
    (hy20 : y (idxK1 k) ≠ 0) (hy21 : y (idxK1 k) ≠ 1)
    (hcond : 3 ≤ s → 1 ≤ k ∧ (∃ r : Fin (k + 2), r.1 < k ∧ y r ≠ 0) ∧
      s - 2 ≤ #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0}) :
    y ∉ caseTwoStep2 (k + 3) q s := by
  by_cases hs2 : s ≤ 2
  · intro hm; exact not_mem_caseTwoStep2_two_of_lastTwo_ne hy10 hy11 hy20 hy21
      (by rw [caseTwoStep2_eq_B₂] at hm ⊢; exact neighborBootstrapSet_mono_time 2 _ hs2 hm)
  · obtain ⟨hk1, hpre, hcard⟩ := hcond (by omega)
    have h10 : (1 : Fin q) ≠ 0 := fin_one_ne_zero (by omega)
    rw [caseTwoStep2_eq_B₂]
    exact (not_mem_neighborBootstrapSet_prefix_middleTwo (k := k) (l := 0) (q := q)
      h10 h10).2.2.2.2.2.2 s (y (idxK k)) (y (idxK1 k)) y (by omega) hy10 hy11 hy20 hy21
      (le_weightPrefixSuffix_two_of hpre rfl rfl hcard)

private lemma allTwo_not_mem_caseTwoStep2 {k q : ℕ} [NeZero q] (hq : 3 ≤ q) {s : ℕ}
    (hs : s ≤ k + 2) :
    (fun _ : Fin (k + 2) ↦ (2 : Fin q)) ∉ caseTwoStep2 (k + 3) q s := by
  have h20 := fin_two_ne_zero hq; have h21 := fin_two_ne_one hq
  refine not_mem_caseTwoStep2_lastTwo_ne hq h20 h21 h20 h21 fun hs3 ↦
    ⟨by omega, ⟨⟨0, by omega⟩, by dsimp; omega, h20⟩, ?_⟩
  rw [card_prefix_nonzero_eq_of_forall fun _ _ ↦ h20]; omega

private lemma not_mem_caseTwoStep2_of_eq_two_last {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {s : ℕ} (hs : s ≤ k + 1) {y : Fin (k + 2) → Fin q}
    (hpre : ∃ r : Fin (k + 2), r.1 < k ∧ y r ≠ 0)
    (hcard : k ≤ #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0})
    (hy2 : y (idxK k) = 2 ∨ y (idxK1 k) = 2) :
    y ∉ caseTwoStep2 (k + 3) q s := by
  have h10 := fin_one_ne_zero (by omega : 2 ≤ q)
  have h20 := fin_two_ne_zero hq; have h21 := fin_two_ne_one hq
  have hST6 := not_mem_neighborBootstrapSet_prefix_middleTwo (k := k) (l := 0) (q := q) h10 h10
  have hgo {t} (hst : s ≤ t) (h : y ∉ (uniformHammingGraph (k + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k 2 q).vertFinset ∪ (middleStarCubeTwo k 0 q 1 1).vertFinset) t) :
      y ∉ caseTwoStep2 (k + 3) q s := by
    rw [caseTwoStep2_eq_B₂]; exact fun hm ↦ h (neighborBootstrapSet_mono_time 2 _ hst hm)
  rcases hy2 with hy1 | hy2
  · by_cases hv0 : y (idxK1 k) = 0
    · exact hgo (le_max_left _ _) (hST6.2.2.2.1 (max s 2) 2 y (le_max_right _ _) h20 h21
        (le_weightPrefixSuffix_two_of hpre hy1 hv0 (by omega)))
    · by_cases hv1 : y (idxK1 k) = 1
      · exact hgo (le_max_left _ _) (hST6.2.2.2.2.2.1 (max s 2) 2 y (le_max_right _ _) h20
          (le_weightPrefixSuffix_two_of hpre hy1 hv1 (by omega)))
      · exact not_mem_caseTwoStep2_lastTwo_ne hq (hy1 ▸ h20) (hy1 ▸ h21) hv0 hv1
          fun _ ↦ ⟨by rcases hpre with ⟨r, hr, _⟩; omega, hpre, by omega⟩
  · by_cases hu0 : y (idxK k) = 0
    · exact hgo (le_max_left _ _) (hST6.2.2.1 (max s 2) 2 y (le_max_right _ _) h20 h21
        (le_weightPrefixSuffix_two_of hpre hu0 hy2 (by omega)))
    · by_cases hu1 : y (idxK k) = 1
      · exact hgo (le_max_left _ _) (hST6.2.2.2.2.1 (max s 2) 2 y (le_max_right _ _) h20
          (le_weightPrefixSuffix_two_of hpre hu1 hy2 (by omega)))
      · exact not_mem_caseTwoStep2_lastTwo_ne hq hu0 hu1 (hy2 ▸ h20) (hy2 ▸ h21)
          fun _ ↦ ⟨by rcases hpre with ⟨r, hr, _⟩; omega, hpre, by omega⟩

private lemma adj_allTwo_not_mem_caseTwoStep2 {k q : ℕ} [NeZero q] (hq : 3 ≤ q) {s : ℕ}
    (hs : s ≤ k + 1) {y : Fin (k + 2) → Fin q}
    (hadj : (uniformHammingGraph (k + 2) q).Adj (fun _ ↦ 2) y) :
    y ∉ caseTwoStep2 (k + 3) q s := by
  have h20 := fin_two_ne_zero hq; have h21 := fin_two_ne_one hq
  rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
  have hj12 : idxK k ≠ idxK1 k := Fin.ne_of_val_ne (by simp)
  by_cases hk0 : k = 0
  · subst hk0; intro hmem
    have hmem1 : y ∈ caseTwoStep2 3 q 1 := by
      rw [caseTwoStep2_eq_B₂] at hmem ⊢; exact neighborBootstrapSet_mono_time 2 _ (by omega) hmem
    by_cases hp1 : p = idxK 0
    · exact not_mem_caseTwoStep2_one_of_lastTwo_ne (Or.inr
        ⟨(heq (idxK1 0) (hp1 ▸ hj12.symm)) ▸ h20, (heq (idxK1 0) (hp1 ▸ hj12.symm)) ▸ h21⟩) hmem1
    · exact not_mem_caseTwoStep2_one_of_lastTwo_ne (Or.inl
        ⟨(heq (idxK 0) (Ne.symm hp1)) ▸ h20, (heq (idxK 0) (Ne.symm hp1)) ▸ h21⟩) hmem1
  · by_cases hpk : p.1 < k
    · have hy1 : y (idxK k) = 2 := (heq (idxK k) (Fin.ne_of_val_ne (by dsimp; omega))).symm
      have hy2 : y (idxK1 k) = 2 := (heq (idxK1 k) (Fin.ne_of_val_ne (by dsimp; omega))).symm
      refine not_mem_caseTwoStep2_lastTwo_ne hq (hy1 ▸ h20) (hy1 ▸ h21) (hy2 ▸ h20) (hy2 ▸ h21)
        fun hs3 ↦ ⟨by omega, ?_, ?_⟩
      · have hk2 : 2 ≤ k := by omega
        let r₀ : Fin (k + 2) := ⟨if p.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        exact ⟨r₀, by dsimp [r₀]; split_ifs <;> omega,
          by rw [← heq r₀ (Fin.ne_of_val_ne (by dsimp [r₀]; split_ifs <;> omega))]; exact h20⟩
      · have := card_prefix_nonzero_ge_pred_of_ne y p
          (fun r _ hrp ↦ by rw [← heq r hrp]; exact h20); omega
    · have hpre : ∃ r : Fin (k + 2), r.1 < k ∧ y r ≠ 0 := ⟨⟨0, by omega⟩, by dsimp; omega,
        by rw [← heq ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))]; exact h20⟩
      have hcard_eq : #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0} = k :=
        card_prefix_nonzero_eq_of_forall fun r hr ↦
          by rw [← heq r (Fin.ne_of_val_ne (by omega))]; exact h20
      have hy2 : y (idxK k) = 2 ∨ y (idxK1 k) = 2 := by
        by_cases hp1 : p = idxK k
        · exact Or.inr (heq (idxK1 k) (hp1 ▸ hj12.symm)).symm
        · exact Or.inl (heq (idxK k) (Ne.symm hp1)).symm
      exact not_mem_caseTwoStep2_of_eq_two_last hq hs hpre (by rw [hcard_eq]) hy2

private lemma adj_allTwo_bad_not_mem_caseTwoStep2_last {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {y : Fin (k + 2) → Fin q} (hadj : (uniformHammingGraph (k + 2) q).Adj (fun _ ↦ 2) y)
    (hbad : 1 ≤ badCoordCount (k + 3) q (padZeroFun (k + 2) 1 q y)) :
    y ∉ caseTwoStep2 (k + 3) q (k + 2) := by
  have h20 := fin_two_ne_zero hq; have h21 := fin_two_ne_one hq
  rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
  have hbad_p : (p.1 < k ∧ y p ≠ 0 ∧ y p ≠ 2) ∨
      ((p.1 = k ∨ p.1 = k + 1) ∧ y p ≠ 0 ∧ y p ≠ 1 ∧ y p ≠ 2) := by
    rw [badCoordCount_def, Nat.one_le_iff_ne_zero, Finset.card_ne_zero] at hbad
    obtain ⟨r, hr⟩ := hbad; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hr_lt : r.1 < k + 2 := by rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    let r' : Fin (k + 2) := ⟨r.1, hr_lt⟩
    have hyr : y r' = padZeroFun (k + 2) 1 q y r :=
      (padZeroFun_lt (r := k + 2) (d := 1) y hr_lt).symm
    have hreq : r' = p := by
      by_contra hrp; have heqr := (heq r' hrp).symm; rw [hyr] at heqr
      rcases hr with ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ <;> exact h2 heqr
    rw [← hreq]; rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by dsimp [r']; omega, by rwa [hyr], by rwa [hyr]⟩
    · exact Or.inr ⟨by dsimp [r']; omega, by rwa [hyr], by rwa [hyr], by rwa [hyr]⟩
  have hj12 : idxK k ≠ idxK1 k := Fin.ne_of_val_ne (by simp)
  rcases hbad_p with ⟨hpk, hp0, _⟩ | ⟨hp01, hp0, hp1, _⟩
  · have hy1 : y (idxK k) = 2 := (heq (idxK k) (Fin.ne_of_val_ne (by dsimp; omega))).symm
    have hy2 : y (idxK1 k) = 2 := (heq (idxK1 k) (Fin.ne_of_val_ne (by dsimp; omega))).symm
    have hcard_eq : #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0} = k :=
      card_prefix_nonzero_eq_of_forall fun r _ ↦ by
        by_cases hrp : r = p <;> [exact hrp ▸ hp0; exact (heq r hrp) ▸ h20]
    exact not_mem_caseTwoStep2_lastTwo_ne hq (hy1 ▸ h20) (hy1 ▸ h21) (hy2 ▸ h20) (hy2 ▸ h21)
      fun _ ↦ ⟨by omega, ⟨p, hpk, hp0⟩, by omega⟩
  · have hcond : 3 ≤ k + 2 → 1 ≤ k ∧ (∃ r : Fin (k + 2), r.1 < k ∧ y r ≠ 0) ∧
        k + 2 - 2 ≤ #{r : Fin (k + 2) | r.1 < k ∧ y r ≠ 0} := fun _ ↦
      ⟨by omega, ⟨⟨0, by omega⟩, by dsimp; omega,
        (heq ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))) ▸ h20⟩,
        by rw [card_prefix_nonzero_eq_of_forall fun r hr ↦
          (heq r (Fin.ne_of_val_ne (by omega))) ▸ h20]; omega⟩
    by_cases hpj : p = idxK k
    · subst hpj; have hy2 : y (idxK1 k) = 2 := (heq (idxK1 k) hj12.symm).symm
      exact not_mem_caseTwoStep2_lastTwo_ne hq hp0 hp1 (hy2 ▸ h20) (hy2 ▸ h21) hcond
    · have hpj2 : p = idxK1 k :=
        Fin.ext (by rcases hp01 with h' | h' <;> [exact absurd (Fin.ext h') hpj; exact h'])
      subst hpj2; have hy1 : y (idxK k) = 2 := (heq (idxK k) hj12).symm
      exact not_mem_caseTwoStep2_lastTwo_ne hq (hy1 ▸ h20) (hy1 ▸ h21) hp0 hp1 hcond

private lemma caseTwo_phase2_init {k q : ℕ} [NeZero q] :
    caseTwoSeed (k + 3) q (Finset.univ : Finset (Fin k → Fin q)) =
      (caseTwoStep2 (k + 3) q 0).map (padZeroEmb (k + 2) 1 q).toEmbedding ∪
        {fun _ ↦ 2} := by
  rw [caseTwoSeed_eq_map, map_univ_padZeroEmb, caseTwoStep2_eq_B₂, neighborBootstrapSet_zero,
    Finset.map_union]
  have hp : (prefixStarCube k 3 q).vertFinset =
      (prefixStarCube k 2 q).vertFinset.map (padZeroEmb (k + 2) 1 q).toEmbedding := by
    ext x; simp only [HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    refine ⟨fun hx ↦ ⟨fun i ↦ x ⟨i.1, by omega⟩, fun i hi ↦ hx ⟨i.1, by omega⟩ hi,
      funext fun i ↦ ?_⟩, fun ⟨y, hy, hyx⟩ i hi ↦ ?_⟩
    · by_cases hi2 : i.1 < k + 2 <;> [exact padZeroEmb_apply_lt _ hi2;
        exact (padZeroEmb_apply_ge _ (by omega)).trans (hx i (by omega)).symm]
    · rw [← hyx]; by_cases hi2 : i.1 < k + 2
      · exact (padZeroEmb_apply_lt y hi2).trans (hy _ hi)
      · exact padZeroEmb_apply_ge y (by omega)
  have hm : (middleStarCubeTwo k 0 q 1 1).vertFinset =
      {fun i : Fin (k + 2) ↦ if i.1 = k ∨ i.1 = k + 1 then (1 : Fin q) else 0} := by
    ext y; simp only [HammingSubcube.mem_vertFinset_iff, mem_verts_middleStarCubeTwo,
      Finset.mem_singleton, funext_iff]
    refine ⟨fun ⟨hy0, hy1, hy2⟩ i ↦ ?_, fun h ↦ ⟨fun i hi ↦
      (h i).trans (ite_eq_right_iff.mpr fun h' ↦ by omega),
      (h ⟨k + 0, by omega⟩).trans (by simp), (h ⟨k + 0 + 1, by omega⟩).trans (by simp)⟩⟩
    by_cases hik : i.1 < k
    · rw [hy0 i hik]; exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
    · rcases (show i.1 = k ∨ i.1 = k + 1 by omega) with h | h <;>
        [rw [show i = ⟨k + 0, by omega⟩ from Fin.ext (by omega), hy1];
         rw [show i = ⟨k + 0 + 1, by omega⟩ from Fin.ext (by omega), hy2]] <;> simp
  have hpt : ({fun i : Fin (k + 3) ↦ if i.1 = k ∨ i.1 = k + 1 then (1 : Fin q) else 0} :
        Finset _) =
      ({fun i : Fin (k + 2) ↦ if i.1 = k ∨ i.1 = k + 1 then (1 : Fin q) else 0} : Finset _).map
        (padZeroEmb (k + 2) 1 q).toEmbedding := by
    rw [Finset.map_singleton]; congr 1; funext i; dsimp
    by_cases hi2 : i.1 < k + 2
    · rw [padZeroEmb_apply_lt _ hi2]
    · rw [padZeroEmb_apply_ge _ (Nat.le_of_not_lt hi2)]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hp, hm, ← hpt, Finset.union_assoc, Finset.singleton_union]

private lemma not_mem_step_caseTwoStep2_union_allTwo {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {s : ℕ} (hs : s ≤ k + 2) {C : Finset (Fin (k + 2) → Fin q)}
    (hC : C = caseTwoStep2 (k + 3) q s) {x : Fin (k + 3) → Fin q}
    (hx_not : x ∉ C.map (padZeroEmb (k + 2) 1 q).toEmbedding ∪ {fun _ ↦ 2})
    (hx0 : x (idxLast k) ≠ 0)
    (h_adj : x (idxLast k) = 2 → ∀ y ∈ C, (∀ j : Fin (k + 2), y j = x ⟨j.1, by omega⟩) →
      (uniformHammingGraph (k + 2) q).Adj (fun _ ↦ 2) y → False) :
    x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapStep 2
      (C.map (padZeroEmb (k + 2) 1 q).toEmbedding ∪ {fun _ ↦ 2}) := by
  let ptAllTwo : Fin (k + 3) → Fin q := fun _ ↦ 2
  refine not_mem_neighborBootstrapStep_of_subsingleton hx_not fun w₁ hw₁ hadj₁ w₂ hw₂ hadj₂ ↦ ?_
  have hno_pair : ∀ y ∈ C, (uniformHammingGraph (k + 3) q).Adj x (padZeroEmb (k + 2) 1 q y) →
      (uniformHammingGraph (k + 3) q).Adj x ptAllTwo → False := by
    intro y hyC hadjy hadj2; rw [uniformHammingGraph_adj] at hadjy hadj2
    obtain ⟨py, _, heqy⟩ := hadjy; obtain ⟨p2, hne2, heq2⟩ := hadj2
    have hpy : py = idxLast k := by
      by_contra hne; have heql := heqy (idxLast k) (Ne.symm hne)
      rw [padZeroEmb_apply_ge y le_rfl] at heql; exact hx0 heql
    subst hpy
    have hy_eq : ∀ i : Fin (k + 2), y i = x ⟨i.1, by omega⟩ := fun i ↦ by
      have heqi := (heqy ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))).symm
      rwa [padZeroEmb_apply_lt y i.isLt] at heqi
    by_cases hp2 : p2 = idxLast k
    · subst hp2
      have hy_all2 : y = fun _ ↦ 2 := funext fun i ↦ by
        rw [hy_eq i, heq2 ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))]
      exact allTwo_not_mem_caseTwoStep2 hq hs (hC ▸ hy_all2 ▸ hyC)
    · have hp2_lt : p2.1 < k + 2 := by
        have := p2.isLt; by_contra hge; exact hp2 (Fin.ext (by dsimp; omega))
      have hy_adj2 : (uniformHammingGraph (k + 2) q).Adj (fun _ ↦ 2) y := by
        rw [uniformHammingGraph_adj]; refine ⟨⟨p2.1, hp2_lt⟩, ?_, fun j hj ↦ ?_⟩
        · rw [hy_eq ⟨p2.1, hp2_lt⟩]; exact hne2.symm
        · have hne1 : (⟨j.1, by omega⟩ : Fin (k + 3)) ≠ p2 :=
            fun h ↦ hj (Fin.ext (congrArg Fin.val h : j.1 = p2.1))
          rw [hy_eq j, heq2 ⟨j.1, by omega⟩ hne1]
      exact h_adj (heq2 (idxLast k) (Ne.symm hp2)) y hyC hy_eq hy_adj2
  simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mem_singleton] at hw₁ hw₂
  rcases hw₁ with ⟨y₁, hy₁, rfl⟩ | rfl <;> rcases hw₂ with ⟨y₂, hy₂, rfl⟩ | rfl
  · exact padZeroEmb_adj_unique (r := k + 2) (d := 1) ⟨idxLast k, le_rfl, hx0⟩ hadj₁ hadj₂
  · exact False.elim (hno_pair y₁ hy₁ hadj₁ hadj₂)
  · exact False.elim (hno_pair y₂ hy₂ hadj₂ hadj₁)
  · rfl

private lemma caseTwo_phase2_aux {k q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    ∀ s ≤ k + 2,
      (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2
          (caseTwoSeed (k + 3) q Finset.univ) s =
        (caseTwoStep2 (k + 3) q s).map (padZeroEmb (k + 2) 1 q).toEmbedding ∪
          {fun _ ↦ 2} := by
  have h20 : (2 : Fin q) ≠ 0 := fin_two_ne_zero hq
  let ptAllTwo : Fin (k + 3) → Fin q := fun _ ↦ 2
  intro s hs; induction s with
  | zero => exact caseTwo_phase2_init
  | succ s ih =>
    have ih' := ih (Nat.le_of_succ_le hs)
    let C : Finset (Fin (k + 2) → Fin q) := caseTwoStep2 (k + 3) q s
    have hC_succ : caseTwoStep2 (k + 3) q (s + 1) =
        (uniformHammingGraph (k + 2) q).neighborBootstrapStep 2 C := by
      simp [C, caseTwoStep2_eq_B₂, neighborBootstrapSet_succ]
    rw [neighborBootstrapSet_succ, ih']
    refine Finset.Subset.antisymm ?_ (Finset.union_subset ?_
      (Finset.singleton_subset_iff.mpr (subset_neighborBootstrapStep 2 _
        (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
    · intro x hx
      by_cases hx0 : x ∈ C.map (padZeroEmb (k + 2) 1 q).toEmbedding ∪ {ptAllTwo}
      · exact Finset.union_subset_union_left (Finset.map_subset_map.mpr
          (hC_succ ▸ subset_neighborBootstrapStep 2 C)) hx0
      · by_cases hx_last : x (idxLast k) = 0
        · by_cases hadj2 : (uniformHammingGraph (k + 3) q).Adj x ptAllTwo
          · exfalso; rw [uniformHammingGraph_adj] at hadj2; obtain ⟨p, _, heq2⟩ := hadj2
            have hp : p = idxLast k := by
              by_contra hne; exact h20 ((heq2 (idxLast k) (Ne.symm hne)).symm.trans hx_last)
            subst hp
            have hx_eq2 : x = padZeroEmb (k + 2) 1 q (fun _ ↦ 2) := funext fun i ↦ by
              by_cases hi : i.1 < k + 2
              · rw [heq2 i (Fin.ne_of_val_ne (by dsimp; omega)), padZeroEmb_apply_lt _ hi]
              · rw [(Fin.ext (by dsimp; omega) : i = idxLast k), hx_last,
                  padZeroEmb_apply_ge _ le_rfl]
            have honly : ∀ w ∈ C.map (padZeroEmb (k + 2) 1 q).toEmbedding ∪ {ptAllTwo},
                (uniformHammingGraph (k + 3) q).Adj x w → w = ptAllTwo := fun w hw hadjw ↦ by
              simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
                Finset.mem_singleton] at hw
              rcases hw with ⟨y : Fin (k + 2) → Fin q, hyC, rfl⟩ | rfl
              · change (uniformHammingGraph (k + 3) q).Adj x (padZeroEmb (k + 2) 1 q y) at hadjw
                rw [hx_eq2, (padZeroEmb (k + 2) 1 q).map_adj_iff] at hadjw
                exact False.elim (adj_allTwo_not_mem_caseTwoStep2 hq (by omega : s ≤ k + 1)
                  hadjw hyC)
              · rfl
            exact not_mem_neighborBootstrapStep_of_subsingleton hx0
              (fun w₁ hw₁ h₁ w₂ hw₂ h₂ ↦ (honly w₁ hw₁ h₁).trans (honly w₂ hw₂ h₂).symm) hx
          · have hx_step : x ∈ (uniformHammingGraph (k + 3) q).neighborBootstrapStep 2
                (C.map (padZeroEmb (k + 2) 1 q).toEmbedding) := by
              rw [mem_neighborBootstrapStep]; refine Or.inr ?_
              have hfilt : (C.map (padZeroEmb (k + 2) 1 q).toEmbedding ∪ {ptAllTwo}).filter
                  ((uniformHammingGraph (k + 3) q).Adj x) =
                  (C.map (padZeroEmb (k + 2) 1 q).toEmbedding).filter
                    ((uniformHammingGraph (k + 3) q).Adj x) := Finset.ext fun w ↦ by
                simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
                exact ⟨fun ⟨hw, ha⟩ ↦ ⟨hw.elim id fun h ↦ absurd (h ▸ ha) hadj2, ha⟩,
                  fun ⟨hw, ha⟩ ↦ ⟨Or.inl hw, ha⟩⟩
              rw [← hfilt]; exact (mem_neighborBootstrapStep.mp hx).resolve_left hx0
            rw [Embedding.map_neighborBootstrapStep_of_isNeighborClosed (padZeroEmb (k + 2) 1 q)
              (isNeighborClosed_map_univ_padZeroEmb (r := k + 2) (d := 1) (q := q)),
              ← hC_succ] at hx_step
            exact Finset.mem_union_left _ hx_step
        · exact absurd hx (not_mem_step_caseTwoStep2_union_allTwo hq (by omega) rfl hx0 hx_last
            (fun _ y hyC _ hadj2 ↦ adj_allTwo_not_mem_caseTwoStep2 hq (by omega : s ≤ k + 1)
              hadj2 hyC))
    · rw [hC_succ, ← Embedding.map_neighborBootstrapStep_of_isNeighborClosed
        (padZeroEmb (k + 2) 1 q)
        (isNeighborClosed_map_univ_padZeroEmb (r := k + 2) (d := 1) (q := q))]
      exact neighborBootstrapStep_mono_set 2 Finset.subset_union_left

private lemma neighborBootstrapSet_caseTwoSeed_add_aux {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (A₀ : Finset (Fin k → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin k → Fin q) ∉
      (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ (M - 1)) :
    ∀ s ≤ k + 2,
      (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 (caseTwoSeed (k + 3) q A₀)
          (M + s) =
        (caseTwoStep2 (k + 3) q s).image (padZeroFun (k + 2) 1 q) ∪ {fun _ ↦ 2} := by
  intro s hs
  rw [neighborBootstrapSet_add, caseTwo_phase1_aux hq A₀ hzero M le_rfl, hAM,
    caseTwo_phase2_aux hq s hs, Finset.map_eq_image]; rfl

/-- Phase 2 of Case 2 (`main.tex:659--680`): for `3 ≤ n`, `3 ≤ q`, and `s ≤ n - 1`,
if `neighborBootstrapSet 2 A₀ M = Finset.univ` and `0 ∉ neighborBootstrapSet 2 A₀ (M - 1)` when
`0 < M`, then `neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + s)` splits as
`(caseTwoStep2 n q s).image padZeroLast ∪ {[2]^n}`. -/
theorem neighborBootstrapSet_caseTwoSeed_add {n q : ℕ} [NeZero q] (hn : 3 ≤ n) (hq : 3 ≤ q)
    (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1)) :
    ∀ s ≤ n - 1,
      (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + s) =
        (caseTwoStep2 n q s).image (fun y i ↦ if h : i.1 < n - 1 then y ⟨i.1, h⟩ else 0) ∪
          {fun _ ↦ 2} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact neighborBootstrapSet_caseTwoSeed_add_aux hq A₀ hAM hzero

private lemma isNeighborPercolating_caseTwoSeed_aux {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {A₀ : Finset (Fin k → Fin q)}
    (hA₀ : (uniformHammingGraph k q).IsNeighborPercolating 2 A₀) :
    (uniformHammingGraph (k + 3) q).IsNeighborPercolating 2 (caseTwoSeed (k + 3) q A₀) := by
  have h10 : (1 : Fin q) ≠ 0 := fin_one_ne_zero (by omega)
  rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ] at hA₀ ⊢
  let pt0110 : Fin (k + 3) → Fin q := fun i ↦ if i.1 = k ∨ i.1 = k + 1 then 1 else 0
  let ptAllTwo : Fin (k + 3) → Fin q := fun _ ↦ 2
  have hsub1 : (prefixStarCube k 3 q).vertFinset ⊆
      (uniformHammingGraph (k + 3) q).neighborBootstrapClosure 2 (caseTwoSeed (k + 3) q A₀) := by
    rw [← map_univ_padZeroEmb, ← hA₀, ← Embedding.map_neighborBootstrapClosure_of_isNeighborClosed
      (padZeroEmb k 3 q) isNeighborClosed_map_univ_padZeroEmb]
    exact neighborBootstrapClosure_mono 2
      (by rw [caseTwoSeed_eq_map]; exact Finset.subset_union_left)
  have hsub_pt1 : {pt0110} ⊆
      (uniformHammingGraph (k + 3) q).neighborBootstrapClosure 2 (caseTwoSeed (k + 3) q A₀) :=
    Finset.singleton_subset_iff.mpr <| subset_neighborBootstrapClosure 2 _ <|
      by rw [caseTwoSeed_eq_map]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hsub_pt2 : {ptAllTwo} ⊆
      (uniformHammingGraph (k + 3) q).neighborBootstrapClosure 2 (caseTwoSeed (k + 3) q A₀) :=
    Finset.singleton_subset_iff.mpr <| subset_neighborBootstrapClosure 2 _ <| by
      rw [caseTwoSeed_eq_map]
      exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let c₁ := prefixStarCube k 3 q; let c₂ := HammingSubcube.vertex pt0110
  have hc12 : c₁.subcubeDist c₂ = 2 := by
    rw [subcubeDist_prefixStarCube_vertex]
    have hpair : (Finset.univ.filter fun i : Fin (k + 3) ↦ k ≤ i.1 ∧ pt0110 i ≠ 0) =
        {⟨k, by omega⟩, ⟨k + 1, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, pt0110]
      exact ⟨fun ⟨_, hne⟩ ↦ by split_ifs at hne with h <;> [exact h; exact absurd rfl hne],
        fun h ↦ by rcases h with h | h <;> refine ⟨by omega, ?_⟩ <;> simp [h, h10]⟩
    rw [hpair, Finset.card_pair (Fin.ne_of_val_ne (by simp))]
  have hsup12 : c₁ ⊔ c₂ = prefixStarCube (k + 2) 1 q := by
    ext i; rw [HammingSubcube.sup_apply, prefixStarCube_apply]
    by_cases hik : i.1 < k
    · simp [c₂, hik, show i.1 < k + 2 by omega]
    · by_cases hi1 : i.1 = k ∨ i.1 = k + 1
      · simp [c₂, pt0110, hik, hi1, h10.symm, show i.1 < k + 2 by omega]
      · simp [c₂, pt0110, hik, hi1, show ¬ i.1 < k + 2 by omega]
  have hsub2 : (prefixStarCube (k + 2) 1 q).vertFinset ⊆
      (uniformHammingGraph (k + 3) q).neighborBootstrapClosure 2 (caseTwoSeed (k + 3) q A₀) := by
    have hcl := neighborBootstrapClosure_union_subcube_eq_sup
      (show c₁.subcubeDist c₂ ≤ 2 by omega)
    rw [hsup12, show c₂.vertFinset = {pt0110} by
      ext y; simp [c₂, HammingSubcube.mem_vertFinset_iff, pt0110]] at hcl
    rw [← hcl]; have hmono := neighborBootstrapClosure_mono (G := uniformHammingGraph (k + 3) q) 2
      (Finset.union_subset hsub1 hsub_pt1); rwa [neighborBootstrapClosure_idem] at hmono
  have hperc_top := (prefixStarCube_allTwo_time (k := k) hq).1
  rw [isNeighborPercolating_iff_neighborBootstrapClosure_eq_univ] at hperc_top
  refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
  rw [← hperc_top, show (HammingSubcube.vertex ptAllTwo).vertFinset = {ptAllTwo} by
    ext y; simp [HammingSubcube.mem_vertFinset_iff, ptAllTwo]]
  have hmono := neighborBootstrapClosure_mono (G := uniformHammingGraph (k + 3) q) 2
    (Finset.union_subset hsub2 hsub_pt2); rwa [neighborBootstrapClosure_idem] at hmono

/-- Any percolating seed `A₀` on `Q_{n - 3, q}` lifts to a `2`-neighbor percolating seed
`caseTwoSeed n q A₀` on `Q_{n, q}` (`main.tex:656`). -/
theorem isNeighborPercolating_caseTwoSeed {n q : ℕ} [NeZero q] (hn : 3 ≤ n) (hq : 3 ≤ q)
    {A₀ : Finset (Fin (n - 3) → Fin q)}
    (hA₀ : (uniformHammingGraph (n - 3) q).IsNeighborPercolating 2 A₀) :
    (uniformHammingGraph n q).IsNeighborPercolating 2 (caseTwoSeed n q A₀) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact isNeighborPercolating_caseTwoSeed_aux hq hA₀

/-- Case 2 lower bound for `q ≥ 3` (`main.tex:656--683`): for `3 ≤ n` and `3 ≤ q`,
`M_q(n - 3) + 2n - 1 ≤ M_q(n)`. -/
theorem maxNeighborPercolationTime_caseTwo_lower_three {n q : ℕ} (hn : 3 ≤ n) (hq : 3 ≤ q) :
    (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n - 1 ≤
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 3 = k by omega]
  obtain ⟨A₀, hA₀_perc, hA₀_time, hA₀_zero⟩ := exists_isNeighborPercolating_zero_last k q
  let M := (uniformHammingGraph k q).maxNeighborPercolationTime 2
  have hAM : (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ M = Finset.univ := by
    dsimp [M]; rw [← hA₀_time]
    exact neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hA₀_perc
  let A' := caseTwoSeed (k + 3) q A₀
  have hperc_A' := isNeighborPercolating_caseTwoSeed_aux hq hA₀_perc
  let c₁ := prefixStarCube (k + 2) 1 q
  let c₂ := HammingSubcube.vertex (fun _ : Fin (k + 3) ↦ (2 : Fin q))
  have hB_sub : (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 2)) ⊆
      c₁.vertFinset ∪ c₂.vertFinset := by
    rw [neighborBootstrapSet_caseTwoSeed_add_aux hq A₀ hAM hA₀_zero (k + 2) le_rfl]
    refine Finset.union_subset ?_ ?_
    · intro x hx; rw [Finset.mem_image] at hx; obtain ⟨y, _, rfl⟩ := hx
      exact Finset.mem_union_left _ (HammingSubcube.mem_vertFinset_iff.mpr
        (mem_verts_prefixStarCube.mpr fun i hi ↦ padZeroFun_ge y hi))
    · intro x hx; rw [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_union_right _ (by simp [c₂, HammingSubcube.mem_vertFinset_iff])
  obtain ⟨hperc_c, htime⟩ := prefixStarCube_allTwo_time (k := k) hq
  have hc_ne : (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2
      (c₁.vertFinset ∪ c₂.vertFinset) (k + 2) ≠ Finset.univ := by
    rw [← lt_neighborBootstrapTime_iff_of_isNeighborPercolating hperc_c, htime]; omega
  have hA'_ne : (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A'
      (M + (k + 2) + (k + 2)) ≠ Finset.univ := fun huniv ↦ hc_ne <|
    Finset.Subset.antisymm (Finset.subset_univ _) <| by
      rw [← huniv, neighborBootstrapSet_add]; exact neighborBootstrapSet_mono_set 2 hB_sub (k + 2)
  have hlt := (lt_neighborBootstrapTime_iff_of_isNeighborPercolating hperc_A').mpr hA'_ne
  have := neighborBootstrapTime_le_maxNeighborPercolationTime hperc_A'; omega

private lemma badCoordCount_eq_of_adj_last {k q : ℕ} [NeZero q] {x w : Fin (k + 3) → Fin q}
    (heq : ∀ j : Fin (k + 3), j ≠ idxLast k → x j = w j) :
    badCoordCount (k + 3) q x = badCoordCount (k + 3) q w :=
  badCoordCount_eq_of_eq_lt (n := k + 3) (by omega)
    fun i hi ↦ heq i (Fin.ne_of_val_ne (by dsimp; omega))

private lemma not_mem_step_update_last_zero {k q : ℕ} [NeZero q]
    {S : Finset (Fin (k + 3) → Fin q)} {x : Fin (k + 3) → Fin q} (hx : x ∉ S)
    (hother : ∀ w ∈ S, ∀ p : Fin (k + 3), p ≠ idxLast k → (∀ j, j ≠ p → x j = w j) → False)
    (hlast_nz : ∀ w ∈ S, (∀ j, j ≠ idxLast k → x j = w j) → w (idxLast k) ≠ 0 → False) :
    x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapStep 2 S := by
  refine not_mem_neighborBootstrapStep_of_subsingleton hx fun w₁ hw₁ hadj₁ w₂ hw₂ hadj₂ ↦ ?_
  have honly : ∀ w ∈ S, (uniformHammingGraph (k + 3) q).Adj x w →
      w = Function.update x (idxLast k) 0 := by
    intro w hw hadj; rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
    have hp : p = idxLast k := by by_contra hne; exact hother w hw p hne heq
    subst hp; have hw0 : w (idxLast k) = 0 := by by_contra hw0'; exact hlast_nz w hw heq hw0'
    funext i; by_cases hi : i = idxLast k
    · subst hi; rw [Function.update_self, hw0]
    · rw [Function.update_of_ne hi, ← heq i hi]
  exact (honly w₁ hw₁ hadj₁).trans (honly w₂ hw₂ hadj₂).symm

private lemma claim_subset_I_aux {k q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (A₀ : Finset (Fin k → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin k → Fin q) ∉
      (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ (M - 1)) :
    let A' := caseTwoSeed (k + 3) q A₀
    (∀ x : Fin (k + 3) → Fin q, x (idxLast k) ≠ 0 → x (idxLast k) ≠ 2 →
      x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 3))) ∧
    ∀ m : ℕ,
      (∀ x : Fin (k + 3) → Fin q, x (idxLast k) = 2 → m + 1 ≤ badCoordCount (k + 3) q x →
        x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 3) + m)) ∧
      (∀ l : Fin q, l ≠ 0 → l ≠ 2 → ∀ x : Fin (k + 3) → Fin q, x (idxLast k) = l →
        m + 1 ≤ badCoordCount (k + 3) q x →
        x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 3) + m + 1)) := by
  let A' := caseTwoSeed (k + 3) q A₀
  have hB_last : (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 2)) =
      (caseTwoStep2 (k + 3) q (k + 2)).map (padZeroEmb (k + 2) 1 q).toEmbedding ∪
        {fun _ ↦ 2} := by
    rw [neighborBootstrapSet_add, caseTwo_phase1_aux (k := k) hq A₀ hzero M le_rfl, hAM,
      caseTwo_phase2_aux hq (k + 2) le_rfl]
  have hx_not_B {x : Fin (k + 3) → Fin q} (hx0 : x (idxLast k) ≠ 0) (hx2 : x ≠ fun _ ↦ 2) :
      x ∉ (caseTwoStep2 (k + 3) q (k + 2)).map (padZeroEmb (k + 2) 1 q).toEmbedding ∪
        {fun _ ↦ 2} := by
    simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mem_singleton]
    rintro (⟨y : Fin (k + 2) → Fin q, _, rfl⟩ | rfl) <;>
      [exact hx0 (padZeroEmb_apply_ge y le_rfl); exact hx2 rfl]
  have hnot_last_ne : ∀ x : Fin (k + 3) → Fin q, x (idxLast k) ≠ 0 → x (idxLast k) ≠ 2 →
      x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 3)) := by
    intro x hx0 hx2
    rw [show M + (k + 3) = (M + (k + 2)) + 1 by omega, neighborBootstrapSet_succ, hB_last]
    exact not_mem_step_caseTwoStep2_union_allTwo hq le_rfl rfl
      (hx_not_B hx0 fun h ↦ hx2 (congrFun h _)) hx0 fun h2 _ _ _ _ ↦ hx2 h2
  refine ⟨hnot_last_ne, fun m ↦ ?_⟩
  induction m with
  | zero =>
    have hbase2 : ∀ x : Fin (k + 3) → Fin q, x (idxLast k) = 2 → 1 ≤ badCoordCount (k + 3) q x →
        x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A' (M + (k + 3) + 0) := by
      intro x hx2 hbad
      rw [show M + (k + 3) + 0 = (M + (k + 2)) + 1 by omega, neighborBootstrapSet_succ, hB_last]
      have hx_not := hx_not_B (hx2 ▸ fin_two_ne_zero hq) fun h ↦ by
        have hbc0 : badCoordCount (k + 3) q (fun _ ↦ 2) = 0 := by simp [badCoordCount_def]
        rw [h, hbc0] at hbad; omega
      exact not_mem_step_caseTwoStep2_union_allTwo hq le_rfl rfl hx_not
        (hx2 ▸ fin_two_ne_zero hq) fun _ y hyC hy_eq hy_adj2 ↦
        adj_allTwo_bad_not_mem_caseTwoStep2_last hq hy_adj2 (by
          rwa [badCoordCount_eq_of_eq_lt (by omega)
            fun i hi ↦ by rw [padZeroFun_lt y hi, hy_eq ⟨i.1, hi⟩]]) hyC
    refine ⟨hbase2, fun l hl0 hl2 x hxl hbad ↦ ?_⟩
    rw [show M + (k + 3) + 0 + 1 = (M + (k + 3)) + 1 by omega, neighborBootstrapSet_succ]
    refine not_mem_step_update_last_zero (hnot_last_ne x (hxl ▸ hl0) (hxl ▸ hl2))
      (fun w hw p hne heq ↦ let hwl := (heq (idxLast k) (Ne.symm hne)).symm.trans hxl
        hnot_last_ne w (hwl ▸ hl0) (hwl ▸ hl2) hw)
      (fun w hw heq hw0' ↦ by
        by_cases hw2 : w (idxLast k) = 2
        · exact hbase2 w hw2 (by rwa [← badCoordCount_eq_of_adj_last heq]) hw
        · exact hnot_last_ne w hw0' hw2 hw)
  | succ m ih =>
    have hstep2 : ∀ x : Fin (k + 3) → Fin q, x (idxLast k) = 2 →
        m + 1 + 1 ≤ badCoordCount (k + 3) q x →
        x ∉ (uniformHammingGraph (k + 3) q).neighborBootstrapSet 2 A'
          (M + (k + 3) + (m + 1)) := by
      intro x hx2 hbad
      rw [show M + (k + 3) + (m + 1) = (M + (k + 3) + m) + 1 by omega, neighborBootstrapSet_succ]
      refine not_mem_step_update_last_zero (ih.1 x hx2 (by omega))
        (fun w hw p hne heq ↦ ih.1 w ((heq (idxLast k) (Ne.symm hne)).symm.trans hx2)
          (Nat.le_of_succ_le_succ (hbad.trans (badCoordCount_le_add_one heq))) hw)
        (fun w hw heq hw0' ↦ by
          have hbad_w : m + 1 ≤ badCoordCount (k + 3) q w := by
            rw [← badCoordCount_eq_of_adj_last heq]; omega
          by_cases hw2 : w (idxLast k) = 2
          · exact ih.1 w hw2 hbad_w hw
          · exact ih.2 (w (idxLast k)) hw0' hw2 w rfl hbad_w
              (neighborBootstrapSet_mono_time 2 A' (by omega) hw))
    refine ⟨hstep2, fun l hl0 hl2 x hxl hbad ↦ ?_⟩
    rw [show M + (k + 3) + (m + 1) + 1 = (M + (k + 3) + m + 1) + 1 by omega,
      neighborBootstrapSet_succ]
    refine not_mem_step_update_last_zero (ih.2 l hl0 hl2 x hxl (by omega))
      (fun w hw p hne heq ↦ ih.2 l hl0 hl2 w ((heq (idxLast k) (Ne.symm hne)).symm.trans hxl)
        (Nat.le_of_succ_le_succ (hbad.trans (badCoordCount_le_add_one heq))) hw)
      (fun w hw heq hw0' ↦ by
        have hbad_w : m + 1 + 1 ≤ badCoordCount (k + 3) q w :=
          (badCoordCount_eq_of_adj_last heq).symm ▸ hbad
        by_cases hw2 : w (idxLast k) = 2
        · exact hstep2 w hw2 hbad_w hw
        · exact ih.2 (w (idxLast k)) hw0' hw2 w rfl (by omega) hw)

/-- Repaired sharp `claim:subset I` (vertex form for `x_n = 2`, `main.tex:693--703`):
for `3 ≤ n`, `3 ≤ q`, `1 ≤ k`, if `x ⟨n - 1, _⟩ = 2` and `k ≤ badCoordCount n q x`, then
`x` is not infected at time `M + n + k - 1`. -/
theorem not_mem_neighborBootstrapSet_caseTwoSeed_two_last {n q : ℕ} [NeZero q] (hn : 3 ≤ n)
    (hq : 3 ≤ q) (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1))
    {k : ℕ} (hk : 1 ≤ k) {x : Fin n → Fin q}
    (hx_last : x ⟨n - 1, by omega⟩ = 2) (hbad : k ≤ badCoordCount n q x) :
    x ∉ (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀)
      (M + n + k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ((claim_subset_I_aux hq A₀ hAM hzero).2 m).1 x hx_last hbad

/-- Repaired sharp `claim:subset I` (vertex form for `x_n = l ∉ {0, 2}`, `main.tex:708`):
for `3 ≤ n`, `3 ≤ q`, `1 ≤ k`, `l ∉ {0, 2}`, if `x ⟨n - 1, _⟩ = l` and
`k ≤ badCoordCount n q x`, then `x` is not infected at time `M + n + k`. -/
theorem not_mem_neighborBootstrapSet_caseTwoSeed_ne_last {n q : ℕ} [NeZero q] (hn : 3 ≤ n)
    (hq : 3 ≤ q) (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1))
    {k : ℕ} (hk : 1 ≤ k) {l : Fin q} (hl0 : l ≠ 0) (hl2 : l ≠ 2) {x : Fin n → Fin q}
    (hx_last : x ⟨n - 1, by omega⟩ = l) (hbad : k ≤ badCoordCount n q x) :
    x ∉ (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + n + k) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ((claim_subset_I_aux hq A₀ hAM hzero).2 m).2 l hl0 hl2 x hx_last hbad

private lemma exists_vertex_badCoordCount_ge_dim {n q : ℕ} [NeZero q] (hn : 3 ≤ n) (hq : 4 ≤ q)
    {c : HammingSubcube (Fin n) (Fin q)} {l : Fin q} (hc : c ⟨n - 1, by omega⟩ = some l) :
    ∃ x ∈ c.vertFinset, x ⟨n - 1, by omega⟩ = l ∧ c.dim ≤ badCoordCount n q x := by
  let x : Fin n → Fin q := fun i ↦ (c i).getD 3
  have hx_mem : x ∈ c.vertFinset := HammingSubcube.mem_vertFinset_iff.mpr <|
    HammingSubcube.mem_verts_iff.mpr fun i a ha ↦ by simp [x, ha]
  have hsub : c.freeFinset ⊆ Finset.univ.filter fun i : Fin n ↦
      (i.1 < n - 3 ∧ x i ≠ 0 ∧ x i ≠ 2) ∨
        ((i.1 = n - 3 ∨ i.1 = n - 2) ∧ x i ≠ 0 ∧ x i ≠ 1 ∧ x i ≠ 2) := by
    intro i hi; rw [HammingSubcube.mem_freeFinset_iff] at hi
    have hxi : x i = 3 := by simp [x, hi]
    have hilt : i.1 < n - 1 := by
      have := i.isLt; by_contra hge
      have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hc] at hi; cases hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi3 : i.1 < n - 3
    · exact Or.inl ⟨hi3, hxi ▸ fin_three_ne_zero hq, hxi ▸ fin_three_ne_two hq⟩
    · exact Or.inr ⟨by omega, hxi ▸ fin_three_ne_zero hq, hxi ▸ fin_three_ne_one hq,
        hxi ▸ fin_three_ne_two hq⟩
  refine ⟨x, hx_mem, by simp [x, hc], ?_⟩
  rw [HammingSubcube.dim_eq_card_freeFinset, badCoordCount_def]; exact Finset.card_le_card hsub

/-- Repaired sharp `claim:subset I` (subcube form for `[*]^{n-1} 2`, `main.tex:693`):
for `3 ≤ n`, `4 ≤ q`, `1 ≤ k`, no `k`-dimensional subcube in `[*]^{n-1} 2` is contained in
`neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + n + k - 1)`. -/
theorem not_subcube_subset_neighborBootstrapSet_caseTwoSeed_two_last {n q : ℕ} [NeZero q]
    (hn : 3 ≤ n) (hq : 4 ≤ q) (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1))
    {k : ℕ} (hk : 1 ≤ k) {c : HammingSubcube (Fin n) (Fin q)}
    (hdim : c.dim = k) (hc_last : c ⟨n - 1, by omega⟩ = some 2) :
    ¬ (c.vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + n + k - 1)) := by
  intro hsub
  obtain ⟨x, hx_mem, hx_last, hbad⟩ := exists_vertex_badCoordCount_ge_dim hn hq hc_last
  exact not_mem_neighborBootstrapSet_caseTwoSeed_two_last hn (by omega) A₀ hAM hzero hk hx_last
    (hdim ▸ hbad) (hsub hx_mem)

/-- Repaired sharp `claim:subset I` (subcube form for `[*]^{n-1} l`, `l ∉ {0, 2}`,
`main.tex:708`): for `3 ≤ n`, `4 ≤ q`, `1 ≤ k`, no `k`-dimensional subcube in `[*]^{n-1} l` is
contained in `neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + n + k)`. -/
theorem not_subcube_subset_neighborBootstrapSet_caseTwoSeed_ne_last {n q : ℕ} [NeZero q]
    (hn : 3 ≤ n) (hq : 4 ≤ q) (A₀ : Finset (Fin (n - 3) → Fin q)) {M : ℕ}
    (hAM : (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ M = Finset.univ)
    (hzero : 0 < M → (0 : Fin (n - 3) → Fin q) ∉
      (uniformHammingGraph (n - 3) q).neighborBootstrapSet 2 A₀ (M - 1))
    {k : ℕ} (hk : 1 ≤ k) {l : Fin q} (hl0 : l ≠ 0) (hl2 : l ≠ 2)
    {c : HammingSubcube (Fin n) (Fin q)}
    (hdim : c.dim = k) (hc_last : c ⟨n - 1, by omega⟩ = some l) :
    ¬ (c.vertFinset ⊆
      (uniformHammingGraph n q).neighborBootstrapSet 2 (caseTwoSeed n q A₀) (M + n + k)) := by
  intro hsub
  obtain ⟨x, hx_mem, hx_last, hbad⟩ := exists_vertex_badCoordCount_ge_dim hn hq hc_last
  exact not_mem_neighborBootstrapSet_caseTwoSeed_ne_last hn (by omega) A₀ hAM hzero hk hl0 hl2
    hx_last (hdim ▸ hbad) (hsub hx_mem)

/-- Erratum counterexample for the positive subcube assertion of `claim:subset I`
(`main.tex:692--710`): for `n = 3`, `q = 4`, `A' = {![0, 0, 0], ![1, 1, 0], ![2, 2, 2]}`, the
`1`-dimensional subcube `⟨![none, some 3, some 2]⟩` in `[*]^2 2` is not contained in `A'_4`
since `![3, 3, 2] ∉ A'_4`. -/
theorem claim_subset_I_pos_counterexample :
    let A' : Finset (Fin 3 → Fin 4) := {![0, 0, 0], ![1, 1, 0], ![2, 2, 2]}
    let c : HammingSubcube (Fin 3) (Fin 4) := ⟨![none, some 3, some 2]⟩
    c.dim = 1 ∧ (∀ x ∈ c.vertFinset, x (Fin.last 2) = 2) ∧
      (![3, 3, 2] : Fin 3 → Fin 4) ∈ c.vertFinset ∧
      (![3, 3, 2] : Fin 3 → Fin 4) ∉ (uniformHammingGraph 3 4).neighborBootstrapSet 2 A' 4 ∧
      ¬ (c.vertFinset ⊆ (uniformHammingGraph 3 4).neighborBootstrapSet 2 A' 4) := by
  intro A' c
  have hdim : c.dim = 1 := by
    rw [HammingSubcube.dim_eq_card_freeFinset,
      show c.freeFinset = {0} by
        ext i; fin_cases i <;> simp [c, HammingSubcube.mem_freeFinset_iff],
      Finset.card_singleton]
  have hlast : ∀ x ∈ c.vertFinset, x (Fin.last 2) = 2 := fun x hx ↦
    (HammingSubcube.mem_verts_iff.mp (HammingSubcube.mem_vertFinset_iff.mp hx)) (Fin.last 2) 2 rfl
  have hmem : (![3, 3, 2] : Fin 3 → Fin 4) ∈ c.vertFinset :=
    HammingSubcube.mem_vertFinset_iff.mpr <| HammingSubcube.mem_verts_iff.mpr fun i a ha ↦ by
      fin_cases i <;> dsimp [c] at ha <;> cases ha <;> rfl
  have hseed : A' = caseTwoSeed 3 4 (Finset.univ : Finset (Fin 0 → Fin 4)) := by
    rw [caseTwoSeed_def]; ext x; simp only [A', Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl) <;> [left; (right; left); (right; right)] <;>
        first | exact ⟨Fin.elim0, funext fun i ↦ by fin_cases i <;> rfl⟩
              | exact funext fun i ↦ by fin_cases i <;> rfl
    · rintro (⟨_, rfl⟩ | rfl | rfl) <;> [left; (right; left); (right; right)] <;>
        exact funext fun i ↦ by fin_cases i <;> rfl
  have hnot : (![3, 3, 2] : Fin 3 → Fin 4) ∉
      (uniformHammingGraph 3 4).neighborBootstrapSet 2 A' 4 := by
    rw [hseed]
    exact not_mem_neighborBootstrapSet_caseTwoSeed_two_last (n := 3) (q := 4) (by decide)
      (by decide) Finset.univ (rfl : (uniformHammingGraph 0 4).neighborBootstrapSet 2
        (Finset.univ : Finset (Fin 0 → Fin 4)) 0 = Finset.univ)
      (fun h ↦ by omega) (k := 2) (by decide) rfl (by rw [badCoordCount_def]; decide)
  exact ⟨hdim, hlast, hmem, hnot, fun hsub ↦ hnot (hsub hmem)⟩

/-- Case 2 lower bound for `q ≥ 4` (`main.tex:684--765`): for `3 ≤ n` and `4 ≤ q`,
`M_q(n - 3) + 2n ≤ M_q(n)`. -/
theorem maxNeighborPercolationTime_caseTwo_lower_ge_four {n q : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n ≤
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 3 = k by omega]
  obtain ⟨A₀, hA₀_perc, hA₀_time, hA₀_zero⟩ := exists_isNeighborPercolating_zero_last k q
  let M := (uniformHammingGraph k q).maxNeighborPercolationTime 2
  have hAM : (uniformHammingGraph k q).neighborBootstrapSet 2 A₀ M = Finset.univ := by
    dsimp [M]; rw [← hA₀_time]
    exact neighborBootstrapSet_neighborBootstrapTime_of_isNeighborPercolating hA₀_perc
  have hperc_A' := isNeighborPercolating_caseTwoSeed_aux (by omega) hA₀_perc
  let x : Fin (k + 3) → Fin q := fun i ↦ if i.1 < k + 2 then 3 else 1
  have hbad : k + 2 ≤ badCoordCount (k + 3) q x := by
    rw [badCoordCount_def]
    have hsub : (Finset.univ.filter fun i : Fin (k + 3) ↦ i.1 < k + 2) ⊆
        Finset.univ.filter fun i : Fin (k + 3) ↦
          (i.1 < k ∧ x i ≠ 0 ∧ x i ≠ 2) ∨
            ((i.1 = k ∨ i.1 = k + 1) ∧ x i ≠ 0 ∧ x i ≠ 1 ∧ x i ≠ 2) := by
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hxi : x i = 3 := ite_eq_left_iff.mpr fun h ↦ absurd hi h
      rw [hxi]; by_cases hik : i.1 < k
      · exact Or.inl ⟨hik, fin_three_ne_zero hq, fin_three_ne_two hq⟩
      · exact Or.inr ⟨by omega, fin_three_ne_zero hq, fin_three_ne_one hq, fin_three_ne_two hq⟩
    exact (card_fin_filter_lt (by omega) : #{i : Fin (k + 3) | i.1 < k + 2} = k + 2) ▸
      Finset.card_le_card hsub
  have hx_not := not_mem_neighborBootstrapSet_caseTwoSeed_ne_last (n := k + 3) (q := q)
    (by omega) (by omega) A₀ hAM hA₀_zero (k := k + 2) (by omega) (fin_one_ne_zero (by omega))
    (fin_two_ne_one (by omega)).symm (by simp [x]) hbad
  have hlt := (lt_neighborBootstrapTime_iff_of_isNeighborPercolating hperc_A').mpr
    (fun h ↦ hx_not (h ▸ Finset.mem_univ x))
  have := neighborBootstrapTime_le_maxNeighborPercolationTime hperc_A'; omega

end CaseTwo

end

end Papers.arxiv_2503_00990
