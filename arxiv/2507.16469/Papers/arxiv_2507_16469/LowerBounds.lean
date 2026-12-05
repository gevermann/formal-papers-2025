module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_16469.Defs

/-!
# Lower Bounds on Representation Numbers of Grid and Cylindric Grid Graphs

This module establishes the representation-number lower bounds for grid graphs and cylindric grid
graphs in the formalization of *On the representation number of grid graphs and cylindric grid
graphs* (`arXiv:2507.16469v1`) by Nawaf Shafi Alshammari, Sergey Kitaev, and Artem Pyatkin:

- General 2-uniform rotated chord-diagram interval lemmas around a chosen base vertex.
- Non-1-representability and non-2-representability of the $3 \times 3$ grid graph
  $\mathrm{Gr}_{3,3}$, yielding $3 \le \mathcal{R}(\mathrm{Gr}_{3,3})$ and hence
  $3 \le \mathcal{R}(\mathrm{Gr}_{m,n})$ for all $m, n \ge 3$ by induced-subgraph heredity.
- Non-1-representability and non-2-representability of the prism graphs $\mathrm{Pr}_n$ for all
  $n \ge 3$, yielding $3 \le \mathcal{R}(\mathrm{Pr}_n)$ and hence
  $3 \le \mathcal{R}(\mathrm{CGr}_{m,n})$ for all $m \ge 2$ and $n \ge 3$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### 2-Uniform Rotated Chord-Diagram Helpers -/

private lemma exists_rot_occPos_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) (v₀ : V) :
    ∃ w' : List V, (∀ v : V, w'.count v = 2) ∧ G.Represents w' ∧ occPos w' v₀ 0 = 0 := by
  let r := occPos w v₀ 0
  let w' := w.rotate r
  have hw'_cnt : ∀ v : V, w'.count v = 2 := fun v ↦ by
    rw [(List.rotate_perm w r).count_eq, hcnt v]
  have hw'_rep : G.Represents w' :=
    hw.rotate (fun x y ↦ by rw [hcnt x, hcnt y]) r
  have hr_lt : r < w.length := occPos_lt_length_iff.mpr (by rw [hcnt v₀]; omega)
  have hw'_len : 0 < w'.length := by rw [List.length_rotate]; omega
  have hw'_zero : w'[0] = v₀ := by
    rw [List.getElem_rotate]
    have hmod : (0 + r) % w.length = r := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hr_lt]
    simp only [hmod]
    exact getElem_occPos (by rw [hcnt v₀]; omega)
  have hocc : 0 < w'.length ∧ occPos w' v₀ 0 = 0 :=
    occPos_eq_iff.mpr ⟨hw'_len, hw'_zero, by simp⟩
  exact ⟨w', hw'_cnt, hw'_rep, hocc.2⟩

private lemma occPos_zero_lt_one {V : Type*} [DecidableEq V] {w : List V}
    (hcnt : ∀ v : V, w.count v = 2) (x : V) :
    occPos w x 0 < occPos w x 1 :=
  occPos_strictMono (by omega) (by rw [hcnt x]; omega)

private lemma occPos_ne_of_ne {V : Type*} [DecidableEq V] {w : List V}
    (hcnt : ∀ v : V, w.count v = 2) {x y : V} (hxy : x ≠ y)
    {i j : ℕ} (hi : i < 2) (hj : j < 2) :
    occPos w x i ≠ occPos w y j := by
  intro heq
  have hxi : i < w.count x := by rw [hcnt x]; exact hi
  have hyj : j < w.count y := by rw [hcnt y]; exact hj
  have hx_get : w[occPos w x i]'(occPos_lt_length_iff.mpr hxi) = x := getElem_occPos hxi
  have hy_get : w[occPos w y j]'(occPos_lt_length_iff.mpr hyj) = y := getElem_occPos hyj
  have hxy_eq : x = y := by
    rw [← hx_get, ← hy_get]
    congr 1
  exact hxy hxy_eq

private lemma adj_base_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ z : V}
    (hv₀ : occPos w v₀ 0 = 0) (hz : z ≠ v₀) :
    G.Adj v₀ z ↔
      0 < occPos w z 0 ∧ occPos w z 0 < occPos w v₀ 1 ∧ occPos w v₀ 1 < occPos w z 1 := by
  rw [← hw.alternatesIn_iff hz.symm, alternatesIn_iff_occPos_two (hcnt v₀) (hcnt z), hv₀]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hz.symm, Or.inl h⟩⟩
  rcases h with h | h
  · exact h
  · omega

private lemma not_adj_base_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ z : V}
    (hv₀ : occPos w v₀ 0 = 0) (hz : z ≠ v₀) :
    ¬ G.Adj v₀ z ↔ occPos w z 1 < occPos w v₀ 1 ∨ occPos w v₀ 1 < occPos w z 0 := by
  rw [adj_base_iff hcnt hw hv₀ hz]
  have hz01 : occPos w z 0 < occPos w z 1 := occPos_zero_lt_one hcnt z
  have hne00 : occPos w z 0 ≠ 0 := by
    rw [← hv₀]
    exact occPos_ne_of_ne hcnt hz (by omega) (by omega)
  have hne01 : occPos w z 0 ≠ occPos w v₀ 1 :=
    occPos_ne_of_ne hcnt hz (by omega) (by omega)
  have hne11 : occPos w z 1 ≠ occPos w v₀ 1 :=
    occPos_ne_of_ne hcnt hz (by omega) (by omega)
  omega

private lemma neighbor_occPos_one_lt_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ z₁ z₂ : V}
    (hv₀ : occPos w v₀ 0 = 0) (hz₁ : G.Adj v₀ z₁) (hz₂ : G.Adj v₀ z₂)
    (hne : z₁ ≠ z₂) (hnadj : ¬ G.Adj z₁ z₂) :
    occPos w z₂ 1 < occPos w z₁ 1 ↔ occPos w z₁ 0 < occPos w z₂ 0 := by
  have hz₁_pos := (adj_base_iff hcnt hw hv₀ hz₁.ne.symm).mp hz₁
  have hz₂_pos := (adj_base_iff hcnt hw hv₀ hz₂.ne.symm).mp hz₂
  have hne0 : occPos w z₁ 0 ≠ occPos w z₂ 0 :=
    occPos_ne_of_ne hcnt hne (by omega) (by omega)
  have hne1 : occPos w z₁ 1 ≠ occPos w z₂ 1 :=
    occPos_ne_of_ne hcnt hne (by omega) (by omega)
  rw [← hw.alternatesIn_iff hne, alternatesIn_iff_occPos_two (hcnt z₁) (hcnt z₂)] at hnadj
  have hnadj' := mt (And.intro hne) hnadj
  omega

private lemma adj_inside_neighbor_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ u z : V}
    (hv₀ : occPos w v₀ 0 = 0) (hu : occPos w u 1 < occPos w v₀ 1) (hz : G.Adj v₀ z) :
    G.Adj u z ↔ occPos w u 0 < occPos w z 0 ∧ occPos w z 0 < occPos w u 1 := by
  have hz_pos := (adj_base_iff hcnt hw hv₀ hz.ne.symm).mp hz
  have huz : u ≠ z := by
    intro rfl
    omega
  rw [← hw.alternatesIn_iff huz, alternatesIn_iff_occPos_two (hcnt u) (hcnt z)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨huz, Or.inl ⟨h1, h2, by omega⟩⟩⟩
  rcases h with ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
  · exact ⟨h1, h2⟩
  · omega

private lemma adj_outside_neighbor_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ u z : V}
    (hv₀ : occPos w v₀ 0 = 0) (hu : occPos w v₀ 1 < occPos w u 0) (hz : G.Adj v₀ z) :
    G.Adj u z ↔ occPos w u 0 < occPos w z 1 ∧ occPos w z 1 < occPos w u 1 := by
  have hz_pos := (adj_base_iff hcnt hw hv₀ hz.ne.symm).mp hz
  have huz : u ≠ z := by
    intro rfl
    omega
  rw [← hw.alternatesIn_iff huz, alternatesIn_iff_occPos_two (hcnt u) (hcnt z)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨huz, Or.inr ⟨by omega, h1, h2⟩⟩⟩
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2, h3⟩
  · omega
  · exact ⟨h2, h3⟩

/-- Side predicate relative to `occPos w v₀ 1`: `true` means both occurrences of `u` precede
`occPos w v₀ 1` (interior), while `false` means both occurrences of `u` follow `occPos w v₀ 1`
(exterior). -/
private def OnSide {V : Type*} (w : List V) (v₀ u : V) (side : Bool) : Prop :=
  if side then occPos w u 1 < occPos w v₀ 1 else occPos w v₀ 1 < occPos w u 0

private def sideIdx (side : Bool) : ℕ :=
  if side then 0 else 1

@[simp] private lemma sideIdx_true : sideIdx true = 0 := rfl

@[simp] private lemma sideIdx_false : sideIdx false = 1 := rfl

private lemma sideIdx_lt_two (side : Bool) : sideIdx side < 2 := by
  cases side <;> decide

private lemma exists_onSide_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ u : V}
    (hv₀ : occPos w v₀ 0 = 0) (hu : u ≠ v₀) (hn : ¬ G.Adj v₀ u) :
    ∃ side : Bool, OnSide w v₀ u side := by
  rcases (not_adj_base_iff hcnt hw hv₀ hu).mp hn with hin | hout
  · exact ⟨true, hin⟩
  · exact ⟨false, hout⟩

private lemma onSide_iff_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ u₁ u₂ : V}
    (hv₀ : occPos w v₀ 0 = 0) (hu₁ : u₁ ≠ v₀) (hu₂ : u₂ ≠ v₀)
    (hn₁ : ¬ G.Adj v₀ u₁) (hn₂ : ¬ G.Adj v₀ u₂) (hadj : G.Adj u₁ u₂) (side : Bool) :
    OnSide w v₀ u₁ side ↔ OnSide w v₀ u₂ side := by
  have halts := (hw.alternatesIn_iff hadj.ne).mpr hadj
  rw [alternatesIn_iff_occPos_two (hcnt u₁) (hcnt u₂)] at halts
  have h1 := (not_adj_base_iff hcnt hw hv₀ hu₁).mp hn₁
  have h2 := (not_adj_base_iff hcnt hw hv₀ hu₂).mp hn₂
  cases side
  · change occPos w v₀ 1 < occPos w u₁ 0 ↔ occPos w v₀ 1 < occPos w u₂ 0
    omega
  · change occPos w u₁ 1 < occPos w v₀ 1 ↔ occPos w u₂ 1 < occPos w v₀ 1
    omega

private lemma adj_onSide_neighbor_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w) {v₀ u z : V}
    (hv₀ : occPos w v₀ 0 = 0) {side : Bool} (hu : OnSide w v₀ u side) (hz : G.Adj v₀ z) :
    G.Adj u z ↔
      occPos w u 0 < occPos w z (sideIdx side) ∧
        occPos w z (sideIdx side) < occPos w u 1 := by
  cases side
  · exact adj_outside_neighbor_iff hcnt hw hv₀ hu hz
  · exact adj_inside_neighbor_iff hcnt hw hv₀ hu hz

private lemma not_between_of_onSide_common_neighbor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : List V} (hcnt : ∀ v : V, w.count v = 2) (hw : G.Represents w)
    {v₀ u a b z : V} (hv₀ : occPos w v₀ 0 = 0) {side : Bool} (hu : OnSide w v₀ u side)
    (ha : G.Adj v₀ a) (hb : G.Adj v₀ b) (hz : G.Adj v₀ z)
    (hua : G.Adj u a) (hub : G.Adj u b) (hnuz : ¬ G.Adj u z) :
    ¬ (occPos w a (sideIdx side) < occPos w z (sideIdx side) ∧
        occPos w z (sideIdx side) < occPos w b (sideIdx side)) := by
  rw [adj_onSide_neighbor_iff hcnt hw hv₀ hu ha] at hua
  rw [adj_onSide_neighbor_iff hcnt hw hv₀ hu hb] at hub
  rw [adj_onSide_neighbor_iff hcnt hw hv₀ hu hz] at hnuz
  omega

/-! ### Lower Bound for $3 \times 3$ and General Grid Graphs -/

/-- The $3 \times 3$ grid graph $\mathrm{Gr}_{3,3}$ is not $1$-word-representable. -/
theorem not_isKRepresentable_gridGraph_three_three_one :
    ¬ (gridGraph 3 3).IsKRepresentable 1 := by
  intro h
  have htop : gridGraph 3 3 = ⊤ := h.eq_top_of_one
  have hadj : (gridGraph 3 3).Adj (0, 0) (0, 2) := by
    rw [htop, top_adj]
    decide
  have hnadj : ¬ (gridGraph 3 3).Adj (0, 0) (0, 2) := by
    rw [gridGraph_adj_iff]
    decide
  exact hnadj hadj

private def gridCenterNeighbor : Fin 4 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (2, 1)
  | 2 => (1, 0)
  | 3 => (1, 2)

private def sharedCorner (i j : Fin 4) : Fin 3 × Fin 3 :=
  match i, j with
  | 0, 2 | 2, 0 => (0, 0)
  | 0, 3 | 3, 0 => (0, 2)
  | 1, 2 | 2, 1 => (2, 0)
  | _, _ => (2, 2)

private lemma gridCenterNeighbor_injective : Function.Injective gridCenterNeighbor := by
  decide

private lemma gridCenterNeighbor_adj (i : Fin 4) :
    (gridGraph 3 3).Adj (1, 1) (gridCenterNeighbor i) := by
  rw [gridGraph_adj_iff]
  revert i
  decide

private lemma gridCenterNeighbor_not_adj {i j : Fin 4} (hne : i ≠ j) :
    ¬ (gridGraph 3 3).Adj (gridCenterNeighbor i) (gridCenterNeighbor j) := by
  rw [gridGraph_adj_iff]
  revert i j hne
  decide

private lemma sharedCorner_spec {i k j : Fin 4} (hperp : i.val / 2 ≠ j.val / 2)
    (hki : k ≠ i) (hkj : k ≠ j) :
    sharedCorner i j ≠ (1, 1) ∧
      ¬ (gridGraph 3 3).Adj (1, 1) (sharedCorner i j) ∧
      (gridGraph 3 3).Adj (sharedCorner i j) (gridCenterNeighbor i) ∧
      (gridGraph 3 3).Adj (sharedCorner i j) (gridCenterNeighbor j) ∧
      ¬ (gridGraph 3 3).Adj (sharedCorner i j) (gridCenterNeighbor k) := by
  simp only [gridGraph_adj_iff]
  revert i k j hperp hki hkj
  decide

private lemma exists_perp_sandwich (f : Fin 4 → ℕ) (hf : Function.Injective f) :
    ∃ i k j : Fin 4, i.val / 2 ≠ j.val / 2 ∧ k ≠ i ∧ k ≠ j ∧ f i < f k ∧ f k < f j := by
  have hne : ∀ a b : Fin 4, a ≠ b → f a ≠ f b := fun a b hab e ↦ hab (hf e)
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h01 | h10 <;>
    rcases lt_or_gt_of_ne (hne 2 3 (by decide)) with h23 | h32
  · rcases lt_or_gt_of_ne (hne 0 2 (by decide)) with h02 | h20
    · exact ⟨0, 2, 3, by decide, by decide, by decide, h02, h23⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
  · rcases lt_or_gt_of_ne (hne 0 3 (by decide)) with h03 | h30
    · exact ⟨0, 3, 2, by decide, by decide, by decide, h03, h32⟩
    · exact ⟨3, 0, 1, by decide, by decide, by decide, h30, h01⟩
  · rcases lt_or_gt_of_ne (hne 1 2 (by decide)) with h12 | h21
    · exact ⟨1, 2, 3, by decide, by decide, by decide, h12, h23⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩
  · rcases lt_or_gt_of_ne (hne 1 3 (by decide)) with h13 | h31
    · exact ⟨1, 3, 2, by decide, by decide, by decide, h13, h32⟩
    · exact ⟨3, 1, 0, by decide, by decide, by decide, h31, h10⟩

/-- The $3 \times 3$ grid graph $\mathrm{Gr}_{3,3}$ is not $2$-word-representable. -/
theorem not_isKRepresentable_gridGraph_three_three_two :
    ¬ (gridGraph 3 3).IsKRepresentable 2 := by
  intro hrep2
  obtain ⟨_, w₀, hcnt₀, hw₀⟩ := (isKRepresentable_iff_count (gridGraph 3 3) 2).mp hrep2
  obtain ⟨w, hcnt, hw, hv₀⟩ := exists_rot_occPos_zero hcnt₀ hw₀ (1, 1)
  have hf_inj : Function.Injective (fun i : Fin 4 ↦ occPos w (gridCenterNeighbor i) 0) := by
    intro i j heq
    by_contra hij
    exact occPos_ne_of_ne hcnt (fun h ↦ hij (gridCenterNeighbor_injective h))
      (by omega) (by omega) heq
  obtain ⟨i, k, j, hperp, hki, hkj, hik0, hkj0⟩ := exists_perp_sandwich _ hf_inj
  have ha_adj := gridCenterNeighbor_adj i
  have hz_adj := gridCenterNeighbor_adj k
  have hb_adj := gridCenterNeighbor_adj j
  have haz_ne : gridCenterNeighbor i ≠ gridCenterNeighbor k :=
    fun h ↦ hki.symm (gridCenterNeighbor_injective h)
  have hzb_ne : gridCenterNeighbor k ≠ gridCenterNeighbor j :=
    fun h ↦ hkj (gridCenterNeighbor_injective h)
  have hkz1 : occPos w (gridCenterNeighbor k) 1 < occPos w (gridCenterNeighbor i) 1 :=
    (neighbor_occPos_one_lt_iff hcnt hw hv₀ ha_adj hz_adj haz_ne
      (gridCenterNeighbor_not_adj hki.symm)).mpr hik0
  have hjk1 : occPos w (gridCenterNeighbor j) 1 < occPos w (gridCenterNeighbor k) 1 :=
    (neighbor_occPos_one_lt_iff hcnt hw hv₀ hz_adj hb_adj hzb_ne
      (gridCenterNeighbor_not_adj hkj)).mpr hkj0
  obtain ⟨hu_ne, hu_nadj, hua, hub, hnuz⟩ := sharedCorner_spec hperp hki hkj
  obtain ⟨side, hu_side⟩ := exists_onSide_of_not_adj hcnt hw hv₀ hu_ne hu_nadj
  cases side
  · exact not_between_of_onSide_common_neighbor hcnt hw hv₀ hu_side
      hb_adj ha_adj hz_adj hub hua hnuz ⟨hjk1, hkz1⟩
  · exact not_between_of_onSide_common_neighbor hcnt hw hv₀ hu_side
      ha_adj hb_adj hz_adj hua hub hnuz ⟨hik0, hkj0⟩

/-- The representation number of the $3 \times 3$ grid graph satisfies
$3 \le \mathcal{R}(\mathrm{Gr}_{3,3})$. -/
theorem three_le_repNumber_gridGraph_three_three :
    3 ≤ (gridGraph 3 3).repNumber :=
  three_le_repNumber_iff.mpr
    ⟨not_isKRepresentable_gridGraph_three_three_one,
     not_isKRepresentable_gridGraph_three_three_two⟩

/-- Every $m \times n$ grid graph with $m \ge 3$ and $n \ge 3$ has representation number at least
$3$. -/
theorem three_le_repNumber_gridGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (gridGraph m n).repNumber :=
  three_le_repNumber_gridGraph_three_three.trans
    (repNumber_le_of_embedding (gridGraphEmbed hm hn))

/-! ### Lower Bound for Prism Graphs and Cylindric Grid Graphs -/

private lemma prismGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) {u v : Fin 2 × Fin n} :
    (prismGraph n).Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧
          (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val ∨
            (u.2.val = 0 ∧ v.2.val = n - 1) ∨ (v.2.val = 0 ∧ u.2.val = n - 1))) := by
  rw [cylindricGridGraph_adj_iff_of_three_le hn, gridGraph_adj_iff]
  have hrow : (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ↔ u.1 ≠ v.1 := by
    rw [ne_eq, Fin.ext_iff]
    omega
  rw [hrow]
  tauto

private lemma prism_zero_ne_one {n : ℕ} (x y : Fin n) :
    ((0 : Fin 2), x) ≠ (1, y) := by
  intro h
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst h
  exact absurd h01 (by decide)

private lemma prism_one_ne_zero {n : ℕ} (x y : Fin n) :
    ((1 : Fin 2), x) ≠ (0, y) :=
  (prism_zero_ne_one y x).symm

private lemma prism_mk_ne {n : ℕ} (r : Fin 2) {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (r, (⟨a, ha⟩ : Fin n)) ≠ (r, ⟨b, hb⟩) := by
  intro heq
  exact h (Fin.mk.inj (congrArg Prod.snd heq))

private lemma prism_adj_zero_one_iff {n : ℕ} (hn : 3 ≤ n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    (prismGraph n).Adj (0, ⟨a, ha⟩) (1, ⟨b, hb⟩) ↔ a = b := by
  rw [prismGraph_adj_iff hn, Fin.mk.injEq]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨h01, h⟩⟩
  rcases h with ⟨_, hxy⟩ | ⟨heq, _⟩
  · exact hxy
  · exact absurd heq h01

private lemma prism_adj_one_zero_iff {n : ℕ} (hn : 3 ≤ n) {a b : ℕ} (ha : a < n) (hb : b < n) :
    (prismGraph n).Adj (1, ⟨a, ha⟩) (0, ⟨b, hb⟩) ↔ a = b := by
  rw [adj_comm, prism_adj_zero_one_iff hn, eq_comm]

private lemma prism_adj_same_iff {n : ℕ} (hn : 3 ≤ n) (r : Fin 2) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    (prismGraph n).Adj (r, ⟨a, ha⟩) (r, ⟨b, hb⟩) ↔
      a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = n - 1) ∨ (b = 0 ∧ a = n - 1) := by
  rw [prismGraph_adj_iff hn]
  simp

/-- For $n \ge 3$, the prism graph $\mathrm{Pr}_n$ is not $1$-word-representable. -/
theorem not_isKRepresentable_prismGraph_one (n : ℕ) (hn : 3 ≤ n) :
    ¬ (prismGraph n).IsKRepresentable 1 := by
  intro h
  have htop : prismGraph n = ⊤ := h.eq_top_of_one
  have hadj : (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) := by
    rw [htop, top_adj]
    exact prism_zero_ne_one _ _
  have hnadj : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) := by
    rw [prism_adj_zero_one_iff hn]
    omega
  exact hnadj hadj

private lemma prismGraph_three_not_two_rep : ¬ (prismGraph 3).IsKRepresentable 2 := by
  intro hrep2
  obtain ⟨_, w₀, hcnt₀, hw₀⟩ := (isKRepresentable_iff_count (prismGraph 3) 2).mp hrep2
  let v₀ : Fin 2 × Fin 3 := (0, 0)
  let a₁ : Fin 2 × Fin 3 := (0, 1)
  let a₂ : Fin 2 × Fin 3 := (0, 2)
  let b₀ : Fin 2 × Fin 3 := (1, 0)
  let b₁ : Fin 2 × Fin 3 := (1, 1)
  let b₂ : Fin 2 × Fin 3 := (1, 2)
  obtain ⟨w, hcnt, hw, hv₀⟩ := exists_rot_occPos_zero hcnt₀ hw₀ v₀
  have hn3 : 3 ≤ 3 := le_rfl
  have ha₁ : (prismGraph 3).Adj v₀ a₁ := by rw [prismGraph_adj_iff hn3]; decide
  have ha₂ : (prismGraph 3).Adj v₀ a₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₀ : (prismGraph 3).Adj v₀ b₀ := by rw [prismGraph_adj_iff hn3]; decide
  have ha₁₂ : (prismGraph 3).Adj a₁ a₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hnb₀a₁ : ¬ (prismGraph 3).Adj b₀ a₁ := by rw [prismGraph_adj_iff hn3]; decide
  have hnb₀a₂ : ¬ (prismGraph 3).Adj b₀ a₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hnv₀b₁ : ¬ (prismGraph 3).Adj v₀ b₁ := by rw [prismGraph_adj_iff hn3]; decide
  have hnv₀b₂ : ¬ (prismGraph 3).Adj v₀ b₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₁₂ : (prismGraph 3).Adj b₁ b₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₁a₁ : (prismGraph 3).Adj b₁ a₁ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₁b₀ : (prismGraph 3).Adj b₁ b₀ := by rw [prismGraph_adj_iff hn3]; decide
  have hnb₁a₂ : ¬ (prismGraph 3).Adj b₁ a₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₂a₂ : (prismGraph 3).Adj b₂ a₂ := by rw [prismGraph_adj_iff hn3]; decide
  have hb₂b₀ : (prismGraph 3).Adj b₂ b₀ := by rw [prismGraph_adj_iff hn3]; decide
  have hnb₂a₁ : ¬ (prismGraph 3).Adj b₂ a₁ := by rw [prismGraph_adj_iff hn3]; decide
  obtain ⟨side, hb₁_side⟩ :=
    exists_onSide_of_not_adj hcnt hw hv₀ (by decide : b₁ ≠ v₀) hnv₀b₁
  have hb₂_side : OnSide w v₀ b₂ side :=
    (onSide_iff_of_adj hcnt hw hv₀ (by decide) (by decide) hnv₀b₁ hnv₀b₂ hb₁₂ side).mp hb₁_side
  have hnot_a₂_10 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₁_side
    ha₁ hb₀ ha₂ hb₁a₁ hb₁b₀ hnb₁a₂
  have hnot_a₂_01 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₁_side
    hb₀ ha₁ ha₂ hb₁b₀ hb₁a₁ hnb₁a₂
  have hnot_a₁_20 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₂_side
    ha₂ hb₀ ha₁ hb₂a₂ hb₂b₀ hnb₂a₁
  have hnot_a₁_02 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₂_side
    hb₀ ha₂ ha₁ hb₂b₀ hb₂a₂ hnb₂a₁
  have halts_a₁₂ :=
    ((alternatesIn_iff_occPos_two (hcnt a₁) (hcnt a₂)).mp
      ((hw.alternatesIn_iff (by decide : a₁ ≠ a₂)).mpr ha₁₂)).2
  have hrev_b₀a₁ := neighbor_occPos_one_lt_iff hcnt hw hv₀ hb₀ ha₁ (by decide) hnb₀a₁
  have hrev_b₀a₂ := neighbor_occPos_one_lt_iff hcnt hw hv₀ hb₀ ha₂ (by decide) hnb₀a₂
  have hne0_12 : occPos w a₁ 0 ≠ occPos w a₂ 0 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  have hne0_01 : occPos w b₀ 0 ≠ occPos w a₁ 0 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  have hne0_02 : occPos w b₀ 0 ≠ occPos w a₂ 0 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  have hne1_12 : occPos w a₁ 1 ≠ occPos w a₂ 1 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  have hne1_01 : occPos w b₀ 1 ≠ occPos w a₁ 1 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  have hne1_02 : occPos w b₀ 1 ≠ occPos w a₂ 1 :=
    occPos_ne_of_ne hcnt (by decide) (by omega) (by omega)
  cases side
  · simp only [sideIdx_false] at hnot_a₂_10 hnot_a₂_01 hnot_a₁_20 hnot_a₁_02
    omega
  · simp only [sideIdx_true] at hnot_a₂_10 hnot_a₂_01 hnot_a₁_20 hnot_a₁_02
    omega

private lemma prismRowOne_onSide {n : ℕ} (hn : 4 ≤ n) {w : List (Fin 2 × Fin n)}
    (hcnt : ∀ v, w.count v = 2) (hw : (prismGraph n).Represents w)
    (hv₀ : occPos w (0, ⟨0, by omega⟩) 0 = 0) {side : Bool}
    (hb₁ : OnSide w (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) side) :
    ∀ j : ℕ, 1 ≤ j → (hj : j < n) → OnSide w (0, ⟨0, by omega⟩) (1, ⟨j, hj⟩) side := by
  have hn3 : 3 ≤ n := by omega
  intro j hj1
  induction j with
  | zero => omega
  | succ k ih =>
    intro hk_lt
    rcases eq_or_lt_of_le hj1 with hzero | hk1
    · have hk0 : k = 0 := by omega
      subst hk0
      exact hb₁
    · have hk_prev : OnSide w (0, ⟨0, by omega⟩) (1, ⟨k, by omega⟩) side :=
        ih (by omega) (by omega)
      have hn₁ : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨k, by omega⟩) := by
        rw [prism_adj_zero_one_iff hn3]; omega
      have hn₂ : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨k + 1, hk_lt⟩) := by
        rw [prism_adj_zero_one_iff hn3]; omega
      have hadj : (prismGraph n).Adj (1, ⟨k, by omega⟩) (1, ⟨k + 1, hk_lt⟩) := by
        rw [prism_adj_same_iff hn3]; exact Or.inl rfl
      exact (onSide_iff_of_adj hcnt hw hv₀ (prism_one_ne_zero _ _) (prism_one_ne_zero _ _)
        hn₁ hn₂ hadj side).mp hk_prev

private lemma prismRowZero_onSide {n : ℕ} (hn : 4 ≤ n) {w : List (Fin 2 × Fin n)}
    (hcnt : ∀ v, w.count v = 2) (hw : (prismGraph n).Represents w)
    (hv₀ : occPos w (0, ⟨0, by omega⟩) 0 = 0) {side : Bool}
    (hb₁ : OnSide w (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) side)
    {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2) :
    OnSide w (0, ⟨0, by omega⟩) (0, ⟨j, by omega⟩) side := by
  have hn3 : 3 ≤ n := by omega
  have hbj : OnSide w (0, ⟨0, by omega⟩) (1, ⟨j, by omega⟩) side :=
    prismRowOne_onSide hn hcnt hw hv₀ hb₁ j (by omega) (by omega)
  have hn₁ : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨j, by omega⟩) := by
    rw [prism_adj_zero_one_iff hn3]; omega
  have hn₂ : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (0, ⟨j, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; omega
  have hadj : (prismGraph n).Adj (1, ⟨j, by omega⟩) (0, ⟨j, by omega⟩) := by
    rw [prism_adj_one_zero_iff hn3]
  exact (onSide_iff_of_adj hcnt hw hv₀ (prism_one_ne_zero _ _)
    (prism_mk_ne 0 _ _ (by omega)) hn₁ hn₂ hadj side).mp hbj

private lemma prismRowZero_interval_side {n : ℕ} (hn : 4 ≤ n) {w : List (Fin 2 × Fin n)}
    (hcnt : ∀ v, w.count v = 2) (hw : (prismGraph n).Represents w)
    (hv₀ : occPos w (0, ⟨0, by omega⟩) 0 = 0) {side : Bool}
    (hb₁ : OnSide w (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) side) :
    ∀ j : ℕ, 2 ≤ j → (hjn : j ≤ n - 2) →
      (occPos w (0, ⟨j, by omega⟩) 1 < occPos w (1, ⟨0, by omega⟩) (sideIdx side) ∨
        occPos w (1, ⟨0, by omega⟩) (sideIdx side) < occPos w (0, ⟨j, by omega⟩) 0) ∧
        (occPos w (0, ⟨j, by omega⟩) 1 < occPos w (1, ⟨0, by omega⟩) (sideIdx side) ↔
          occPos w (0, ⟨1, by omega⟩) (sideIdx side) <
            occPos w (1, ⟨0, by omega⟩) (sideIdx side)) := by
  have hn3 : 3 ≤ n := by omega
  have hb₀_adj : (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) := by
    rw [prism_adj_zero_one_iff hn3]
  have ha₁_adj : (prismGraph n).Adj (0, ⟨0, by omega⟩) (0, ⟨1, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inl rfl
  have hsplit : ∀ j : ℕ, 2 ≤ j → (hjn : j ≤ n - 2) →
      occPos w (0, ⟨j, by omega⟩) 1 < occPos w (1, ⟨0, by omega⟩) (sideIdx side) ∨
        occPos w (1, ⟨0, by omega⟩) (sideIdx side) < occPos w (0, ⟨j, by omega⟩) 0 := by
    intro j hj2 hjn
    have haj_side : OnSide w (0, ⟨0, by omega⟩) (0, ⟨j, by omega⟩) side :=
      prismRowZero_onSide hn hcnt hw hv₀ hb₁ hj2 hjn
    have hnaj_b₀ : ¬ (prismGraph n).Adj (0, ⟨j, by omega⟩) (1, ⟨0, by omega⟩) := by
      rw [prism_adj_zero_one_iff hn3]; omega
    rw [adj_onSide_neighbor_iff hcnt hw hv₀ haj_side hb₀_adj] at hnaj_b₀
    have haj01 := occPos_zero_lt_one hcnt (0, ⟨j, by omega⟩)
    have hne0 := occPos_ne_of_ne hcnt (prism_zero_ne_one (⟨j, by omega⟩) ⟨0, by omega⟩)
      (i := 0) (by omega) (sideIdx_lt_two side)
    have hne1 := occPos_ne_of_ne hcnt (prism_zero_ne_one (⟨j, by omega⟩) ⟨0, by omega⟩)
      (i := 1) (by omega) (sideIdx_lt_two side)
    omega
  intro j hj2
  induction j with
  | zero => omega
  | succ k ih =>
    intro hkn
    have hsp := hsplit (k + 1) hj2 hkn
    refine ⟨hsp, ?_⟩
    rcases eq_or_lt_of_le hj2 with htwo | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      have ha₂_side : OnSide w (0, ⟨0, by omega⟩) (0, ⟨1 + 1, by omega⟩) side :=
        prismRowZero_onSide hn hcnt hw hv₀ hb₁ (j := 1 + 1) (by omega) hkn
      have ha₂_a₁ : (prismGraph n).Adj (0, ⟨1 + 1, by omega⟩) (0, ⟨1, by omega⟩) := by
        rw [prism_adj_same_iff hn3]; exact Or.inr (Or.inl rfl)
      rw [adj_onSide_neighbor_iff hcnt hw hv₀ ha₂_side ha₁_adj] at ha₂_a₁
      omega
    · obtain ⟨hsp_prev, hiff_prev⟩ := ih (by omega) (by omega)
      have hak_adj : (prismGraph n).Adj (0, ⟨k, by omega⟩) (0, ⟨k + 1, by omega⟩) := by
        rw [prism_adj_same_iff hn3]; exact Or.inl rfl
      have hak_ne : ((0 : Fin 2), (⟨k, by omega⟩ : Fin n)) ≠ (0, ⟨k + 1, by omega⟩) :=
        prism_mk_ne 0 _ _ (by omega)
      have halts :=
        ((alternatesIn_iff_occPos_two (hcnt (0, ⟨k, by omega⟩))
            (hcnt (0, ⟨k + 1, by omega⟩))).mp
          ((hw.alternatesIn_iff hak_ne).mpr hak_adj)).2
      omega

private lemma prismGraph_four_le_not_two_rep {n : ℕ} (hn : 4 ≤ n) :
    ¬ (prismGraph n).IsKRepresentable 2 := by
  intro hrep2
  have hn3 : 3 ≤ n := by omega
  obtain ⟨_, w₀, hcnt₀, hw₀⟩ := (isKRepresentable_iff_count (prismGraph n) 2).mp hrep2
  obtain ⟨w, hcnt, hw, hv₀⟩ :=
    exists_rot_occPos_zero hcnt₀ hw₀ ((0 : Fin 2), (⟨0, by omega⟩ : Fin n))
  have ha₁ : (prismGraph n).Adj (0, ⟨0, by omega⟩) (0, ⟨1, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inl rfl
  have ha_last : (prismGraph n).Adj (0, ⟨0, by omega⟩) (0, ⟨n - 1, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hb₀ : (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) := by
    rw [prism_adj_zero_one_iff hn3]
  have hnv₀b₁ : ¬ (prismGraph n).Adj (0, ⟨0, by omega⟩) (1, ⟨1, by omega⟩) := by
    rw [prism_adj_zero_one_iff hn3]; omega
  obtain ⟨side, hb₁_side⟩ :=
    exists_onSide_of_not_adj hcnt hw hv₀ (prism_one_ne_zero _ _) hnv₀b₁
  have hb_last_side : OnSide w (0, ⟨0, by omega⟩) (1, ⟨n - 1, by omega⟩) side :=
    prismRowOne_onSide hn hcnt hw hv₀ hb₁_side (n - 1) (by omega) (by omega)
  have hb₁a₁ : (prismGraph n).Adj (1, ⟨1, by omega⟩) (0, ⟨1, by omega⟩) := by
    rw [prism_adj_one_zero_iff hn3]
  have hb₁b₀ : (prismGraph n).Adj (1, ⟨1, by omega⟩) (1, ⟨0, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inr (Or.inl rfl)
  have hnb₁_alast : ¬ (prismGraph n).Adj (1, ⟨1, by omega⟩) (0, ⟨n - 1, by omega⟩) := by
    rw [prism_adj_one_zero_iff hn3]; omega
  have hblast_alast : (prismGraph n).Adj (1, ⟨n - 1, by omega⟩) (0, ⟨n - 1, by omega⟩) := by
    rw [prism_adj_one_zero_iff hn3]
  have hblast_b₀ : (prismGraph n).Adj (1, ⟨n - 1, by omega⟩) (1, ⟨0, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hnblast_a₁ : ¬ (prismGraph n).Adj (1, ⟨n - 1, by omega⟩) (0, ⟨1, by omega⟩) := by
    rw [prism_adj_one_zero_iff hn3]; omega
  have hnot_last_10 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₁_side
    ha₁ hb₀ ha_last hb₁a₁ hb₁b₀ hnb₁_alast
  have hnot_last_01 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb₁_side
    hb₀ ha₁ ha_last hb₁b₀ hb₁a₁ hnb₁_alast
  have hnot_1_last0 := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb_last_side
    ha_last hb₀ ha₁ hblast_alast hblast_b₀ hnblast_a₁
  have hnot_1_0last := not_between_of_onSide_common_neighbor hcnt hw hv₀ hb_last_side
    hb₀ ha_last ha₁ hblast_b₀ hblast_alast hnblast_a₁
  have hc_lt : sideIdx side < 2 := sideIdx_lt_two side
  have hne_1last := occPos_ne_of_ne hcnt
    (prism_mk_ne 0 (by omega) (by omega) (by omega : 1 ≠ n - 1)) hc_lt hc_lt
  have hne_01 := occPos_ne_of_ne hcnt
    (prism_one_ne_zero (⟨0, by omega⟩) (⟨1, by omega⟩)) hc_lt hc_lt
  have hne_0last := occPos_ne_of_ne hcnt
    (prism_one_ne_zero (⟨0, by omega⟩) (⟨n - 1, by omega⟩)) hc_lt hc_lt
  obtain ⟨hsp_penult, hiff_penult⟩ :=
    prismRowZero_interval_side hn hcnt hw hv₀ hb₁_side (n - 2) (by omega) le_rfl
  have hapen_side : OnSide w (0, ⟨0, by omega⟩) (0, ⟨n - 2, by omega⟩) side :=
    prismRowZero_onSide hn hcnt hw hv₀ hb₁_side (by omega) le_rfl
  have hapen_alast : (prismGraph n).Adj (0, ⟨n - 2, by omega⟩) (0, ⟨n - 1, by omega⟩) := by
    rw [prism_adj_same_iff hn3]; exact Or.inl (by omega)
  rw [adj_onSide_neighbor_iff hcnt hw hv₀ hapen_side ha_last] at hapen_alast
  omega

/-- For $n \ge 3$, the prism graph $\mathrm{Pr}_n$ is not $2$-word-representable. -/
theorem not_isKRepresentable_prismGraph_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ (prismGraph n).IsKRepresentable 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact prismGraph_three_not_two_rep
  · exact prismGraph_four_le_not_two_rep hn4

/-- For $n \ge 3$, the representation number of the prism graph satisfies
$3 \le \mathcal{R}(\mathrm{Pr}_n)$. -/
theorem three_le_repNumber_prismGraph {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ (prismGraph n).repNumber :=
  three_le_repNumber_iff.mpr
    ⟨not_isKRepresentable_prismGraph_one n hn, not_isKRepresentable_prismGraph_two hn⟩

/-- Every $m \times n$ cylindric grid graph with $m \ge 2$ and $n \ge 3$ has representation
number at least $3$. -/
theorem three_le_repNumber_cylindricGridGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    3 ≤ (cylindricGridGraph m n).repNumber :=
  (three_le_repNumber_prismGraph hn).trans
    (repNumber_le_of_embedding (prismEmbedCylindric hm))

end Papers.arxiv_2507_16469
