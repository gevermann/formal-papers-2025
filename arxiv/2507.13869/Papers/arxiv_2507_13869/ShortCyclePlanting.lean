module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avi Kadria, Liam Roditty, Aaron Sidford,
   Virginia Vassilevska Williams, Uri Zwick, "Improved girth approximation in weighted
   undirected graphs", arXiv:2507.13869, https://arxiv.org/abs/2507.13869. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2507_13869.Defs
public import Papers.arxiv_2507_13869.Initialize

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Short-Cycle Planting (`arXiv:2507.13869`, Lemma `lem:short_cycle`)

Implements the star-replacement graph transformation from Section 5 (`main.tex:756-820`) and
proves Lemma `lem:short_cycle` (*Weighted Short-cycle Planting*), together with connectedness
preservation and existence of a cycle of length at most `g (1 + 2ε)` avoiding all length-`g`
edges (used in Theorem `thm:lower_bound`).

## Main definitions

- `StarVert`: vertex type `Σ v : V₀, Option (Fin (n_v v))` of the star-replacement graph.

## Main results

- `weighted_short_cycle_planting`: **Lemma `lem:short_cycle`** (`main.tex:756-820`), establishing
  all three clauses (**sizes**, **girth**, **cycle planting**), plus connectedness and a
  length-`≤ g(1 + 2ε)` simple cycle avoiding all length-`g` edges.
- `exists_connected_extension_same_egirth`: extending any finite graph on `Fin n₀` (`n₀ ≥ 1`) to
  a connected graph with the same girth and at least as many edges.
-/

public section

namespace Papers.arxiv_2507_13869

open SimpleGraph

universe u

section StarReplacementConstruction

variable {V₀ : Type u} [Fintype V₀] [DecidableEq V₀]

/-- Star multiplicity `n_v = ⌈2 deg(v) / d_avg⌉ = ⌈n₀ deg(v) / m₀⌉` (`main.tex:785`). -/
private def starSize (n₀ m₀ d : ℕ) : ℕ :=
  (n₀ * d + m₀ - 1) / m₀

private lemma starSize_mul_ge {n₀ m₀ d : ℕ} (hm₀ : 0 < m₀) :
    n₀ * d ≤ starSize n₀ m₀ d * m₀ := by
  unfold starSize
  have h := Nat.div_add_mod (n₀ * d + m₀ - 1) m₀
  have hmod : (n₀ * d + m₀ - 1) % m₀ < m₀ := Nat.mod_lt _ hm₀
  rw [Nat.mul_comm] at h
  omega

private lemma starSize_mul_le {n₀ m₀ d : ℕ} :
    starSize n₀ m₀ d * m₀ ≤ n₀ * d + m₀ - 1 := by
  unfold starSize
  rw [Nat.mul_comm]
  exact Nat.mul_div_le _ m₀

private lemma starSize_pos_of_pos {n₀ m₀ d : ℕ} (hn₀ : 0 < n₀) (hm₀ : 0 < m₀) (hd : 0 < d) :
    0 < starSize n₀ m₀ d := by
  have hge := starSize_mul_ge (n₀ := n₀) (m₀ := m₀) (d := d) hm₀
  have hprod : 0 < n₀ * d := Nat.mul_pos hn₀ hd
  by_contra h0
  have hzero : starSize n₀ m₀ d = 0 := by omega
  rw [hzero, zero_mul] at hge
  omega

private lemma starSize_zero_of_zero {n₀ m₀ : ℕ} (hm₀ : 0 < m₀) :
    starSize n₀ m₀ 0 = 0 := by
  unfold starSize
  rw [mul_zero, zero_add]
  exact Nat.div_eq_of_lt (by omega)

/-- Vertex type of the star-replacement graph: for each `v : V₀`, a center `⟨v, none⟩ = s_v` and
`n_v` leaves `⟨v, some i⟩ = v_i`. -/
abbrev StarVert (n_v : V₀ → ℕ) := Σ v : V₀, Option (Fin (n_v v))

/-- Count of elements `t : Fin d` with `t.val % k = i.val` lies in `[d / k, ⌈d / k⌉]`. -/
private lemma card_mod_eq_bounds {d k : ℕ} (hk : 0 < k) (i : Fin k) :
    d / k ≤ (Finset.univ.filter fun t : Fin d ↦ t.val % k = i.val).card ∧
    (Finset.univ.filter fun t : Fin d ↦ t.val % k = i.val).card ≤ (d + k - 1) / k := by
  have hcard : (Finset.univ.filter fun t : Fin d ↦ t.val % k = i.val).card =
      d / k + if i.val < d % k then 1 else 0 := by
    let q := d / k
    let r := d % k
    have hqr : q * k + r = d := by
      have := Nat.div_add_mod d k; rw [Nat.mul_comm] at this; exact this
    have hr : r < k := Nat.mod_lt d hk
    let m := q + if i.val < r then 1 else 0
    have hbij : Finset.card (Finset.univ.filter fun t : Fin d ↦ t.val % k = i.val) =
        Finset.card (Finset.univ : Finset (Fin m)) := by
      refine Finset.card_bij
        (fun t ht ↦ ⟨t.val / k, by
          have hmod : t.val % k = i.val := (Finset.mem_filter.mp ht).2
          have htd : t.val < d := t.isLt
          have hdiv := Nat.div_add_mod t.val k
          dsimp only [m]
          split_ifs with hir
          · by_contra hge
            have hge' : q + 1 ≤ t.val / k := not_lt.mp hge
            have h1 : (q + 1) * k ≤ k * (t.val / k) := by
              rw [Nat.mul_comm (q + 1) k]; exact Nat.mul_le_mul_left k hge'
            have h2 : q * k + k ≤ t.val := by linarith
            omega
          · by_contra hge
            have hge' : q ≤ t.val / k := not_lt.mp hge
            have h1 : q * k ≤ k * (t.val / k) := by
              rw [Nat.mul_comm q k]; exact Nat.mul_le_mul_left k hge'
            have h2 : r ≤ i.val := not_lt.mp hir
            omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          have hm1 : t₁.val % k = i.val := (Finset.mem_filter.mp ht₁).2
          have hm2 : t₂.val % k = i.val := (Finset.mem_filter.mp ht₂).2
          have hdiv : t₁.val / k = t₂.val / k := by simpa using congrArg Fin.val heq
          have e1 := Nat.div_add_mod t₁.val k
          have e2 := Nat.div_add_mod t₂.val k
          ext
          rw [← e1, ← e2, hdiv, hm1, hm2])
        (fun j _ ↦ by
          have hj_lt : j.val * k + i.val < d := by
            have hj' := j.isLt
            dsimp only [m] at hj'
            split_ifs at hj' with hir
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | heq
              · have h1 : (j.val + 1) * k ≤ q * k := Nat.mul_le_mul_right k hlt
                have hi_lt : i.val < k := i.isLt
                have h2 : j.val * k + k ≤ q * k := by linarith
                omega
              · rw [heq]; omega
            · have h1 : (j.val + 1) * k ≤ q * k := Nat.mul_le_mul_right k hj'
              have hi_lt : i.val < k := i.isLt
              have h2 : j.val * k + k ≤ q * k := by linarith
              omega
          refine ⟨⟨j.val * k + i.val, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
          · ext; dsimp only
            rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, add_zero])
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  constructor
  · omega
  · split_ifs with hir
    · have hr_pos : 1 ≤ d % k := by omega
      have hdiv := Nat.div_add_mod d k
      have hrem : d % k < k := Nat.mod_lt d hk
      have heq : d + k - 1 = k * (d / k + 1) + (d % k - 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [heq, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : d % k - 1 < k), add_zero]
    · have h1 : d ≤ d + k - 1 := by omega
      have h2 := Nat.div_le_div_right (c := k) h1
      omega

section BuildStarPlant

variable (G₀ : SimpleGraph V₀) [DecidableRel G₀.Adj]

/-- Assign each neighbor of `v` in `G₀` a round-robin slot `Fin (n_v v)` (for `n_v v > 0`). -/
private noncomputable def neighborSlot (n_v : V₀ → ℕ) (v : V₀) (hnv : 0 < n_v v)
    (w : V₀) (hadj : G₀.Adj v w) : Fin (n_v v) :=
  let e : (G₀.neighborFinset v) ≃ Fin (G₀.degree v) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_neighborFinset_eq_degree])
  let idx := (e ⟨w, (mem_neighborFinset G₀ v w).mpr hadj⟩).val
  ⟨idx % n_v v, Nat.mod_lt idx hnv⟩

omit [DecidableEq V₀] in
private lemma card_neighbors_in_slot (n_v : V₀ → ℕ) (v : V₀) (hnv : 0 < n_v v) (i : Fin (n_v v)) :
    let _ := Classical.decPred fun w : V₀ ↦
      ∃ hadj : G₀.Adj v w, neighborSlot G₀ n_v v hnv w hadj = i
    G₀.degree v / n_v v ≤
      (Finset.univ.filter fun w : V₀ ↦
        ∃ hadj : G₀.Adj v w, neighborSlot G₀ n_v v hnv w hadj = i).card ∧
    (Finset.univ.filter fun w : V₀ ↦
      ∃ hadj : G₀.Adj v w, neighborSlot G₀ n_v v hnv w hadj = i).card ≤
      (G₀.degree v + n_v v - 1) / n_v v := by
  dsimp only
  let e : (G₀.neighborFinset v) ≃ Fin (G₀.degree v) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_neighborFinset_eq_degree])
  have heq : (Finset.univ.filter fun w : V₀ ↦
        ∃ hadj : G₀.Adj v w, neighborSlot G₀ n_v v hnv w hadj = i).card =
      (Finset.univ.filter fun t : Fin (G₀.degree v) ↦ t.val % n_v v = i.val).card := by
    refine Finset.card_bij
      (fun w hw ↦
        e ⟨w, (mem_neighborFinset G₀ v w).mpr (Finset.mem_filter.mp hw).2.1⟩)
      (fun w hw ↦ by
        obtain ⟨hadj, hslot⟩ := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := congrArg Fin.val hslot
        simpa [neighborSlot, e] using this)
      (fun w₁ hw₁ w₂ hw₂ h ↦ by
        have h1 := e.injective h
        exact congrArg Subtype.val h1)
      (fun t ht ↦ by
        have hmod : t.val % n_v v = i.val := (Finset.mem_filter.mp ht).2
        let sub := e.symm t
        have hadj : G₀.Adj v sub.val := (mem_neighborFinset G₀ v sub.val).mp sub.property
        refine ⟨sub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩, ?_⟩
        · ext
          change (e ⟨sub.val, _⟩).val % n_v v = i.val
          have : (⟨sub.val, (mem_neighborFinset G₀ v sub.val).mpr hadj⟩ :
              G₀.neighborFinset v) = sub := Subtype.ext rfl
          rw [this, e.apply_symm_apply]
          exact hmod
        · have : (⟨sub.val, (mem_neighborFinset G₀ v sub.val).mpr hadj⟩ :
              G₀.neighborFinset v) = sub := Subtype.ext rfl
          rw [this, e.apply_symm_apply])
  refine ⟨(card_mod_eq_bounds hnv i).1.trans_eq (by convert heq.symm),
    Eq.trans_le (by convert heq) (card_mod_eq_bounds hnv i).2⟩

end BuildStarPlant

omit [DecidableEq V₀] in
/-- **Lemma `lem:short_cycle` (*Weighted Short-cycle Planting*)** (`main.tex:756-820`):
For every `ε ∈ [0, 1)` and every finite unweighted graph `G₀` on `V₀` (`n₀ = |V₀|`, `m₀ = |E₀|`)
with finite girth `g = G₀.girth ≥ 3` (`¬ G₀.IsAcyclic`), there exists a finite weighted graph
`(V, G, ℓ)` and subset `S ⊆ V` satisfying:
1. **Sizes**: `3 n₀ ≤ |V| ≤ 4 n₀`, `n₀ ≤ |S|`, and `ε ≤ ℓ(e) ≤ g` for every edge `e` of `G`.
2. **Girth**: every simple cycle in `G` has weighted length at least `g`.
3. **Cycle planting**: every vertex `x ∈ S` is incident to:
   - exactly `1` edge of length `ε`,
   - between `1` and `2` edges of length `g`, and
   - between `⌊m₀ / (2 n₀)⌋` and `⌈m₀ / n₀⌉` edges of length `1`;
   every length-`g` edge has both endpoints in `S`, and changing any single length-`g` edge to
   length `1` creates a simple cycle of length `1 + 2ε`.
4. **Extra structural properties for Theorem `thm:lower_bound`**:
   - if `G₀` is connected then `G` is connected;
   - every edge weight lies in `{ε, 1, g}`;
   - there exists a simple cycle in `G` of length at most `g * (1 + 2ε)` using ZERO length-`g`
     edges (so increasing any length-`g` edge weight does not increase the girth above
     `g * (1 + 2ε)`);
   - there exists a vertex `hub ∉ S` (used to attach pendant leaves when padding to exact `n`). -/
theorem weighted_short_cycle_planting
    (G₀ : SimpleGraph V₀) (hcyc₀ : ¬ G₀.IsAcyclic) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let n₀ := Fintype.card V₀
    let m₀ := edgeCount G₀
    let g := G₀.girth
    3 ≤ g ∧
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (hub : V),
      -- (1) Sizes:
      (3 * n₀ ≤ Fintype.card V ∧ Fintype.card V ≤ 4 * n₀) ∧
      n₀ ≤ S.card ∧
      (∀ u v : V, G.Adj u v → ε ≤ w s(u, v) ∧ w s(u, v) ≤ (g : ℝ)) ∧
      (∀ u v : V, G.Adj u v → w s(u, v) = ε ∨ w s(u, v) = 1 ∨ w s(u, v) = (g : ℝ)) ∧
      -- (2) Girth:
      (∀ (a : V) (c : G.Walk a a), c.IsCycle → (g : ℝ) ≤ walkLength w c) ∧
      -- (3) Cycle planting:
      (∀ x ∈ S,
        let _ := Classical.decRel G.Adj
        (G.neighborFinset x |>.filter fun y ↦ w s(x, y) = ε).card = 1 ∧
        (1 ≤ (G.neighborFinset x |>.filter fun y ↦ w s(x, y) = (g : ℝ)).card ∧
         (G.neighborFinset x |>.filter fun y ↦ w s(x, y) = (g : ℝ)).card ≤ 2) ∧
        (m₀ / (2 * n₀) ≤ (G.neighborFinset x |>.filter fun y ↦ w s(x, y) = 1).card ∧
         (G.neighborFinset x |>.filter fun y ↦ w s(x, y) = 1).card ≤
           Nat.ceil ((m₀ : ℝ) / (n₀ : ℝ)))) ∧
      (∀ u v : V, G.Adj u v → w s(u, v) = (g : ℝ) →
        u ∈ S ∧ v ∈ S ∧
        let w' : Sym2 V → ℝ := fun e ↦ if e = s(u, v) then 1 else w e
        ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ walkLength w' c = 1 + 2 * ε) ∧
      -- (4) Connectedness, non-`S` hub, and length-`≤ g (1 + 2ε)` cycle avoiding length-`g` edges:
      (G₀.Connected → G.Connected) ∧
      hub ∉ S ∧
      (∃ (a : V) (c : G.Walk a a),
        c.IsCycle ∧
        (∀ e ∈ c.edges, w e ≠ (g : ℝ)) ∧
        walkLength w c ≤ (g : ℝ) * (1 + 2 * ε)) := by
  classical
  let _ := Classical.decRel G₀.Adj
  set n₀ : ℕ := Fintype.card V₀
  set m₀ : ℕ := edgeCount G₀
  set g : ℕ := G₀.girth
  obtain ⟨v₀_cyc, c₀, hc₀_cyc, hg_eq⟩ := G₀.exists_girth_eq_length.mpr hcyc₀
  have hg3 : 3 ≤ g := by
    have := hc₀_cyc.three_le_length
    omega
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by
    have : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg3
    linarith
  have hm₀_eq : m₀ = G₀.edgeFinset.card := edgeCount_eq_card_edgeFinset G₀
  have hm₀_pos : 0 < m₀ := by
    rw [hm₀_eq]
    cases hc₀_cyc_eq : c₀ with
    | nil => rw [hc₀_cyc_eq] at hc₀_cyc; exact absurd .nil hc₀_cyc.not_nil
    | @cons _ w₁ _ hadj₁ _ =>
      exact Finset.card_pos.mpr ⟨s(v₀_cyc, w₁), G₀.mem_edgeFinset.mpr hadj₁⟩
  have hn₀_pos : 0 < n₀ := Fintype.card_pos_iff.mpr ⟨v₀_cyc⟩
  let n_v : V₀ → ℕ := fun v ↦ starSize n₀ m₀ (G₀.degree v)
  have hnv_pos : ∀ v w : V₀, G₀.Adj v w → 0 < n_v v := fun v w hadj ↦
    starSize_pos_of_pos hn₀_pos hm₀_pos (Finset.card_pos.mpr
      ⟨w, (mem_neighborFinset G₀ v w).mpr hadj⟩)
  -- Vertex type `V = Σ v : V₀, Option (Fin (n_v v))`.
  let V := StarVert n_v
  -- Define the three edge classes on `V`.
  let isStarEdge (x y : V) : Prop :=
    x.1 = y.1 ∧ ((x.2 = none ∧ y.2.isSome) ∨ (y.2 = none ∧ x.2.isSome))
  let isPathEdge (x y : V) : Prop :=
    ∃ (h : x.1 = y.1) (i j : Fin (n_v x.1)),
      x.2 = some i ∧ y.2 = some (h ▸ j) ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  let isLiftEdge (x y : V) : Prop :=
    ∃ (hadj : G₀.Adj x.1 y.1),
      x.2 = some (neighborSlot G₀ n_v x.1 (hnv_pos x.1 y.1 hadj) y.1 hadj) ∧
      y.2 = some (neighborSlot G₀ n_v y.1 (hnv_pos y.1 x.1 hadj.symm) x.1 hadj.symm)
  have hisStar_symm : ∀ {x y : V}, isStarEdge x y → isStarEdge y x := by
    rintro x y ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  have hisPath_symm : ∀ {x y : V}, isPathEdge x y → isPathEdge y x := by
    rintro ⟨vx, ox⟩ ⟨vy, oy⟩ ⟨h, i, j, hx, hy, hij⟩
    dsimp only at h hx hy
    subst h
    exact ⟨rfl, j, i, hy, hx, hij.symm⟩
  have hisLift_symm : ∀ {x y : V}, isLiftEdge x y → isLiftEdge y x := by
    rintro x y ⟨hadj, hx, hy⟩
    exact ⟨hadj.symm, hy, hx⟩
  let G : SimpleGraph V :=
    { Adj := fun x y ↦ isStarEdge x y ∨ isPathEdge x y ∨ isLiftEdge x y
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl (hisStar_symm h1))
        (fun h2 ↦ h2.elim (fun h21 ↦ Or.inr (Or.inl (hisPath_symm h21)))
          (fun h22 ↦ Or.inr (Or.inr (hisLift_symm h22))))⟩
      loopless := ⟨fun x h ↦ by
        rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, i, j, hx, hy, hij⟩ | ⟨hadj, _, _⟩
        · rw [h1] at h2; simp at h2
        · rw [h1] at h2; simp at h2
        · rw [hx, Option.some.injEq] at hy; subst hy; omega
        · exact hadj.ne rfl⟩ }
  -- Note the three edge classes are pairwise disjoint!
  have hdisj_sp : ∀ {x y : V}, isStarEdge x y → ¬ isPathEdge x y := by
    rintro ⟨vx, ox⟩ ⟨vy, oy⟩ ⟨h1, h2⟩ ⟨_, i, j, hx, hy, _⟩
    dsimp only at h1 h2 hx hy; subst h1
    rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · cases hx
    · cases hy
  have hdisj_sl : ∀ {x y : V}, isStarEdge x y → ¬ isLiftEdge x y := by
    rintro x y ⟨h1, _⟩ ⟨hadj, _, _⟩; exact hadj.ne h1
  have hdisj_pl : ∀ {x y : V}, isPathEdge x y → ¬ isLiftEdge x y := by
    rintro x y ⟨h1, _, _, _, _, _⟩ ⟨hadj, _, _⟩; exact hadj.ne h1
  -- Edge weight function `w : Sym2 V → ℝ`.
  let w : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦
      if isStarEdge x y then ε
      else if isPathEdge x y then (g : ℝ)
      else 1,
      fun x y ↦ by
        by_cases h1 : isStarEdge x y
        · have h1' := hisStar_symm h1; simp [h1, h1']
        · have h1' : ¬ isStarEdge y x := fun h ↦ h1 (hisStar_symm h)
          by_cases h2 : isPathEdge x y
          · have h2' := hisPath_symm h2; simp [h1, h1', h2, h2']
          · have h2' : ¬ isPathEdge y x := fun h ↦ h2 (hisPath_symm h)
            simp [h1, h1', h2, h2']⟩
  have hw_star : ∀ {x y : V}, isStarEdge x y → w s(x, y) = ε := by
    intro x y h; change (if isStarEdge x y then ε else _) = ε; simp [h]
  have hw_path : ∀ {x y : V}, isPathEdge x y → w s(x, y) = (g : ℝ) := by
    intro x y h
    have hns : ¬ isStarEdge x y := fun hs ↦ hdisj_sp hs h
    change (if isStarEdge x y then ε else if isPathEdge x y then (g : ℝ) else 1) = (g : ℝ)
    simp [hns, h]
  have hw_lift : ∀ {x y : V}, isLiftEdge x y → w s(x, y) = 1 := by
    intro x y h
    have hns : ¬ isStarEdge x y := fun hs ↦ hdisj_sl hs h
    have hnp : ¬ isPathEdge x y := fun hp ↦ hdisj_pl hp h
    change (if isStarEdge x y then ε else if isPathEdge x y then (g : ℝ) else 1) = 1
    simp [hns, hnp]
  have hw_nonneg : ∀ e : Sym2 V, 0 ≤ w e := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      change 0 ≤ (if isStarEdge x y then ε else if isPathEdge x y then (g : ℝ) else 1)
      split_ifs <;> linarith
  -- Designated subset `S = { ⟨v, some i⟩ | 1 < n_v v }`.
  let S : Finset V := Finset.univ.filter fun x : V ↦ 1 < n_v x.1 ∧ x.2.isSome
  -- Sum of `n_v v` lies in `[2 n₀, 3 n₀]`.
  have hsum_deg : ∑ v : V₀, G₀.degree v = 2 * m₀ := by
    rw [G₀.sum_degrees_eq_twice_card_edges, hm₀_eq]
  have hsum_nv_bounds : 2 * n₀ ≤ (∑ v : V₀, n_v v) ∧ (∑ v : V₀, n_v v) ≤ 3 * n₀ := by
    constructor
    · have hmul : 2 * n₀ * m₀ ≤ (∑ v : V₀, n_v v) * m₀ := by
        calc 2 * n₀ * m₀ = n₀ * (2 * m₀) := by ring
          _ = n₀ * (∑ v : V₀, G₀.degree v) := by rw [hsum_deg]
          _ = ∑ v : V₀, n₀ * G₀.degree v := by rw [Finset.mul_sum]
          _ ≤ ∑ v : V₀, n_v v * m₀ :=
              Finset.sum_le_sum fun v _ ↦ starSize_mul_ge hm₀_pos
          _ = (∑ v : V₀, n_v v) * m₀ := by rw [Finset.sum_mul]
      exact Nat.le_of_mul_le_mul_right hmul hm₀_pos
    · have hmul : (∑ v : V₀, n_v v) * m₀ ≤ 3 * n₀ * m₀ := by
        calc (∑ v : V₀, n_v v) * m₀ = ∑ v : V₀, n_v v * m₀ := by rw [Finset.sum_mul]
          _ ≤ ∑ v : V₀, (n₀ * G₀.degree v + m₀) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hle := starSize_mul_le (n₀ := n₀) (m₀ := m₀) (d := G₀.degree v)
              dsimp only [n_v]
              omega
          _ = n₀ * (∑ v : V₀, G₀.degree v) + n₀ * m₀ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                smul_eq_mul]
          _ = 3 * n₀ * m₀ := by rw [hsum_deg]; ring
      exact Nat.le_of_mul_le_mul_right hmul hm₀_pos
  -- Card of `V`: `|V| = ∑ v, (n_v v + 1) = n₀ + ∑ v, n_v v ∈ [3 n₀, 4 n₀]`.
  have hcard_V : Fintype.card V = n₀ + ∑ v : V₀, n_v v := by
    simp only [V, StarVert, Fintype.card_sigma, Fintype.card_option, Fintype.card_fin,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, n₀]
    omega
  -- Card of `S`: `|S| = ∑ v, (if 1 < n_v v then n_v v else 0) ≥ (∑ v, n_v v) - n₀ ≥ n₀`.
  have hcard_S : n₀ ≤ S.card := by
    have hS_eq : S.card = ∑ v : V₀, if 1 < n_v v then n_v v else 0 := by
      have hpart : S.card = ∑ v : V₀, (S.filter fun x ↦ x.1 = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      rw [hpart]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : 1 < n_v v
      · simp only [hv, ite_true]
        symm
        have hfin : n_v v = (Finset.univ : Finset (Fin (n_v v))).card := by simp
        rw [hfin]
        refine Finset.card_bij
          (fun i _ ↦ (⟨v, some i⟩ : V))
          (fun i _ ↦
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩, rfl⟩)
          (fun i₁ _ i₂ _ heq ↦ Option.some.inj (eq_of_heq (Sigma.mk.inj heq).2))
          (fun x hx ↦ by
            obtain ⟨hxS, hxv⟩ := Finset.mem_filter.mp hx
            have hsome := (Finset.mem_filter.mp hxS).2.2
            rcases x with ⟨vx, ox⟩
            dsimp only at hxv hsome
            subst hxv
            cases ox with
            | none => simp at hsome
            | some i => exact ⟨i, Finset.mem_univ _, rfl⟩)
      · simp only [hv, ite_false]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
        have h2 := (Finset.mem_filter.mp hx).2
        rw [h2] at h1
        exact hv h1
    have hstep : ∑ v : V₀, n_v v ≤ S.card + n₀ := by
      rw [hS_eq]
      calc ∑ v : V₀, n_v v
          ≤ ∑ v : V₀, ((if 1 < n_v v then n_v v else 0) + 1) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            split_ifs <;> omega
        _ = (∑ v : V₀, if 1 < n_v v then n_v v else 0) + n₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  -- Girth lower bound: every cycle `c` in `G` has `walkLength w c ≥ g`.
  have hgirth_lb : ∀ (a : V) (c : G.Walk a a), c.IsCycle → (g : ℝ) ≤ walkLength w c := by
    intro a c hc
    by_cases hpath : ∃ e ∈ c.edges, w e = (g : ℝ)
    · obtain ⟨e, he, hwe⟩ := hpath
      have hle : w e ≤ walkLength w c := by
        unfold walkLength
        exact List.single_le_sum (fun x hx ↦ by
          rw [List.mem_map] at hx
          obtain ⟨e', _, rfl⟩ := hx
          exact hw_nonneg e') (w e) (List.mem_map.mpr ⟨e, he, rfl⟩)
      linarith
    · push Not at hpath
      -- Every edge of `c` is either a star edge (`x.1 = y.1`, weight `ε`) or a lift edge
      -- (`G₀.Adj x.1 y.1`, weight `1`).
      have hno_path_edge : ∀ {x y : V}, s(x, y) ∈ c.edges → isStarEdge x y ∨ isLiftEdge x y := by
        intro x y hxy
        have hadj : G.Adj x y := c.edges_subset_edgeSet hxy
        rcases hadj with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd (hw_path h2) (hpath s(x, y) hxy)
        · exact Or.inr h3
      -- Project any walk using only star/lift edges onto `G₀`.
      have hproj : ∀ {x y : V} (q : G.Walk x y),
          (∀ e ∈ q.edges, w e ≠ (g : ℝ)) →
          ∃ (q₀ : G₀.Walk x.1 y.1),
            q₀.edges.map (fun e₀ ↦ e₀) =
              (q.edges.filter fun e ↦ w e = 1).map (Sym2.map Sigma.fst) ∧
            (q₀.length : ℝ) ≤ walkLength w q := by
        intro x y q
        induction q with
        | nil =>
          intro _
          exact ⟨.nil, by simp, by simp [walkLength]⟩
        | @cons x y z hadj q' ih =>
          intro hno
          have hno' : ∀ e ∈ q'.edges, w e ≠ (g : ℝ) := fun e he ↦
            hno e (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
          obtain ⟨q₀, hq₀_edges, hq₀_len⟩ := ih hno'
          have hxy_ne : w s(x, y) ≠ (g : ℝ) := hno s(x, y) (by simp)
          rcases hadj with hstar | hpe | hlift
          · rcases hstar with ⟨h1, h2⟩
            have hwe : w s(x, y) = ε := hw_star ⟨h1, h2⟩
            have hne1 : w s(x, y) ≠ 1 := by linarith
            refine ⟨q₀.copy h1.symm rfl, ?_, ?_⟩
            · rw [Walk.edges_copy, Walk.edges_cons, List.filter_cons_of_neg (by simp [hne1])]
              exact hq₀_edges
            · rw [Walk.length_copy, walkLength_cons, hwe]
              linarith
          · exact absurd (hw_path hpe) hxy_ne
          · have hwe : w s(x, y) = 1 := hw_lift hlift
            refine ⟨Walk.cons hlift.1 q₀, ?_, ?_⟩
            · rw [Walk.edges_cons, List.map_cons, Walk.edges_cons,
                List.filter_cons_of_pos (by simp [hwe]), List.map_cons]
              congr 1
            · rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, walkLength_cons, hwe]
              linarith
      obtain ⟨c₀', hc₀'_edges, hc₀'_len⟩ := hproj c hpath
      -- Step 2a: `c₀'` must be non-nil (otherwise all edges of `c` stay in `Star(a.1)`, acyclic!).
      have hc₀'_ne_nil : c₀' ≠ .nil := by
        intro hnil
        have hno_lift : ∀ x y : V, s(x, y) ∈ c.edges → isStarEdge x y := by
          intro x y hxy
          rcases hno_path_edge hxy with h1 | h2
          · exact h1
          · exfalso
            have hmem_filt : s(x, y) ∈ c.edges.filter fun e ↦ w e = 1 :=
              List.mem_filter.mpr ⟨hxy, by simp [hw_lift h2]⟩
            have hmem_map : Sym2.map Sigma.fst s(x, y) ∈
                (c.edges.filter fun e ↦ w e = 1).map (Sym2.map Sigma.fst) :=
              List.mem_map.mpr ⟨s(x, y), hmem_filt, rfl⟩
            rw [← hc₀'_edges, hnil] at hmem_map
            simp at hmem_map
        -- Every edge of `c` is a star edge inside fiber `a.1`, so `⟨a.1, none⟩ ∈ c.support`.
        have hhub_mem : (⟨a.1, none⟩ : V) ∈ c.support := by
          cases hce : c with
          | nil => rw [hce] at hc; exact absurd .nil hc.not_nil
          | @cons _ y _ hadj _ =>
            have hst := hno_lift a y (by rw [hce]; simp)
            rcases hst with ⟨hfst, ⟨hoa, _⟩ | ⟨hoy, _⟩⟩
            · have ha_eq : (⟨a.1, none⟩ : V) = a := Sigma.ext rfl (heq_of_eq hoa.symm)
              rw [ha_eq]
              exact Walk.start_mem_support _
            · have hy_eq : (⟨a.1, none⟩ : V) = y := by
                rcases y with ⟨vy, oy⟩
                dsimp only at hfst hoy
                subst hfst; subst hoy; rfl
              rw [hy_eq]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        let cr : G.Walk ⟨a.1, none⟩ ⟨a.1, none⟩ := c.rotate ⟨a.1, none⟩ hhub_mem
        have hcr_cyc : cr.IsCycle := hc.rotate hhub_mem
        have hcr_edges : cr.edges.Perm c.edges := (Walk.rotate_edges c ⟨a.1, none⟩ hhub_mem).perm
        have hcr_star : ∀ u v : V, s(u, v) ∈ cr.edges → isStarEdge u v := fun u v huv ↦
          hno_lift u v (hcr_edges.mem_iff.mp huv)
        have hlen3 : 3 ≤ cr.length := hcr_cyc.three_le_length
        cases h1 : cr with
        | nil => rw [h1] at hlen3; simp at hlen3
        | @cons _ b _ _ p1 =>
          have hst1 : isStarEdge ⟨a.1, none⟩ b := hcr_star _ _ (by rw [h1]; simp)
          have hb_fst : b.1 = a.1 := hst1.1.symm
          have hb_some : b.2.isSome := by
            rcases hst1.2 with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · cases h
          cases h2 : p1 with
          | nil => rw [h1, h2] at hlen3; simp at hlen3
          | @cons _ d _ _ p2 =>
            have hst2 : isStarEdge b d := hcr_star _ _ (by rw [h1, h2]; simp)
            have hd_eq : d = ⟨a.1, none⟩ := by
              rcases d with ⟨vd, od⟩
              have hfst : vd = a.1 := hst2.1.symm.trans hb_fst
              have hod : od = none := by
                rcases hst2.2 with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h] at hb_some; simp at hb_some
                · exact h
              subst hfst; subst hod; rfl
            subst hd_eq
            cases h3 : p2 with
            | nil => rw [h1, h2, h3] at hlen3; simp at hlen3
            | cons _ p3 =>
              have hnd : cr.support.tail.Nodup := hcr_cyc.support_nodup
              rw [h1, h2, h3] at hnd
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
              exact hnd.2.1 (Walk.end_mem_support p3)
      -- Step 2b: `c₀'` is a trail (lift edges map injectively to `G₀` edges!).
      have hc₀'_trail : c₀'.IsTrail := by
        rw [Walk.isTrail_def]
        have hmap_id : c₀'.edges.map (fun e₀ ↦ e₀) = c₀'.edges := List.map_id _
        rw [hmap_id] at hc₀'_edges
        rw [hc₀'_edges]
        refine List.Nodup.map_on ?_ (hc.isTrail.edges_nodup.filter _)
        intro e₁ he₁ e₂ he₂ heq
        have h1_mem := (List.mem_filter.mp he₁).1
        have h1_w : w e₁ = 1 := of_decide_eq_true (List.mem_filter.mp he₁).2
        have h2_mem := (List.mem_filter.mp he₂).1
        have h2_w : w e₂ = 1 := of_decide_eq_true (List.mem_filter.mp he₂).2
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have hl1 : isLiftEdge x₁ y₁ := by
              rcases hno_path_edge h1_mem with hs | hl
              · exfalso; have := hw_star hs; linarith
              · exact hl
            have hl2 : isLiftEdge x₂ y₂ := by
              rcases hno_path_edge h2_mem with hs | hl
              · exfalso; have := hw_star hs; linarith
              · exact hl
            change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at heq
            rw [Sym2.eq_iff] at heq
            rcases hl1 with ⟨hadj1, hx1, hy1⟩
            rcases hl2 with ⟨hadj2, hx2, hy2⟩
            rcases heq with ⟨hx12, hy12⟩ | ⟨hx12, hy12⟩
            · have hx_eq : x₁ = x₂ := by
                rcases x₁ with ⟨vx₁, ox₁⟩; rcases x₂ with ⟨vx₂, ox₂⟩
                dsimp only at hx12 hx1 hx2 hadj1 hadj2
                subst hx12; congr 1
                rw [hx1, hx2]; congr 1; simp [hy12]
              have hy_eq : y₁ = y₂ := by
                rcases y₁ with ⟨vy₁, oy₁⟩; rcases y₂ with ⟨vy₂, oy₂⟩
                dsimp only at hy12 hy1 hy2 hadj1 hadj2
                subst hy12; congr 1
                rw [hy1, hy2]; congr 1; simp [hx12]
              rw [hx_eq, hy_eq]
            · have hx_eq : x₁ = y₂ := by
                rcases x₁ with ⟨vx₁, ox₁⟩; rcases y₂ with ⟨vy₂, oy₂⟩
                dsimp only at hx12 hx1 hy2 hadj1 hadj2
                subst hx12; congr 1
                rw [hx1, hy2]; congr 1; simp [hy12]
              have hy_eq : y₁ = x₂ := by
                rcases y₁ with ⟨vy₁, oy₁⟩; rcases x₂ with ⟨vx₂, ox₂⟩
                dsimp only at hy12 hy1 hx2 hadj1 hadj2
                subst hy12; congr 1
                rw [hy1, hx2]; congr 1; simp [hx12]
              rw [hx_eq, hy_eq, Sym2.eq_swap]
      have hc₀'_circ : c₀'.IsCircuit := ⟨hc₀'_trail, hc₀'_ne_nil⟩
      have hge_g : g ≤ c₀'.length := by
        have h1 : G₀.egirth ≤ (c₀'.length : ℕ∞) := hc₀'_circ.egirth_le_length
        have h2 : (g : ℕ∞) = G₀.egirth := by
          have hfin : G₀.egirth ≠ ⊤ := by
            rw [ne_eq, SimpleGraph.egirth_eq_top]; exact hcyc₀
          exact (ENat.natCast_toNat hfin)
        rw [← h2, Nat.cast_le] at h1
        exact h1
      have hge_real : (g : ℝ) ≤ (c₀'.length : ℝ) := by exact_mod_cast hge_g
      linarith
  -- Connectedness preservation (`G₀.Connected → G.Connected`).
  have hconn : G₀.Connected → G.Connected := by
    intro hG₀
    have : Nonempty V := ⟨⟨v₀_cyc, none⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    have hto_hub : ∀ z : V, G.Reachable z ⟨z.1, none⟩ := by
      rintro ⟨v, o⟩
      cases o with
      | none => exact Reachable.refl _
      | some i =>
        exact Adj.reachable (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
    have hhub_reach : ∀ u v : V₀, G₀.Reachable u v → G.Reachable ⟨u, none⟩ ⟨v, none⟩ := by
      intro u v hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b d hadj q ih =>
        let ia := neighborSlot G₀ n_v a (hnv_pos a b hadj) b hadj
        let ib := neighborSlot G₀ n_v b (hnv_pos b a hadj.symm) a hadj.symm
        have h1 : G.Reachable ⟨a, none⟩ ⟨a, some ia⟩ :=
          Adj.reachable (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        have h2 : G.Reachable ⟨a, some ia⟩ ⟨b, some ib⟩ :=
          Adj.reachable (Or.inr (Or.inr ⟨hadj, rfl, rfl⟩))
        have h3 : G.Reachable ⟨b, some ib⟩ ⟨b, none⟩ :=
          Adj.reachable (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
        exact ((h1.trans h2).trans h3).trans ih
    exact ((hto_hub x).trans (hhub_reach x.1 y.1 (hG₀ x.1 y.1))).trans (hto_hub y).symm
  -- Lift the shortest cycle `c₀` of `G₀` (`length = g`) to a simple cycle in `G` avoiding all
  -- length-`g` edges and having weighted length `≤ g * (1 + 2ε)`.
  have hshort_avoid : ∃ (a : V) (c : G.Walk a a),
      c.IsCycle ∧ (∀ e ∈ c.edges, w e ≠ (g : ℝ)) ∧ walkLength w c ≤ (g : ℝ) * (1 + 2 * ε) := by
    -- Extract the first edge of `c₀` to determine entry/exit slots around `c₀`.
    cases hc₀_eq : c₀ with
    | nil => rw [hc₀_eq] at hc₀_cyc; exact absurd .nil hc₀_cyc.not_nil
    | @cons _ w₁ _ hadj₀ p₀ =>
      let i_start := neighborSlot G₀ n_v v₀_cyc (hnv_pos v₀_cyc w₁ hadj₀) w₁ hadj₀
      -- Helper: lift any simple path `q` from `u` to `v` (starting at `⟨u, some i_in⟩` and
      -- exiting via `i_out`) to a simple path in `G` staying within `q.support`, avoiding
      -- length-`g` edges, and using at most `q.length` lift edges and `2 * q.length` star edges!
      -- Even cleaner: lift `p₀ : G₀.Walk w₁ v₀_cyc` (a simple path avoiding `s(v₀_cyc, w₁)`
      -- since `c₀ = cons hadj₀ p₀` is a cycle!) to a simple path `q_lift` from `⟨w₁, some j₁⟩` to
      -- `⟨v₀_cyc, some i_start⟩` using only vertices whose `.1 ∈ p₀.support` and avoiding the
      -- lifted edge `s(⟨v₀_cyc, some i_start⟩, ⟨w₁, some j₁⟩)`!
      let j₁ := neighborSlot G₀ n_v w₁ (hnv_pos w₁ v₀_cyc hadj₀.symm) v₀_cyc hadj₀.symm
      have hp₀_path : p₀.IsPath := by
        have h := hc₀_cyc; rw [hc₀_eq] at h
        exact (Walk.cons_isCycle_iff p₀ hadj₀).mp h |>.1
      have hp₀_not : s(v₀_cyc, w₁) ∉ p₀.edges := by
        have h := hc₀_cyc; rw [hc₀_eq] at h
        exact (Walk.cons_isCycle_iff p₀ hadj₀).mp h |>.2
      -- Lift any simple path `q : G₀.Walk s t` from `⟨s, some is⟩` to `⟨t, some it⟩`:
      -- at each vertex `u` on `q`, connect incoming slot `i₁` to outgoing slot `i₂` via either
      -- `nil` (if `i₁ = i₂`) or `i₁ → none → i₂` (length `2ε`).
      have hlift_path : ∀ {s t : V₀} (q : G₀.Walk s t), q.IsPath →
          ∀ (is : Fin (n_v s)) (it : Fin (n_v t)),
          ∃ ql : G.Walk ⟨s, some is⟩ ⟨t, some it⟩,
            ql.IsPath ∧
            (∀ e ∈ ql.edges, w e ≠ (g : ℝ)) ∧
            (∀ z ∈ ql.support, z.1 ∈ q.support) ∧
            (∀ a b : V, s(a, b) ∈ ql.edges → isLiftEdge a b → s(a.1, b.1) ∈ q.edges) ∧
            walkLength w ql ≤ (q.length : ℝ) + (2 * (q.length : ℝ) + 2) * ε := by
        intro s t q
        induction q with
        | @nil s =>
          intro _ is it
          by_cases heq : is = it
          · subst heq
            exact ⟨.nil, .nil, fun _ h ↦ by simp at h, fun z hz ↦ by simp at hz; simp [hz],
              fun _ _ h ↦ by simp at h, by simp [walkLength]; linarith⟩
          · have h1 : G.Adj ⟨s, some is⟩ ⟨s, none⟩ := Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
            have h2 : G.Adj ⟨s, none⟩ ⟨s, some it⟩ := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            let ql : G.Walk ⟨s, some is⟩ ⟨s, some it⟩ := Walk.cons h1 (Walk.cons h2 .nil)
            have hql_path : ql.IsPath := by
              refine Walk.IsPath.mk' ?_
              simp only [ql, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
              refine ⟨⟨fun h ↦ ?_,
                fun h ↦ heq (Option.some.inj (eq_of_heq (Sigma.mk.inj h).2))⟩, fun h ↦ ?_⟩
              · have h2 := eq_of_heq (Sigma.mk.inj h).2; cases h2
              · have h2 := eq_of_heq (Sigma.mk.inj h).2; cases h2
            have hw1 : w s((⟨s, some is⟩ : V), ⟨s, none⟩) = ε :=
              hw_star (x := ⟨s, some is⟩) (y := ⟨s, none⟩) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
            have hw2 : w s((⟨s, none⟩ : V), ⟨s, some it⟩) = ε :=
              hw_star (x := ⟨s, none⟩) (y := ⟨s, some it⟩) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            refine ⟨ql, hql_path, ?_, ?_, ?_, ?_⟩
            · intro e he
              simp only [ql, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · rw [hw1]; linarith
              · rw [hw2]; linarith
            · intro z hz
              simp only [ql, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl <;> simp
            · intro a b hab hlift
              simp only [ql, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hab
              rcases hab with h | h <;>
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hlift.1.ne
            · simp only [ql, walkLength_cons, walkLength_nil, add_zero, Walk.length_nil,
                Nat.cast_zero, mul_zero, zero_add]
              rw [hw1, hw2]
              linarith
        | @cons s u t hadj q' ih =>
          intro hq_path is it
          have hs_not_q' : s ∉ q'.support := by
            have hnd := hq_path.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          let is' := neighborSlot G₀ n_v s (hnv_pos s u hadj) u hadj
          let iu := neighborSlot G₀ n_v u (hnv_pos u s hadj.symm) s hadj.symm
          obtain ⟨qr, hqr_path, hqr_nog, hqr_sup, hqr_lift, hqr_len⟩ :=
            ih (Walk.IsPath.of_cons hq_path) iu it
          have hlift_su : G.Adj ⟨s, some is'⟩ ⟨u, some iu⟩ :=
            Or.inr (Or.inr ⟨hadj, rfl, rfl⟩)
          have hw_su : w s(⟨s, some is'⟩, ⟨u, some iu⟩) = 1 :=
            hw_lift ⟨hadj, rfl, rfl⟩
          -- Prepend either `nil` or `is → none → is'` before `hlift_su :: qr`.
          have hnot_s_qr : ∀ z ∈ qr.support, z.1 ≠ s := fun z hz hcontra ↦
            hs_not_q' (hcontra ▸ hqr_sup z hz)
          by_cases heq : is = is'
          · subst heq
            let ql : G.Walk ⟨s, some is'⟩ ⟨t, some it⟩ := Walk.cons hlift_su qr
            have hql_path : ql.IsPath := by
              refine Walk.IsPath.cons hqr_path fun hmem ↦ hnot_s_qr _ hmem rfl
            refine ⟨ql, hql_path, ?_, ?_, ?_, ?_⟩
            · intro e he
              rw [Walk.edges_cons, List.mem_cons] at he
              rcases he with rfl | he'
              · rw [hw_su]; linarith
              · exact hqr_nog e he'
            · intro z hz
              rw [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact Walk.start_mem_support _
              · exact List.mem_cons_of_mem _ (hqr_sup z hz')
            · intro a b hab hl
              rw [Walk.edges_cons, List.mem_cons] at hab
              rcases hab with h | h
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp
                · simp [Sym2.eq_swap]
              · exact List.mem_cons_of_mem _ (hqr_lift a b h hl)
            · simp only [ql, walkLength_cons, hw_su, Walk.length_cons, Nat.cast_add, Nat.cast_one]
              linarith
          · have h1 : G.Adj ⟨s, some is⟩ ⟨s, none⟩ := Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
            have h2 : G.Adj ⟨s, none⟩ ⟨s, some is'⟩ := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
            let ql : G.Walk ⟨s, some is⟩ ⟨t, some it⟩ :=
              Walk.cons h1 (Walk.cons h2 (Walk.cons hlift_su qr))
            have hql_path : ql.IsPath := by
              have hp1 : (Walk.cons hlift_su qr).IsPath :=
                Walk.IsPath.cons hqr_path fun hmem ↦ hnot_s_qr _ hmem rfl
              have hp2 : (Walk.cons h2 (Walk.cons hlift_su qr)).IsPath :=
                Walk.IsPath.cons hp1 fun hmem ↦ by
                  rw [Walk.support_cons, List.mem_cons] at hmem
                  rcases hmem with h | h
                  · cases h
                  · exact hnot_s_qr _ h rfl
              refine Walk.IsPath.cons hp2 fun hmem ↦ ?_
              simp only [Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with h | h | h
              · cases h
              · exact heq (Option.some.inj (eq_of_heq (Sigma.mk.inj h).2))
              · exact hnot_s_qr _ h rfl
            refine ⟨ql, hql_path, ?_, ?_, ?_, ?_⟩
            · intro e he
              simp only [ql, Walk.edges_cons, List.mem_cons] at he
              rcases he with rfl | rfl | rfl | he'
              · rw [hw_star (x := ⟨s, some is⟩) (y := ⟨s, none⟩) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩]
                linarith
              · rw [hw_star (x := ⟨s, none⟩) (y := ⟨s, some is'⟩) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩]
                linarith
              · rw [hw_su]; linarith
              · exact hqr_nog e he'
            · intro z hz
              simp only [ql, Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | rfl | rfl | hz'
              · exact Walk.start_mem_support _
              · exact Walk.start_mem_support _
              · exact Walk.start_mem_support _
              · exact List.mem_cons_of_mem _ (hqr_sup z hz')
            · intro a b hab hl
              simp only [ql, Walk.edges_cons, List.mem_cons] at hab
              rcases hab with h | h | h | h
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hl.1.ne
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hl.1.ne
              · rw [Sym2.eq_iff] at h
                rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp
                · simp [Sym2.eq_swap]
              · exact List.mem_cons_of_mem _ (hqr_lift a b h hl)
            · simp only [ql, walkLength_cons, hw_su, Walk.length_cons, Nat.cast_add, Nat.cast_one]
              rw [hw_star (x := ⟨s, some is⟩) (y := ⟨s, none⟩) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩,
                hw_star (x := ⟨s, none⟩) (y := ⟨s, some is'⟩) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩]
              linarith
      obtain ⟨ql, hql_path, hql_nog, _, hql_lift, hql_len⟩ :=
        hlift_path p₀ hp₀_path j₁ i_start
      have hclose_adj : G.Adj ⟨v₀_cyc, some i_start⟩ ⟨w₁, some j₁⟩ :=
        Or.inr (Or.inr ⟨hadj₀, rfl, rfl⟩)
      have hnot_in_ql : s(⟨v₀_cyc, some i_start⟩, ⟨w₁, some j₁⟩) ∉ ql.edges := by
        intro hin
        exact hp₀_not (hql_lift _ _ hin ⟨hadj₀, rfl, rfl⟩)
      let c_lift : G.Walk ⟨v₀_cyc, some i_start⟩ ⟨v₀_cyc, some i_start⟩ :=
        Walk.cons hclose_adj ql
      have hc_lift_cyc : c_lift.IsCycle :=
        (Walk.cons_isCycle_iff ql hclose_adj).mpr ⟨hql_path, hnot_in_ql⟩
      have hp₀_len_eq : (p₀.length : ℝ) + 1 = (g : ℝ) := by
        have : p₀.length + 1 = g := by
          rw [← Walk.length_cons hadj₀ p₀, ← hc₀_eq, ← hg_eq]
        exact_mod_cast this
      refine ⟨⟨v₀_cyc, some i_start⟩, c_lift, hc_lift_cyc, ?_, ?_⟩
      · intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · rw [hw_lift ⟨hadj₀, rfl, rfl⟩]; linarith
        · exact hql_nog e he'
      · rw [walkLength_cons, hw_lift ⟨hadj₀, rfl, rfl⟩]
        nlinarith
  -- Package all clauses of Lemma `lem:short_cycle`!
  refine ⟨hg3, V, inferInstance, inferInstance, G, w, S, ⟨v₀_cyc, none⟩,
    ⟨by omega, by omega⟩, hcard_S, ?_, ?_, hgirth_lb, ?_, ?_, hconn, ?_, hshort_avoid⟩
  · intro x y hxy
    rcases hxy with h1 | h2 | h3
    · rw [hw_star h1]; exact ⟨le_rfl, by linarith⟩
    · rw [hw_path h2]; exact ⟨by linarith, le_rfl⟩
    · rw [hw_lift h3]; exact ⟨hε1.le, hg_gt1.le⟩
  · intro x y hxy
    rcases hxy with h1 | h2 | h3
    · exact Or.inl (hw_star h1)
    · exact Or.inr (Or.inr (hw_path h2))
    · exact Or.inr (Or.inl (hw_lift h3))
  · -- Cycle planting degree counts for every `x ∈ S`.
    intro x hx
    obtain ⟨hnv_gt1, hx_some⟩ := (Finset.mem_filter.mp hx).2
    rcases x with ⟨v, ox⟩
    cases ox with
    | none => simp at hx_some
    | some i =>
      dsimp only at hnv_gt1
      have hnv_pos_v : 0 < n_v v := by omega
      -- (a) Exactly 1 edge of length `ε`: `{ ⟨v, none⟩ }`.
      have hstar_set : (G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = ε) =
          {⟨v, none⟩} := by
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hwe⟩
          rcases hadj with ⟨h1, h2⟩ | hpe | hle
          · rcases y with ⟨vy, oy⟩; dsimp only at h1 h2; subst h1
            rcases h2 with ⟨hc, _⟩ | ⟨rfl, _⟩
            · cases hc
            · rfl
          · exfalso; have := hw_path hpe; linarith
          · exfalso; have := hw_lift hle; linarith
        · rintro rfl
          have hs : isStarEdge ⟨v, some i⟩ ⟨v, none⟩ := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
          exact ⟨Or.inl hs, hw_star hs⟩
      -- (b) Between 1 and 2 edges of length `g`: `⟨v, some j⟩` with `|j - i| = 1`.
      have hpath_set_card :
          1 ≤ (G.neighborFinset ⟨v, some i⟩ |>.filter
            fun y ↦ w s(⟨v, some i⟩, y) = (g : ℝ)).card ∧
          (G.neighborFinset ⟨v, some i⟩ |>.filter
            fun y ↦ w s(⟨v, some i⟩, y) = (g : ℝ)).card ≤ 2 := by
        set Pset := G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = (g : ℝ)
        have hmem_P : ∀ y : V, y ∈ Pset ↔ isPathEdge ⟨v, some i⟩ y := by
          intro y
          simp only [Pset, Finset.mem_filter, mem_neighborFinset]
          constructor
          · rintro ⟨hadj, hwe⟩
            rcases hadj with hs | hp | hl
            · exfalso; have := hw_star hs; linarith
            · exact hp
            · exfalso; have := hw_lift hl; linarith
          · intro hp; exact ⟨Or.inr (Or.inl hp), hw_path hp⟩
        constructor
        · have hi_lt := i.isLt
          by_cases hi0 : i.val = 0
          · have hlt1 : 1 < n_v v := hnv_gt1
            refine Finset.card_pos.mpr ⟨⟨v, some ⟨1, hlt1⟩⟩, (hmem_P _).mpr ?_⟩
            exact ⟨rfl, i, ⟨1, hlt1⟩, rfl, rfl, Or.inl (by dsimp only; omega)⟩
          · refine Finset.card_pos.mpr ⟨⟨v, some ⟨i.val - 1, by omega⟩⟩, (hmem_P _).mpr ?_⟩
            exact ⟨rfl, i, ⟨i.val - 1, by dsimp only; omega⟩, rfl, rfl,
              Or.inr (by dsimp only; omega)⟩
        · -- Map `Pset` injectively into `Bool` (`true` for `i + 1`, `false` for `i - 1`).
          have hle_bool : Pset.card ≤ (Finset.univ : Finset Bool).card := by
            refine Finset.card_le_card_of_injOn
              (fun y ↦ decide (∃ j : Fin (n_v v), y = ⟨v, some j⟩ ∧ i.val + 1 = j.val))
              (fun _ _ ↦ Finset.mem_univ _) ?_
            intro y₁ hy₁ y₂ hy₂ heq
            obtain ⟨h1, i₁, j₁, hx1, hy1, hij1⟩ := (hmem_P y₁).mp hy₁
            obtain ⟨h2, i₂, j₂, hx2, hy2, hij2⟩ := (hmem_P y₂).mp hy₂
            rcases y₁ with ⟨vy₁, oy₁⟩; rcases y₂ with ⟨vy₂, oy₂⟩
            dsimp only at h1 h2 hx1 hx2 hy1 hy2
            subst h1; subst h2
            rw [Option.some.injEq] at hx1 hx2
            subst hx1; subst hx2
            dsimp only at hy1 hy2
            subst hy1; subst hy2
            dsimp only at heq
            rcases hij1 with h1p | h1m <;> rcases hij2 with h2p | h2m
            · congr 2; ext; omega
            · exfalso
              have ht : decide (∃ j : Fin (n_v v),
                  (⟨v, some j₁⟩ : V) = ⟨v, some j⟩ ∧ i.val + 1 = j.val) = true :=
                decide_eq_true ⟨j₁, rfl, h1p⟩
              have hf : decide (∃ j : Fin (n_v v),
                  (⟨v, some j₂⟩ : V) = ⟨v, some j⟩ ∧ i.val + 1 = j.val) = false := by
                rw [decide_eq_false_iff_not]
                rintro ⟨j, hj, hval⟩
                have := Option.some.inj (eq_of_heq (Sigma.mk.inj hj).2)
                subst this; omega
              rw [ht, hf] at heq; cases heq
            · exfalso
              have hf : decide (∃ j : Fin (n_v v),
                  (⟨v, some j₁⟩ : V) = ⟨v, some j⟩ ∧ i.val + 1 = j.val) = false := by
                rw [decide_eq_false_iff_not]
                rintro ⟨j, hj, hval⟩
                have := Option.some.inj (eq_of_heq (Sigma.mk.inj hj).2)
                subst this; omega
              have ht : decide (∃ j : Fin (n_v v),
                  (⟨v, some j₂⟩ : V) = ⟨v, some j⟩ ∧ i.val + 1 = j.val) = true :=
                decide_eq_true ⟨j₂, rfl, h2p⟩
              rw [hf, ht] at heq; cases heq
            · congr 2; ext; omega
          simpa using hle_bool
      -- (c) Between `⌊m₀ / (2n₀)⌋` and `⌈m₀ / n₀⌉` edges of length `1`.
      have hlift_card :
          m₀ / (2 * n₀) ≤
            (G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = 1).card ∧
          (G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = 1).card ≤
            Nat.ceil ((m₀ : ℝ) / (n₀ : ℝ)) := by
        have hcard_eq :
            (G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = 1).card =
            (Finset.univ.filter fun u : V₀ ↦
              ∃ hadj : G₀.Adj v u, neighborSlot G₀ n_v v hnv_pos_v u hadj = i).card := by
          refine Finset.card_bij
            (fun y _ ↦ y.1)
            (fun y hy ↦ by
              obtain ⟨hadj, hwe⟩ := Finset.mem_filter.mp hy
              rw [mem_neighborFinset] at hadj
              rcases hadj with hs | hp | ⟨hadj₀, hxslot, _⟩
              · exfalso; have := hw_star hs; linarith
              · exfalso; have := hw_path hp; linarith
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀, ?_⟩
                exact Option.some.inj hxslot.symm)
            (fun y₁ hy₁ y₂ hy₂ heq ↦ by
              obtain ⟨hadj₁, hwe₁⟩ := Finset.mem_filter.mp hy₁
              obtain ⟨hadj₂, hwe₂⟩ := Finset.mem_filter.mp hy₂
              rw [mem_neighborFinset] at hadj₁ hadj₂
              have hl1 : isLiftEdge ⟨v, some i⟩ y₁ := by
                rcases hadj₁ with hs | hp | hl
                · exfalso; have := hw_star hs; linarith
                · exfalso; have := hw_path hp; linarith
                · exact hl
              have hl2 : isLiftEdge ⟨v, some i⟩ y₂ := by
                rcases hadj₂ with hs | hp | hl
                · exfalso; have := hw_star hs; linarith
                · exfalso; have := hw_path hp; linarith
                · exact hl
              rcases y₁ with ⟨v₁, o₁⟩; rcases y₂ with ⟨v₂, o₂⟩
              dsimp only at heq hl1 hl2
              subst heq
              rcases hl1 with ⟨_, _, ho1⟩; rcases hl2 with ⟨_, _, ho2⟩
              dsimp only at ho1 ho2
              congr 1; rw [ho1, ho2])
            (fun u hu ↦ by
              obtain ⟨hadj₀, hslot⟩ := (Finset.mem_filter.mp hu).2
              let ju := neighborSlot G₀ n_v u (hnv_pos u v hadj₀.symm) v hadj₀.symm
              have hl : isLiftEdge ⟨v, some i⟩ ⟨u, some ju⟩ :=
                ⟨hadj₀, congrArg some hslot.symm, rfl⟩
              exact ⟨⟨u, some ju⟩,
                Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (Or.inr (Or.inr hl)),
                  hw_lift hl⟩, rfl⟩)
        rw [hcard_eq]
        obtain ⟨hlo_slot, hhi_slot⟩ := card_neighbors_in_slot G₀ n_v v hnv_pos_v i
        -- Since `1 < n_v v = (n₀ * deg(v) + m₀ - 1) / m₀`, we have `m₀ < n₀ * deg(v)`.
        have hm_lt_nd : m₀ < n₀ * G₀.degree v := by
          by_contra hle
          have h1 : n₀ * G₀.degree v + m₀ - 1 < 2 * m₀ := by omega
          have h2 : n_v v < 2 := by
            change (n₀ * G₀.degree v + m₀ - 1) / m₀ < 2
            exact Nat.div_lt_of_lt_mul (by omega)
          omega
        have hnv_mul_lt : n_v v * m₀ ≤ 2 * n₀ * G₀.degree v := by
          have := starSize_mul_le (n₀ := n₀) (m₀ := m₀) (d := G₀.degree v)
          have h2 : 2 * n₀ * G₀.degree v = 2 * (n₀ * G₀.degree v) := by ring
          dsimp only [n_v]
          omega
        have hlo_bound : m₀ / (2 * n₀) ≤ G₀.degree v / n_v v := by
          set q := m₀ / (2 * n₀)
          have hq_mul : 2 * n₀ * q ≤ m₀ := Nat.mul_div_le m₀ (2 * n₀)
          have hstep : q * n_v v * m₀ ≤ G₀.degree v * m₀ := by
            calc q * n_v v * m₀ = q * (n_v v * m₀) := by ring
              _ ≤ q * (2 * n₀ * G₀.degree v) := Nat.mul_le_mul_left q hnv_mul_lt
              _ = (2 * n₀ * q) * G₀.degree v := by ring
              _ ≤ m₀ * G₀.degree v := Nat.mul_le_mul_right _ hq_mul
              _ = G₀.degree v * m₀ := by ring
          exact (Nat.le_div_iff_mul_le hnv_pos_v).mpr (Nat.le_of_mul_le_mul_right hstep hm₀_pos)
        have hhi_bound : (G₀.degree v + n_v v - 1) / n_v v ≤ Nat.ceil ((m₀ : ℝ) / (n₀ : ℝ)) := by
          set r := Nat.ceil ((m₀ : ℝ) / (n₀ : ℝ))
          have hm_le_rn : m₀ ≤ r * n₀ := by
            have h1 : (m₀ : ℝ) / (n₀ : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
            have hn_rpos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_pos
            have h2 : (m₀ : ℝ) ≤ (r : ℝ) * (n₀ : ℝ) := (div_le_iff₀ hn_rpos).mp h1
            exact_mod_cast h2
          have hdeg_le : G₀.degree v ≤ r * n_v v := by
            have hstep : n₀ * G₀.degree v ≤ n₀ * (r * n_v v) := by
              calc n₀ * G₀.degree v ≤ n_v v * m₀ := starSize_mul_ge hm₀_pos
                _ ≤ n_v v * (r * n₀) := Nat.mul_le_mul_left _ hm_le_rn
                _ = n₀ * (r * n_v v) := by ring
            exact Nat.le_of_mul_le_mul_left hstep hn₀_pos
          have hcomm : n_v v * r = r * n_v v := Nat.mul_comm _ _
          exact (Nat.div_le_iff_le_mul_add_pred hnv_pos_v).mpr (by omega)
        constructor
        · have hlo' : G₀.degree v / n_v v ≤ (Finset.univ.filter fun u : V₀ ↦
              ∃ hadj : G₀.Adj v u, neighborSlot G₀ n_v v hnv_pos_v u hadj = i).card := by
            convert hlo_slot
          exact hlo_bound.trans hlo'
        · have hhi' : (Finset.univ.filter fun u : V₀ ↦
              ∃ hadj : G₀.Adj v u, neighborSlot G₀ n_v v hnv_pos_v u hadj = i).card ≤
              (G₀.degree v + n_v v - 1) / n_v v := by
            convert hhi_slot
          exact hhi'.trans hhi_bound
      exact ⟨by convert (by rw [hstar_set, Finset.card_singleton] :
          (G.neighborFinset ⟨v, some i⟩ |>.filter fun y ↦ w s(⟨v, some i⟩, y) = ε).card = 1),
        by convert hpath_set_card, by convert hlift_card⟩
  · -- Every length-`g` edge has both endpoints in `S`, and setting its weight to `1` creates a
    -- triangle of length `1 + 2ε`.
    intro u v hadj hwg
    have hpe : isPathEdge u v := by
      rcases hadj with hs | hp | hl
      · exfalso; have := hw_star hs; linarith
      · exact hp
      · exfalso; have := hw_lift hl; linarith
    rcases u with ⟨vu, ou⟩; rcases v with ⟨vv, ov⟩
    rcases hpe with ⟨hv_eq, i, j, hou, hov, hij⟩
    dsimp only at hv_eq i j hou hov
    subst hv_eq
    dsimp only at hov
    subst hou; subst hov
    have hnv_gt1 : 1 < n_v vu := by
      have hi := i.isLt; have hj := j.isLt; omega
    have huS : (⟨vu, some i⟩ : V) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnv_gt1, rfl⟩
    have hvS : (⟨vu, some j⟩ : V) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnv_gt1, rfl⟩
    refine ⟨huS, hvS, ⟨vu, none⟩, ?_⟩
    have h1 : G.Adj ⟨vu, none⟩ ⟨vu, some i⟩ := Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    have h2 : G.Adj ⟨vu, some i⟩ ⟨vu, some j⟩ := Or.inr (Or.inl ⟨rfl, i, j, rfl, rfl, hij⟩)
    have h3 : G.Adj ⟨vu, some j⟩ ⟨vu, none⟩ := Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    have hij_ne : i ≠ j := by
      intro heq
      have hval : i.val = j.val := congrArg Fin.val heq
      rcases hij with h | h
      · exact Nat.succ_ne_self j.val (hval ▸ h)
      · exact Nat.succ_ne_self i.val (hval.symm ▸ h)
    have h_ne_ni : (⟨vu, none⟩ : V) ≠ ⟨vu, some i⟩ := fun h ↦ by
      have h2 := eq_of_heq (Sigma.mk.inj h).2; cases h2
    have h_ne_nj : (⟨vu, none⟩ : V) ≠ ⟨vu, some j⟩ := fun h ↦ by
      have h2 := eq_of_heq (Sigma.mk.inj h).2; cases h2
    have h_ne_ij : (⟨vu, some i⟩ : V) ≠ ⟨vu, some j⟩ := fun h ↦
      hij_ne (Option.some.inj (eq_of_heq (Sigma.mk.inj h).2))
    let tri : G.Walk ⟨vu, none⟩ ⟨vu, none⟩ := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))
    have htri_cyc : tri.IsCycle := by
      refine (Walk.cons_isCycle_iff (Walk.cons h2 (Walk.cons h3 .nil)) h1).mpr ⟨?_, ?_⟩
      · refine Walk.IsPath.mk' ?_
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨h_ne_ij, h_ne_ni.symm⟩, h_ne_nj.symm⟩
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
          not_or, Sym2.eq_iff]
        exact ⟨⟨fun h ↦ h_ne_ni h.1, fun h ↦ h_ne_nj h.1⟩,
          ⟨fun h ↦ h_ne_nj h.1, fun h ↦ h_ne_ij h.2⟩⟩
    refine ⟨tri, htri_cyc, ?_⟩
    simp only [tri, walkLength_cons, walkLength_nil, add_zero]
    have hne1 : s((⟨vu, none⟩ : V), ⟨vu, some i⟩) ≠ s(⟨vu, some i⟩, ⟨vu, some j⟩) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ne_ni h
      · exact h_ne_nj h
    have hne3 : s((⟨vu, some j⟩ : V), ⟨vu, none⟩) ≠ s(⟨vu, some i⟩, ⟨vu, some j⟩) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h_ne_nj h
      · exact h_ne_ni h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_true,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne3,
      hw_star (x := ⟨vu, none⟩) (y := ⟨vu, some i⟩) ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
      hw_star (x := ⟨vu, some j⟩) (y := ⟨vu, none⟩) ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩]
    ring
  · -- `hub = ⟨v₀_cyc, none⟩ ∉ S`.
    simp [S]

/-- Helper for Theorem `thm:lower_bound`: any finite graph `G₀` on `Fin n₀` (`n₀ ≥ 1`) extends to
a connected graph `G₁ ≥ G₀` on `Fin n₀` having the exact same set of cycles (hence the same
`egirth` and at least as many edges). -/
theorem exists_connected_extension_same_egirth {n₀ : ℕ} (hn₀ : 0 < n₀)
    (G₀ : SimpleGraph (Fin n₀)) :
    ∃ G₁ : SimpleGraph (Fin n₀),
      G₀ ≤ G₁ ∧ G₁.Connected ∧ G₁.egirth = G₀.egirth ∧ edgeCount G₀ ≤ edgeCount G₁ := by
  classical
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀⟩⟩
  -- Strong induction on the number of unreachable pairs `n₀^2 - |{ (u, v) | G.Reachable u v }|`.
  have hgen : ∀ (m : ℕ) (G : SimpleGraph (Fin n₀)),
      Fintype.card (Fin n₀ × Fin n₀) -
        (Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦ G.Reachable p.1 p.2).card ≤ m →
      ∃ G₁ : SimpleGraph (Fin n₀),
        G ≤ G₁ ∧ G₁.Connected ∧ G₁.egirth = G.egirth ∧ edgeCount G ≤ edgeCount G₁ := by
    intro m
    induction m with
    | zero =>
      intro G hm
      have hall : (Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦ G.Reachable p.1 p.2) =
          Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin n₀ × Fin n₀))
          (fun p ↦ G.Reachable p.1 p.2)
        rw [Finset.card_univ] at hle
        omega
      refine ⟨G, le_rfl, SimpleGraph.Connected.mk fun u v ↦ ?_, rfl, le_rfl⟩
      have hmem : (u, v) ∈ Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦ G.Reachable p.1 p.2 := by
        rw [hall]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
    | succ m ih =>
      intro G hm
      by_cases hconn : G.Connected
      · exact ⟨G, le_rfl, hconn, rfl, le_rfl⟩
      · have hex_unreach : ∃ a b : Fin n₀, ¬ G.Reachable a b := by
          by_contra hall
          push Not at hall
          exact hconn (SimpleGraph.Connected.mk hall)
        obtain ⟨a, b, hab_unreach⟩ := hex_unreach
        have hab_ne : a ≠ b := fun h ↦ hab_unreach (h ▸ Reachable.refl a)
        -- Add single bridge edge `s(a, b)`.
        let G' : SimpleGraph (Fin n₀) :=
          { Adj := fun x y ↦ G.Adj x y ∨ s(x, y) = s(a, b)
            symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
              (fun h2 ↦ Or.inr (by rw [Sym2.eq_swap]; exact h2))⟩
            loopless := ⟨fun x h ↦ h.elim (fun h1 ↦ h1.ne rfl) (fun h2 ↦ by
              rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab_ne rfl)⟩ }
        have hle_G' : G ≤ G' := fun _ _ h ↦ Or.inl h
        have hreach_G' : G'.Reachable a b := Adj.reachable (Or.inr rfl)
        have hcard_lt : (Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦ G.Reachable p.1 p.2).card <
            (Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦ G'.Reachable p.1 p.2).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((Finset.mem_filter.mp hp).2).mono hle_G'⟩
          · intro heq
            have hmem : (a, b) ∈ Finset.univ.filter fun p : Fin n₀ × Fin n₀ ↦
                G'.Reachable p.1 p.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_G'⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact hab_unreach hmem.2
        -- Every cycle in `G'` uses only edges of `G` (since `s(a, b)` is a bridge!).
        have hegirth_eq : G'.egirth = G.egirth := by
          refine le_antisymm (SimpleGraph.egirth_anti hle_G') ?_
          rw [SimpleGraph.le_egirth]
          intro v c hc
          have hno_ab : s(a, b) ∉ c.edges := by
            intro hin
            have ha_mem : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c hin
            let cr : G'.Walk a a := c.rotate a ha_mem
            have hcr_cyc : cr.IsCycle := hc.rotate ha_mem
            have hcr_edges : cr.edges.Perm c.edges := (Walk.rotate_edges c a ha_mem).perm
            have hin_cr : s(a, b) ∈ cr.edges := hcr_edges.mem_iff.mpr hin
            -- Split `cr` into a path from `a` to `b` avoiding `s(a, b)`.
            have hsplit : ∀ {u w : Fin n₀} (q : G'.Walk u w), q.edges.Nodup →
                s(a, b) ∈ q.edges →
                (∃ q₁ : G'.Walk u a, ∃ q₂ : G'.Walk b w,
                  s(a, b) ∉ q₁.edges ∧ s(a, b) ∉ q₂.edges) ∨
                (∃ q₁ : G'.Walk u b, ∃ q₂ : G'.Walk a w,
                  s(a, b) ∉ q₁.edges ∧ s(a, b) ∉ q₂.edges) := by
              intro u w q
              induction q with
              | nil => intro _ h; simp at h
              | @cons x y z hadj q' ih =>
                intro hnd hmem
                rw [Walk.edges_cons, List.nodup_cons] at hnd
                rw [Walk.edges_cons, List.mem_cons] at hmem
                rcases hmem with heq | hmem'
                · rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨.nil, q', by simp, hnd.1⟩
                  · exact Or.inr ⟨.nil, q', by simp, by rw [Sym2.eq_swap]; exact hnd.1⟩
                · have hne : s(x, y) ≠ s(a, b) := fun h ↦ hnd.1 (h ▸ hmem')
                  rcases ih hnd.2 hmem' with ⟨q₁, q₂, h1, h2⟩ | ⟨q₁, q₂, h1, h2⟩
                  · exact Or.inl ⟨Walk.cons hadj q₁, q₂, by simp [hne.symm, h1], h2⟩
                  · exact Or.inr ⟨Walk.cons hadj q₁, q₂, by simp [hne.symm, h1], h2⟩
            have hto_G : ∀ {u w : Fin n₀} (q : G'.Walk u w), s(a, b) ∉ q.edges →
                G.Reachable u w := by
              intro u w q hnot
              exact ⟨q.transfer G fun e he ↦ by
                induction e using Sym2.ind with
                | _ x y =>
                  have hne : s(x, y) ≠ s(a, b) := fun h ↦ hnot (h ▸ he)
                  exact (q.edges_subset_edgeSet he).resolve_right hne⟩
            rcases hsplit cr hcr_cyc.isTrail.edges_nodup hin_cr with
              ⟨q₁, q₂, _, h2⟩ | ⟨q₁, q₂, h1, _⟩
            · exact hab_unreach (hto_G q₂ h2).symm
            · exact hab_unreach (hto_G q₁ h1)
          have htr_mem : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
            intro e he
            induction e using Sym2.ind with
            | _ x y =>
              have hne : s(x, y) ≠ s(a, b) := fun h ↦ hno_ab (h ▸ he)
              exact (c.edges_subset_edgeSet he).resolve_right hne
          have hc_G : (c.transfer G htr_mem).IsCycle :=
            (Walk.isCycle_transfer htr_mem).mpr hc
          have hlen_eq : (c.transfer G htr_mem).length = c.length := Walk.length_transfer c htr_mem
          rw [← hlen_eq]
          exact hc_G.egirth_le_length
        have hedges_le : edgeCount G ≤ edgeCount G' := by
          let _ := Classical.decRel G.Adj
          let _ := Classical.decRel G'.Adj
          rw [edgeCount_eq_card_edgeFinset, edgeCount_eq_card_edgeFinset]
          exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hle_G')
        obtain ⟨G₁, hle₁, hconn₁, heg₁, hed₁⟩ := ih G' (by omega)
        exact ⟨G₁, hle_G'.trans hle₁, hconn₁, heg₁.trans hegirth_eq, hedges_le.trans hed₁⟩
  exact hgen _ G₀ le_rfl

end StarReplacementConstruction

end Papers.arxiv_2507_13869
