module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Refutation
   of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths",
   arXiv:2508.04872, https://arxiv.org/abs/2508.04872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04872.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Iteration Lower Bound for Directed Acyclic Graphs

Formalization of Section 3 (`main.tex:683-819`) of Atalig and Chrobak (`arXiv:2508.04872`),
constructing the family of weighted directed acyclic graphs `G_n = (V_n, E_n)` with
`|V_n| = 4n + 2` vertices and `|E_n| = 6n` edges on which Elmasry's algorithm performs exactly `n`
iterations (and hence `Ω(|V_n|)` iterations and `Ω(|E_n| · |V_n|)` running time, refuting the
claimed `Õ(m √n)` bound).

## Main definitions

* `Papers.arxiv_2508_04872.DagSide` and `DagVertex`: top (`x`) and bottom (`y`) rails of `G_n`,
  with vertices `x_0, …, x_{2n}, y_0, …, y_{2n}`.
* `Papers.arxiv_2508_04872.dagGraph`: the weighted DAG `G_n` (`main.tex:683-693`).

## Main results

* `dagGraph_card_vertices` and `dagGraph_card_edges`: `|V_n| = 4n + 2` and `|E_n| = 6n`
  (`main.tex:693`).
* `dagGraph_negPotential` and `dagGraph_negPotential_y_odd_eq_sum`: closed-form and geometric-sum
  expressions for the first-phase potential `η⁻` (`main.tex:711-723`).
* `dagGraph_elmasryPotential`: closed-form values of Elmasry's potential `η` on all vertices of
  `G_n` (`main.tex:729-752`).
* `dagGraph_elmasryStep_block0` and `dagGraph_elmasryStep_flip`: reduced weights on block `i = 0`
  (with `ℓ_η(y_1, x_2) = 3^{n-1}` and `ℓ_η(y_1, y_2) = 2 · 3^{n-1}`, clarifying the exponent typo
  in `main.tex:764` witnessed by `dagGraph_block0_reduced_weight_ne_pow_n`) and vertical flip on
  blocks `1 ≤ i < n` (`main.tex:754-818`).
* `dagGraph_elmasry_iterations`: `G_n` is not neutralized after any `t < n` iterations and is
  neutralized after `n` iterations (`main.tex:704-768`).
-/

public section

namespace Papers.arxiv_2508_04872

open TauCeti WeightedDigraph

/-- The two rails (`x` top rail and `y` bottom rail) of the DAG family `G_n` (`main.tex:684`). -/
inductive DagSide : Type
  | x
  | y
  deriving DecidableEq

namespace DagSide

/-- Vertical flip swapping the `x` and `y` rails (`main.tex:639-640, 768`). -/
@[expose]
def flip : DagSide → DagSide
  | x => y
  | y => x

@[simp]
theorem flip_flip (s : DagSide) : s.flip.flip = s := by
  cases s <;> rfl

/-- Equivalence swapping the `x` and `y` rails. -/
def flipEquiv : DagSide ≃ DagSide where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip

instance : Fintype DagSide :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then x else y
      invFun := fun s ↦ match s with | x => true | y => false
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

theorem card_dagSide : Fintype.card DagSide = 2 := by
  decide

end DagSide

/-- Vertex type `V_n = {x_0, …, x_{2n}, y_0, …, y_{2n}}` of the DAG `G_n` (`main.tex:684`). -/
abbrev DagVertex (n : ℕ) : Type := DagSide × Fin (2 * n + 1)

/-- Vertex `x_k` of `G_n`. -/
@[expose]
def dagX {n : ℕ} (k : Fin (2 * n + 1)) : DagVertex n := (.x, k)

/-- Vertex `y_k` of `G_n`. -/
@[expose]
def dagY {n : ℕ} (k : Fin (2 * n + 1)) : DagVertex n := (.y, k)

/-- Directed adjacency relation of `G_n` (`main.tex:685-691`):
even indices step horizontally `(s, 2i) → (s, 2i + 1)`, while odd indices connect to both rails
`(s, 2i + 1) → (t, 2i + 2)`. -/
@[expose]
def dagAdj (n : ℕ) (u v : DagVertex n) : Prop :=
  v.2.val = u.2.val + 1 ∧ (u.2.val % 2 = 0 → v.1 = u.1)

/-- Decidability of directed adjacency in `G_n`. -/
local instance instDecidableRelDagAdj (n : ℕ) : DecidableRel (dagAdj n) :=
  fun u v ↦ inferInstanceAs (Decidable (v.2.val = u.2.val + 1 ∧ (u.2.val % 2 = 0 → v.1 = u.1)))

/-- Integer edge weight function `ℓ` of `G_n` (`main.tex:687-691`). -/
@[expose]
def dagWeight (n : ℕ) (u v : DagVertex n) : ℤ :=
  if u.2.val % 2 = 0 then
    match u.1 with
    | .x => -2 * (3 : ℤ) ^ (n - u.2.val / 2)
    | .y => -(3 : ℤ) ^ (n - u.2.val / 2)
  else
    match u.1, v.1 with
    | .x, .x => 2 * (3 : ℤ) ^ (n - u.2.val / 2 - 1)
    | .x, .y => (3 : ℤ) ^ (n - u.2.val / 2 - 1)
    | .y, _ => 0

/-- The weighted DAG `G_n = (V_n, E_n)` of Section 3 (`main.tex:683-693`). -/
@[expose]
def dagGraph (n : ℕ) : WeightedDigraph (DagVertex n) where
  Adj := dagAdj n
  weight := dagWeight n

/-- Decidability of directed adjacency in `dagGraph n`. -/
local instance instDecidableRelDagGraphAdj (n : ℕ) : DecidableRel (dagGraph n).Adj :=
  instDecidableRelDagAdj n

/-- `|V_n| = 4n + 2` (`main.tex:693`). -/
theorem dagGraph_card_vertices (n : ℕ) :
    Fintype.card (DagVertex n) = 4 * n + 2 := by
  rw [Fintype.card_prod, DagSide.card_dagSide, Fintype.card_fin]
  omega

/-- `|E_n| = 6n` (`main.tex:693`). -/
theorem dagGraph_card_edges (n : ℕ) :
    (Finset.univ.filter fun e : DagVertex n × DagVertex n ↦ (dagGraph n).Adj e.1 e.2).card =
      6 * n := by
  classical
  let mkEdge : Fin n × Fin 6 → DagVertex n × DagVertex n := fun ⟨i, t⟩ ↦
    let e0 : Fin (2 * n + 1) := ⟨2 * i.val, by omega⟩
    let e1 : Fin (2 * n + 1) := ⟨2 * i.val + 1, by omega⟩
    let e2 : Fin (2 * n + 1) := ⟨2 * i.val + 2, by omega⟩
    match t with
    | ⟨0, _⟩ => ((.x, e0), (.x, e1))
    | ⟨1, _⟩ => ((.y, e0), (.y, e1))
    | ⟨2, _⟩ => ((.x, e1), (.x, e2))
    | ⟨3, _⟩ => ((.x, e1), (.y, e2))
    | ⟨4, _⟩ => ((.y, e1), (.x, e2))
    | ⟨5, _⟩ => ((.y, e1), (.y, e2))
  have hcard : (Finset.univ.image mkEdge).card = 6 * n := by
    rw [Finset.card_image_of_injective]
    · simp [Nat.mul_comm]
    · intro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
      fin_cases t₁ <;> fin_cases t₂ <;> simp only [mkEdge, Prod.mk.injEq, Fin.ext_iff] at h
      all_goals
        first
        | (have : i₁ = i₂ := Fin.ext (by omega); subst this; rfl)
        | omega
        | simp at h
  rw [← hcard]
  congr 1
  ext ⟨⟨s₁, k₁⟩, ⟨s₂, k₂⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ⟨hk, hside⟩
    dsimp only at hk hside
    have hk1 : k₁.val < 2 * n := by omega
    let i : Fin n := ⟨k₁.val / 2, by omega⟩
    by_cases heven : k₁.val % 2 = 0
    · have hs : s₂ = s₁ := hside heven
      subst hs
      cases s₂
      · refine ⟨(i, 0), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
      · refine ⟨(i, 1), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
    · cases s₁ <;> cases s₂
      · refine ⟨(i, 2), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
      · refine ⟨(i, 3), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
      · refine ⟨(i, 4), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
      · refine ⟨(i, 5), ?_⟩
        ext <;> simp [mkEdge, i] <;> omega
  · rintro ⟨⟨i, t⟩, h⟩
    fin_cases t <;> simp only [mkEdge, Prod.mk.injEq, Fin.ext_iff] at h <;>
      rcases h with ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩ <;>
      refine ⟨by dsimp only; omega, fun hev ↦ ?_⟩ <;>
      first | rfl | (dsimp only at hev; omega)

/-- `G_n` is acyclic (every edge increments the `Fin (2n + 1)` layer index by `1`). -/
theorem dagGraph_isAcyclic (n : ℕ) : (dagGraph n).IsAcyclic :=
  IsAcyclic.of_rank (fun v ↦ v.2.val) (fun _ _ h ↦ by have := h.1; omega)

/-- `G_n` has no negative cycles. -/
theorem dagGraph_noNegCycle (n : ℕ) : (dagGraph n).NoNegCycle :=
  NoNegCycle.of_isAcyclic (dagGraph_isAcyclic n)

/-- Every power of `3` is congruent to `1` modulo `2`. -/
private theorem pow3_mod_two (k : ℕ) : ((3 : ℤ) ^ k) % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

/-- `2 * ((a - b) / 2) = a - b` whenever `a % 2 = 1` and `b % 2 = 1`. -/
private theorem two_mul_ediv_sub_of_odd {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (2 : ℤ) * ((a - b) / 2) = a - b := by
  omega

/-- `2 * ((-a - b) / 2) = -a - b` whenever `a % 2 = 1` and `b % 2 = 1`. -/
private theorem two_mul_ediv_neg_sub_of_odd {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (2 : ℤ) * ((-a - b) / 2) = -a - b := by
  omega

/-- `3^a ≤ 3^b` when `a ≤ b`. -/
private theorem pow3_le_pow3 {a b : ℕ} (h : a ≤ b) : (3 : ℤ) ^ a ≤ (3 : ℤ) ^ b :=
  pow_le_pow_right₀ (by decide) h

/-- `0 < 3^a` in `ℤ`. -/
private theorem pow3_pos (a : ℕ) : (0 : ℤ) < (3 : ℤ) ^ a :=
  pow_pos (by decide) a

/-- Exact closed-form first-phase potential `η⁻` on `G_n` (`main.tex:711-723`). -/
def dagNegPot (n : ℕ) (v : DagVertex n) : ℤ :=
  if v.2.val = 0 then 0
  else if v.2.val % 2 = 1 then
    match v.1 with
    | .x => (-(3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)) / 2
    | .y => ((3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)) / 2
  else
    ((3 : ℤ) ^ (n - v.2.val / 2 + 1) - (3 : ℤ) ^ (n + 1)) / 2

/-- Exact closed-form Elmasry potential `η` on `G_n` (`main.tex:729-752`). -/
def dagElmasryPot (n : ℕ) (v : DagVertex n) : ℤ :=
  if v.2.val = 0 then 0
  else if v.2.val % 2 = 1 then
    dagNegPot n v
  else
    match v.1 with
    | .x => ((3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)) / 2
    | .y => (-(3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)) / 2

/-- `2 * dagNegPot n v` in closed form without division. -/
private theorem two_mul_dagNegPot_eq (n : ℕ) (v : DagVertex n) :
    (2 : ℤ) * dagNegPot n v =
      if v.2.val = 0 then 0
      else if v.2.val % 2 = 1 then
        match v.1 with
        | .x => -(3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)
        | .y => (3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)
      else
        (3 : ℤ) ^ (n - v.2.val / 2 + 1) - (3 : ℤ) ^ (n + 1) := by
  dsimp only [dagNegPot]
  split_ifs with h0 h1
  · rfl
  · cases v.1 <;> dsimp only
    · exact two_mul_ediv_neg_sub_of_odd (pow3_mod_two _) (pow3_mod_two _)
    · exact two_mul_ediv_sub_of_odd (pow3_mod_two _) (pow3_mod_two _)
  · exact two_mul_ediv_sub_of_odd (pow3_mod_two _) (pow3_mod_two _)

/-- `2 * dagElmasryPot n v` in closed form without division. -/
private theorem two_mul_dagElmasryPot_eq (n : ℕ) (v : DagVertex n) :
    (2 : ℤ) * dagElmasryPot n v =
      if v.2.val = 0 then 0
      else if v.2.val % 2 = 1 then
        (2 : ℤ) * dagNegPot n v
      else
        match v.1 with
        | .x => (3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1)
        | .y => -(3 : ℤ) ^ (n - v.2.val / 2) - (3 : ℤ) ^ (n + 1) := by
  dsimp only [dagElmasryPot]
  split_ifs with h0 h1
  · rfl
  · rfl
  · cases v.1 <;> dsimp only
    · exact two_mul_ediv_sub_of_odd (pow3_mod_two _) (pow3_mod_two _)
    · exact two_mul_ediv_neg_sub_of_odd (pow3_mod_two _) (pow3_mod_two _)

/-- Exact equality `dagNegPot n v = dagNegPot n u + dagWeight n u v` along every non-positive edge
of `G_n`. -/
private theorem dagNegPot_edge_eq (n : ℕ) {u v : DagVertex n}
    (hadj : (dagGraph n).Adj u v) (hnp : (dagGraph n).weight u v ≤ 0) :
    dagNegPot n v = dagNegPot n u + (dagGraph n).weight u v := by
  have hk : v.2.val = u.2.val + 1 := hadj.1
  have hu_lt : u.2.val < 2 * n := by omega
  change dagNegPot n v = dagNegPot n u + dagWeight n u v
  suffices h : (2 : ℤ) * dagNegPot n v = (2 : ℤ) * dagNegPot n u + 2 * dagWeight n u v by omega
  rw [two_mul_dagNegPot_eq, two_mul_dagNegPot_eq]
  dsimp only [dagWeight]
  by_cases hev : u.2.val % 2 = 0
  · have hs : v.1 = u.1 := hadj.2 hev
    have hv0 : v.2.val ≠ 0 := by omega
    have hv1 : v.2.val % 2 = 1 := by omega
    have hdiv : v.2.val / 2 = u.2.val / 2 := by omega
    simp only [hv0, hv1, hev, ↓reduceIte, hdiv, hs, Nat.reduceEqDiff]
    by_cases hu0 : u.2.val = 0
    · simp only [hu0, ↓reduceIte, Nat.zero_div, Nat.sub_zero, pow_succ]
      cases u.1 <;> ring
    · simp only [hu0, ↓reduceIte, pow_succ]
      cases u.1 <;> ring
  · have hu1 : u.2.val % 2 = 1 := by omega
    have hu0 : u.2.val ≠ 0 := by omega
    have hv0 : v.2.val ≠ 0 := by omega
    have hv1 : ¬ v.2.val % 2 = 1 := by omega
    have hdiv : v.2.val / 2 = u.2.val / 2 + 1 := by omega
    have hexp : n - (u.2.val / 2 + 1) + 1 = n - u.2.val / 2 := by omega
    have hys : u.1 = .y := by
      cases hu_s : u.1
      · exfalso
        have hpos : 0 < dagWeight n u v := by
          dsimp only [dagWeight]
          simp only [hev, ↓reduceIte, hu_s]
          cases v.1
          · linarith [pow3_pos (n - u.2.val / 2 - 1)]
          · exact pow3_pos (n - u.2.val / 2 - 1)
        exact not_lt.mpr hnp hpos
      · rfl
    simp only [hv0, hv1, hu0, hu1, ↓reduceIte, hys, hdiv, hexp, Nat.reduceEqDiff]
    ring

/-- **First-phase potential `η⁻` on `G_n`** (`main.tex:711-723`). -/
theorem dagGraph_negPotential (n : ℕ) (v : DagVertex n) :
    (dagGraph n).negPotential v = dagNegPot n v := by
  have hle : dagNegPot n v ≤ (dagGraph n).negPotential v := by
    refine le_negPotential_of_edges (dagGraph_noNegCycle n) (dagNegPot n) ?_ ?_ v
    · intro w
      suffices h : (2 : ℤ) * dagNegPot n w ≤ 0 by omega
      rw [two_mul_dagNegPot_eq]
      split_ifs with h0 h1
      · rfl
      · cases w.1
        · linarith [pow3_pos (n - w.2.val / 2), pow3_pos (n + 1)]
        · have := pow3_le_pow3 (a := n - w.2.val / 2) (b := n + 1) (by omega); linarith
      · have := pow3_le_pow3 (a := n - w.2.val / 2 + 1) (b := n + 1) (by omega); linarith
    · intro a b hadj hnp
      exact le_of_eq (dagNegPot_edge_eq n hadj hnp)
  have hge : ∀ k (hk : k < 2 * n + 1) (s : DagSide),
      (dagGraph n).negPotential (s, ⟨k, hk⟩) ≤ dagNegPot n (s, ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk s
      simpa [dagNegPot] using negPotential_nonpos (dagGraph_noNegCycle n) (s, ⟨0, hk⟩)
    | succ k ih =>
      intro hk s
      by_cases hev : k % 2 = 0
      · let u : DagVertex n := (s, ⟨k, by omega⟩)
        let w : DagVertex n := (s, ⟨k + 1, hk⟩)
        have hadj : (dagGraph n).Adj u w := ⟨rfl, fun _ ↦ rfl⟩
        have hnp : (dagGraph n).weight u w ≤ 0 := by
          change dagWeight n u w ≤ 0
          dsimp only [dagWeight, u]
          simp only [hev, ↓reduceIte]
          cases s <;> linarith [pow3_pos (n - k / 2)]
        have hstep := negPotential_le_add_of_nonpos (dagGraph_noNegCycle n) hadj hnp
        have heq := dagNegPot_edge_eq n hadj hnp
        have ihu := ih (by omega) s
        linarith
      · let u : DagVertex n := (.y, ⟨k, by omega⟩)
        let w : DagVertex n := (s, ⟨k + 1, hk⟩)
        have hadj : (dagGraph n).Adj u w := ⟨rfl, fun h ↦ absurd h hev⟩
        have hnp : (dagGraph n).weight u w ≤ 0 := by
          change dagWeight n u w ≤ 0
          dsimp only [dagWeight, u]
          simp only [hev, ↓reduceIte]
          exact le_rfl
        have hstep := negPotential_le_add_of_nonpos (dagGraph_noNegCycle n) hadj hnp
        have heq := dagNegPot_edge_eq n hadj hnp
        have ihu := ih (by omega) .y
        linarith
  exact le_antisymm (hge v.2.val v.2.isLt v.1) hle

/-- Geometric-sum formula `η⁻(y_{2i+1}) = -∑_{j=0}^{i} 3^{n-j} = (3^{n-i} - 3^{n+1}) / 2`
(`main.tex:712-714`). -/
theorem dagGraph_negPotential_y_odd_eq_sum (n i : ℕ) (hi : i < n) :
    (dagGraph n).negPotential (.y, ⟨2 * i + 1, by omega⟩) =
      -(∑ j ∈ Finset.range (i + 1), (3 : ℤ) ^ (n - j)) := by
  rw [dagGraph_negPotential]
  suffices h : (2 : ℤ) * dagNegPot n (.y, ⟨2 * i + 1, by omega⟩) =
      -2 * (∑ j ∈ Finset.range (i + 1), (3 : ℤ) ^ (n - j)) by omega
  rw [two_mul_dagNegPot_eq]
  have h0 : ¬ (2 * i + 1 = 0) := by omega
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp only [h0, h1, ↓reduceIte, hdiv]
  clear h0 h1 hdiv
  induction i with
  | zero =>
    simp [pow_succ]
    ring
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (by omega)
    have hexp : n - i = (n - (i + 1)) + 1 := by omega
    rw [hexp, pow_succ] at hprev
    linarith

/-- **Elmasry's potential `η` on `G_n`** (`main.tex:729-752`). -/
theorem dagGraph_elmasryPotential (n : ℕ) (v : DagVertex n) :
    (dagGraph n).elmasryPotential v = dagElmasryPot n v := by
  have hle : dagElmasryPot n v ≤ (dagGraph n).elmasryPotential v := by
    refine le_elmasryPotential_of_edges (dagGraph_noNegCycle n) (dagElmasryPot n) ?_ ?_ v
    · intro w
      rw [dagGraph_negPotential]
      suffices h : (2 : ℤ) * dagElmasryPot n w ≤ (2 : ℤ) * dagNegPot n w by omega
      rw [two_mul_dagElmasryPot_eq, two_mul_dagNegPot_eq]
      split_ifs with h0 h1
      · rfl
      · rfl
      · have hpos := pow3_pos (n - w.2.val / 2)
        have hpow : (3 : ℤ) ^ (n - w.2.val / 2 + 1) = (3 : ℤ) ^ (n - w.2.val / 2) * 3 :=
          pow_succ _ _
        rw [hpow]
        cases w.1 <;> dsimp only <;> linarith
    · intro a b hadj hnn
      have hk : b.2.val = a.2.val + 1 := hadj.1
      have ha_lt : a.2.val < 2 * n := by omega
      have ha_odd : a.2.val % 2 = 1 := by
        by_contra hev
        have hev' : a.2.val % 2 = 0 := by omega
        have hneg : dagWeight n a b < 0 := by
          dsimp only [dagWeight]
          simp only [hev', ↓reduceIte]
          cases a.1 <;> linarith [pow3_pos (n - a.2.val / 2)]
        exact not_lt.mpr hnn hneg
      change dagElmasryPot n b ≤ dagElmasryPot n a + dagWeight n a b
      suffices h : (2 : ℤ) * dagElmasryPot n b ≤
          (2 : ℤ) * dagElmasryPot n a + 2 * dagWeight n a b by omega
      rw [two_mul_dagElmasryPot_eq, two_mul_dagElmasryPot_eq]
      have ha0 : a.2.val ≠ 0 := by omega
      have hb0 : b.2.val ≠ 0 := by omega
      have hb1 : ¬ b.2.val % 2 = 1 := by omega
      have ha_neven : ¬ a.2.val % 2 = 0 := by omega
      have hdiv : b.2.val / 2 = a.2.val / 2 + 1 := by omega
      have hsub : n - a.2.val / 2 - 1 = n - (a.2.val / 2 + 1) := by omega
      have hexp : n - a.2.val / 2 = (n - (a.2.val / 2 + 1)) + 1 := by omega
      simp only [hb0, hb1, ha0, ha_odd, ↓reduceIte, two_mul_dagNegPot_eq, hdiv]
      dsimp only [dagWeight]
      simp only [ha_neven, ↓reduceIte]
      rw [hsub, hexp]
      simp only [pow_succ]
      have hpos := pow3_pos (n - (a.2.val / 2 + 1))
      cases a.1 <;> cases b.1 <;> dsimp only <;> linarith
  have hge : (dagGraph n).elmasryPotential v ≤ dagElmasryPot n v := by
    by_cases h0 : v.2.val = 0
    · have := elmasryPotential_nonpos (dagGraph_noNegCycle n) v
      simpa [dagElmasryPot, h0] using this
    · by_cases h1 : v.2.val % 2 = 1
      · have := elmasryPotential_le_negPotential (dagGraph_noNegCycle n) v
        rw [dagGraph_negPotential] at this
        simpa [dagElmasryPot, h0, h1] using this
      · let u : DagVertex n := (.x, ⟨v.2.val - 1, by omega⟩)
        have hu_val : u.2.val = v.2.val - 1 := rfl
        have hadj : (dagGraph n).Adj u v := ⟨by omega, fun h ↦ by omega⟩
        have hnn : 0 ≤ (dagGraph n).weight u v := by
          change 0 ≤ dagWeight n u v
          dsimp only [dagWeight, u]
          have hu_neven : ¬ (v.2.val - 1) % 2 = 0 := by omega
          simp only [hu_neven, ↓reduceIte]
          cases v.1 <;> linarith [pow3_pos (n - (v.2.val - 1) / 2 - 1)]
        have hstep := elmasryPotential_le_add_of_nonneg (dagGraph_noNegCycle n) hadj hnn
        have hu_le : (dagGraph n).elmasryPotential u ≤ dagNegPot n u := by
          rw [← dagGraph_negPotential]
          exact elmasryPotential_le_negPotential (dagGraph_noNegCycle n) u
        have hcalc : dagNegPot n u + dagWeight n u v = dagElmasryPot n v := by
          suffices h : (2 : ℤ) * dagNegPot n u + 2 * dagWeight n u v =
              (2 : ℤ) * dagElmasryPot n v by omega
          rw [two_mul_dagNegPot_eq, two_mul_dagElmasryPot_eq]
          have hu0 : u.2.val ≠ 0 := by omega
          have hu1 : u.2.val % 2 = 1 := by omega
          have hu_neven : ¬ u.2.val % 2 = 0 := by omega
          have hdiv : u.2.val / 2 = v.2.val / 2 - 1 := by omega
          have hsub : n - (v.2.val / 2 - 1) - 1 = n - v.2.val / 2 := by omega
          have hexp : n - (v.2.val / 2 - 1) = (n - v.2.val / 2) + 1 := by omega
          simp only [h0, h1, hu0, hu1, ↓reduceIte]
          dsimp only [dagWeight]
          simp only [hu_neven, ↓reduceIte, hdiv]
          rw [hsub, hexp, pow_succ]
          dsimp only [u]
          cases v.1 <;> dsimp only <;> ring
        change (dagGraph n).elmasryPotential v ≤
          (dagGraph n).elmasryPotential u + dagWeight n u v at hstep
        linarith
  exact le_antisymm hge hle

/-- Closed-form reduced weights of `(dagGraph n).elmasryStep`. -/
theorem dagGraph_elmasryStep_weight (n : ℕ) (u v : DagVertex n) :
    (dagGraph n).elmasryStep.weight u v =
      dagWeight n u v + dagElmasryPot n u - dagElmasryPot n v := by
  rw [elmasryStep_weight, dagGraph_elmasryPotential, dagGraph_elmasryPotential]
  rfl

/-- **Block `i = 0` reduced weights after one iteration** (`main.tex:763-764`, clarifying the
exponent on `(y_1, x_2)` and `(y_1, y_2)` as `3^{n-1}` and `2 · 3^{n-1}` rather than `3^n` and
`2 · 3^n`). -/
theorem dagGraph_elmasryStep_block0 (n : ℕ) (hn : 1 ≤ n) :
    (dagGraph n).elmasryStep.weight (.x, ⟨0, by omega⟩) (.x, ⟨1, by omega⟩) = 0 ∧
    (dagGraph n).elmasryStep.weight (.y, ⟨0, by omega⟩) (.y, ⟨1, by omega⟩) = 0 ∧
    (dagGraph n).elmasryStep.weight (.x, ⟨1, by omega⟩) (.x, ⟨2, by omega⟩) = 0 ∧
    (dagGraph n).elmasryStep.weight (.x, ⟨1, by omega⟩) (.y, ⟨2, by omega⟩) = 0 ∧
    (dagGraph n).elmasryStep.weight (.y, ⟨1, by omega⟩) (.x, ⟨2, by omega⟩) = (3 : ℤ) ^ (n - 1) ∧
    (dagGraph n).elmasryStep.weight (.y, ⟨1, by omega⟩) (.y, ⟨2, by omega⟩) =
      2 * (3 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have calc_eq : ∀ (u v : DagVertex (m + 1)) (r : ℤ),
      2 * dagWeight (m + 1) u v + (2 : ℤ) * dagElmasryPot (m + 1) u -
        (2 : ℤ) * dagElmasryPot (m + 1) v = 2 * r →
      (dagGraph (m + 1)).elmasryStep.weight u v = r := fun u v r h ↦ by
    rw [dagGraph_elmasryStep_weight]; omega
  refine ⟨calc_eq _ _ 0 ?_, calc_eq _ _ 0 ?_, calc_eq _ _ 0 ?_, calc_eq _ _ 0 ?_,
    calc_eq _ _ ((3 : ℤ) ^ m) ?_, calc_eq _ _ (2 * (3 : ℤ) ^ m) ?_⟩ <;>
  · rw [two_mul_dagElmasryPot_eq, two_mul_dagElmasryPot_eq]
    simp only [dagWeight, two_mul_dagNegPot_eq, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
      Nat.sub_zero, Nat.one_ne_zero, Nat.one_mod, Nat.reduceDiv, OfNat.ofNat_ne_zero,
      Nat.mod_self, Nat.div_self, Nat.ofNat_pos, Nat.reduceEqDiff, Nat.add_sub_cancel, pow_succ]
    ring

/-- **Formalization note witness for `main.tex:764`**:
For `n = 1`, `(dagGraph 1).elmasryStep.weight (y_1, x_2) = 1 ≠ 3^1` and
`(dagGraph 1).elmasryStep.weight (y_1, y_2) = 2 ≠ 2 · 3^1`. -/
theorem dagGraph_block0_reduced_weight_ne_pow_n :
    (dagGraph 1).elmasryStep.weight (.y, ⟨1, by decide⟩) (.x, ⟨2, by decide⟩) = 1 ∧
    (dagGraph 1).elmasryStep.weight (.y, ⟨1, by decide⟩) (.x, ⟨2, by decide⟩) ≠ (3 : ℤ) ^ 1 ∧
    (dagGraph 1).elmasryStep.weight (.y, ⟨1, by decide⟩) (.y, ⟨2, by decide⟩) = 2 ∧
    (dagGraph 1).elmasryStep.weight (.y, ⟨1, by decide⟩) (.y, ⟨2, by decide⟩) ≠
      2 * (3 : ℤ) ^ 1 := by
  have hb := dagGraph_elmasryStep_block0 1 le_rfl
  refine ⟨by simpa using hb.2.2.2.2.1, ?_, by simpa using hb.2.2.2.2.2, ?_⟩
  · rw [hb.2.2.2.2.1]; decide
  · rw [hb.2.2.2.2.2]; decide

/-- **Vertical flip on blocks `1 ≤ i < n`** (`main.tex:754-818`):
for every edge `u → v` with `2 ≤ u.2.val`, the reduced weight `ℓ_η(u, v)` equals the original
weight `ℓ(u', v')` of the vertically flipped edge (swapping `x ↔ y`). -/
theorem dagGraph_elmasryStep_flip (n : ℕ) {u v : DagVertex n}
    (hadj : (dagGraph n).Adj u v) (hu2 : 2 ≤ u.2.val) :
    (dagGraph n).elmasryStep.weight u v =
      (dagGraph n).weight (u.1.flip, u.2) (v.1.flip, v.2) := by
  have hk : v.2.val = u.2.val + 1 := hadj.1
  have hu_lt : u.2.val < 2 * n := by omega
  rw [dagGraph_elmasryStep_weight]
  change dagWeight n u v + dagElmasryPot n u - dagElmasryPot n v =
    dagWeight n (u.1.flip, u.2) (v.1.flip, v.2)
  suffices h : 2 * dagWeight n u v + (2 : ℤ) * dagElmasryPot n u - (2 : ℤ) * dagElmasryPot n v =
      2 * dagWeight n (u.1.flip, u.2) (v.1.flip, v.2) by omega
  rw [two_mul_dagElmasryPot_eq, two_mul_dagElmasryPot_eq]
  have hu0 : u.2.val ≠ 0 := by omega
  have hv0 : v.2.val ≠ 0 := by omega
  simp only [hu0, hv0, ↓reduceIte]
  by_cases hev : u.2.val % 2 = 0
  · have hs : v.1 = u.1 := hadj.2 hev
    have hu1 : ¬ u.2.val % 2 = 1 := by omega
    have hv1 : v.2.val % 2 = 1 := by omega
    have hdiv : v.2.val / 2 = u.2.val / 2 := by omega
    simp only [hu1, hv1, ↓reduceIte, two_mul_dagNegPot_eq, hv0, hdiv, hs]
    dsimp only [dagWeight]
    simp only [hev, ↓reduceIte]
    cases u.1 <;> dsimp only [DagSide.flip] <;> ring
  · have hu1 : u.2.val % 2 = 1 := by omega
    have hv1 : ¬ v.2.val % 2 = 1 := by omega
    have hdiv : v.2.val / 2 = u.2.val / 2 + 1 := by omega
    have hsub : n - u.2.val / 2 - 1 = n - (u.2.val / 2 + 1) := by omega
    have hexp : n - u.2.val / 2 = (n - (u.2.val / 2 + 1)) + 1 := by omega
    simp only [hu1, hv1, ↓reduceIte, two_mul_dagNegPot_eq, hu0, hdiv]
    dsimp only [dagWeight]
    simp only [hev, ↓reduceIte]
    rw [hsub, hexp, pow_succ]
    cases u.1 <;> cases v.1 <;> dsimp only [DagSide.flip] <;> ring

/-- **Self-similar isomorphism after one iteration** (`main.tex:768`):
restricting `(dagGraph (n + 1)).elmasryStep` to `S = {v | 2 ≤ v.2.val}` yields a weighted digraph
isomorphic to `dagGraph n` via `(s, k) ↦ (s.flip, k + 2)`. -/
noncomputable def dagGraph_step_induce_iso (n : ℕ) :
    ((dagGraph (n + 1)).elmasryStep.induce {v : DagVertex (n + 1) | 2 ≤ v.2.val}).Iso
      (dagGraph n) where
  toEquiv :=
    { toFun := fun ⟨⟨s, k⟩, hk⟩ ↦ (s.flip, ⟨k.val - 2, by dsimp at hk; omega⟩)
      invFun := fun ⟨s, k⟩ ↦ ⟨(s.flip, ⟨k.val + 2, by omega⟩), by simp⟩
      left_inv := fun ⟨⟨s, k⟩, hk⟩ ↦ by
        apply Subtype.ext
        ext
        · simp
        · dsimp at hk ⊢; omega
      right_inv := fun ⟨s, k⟩ ↦ by
        ext
        · simp
        · dsimp; omega }
  map_adj_iff' {u v} := by
    rcases u with ⟨⟨su, ku⟩, hku⟩
    rcases v with ⟨⟨sv, kv⟩, hkv⟩
    dsimp only [Set.mem_ofPred_eq] at hku hkv
    simp only [induce_adj, elmasryStep_toDigraph]
    change dagAdj n (su.flip, ⟨ku.val - 2, _⟩) (sv.flip, ⟨kv.val - 2, _⟩) ↔
      dagAdj (n + 1) (su, ku) (sv, kv)
    unfold dagAdj
    dsimp only
    constructor
    · rintro ⟨hk, hside⟩
      refine ⟨by omega, fun hev ↦ ?_⟩
      have h := hside (by omega)
      have := congrArg DagSide.flip h
      simpa using this
    · rintro ⟨hk, hside⟩
      refine ⟨by omega, fun hev ↦ ?_⟩
      rw [hside (by omega)]
  map_weight' {u v} huv := by
    rcases u with ⟨⟨su, ku⟩, hku⟩
    rcases v with ⟨⟨sv, kv⟩, hkv⟩
    dsimp only [Set.mem_ofPred_eq] at hku hkv
    have huv' : (dagGraph (n + 1)).Adj (su, ku) (sv, kv) := (induce_adj _ _ _ _).1 huv
    simp only [induce_weight]
    rw [dagGraph_elmasryStep_flip (n + 1) huv' hku]
    change dagWeight n (su.flip, ⟨ku.val - 2, _⟩) (sv.flip, ⟨kv.val - 2, _⟩) =
      dagWeight (n + 1) (su.flip, ku) (sv.flip, kv)
    dsimp only [dagWeight]
    have hmod : (ku.val - 2) % 2 = ku.val % 2 := by omega
    have hdiv : n - (ku.val - 2) / 2 = n + 1 - ku.val / 2 := by omega
    rw [hmod, hdiv]

/-- **Main Section 3 Theorem: Exact iteration count on `G_n`** (`main.tex:704-768`):
For every `n : ℕ`, Elmasry's algorithm on the weighted DAG `G_n` (`4n + 2` vertices, `6n` edges):
1. has NOT neutralized all edges after any `t < n` iterations (hence takes at least `n`
   iterations), and
2. HAS neutralized all edges after `n` iterations. -/
theorem dagGraph_elmasry_iterations (n : ℕ) :
    (∀ t < n, ¬ ((dagGraph n).elmasryIter t).IsNeutralized) ∧
    ((dagGraph n).elmasryIter n).IsNeutralized := by
  induction n with
  | zero =>
    rw [elmasryIter_zero, isNeutralized_iff]
    refine ⟨fun t ht ↦ by omega, fun u v huv ↦ ?_⟩
    have := huv.1
    omega
  | succ n ih =>
    obtain ⟨ih_lt, ih_eq⟩ := ih
    let S : Set (DagVertex (n + 1)) := {v | 2 ≤ v.2.val}
    have hclosed : ∀ ⦃u v : DagVertex (n + 1)⦄, u ∈ S → (dagGraph (n + 1)).elmasryStep.Adj u v →
        v ∈ S := by
      intro u v hu huv
      have : v.2.val = u.2.val + 1 := huv.1
      dsimp only [S, Set.mem_ofPred_eq] at hu ⊢
      omega
    have hpref : ∀ ⦃u v : DagVertex (n + 1)⦄, u ∉ S → (dagGraph (n + 1)).elmasryStep.Adj u v →
        0 ≤ (dagGraph (n + 1)).elmasryStep.weight u v := by
      intro u v hu huv
      dsimp only [S, Set.mem_ofPred_eq] at hu
      have hb := dagGraph_elmasryStep_block0 (n + 1) (by omega)
      have hk1 : u.2.val = 0 ∨ u.2.val = 1 := by omega
      have hk2 : v.2.val = u.2.val + 1 := huv.1
      rcases u with ⟨su, ku⟩
      rcases v with ⟨sv, kv⟩
      dsimp only at hk1 hk2
      rcases hk1 with hku | hku
      · have hsu : sv = su := huv.2 (show (su, ku).2.val % 2 = 0 by dsimp only; omega)
        subst hsu
        have hku_eq : ku = ⟨0, by omega⟩ := Fin.ext hku
        have hkv_eq : kv = ⟨1, by omega⟩ := Fin.ext (show kv.val = 1 by omega)
        rw [hku_eq, hkv_eq]
        cases sv
        · rw [hb.1]
        · rw [hb.2.1]
      · have hku_eq : ku = ⟨1, by omega⟩ := Fin.ext hku
        have hkv_eq : kv = ⟨2, by omega⟩ := Fin.ext (show kv.val = 2 by omega)
        rw [hku_eq, hkv_eq]
        cases su <;> cases sv
        · rw [hb.2.2.1]
        · rw [hb.2.2.2.1]
        · rw [hb.2.2.2.2.1]; exact le_of_lt (pow3_pos _)
        · rw [hb.2.2.2.2.2]; linarith [pow3_pos (n + 1 - 1)]
    have hG1 : (dagGraph (n + 1)).elmasryStep.NoNegCycle :=
      (dagGraph_noNegCycle (n + 1)).elmasryStep
    have hiso := dagGraph_step_induce_iso n
    have hS_noNeg : ((dagGraph (n + 1)).elmasryStep.induce S).NoNegCycle :=
      hiso.symm.noNegCycle (dagGraph_noNegCycle n)
    constructor
    · intro t ht
      cases t with
      | zero =>
        intro hneut
        rw [elmasryIter_zero, isNeutralized_iff] at hneut
        have hadj : (dagGraph (n + 1)).Adj (.x, ⟨0, by omega⟩) (.x, ⟨1, by omega⟩) :=
          ⟨rfl, fun _ ↦ rfl⟩
        have hnn := hneut hadj
        have hneg : dagWeight (n + 1) (.x, ⟨0, by omega⟩) (.x, ⟨1, by omega⟩) < 0 := by
          dsimp only [dagWeight]
          simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
          linarith [pow3_pos (n + 1)]
        exact not_lt.mpr hnn hneg
      | succ t =>
        intro hneut
        rw [elmasryIter_succ_left] at hneut
        have hdec := induce_elmasryIter_of_nonneg_prefix hG1 hclosed hpref t
        have hS_neut : (((dagGraph (n + 1)).elmasryStep.induce S).elmasryIter t).IsNeutralized := by
          rw [← hdec.2, isNeutralized_iff]
          intro a b hab
          exact isNeutralized_iff.1 hneut ((induce_adj _ S a b).1 hab)
        have hn_neut : ((dagGraph n).elmasryIter t).IsNeutralized :=
          ((hiso.elmasryIter hS_noNeg t).isNeutralized_iff).2 hS_neut
        exact ih_lt t (by omega) hn_neut
    · rw [elmasryIter_succ_left, isNeutralized_iff]
      have hdec := induce_elmasryIter_of_nonneg_prefix hG1 hclosed hpref n
      have hS_neut : (((dagGraph (n + 1)).elmasryStep.induce S).elmasryIter n).IsNeutralized :=
        ((hiso.elmasryIter hS_noNeg n).isNeutralized_iff).1 ih_eq
      rw [← hdec.2, isNeutralized_iff] at hS_neut
      intro u v huv
      have huv1 : (dagGraph (n + 1)).elmasryStep.Adj u v := by
        simpa [elmasryIter_toDigraph] using huv
      by_cases hu : u ∈ S
      · have hv : v ∈ S := hclosed hu huv1
        have hab : (((dagGraph (n + 1)).elmasryStep.elmasryIter n).induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          (induce_adj _ S ⟨u, hu⟩ ⟨v, hv⟩).2 huv
        exact hS_neut hab
      · exact hdec.1 hu huv1

/-- **Summary Corollary (Section 3)**: For every `n ≥ 1`, there exists an acyclic weighted
digraph on `4n + 2` vertices and `6n` edges on which Elmasry's algorithm requires at least `n`
(in fact exactly `n`) iterations to neutralize all negative edges (`main.tex:559-562, 683-768`). -/
theorem dag_linear_lower_bound (n : ℕ) :
    Fintype.card (DagVertex n) = 4 * n + 2 ∧
    (Finset.univ.filter fun e : DagVertex n × DagVertex n ↦ (dagGraph n).Adj e.1 e.2).card =
      6 * n ∧
    (dagGraph n).IsAcyclic ∧
    (∀ t < n, ¬ ((dagGraph n).elmasryIter t).IsNeutralized) ∧
    ((dagGraph n).elmasryIter n).IsNeutralized :=
  ⟨dagGraph_card_vertices n, dagGraph_card_edges n, dagGraph_isAcyclic n,
    (dagGraph_elmasry_iterations n).1, (dagGraph_elmasry_iterations n).2⟩

end Papers.arxiv_2508_04872
