module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10909.CostModel
public import Papers.arxiv_2502_10909.OrderingObjectives
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and Approximate Balanced Directed Cuts via Fast Matrix Multiplication

This module formalizes Propositions 1 (`prop:dkmc`) and 5 (`prop:wdkmc`) of `arXiv:2502.10909`
(Sections 2 and 4):

* **Three-way equipartition & exact doubled-cut identity**: partitioning `V` into three pairwise
  disjoint parts `V₀, V₁, V₂` of size `≤ ⌊(n + 2) / 3⌋`, any subset `L = S₀ ∪ S₁ ∪ S₂` satisfies
  `triEdgeWeight(S₀, S₁) + triEdgeWeight(S₁, S₂) + triEdgeWeight(S₂, S₀) = 2 * cut(L)` in pure `ℕ`
  (correcting the arc-direction typo in `main.tex` L733–735).
* **Proposition 1 (`prop:dkmc`)**: exact unweighted `Directed (k, n - k)-Min Cut` via tripartite
  triangle finding powered by `boolMatMul` (evaluating `CslibFrontier`'s `matMulCircuit N`),
  running in operational time `O*(min(2^(τ n / 3), n^(τ k)))` for every `τ > ω`.
* **Proposition 5 (`prop:wdkmc`)**: completely self-contained `(1 + ε)`-approximation for
  `Weighted Directed (k, n - k)-Min Cut` via dyadic-scale bucketing (Zwick [Zwick02] / Williams
  [Williams04]) powered by `boolMatMul`, running in operational time
  `O(2^(τ n / 3) · log w_max · (1 / ε)^2 · (k^2 + 1))` for every `τ > ω` and `0 < ε ≤ 1`
  under the Section 4 standing assumption `w_max > n` (and with `wordBits (6 n^2 w_max + 1)`
  for unrestricted `w_max`), plus the undirected `MKC` / `WMKC` corollaries via `bidirect`.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `bidirect`. -/
local instance instDecRelBidirectBC {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj := decRelBidirect G

/-! ## Three-Way Equipartition and Tripartite Edge-Weight Decomposition -/

section Tripartition

variable {V : Type*} [Fintype V]

/-- The `r`-th part (`r ∈ Fin 3`) of a 3-way equipartition of `V` induced by an enumeration
`e : V ≃ Fin (Fintype.card V)`. -/
def triPart (e : V ≃ Fin (Fintype.card V)) (r : Fin 3) : Finset V :=
  Finset.univ.filter fun v ↦ (e v).val % 3 = r.val

theorem mem_triPart (e : V ≃ Fin (Fintype.card V)) (r : Fin 3) (v : V) :
    v ∈ triPart e r ↔ (e v).val % 3 = r.val := by
  simp [triPart]

theorem triPart_disjoint (e : V ≃ Fin (Fintype.card V)) {r s : Fin 3} (hrs : r ≠ s) :
    Disjoint (triPart e r) (triPart e s) := by
  rw [Finset.disjoint_left]
  intro v hr hs
  rw [mem_triPart] at hr hs
  exact hrs (Fin.ext (hr.symm.trans hs))

theorem triPart_union_eq_univ [DecidableEq V] (e : V ≃ Fin (Fintype.card V)) :
    triPart e 0 ∪ triPart e 1 ∪ triPart e 2 = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_triPart, Finset.mem_univ, iff_true, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  omega

theorem card_triPart_sum (e : V ≃ Fin (Fintype.card V)) :
    (triPart e 0).card + (triPart e 1).card + (triPart e 2).card = Fintype.card V := by
  classical
  have hd01 : Disjoint (triPart e 0) (triPart e 1) := triPart_disjoint e (by decide)
  have hd012 : Disjoint (triPart e 0 ∪ triPart e 1) (triPart e 2) :=
    Finset.disjoint_union_left.mpr
      ⟨triPart_disjoint e (by decide), triPart_disjoint e (by decide)⟩
  rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012,
    triPart_union_eq_univ, Finset.card_univ]

theorem card_triPart_le (e : V ≃ Fin (Fintype.card V)) (r : Fin 3) :
    (triPart e r).card ≤ (Fintype.card V + 2) / 3 := by
  have hle : (triPart e r).card ≤ (Finset.range ((Fintype.card V + 2) / 3)).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ (e v).val / 3)
      (fun v hv ↦ ?_) (fun a ha b hb h ↦ ?_)
    · simp only [Finset.mem_coe, mem_triPart] at hv
      have hlt := (e v).isLt
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · simp only [Finset.mem_coe, mem_triPart] at ha hb
      dsimp only at h
      apply e.injective
      ext
      omega
  simpa using hle

private theorem nat_choose_le_two_pow (m j : ℕ) : Nat.choose m j ≤ 2 ^ m := by
  by_cases hj : j ≤ m
  · calc Nat.choose m j
        ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private theorem nat_choose_le_pow (m j : ℕ) : Nat.choose m j ≤ m ^ j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ m _ =>
    cases j with
    | zero => simp
    | succ j =>
      have hdesc : Nat.choose (m + 1) (j + 1) * Nat.factorial (j + 1) =
          Nat.descFactorial (m + 1) (j + 1) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hle : Nat.descFactorial (m + 1) (j + 1) ≤ (m + 1) ^ (j + 1) :=
        Nat.descFactorial_le_pow (m + 1) (j + 1)
      have hpos : 1 ≤ Nat.factorial (j + 1) := Nat.factorial_pos (j + 1)
      have hmul : Nat.choose (m + 1) (j + 1) ≤
          Nat.choose (m + 1) (j + 1) * Nat.factorial (j + 1) :=
        Nat.le_mul_of_pos_right _ hpos
      exact hmul.trans (hdesc ▸ hle)

theorem card_powersetCard_triPart_le (e : V ≃ Fin (Fintype.card V)) (r : Fin 3)
    {kr k : ℕ} (hkr : kr ≤ k) :
    ((triPart e r).powersetCard kr).card ≤
      min (2 ^ ((Fintype.card V + 2) / 3)) ((max 1 (Fintype.card V)) ^ k) := by
  rw [Finset.card_powersetCard]
  refine le_min ?_ ?_
  · exact (nat_choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (card_triPart_le e r))
  · have hm : (triPart e r).card ≤ max 1 (Fintype.card V) :=
      (Finset.card_le_univ _).trans (le_max_right _ _)
    calc Nat.choose (triPart e r).card kr
        ≤ (triPart e r).card ^ kr := nat_choose_le_pow _ _
      _ ≤ (max 1 (Fintype.card V)) ^ kr := Nat.pow_le_pow_left hm kr
      _ ≤ (max 1 (Fintype.card V)) ^ k := Nat.pow_le_pow_right (le_max_left 1 _) hkr

/-- Internal directed cut weight within a single part `P`: sum of weights of arcs `(u, v)` with
`u ∈ P \ S` and `v ∈ S`. -/
def partInternalCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (P S : Finset V) : ℕ :=
  ∑ e ∈ Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ P \ S ∧ e.2 ∈ S, w e.1 e.2

/-- Cross directed cut weight between two disjoint parts `P₁, P₂`: sum of weights of arcs
going from `P₁ \ S₁` to `S₂` or from `P₂ \ S₂` to `S₁`. -/
def partCrossCut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (P₁ S₁ P₂ S₂ : Finset V) : ℕ :=
  ∑ e ∈ Finset.univ.filter fun e : V × V ↦
    G.Adj e.1 e.2 ∧ ((e.1 ∈ P₁ \ S₁ ∧ e.2 ∈ S₂) ∨ (e.1 ∈ P₂ \ S₂ ∧ e.2 ∈ S₁)), w e.1 e.2

/-- Doubled tripartite edge weight between subsets `S₁ ⊆ P₁` and `S₂ ⊆ P₂`.
Multiplying by `2` avoids half-integers while remaining an exact natural number. -/
def triEdgeWeight [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (P₁ P₂ S₁ S₂ : Finset V) : ℕ :=
  partInternalCut G w P₁ S₁ + partInternalCut G w P₂ S₂ + 2 * partCrossCut G w P₁ S₁ P₂ S₂

/-- Universal upper bound on `triEdgeWeight`: for any subsets `S₁ ⊆ P₁` and `S₂ ⊆ P₂` of disjoint
parts `P₁, P₂`, `triEdgeWeight G w P₁ P₂ S₁ S₂ ≤ 2 * (Fintype.card V)^2 * maxArcWeight G w`. -/
theorem triEdgeWeight_le [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {P₁ P₂ S₁ S₂ : Finset V} (hdisj : Disjoint P₁ P₂) (h1 : S₁ ⊆ P₁) (h2 : S₂ ⊆ P₂) :
    triEdgeWeight G w P₁ P₂ S₁ S₂ ≤ 2 * (Fintype.card V * Fintype.card V) * maxArcWeight G w := by
  have hI : ∀ P S : Finset V, S ⊆ P →
      partInternalCut G w P S ≤ P.card * P.card * maxArcWeight G w := by
    intro P S hSP
    unfold partInternalCut
    have hsub : (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ P \ S ∧ e.2 ∈ S) ⊆
        P.product P := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he
      exact Finset.mem_product.mpr ⟨he.2.1.1, hSP he.2.2⟩
    calc ∑ e ∈ Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ P \ S ∧ e.2 ∈ S, w e.1 e.2
        ≤ ∑ _e ∈ Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ P \ S ∧ e.2 ∈ S,
            maxArcWeight G w :=
          Finset.sum_le_sum fun e he ↦ le_maxArcWeight G w (Finset.mem_filter.mp he).2.1
      _ = (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ P \ S ∧ e.2 ∈ S).card *
            maxArcWeight G w := by simp
      _ ≤ (P.product P).card * maxArcWeight G w :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = P.card * P.card * maxArcWeight G w := by simp [Finset.card_product]
  have hC : partCrossCut G w P₁ S₁ P₂ S₂ ≤ 2 * (P₁.card * P₂.card) * maxArcWeight G w := by
    unfold partCrossCut
    have hsub : (Finset.univ.filter fun e : V × V ↦
        G.Adj e.1 e.2 ∧ ((e.1 ∈ P₁ \ S₁ ∧ e.2 ∈ S₂) ∨ (e.1 ∈ P₂ \ S₂ ∧ e.2 ∈ S₁))) ⊆
        P₁.product P₂ ∪ P₂.product P₁ := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he
      rcases he.2 with ⟨⟨h1a, _⟩, h2a⟩ | ⟨⟨h2a, _⟩, h1a⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1a, h2 h2a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h2a, h1 h1a⟩)
    calc ∑ e ∈ Finset.univ.filter fun e : V × V ↦
          G.Adj e.1 e.2 ∧ ((e.1 ∈ P₁ \ S₁ ∧ e.2 ∈ S₂) ∨ (e.1 ∈ P₂ \ S₂ ∧ e.2 ∈ S₁)), w e.1 e.2
        ≤ ∑ _e ∈ Finset.univ.filter fun e : V × V ↦
          G.Adj e.1 e.2 ∧ ((e.1 ∈ P₁ \ S₁ ∧ e.2 ∈ S₂) ∨ (e.1 ∈ P₂ \ S₂ ∧ e.2 ∈ S₁)),
            maxArcWeight G w :=
          Finset.sum_le_sum fun e he ↦ le_maxArcWeight G w (Finset.mem_filter.mp he).2.1
      _ = _ * maxArcWeight G w := by simp
      _ ≤ (P₁.product P₂ ∪ P₂.product P₁).card * maxArcWeight G w :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (P₁.card * P₂.card + P₂.card * P₁.card) * maxArcWeight G w := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_union_le _ _).trans (by simp [Finset.card_product])
      _ = 2 * (P₁.card * P₂.card) * maxArcWeight G w := by ring
  have hsumP : P₁.card + P₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hquad : P₁.card * P₁.card + P₂.card * P₂.card + 2 * (2 * (P₁.card * P₂.card)) ≤
      2 * (Fintype.card V * Fintype.card V) := by
    nlinarith
  unfold triEdgeWeight
  have h1' := hI P₁ S₁ h1
  have h2' := hI P₂ S₂ h2
  nlinarith

/-- Exact doubled-cut identity for any 3-way partition `V₀, V₁, V₂` and subsets `S_r ⊆ V_r`:
`triEdgeWeight(0, 1) + triEdgeWeight(1, 2) + triEdgeWeight(2, 0) = 2 * cut(S₀ ∪ S₁ ∪ S₂)`. -/
theorem triEdgeWeight_sum_eq_two_mul_cut [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (e : V ≃ Fin (Fintype.card V)) {S₀ S₁ S₂ : Finset V}
    (h0 : S₀ ⊆ triPart e 0) (h1 : S₁ ⊆ triPart e 1) (h2 : S₂ ⊆ triPart e 2) :
    triEdgeWeight G w (triPart e 0) (triPart e 1) S₀ S₁ +
    triEdgeWeight G w (triPart e 1) (triPart e 2) S₁ S₂ +
    triEdgeWeight G w (triPart e 2) (triPart e 0) S₂ S₀ =
      2 * weightedDirectedCut G w (S₀ ∪ S₁ ∪ S₂) := by
  let V₀ := triPart e 0
  let V₁ := triPart e 1
  let V₂ := triPart e 2
  let L := S₀ ∪ S₁ ∪ S₂
  have hd01 : Disjoint V₀ V₁ := triPart_disjoint e (by decide)
  have hd12 : Disjoint V₁ V₂ := triPart_disjoint e (by decide)
  have hd20 : Disjoint V₂ V₀ := triPart_disjoint e (by decide)
  have hmem_sdiff : ∀ (u : V), u ∉ L ↔ u ∈ V₀ \ S₀ ∨ u ∈ V₁ \ S₁ ∨ u ∈ V₂ \ S₂ := by
    intro u
    have huniv : u ∈ V₀ ∪ V₁ ∪ V₂ := by rw [triPart_union_eq_univ]; exact Finset.mem_univ u
    simp only [L, Finset.mem_union, Finset.mem_sdiff] at huniv ⊢
    constructor
    · intro hu
      rcases huniv with (h | h) | h
      · exact Or.inl ⟨h, fun hs ↦ hu (Or.inl (Or.inl hs))⟩
      · exact Or.inr (Or.inl ⟨h, fun hs ↦ hu (Or.inl (Or.inr hs))⟩)
      · exact Or.inr (Or.inr ⟨h, fun hs ↦ hu (Or.inr hs)⟩)
    · rintro (⟨h, hn⟩ | ⟨h, hn⟩ | ⟨h, hn⟩)
      · rintro ((hs | hs) | hs)
        · exact hn hs
        · exact Finset.disjoint_left.mp hd01 h (h1 hs)
        · exact Finset.disjoint_right.mp hd20 h (h2 hs)
      · rintro ((hs | hs) | hs)
        · exact Finset.disjoint_right.mp hd01 h (h0 hs)
        · exact hn hs
        · exact Finset.disjoint_left.mp hd12 h (h2 hs)
      · rintro ((hs | hs) | hs)
        · exact Finset.disjoint_left.mp hd20 h (h0 hs)
        · exact Finset.disjoint_right.mp hd12 h (h1 hs)
        · exact hn hs
  -- Partition `directedCutArcs G L` into 6 pairwise disjoint sets: 3 internal + 3 cross.
  let F0 := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ V₀ \ S₀ ∧ p.2 ∈ S₀
  let F1 := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ V₁ \ S₁ ∧ p.2 ∈ S₁
  let F2 := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ V₂ \ S₂ ∧ p.2 ∈ S₂
  let C01 := Finset.univ.filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ ((p.1 ∈ V₀ \ S₀ ∧ p.2 ∈ S₁) ∨ (p.1 ∈ V₁ \ S₁ ∧ p.2 ∈ S₀))
  let C12 := Finset.univ.filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ ((p.1 ∈ V₁ \ S₁ ∧ p.2 ∈ S₂) ∨ (p.1 ∈ V₂ \ S₂ ∧ p.2 ∈ S₁))
  let C20 := Finset.univ.filter fun p : V × V ↦
    G.Adj p.1 p.2 ∧ ((p.1 ∈ V₂ \ S₂ ∧ p.2 ∈ S₀) ∨ (p.1 ∈ V₀ \ S₀ ∧ p.2 ∈ S₂))
  have hcut_eq : weightedDirectedCut G w L =
      (∑ p ∈ F0, w p.1 p.2) + (∑ p ∈ F1, w p.1 p.2) + (∑ p ∈ F2, w p.1 p.2) +
      (∑ p ∈ C01, w p.1 p.2) + (∑ p ∈ C12, w p.1 p.2) + (∑ p ∈ C20, w p.1 p.2) := by
    rw [weightedDirectedCut_eq_sum]
    have hdisj_all : ∀ {A B : Finset (V × V)},
        (∀ p, p ∈ A → p ∈ B → False) → Disjoint A B := fun h ↦ Finset.disjoint_left.mpr h
    have hnot : ∀ (p : V × V) (r s : Fin 3),
        r ≠ s → p.1 ∈ triPart e r → p.1 ∈ triPart e s → False :=
      fun _ _ _ hrs h1' h2' ↦ Finset.disjoint_left.mp (triPart_disjoint e hrs) h1' h2'
    have hnot2 : ∀ (p : V × V) (r s : Fin 3),
        r ≠ s → p.2 ∈ triPart e r → p.2 ∈ triPart e s → False :=
      fun _ _ _ hrs h1' h2' ↦ Finset.disjoint_left.mp (triPart_disjoint e hrs) h1' h2'
    have hd_F0_F1 : Disjoint F0 F1 := hdisj_all fun p ha hb ↦ by
      simp only [F0, F1, Finset.mem_filter, Finset.mem_sdiff] at ha hb
      exact hnot p 0 1 (by decide) ha.2.2.1.1 hb.2.2.1.1
    have hd_01_F2 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_union_left.mpr
      ⟨hdisj_all fun p ha hb ↦ by
        simp only [F0, F2, Finset.mem_filter, Finset.mem_sdiff] at ha hb
        exact hnot p 0 2 (by decide) ha.2.2.1.1 hb.2.2.1.1,
       hdisj_all fun p ha hb ↦ by
        simp only [F1, F2, Finset.mem_filter, Finset.mem_sdiff] at ha hb
        exact hnot p 1 2 (by decide) ha.2.2.1.1 hb.2.2.1.1⟩
    have hd_F_C01 : Disjoint (F0 ∪ F1 ∪ F2) C01 := hdisj_all fun p ha hb ↦ by
      simp only [F0, F1, F2, C01, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at ha hb
      rcases ha with ((⟨_, _, ⟨ha1, _⟩, ha2⟩ | ⟨_, _, ⟨ha1, _⟩, ha2⟩) | ⟨_, _, ⟨ha1, _⟩, ha2⟩) <;>
      rcases hb.2.2 with ⟨⟨hb1, _⟩, hb2⟩ | ⟨⟨hb1, _⟩, hb2⟩
      · exact hnot2 p 0 1 (by decide) (h0 ha2) (h1 hb2)
      · exact hnot p 0 1 (by decide) ha1 hb1
      · exact hnot p 1 0 (by decide) ha1 hb1
      · exact hnot2 p 1 0 (by decide) (h1 ha2) (h0 hb2)
      · exact hnot p 2 0 (by decide) ha1 hb1
      · exact hnot p 2 1 (by decide) ha1 hb1
    have hd_FC01_C12 : Disjoint (F0 ∪ F1 ∪ F2 ∪ C01) C12 := hdisj_all fun p ha hb ↦ by
      simp only [F0, F1, F2, C01, C12, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        at ha hb
      rcases ha with (((⟨_, _, ⟨ha1, _⟩, ha2⟩ | ⟨_, _, ⟨ha1, _⟩, ha2⟩) | ⟨_, _, ⟨ha1, _⟩, ha2⟩) |
        ⟨_, _, ⟨⟨ha1, _⟩, ha2⟩ | ⟨⟨ha1, _⟩, ha2⟩⟩) <;>
      rcases hb.2.2 with ⟨⟨hb1, _⟩, hb2⟩ | ⟨⟨hb1, _⟩, hb2⟩
      · exact hnot p 0 1 (by decide) ha1 hb1
      · exact hnot p 0 2 (by decide) ha1 hb1
      · exact hnot2 p 1 2 (by decide) (h1 ha2) (h2 hb2)
      · exact hnot p 1 2 (by decide) ha1 hb1
      · exact hnot p 2 1 (by decide) ha1 hb1
      · exact hnot2 p 2 1 (by decide) (h2 ha2) (h1 hb2)
      · exact hnot p 0 1 (by decide) ha1 hb1
      · exact hnot p 0 2 (by decide) ha1 hb1
      · exact hnot2 p 0 2 (by decide) (h0 ha2) (h2 hb2)
      · exact hnot p 1 2 (by decide) ha1 hb1
    have hd_all_C20 : Disjoint (F0 ∪ F1 ∪ F2 ∪ C01 ∪ C12) C20 := hdisj_all fun p ha hb ↦ by
      simp only [F0, F1, F2, C01, C12, C20, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        at ha hb
      rcases ha with ((((⟨_, _, ⟨ha1, _⟩, ha2⟩ | ⟨_, _, ⟨ha1, _⟩, ha2⟩) | ⟨_, _, ⟨ha1, _⟩, ha2⟩) |
        ⟨_, _, ⟨⟨ha1, _⟩, ha2⟩ | ⟨⟨ha1, _⟩, ha2⟩⟩) |
        ⟨_, _, ⟨⟨ha1, _⟩, ha2⟩ | ⟨⟨ha1, _⟩, ha2⟩⟩) <;>
      rcases hb.2.2 with ⟨⟨hb1, _⟩, hb2⟩ | ⟨⟨hb1, _⟩, hb2⟩
      · exact hnot p 0 2 (by decide) ha1 hb1
      · exact hnot2 p 0 2 (by decide) (h0 ha2) (h2 hb2)
      · exact hnot p 1 2 (by decide) ha1 hb1
      · exact hnot p 1 0 (by decide) ha1 hb1
      · exact hnot2 p 2 0 (by decide) (h2 ha2) (h0 hb2)
      · exact hnot p 2 0 (by decide) ha1 hb1
      · exact hnot p 0 2 (by decide) ha1 hb1
      · exact hnot2 p 1 2 (by decide) (h1 ha2) (h2 hb2)
      · exact hnot p 1 2 (by decide) ha1 hb1
      · exact hnot p 1 0 (by decide) ha1 hb1
      · exact hnot p 1 2 (by decide) ha1 hb1
      · exact hnot p 1 0 (by decide) ha1 hb1
      · exact hnot2 p 1 0 (by decide) (h1 ha2) (h0 hb2)
      · exact hnot p 2 0 (by decide) ha1 hb1
    have hunion : directedCutArcs G L = F0 ∪ F1 ∪ F2 ∪ C01 ∪ C12 ∪ C20 := by
      ext ⟨u, v⟩
      rw [mem_directedCutArcs, hmem_sdiff u]
      simp only [L, F0, F1, F2, C01, C12, C20, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, (hu0 | hu1 | hu2), ((hv0 | hv1) | hv2)⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hadj, hu0, hv0⟩))))
        · exact Or.inl (Or.inl (Or.inr ⟨hadj, Or.inl ⟨hu0, hv1⟩⟩))
        · exact Or.inr ⟨hadj, Or.inr ⟨hu0, hv2⟩⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hadj, Or.inr ⟨hu1, hv0⟩⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hadj, hu1, hv1⟩))))
        · exact Or.inl (Or.inr ⟨hadj, Or.inl ⟨hu1, hv2⟩⟩)
        · exact Or.inr ⟨hadj, Or.inl ⟨hu2, hv0⟩⟩
        · exact Or.inl (Or.inr ⟨hadj, Or.inr ⟨hu2, hv1⟩⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hadj, hu2, hv2⟩)))
      · rintro (((((⟨hadj, hu0, hv0⟩ | ⟨hadj, hu1, hv1⟩) | ⟨hadj, hu2, hv2⟩) |
          ⟨hadj, ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩⟩) | ⟨hadj, ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩) |
          ⟨hadj, ⟨hu2, hv0⟩ | ⟨hu0, hv2⟩⟩)
        · exact ⟨hadj, Or.inl hu0, Or.inl (Or.inl hv0)⟩
        · exact ⟨hadj, Or.inr (Or.inl hu1), Or.inl (Or.inr hv1)⟩
        · exact ⟨hadj, Or.inr (Or.inr hu2), Or.inr hv2⟩
        · exact ⟨hadj, Or.inl hu0, Or.inl (Or.inr hv1)⟩
        · exact ⟨hadj, Or.inr (Or.inl hu1), Or.inl (Or.inl hv0)⟩
        · exact ⟨hadj, Or.inr (Or.inl hu1), Or.inr hv2⟩
        · exact ⟨hadj, Or.inr (Or.inr hu2), Or.inl (Or.inr hv1)⟩
        · exact ⟨hadj, Or.inr (Or.inr hu2), Or.inl (Or.inl hv0)⟩
        · exact ⟨hadj, Or.inl hu0, Or.inr hv2⟩
    rw [hunion, Finset.sum_union hd_all_C20, Finset.sum_union hd_FC01_C12,
      Finset.sum_union hd_F_C01, Finset.sum_union hd_01_F2, Finset.sum_union hd_F0_F1]
  rw [hcut_eq]
  change (∑ p ∈ F0, w p.1 p.2) + (∑ p ∈ F1, w p.1 p.2) + 2 * (∑ p ∈ C01, w p.1 p.2) +
    ((∑ p ∈ F1, w p.1 p.2) + (∑ p ∈ F2, w p.1 p.2) + 2 * (∑ p ∈ C12, w p.1 p.2)) +
    ((∑ p ∈ F2, w p.1 p.2) + (∑ p ∈ F0, w p.1 p.2) + 2 * (∑ p ∈ C20, w p.1 p.2)) = _
  ring

end Tripartition

/-! ## Tripartite Min-Weight Triangle via `boolMatMul` (Exact & Dyadic `(1 + ε)`-Approx) -/

section TripartiteTriangle

/-- Exact bounded-weight tripartite minimum-weight triangle using `boolMatMul`.
Given `N ≥ 1`, nonempty validity masks `v0, v1, v2 : Fin N → Bool`, and natural-number edge
weights `W01, W12, W20` bounded by `M`, loops over `(a, b) ∈ {0, ..., M}^2`, computes
`boolMatMul` for each pair, finds the minimum `a + b + W20 l i`, and recovers witness `j`. -/
noncomputable def exactMinTripartiteTriangle {N : ℕ}
    (v0 v1 v2 : Fin N → Bool)
    (W01 W12 W20 : Fin N → Fin N → ℕ) (M : ℕ)
    (h0 : ∃ i, v0 i = true) (h1 : ∃ j, v1 j = true) (h2 : ∃ l, v2 l = true)
    (hW01 : ∀ i j, W01 i j ≤ M) (hW12 : ∀ j l, W12 j l ≤ M) :
    { t : Fin N × Fin N × Fin N //
      v0 t.1 = true ∧ v1 t.2.1 = true ∧ v2 t.2.2 = true ∧
      ∀ i' j' l', v0 i' = true → v1 j' = true → v2 l' = true →
        W01 t.1 t.2.1 + W12 t.2.1 t.2.2 + W20 t.2.2 t.1 ≤
          W01 i' j' + W12 j' l' + W20 l' i' } := by
  let A (a : ℕ) : Matrix (Fin N) (Fin N) Bool :=
    Matrix.of fun i j ↦ v0 i && v1 j && decide (W01 i j = a)
  let B (b : ℕ) : Matrix (Fin N) (Fin N) Bool :=
    Matrix.of fun j l ↦ v1 j && v2 l && decide (W12 j l = b)
  let dom : Finset ((ℕ × ℕ) × (Fin N × Fin N)) :=
    (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))) ×ˢ
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ)).filter fun q ↦
      boolMatMul (A q.1.1) (B q.1.2) q.2.1 q.2.2 = true
  have hmem_of_valid : ∀ i j l, v0 i = true → v1 j = true → v2 l = true →
      ((W01 i j, W12 j l), (i, l)) ∈ dom := by
    intro i j l hi hj hl
    simp only [dom, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    refine ⟨⟨Nat.lt_succ_of_le (hW01 i j), Nat.lt_succ_of_le (hW12 j l)⟩, ?_⟩
    rw [boolMatMul_eq_true_iff]
    exact ⟨j, by simp [A, hi, hj], by simp [B, hj, hl]⟩
  have hne : dom.Nonempty := by
    obtain ⟨i0, hi0⟩ := h0; obtain ⟨j0, hj0⟩ := h1; obtain ⟨l0, hl0⟩ := h2
    exact ⟨_, hmem_of_valid i0 j0 l0 hi0 hj0 hl0⟩
  let obj : ((ℕ × ℕ) × (Fin N × Fin N)) → ℕ := fun q ↦ q.1.1 + q.1.2 + W20 q.2.2 q.2.1
  let hmin := Finset.exists_min_image dom obj hne
  let qstar := hmin.choose
  have hqmem : qstar ∈ dom := hmin.choose_spec.1
  have hprod : boolMatMul (A qstar.1.1) (B qstar.1.2) qstar.2.1 qstar.2.2 = true :=
    (Finset.mem_filter.mp hqmem).2
  have hexj : ∃ j : Fin N, A qstar.1.1 qstar.2.1 j = true ∧ B qstar.1.2 j qstar.2.2 = true :=
    (boolMatMul_eq_true_iff _ _ _ _).mp hprod
  let jstar := hexj.choose
  have hjA : v0 qstar.2.1 = true ∧ v1 jstar = true ∧ W01 qstar.2.1 jstar = qstar.1.1 := by
    simpa [A, jstar, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hexj.choose_spec.1
  have hjB : v1 jstar = true ∧ v2 qstar.2.2 = true ∧ W12 jstar qstar.2.2 = qstar.1.2 := by
    simpa [B, jstar, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hexj.choose_spec.2
  refine ⟨(qstar.2.1, jstar, qstar.2.2), hjA.1, hjA.2.1, hjB.2.1, ?_⟩
  intro i' j' l' hi' hj' hl'
  have hle := hmin.choose_spec.2 ((W01 i' j', W12 j' l'), (i', l'))
    (hmem_of_valid i' j' l' hi' hj' hl')
  dsimp only [obj] at hle
  rw [hjA.2.2, hjB.2.2]
  exact hle

/-- Operational step cost of `exactMinTripartiteTriangle`: `(M + 1)^2` calls to `boolMatMul`
(each charging `matMulStepCost N`) plus the final `O(N)` witness-recovery scan. -/
noncomputable def exactTriSteps (N M : ℕ) : ℕ :=
  (M + 1) * (M + 1) * matMulStepCost N + N + 1

/-- Dyadic-bucketing `(1 + ε)`-approximate tripartite minimum-weight triangle (self-contained
formalization of Zwick [Zwick02] / Williams [Williams04]) using `boolMatMul`.
For precision `B ≥ 1`, loops over dyadic scales `2^s ≤ max 1 (3 U)` and bucket pairs
`(a, b) ∈ {0, ..., 2 B}^2`, runs `boolMatMul` on each bucket pair, selects the pair minimizing
the bucketed upper bound `(a + b + W20 l i / 2^s) * 2^s + 3 * (2^s - 1)`, and recovers `j`.
Proves the division-free integer guarantee `B * T ≤ (B + 3) * OPT`. -/
noncomputable def approxMinTripartiteTriangle {N : ℕ}
    (v0 v1 v2 : Fin N → Bool)
    (W01 W12 W20 : Fin N → Fin N → ℕ) (U B : ℕ) (hB : 1 ≤ B)
    (h0 : ∃ i, v0 i = true) (h1 : ∃ j, v1 j = true) (h2 : ∃ l, v2 l = true)
    (hW01 : ∀ i j, W01 i j ≤ U) (hW12 : ∀ j l, W12 j l ≤ U) (hW20 : ∀ l i, W20 l i ≤ U) :
    { t : Fin N × Fin N × Fin N //
      v0 t.1 = true ∧ v1 t.2.1 = true ∧ v2 t.2.2 = true ∧
      ∀ i' j' l', v0 i' = true → v1 j' = true → v2 l' = true →
        B * (W01 t.1 t.2.1 + W12 t.2.1 t.2.2 + W20 t.2.2 t.1) ≤
          (B + 3) * (W01 i' j' + W12 j' l' + W20 l' i') } := by
  let Smax := Nat.log 2 (max 1 (3 * U)) + 1
  let A (s a : ℕ) : Matrix (Fin N) (Fin N) Bool :=
    Matrix.of fun i j ↦ v0 i && v1 j && decide (W01 i j / 2 ^ s = a)
  let Bm (s b : ℕ) : Matrix (Fin N) (Fin N) Bool :=
    Matrix.of fun j l ↦ v1 j && v2 l && decide (W12 j l / 2 ^ s = b)
  let dom : Finset ((ℕ × (ℕ × ℕ)) × (Fin N × Fin N)) :=
    (((Finset.range Smax) ×ˢ
        ((Finset.range (2 * B + 1)) ×ˢ (Finset.range (2 * B + 1)))) ×ˢ
      ((Finset.univ : Finset (Fin N)) ×ˢ Finset.univ)).filter fun q ↦
      boolMatMul (A q.1.1 q.1.2.1) (Bm q.1.1 q.1.2.2) q.2.1 q.2.2 = true
  have hmem_at : ∀ (s : ℕ) (i j l : Fin N),
      s < Smax → v0 i = true → v1 j = true → v2 l = true →
      W01 i j / 2 ^ s ≤ 2 * B → W12 j l / 2 ^ s ≤ 2 * B →
      ((s, (W01 i j / 2 ^ s, W12 j l / 2 ^ s)), (i, l)) ∈ dom := by
    intro s i j l hs hi hj hl ha hb
    simp only [dom, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    refine ⟨⟨hs, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb⟩, ?_⟩
    rw [boolMatMul_eq_true_iff]
    exact ⟨j, by simp [A, hi, hj], by simp [Bm, hj, hl]⟩
  have hscale_hit : ∀ i j l, v0 i = true → v1 j = true → v2 l = true →
      ∃ s < Smax, W01 i j / 2 ^ s ≤ 2 * B ∧ W12 j l / 2 ^ s ≤ 2 * B ∧
        B * (3 * (2 ^ s - 1)) ≤ 3 * (W01 i j + W12 j l + W20 l i) := by
    intro i j l _ _ _
    set T := W01 i j + W12 j l + W20 l i
    by_cases hT : T ≤ 2 * B
    · refine ⟨0, Nat.succ_pos _, ?_, ?_, ?_⟩
      · simp only [pow_zero, Nat.div_one]; omega
      · simp only [pow_zero, Nat.div_one]; omega
      · simp
    · have hTB_pos : 2 ≤ T / B := by
        have : 2 * B < T := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      let s := Nat.log 2 (T / B)
      have hTU : T ≤ 3 * U := by
        have := hW01 i j; have := hW12 j l; have := hW20 l i; omega
      have hs_lt : s < Smax := by
        dsimp only [s, Smax]
        have h1 : T / B ≤ max 1 (3 * U) :=
          (Nat.div_le_self T B).trans (hTU.trans (le_max_right _ _))
        exact Nat.lt_succ_of_le (Nat.log_mono_right h1)
      have hpow_le : 2 ^ s ≤ T / B := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : T / B < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) (T / B)
      have hBpow : B * 2 ^ s ≤ T := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hpow_le
        linarith
      have hTlt : T < 2 * B * 2 ^ s := by
        have h1 : T / B ≤ 2 * 2 ^ s - 1 := by
          have : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
          omega
        have hdiv := Nat.div_add_mod T B
        have hmod := Nat.mod_lt T (show 0 < B by omega)
        have h2 : B * (T / B) ≤ B * (2 * 2 ^ s - 1) := Nat.mul_le_mul_left B h1
        have hpow_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
        have h3 : B * (2 * 2 ^ s - 1) + B = 2 * B * 2 ^ s := by
          zify [show 1 ≤ 2 * 2 ^ s by omega]; ring
        omega
      have hdiv_le : ∀ x : ℕ, x ≤ T → x / 2 ^ s ≤ 2 * B := by
        intro x hx
        have hpow_pos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
        have hlt : x < (2 * B + 1) * 2 ^ s := by nlinarith
        have := (Nat.div_lt_iff_lt_mul hpow_pos).mpr hlt
        omega
      refine ⟨s, hs_lt, hdiv_le _ (by omega), hdiv_le _ (by omega), ?_⟩
      have hsub_le : 2 ^ s - 1 ≤ 2 ^ s := Nat.sub_le _ 1
      calc B * (3 * (2 ^ s - 1))
          ≤ B * (3 * 2 ^ s) := Nat.mul_le_mul_left B (Nat.mul_le_mul_left 3 hsub_le)
        _ = 3 * (B * 2 ^ s) := by ring
        _ ≤ 3 * T := Nat.mul_le_mul_left 3 hBpow
  have hne : dom.Nonempty := by
    obtain ⟨i0, hi0⟩ := h0; obtain ⟨j0, hj0⟩ := h1; obtain ⟨l0, hl0⟩ := h2
    obtain ⟨s0, hs0, ha0, hb0, -⟩ := hscale_hit i0 j0 l0 hi0 hj0 hl0
    exact ⟨_, hmem_at s0 i0 j0 l0 hs0 hi0 hj0 hl0 ha0 hb0⟩
  let ub : ((ℕ × (ℕ × ℕ)) × (Fin N × Fin N)) → ℕ := fun q ↦
    (q.1.2.1 + q.1.2.2 + W20 q.2.2 q.2.1 / 2 ^ q.1.1) * 2 ^ q.1.1 + 3 * (2 ^ q.1.1 - 1)
  let hmin := Finset.exists_min_image dom ub hne
  let qstar := hmin.choose
  have hqmem : qstar ∈ dom := hmin.choose_spec.1
  have hprod : boolMatMul (A qstar.1.1 qstar.1.2.1) (Bm qstar.1.1 qstar.1.2.2)
      qstar.2.1 qstar.2.2 = true := (Finset.mem_filter.mp hqmem).2
  have hexj : ∃ j : Fin N,
      A qstar.1.1 qstar.1.2.1 qstar.2.1 j = true ∧
      Bm qstar.1.1 qstar.1.2.2 j qstar.2.2 = true :=
    (boolMatMul_eq_true_iff _ _ _ _).mp hprod
  let jstar := hexj.choose
  have hjA : v0 qstar.2.1 = true ∧ v1 jstar = true ∧
      W01 qstar.2.1 jstar / 2 ^ qstar.1.1 = qstar.1.2.1 := by
    simpa [A, jstar, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hexj.choose_spec.1
  have hjB : v1 jstar = true ∧ v2 qstar.2.2 = true ∧
      W12 jstar qstar.2.2 / 2 ^ qstar.1.1 = qstar.1.2.2 := by
    simpa [Bm, jstar, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hexj.choose_spec.2
  have hactual_le_ub :
      W01 qstar.2.1 jstar + W12 jstar qstar.2.2 + W20 qstar.2.2 qstar.2.1 ≤ ub qstar := by
    set Δ := 2 ^ qstar.1.1
    have hΔ : 0 < Δ := Nat.pos_of_ne_zero (by positivity)
    have hle_rem : ∀ x : ℕ, x ≤ (x / Δ) * Δ + (Δ - 1) := by
      intro x
      have h1 := Nat.div_add_mod x Δ
      have h2 := Nat.mod_lt x hΔ
      rw [mul_comm] at h1
      omega
    have h1 := hle_rem (W01 qstar.2.1 jstar)
    have h2 := hle_rem (W12 jstar qstar.2.2)
    have h3 := hle_rem (W20 qstar.2.2 qstar.2.1)
    rw [hjA.2.2] at h1
    rw [hjB.2.2] at h2
    dsimp only [ub]
    change _ ≤ (qstar.1.2.1 + qstar.1.2.2 + W20 qstar.2.2 qstar.2.1 / Δ) * Δ + 3 * (Δ - 1)
    linarith
  refine ⟨(qstar.2.1, jstar, qstar.2.2), hjA.1, hjA.2.1, hjB.2.1, ?_⟩
  intro i' j' l' hi' hj' hl'
  obtain ⟨s, hs, ha, hb, hrem⟩ := hscale_hit i' j' l' hi' hj' hl'
  have hub_le := hmin.choose_spec.2 ((s, (W01 i' j' / 2 ^ s, W12 j' l' / 2 ^ s)), (i', l'))
    (hmem_at s i' j' l' hs hi' hj' hl' ha hb)
  have hub_upper :
      ub ((s, (W01 i' j' / 2 ^ s, W12 j' l' / 2 ^ s)), (i', l')) ≤
        W01 i' j' + W12 j' l' + W20 l' i' + 3 * (2 ^ s - 1) := by
    dsimp only [ub]
    have h1 := Nat.div_mul_le_self (W01 i' j') (2 ^ s)
    have h2 := Nat.div_mul_le_self (W12 j' l') (2 ^ s)
    have h3 := Nat.div_mul_le_self (W20 l' i') (2 ^ s)
    nlinarith
  have hT_le : W01 qstar.2.1 jstar + W12 jstar qstar.2.2 + W20 qstar.2.2 qstar.2.1 ≤
      W01 i' j' + W12 j' l' + W20 l' i' + 3 * (2 ^ s - 1) :=
    hactual_le_ub.trans (hub_le.trans hub_upper)
  calc B * (W01 qstar.2.1 jstar + W12 jstar qstar.2.2 + W20 qstar.2.2 qstar.2.1)
      ≤ B * (W01 i' j' + W12 j' l' + W20 l' i' + 3 * (2 ^ s - 1)) := Nat.mul_le_mul_left B hT_le
    _ = B * (W01 i' j' + W12 j' l' + W20 l' i') + B * (3 * (2 ^ s - 1)) := by ring
    _ ≤ B * (W01 i' j' + W12 j' l' + W20 l' i') + 3 * (W01 i' j' + W12 j' l' + W20 l' i') :=
        Nat.add_le_add_left hrem _
    _ = (B + 3) * (W01 i' j' + W12 j' l' + W20 l' i') := by ring

/-- Operational step cost of `approxMinTripartiteTriangle`:
`(⌊log₂(max 1 (3 U))⌋ + 1) * (2 B + 1)^2` calls to `boolMatMul` plus `O(N)` recovery scan. -/
noncomputable def approxTriSteps (N U B : ℕ) : ℕ :=
  (Nat.log 2 (max 1 (3 * U)) + 1) * (2 * B + 1) * (2 * B + 1) * matMulStepCost N + N + 1

end TripartiteTriangle

/-! ## Proposition 1 (`prop:dkmc`) and Proposition 5 (`prop:wdkmc`) -/

section BalancedCutAlgorithms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All valid `(k₀, k₁)` splits with `k₂ = k - k₀ - k₁` fitting inside parts of sizes
`n₀, n₁, n₂`. -/
def splitTriples (k n₀ n₁ n₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter fun p ↦
    p.1 ≤ n₀ ∧ p.2 ≤ n₁ ∧ p.1 + p.2 ≤ k ∧ k - p.1 - p.2 ≤ n₂

theorem card_splitTriples_le (k n₀ n₁ n₂ : ℕ) :
    (splitTriples k n₀ n₁ n₂).card ≤ (k + 1) * (k + 1) := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Finset.card_product])

private theorem mem_splitTriples_of_subset (e : V ≃ Fin (Fintype.card V)) {L : Finset V} {k : ℕ}
    (hL : L.card = k) :
    ((L ∩ triPart e 0).card, (L ∩ triPart e 1).card) ∈
      splitTriples k (triPart e 0).card (triPart e 1).card (triPart e 2).card ∧
      k - (L ∩ triPart e 0).card - (L ∩ triPart e 1).card = (L ∩ triPart e 2).card := by
  have hd01 : Disjoint (L ∩ triPart e 0) (L ∩ triPart e 1) :=
    (triPart_disjoint e (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd012 : Disjoint (L ∩ triPart e 0 ∪ L ∩ triPart e 1) (L ∩ triPart e 2) :=
    Finset.disjoint_union_left.mpr
      ⟨(triPart_disjoint e (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right,
       (triPart_disjoint e (by decide)).mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hpart : L = L ∩ triPart e 0 ∪ L ∩ triPart e 1 ∪ L ∩ triPart e 2 := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
      triPart_union_eq_univ, Finset.inter_univ]
  have hsum : (L ∩ triPart e 0).card + (L ∩ triPart e 1).card + (L ∩ triPart e 2).card = k := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, ← hpart, hL]
  have h0 : (L ∩ triPart e 0).card ≤ (triPart e 0).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h1 : (L ∩ triPart e 1).card ≤ (triPart e 1).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h2 : (L ∩ triPart e 2).card ≤ (triPart e 2).card :=
    Finset.card_le_card Finset.inter_subset_right
  refine ⟨?_, by omega⟩
  simp only [splitTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Auxiliary: embed a `Finset α` into `Fin N` (`|S| ≤ N`), returning the validity mask, decoder,
and exact correspondence. -/
private noncomputable def embedFinset {α : Type*} (S : Finset α) (N : ℕ) (hN : S.card ≤ N)
    (dflt : α) :
    { p : (Fin N → Bool) × (Fin N → α) //
      (∀ i, p.1 i = true → p.2 i ∈ S) ∧
      (∀ x ∈ S, ∃ i, p.1 i = true ∧ p.2 i = x) } := by
  let eqv : S ≃ Fin S.card := S.equivFin
  refine ⟨(fun i ↦ decide (i.val < S.card),
    fun i ↦ if hi : i.val < S.card then (eqv.symm ⟨i.val, hi⟩).1 else dflt), ?_, ?_⟩
  · intro i hi
    have hlt : i.val < S.card := of_decide_eq_true hi
    simp only [dite_eq_left hlt]
    exact (eqv.symm ⟨i.val, hlt⟩).2
  · intro x hx
    let idx := eqv ⟨x, hx⟩
    have hlt : idx.val < N := lt_of_lt_of_le idx.isLt hN
    refine ⟨⟨idx.val, hlt⟩, decide_eq_true idx.isLt, ?_⟩
    simp only [dite_eq_left idx.isLt, Fin.eta, idx, Equiv.symm_apply_apply]

/-- Solve a single fixed `(k₀, k₁, k₂)` tripartite subproblem for exact unweighted DKMC. -/
private noncomputable def dkmcSolveSplit (G : Digraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V)) {k₀ k₁ k₂ : ℕ}
    (h0 : k₀ ≤ (triPart e 0).card) (h1 : k₁ ≤ (triPart e 1).card) (h2 : k₂ ≤ (triPart e 2).card) :
    { L : Finset V //
      L.card = k₀ + k₁ + k₂ ∧
      ∀ S₀ ⊆ triPart e 0, ∀ S₁ ⊆ triPart e 1, ∀ S₂ ⊆ triPart e 2,
        S₀.card = k₀ → S₁.card = k₁ → S₂.card = k₂ →
        directedCutCard G L ≤ directedCutCard G (S₀ ∪ S₁ ∪ S₂) } := by
  let P0 := (triPart e 0).powersetCard k₀
  let P1 := (triPart e 1).powersetCard k₁
  let P2 := (triPart e 2).powersetCard k₂
  let N := max 1 (max P0.card (max P1.card P2.card))
  have hP0_ne : P0.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h0
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  have hP1_ne : P1.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h1
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  have hP2_ne : P2.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h2
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  let E0 := embedFinset P0 N (le_trans (le_max_left _ _) (le_max_right _ _)) ∅
  let E1 := embedFinset P1 N
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) ∅
  let E2 := embedFinset P2 N
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) ∅
  let v0 := E0.1.1; let f0 := E0.1.2
  let v1 := E1.1.1; let f1 := E1.1.2
  let v2 := E2.1.1; let f2 := E2.1.2
  have hv0 : ∃ i, v0 i = true := by
    obtain ⟨S, hS⟩ := hP0_ne
    obtain ⟨i, hi, _⟩ := E0.2.2 S hS; exact ⟨i, hi⟩
  have hv1 : ∃ j, v1 j = true := by
    obtain ⟨S, hS⟩ := hP1_ne
    obtain ⟨j, hj, _⟩ := E1.2.2 S hS; exact ⟨j, hj⟩
  have hv2 : ∃ l, v2 l = true := by
    obtain ⟨S, hS⟩ := hP2_ne
    obtain ⟨l, hl, _⟩ := E2.2.2 S hS; exact ⟨l, hl⟩
  let M := 2 * (Fintype.card V * Fintype.card V)
  let W01 (i j : Fin N) : ℕ :=
    if v0 i && v1 j then triEdgeWeight G (fun _ _ ↦ 1) (triPart e 0) (triPart e 1) (f0 i)
      (f1 j) else 0
  let W12 (j l : Fin N) : ℕ :=
    if v1 j && v2 l then triEdgeWeight G (fun _ _ ↦ 1) (triPart e 1) (triPart e 2) (f1 j)
      (f2 l) else 0
  let W20 (l i : Fin N) : ℕ :=
    if v2 l && v0 i then triEdgeWeight G (fun _ _ ↦ 1) (triPart e 2) (triPart e 0) (f2 l)
      (f0 i) else 0
  have hmax1 : maxArcWeight G (fun _ _ ↦ 1) ≤ 1 := maxArcWeight_one_le G
  have hW01 : ∀ i j, W01 i j ≤ M := by
    intro i j; dsimp only [W01, M]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have hs0 := (Finset.mem_powersetCard.mp (E0.2.1 i h.1)).1
      have hs1 := (Finset.mem_powersetCard.mp (E1.2.1 j h.2)).1
      exact (triEdgeWeight_le G (fun _ _ ↦ 1) (triPart_disjoint e (by decide)) hs0 hs1).trans
        (Nat.mul_le_mul_left _ hmax1 |> fun h' ↦ by simpa using h')
    · exact Nat.zero_le _
  have hW12 : ∀ j l, W12 j l ≤ M := by
    intro j l; dsimp only [W12, M]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have hs1 := (Finset.mem_powersetCard.mp (E1.2.1 j h.1)).1
      have hs2 := (Finset.mem_powersetCard.mp (E2.2.1 l h.2)).1
      exact (triEdgeWeight_le G (fun _ _ ↦ 1) (triPart_disjoint e (by decide)) hs1 hs2).trans
        (Nat.mul_le_mul_left _ hmax1 |> fun h' ↦ by simpa using h')
    · exact Nat.zero_le _
  let tri := exactMinTripartiteTriangle v0 v1 v2 W01 W12 W20 M hv0 hv1 hv2 hW01 hW12
  let i := tri.1.1; let j := tri.1.2.1; let l := tri.1.2.2
  have hi : v0 i = true := tri.2.1
  have hj : v1 j = true := tri.2.2.1
  have hl : v2 l = true := tri.2.2.2.1
  have hm0 := Finset.mem_powersetCard.mp (E0.2.1 i hi)
  have hm1 := Finset.mem_powersetCard.mp (E1.2.1 j hj)
  have hm2 := Finset.mem_powersetCard.mp (E2.2.1 l hl)
  refine ⟨f0 i ∪ f1 j ∪ f2 l, ?_, ?_⟩
  · have hd01 : Disjoint (f0 i) (f1 j) := (triPart_disjoint e (by decide)).mono hm0.1 hm1.1
    have hd012 : Disjoint (f0 i ∪ f1 j) (f2 l) := Finset.disjoint_union_left.mpr
      ⟨(triPart_disjoint e (by decide)).mono hm0.1 hm2.1,
       (triPart_disjoint e (by decide)).mono hm1.1 hm2.1⟩
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hm0.2, hm1.2,
      hm2.2]
  · intro S₀ hS₀ S₁ hS₁ S₂ hS₂ hc₀ hc₁ hc₂
    obtain ⟨i', hi', hfi'⟩ := E0.2.2 S₀ (Finset.mem_powersetCard.mpr ⟨hS₀, hc₀⟩)
    obtain ⟨j', hj', hfj'⟩ := E1.2.2 S₁ (Finset.mem_powersetCard.mpr ⟨hS₁, hc₁⟩)
    obtain ⟨l', hl', hfl'⟩ := E2.2.2 S₂ (Finset.mem_powersetCard.mpr ⟨hS₂, hc₂⟩)
    have hopt : W01 i j + W12 j l + W20 l i ≤ W01 i' j' + W12 j' l' + W20 l' i' :=
      tri.2.2.2.2 i' j' l' hi' hj' hl'
    have h01 : W01 i j =
      triEdgeWeight G (fun _ _ ↦ 1) (triPart e 0) (triPart e 1) (f0 i) (f1 j) := by
      simp [W01, hi, hj]
    have h12 : W12 j l =
      triEdgeWeight G (fun _ _ ↦ 1) (triPart e 1) (triPart e 2) (f1 j) (f2 l) := by
      simp [W12, hj, hl]
    have h20 : W20 l i =
      triEdgeWeight G (fun _ _ ↦ 1) (triPart e 2) (triPart e 0) (f2 l) (f0 i) := by
      simp [W20, hl, hi]
    have h01' : W01 i' j' = triEdgeWeight G (fun _ _ ↦ 1) (triPart e 0) (triPart e 1) S₀ S₁ := by
      simp [W01, v0, v1, f0, f1, hi', hj', hfi', hfj']
    have h12' : W12 j' l' = triEdgeWeight G (fun _ _ ↦ 1) (triPart e 1) (triPart e 2) S₁ S₂ := by
      simp [W12, v1, v2, f1, f2, hj', hl', hfj', hfl']
    have h20' : W20 l' i' = triEdgeWeight G (fun _ _ ↦ 1) (triPart e 2) (triPart e 0) S₂ S₀ := by
      simp [W20, v2, v0, f2, f0, hl', hi', hfl', hfi']
    rw [h01, h12, h20, h01', h12', h20',
      triEdgeWeight_sum_eq_two_mul_cut G (fun _ _ ↦ 1) e hm0.1 hm1.1 hm2.1,
      triEdgeWeight_sum_eq_two_mul_cut G (fun _ _ ↦ 1) e hS₀ hS₁ hS₂,
      weightedDirectedCut_one, weightedDirectedCut_one] at hopt
    dsimp only [f0, f1, f2]
    omega

/-- Exact algorithm for unweighted `Directed (k, n - k)-Min Cut` (`prop:dkmc`), returning a
minimum-cut subset `L` of size `k`. -/
noncomputable def dkmcAlgorithm (G : Digraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    { L : Finset V // L.card = k ∧ directedCutCard G L = optDKMC G k } := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let splits := splitTriples k (triPart e 0).card (triPart e 1).card (triPart e 2).card
  have hne : splits.attach.Nonempty := by
    obtain ⟨Lopt, hLopt_card, -⟩ := exists_optDKMC G hk
    exact ⟨⟨_, (mem_splitTriples_of_subset e hLopt_card).1⟩, Finset.mem_attach _ _⟩
  let sol (p : {q : ℕ × ℕ // q ∈ splits}) : Finset V :=
    have hp := (Finset.mem_filter.mp p.2).2
    (dkmcSolveSplit G e hp.1 hp.2.1 hp.2.2.2).1
  let hmin := Finset.exists_min_image splits.attach (fun p ↦ directedCutCard G (sol p)) hne
  let pstar := hmin.choose
  have hpstar := (Finset.mem_filter.mp pstar.2).2
  have hcard_star : (sol pstar).card = k := by
    have hc := (dkmcSolveSplit G e hpstar.1 hpstar.2.1 hpstar.2.2.2).2.1
    dsimp only [sol]; omega
  refine ⟨sol pstar, hcard_star, le_antisymm ?_ (optDKMC_le G hcard_star)⟩
  obtain ⟨Lopt, hLopt_card, hLopt_eq⟩ := exists_optDKMC G hk
  have hmem_opt := mem_splitTriples_of_subset e hLopt_card
  let popt : {q : ℕ × ℕ // q ∈ splits} := ⟨_, hmem_opt.1⟩
  have hle1 : directedCutCard G (sol pstar) ≤ directedCutCard G (sol popt) :=
    hmin.choose_spec.2 popt (Finset.mem_attach _ _)
  have hpopt := (Finset.mem_filter.mp popt.2).2
  have hle2 : directedCutCard G (sol popt) ≤ directedCutCard G Lopt := by
    have hpart : Lopt ∩ triPart e 0 ∪ Lopt ∩ triPart e 1 ∪ Lopt ∩ triPart e 2 = Lopt := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        triPart_union_eq_univ, Finset.inter_univ]
    rw [← hpart]
    exact (dkmcSolveSplit G e hpopt.1 hpopt.2.1 hpopt.2.2.2).2.2
      (Lopt ∩ triPart e 0) Finset.inter_subset_right
      (Lopt ∩ triPart e 1) Finset.inter_subset_right
      (Lopt ∩ triPart e 2) Finset.inter_subset_right
      rfl rfl hmem_opt.2.symm
  exact (hle1.trans hle2).trans hLopt_eq.le

/-- Operational step count of `dkmcAlgorithm` for `n` vertices and cut parameter `k`:
at most `(k + 1)^2` splits, each running `exactTriSteps` on matrix size
`N ≤ min(2^⌊(n + 2) / 3⌋, (max 1 n)^k)` and weight bound `M = 2 n^2`. -/
noncomputable def dkmcSteps (n k : ℕ) : ℕ :=
  (k + 1) * (k + 1) * exactTriSteps (min (2 ^ ((n + 2) / 3)) ((max 1 n) ^ k)) (2 * (n * n))

/-- **Proposition 1 (`prop:dkmc`, `main.tex` L318)**:
Unweighted `Directed (k, n - k)-Min Cut` is solved exactly by `dkmcAlgorithm` in operational time
`O*(min(2^(τ n / 3), n^(τ k)))` for every `τ > ω` (where `ω = matMulExponent ≤ 9 / 4`). -/
theorem proposition_dkmc {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), k ≤ n →
      (dkmcSteps n k : ℝ) ≤
        C * ((n : ℝ) + 1) ^ 6 *
          min ((2 : ℝ) ^ (τ * (n : ℝ) / 3)) ((max 1 n : ℝ) ^ (τ * (k : ℝ))) := by
  obtain ⟨c0, hc0, hMM⟩ := exists_matMulStepCost_le hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith [two_le_matMulExponent]) hτ.le
  have hτ_ge2 : (2 : ℝ) ≤ τ := le_of_lt (lt_of_le_of_lt two_le_matMulExponent hτ)
  let C : ℝ := (c0 + 2) * 9 * (2 : ℝ) ^ τ
  refine ⟨C, by positivity, fun n k hkn ↦ ?_⟩
  set N := min (2 ^ ((n + 2) / 3)) ((max 1 n) ^ k)
  have hN_pos : 1 ≤ N := le_min (Nat.one_le_pow _ _ (by norm_num))
    (Nat.one_le_pow _ _ (le_max_left 1 n))
  have hN_le_pow : (N : ℝ) ^ τ ≤
      (2 : ℝ) ^ τ * min ((2 : ℝ) ^ (τ * (n : ℝ) / 3)) ((max 1 n : ℝ) ^ (τ * (k : ℝ))) := by
    have h1 : (N : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
      have hN1 : (N : ℝ) ≤ (2 : ℝ) ^ ((n + 2) / 3 : ℕ) := by
        exact_mod_cast min_le_left _ _
      have hdiv : (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 + 1 := by
        have h3 : 3 * ((n + 2) / 3) ≤ n + 2 := Nat.mul_div_le (n + 2) 3
        have h3R : (3 : ℝ) * (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast h3
        linarith
      calc (N : ℝ) ^ τ
          ≤ ((2 : ℝ) ^ ((n + 2) / 3 : ℕ)) ^ τ := Real.rpow_le_rpow (by positivity) hN1 hτ_pos.le
        _ = (2 : ℝ) ^ ((((n + 2) / 3 : ℕ) : ℝ) * τ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (((n : ℝ) / 3 + 1) * τ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        _ = (2 : ℝ) ^ (τ + τ * (n : ℝ) / 3) := by congr 1; ring
        _ = (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := Real.rpow_add (by norm_num) _ _
    have h2 : (N : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (max 1 n : ℝ) ^ (τ * (k : ℝ)) := by
      have hN2 : (N : ℝ) ≤ ((max 1 n : ℕ) : ℝ) ^ k := by
        exact_mod_cast min_le_right _ _
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ τ := Real.one_le_rpow (by norm_num) hτ_pos.le
      have hmax_cast : ((max 1 n : ℕ) : ℝ) = (max 1 n : ℝ) := by
        push_cast; rfl
      calc (N : ℝ) ^ τ
          ≤ (((max 1 n : ℕ) : ℝ) ^ k) ^ τ := Real.rpow_le_rpow (by positivity) hN2 hτ_pos.le
        _ = (max 1 n : ℝ) ^ (τ * (k : ℝ)) := by
            rw [hmax_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
        _ ≤ (2 : ℝ) ^ τ * (max 1 n : ℝ) ^ (τ * (k : ℝ)) :=
            le_mul_of_one_le_left (by positivity) h2ge1
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min h1 h2
  have hstep1 : (exactTriSteps N (2 * (n * n)) : ℝ) ≤
      (c0 + 2) * (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2 * (N : ℝ) ^ τ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hNle : (N : ℝ) ≤ (N : ℝ) ^ τ := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ τ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h1le : (1 : ℝ) ≤ (N : ℝ) ^ τ := hN1.trans hNle
    have hsq1 : (1 : ℝ) ≤ (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2 := by nlinarith
    have hmm := hMM N hN_pos
    simp only [exactTriSteps, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  have hk_le : ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hpoly : ((k : ℝ) + 1) ^ 2 * (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2 ≤
      9 * ((n : ℝ) + 1) ^ 6 := by
    have h1 : 2 * ((n : ℝ) * (n : ℝ)) + 1 ≤ 3 * ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2 ≤ 9 * ((n : ℝ) + 1) ^ 4 := by nlinarith
    have h3 : ((k : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  calc (dkmcSteps n k : ℝ)
      = ((k : ℝ) + 1) ^ 2 * (exactTriSteps N (2 * (n * n)) : ℝ) := by
        simp only [dkmcSteps, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    _ ≤ ((k : ℝ) + 1) ^ 2 * ((c0 + 2) * (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2 * (N : ℝ) ^ τ) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = (c0 + 2) * (((k : ℝ) + 1) ^ 2 * (2 * ((n : ℝ) * (n : ℝ)) + 1) ^ 2) * (N : ℝ) ^ τ := by
        ring
    _ ≤ (c0 + 2) * (9 * ((n : ℝ) + 1) ^ 6) *
          ((2 : ℝ) ^ τ * min ((2 : ℝ) ^ (τ * (n : ℝ) / 3)) ((max 1 n : ℝ) ^ (τ * (k : ℝ)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hN_le_pow
          (by positivity) (by positivity)
    _ = C * ((n : ℝ) + 1) ^ 6 *
          min ((2 : ℝ) ^ (τ * (n : ℝ) / 3)) ((max 1 n : ℝ) ^ (τ * (k : ℝ))) := by
        dsimp only [C]; ring

/-- Solve a single fixed `(k₀, k₁, k₂)` tripartite subproblem for weighted DKMC at precision `B`. -/
private noncomputable def wdkmcSolveSplit (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (e : V ≃ Fin (Fintype.card V)) {k₀ k₁ k₂ B : ℕ} (hB : 1 ≤ B)
    (h0 : k₀ ≤ (triPart e 0).card) (h1 : k₁ ≤ (triPart e 1).card) (h2 : k₂ ≤ (triPart e 2).card) :
    { L : Finset V //
      L.card = k₀ + k₁ + k₂ ∧
      ∀ S₀ ⊆ triPart e 0, ∀ S₁ ⊆ triPart e 1, ∀ S₂ ⊆ triPart e 2,
        S₀.card = k₀ → S₁.card = k₁ → S₂.card = k₂ →
        B * weightedDirectedCut G w L ≤ (B + 3) * weightedDirectedCut G w (S₀ ∪ S₁ ∪ S₂) } := by
  let P0 := (triPart e 0).powersetCard k₀
  let P1 := (triPart e 1).powersetCard k₁
  let P2 := (triPart e 2).powersetCard k₂
  let N := max 1 (max P0.card (max P1.card P2.card))
  have hP0_ne : P0.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h0
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  have hP1_ne : P1.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h1
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  have hP2_ne : P2.Nonempty := by
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq h2
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩⟩
  let E0 := embedFinset P0 N (le_trans (le_max_left _ _) (le_max_right _ _)) ∅
  let E1 := embedFinset P1 N
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) ∅
  let E2 := embedFinset P2 N
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) ∅
  let v0 := E0.1.1; let f0 := E0.1.2
  let v1 := E1.1.1; let f1 := E1.1.2
  let v2 := E2.1.1; let f2 := E2.1.2
  have hv0 : ∃ i, v0 i = true := by
    obtain ⟨S, hS⟩ := hP0_ne; obtain ⟨i, hi, _⟩ := E0.2.2 S hS; exact ⟨i, hi⟩
  have hv1 : ∃ j, v1 j = true := by
    obtain ⟨S, hS⟩ := hP1_ne; obtain ⟨j, hj, _⟩ := E1.2.2 S hS; exact ⟨j, hj⟩
  have hv2 : ∃ l, v2 l = true := by
    obtain ⟨S, hS⟩ := hP2_ne; obtain ⟨l, hl, _⟩ := E2.2.2 S hS; exact ⟨l, hl⟩
  let U := 2 * (Fintype.card V * Fintype.card V) * maxArcWeight G w
  let W01 (i j : Fin N) : ℕ :=
    if v0 i && v1 j then triEdgeWeight G w (triPart e 0) (triPart e 1) (f0 i) (f1 j) else 0
  let W12 (j l : Fin N) : ℕ :=
    if v1 j && v2 l then triEdgeWeight G w (triPart e 1) (triPart e 2) (f1 j) (f2 l) else 0
  let W20 (l i : Fin N) : ℕ :=
    if v2 l && v0 i then triEdgeWeight G w (triPart e 2) (triPart e 0) (f2 l) (f0 i) else 0
  have hW01 : ∀ i j, W01 i j ≤ U := by
    intro i j; dsimp only [W01, U]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact triEdgeWeight_le G w (triPart_disjoint e (by decide))
        (Finset.mem_powersetCard.mp (E0.2.1 i h.1)).1
        (Finset.mem_powersetCard.mp (E1.2.1 j h.2)).1
    · exact Nat.zero_le _
  have hW12 : ∀ j l, W12 j l ≤ U := by
    intro j l; dsimp only [W12, U]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact triEdgeWeight_le G w (triPart_disjoint e (by decide))
        (Finset.mem_powersetCard.mp (E1.2.1 j h.1)).1
        (Finset.mem_powersetCard.mp (E2.2.1 l h.2)).1
    · exact Nat.zero_le _
  have hW20 : ∀ l i, W20 l i ≤ U := by
    intro l i; dsimp only [W20, U]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact triEdgeWeight_le G w (triPart_disjoint e (by decide))
        (Finset.mem_powersetCard.mp (E2.2.1 l h.1)).1
        (Finset.mem_powersetCard.mp (E0.2.1 i h.2)).1
    · exact Nat.zero_le _
  let tri := approxMinTripartiteTriangle v0 v1 v2 W01 W12 W20 U B hB hv0 hv1 hv2 hW01 hW12 hW20
  let i := tri.1.1; let j := tri.1.2.1; let l := tri.1.2.2
  have hi : v0 i = true := tri.2.1
  have hj : v1 j = true := tri.2.2.1
  have hl : v2 l = true := tri.2.2.2.1
  have hm0 := Finset.mem_powersetCard.mp (E0.2.1 i hi)
  have hm1 := Finset.mem_powersetCard.mp (E1.2.1 j hj)
  have hm2 := Finset.mem_powersetCard.mp (E2.2.1 l hl)
  refine ⟨f0 i ∪ f1 j ∪ f2 l, ?_, ?_⟩
  · have hd01 : Disjoint (f0 i) (f1 j) := (triPart_disjoint e (by decide)).mono hm0.1 hm1.1
    have hd012 : Disjoint (f0 i ∪ f1 j) (f2 l) := Finset.disjoint_union_left.mpr
      ⟨(triPart_disjoint e (by decide)).mono hm0.1 hm2.1,
       (triPart_disjoint e (by decide)).mono hm1.1 hm2.1⟩
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hm0.2, hm1.2,
      hm2.2]
  · intro S₀ hS₀ S₁ hS₁ S₂ hS₂ hc₀ hc₁ hc₂
    obtain ⟨i', hi', hfi'⟩ := E0.2.2 S₀ (Finset.mem_powersetCard.mpr ⟨hS₀, hc₀⟩)
    obtain ⟨j', hj', hfj'⟩ := E1.2.2 S₁ (Finset.mem_powersetCard.mpr ⟨hS₁, hc₁⟩)
    obtain ⟨l', hl', hfl'⟩ := E2.2.2 S₂ (Finset.mem_powersetCard.mpr ⟨hS₂, hc₂⟩)
    have hopt : B * (W01 i j + W12 j l + W20 l i) ≤
        (B + 3) * (W01 i' j' + W12 j' l' + W20 l' i') :=
      tri.2.2.2.2 i' j' l' hi' hj' hl'
    have h01 : W01 i j = triEdgeWeight G w (triPart e 0) (triPart e 1) (f0 i) (f1 j) := by
      simp [W01, hi, hj]
    have h12 : W12 j l = triEdgeWeight G w (triPart e 1) (triPart e 2) (f1 j) (f2 l) := by
      simp [W12, hj, hl]
    have h20 : W20 l i = triEdgeWeight G w (triPart e 2) (triPart e 0) (f2 l) (f0 i) := by
      simp [W20, hl, hi]
    have h01' : W01 i' j' = triEdgeWeight G w (triPart e 0) (triPart e 1) S₀ S₁ := by
      simp [W01, v0, v1, f0, f1, hi', hj', hfi', hfj']
    have h12' : W12 j' l' = triEdgeWeight G w (triPart e 1) (triPart e 2) S₁ S₂ := by
      simp [W12, v1, v2, f1, f2, hj', hl', hfj', hfl']
    have h20' : W20 l' i' = triEdgeWeight G w (triPart e 2) (triPart e 0) S₂ S₀ := by
      simp [W20, v2, v0, f2, f0, hl', hi', hfl', hfi']
    rw [h01, h12, h20, h01', h12', h20',
      triEdgeWeight_sum_eq_two_mul_cut G w e hm0.1 hm1.1 hm2.1,
      triEdgeWeight_sum_eq_two_mul_cut G w e hS₀ hS₁ hS₂] at hopt
    dsimp only [f0, f1, f2]
    linarith

/-- Precision parameter `B = max 1 ⌈3 / ε⌉` for `(1 + ε)`-approximation of `WDKMC`. -/
noncomputable def wdkmcPrecision (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (3 / ε))

/-- `(1 + ε)`-approximation algorithm for `Weighted Directed (k, n - k)-Min Cut` (`prop:wdkmc`). -/
noncomputable def wdkmcAlgorithm (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk : k ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    { L : Finset V //
      L.card = k ∧
      (weightedDirectedCut G w L : ℝ) ≤ (1 + ε) * (optWDKMC G w k : ℝ) } := by
  let B := wdkmcPrecision ε
  have hB : 1 ≤ B := le_max_left 1 _
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let splits := splitTriples k (triPart e 0).card (triPart e 1).card (triPart e 2).card
  have hne : splits.attach.Nonempty := by
    obtain ⟨Lopt, hLopt_card, -⟩ := exists_optWDKMC G w hk
    exact ⟨⟨_, (mem_splitTriples_of_subset e hLopt_card).1⟩, Finset.mem_attach _ _⟩
  let sol (p : {q : ℕ × ℕ // q ∈ splits}) : Finset V :=
    have hp := (Finset.mem_filter.mp p.2).2
    (wdkmcSolveSplit G w e hB hp.1 hp.2.1 hp.2.2.2).1
  let hmin := Finset.exists_min_image splits.attach (fun p ↦ weightedDirectedCut G w (sol p)) hne
  let pstar := hmin.choose
  have hpstar := (Finset.mem_filter.mp pstar.2).2
  have hcard_star : (sol pstar).card = k := by
    have hc := (wdkmcSolveSplit G w e hB hpstar.1 hpstar.2.1 hpstar.2.2.2).2.1
    dsimp only [sol]; omega
  refine ⟨sol pstar, hcard_star, ?_⟩
  obtain ⟨Lopt, hLopt_card, hLopt_eq⟩ := exists_optWDKMC G w hk
  have hmem_opt := mem_splitTriples_of_subset e hLopt_card
  let popt : {q : ℕ × ℕ // q ∈ splits} := ⟨_, hmem_opt.1⟩
  have hle1 : weightedDirectedCut G w (sol pstar) ≤ weightedDirectedCut G w (sol popt) :=
    hmin.choose_spec.2 popt (Finset.mem_attach _ _)
  have hpopt := (Finset.mem_filter.mp popt.2).2
  have hle2 : B * weightedDirectedCut G w (sol popt) ≤ (B + 3) * weightedDirectedCut G w Lopt := by
    have hpart : Lopt ∩ triPart e 0 ∪ Lopt ∩ triPart e 1 ∪ Lopt ∩ triPart e 2 = Lopt := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
        triPart_union_eq_univ, Finset.inter_univ]
    rw [← hpart]
    exact (wdkmcSolveSplit G w e hB hpopt.1 hpopt.2.1 hpopt.2.2.2).2.2
      (Lopt ∩ triPart e 0) Finset.inter_subset_right
      (Lopt ∩ triPart e 1) Finset.inter_subset_right
      (Lopt ∩ triPart e 2) Finset.inter_subset_right
      rfl rfl hmem_opt.2.symm
  have hnat : B * weightedDirectedCut G w (sol pstar) ≤ (B + 3) * optWDKMC G w k := by
    rw [← hLopt_eq]
    exact (Nat.mul_le_mul_left B hle1).trans hle2
  have hB_ge : 3 / ε ≤ (B : ℝ) :=
    (Nat.le_ceil (3 / ε)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (3 / ε)))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have h3_le : (3 : ℝ) ≤ (B : ℝ) * ε := (div_le_iff₀ hε).mp hB_ge
  have hreal : (B : ℝ) * (weightedDirectedCut G w (sol pstar) : ℝ) ≤
      ((B : ℝ) + 3) * (optWDKMC G w k : ℝ) := by
    exact_mod_cast hnat
  have hopt_nonneg : (0 : ℝ) ≤ (optWDKMC G w k : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Integer-exact `2`-approximation of `WDKMC` obtained by setting `B = 3` (`ε = 1`),
used in Proposition 6 (`cor:3approx`). -/
noncomputable def wdkmcTwoApprox (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    { L : Finset V // L.card = k ∧ weightedDirectedCut G w L ≤ 2 * optWDKMC G w k } := by
  let res := wdkmcAlgorithm G w hk (ε := 1) one_pos
  refine ⟨res.1, res.2.1, ?_⟩
  have h := res.2.2
  have h2 : (weightedDirectedCut G w res.1 : ℝ) ≤ ((2 * optWDKMC G w k : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (by linarith : (weightedDirectedCut G w res.1 : ℝ) ≤
      2 * (optWDKMC G w k : ℝ))
  exact_mod_cast h2

/-- Operational step count of `wdkmcAlgorithm` for `n` vertices, cut parameter `k`, maximum arc
weight `wmax`, and accuracy `ε > 0`. -/
noncomputable def wdkmcSteps (n k wmax : ℕ) (ε : ℝ) : ℕ :=
  (k + 1) * (k + 1) *
    approxTriSteps (2 ^ ((n + 2) / 3)) (2 * (n * n) * wmax) (wdkmcPrecision ε)

/-- General operational step bound for `wdkmcSteps` valid for ALL `n, k, wmax : ℕ` and `ε > 0`
(without assuming `wmax > n`). -/
theorem wdkmcSteps_bound_general {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k wmax : ℕ) (ε : ℝ), 0 < ε →
      (wdkmcSteps n k wmax ε : ℝ) ≤
        C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) *
          (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
          (max 1 (1 / ε)) ^ 2 * ((k : ℝ) ^ 2 + 1) := by
  obtain ⟨c0, hc0, hMM⟩ := exists_matMulStepCost_le hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith [two_le_matMulExponent]) hτ.le
  have hτ_ge2 : (2 : ℝ) ≤ τ := le_of_lt (lt_of_le_of_lt two_le_matMulExponent hτ)
  let C : ℝ := 2 * (c0 + 2) * 81 * (2 : ℝ) ^ τ
  refine ⟨C, by positivity, fun n k wmax ε hε ↦ ?_⟩
  set N := 2 ^ ((n + 2) / 3)
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hN_pow : (N : ℝ) ^ τ ≤ (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by
    have hdiv : (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 + 1 := by
      have h3 : 3 * ((n + 2) / 3) ≤ n + 2 := Nat.mul_div_le (n + 2) 3
      have h3R : (3 : ℝ) * (((n + 2) / 3 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast h3
      linarith
    have hNcast : (N : ℝ) = (2 : ℝ) ^ ((n + 2) / 3 : ℕ) := by dsimp [N]; push_cast; rfl
    rw [hNcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((((n + 2) / 3 : ℕ) : ℝ) * τ)
        ≤ (2 : ℝ) ^ (((n : ℝ) / 3 + 1) * τ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = (2 : ℝ) ^ (τ + τ * (n : ℝ) / 3) := by congr 1; ring
      _ = (2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := Real.rpow_add (by norm_num) _ _
  have hB_le : (2 * (wdkmcPrecision ε : ℝ) + 1) ≤ 9 * max 1 (1 / ε) := by
    have h1 : (wdkmcPrecision ε : ℝ) ≤ max 1 (3 / ε + 1) := by
      unfold wdkmcPrecision
      push_cast
      refine max_le (le_max_left _ _) ?_
      exact (Nat.ceil_lt_add_one (by positivity)).le.trans (le_max_right _ _)
    have h2 : max (1 : ℝ) (3 / ε + 1) ≤ 4 * max 1 (1 / ε) := by
      refine max_le ?_ ?_
      · have : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _; linarith
      · have ha : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _
        have hb : 1 / ε ≤ max 1 (1 / ε) := le_max_right _ _
        have h3 : 3 / ε = 3 * (1 / ε) := by ring
        linarith
    have h3 : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _
    linarith
  have hwb_ge1 : (1 : ℝ) ≤ (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) := by
    exact_mod_cast one_le_wordBits _
  have hB_ge1 : (1 : ℝ) ≤ (2 * (wdkmcPrecision ε : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (wdkmcPrecision ε : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil (3 / ε))
    linarith
  have hNle : (N : ℝ) ≤ (N : ℝ) ^ τ := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ τ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ τ := hN1.trans hNle
  have hmul_eq : 3 * (2 * (n * n) * wmax) = 6 * (n * n) * wmax := by ring
  have htri : (approxTriSteps N (2 * (n * n) * wmax) (wdkmcPrecision ε) : ℝ) ≤
      (c0 + 2) * (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
        (2 * (wdkmcPrecision ε : ℝ) + 1) ^ 2 * (N : ℝ) ^ τ := by
    have hmm := hMM N hN_pos
    simp only [approxTriSteps, hmul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have hwb_eq : (Nat.log 2 (max 1 (6 * (n * n) * wmax)) : ℝ) + 1 =
        (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) := by
      rw [wordBits_eq]; push_cast; rfl
    rw [hwb_eq]
    have hprod_ge1 : (1 : ℝ) ≤ (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
        (2 * (wdkmcPrecision ε : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hk2 : ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + 1) := by
    have : (0 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hB2 : (2 * (wdkmcPrecision ε : ℝ) + 1) ^ 2 ≤ 81 * (max 1 (1 / ε)) ^ 2 := by
    nlinarith
  calc (wdkmcSteps n k wmax ε : ℝ)
      = ((k : ℝ) + 1) ^ 2 *
          (approxTriSteps N (2 * (n * n) * wmax) (wdkmcPrecision ε) : ℝ) := by
        simp only [wdkmcSteps, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    _ ≤ (2 * ((k : ℝ) ^ 2 + 1)) *
          ((c0 + 2) * (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
            (81 * (max 1 (1 / ε)) ^ 2) * ((2 : ℝ) ^ τ * (2 : ℝ) ^ (τ * (n : ℝ) / 3))) := by
        refine mul_le_mul hk2 ?_ (by positivity) (by positivity)
        refine htri.trans ?_
        have h1 : (c0 + 2) * (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
            (2 * (wdkmcPrecision ε : ℝ) + 1) ^ 2 ≤
            (c0 + 2) * (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
              (81 * (max 1 (1 / ε)) ^ 2) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
        exact mul_le_mul h1 hN_pow (by positivity) (by positivity)
    _ = C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) *
          (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
          (max 1 (1 / ε)) ^ 2 * ((k : ℝ) ^ 2 + 1) := by
        dsimp only [C]; ring

/-- **Proposition 5 (`prop:wdkmc`, `main.tex` L720)**:
For every `τ > ω`, there is a uniform constant `C > 0` such that for all `0 < ε ≤ 1`,
all graphs on `n` vertices, all `k ≤ n`, and all weight functions satisfying the Section 4
standing assumption `n < wmax` and `2 ≤ wmax` (`main.tex` L707, L737), `wdkmcAlgorithm`
computes a `(1 + ε)`-approximate weighted `(k, n - k)`-cut in operational time
`≤ C * 2^(τ n / 3) * log₂(wmax) * (1 / ε)^2 * (k^2 + 1)`. -/
theorem proposition_wdkmc {τ : ℝ} (hτ : matMulExponent < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k wmax : ℕ) (ε : ℝ),
      0 < ε → ε ≤ 1 → n < wmax → 2 ≤ wmax →
      (wdkmcSteps n k wmax ε : ℝ) ≤
        C * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
          (1 / ε) ^ 2 * ((k : ℝ) ^ 2 + 1) := by
  obtain ⟨C0, hC0, hgen⟩ := wdkmcSteps_bound_general hτ
  refine ⟨12 * C0, by positivity, fun n k wmax ε hε0 hε1 hnw hw2 ↦ ?_⟩
  have hmax_eps : max (1 : ℝ) (1 / ε) = 1 / ε :=
    max_eq_right ((one_le_div hε0).mpr hε1)
  have h6_le : max 1 (6 * (n * n) * wmax) ≤ 8 * wmax ^ 3 := by
    have hn_le : n ≤ wmax := le_of_lt hnw
    have hprod : 6 * (n * n) * wmax ≤ 8 * wmax ^ 3 := by
      have : n * n ≤ wmax * wmax := Nat.mul_le_mul hn_le hn_le
      nlinarith
    refine max_le ?_ hprod
    have : 1 ≤ wmax ^ 3 := Nat.one_le_pow 3 wmax (by omega)
    omega
  have hlog_le : (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) ≤ 12 * Real.logb 2 (wmax : ℝ) := by
    have h1 : wordBits (max 1 (6 * (n * n) * wmax)) ≤ wordBits (8 * wmax ^ 3) :=
      wordBits_mono h6_le
    have h8 : 8 * wmax ^ 3 ≤ wmax ^ 6 := by
      have h23 : 8 ≤ wmax ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ wmax ^ 3 := Nat.pow_le_pow_left hw2 3
      calc 8 * wmax ^ 3 ≤ wmax ^ 3 * wmax ^ 3 := Nat.mul_le_mul_right _ h23
        _ = wmax ^ 6 := by ring
    have h2 : wordBits (8 * wmax ^ 3) ≤ wordBits (wmax ^ 6) := wordBits_mono h8
    have hwb6 : (wordBits (wmax ^ 6) : ℝ) ≤ 2 * Real.logb 2 ((wmax ^ 6 : ℕ) : ℝ) :=
      wordBits_le_real_logb (by
        have : 2 ≤ wmax ^ 6 := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
            _ ≤ wmax ^ 6 := Nat.pow_le_pow_left hw2 6
        exact this)
    have hlog6 : Real.logb 2 ((wmax ^ 6 : ℕ) : ℝ) = 6 * Real.logb 2 (wmax : ℝ) := by
      rw [Nat.cast_pow, Real.logb_pow]
      ring
    have hcast : (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) ≤ (wordBits (wmax ^ 6) : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  have hbase := hgen n k wmax ε hε0
  rw [hmax_eps] at hbase
  calc (wdkmcSteps n k wmax ε : ℝ)
      ≤ C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (wordBits (max 1 (6 * (n * n) * wmax)) : ℝ) *
          (1 / ε) ^ 2 * ((k : ℝ) ^ 2 + 1) := hbase
    _ ≤ C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * (12 * Real.logb 2 (wmax : ℝ)) *
          (1 / ε) ^ 2 * ((k : ℝ) ^ 2 + 1) := by
        have hpos : 0 ≤ C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) := by positivity
        have hpos2 : 0 ≤ (1 / ε) ^ 2 * ((k : ℝ) ^ 2 + 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hlog_le hpos
        have h2 := mul_le_mul_of_nonneg_right h1 hpos2
        simpa [mul_assoc] using h2
    _ = 12 * C0 * (2 : ℝ) ^ (τ * (n : ℝ) / 3) * Real.logb 2 (wmax : ℝ) *
          (1 / ε) ^ 2 * ((k : ℝ) ^ 2 + 1) := by ring

/-- Exact unweighted undirected `(k, n - k)`-Min Cut algorithm via `bidirect G`. -/
noncomputable def mkcAlgorithm (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    { L : Finset V // L.card = k ∧ undirectedCutCard G L = optMKC G k } := by
  let res := dkmcAlgorithm (bidirect G) hk
  refine ⟨res.1, res.2.1, ?_⟩
  rw [optMKC_eq_optDKMC, ← weightedUndirectedCut_one, weightedUndirectedCut_eq_directed,
    weightedDirectedCut_one]
  exact res.2.2

/-- `(1 + ε)`-approximate weighted undirected `(k, n - k)`-Min Cut algorithm via `bidirect G`. -/
noncomputable def wmkcAlgorithm (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk : k ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    { L : Finset V //
      L.card = k ∧ (weightedUndirectedCut G w L : ℝ) ≤ (1 + ε) * (optWMKC G w k : ℝ) } := by
  let res := wdkmcAlgorithm (bidirect G) w hk hε
  refine ⟨res.1, res.2.1, ?_⟩
  rw [weightedUndirectedCut_eq_directed, optWMKC_eq_optWDKMC]
  exact res.2.2

end BalancedCutAlgorithms

end Papers.arxiv_2502_10909
