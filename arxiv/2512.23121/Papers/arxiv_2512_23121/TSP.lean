module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2512_23121.DTSP

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undirected Traveling Salesperson Problem Lower Bound (Section 5.2 of `arXiv:2512.23121`)

This module formalizes Section 5.2 (`tsp.tex:113–166`) of Kluk and Nederlof (`arXiv:2512.23121`):

* Undirected Hamiltonian cycles (`IsUndirHamCycle`) and the multilinear tropical polynomial
  `tspPoly G` ($TSP_G$) over unordered edge variables `Sym2 V` (identifying $x_{u, v}$ and
  $x_{v, u}$).
* The undirected reduction graph `tspGraph n k` ($\bar{G}_{n, k}$) on `Fin n × Fin k × Fin 3`
  (representing $v_{c, r, i}$ for $i \in \{-1, 0, 1\}$), with pathwidth bound
  `tspGraph_pathwidth_le` ($\mathrm{pw}(\bar{G}_{n, k}) \le 3k$).
* Direct circuit-substitution reduction from $DTSP_{G_{n, k}}$ to $TSP_{\bar{G}_{n, k}}$ proving
  Lemma 5.3 (`lem:tc_tsp`): for every $k \ge 2$ and $n > 3k$, any `(max, +)` or `(min, +)`
  tropical circuit calculating $TSP_{\bar{G}_{n, k}}$ satisfies
  `C_k ≤ Γ.size * (2 * k * Real.log k)`.

## Main definitions

* `Papers.arxiv_2512_23121.IsUndirHamCycle`, `Papers.arxiv_2512_23121.tspPoly`: undirected
  Hamiltonian cycles and $TSP_G$.
* `Papers.arxiv_2512_23121.TSPVertex`, `Papers.arxiv_2512_23121.tspGraph`: the undirected
  reduction graph $\bar{G}_{n, k}$.

## Main results

* `Papers.arxiv_2512_23121.tspGraph_pathwidth_le`: $\mathrm{pw}(\bar{G}_{n, k}) \le 3k$.
* `Papers.arxiv_2512_23121.lem_tc_tsp`, `Papers.arxiv_2512_23121.lem_tc_tsp_min`:
  Lemma 5.3 (`lem:tc_tsp`) for `(max, +)` and `(min, +)` tropical circuits.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat SimpleGraph

/-! ### Undirected Hamiltonian Cycles and $TSP_G$ -/

/-- A permutation `π : Perm V` represents a (directed orientation of an) undirected Hamiltonian
cycle of `G` iff `π` is a single cycle on `V` and every step `(u, π u)` is an edge of `G`. -/
def IsUndirHamCycle {V : Type*} (G : SimpleGraph V) (π : Perm V) : Prop :=
  (∀ u v : V, π.SameCycle u v) ∧ ∀ u : V, G.Adj u (π u)

lemma isUndirHamCycle_iff {V : Type*} {G : SimpleGraph V} {π : Perm V} :
    IsUndirHamCycle G π ↔ (∀ u v : V, π.SameCycle u v) ∧ ∀ u : V, G.Adj u (π u) := by rfl

/-- Unordered edge set `{{u, π u} | u ∈ V}` of a permutation `π : Perm V`. -/
noncomputable def undirPermEdgeSet {V : Type*} [Fintype V] (π : Perm V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.image fun u => s(u, π u)

lemma mem_undirPermEdgeSet {V : Type*} [Fintype V] {π : Perm V} {e : Sym2 V} :
    e ∈ undirPermEdgeSet π ↔ ∃ u : V, s(u, π u) = e := by
  classical
  simp [undirPermEdgeSet]

lemma undirPermEdgeSet_inv {V : Type*} [Fintype V] (π : Perm V) :
    undirPermEdgeSet π⁻¹ = undirPermEdgeSet π := by
  classical
  ext e
  simp only [undirPermEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨π⁻¹ u, ?_⟩
    rw [perm_apply_inv, Sym2.eq_swap]
  · rintro ⟨u, rfl⟩
    refine ⟨π u, ?_⟩
    rw [perm_inv_apply, Sym2.eq_swap]

/-- The Undirected TSP tropical polynomial $TSP_G$ over unordered edge variables `Sym2 V`. -/
noncomputable def tspPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : TropicalPoly (Sym2 V) := by
  classical
  exact (Finset.univ.filter fun π : Perm V => IsUndirHamCycle G π).image
    fun π => finsetMonomial (undirPermEdgeSet π)

lemma mem_tspPoly {V : Type*} [Fintype V] {G : SimpleGraph V} {m : Monomial (Sym2 V)} :
    m ∈ tspPoly G ↔
      ∃ π : Perm V, IsUndirHamCycle G π ∧ m = finsetMonomial (undirPermEdgeSet π) := by
  classical
  simp only [tspPoly, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

lemma tspPoly_isMultilinear {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (tspPoly G).IsMultilinear := by
  rw [TropicalPoly.isMultilinear_iff]
  intro m hm
  obtain ⟨π, _, rfl⟩ := mem_tspPoly.mp hm
  exact isMultilinear_finsetMonomial _

/-! ### Undirected Reduction Graph $\bar{G}_{n, k}$ and Pathwidth Bound -/

/-- Vertex type of $\bar{G}_{n, k}$: `Fin n × Fin k × Fin 3`, where the third coordinate
`0, 1, 2` represents the paper's indices `-1, 0, 1` respectively (`tsp.tex:117`). -/
abbrev TSPVertex (n k : ℕ) := Fin n × Fin k × Fin 3

/-- The undirected graph $\bar{G}_{n, k}$ of Section 5.2 (`tsp.tex:115–126`). -/
def tspGraph (n k : ℕ) : SimpleGraph (TSPVertex n k) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧
      ((u.2.2.val = 0 ∧ v.2.2.val = 1) ∨ (u.2.2.val = 1 ∧ v.2.2.val = 0) ∨
       (u.2.2.val = 1 ∧ v.2.2.val = 2) ∨ (u.2.2.val = 2 ∧ v.2.2.val = 1))) ∨
    (v.1.val = (u.1.val + 1) % n ∧ u.2.2.val = 2 ∧ v.2.2.val = 0) ∨
    (u.1.val = (v.1.val + 1) % n ∧ v.2.2.val = 2 ∧ u.2.2.val = 0)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2, h3⟩ | h | h
    · left; refine ⟨h1.symm, h2.symm, ?_⟩
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inl ⟨b, a⟩)
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr (Or.inr (Or.inr ⟨b, a⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, h3⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · omega
    · omega⟩

/-- The pathwidth of $\bar{G}_{n, k}$ is at most $3k$ (`tsp.tex:144`). -/
theorem tspGraph_pathwidth_le (n k : ℕ) : (tspGraph n k).pathwidth ≤ 3 * k := by
  classical
  rw [SimpleGraph.pathwidth_le_iff]
  by_cases hnk : n = 0 ∨ k = 0
  · refine ⟨1, fun _ => ∅, ⟨le_rfl, ?_, ?_, fun _ _ _ _ _ _ h => h.1⟩,
      fun _ => ⟨Set.finite_empty, by simp⟩⟩
    · ext ⟨c, r, _⟩
      rcases hnk with rfl | rfl
      · exact Fin.elim0 c
      · exact Fin.elim0 r
    · intro ⟨c, r, _⟩ _ _
      rcases hnk with rfl | rfl
      · exact Fin.elim0 c
      · exact Fin.elim0 r
  · have hn1 : 1 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    -- Block size `B = 2 * k + 1`, total bags `m = n * B`.
    let B : ℕ := 2 * k + 1
    let m : ℕ := n * B
    have hB : 3 ≤ B := by dsimp [B]; omega
    have hm : 1 ≤ m := by dsimp [m]; nlinarith
    let enterT : TSPVertex n k → ℕ := fun ⟨c, r, j⟩ =>
      if c.val = 0 then
        if j.val = 0 then 0
        else if j.val = 1 then 2 * r.val + 1
        else 2 * r.val + 2
      else
        if j.val = 0 then c.val * B
        else if j.val = 1 then c.val * B + 2 * r.val + 1
        else c.val * B + 2 * r.val + 2
    let exitT : TSPVertex n k → ℕ := fun ⟨c, r, j⟩ =>
      if c.val = 0 then
        if j.val = 0 then m - 1
        else if j.val = 1 then 2 * r.val + 2
        else min B (m - 1)
      else
        if j.val = 0 then c.val * B + 2 * r.val + 1
        else if j.val = 1 then c.val * B + 2 * r.val + 2
        else min ((c.val + 1) * B) (m - 1)
    have h_ent_le_ext : ∀ v : TSPVertex n k, enterT v ≤ exitT v := by
      intro ⟨c, r, ⟨j, hj⟩⟩
      have hr := r.isLt
      have hc := c.isLt
      have h1_lt : c.val * B + 2 * r.val + 2 < m := by
        have hstep : (c.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
        dsimp only [m, B] at hstep ⊢
        nlinarith
      have h1 : c.val * B + 2 * r.val + 2 ≤ m - 1 := by omega
      simp only [enterT, exitT]
      split_ifs with hc0 hj0 hj1
      · omega
      · omega
      · rw [hc0, zero_mul, zero_add] at h1
        exact le_min (by dsimp [B]; omega) h1
      · omega
      · omega
      · exact le_min (by dsimp [B]; nlinarith) h1
    have h_ext_lt : ∀ v : TSPVertex n k, exitT v < m := by
      intro ⟨c, r, ⟨j, hj⟩⟩
      have hr := r.isLt
      have hc := c.isLt
      have h1 : c.val * B + 2 * r.val + 2 < m := by
        have hstep : (c.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
        dsimp only [m, B] at hstep ⊢
        nlinarith
      simp only [exitT]
      split_ifs with hc0 hj0 hj1
      · omega
      · rw [hc0, zero_mul, zero_add] at h1; omega
      · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
      · omega
      · omega
      · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    let X : Fin m → Set (TSPVertex n k) := fun t => {v | enterT v ≤ t.val ∧ t.val ≤ exitT v}
    refine ⟨m, X, ⟨hm, ?_, ?_, ?_⟩, fun t => ?_⟩
    · -- Vertex cover
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
      exact ⟨⟨enterT v, lt_of_le_of_lt (h_ent_le_ext v) (h_ext_lt v)⟩, le_rfl, h_ent_le_ext v⟩
    · -- Edge cover
      have hint01 : ∀ (c : Fin n) (r : Fin k),
          ∃ t : Fin m, (c, r, (0 : Fin 3)) ∈ X t ∧ (c, r, (1 : Fin 3)) ∈ X t := by
        intro c r
        have hr := r.isLt; have hc := c.isLt
        have htlt : c.val * B + 2 * r.val + 1 < m := by
          have : (c.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
          dsimp [m, B] at this ⊢; nlinarith
        refine ⟨⟨c.val * B + 2 * r.val + 1, htlt⟩, ?_, ?_⟩ <;>
        · simp only [X, Set.mem_ofPred_eq, enterT, exitT]
          split_ifs with hc0 <;> simp [hc0] <;> omega
      have hint12 : ∀ (c : Fin n) (r : Fin k),
          ∃ t : Fin m, (c, r, (1 : Fin 3)) ∈ X t ∧ (c, r, (2 : Fin 3)) ∈ X t := by
        intro c r
        have hr := r.isLt; have hc := c.isLt
        have htlt : c.val * B + 2 * r.val + 2 < m := by
          have : (c.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
          dsimp [m, B] at this ⊢; nlinarith
        refine ⟨⟨c.val * B + 2 * r.val + 2, htlt⟩, ?_, ?_⟩
        · simp only [X, Set.mem_ofPred_eq, enterT, exitT, Fin.val_one, one_ne_zero, ↓reduceIte]
          by_cases hc0 : c.val = 0 <;> simp [hc0]
        · simp only [X, Set.mem_ofPred_eq, enterT, exitT, Fin.val_two, OfNat.ofNat_ne_zero,
            OfNat.ofNat_ne_one, ↓reduceIte]
          by_cases hc0 : c.val = 0
          · simp only [hc0, ↓reduceIte, zero_mul, zero_add] at htlt ⊢
            refine ⟨le_rfl, le_min (by dsimp [B]; omega) (by omega)⟩
          · simp only [hc0, ↓reduceIte]
            refine ⟨le_rfl, le_min (by dsimp [B]; nlinarith) (by omega)⟩
      have hcross : ∀ (c₁ c₂ : Fin n) (r₁ r₂ : Fin k), c₂.val = (c₁.val + 1) % n →
          ∃ t : Fin m, (c₁, r₁, (2 : Fin 3)) ∈ X t ∧ (c₂, r₂, (0 : Fin 3)) ∈ X t := by
        intro c₁ c₂ r₁ r₂ hstep
        have hr1 := r₁.isLt; have hc1 := c₁.isLt
        by_cases hlast : c₁.val + 1 = n
        · have hc20 : c₂.val = 0 := by rw [hstep, hlast, Nat.mod_self]
          refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
          · simp only [X, Set.mem_ofPred_eq, enterT, exitT, Fin.val_two, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte]
            by_cases hc0 : c₁.val = 0
            · simp only [hc0, ↓reduceIte]
              have hn1' : n = 1 := by omega
              have hlt : 2 * r₁.val + 2 < m := by dsimp [m, B]; nlinarith
              have h1 : 2 * r₁.val + 2 ≤ m - 1 := by omega
              have h2 : min B (m - 1) = m - 1 :=
                min_eq_right (by have : m = B := by dsimp [m]; rw [hn1', one_mul]
                                 omega)
              exact ⟨h1, by rw [h2]⟩
            · simp only [hc0, ↓reduceIte]
              have hlt : c₁.val * B + 2 * r₁.val + 2 < m := by
                have hstep : (c₁.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by omega)
                dsimp [m, B] at hstep ⊢; nlinarith
              have h1 : c₁.val * B + 2 * r₁.val + 2 ≤ m - 1 := by omega
              have h2 : min ((c₁.val + 1) * B) (m - 1) = m - 1 :=
                min_eq_right (by dsimp [m]; rw [hlast]; omega)
              exact ⟨h1, by rw [h2]⟩
          · simp [X, enterT, exitT, hc20]
            omega
        · have hc2 : c₂.val = c₁.val + 1 := by rw [hstep, Nat.mod_eq_of_lt (by omega)]
          have hc2_ne0 : c₂.val ≠ 0 := by omega
          have htlt : (c₁.val + 1) * B < m := by
            have : c₁.val + 2 ≤ n := by omega
            dsimp [m, B]; nlinarith
          refine ⟨⟨(c₁.val + 1) * B, htlt⟩, ?_, ?_⟩
          · simp only [X, Set.mem_ofPred_eq, enterT, exitT, Fin.val_two, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte]
            by_cases hc0 : c₁.val = 0
            · simp only [hc0, ↓reduceIte, zero_add, one_mul] at htlt ⊢
              exact ⟨by dsimp [B]; omega, le_min le_rfl (by omega)⟩
            · simp only [hc0, ↓reduceIte]
              exact ⟨by dsimp [B]; nlinarith, le_min le_rfl (by omega)⟩
          · simp only [X, Set.mem_ofPred_eq, enterT, exitT, hc2]
            have hne' : c₁.val + 1 ≠ 0 := by omega
            simp only [hne', ↓reduceIte, Fin.val_zero]
            exact ⟨le_rfl, by dsimp [B]; omega⟩
      intro ⟨c₁, r₁, j₁⟩ ⟨c₂, r₂, j₂⟩ hadj
      rcases hadj with ⟨rfl, rfl, h3⟩ | ⟨hstep, hj1, hj2⟩ | ⟨hstep, hj2, hj1⟩
      · rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · have h1 : j₁ = 0 := Fin.ext a; have h2 : j₂ = 1 := Fin.ext b
          subst h1; subst h2; exact hint01 c₁ r₁
        · have h1 : j₁ = 1 := Fin.ext a; have h2 : j₂ = 0 := Fin.ext b
          subst h1; subst h2
          obtain ⟨t, ht1, ht2⟩ := hint01 c₁ r₁; exact ⟨t, ht2, ht1⟩
        · have h1 : j₁ = 1 := Fin.ext a; have h2 : j₂ = 2 := Fin.ext b
          subst h1; subst h2; exact hint12 c₁ r₁
        · have h1 : j₁ = 2 := Fin.ext a; have h2 : j₂ = 1 := Fin.ext b
          subst h1; subst h2
          obtain ⟨t, ht1, ht2⟩ := hint12 c₁ r₁; exact ⟨t, ht2, ht1⟩
      · have h1 : j₁ = 2 := Fin.ext hj1; have h2 : j₂ = 0 := Fin.ext hj2
        subst h1; subst h2; exact hcross c₁ c₂ r₁ r₂ hstep
      · have h1 : j₁ = 0 := Fin.ext hj1; have h2 : j₂ = 2 := Fin.ext hj2
        subst h1; subst h2
        obtain ⟨t, ht1, ht2⟩ := hcross c₂ c₁ r₂ r₁ hstep; exact ⟨t, ht2, ht1⟩
    · -- Bag interpolation
      intro t₁ t₂ t₃ h12 h23 v ⟨hv1, hv3⟩
      exact ⟨hv1.1.trans (Fin.le_def.mp h12), (Fin.le_def.mp h23).trans hv3.2⟩
    · -- Bag size bound: `(X t).ncard ≤ 3 * k + 1`!
      refine ⟨Set.toFinite (X t), ?_⟩
      rw [Set.ncard_eq_toFinset_card' (X t)]
      set S := (X t).toFinset
      set q := t.val / B
      set s := t.val % B
      have ht_eq : t.val = q * B + s := by
        have hdm := Nat.div_add_mod t.val B
        rw [mul_comm] at hdm; exact hdm.symm
      have hs_lt : s < B := Nat.mod_lt t.val (by omega)
      have hq_lt : q < n := by
        have := t.isLt; dsimp only [m] at this
        exact Nat.div_lt_of_lt_mul (by linarith)
      by_cases hs0 : s = 0
      · -- Boundary bag `t = q * B`: only vertices in `V_0^L ∪ V_{q-1}^R ∪ V_q^L` (`≤ 3k`)!
        let A₀ : Finset (TSPVertex n k) :=
          Finset.univ.image fun r : Fin k => (⟨0, by omega⟩, r, (0 : Fin 3))
        let A₁ : Finset (TSPVertex n k) :=
          if hq0 : q = 0 then ∅
          else Finset.univ.image fun r : Fin k => (⟨q - 1, by omega⟩, r, (2 : Fin 3))
        let A₂ : Finset (TSPVertex n k) :=
          Finset.univ.image fun r : Fin k => (⟨q, hq_lt⟩, r, (0 : Fin 3))
        have hS_sub : S ⊆ A₀ ∪ A₁ ∪ A₂ := by
          intro ⟨c, r, j⟩ hv
          simp only [S, Set.mem_toFinset, X, Set.mem_ofPred_eq] at hv
          obtain ⟨hen, hex⟩ := hv
          rw [ht_eq, hs0, add_zero] at hen hex
          have hr := r.isLt; have hj := j.isLt
          by_cases hc0 : c.val = 0
          · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
            match h : j.val with
            | 0 =>
              have hj0 : j = 0 := Fin.ext h; have hc' : c = ⟨0, by omega⟩ := Fin.ext hc0
              rw [hj0, hc']
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
            | 1 =>
              simp only [h, one_ne_zero, ↓reduceIte] at hen hex
              have : q * B = 0 ∨ B ≤ q * B := by
                by_cases hq0 : q = 0
                · left; simp [hq0]
                · right; exact Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hq0)
              have hltB : 2 * r.val + 2 ≤ B := by dsimp [B]; omega
              omega
            | 2 =>
              simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hen hex
              have hq1 : q = 1 := by
                have hle : q * B ≤ B := hex.trans (min_le_left _ _)
                have hgt : 0 < q * B := by omega
                have hq_pos : 1 ≤ q := by
                  by_contra h0; push Not at h0
                  have hqz : q = 0 := Nat.lt_one_iff.mp h0
                  simp [hqz] at hgt
                have hq_le1 : q ≤ 1 := by
                  by_contra h2; push Not at h2
                  have : 2 * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
                  omega
                omega
              have hqne0 : q ≠ 0 := by omega
              have hc' : c = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hj2 : j = 2 := Fin.ext h
              rw [hc', hj2]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
                simp only [A₁, hqne0, ↓reduceDIte]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ r)))
            | _ + 3 => omega
          · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
            match h : j.val with
            | 0 =>
              simp only [h, ↓reduceIte] at hen hex
              have hcq : c.val = q := by
                have h1 : c.val ≤ q := by
                  by_contra hgt; push Not at hgt
                  have : (q + 1) * B ≤ c.val * B := Nat.mul_le_mul_right B (by omega)
                  nlinarith
                have h2 : q ≤ c.val := by
                  by_contra hlt; push Not at hlt
                  have : (c.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
                  dsimp [B] at this hen hex; nlinarith
                omega
              have hc' : c = ⟨q, hq_lt⟩ := Fin.ext hcq
              have hj0 : j = 0 := Fin.ext h
              rw [hc', hj0]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
            | 1 =>
              simp only [h, one_ne_zero, ↓reduceIte] at hen hex
              exfalso
              have h1 : c.val < q := by
                by_contra hge; push Not at hge
                have : q * B ≤ c.val * B := Nat.mul_le_mul_right B (by omega)
                omega
              have h2 : (c.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
              dsimp [B] at h2 hen hex; nlinarith
            | 2 =>
              simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hen hex
              have hle : q * B ≤ (c.val + 1) * B := hex.trans (min_le_left _ _)
              have h1 : c.val < q := by
                by_contra hge; push Not at hge
                have : q * B ≤ c.val * B := Nat.mul_le_mul_right B (by omega)
                omega
              have h2 : q ≤ c.val + 1 := Nat.le_of_mul_le_mul_right hle (by omega)
              have hqne0 : q ≠ 0 := by omega
              have hc' : c = ⟨q - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hj2 : j = 2 := Fin.ext h
              rw [hc', hj2]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
                simp only [A₁, hqne0, ↓reduceDIte]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ r)))
            | _ + 3 => omega
        have hA₀ : A₀.card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have hA₁ : A₁.card ≤ k := by
          dsimp only [A₁]; split_ifs
          · simp
          · exact Finset.card_image_le.trans (by simp)
        have hA₂ : A₂.card ≤ k :=
          Finset.card_image_le.trans (by simp)
        calc S.card ≤ (A₀ ∪ A₁ ∪ A₂).card := Finset.card_le_card hS_sub
          _ ≤ (A₀ ∪ A₁).card + A₂.card := Finset.card_union_le _ _
          _ ≤ A₀.card + A₁.card + A₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 3 * k + 1 := by omega
      · -- Interior bag `t = q * B + s` with `1 ≤ s < 2k + 1`:
        -- Only `V_0^L` (`k` vertices) plus column `q` (`≤ k + 1` vertices: one per `r`, plus one
        -- extra vertex at `r* = (s - 1) / 2`)!
        let A₀ : Finset (TSPVertex n k) :=
          Finset.univ.image fun r : Fin k => (⟨0, by omega⟩, r, (0 : Fin 3))
        let Sq : Finset (TSPVertex n k) :=
          S.filter fun v => v.1.val = q ∧ ¬ (v.1.val = 0 ∧ v.2.2.val = 0)
        have hS_sub : S ⊆ A₀ ∪ Sq := by
          intro ⟨c, r, j⟩ hv
          by_cases hc0j0 : c.val = 0 ∧ j.val = 0
          · have hc' : c = ⟨0, by omega⟩ := Fin.ext hc0j0.1
            have hj' : j = 0 := Fin.ext hc0j0.2
            rw [hc', hj']
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, ?_, hc0j0⟩)
            simp only [S, Set.mem_toFinset, X, Set.mem_ofPred_eq] at hv
            obtain ⟨hen, hex⟩ := hv
            rw [ht_eq] at hen hex
            have hr := r.isLt; have hj := j.isLt
            by_cases hc0 : c.val = 0
            · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
              match h : j.val with
              | 0 => exact absurd ⟨hc0, h⟩ hc0j0
              | 1 =>
                simp only [h, one_ne_zero, ↓reduceIte] at hen hex
                have hq0 : q = 0 := by
                  by_contra hne
                  have : B ≤ q * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hne)
                  have hltB : 2 * r.val + 2 ≤ B := by dsimp [B]; omega
                  omega
                dsimp only; omega
              | 2 =>
                simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hen hex
                have hle : q * B + s ≤ B := hex.trans (min_le_left _ _)
                have hq0 : q = 0 := by
                  by_contra hne
                  have : B ≤ q * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hne)
                  omega
                dsimp only; omega
              | _ + 3 => omega
            · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
              have hle_cq : c.val ≤ q := by
                by_contra hgt; push Not at hgt
                have h1 : (q + 1) * B ≤ c.val * B := Nat.mul_le_mul_right B (by omega)
                have h2 : c.val * B ≤ enterT (c, r, j) := by
                  simp only [enterT, hc0, ↓reduceIte]
                  split_ifs <;> omega
                simp only [enterT, hc0, ↓reduceIte] at h2
                dsimp [B] at h1; nlinarith
              have hle_qc : q ≤ c.val := by
                by_contra hlt; push Not at hlt
                have h1 : (c.val + 1) * B ≤ q * B := Nat.mul_le_mul_right B (by omega)
                have h2 : exitT (c, r, j) ≤ (c.val + 1) * B := by
                  simp only [exitT, hc0, ↓reduceIte]
                  split_ifs
                  · dsimp [B]; nlinarith
                  · dsimp [B]; nlinarith
                  · exact min_le_left _ _
                simp only [exitT, hc0, ↓reduceIte] at h2
                omega
              dsimp only; omega
        -- Count `Sq` by fibers over `r : Fin k`: `≤ 1` except at `r = (s - 1) / 2`.
        have hSq_card : Sq.card = ∑ r : Fin k, (Sq.filter fun v => v.2.1 = r).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext v; simp
          · intro r₁ _ r₂ _ hne
            change _root_.Disjoint _ _; rw [Finset.disjoint_left]
            intro v h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hfib_le : ∀ r : Fin k,
            (Sq.filter fun v => v.2.1 = r).card ≤ 1 + if (s - 1) / 2 = r.val then 1 else 0 := by
          intro r
          have hsub_j : (Sq.filter fun v => v.2.1 = r).image (fun v => v.2.2) ⊆
              if (s - 1) / 2 = r.val then
                if s = 2 * r.val + 1 then {(0 : Fin 3), 1} else {1, 2}
              else if s < 2 * r.val + 1 then {0} else {2} := by
            intro j₀ hj₀
            rw [Finset.mem_image] at hj₀
            obtain ⟨⟨c, r', j⟩, hv, rfl⟩ := hj₀
            simp only [Finset.mem_filter, Sq, S, Set.mem_toFinset, X, Set.mem_ofPred_eq] at hv
            obtain ⟨⟨⟨hen, hex⟩, hcq, hnot00⟩, rfl⟩ := hv
            rw [ht_eq] at hen hex
            have hj_range : (j = 0 ∧ s ≤ 2 * r'.val + 1) ∨
                (j = 1 ∧ (s = 2 * r'.val + 1 ∨ s = 2 * r'.val + 2)) ∨
                (j = 2 ∧ 2 * r'.val + 2 ≤ s) := by
              have hjlt := j.isLt
              by_cases hc0 : c.val = 0
              · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
                rw [hc0] at hcq
                have hq0 : q = 0 := hcq.symm
                rw [hq0, zero_mul, zero_add] at hen hex
                match h : j.val with
                | 0 => exact absurd ⟨hc0, h⟩ hnot00
                | 1 =>
                  simp only [h, one_ne_zero, ↓reduceIte] at hen hex
                  right; left; exact ⟨Fin.ext h, by omega⟩
                | 2 =>
                  simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hen hex
                  right; right; exact ⟨Fin.ext h, by omega⟩
                | _ + 3 => omega
              · simp only [enterT, exitT, hc0, ↓reduceIte] at hen hex
                rw [hcq] at hen hex
                match h : j.val with
                | 0 =>
                  simp only [h, ↓reduceIte] at hen hex
                  left; exact ⟨Fin.ext h, by omega⟩
                | 1 =>
                  simp only [h, one_ne_zero, ↓reduceIte] at hen hex
                  right; left; exact ⟨Fin.ext h, by omega⟩
                | 2 =>
                  simp only [h, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hen hex
                  right; right; exact ⟨Fin.ext h, by omega⟩
                | _ + 3 => omega
            split_ifs with h1 h2 h3
            · rcases hj_range with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hle⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
              · simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
              · omega
            · rcases hj_range with ⟨rfl, hle⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · omega
              · simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
              · simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
            · rcases hj_range with ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, hle⟩
              · simp only [Finset.mem_singleton]
              · omega
              · omega
            · rcases hj_range with ⟨rfl, hle⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
              · omega
              · omega
              · simp only [Finset.mem_singleton]
          have hinj : Set.InjOn (fun v : TSPVertex n k => v.2.2)
              (Sq.filter fun v => v.2.1 = r) := by
            intro v₁ h1 v₂ h2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Sq] at h1 h2
            exact Prod.ext (Fin.ext (h1.1.2.1.trans h2.1.2.1.symm))
              (Prod.ext (h1.2.trans h2.2.symm) heq)
          rw [← Finset.card_image_of_injOn hinj]
          refine (Finset.card_le_card hsub_j).trans ?_
          split_ifs
          · exact Finset.card_le_two
          · exact Finset.card_le_two
          · simp
          · simp
        have hSq_le : Sq.card ≤ k + 1 := by
          rw [hSq_card]
          calc ∑ r : Fin k, (Sq.filter fun v => v.2.1 = r).card
              ≤ ∑ r : Fin k, (1 + if (s - 1) / 2 = r.val then 1 else 0) :=
                Finset.sum_le_sum fun r _ => hfib_le r
            _ = k + (Finset.univ.filter fun r : Fin k => (s - 1) / 2 = r.val).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
            _ ≤ k + 1 := by
                have h1 : (Finset.univ.filter fun r : Fin k => (s - 1) / 2 = r.val).card ≤ 1 := by
                  rw [Finset.card_le_one]
                  intro r₁ h1 r₂ h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Fin.ext (h1.symm.trans h2)
                omega
        have hA₀ : A₀.card ≤ k := Finset.card_image_le.trans (by simp)
        calc S.card ≤ (A₀ ∪ Sq).card := Finset.card_le_card hS_sub
          _ ≤ A₀.card + Sq.card := Finset.card_union_le _ _
          _ ≤ 3 * k + 1 := by omega

/-! ### Edge Substitution Reduction and Lemma 5.3 (`lem:tc_tsp`) -/

/-- Edge substitution map from undirected edges of $\bar{G}_{n, k}$ to directed edges of $G_{n, k}$
(`tsp.tex:159–163`): cross-layer edges `{v_{c, r₁, +1}, v_{(c+1)%n, r₂, -1}}` map to
`some (v_{c, r₁}, v_{(c+1)%n, r₂})`, while internal path edges (and all other pairs) map to `none`
(constant `0`). -/
def tspSubstEdge (n k : ℕ) (e : Sym2 (TSPVertex n k)) :
    Option (DTSPVertex n k × DTSPVertex n k) :=
  Sym2.lift ⟨fun u v =>
    if u.2.2.val = 2 ∧ v.2.2.val = 0 ∧ v.1.val = (u.1.val + 1) % n then
      some ((u.1, u.2.1), (v.1, v.2.1))
    else if v.2.2.val = 2 ∧ u.2.2.val = 0 ∧ u.1.val = (v.1.val + 1) % n then
      some ((v.1, v.2.1), (u.1, u.2.1))
    else none,
    fun u v => by
      dsimp only
      split_ifs <;> first | rfl | omega⟩ e

private lemma tspSubstEdge_cross {n k : ℕ} (c₁ c₂ : Fin n) (r₁ r₂ : Fin k)
    (h : c₂.val = (c₁.val + 1) % n) :
    tspSubstEdge n k s((c₁, r₁, (2 : Fin 3)), (c₂, r₂, (0 : Fin 3))) =
      some ((c₁, r₁), (c₂, r₂)) := by
  simp [tspSubstEdge, h]

private lemma tspSubstEdge_internal01 {n k : ℕ} (c : Fin n) (r : Fin k) :
    tspSubstEdge n k s((c, r, (0 : Fin 3)), (c, r, (1 : Fin 3))) = none := by
  simp [tspSubstEdge]

private lemma tspSubstEdge_internal12 {n k : ℕ} (c : Fin n) (r : Fin k) :
    tspSubstEdge n k s((c, r, (1 : Fin 3)), (c, r, (2 : Fin 3))) = none := by
  simp [tspSubstEdge]

/-- Lift a directed Hamiltonian cycle `π` of $G_{n, k}$ to an undirected Hamiltonian cycle of
$\bar{G}_{n, k}$ traversing every gadget `(c, r, 0) → (c, r, 1) → (c, r, 2) → (π(c, r), 0)`. -/
private def liftDirCycle {n k : ℕ} (π : Perm (DTSPVertex n k)) : Perm (TSPVertex n k) where
  toFun v :=
    match v.2.2.val with
    | 0 => (v.1, v.2.1, 1)
    | 1 => (v.1, v.2.1, 2)
    | _ => ((π (v.1, v.2.1)).1, (π (v.1, v.2.1)).2, 0)
  invFun v :=
    match v.2.2.val with
    | 0 => ((π⁻¹ (v.1, v.2.1)).1, (π⁻¹ (v.1, v.2.1)).2, 2)
    | 1 => (v.1, v.2.1, 0)
    | _ => (v.1, v.2.1, 1)
  left_inv v := by
    rcases v with ⟨c, r, ⟨j, hj⟩⟩
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      change ((π⁻¹ (π (c, r))).1, (π⁻¹ (π (c, r))).2, (2 : Fin 3)) = (c, r, 2)
      rw [perm_inv_apply]
    | _ + 3 => omega
  right_inv v := by
    rcases v with ⟨c, r, ⟨j, hj⟩⟩
    match j with
    | 0 =>
      change ((π (π⁻¹ (c, r))).1, (π (π⁻¹ (c, r))).2, (0 : Fin 3)) = (c, r, 0)
      rw [perm_apply_inv]
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega

private lemma liftDirCycle_isUndirHamCycle {n k : ℕ} {π : Perm (DTSPVertex n k)}
    (hπ : IsDirHamCycle (dtspGraph n k) π) :
    IsUndirHamCycle (tspGraph n k) (liftDirCycle π) := by
  set σ := liftDirCycle π
  have hcube : ∀ u : DTSPVertex n k, (σ ^ 3) (u.1, u.2, 0) = ((π u).1, (π u).2, 0) := by
    intro ⟨c, r⟩; rfl
  have hzpow3 : ∀ (z : ℤ) (u : DTSPVertex n k),
      (σ ^ (3 * z)) (u.1, u.2, 0) = (((π ^ z) u).1, ((π ^ z) u).2, 0) := by
    intro z
    induction z using Int.induction_on with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      rw [mul_add, mul_one, add_comm (3 * (m : ℤ)) 3, zpow_add, add_comm (m : ℤ) 1, zpow_one_add]
      change (σ ^ (3 : ℤ)) ((σ ^ (3 * (m : ℤ))) (u.1, u.2, 0)) = _
      rw [ih u, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, hcube]; rfl
    | pred m ih =>
      intro u
      rw [show (3 : ℤ) * (-(m : ℤ) - 1) = -3 + 3 * -(m : ℤ) by ring, zpow_add,
        show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
      change (σ ^ (-3 : ℤ)) ((σ ^ (3 * -(m : ℤ))) (u.1, u.2, 0)) = _
      rw [ih u, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      apply (σ ^ 3).injective
      rw [perm_apply_inv, hcube, Equiv.Perm.mul_apply, perm_apply_inv]
  refine ⟨?_, ?_⟩
  · have hreach0 : ∀ v : TSPVertex n k, σ.SameCycle (v.1, v.2.1, 0) v := by
      intro ⟨c, r, ⟨j, hj⟩⟩
      match j with
      | 0 => exact Equiv.Perm.SameCycle.rfl
      | 1 => exact ⟨1, rfl⟩
      | 2 => exact ⟨2, rfl⟩
      | _ + 3 => omega
    intro u v
    obtain ⟨z, hz⟩ := hπ.1 (u.1, u.2.1) (v.1, v.2.1)
    have h0 : σ.SameCycle (u.1, u.2.1, 0) (v.1, v.2.1, 0) :=
      ⟨3 * z, by rw [hzpow3 z (u.1, u.2.1), hz]⟩
    exact (hreach0 u).symm.trans (h0.trans (hreach0 v))
  · intro ⟨c, r, ⟨j, hj⟩⟩
    match j with
    | 0 => left; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | 1 => left; exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | 2 => right; left; exact ⟨hπ.2 (c, r), rfl, rfl⟩
    | _ + 3 => omega

/-- Valuation pullback along `tspSubstEdge`: cross edges get `v d`, internal/other edges get `0`. -/
private def pullVal {n k : ℕ} (v : DTSPVertex n k × DTSPVertex n k → ℝ) :
    Sym2 (TSPVertex n k) → ℝ := fun e =>
  match tspSubstEdge n k e with
  | some d => v d
  | none => 0

private lemma eval_liftDirCycle {n k : ℕ}
    {π : Perm (DTSPVertex n k)} (hπ : IsDirHamCycle (dtspGraph n k) π)
    (v : DTSPVertex n k × DTSPVertex n k → ℝ) :
    evalMonomial (finsetMonomial (undirPermEdgeSet (liftDirCycle π))) (pullVal v) =
      evalMonomial (finsetMonomial (permEdgeSet π)) v := by
  classical
  rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial]
  set σ := liftDirCycle π
  -- All edges `s(u, σ u)` are distinct (`3nk ≥ 3` vertices, or even directly by 3rd coord + `π`!).
  have hinj_edge : Function.Injective (fun u : TSPVertex n k => s(u, σ u)) := by
    intro u₁ u₂ heq
    have hcases := Sym2.eq_iff.mp heq
    rcases hcases with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · -- `u₁ = σ u₂` and `u₂ = σ u₁` contradicts `σ` advancing `j` by `+1 mod 3`.
      exfalso
      rcases u₁ with ⟨c₁, r₁, ⟨j₁, hj₁⟩⟩
      rcases u₂ with ⟨c₂, r₂, ⟨j₂, hj₂⟩⟩
      have h1j := congrArg (fun p : TSPVertex n k => p.2.2.val) h1
      have h2j := congrArg (fun p : TSPVertex n k => p.2.2.val) h2
      match j₁, j₂ with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        simp [σ, liftDirCycle] at h1j h2j
      | _ + 3, _ | _, _ + 3 => omega
  have hsum1 : ∑ x ∈ undirPermEdgeSet σ, pullVal v x =
    ∑ u : TSPVertex n k, pullVal v s(u, σ u) := by
    rw [undirPermEdgeSet]
    convert Finset.sum_image (fun _ _ _ _ h => hinj_edge h)
  have hsum2 : ∑ x ∈ permEdgeSet π, v x = ∑ u : DTSPVertex n k, v (u, π u) := by
    have hpe : permEdgeSet π = Finset.univ.image fun u : DTSPVertex n k => (u, π u) := by
      ext ⟨a, b⟩
      simp only [mem_permEdgeSet, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, rfl, h⟩
      · rintro ⟨u, rfl, rfl⟩; rfl
    rw [hpe]
    exact Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)
  rw [hsum1, hsum2]
  -- Split `∑ u : Fin n × Fin k × Fin 3` into `j = 0, 1, 2`!
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_three]
  have h0 : pullVal v s((c, r, 0), σ (c, r, 0)) = 0 := by
    change pullVal v s((c, r, 0), (c, r, 1)) = 0
    simp [pullVal, tspSubstEdge_internal01]
  have h1 : pullVal v s((c, r, 1), σ (c, r, 1)) = 0 := by
    change pullVal v s((c, r, 1), (c, r, 2)) = 0
    simp [pullVal, tspSubstEdge_internal12]
  have h2 : pullVal v s((c, r, 2), σ (c, r, 2)) = v ((c, r), π (c, r)) := by
    change pullVal v s((c, r, 2), ((π (c, r)).1, (π (c, r)).2, 0)) = _
    simp [pullVal, tspSubstEdge_cross c (π (c, r)).1 r (π (c, r)).2 (hπ.2 (c, r))]
  rw [h0, h1, h2, zero_add, zero_add]

/-- Every undirected Hamiltonian cycle of $\bar{G}_{n, k}$ (for $n \ge 2, k \ge 1$) has the same
edge set as `liftDirCycle π` for some directed Hamiltonian cycle `π` of $G_{n, k}$. -/
private lemma exists_liftDirCycle_of_isUndirHamCycle {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    {σ : Perm (TSPVertex n k)} (hσ : IsUndirHamCycle (tspGraph n k) σ) :
    ∃ π : Perm (DTSPVertex n k),
      IsDirHamCycle (dtspGraph n k) π ∧
      undirPermEdgeSet σ = undirPermEdgeSet (liftDirCycle π) := by
  -- Note `Fintype.card (TSPVertex n k) = 3 * n * k ≥ 6`, so `σ u ≠ σ⁻¹ u` for every `u`!
  have hne_inv : ∀ u : TSPVertex n k, σ u ≠ σ⁻¹ u := by
    intro u heq
    have hsq : (σ ^ 2) u = u := by
      rw [sq]
      change σ (σ u) = u
      rw [heq, perm_apply_inv]
    -- Every `v` has `v = (σ ^ z) u ∈ {u, σ u}`, contradicting `card ≥ 6`!
    have hsub : (Finset.univ : Finset (TSPVertex n k)) ⊆ {u, σ u} := by
      intro v _
      obtain ⟨z, rfl⟩ := hσ.1 u v
      have hpow : ∀ z' : ℤ, (σ ^ z') u = if z' % 2 = 0 then u else σ u := by
        intro z'
        induction z' using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_one_add]
          change σ ((σ ^ (m : ℤ)) u) = _
          rw [ih]
          split_ifs with h1 h2
          · omega
          · rfl
          · exact hsq
          · omega
        | pred m ih =>
          rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
          change σ⁻¹ ((σ ^ (-(m : ℤ))) u) = _
          rw [ih]
          split_ifs with h1 h2
          · omega
          · exact heq.symm
          · exact perm_inv_apply σ u
          · omega
      rw [hpow z]
      split_ifs <;> simp
    have hc := Finset.card_le_card hsub
    have hc2 : ({u, σ u} : Finset (TSPVertex n k)).card ≤ 2 := Finset.card_le_two
    have hc6 : 6 ≤ (Finset.univ : Finset (TSPVertex n k)).card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      nlinarith
    omega
  -- At any middle vertex `(c, r, 1)`, its only neighbors are `(c, r, 0)` and `(c, r, 2)`.
  have hmid_nb : ∀ (c : Fin n) (r : Fin k) (w : TSPVertex n k),
      (tspGraph n k).Adj (c, r, 1) w → w = (c, r, 0) ∨ w = (c, r, 2) := by
    intro c r ⟨c', r', j'⟩ hadj
    rcases hadj with ⟨rfl, rfl, h3⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
    · rcases h3 with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b⟩ | ⟨a, _⟩
      · simp at a
      · left; exact Prod.ext rfl (Prod.ext rfl (Fin.ext b))
      · right; exact Prod.ext rfl (Prod.ext rfl (Fin.ext b))
      · simp at a
    · simp at h1
    · simp at h1
  -- So for every `(c, r)`, EITHER `σ` goes `0 → 1 → 2` (forward) OR `2 → 1 → 0` (backward)!
  have hmid_dir : ∀ (c : Fin n) (r : Fin k),
      (σ (c, r, 0) = (c, r, 1) ∧ σ (c, r, 1) = (c, r, 2)) ∨
      (σ (c, r, 2) = (c, r, 1) ∧ σ (c, r, 1) = (c, r, 0)) := by
    intro c r
    have h1 := hmid_nb c r (σ (c, r, 1)) (hσ.2 (c, r, 1))
    have h2 := hmid_nb c r (σ⁻¹ (c, r, 1)) ((by
      have := hσ.2 (σ⁻¹ (c, r, 1)); rwa [perm_apply_inv] at this :
      (tspGraph n k).Adj (σ⁻¹ (c, r, 1)) (c, r, 1)).symm)
    have hne := hne_inv (c, r, 1)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · right
      exact ⟨by rw [← h2, perm_apply_inv], h1⟩
    · left
      exact ⟨by rw [← h2, perm_apply_inv], h1⟩
    · exact absurd (h1.trans h2.symm) hne
  -- If an oriented Hamiltonian cycle `τ` is forward at one `(c₀, r₀)`, it is forward everywhere.
  -- then `τ` is forward at EVERY `(c, r)`!
  have hall_fwd : ∀ (τ : Perm (TSPVertex n k)), IsUndirHamCycle (tspGraph n k) τ →
      (∀ c r, (τ (c, r, 0) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 2)) ∨
              (τ (c, r, 2) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 0))) →
      (∃ c₀ r₀, τ (c₀, r₀, 1) = (c₀, r₀, 2)) →
      ∀ c r, τ (c, r, 0) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 2) ∧
        (τ (c, r, 2)).2.2 = 0 ∧ (τ (c, r, 2)).1.val = (c.val + 1) % n := by
    intro τ hτ hdir ⟨c₀, r₀, hc₀⟩
    -- Define the `τ`-invariant forward set `Fwd := {v | (v.1, v.2.1) is forward}`!
    let Fwd : Set (TSPVertex n k) := {v | τ (v.1, v.2.1, 1) = (v.1, v.2.1, 2)}
    have hstep_fwd : ∀ v ∈ Fwd, τ v ∈ Fwd := by
      intro ⟨c, r, ⟨j, hj⟩⟩ hv
      have hcr : τ (c, r, 0) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 2) :=
        (hdir c r).resolve_right fun h => by
          have := hv.symm.trans h.2; simp at this
      match j with
      | 0 => change τ (c, r, 0) ∈ Fwd; rw [hcr.1]; exact hv
      | 1 => change τ (c, r, 1) ∈ Fwd; rw [hcr.2]; exact hv
      | 2 =>
        -- `τ (c, r, 2)` cannot be `(c, r, 1)` (since `τ (c, r, 0) = (c, r, 1)` and `0 ≠ 2`), so it
        -- must be a cross-neighbor `(c', r', 0)` with `c' = (c + 1) % n`!
        have hadj := hτ.2 (c, r, 2)
        have hne1 : τ (c, r, 2) ≠ (c, r, 1) := fun h => by
          have := τ.injective (h.trans hcr.1.symm); simp at this
        have hcross_v : (τ (c, r, 2)).2.2.val = 0 := by
          rcases hadj with ⟨hc', hr', h3⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩
          · rcases h3 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩
            · simp at a
            · simp at a
            · simp at a
            · exfalso
              exact hne1 (Prod.ext hc'.symm (Prod.ext hr'.symm (Fin.ext b)))
          · exact h0
          · simp at h0
        set w := τ (c, r, 2)
        -- If `(w.1, w.2.1)` were backward, `τ (w.1, w.2.1, 1) = (w.1, w.2.1, 0) = w = τ (c, r, 2)`,
        -- contradicting injectivity of `τ` (`1 ≠ 2`)!
        have hw_eq : (w.1, w.2.1, (0 : Fin 3)) = w :=
          Prod.ext rfl (Prod.ext rfl (Fin.ext hcross_v.symm))
        rcases hdir w.1 w.2.1 with hf | hb
        · exact hf.2
        · exfalso
          have := τ.injective (hb.2.trans hw_eq)
          have hj12 := congrArg (fun p : TSPVertex n k => p.2.2.val) this
          simp at hj12
      | _ + 3 => omega
    have hstep_bwd : ∀ v ∈ Fwd, τ⁻¹ v ∈ Fwd := by
      -- Since `Fwd` is finite (subtype of finite type) and `τ` maps `Fwd` injectively into `Fwd`,
      -- `τ` is surjective on `Fwd`!
      have hcard : (Finset.univ.filter fun v => v ∈ Fwd).image τ =
          Finset.univ.filter fun v => v ∈ Fwd := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          rw [Finset.mem_image] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep_fwd v (Finset.mem_filter.mp hv).2⟩
        · rw [Finset.card_image_of_injective _ τ.injective]
      intro v hv
      have hmem : v ∈ (Finset.univ.filter fun v => v ∈ Fwd).image τ := by
        rw [hcard]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨u, hu, rfl⟩ := hmem
      rw [perm_inv_apply]
      exact (Finset.mem_filter.mp hu).2
    have hall : ∀ v : TSPVertex n k, v ∈ Fwd := by
      intro v
      obtain ⟨z, rfl⟩ := hτ.1 (c₀, r₀, 1) v
      induction z using Int.induction_on with
      | zero => exact hc₀
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_one_add]
        exact hstep_fwd _ ih
      | pred m ih =>
        rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
        exact hstep_bwd _ ih
    intro c r
    have hv : τ (c, r, 1) = (c, r, 2) := hall (c, r, 1)
    have hcr : τ (c, r, 0) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 2) :=
      (hdir c r).resolve_right fun h => by have := hv.symm.trans h.2; simp at this
    have hadj := hτ.2 (c, r, 2)
    have hne1 : τ (c, r, 2) ≠ (c, r, 1) := fun h => by
      have := τ.injective (h.trans hcr.1.symm); simp at this
    rcases hadj with ⟨hc', hr', h3⟩ | ⟨hstep, _, h0⟩ | ⟨_, _, h0⟩
    · exfalso
      rcases h3 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, b⟩
      · simp at a
      · simp at a
      · simp at a
      · exact hne1 (Prod.ext hc'.symm (Prod.ext hr'.symm (Fin.ext b)))
    · exact ⟨hcr.1, hcr.2, Fin.ext h0, hstep⟩
    · simp at h0
  -- Apply `hall_fwd` either to `σ` or to `σ⁻¹`!
  let c₀ : Fin n := ⟨0, by omega⟩
  let r₀ : Fin k := ⟨0, by omega⟩
  have hex_fwd : ∃ τ : Perm (TSPVertex n k),
      IsUndirHamCycle (tspGraph n k) τ ∧
      undirPermEdgeSet σ = undirPermEdgeSet τ ∧
      ∀ c r, τ (c, r, 0) = (c, r, 1) ∧ τ (c, r, 1) = (c, r, 2) ∧
        (τ (c, r, 2)).2.2 = 0 ∧ (τ (c, r, 2)).1.val = (c.val + 1) % n := by
    rcases hmid_dir c₀ r₀ with hf | hb
    · exact ⟨σ, hσ, rfl, hall_fwd σ hσ hmid_dir ⟨c₀, r₀, hf.2⟩⟩
    · have hσinv : IsUndirHamCycle (tspGraph n k) σ⁻¹ := by
        refine ⟨fun u v => ?_, fun u => ?_⟩
        · obtain ⟨z, hz⟩ := hσ.1 u v
          exact ⟨-z, by simpa [inv_zpow] using hz⟩
        · exact (by simpa [perm_apply_inv] using hσ.2 (σ⁻¹ u) :
            (tspGraph n k).Adj (σ⁻¹ u) u).symm
      have hdir_inv : ∀ c r,
          (σ⁻¹ (c, r, 0) = (c, r, 1) ∧ σ⁻¹ (c, r, 1) = (c, r, 2)) ∨
          (σ⁻¹ (c, r, 2) = (c, r, 1) ∧ σ⁻¹ (c, r, 1) = (c, r, 0)) := by
        intro c r
        rcases hmid_dir c r with ⟨h0, h1⟩ | ⟨h2, h1⟩
        · right; exact ⟨by rw [← h1, perm_inv_apply], by rw [← h0, perm_inv_apply]⟩
        · left; exact ⟨by rw [← h1, perm_inv_apply], by rw [← h2, perm_inv_apply]⟩
      have h0_inv : σ⁻¹ (c₀, r₀, 1) = (c₀, r₀, 2) := by rw [← hb.1, perm_inv_apply]
      exact ⟨σ⁻¹, hσinv, (undirPermEdgeSet_inv σ).symm,
        hall_fwd σ⁻¹ hσinv hdir_inv ⟨c₀, r₀, h0_inv⟩⟩
  obtain ⟨τ, hτ, hedge_eq, hfwd⟩ := hex_fwd
  -- Extract `π : Perm (DTSPVertex n k)` from `τ` and show `τ = liftDirCycle π`!
  let π : Perm (DTSPVertex n k) :=
    { toFun := fun u => ((τ (u.1, u.2, 2)).1, (τ (u.1, u.2, 2)).2.1)
      invFun := fun u => ((τ⁻¹ (u.1, u.2, 0)).1, (τ⁻¹ (u.1, u.2, 0)).2.1)
      left_inv := fun ⟨c, r⟩ => by
        dsimp only
        have h0 : (τ (c, r, 2)).2.2 = 0 := (hfwd c r).2.2.1
        have heq : ((τ (c, r, 2)).1, (τ (c, r, 2)).2.1, (0 : Fin 3)) = τ (c, r, 2) :=
          Prod.ext rfl (Prod.ext rfl h0.symm)
        rw [heq, perm_inv_apply]
      right_inv := fun ⟨c, r⟩ => by
        dsimp only
        set w := τ⁻¹ (c, r, 0) with hw_def
        have hw2 : w.2.2 = 2 := by
          rcases hw : w with ⟨wc, wr, ⟨wj, hwj⟩⟩
          match wj with
          | 0 =>
            exfalso
            have h1 := (hfwd wc wr).1
            have hw' : w = (wc, wr, (0 : Fin 3)) := hw
            have h2 : τ (wc, wr, 0) = (c, r, 0) := by
              rw [← hw', hw_def, perm_apply_inv]
            have := h1.symm.trans h2; simp at this
          | 1 =>
            exfalso
            have h1 := (hfwd wc wr).2.1
            have hw' : w = (wc, wr, (1 : Fin 3)) := hw
            have h2 : τ (wc, wr, 1) = (c, r, 0) := by
              rw [← hw', hw_def, perm_apply_inv]
            have := h1.symm.trans h2; simp at this
          | 2 => rfl
          | _ + 3 => omega
        have heq : (w.1, w.2.1, (2 : Fin 3)) = w := Prod.ext rfl (Prod.ext rfl hw2.symm)
        rw [heq]
        have hinv : τ w = (c, r, 0) := perm_apply_inv τ (c, r, 0)
        rw [hinv] }
  have hτ_eq : τ = liftDirCycle π := by
    apply Equiv.ext
    intro ⟨c, r, ⟨j, hj⟩⟩
    match j with
    | 0 => exact (hfwd c r).1
    | 1 => exact (hfwd c r).2.1
    | 2 =>
      exact Prod.ext rfl (Prod.ext rfl (hfwd c r).2.2.1)
    | _ + 3 => omega
  have hπ_cyc : IsDirHamCycle (dtspGraph n k) π := by
    refine ⟨?_, fun ⟨c, r⟩ => (hfwd c r).2.2.2⟩
    intro u v
    obtain ⟨z, hz⟩ := hτ.1 (u.1, u.2, 0) (v.1, v.2, 0)
    rw [hτ_eq] at hz
    -- Since `(liftDirCycle π)^z` shifts the 3rd coordinate by `z mod 3`, `3 ∣ z`!
    have hthird : ∀ (z' : ℤ) (p : TSPVertex n k),
        (((liftDirCycle π ^ z') p).2.2.val : ℤ) % 3 = ((p.2.2.val : ℤ) + z') % 3 := by
      intro z'
      induction z' using Int.induction_on with
      | zero => intro p; simp
      | succ m ih =>
        intro p
        rw [add_comm (m : ℤ) 1, zpow_one_add]
        set q := (liftDirCycle π ^ (m : ℤ)) p
        have hstep : ((liftDirCycle π q).2.2.val : ℤ) % 3 = ((q.2.2.val : ℤ) + 1) % 3 := by
          rcases q with ⟨_, _, ⟨j, hj⟩⟩
          match j with
          | 0 => rfl
          | 1 => rfl
          | 2 => change (0 : ℤ) % 3 = (2 + 1) % 3; norm_num
          | _ + 3 => omega
        change ((liftDirCycle π q).2.2.val : ℤ) % 3 = _
        rw [hstep, Int.add_emod, ih p, ← Int.add_emod]; congr 1; ring
      | pred m ih =>
        intro p
        rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
        set q := (liftDirCycle π ^ (-(m : ℤ))) p
        have hstep : (((liftDirCycle π)⁻¹ q).2.2.val : ℤ) % 3 = ((q.2.2.val : ℤ) - 1) % 3 := by
          rcases q with ⟨_, _, ⟨j, hj⟩⟩
          match j with
          | 0 => change (2 : ℤ) % 3 = (0 - 1) % 3; norm_num
          | 1 => rfl
          | 2 => rfl
          | _ + 3 => omega
        change (((liftDirCycle π)⁻¹ q).2.2.val : ℤ) % 3 = _
        rw [hstep, show (q.2.2.val : ℤ) - 1 = (q.2.2.val : ℤ) + (-1) by ring, Int.add_emod,
          ih p, ← Int.add_emod]; congr 1; ring
    have hmod := hthird z (u.1, u.2, 0)
    rw [hz] at hmod
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Int.zero_emod] at hmod
    obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hmod.symm
    have hzpow3 : ∀ (q' : ℤ) (w : DTSPVertex n k),
        ((liftDirCycle π) ^ (3 * q')) (w.1, w.2, 0) = (((π ^ q') w).1, ((π ^ q') w).2, 0) := by
      intro q'
      induction q' using Int.induction_on with
      | zero => intro w; simp
      | succ m ih =>
        intro w
        rw [mul_add, mul_one, add_comm (3 * (m : ℤ)) 3, zpow_add, add_comm (m : ℤ) 1, zpow_one_add]
        change ((liftDirCycle π) ^ (3 : ℤ)) (((liftDirCycle π) ^ (3 * (m : ℤ))) (w.1, w.2, 0)) = _
        rw [ih w, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]; rfl
      | pred m ih =>
        intro w
        rw [show (3 : ℤ) * (-(m : ℤ) - 1) = -3 + 3 * -(m : ℤ) by ring, zpow_add,
          show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
        change ((liftDirCycle π) ^ (-3 : ℤ))
          (((liftDirCycle π) ^ (3 * -(m : ℤ))) (w.1, w.2, 0)) = _
        rw [ih w, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
        apply ((liftDirCycle π) ^ 3).injective
        rw [perm_apply_inv]
        have hcube' : ∀ u : DTSPVertex n k,
            ((liftDirCycle π) ^ 3) (u.1, u.2, 0) = ((π u).1, (π u).2, 0) := fun ⟨_, _⟩ => rfl
        rw [hcube', Equiv.Perm.mul_apply, perm_apply_inv]
    rw [hzpow3 q u] at hz
    exact ⟨q, Prod.ext (Prod.mk.inj hz).1 (Prod.mk.inj (Prod.mk.inj hz).2).1⟩
  exact ⟨π, hπ_cyc, hedge_eq.trans (hτ_eq ▸ rfl)⟩

lemma tspPoly_nonempty {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (tspPoly (tspGraph n k)).Nonempty := by
  obtain ⟨m, hm⟩ := dtspPoly_nonempty hn hk
  obtain ⟨π, hπ, _⟩ := mem_dtspPoly.mp hm
  exact ⟨finsetMonomial (undirPermEdgeSet (liftDirCycle π)),
    mem_tspPoly.mpr ⟨liftDirCycle π, liftDirCycle_isUndirHamCycle hπ, rfl⟩⟩

/-- Lemma 5.3 (`lem:tc_tsp`): for every $k \ge 2$ and $n > 3k$, any `(max, +)` tropical circuit
calculating $TSP_{\bar{G}_{n, k}}$ satisfies $C_k \le \tau \cdot 2 k \ln k$. -/
theorem lem_tc_tsp {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k < n)
    (Γbar : TropicalCircuit (Sym2 (TSPVertex n k)))
    (hcalc : Γbar.Calculates (tspPoly (tspGraph n k))
      (tspPoly_nonempty (by omega) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γbar.size : ℝ) * (2 * (k : ℝ) * Real.log k) := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  -- Construct the substituted circuit `Γ` of identical size on `DTSPVertex n k × DTSPVertex n k`!
  let Γ : TropicalCircuit (DTSPVertex n k × DTSPVertex n k) :=
    { size := Γbar.size
      size_pos := Γbar.size_pos
      gate := fun i => match Γbar.gate i with
        | .constZero => .constZero
        | .input e => match tspSubstEdge n k e with
            | some d => .input d
            | none => .constZero
        | .maxGate u w hu hw => .maxGate u w hu hw
        | .addGate u w hu hw => .addGate u w hu hw
      output := Γbar.output }
  have heval : ∀ (v : DTSPVertex n k × DTSPVertex n k → ℝ) (i : Fin Γbar.size),
      Γ.evalNode v i = Γbar.evalNode (pullVal v) i := by
    intro v i
    suffices ∀ (t : ℕ) (j : Fin Γbar.size), j.val = t →
        Γ.evalNode v j = Γbar.evalNode (pullVal v) j from this i.val i rfl
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro j hj
      match h : Γbar.gate j with
      | .constZero =>
        have h' : Γ.gate j = .constZero := by simp [Γ, h]
        rw [Γ.evalNode_constZero _ h', Γbar.evalNode_constZero _ h]
      | .input e =>
        cases he : tspSubstEdge n k e with
        | none =>
          have h' : Γ.gate j = .constZero := by simp [Γ, h, he]
          rw [Γ.evalNode_constZero _ h', Γbar.evalNode_input _ h]
          simp [pullVal, he]
        | some d =>
          have h' : Γ.gate j = .input d := by simp [Γ, h, he]
          rw [Γ.evalNode_input _ h', Γbar.evalNode_input _ h]
          simp [pullVal, he]
      | .maxGate u w hu hw =>
        have h' : Γ.gate j = .maxGate u w hu hw := by simp [Γ, h]
        rw [Γ.evalNode_maxGate _ h', Γbar.evalNode_maxGate _ h,
          ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]
      | .addGate u w hu hw =>
        have h' : Γ.gate j = .addGate u w hu hw := by simp [Γ, h]
        rw [Γ.evalNode_addGate _ h', Γbar.evalNode_addGate _ h,
          ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]
  have hcalc' : Γ.Calculates (dtspPoly (dtspGraph n k)) (dtspPoly_nonempty hn1 hk1) := by
    rw [TropicalCircuit.calculates_iff]
    intro v
    rw [Γ.eval_eq_evalNode_output]
    change Γ.evalNode v Γbar.output = _
    rw [heval v Γbar.output, ← Γbar.eval_eq_evalNode_output]
    rw [TropicalCircuit.calculates_iff.mp hcalc (pullVal v)]
    apply le_antisymm
    · rw [TropicalPoly.evalMax_le_iff]
      intro m hm
      obtain ⟨σ, hσ, rfl⟩ := mem_tspPoly.mp hm
      obtain ⟨π, hπ, hedge⟩ := exists_liftDirCycle_of_isUndirHamCycle hn2 hk1 hσ
      rw [hedge, eval_liftDirCycle hπ v]
      exact TropicalPoly.le_evalMax_of_mem _ (mem_dtspPoly.mpr ⟨π, hπ, rfl⟩)
    · rw [TropicalPoly.evalMax_le_iff]
      intro m hm
      obtain ⟨π, hπ, rfl⟩ := mem_dtspPoly.mp hm
      rw [← eval_liftDirCycle hπ v]
      exact TropicalPoly.le_evalMax_of_mem _
        (mem_tspPoly.mpr ⟨liftDirCycle π, liftDirCycle_isUndirHamCycle hπ, rfl⟩)
  exact lem_main_dtsp hk hn Γ hcalc'

/-- Lemma 5.3 (`lem:tc_tsp`) for `(min, +)` tropical circuits calculating $TSP_{\bar{G}_{n, k}}$. -/
theorem lem_tc_tsp_min {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k < n)
    (Γbar : MinTropicalCircuit (Sym2 (TSPVertex n k)))
    (hcalc : Γbar.Calculates (tspPoly (tspGraph n k))
      (tspPoly_nonempty (by omega) (by omega))) :
    (matchingCoverNumberNat k : ℝ) ≤ (Γbar.size : ℝ) * (2 * (k : ℝ) * Real.log k) :=
  lem_tc_tsp hk hn Γbar.toMax (MinTropicalCircuit.calculates_iff_toMax_calculates.mp hcalc)

end Papers.arxiv_2512_23121
