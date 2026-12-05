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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2512_23121.TropicalCircuits

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Weight Independent Set Lower Bound (Section 3 of `arXiv:2512.23121`)

This module formalizes Section 3 (`mwis.tex`) and Theorem 1.1 (`thm:main_is`) of Kluk and Nederlof
(`arXiv:2512.23121`):

* The independent set tropical polynomial `isPoly G` ($IS_G$) over any finite `SimpleGraph V`.
* The CNF-SAT gadget graph `mwisGraph k` ($G_k$) on `k * (2 * q) + q` vertices
  (where `q = 4 * Nat.choose k 2`), with pathwidth at most `k + 1` (`mwisGraph_pathwidth_le`).
* Canonical independent sets `canonicalSol k ρ` ($I_\rho$), independent-set rectangles, and
  Lemma 3.1 (`lem:is_thin_rects`: every rectangle containing a canonical solution is thin).
* Lemma 3.2 (`lem:mwis`): every tropical circuit calculating $IS_{G_k}$ has size at least
  $2^k / 3$ (formally `2 ^ k ≤ 3 * Γ.size`) for every $k \ge 1$.
* Theorem 1.1 (`thm:main_is`): for every $k \ge 1$, there exists a graph $G$ of pathwidth at most
  $k$ on at most $8 k^3$ vertices (with $2 \le |V(G)|$ when $k = 1$) such that any tropical circuit
  calculating $IS_G$ has at least $2^k / 6$ gates (`2 ^ k ≤ 6 * Γ.size`).

## Main definitions

* `Papers.arxiv_2512_23121.isPoly`: the independent set tropical polynomial $IS_G$.
* `Papers.arxiv_2512_23121.mwisGraph`: the gadget graph $G_k$ of Section 3.
* `Papers.arxiv_2512_23121.canonicalSol`: the canonical independent set $I_\rho$.
* `Papers.arxiv_2512_23121.IsISRectangle`: rectangle of independent-set families.

## Main results

* `Papers.arxiv_2512_23121.mwisGraph_pathwidth_le`: $\mathrm{pw}(G_k) \le k + 1$.
* `Papers.arxiv_2512_23121.is_thin_rects`: Lemma 3.1 (`lem:is_thin_rects`).
* `Papers.arxiv_2512_23121.mwis_circuit_lower_bound`: Lemma 3.2 (`lem:mwis`).
* `Papers.arxiv_2512_23121.thm_main_is`: Theorem 1.1 (`thm:main_is`).
-/

public section

namespace Papers.arxiv_2512_23121

open Finset SimpleGraph

/-! ### Independent Set Tropical Polynomial -/

/-- The independent set tropical polynomial $IS_G = \sum_{I \in \mathcal{I}(G)} \prod_{v \in I} x_v$
of a finite simple graph `G` on `V`. -/
noncomputable def isPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : TropicalPoly V := by
  classical
  exact (Finset.univ.filter fun I : Finset V => G.IsIndepSet (I : Set V)).image finsetMonomial

lemma mem_isPoly {V : Type*} [Fintype V] {G : SimpleGraph V} {m : Monomial V} :
    m ∈ isPoly G ↔ ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ finsetMonomial I = m := by
  classical
  simp [isPoly]

lemma isPoly_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) : (isPoly G).Nonempty := by
  refine ⟨finsetMonomial ∅, mem_isPoly.mpr ⟨∅, ?_, rfl⟩⟩
  simp [SimpleGraph.IsIndepSet]

lemma isPoly_isMultilinear {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (isPoly G).IsMultilinear := by
  rw [TropicalPoly.isMultilinear_iff]
  intro m hm
  obtain ⟨I, _, rfl⟩ := mem_isPoly.mp hm
  exact isMultilinear_finsetMonomial I

lemma finsetMonomial_mem_isPoly {V : Type*} [Fintype V] {G : SimpleGraph V} {I : Finset V} :
    finsetMonomial I ∈ isPoly G ↔ G.IsIndepSet (I : Set V) := by
  rw [mem_isPoly]
  constructor
  · rintro ⟨J, hJ, hJI⟩
    rwa [← finsetMonomial_injective hJI]
  · intro hI; exact ⟨I, hI, rfl⟩

/-! ### Construction of $G_k$ -/

/-- All 2-CNF clauses `(a, b, nᵃ, nᵇ)` on `k` variables with `a < b`. -/
abbrev Clause2 (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2} × Bool × Bool

/-- Number of 2-CNF clauses on `k` variables: $q = 4 \binom{k}{2}$. -/
def mwisQ (k : ℕ) : ℕ := Fintype.card (Clause2 k)

lemma mwisQ_eq (k : ℕ) : mwisQ k = 4 * Nat.choose k 2 := by
  classical
  simp only [mwisQ, Fintype.card_prod, Fintype.card_bool]
  have hlt : Fintype.card {p : Fin k × Fin k // p.1 < p.2} = Nat.choose k 2 := by
    have hpow : ((Finset.univ : Finset (Fin k)).powersetCard 2).card = Nat.choose k 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpow, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ => ({p.1.1, p.1.2} : Finset (Fin k))) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩
    · intro p _ q _ hpq
      ext1
      have h1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin k)) := hpq ▸ Finset.mem_insert_self _ _
      have h2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin k)) :=
        hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hp := p.2; have hq := q.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso; exact not_lt_of_gt (h1 ▸ h2 ▸ hq) hp
      · exfalso; exact ne_of_lt hp (h1.trans h2.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨⟨(x, y), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(y, x), hgt⟩, Finset.mem_univ _, Finset.pair_comm y x⟩
  rw [hlt]
  ring

/-- Canonical enumeration of `Clause2 k` by `Fin (mwisQ k)`. -/
noncomputable def clauseEquiv (k : ℕ) : Clause2 k ≃ Fin (mwisQ k) :=
  Fintype.equivFin (Clause2 k)

/-- Vertex type of $G_k$: literal copies `v_{i, j}` (`Fin k × Fin (2 * mwisQ k)`) plus clause
vertices `w_c` (`Fin (mwisQ k)`). -/
abbrev MWISVertex (k : ℕ) := (Fin k × Fin (2 * mwisQ k)) ⊕ Fin (mwisQ k)

/-- First literal vertex attached to clause `c`: `v_{a_c, 2c + nᵃ_c}`. -/
noncomputable def clauseLit1 (k : ℕ) (c : Fin (mwisQ k)) : Fin k × Fin (2 * mwisQ k) :=
  let cl := (clauseEquiv k).symm c
  (cl.1.1.1, ⟨2 * c.val + if cl.2.1 then 1 else 0, by
    have := c.isLt; cases cl.2.1 <;> (dsimp; omega)⟩)

/-- Second literal vertex attached to clause `c`: `v_{b_c, 2c + nᵇ_c}`. -/
noncomputable def clauseLit2 (k : ℕ) (c : Fin (mwisQ k)) : Fin k × Fin (2 * mwisQ k) :=
  let cl := (clauseEquiv k).symm c
  (cl.1.1.2, ⟨2 * c.val + if cl.2.2 then 1 else 0, by
    have := c.isLt; cases cl.2.2 <;> (dsimp; omega)⟩)

/-- The undirected graph $G_k$ of Section 3 (`mwis.tex`). -/
noncomputable def mwisGraph (k : ℕ) : SimpleGraph (MWISVertex k) where
  Adj u v :=
    match u, v with
    | .inl (i₁, j₁), .inl (i₂, j₂) =>
        i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | .inr c, .inl p => p = clauseLit1 k c ∨ p = clauseLit2 k c
    | .inl p, .inr c => p = clauseLit1 k c ∨ p = clauseLit2 k c
    | .inr _, .inr _ => False
  symm := ⟨fun u v h => by
    rcases u with ⟨i₁, j₁⟩ | c₁ <;> rcases v with ⟨i₂, j₂⟩ | c₂
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    rcases u with ⟨i, j⟩ | c
    · rcases h.2 with h1 | h1 <;> omega
    · exact h⟩

lemma card_MWISVertex (k : ℕ) :
    Fintype.card (MWISVertex k) = k * (2 * (4 * Nat.choose k 2)) + 4 * Nat.choose k 2 := by
  simp [MWISVertex, mwisQ_eq]

lemma card_MWISVertex_le (k : ℕ) : Fintype.card (MWISVertex k) ≤ 4 * k ^ 3 + 2 * k ^ 2 := by
  rw [card_MWISVertex]
  have hch : 2 * Nat.choose k 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
    have h2 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    nlinarith
  nlinarith

/-! ### Pathwidth bound $\mathrm{pw}(G_k) \le k + 1$ (`mwis.tex:27`) -/

/-- Pathwidth of $G_k$ is at most $k + 1$ for every $k \ge 1$. -/
theorem mwisGraph_pathwidth_le (k : ℕ) : (mwisGraph k).pathwidth ≤ k + 1 := by
  rw [SimpleGraph.pathwidth_le_iff]
  by_cases hq : mwisQ k = 0
  · -- Empty vertex set: trivial 1-bag decomposition with empty bag
    refine ⟨1, fun _ => ∅, ⟨le_rfl, ?_, ?_, ?_⟩, fun _ => ⟨Set.finite_empty, by simp⟩⟩
    · ext x
      rcases x with ⟨_, j⟩ | c
      · have := j.isLt; omega
      · have := c.isLt; omega
    · intro u _ _
      rcases u with ⟨_, j⟩ | c
      · have := j.isLt; omega
      · have := c.isLt; omega
    · intro _ _ _ _ _ x hx; exact hx.1
  · have hqpos : 0 < mwisQ k := Nat.pos_of_ne_zero hq
    have hkpos : 0 < k := by
      by_contra hk0
      have hk' : k = 0 := by omega
      subst hk'
      rw [mwisQ_eq] at hq
      simp at hq
    -- Sweep columns `j = 0, ..., 2q - 1` with `k + 1` transition bags per column; each clause
    -- vertex `w_c` is placed in one unique bag inside block `2c` or `(2c + 1, 0)`.
    let m : ℕ := 2 * mwisQ k * (k + 1)
    have hm : 1 ≤ m := by
      dsimp only [m]
      have : 1 ≤ 2 * mwisQ k := by omega
      have : 1 ≤ k + 1 := by omega
      nlinarith
    let rank : ℕ → Fin k → ℕ := fun j i =>
      if h : j % 2 = 0 ∧ j / 2 < mwisQ k then
        if ((clauseEquiv k).symm ⟨j / 2, h.2⟩).2.1 then i.val else k - 1 - i.val
      else i.val
    have hrank_lt : ∀ j i, rank j i < k := by
      intro j i
      simp only [rank]
      split_ifs <;> omega
    let enterBag : Fin k → Fin (2 * mwisQ k) → ℕ := fun i j =>
      if j.val = 0 then 0 else (j.val - 1) * (k + 1) + (rank (j.val - 1) i + 1)
    let exitBag : Fin k → Fin (2 * mwisQ k) → ℕ := fun i j =>
      if j.val + 1 = 2 * mwisQ k then m - 1 else j.val * (k + 1) + (rank j.val i + 1)
    let clauseBag : Fin (mwisQ k) → ℕ := fun c =>
      let cl := (clauseEquiv k).symm c
      match cl.2.1, cl.2.2 with
      | false, false => (2 * c.val) * (k + 1)
      | true, true => (2 * c.val + 1) * (k + 1)
      | false, true => (2 * c.val) * (k + 1) + (rank (2 * c.val) cl.1.1.2 + 1)
      | true, false => (2 * c.val) * (k + 1) + (rank (2 * c.val) cl.1.1.1 + 1)
    have hclauseBag_lt : ∀ c, clauseBag c < m := by
      intro c
      simp only [clauseBag, m]
      set cl := (clauseEquiv k).symm c
      have h1 := hrank_lt (2 * c.val) cl.1.1.1
      have h2 := hrank_lt (2 * c.val) cl.1.1.2
      have hc : 2 * c.val + 2 ≤ 2 * mwisQ k := by have := c.isLt; omega
      cases cl.2.1 <;> cases cl.2.2 <;> dsimp only <;> nlinarith
    have hclauseBag_inj : Function.Injective clauseBag := by
      intro c₁ c₂ heq
      have hdiv : ∀ c, clauseBag c / (k + 1) = 2 * c.val ∨
          clauseBag c / (k + 1) = 2 * c.val + 1 := by
        intro c
        simp only [clauseBag]
        set cl := (clauseEquiv k).symm c
        have h1 := hrank_lt (2 * c.val) cl.1.1.1
        have h2 := hrank_lt (2 * c.val) cl.1.1.2
        cases cl.2.1 <;> cases cl.2.2 <;> dsimp only
        · left; exact Nat.mul_div_cancel _ (by omega)
        · left
          rw [mul_comm (2 * c.val) (k + 1), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega), add_zero]
        · left
          rw [mul_comm (2 * c.val) (k + 1), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega), add_zero]
        · right; exact Nat.mul_div_cancel _ (by omega)
      have h1 := hdiv c₁
      have h2 := hdiv c₂
      rw [heq] at h1
      ext
      omega
    let X : Fin m → Set (MWISVertex k) := fun t =>
      {v | match v with
        | .inl (i, j) => enterBag i j ≤ t.val ∧ t.val ≤ exitBag i j
        | .inr c => t.val = clauseBag c}
    have h_enter_le_exit : ∀ i j, enterBag i j ≤ exitBag i j := by
      intro i j
      simp only [enterBag, exitBag, m]
      have hr1 := hrank_lt (j.val - 1) i
      have hr2 := hrank_lt j.val i
      have hjlt := j.isLt
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]; omega
      · simp only [hj0, ↓reduceIte]
        have hj1 : j.val - 1 + 1 = j.val := by omega
        by_cases hjend : j.val + 1 = 2 * mwisQ k
        · simp only [hjend, ↓reduceIte]
          have h1 : (j.val - 1) * (k + 1) + (k + 1) = j.val * (k + 1) := by nlinarith
          have h2 : j.val * (k + 1) + (k + 1) = 2 * mwisQ k * (k + 1) := by nlinarith
          omega
        · simp only [hjend, ↓reduceIte]
          have h1 : (j.val - 1) * (k + 1) + (k + 1) = j.val * (k + 1) := by nlinarith
          omega
    have h_exit_lt : ∀ i j, exitBag i j < m := by
      intro i j
      simp only [exitBag]
      have hr := hrank_lt j.val i
      have hjlt := j.isLt
      by_cases hjend : j.val + 1 = 2 * mwisQ k
      · simp only [hjend, ↓reduceIte]; omega
      · simp only [hjend, ↓reduceIte, m]
        have hle : j.val + 1 ≤ 2 * mwisQ k := by omega
        nlinarith
    refine ⟨m, X, ⟨hm, ?_, ?_, ?_⟩, fun t => ?_⟩
    · -- Vertex cover
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, X, Set.mem_ofPred_eq]
      rcases v with ⟨i, j⟩ | c
      · exact ⟨⟨enterBag i j, lt_of_le_of_lt (h_enter_le_exit i j) (h_exit_lt i j)⟩,
          le_rfl, h_enter_le_exit i j⟩
      · exact ⟨⟨clauseBag c, hclauseBag_lt c⟩, rfl⟩
    · -- Edge cover
      intro u v hadj
      have hclause_edge : ∀ (c : Fin (mwisQ k)) (p : Fin k × Fin (2 * mwisQ k)),
          (p = clauseLit1 k c ∨ p = clauseLit2 k c) →
          enterBag p.1 p.2 ≤ clauseBag c ∧ clauseBag c ≤ exitBag p.1 p.2 := by
        intro c p hp
        set cl := (clauseEquiv k).symm c
        have hlt : cl.1.1.1.val < cl.1.1.2.val := cl.1.2
        have hc : c.val < mwisQ k := c.isLt
        have hr_even : ∀ i : Fin k,
            rank (2 * c.val) i = if cl.2.1 then i.val else k - 1 - i.val := by
          intro i
          dsimp only [rank]
          have h1 : (2 * c.val) % 2 = 0 := by omega
          have h2 : (2 * c.val) / 2 < mwisQ k := by omega
          simp only [h1, h2, and_self, ↓reduceDIte]
          have hfin : (⟨(2 * c.val) / 2, h2⟩ : Fin (mwisQ k)) = c := by ext; dsimp; omega
          rw [hfin]
        have h_enter_even : ∀ (i : Fin k) (hlt0 : 2 * c.val < 2 * mwisQ k),
            enterBag i ⟨2 * c.val, hlt0⟩ ≤ 2 * c.val * (k + 1) := by
          intro i hlt0
          simp only [enterBag]
          by_cases hc0 : 2 * c.val = 0
          · simp [hc0]
          · simp only [hc0, ↓reduceIte]
            have hr := hrank_lt (2 * c.val - 1) i
            have hsub : (2 * c.val - 1) + 1 = 2 * c.val := by omega
            have h1 : (2 * c.val - 1) * (k + 1) + (k + 1) = 2 * c.val * (k + 1) := by nlinarith
            omega
        have h_exit_even : ∀ (i : Fin k) (hlt0 : 2 * c.val < 2 * mwisQ k),
            exitBag i ⟨2 * c.val, hlt0⟩ = 2 * c.val * (k + 1) + (rank (2 * c.val) i + 1) := by
          intro i hlt0
          have hne : 2 * c.val + 1 ≠ 2 * mwisQ k := by omega
          simp only [exitBag, hne, ↓reduceIte]
        have h_enter_odd : ∀ (i : Fin k) (hlt1 : 2 * c.val + 1 < 2 * mwisQ k),
            enterBag i ⟨2 * c.val + 1, hlt1⟩ =
              2 * c.val * (k + 1) + (rank (2 * c.val) i + 1) := by
          intro i hlt1
          have hne : 2 * c.val + 1 ≠ 0 := by omega
          simp only [enterBag, hne, ↓reduceIte, Nat.add_sub_cancel]
        have h_exit_odd : ∀ (i : Fin k) (hlt1 : 2 * c.val + 1 < 2 * mwisQ k),
            (2 * c.val + 1) * (k + 1) ≤ exitBag i ⟨2 * c.val + 1, hlt1⟩ := by
          intro i hlt1
          simp only [exitBag]
          by_cases hlast : 2 * c.val + 1 + 1 = 2 * mwisQ k
          · simp only [hlast, ↓reduceIte, m]
            have h1 : (2 * c.val + 1) * (k + 1) + (k + 1) = 2 * mwisQ k * (k + 1) := by nlinarith
            omega
          · simp only [hlast, ↓reduceIte]; omega
        have hr_a := hrank_lt (2 * c.val) cl.1.1.1
        have hr_b := hrank_lt (2 * c.val) cl.1.1.2
        have ha_lt := cl.1.1.1.isLt
        have hb_lt := cl.1.1.2.isLt
        have hstep_c : 2 * c.val * (k + 1) + (k + 1) = (2 * c.val + 1) * (k + 1) := by ring
        rcases hp with rfl | rfl
        · cases hna : cl.2.1 <;> cases hnb : cl.2.2
          · have hcb : clauseBag c = 2 * c.val * (k + 1) := by simp [clauseBag, cl, hna, hnb]
            have hp1 : clauseLit1 k c = (cl.1.1.1, ⟨2 * c.val, by omega⟩) := by
              simp [clauseLit1, cl, hna]
            rw [hcb, hp1]; dsimp only; rw [h_exit_even]
            exact ⟨h_enter_even _ _, by omega⟩
          · have hcb : clauseBag c = 2 * c.val * (k + 1) + (rank (2 * c.val) cl.1.1.2 + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp1 : clauseLit1 k c = (cl.1.1.1, ⟨2 * c.val, by omega⟩) := by
              simp [clauseLit1, cl, hna]
            have hra := hr_even cl.1.1.1; have hrb := hr_even cl.1.1.2
            simp only [hna, Bool.false_eq_true, ↓reduceIte] at hra hrb
            rw [hcb, hp1]; dsimp only; rw [h_exit_even]
            exact ⟨(h_enter_even _ _).trans (by omega), by omega⟩
          · have hcb : clauseBag c = 2 * c.val * (k + 1) + (rank (2 * c.val) cl.1.1.1 + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp1 : clauseLit1 k c = (cl.1.1.1, ⟨2 * c.val + 1, by omega⟩) := by
              simp [clauseLit1, cl, hna]
            rw [hcb, hp1]; dsimp only; rw [h_enter_odd]
            exact ⟨le_rfl, (by omega : _ ≤ (2 * c.val + 1) * (k + 1)).trans (h_exit_odd _ _)⟩
          · have hcb : clauseBag c = (2 * c.val + 1) * (k + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp1 : clauseLit1 k c = (cl.1.1.1, ⟨2 * c.val + 1, by omega⟩) := by
              simp [clauseLit1, cl, hna]
            rw [hcb, hp1]; dsimp only; rw [h_enter_odd]
            exact ⟨by omega, h_exit_odd _ _⟩
        · cases hna : cl.2.1 <;> cases hnb : cl.2.2
          · have hcb : clauseBag c = 2 * c.val * (k + 1) := by simp [clauseBag, cl, hna, hnb]
            have hp2 : clauseLit2 k c = (cl.1.1.2, ⟨2 * c.val, by omega⟩) := by
              simp [clauseLit2, cl, hnb]
            rw [hcb, hp2]; dsimp only; rw [h_exit_even]
            exact ⟨h_enter_even _ _, by omega⟩
          · have hcb : clauseBag c = 2 * c.val * (k + 1) + (rank (2 * c.val) cl.1.1.2 + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp2 : clauseLit2 k c = (cl.1.1.2, ⟨2 * c.val + 1, by omega⟩) := by
              simp [clauseLit2, cl, hnb]
            rw [hcb, hp2]; dsimp only; rw [h_enter_odd]
            exact ⟨le_rfl, (by omega : _ ≤ (2 * c.val + 1) * (k + 1)).trans (h_exit_odd _ _)⟩
          · have hcb : clauseBag c = 2 * c.val * (k + 1) + (rank (2 * c.val) cl.1.1.1 + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp2 : clauseLit2 k c = (cl.1.1.2, ⟨2 * c.val, by omega⟩) := by
              simp [clauseLit2, cl, hnb]
            have hra := hr_even cl.1.1.1; have hrb := hr_even cl.1.1.2
            simp only [hna, ↓reduceIte] at hra hrb
            rw [hcb, hp2]; dsimp only; rw [h_exit_even]
            exact ⟨(h_enter_even _ _).trans (by omega), by omega⟩
          · have hcb : clauseBag c = (2 * c.val + 1) * (k + 1) := by
              simp [clauseBag, cl, hna, hnb]
            have hp2 : clauseLit2 k c = (cl.1.1.2, ⟨2 * c.val + 1, by omega⟩) := by
              simp [clauseLit2, cl, hnb]
            rw [hcb, hp2]; dsimp only; rw [h_enter_odd]
            exact ⟨by omega, h_exit_odd _ _⟩
      have hstep_edge : ∀ (i : Fin k) (j₁ j₂ : Fin (2 * mwisQ k)), j₁.val + 1 = j₂.val →
          enterBag i j₂ ≤ exitBag i j₁ ∧ exitBag i j₁ ≤ exitBag i j₂ := by
        intro i j₁ j₂ h12
        have hlt2 : j₁.val + 1 ≠ 2 * mwisQ k := by omega
        have hne0 : j₂.val ≠ 0 := by omega
        have hsub : j₂.val - 1 = j₁.val := by omega
        have hle := h_enter_le_exit i j₂
        simp only [enterBag, hne0, ↓reduceIte, hsub] at hle
        simp only [exitBag, hlt2, ↓reduceIte, enterBag, hne0, hsub]
        exact ⟨le_rfl, hle⟩
      rcases u with ⟨i₁, j₁⟩ | c₁ <;> rcases v with ⟨i₂, j₂⟩ | c₂
      · obtain ⟨rfl, hstep⟩ := hadj
        rcases hstep with h12 | h21
        · exact ⟨⟨exitBag i₁ j₁, h_exit_lt i₁ j₁⟩, ⟨h_enter_le_exit i₁ j₁, le_rfl⟩,
            hstep_edge i₁ j₁ j₂ h12⟩
        · exact ⟨⟨exitBag i₁ j₂, h_exit_lt i₁ j₂⟩, hstep_edge i₁ j₂ j₁ h21,
            h_enter_le_exit i₁ j₂, le_rfl⟩
      · exact ⟨⟨clauseBag c₂, hclauseBag_lt c₂⟩, hclause_edge c₂ (i₁, j₁) hadj, rfl⟩
      · exact ⟨⟨clauseBag c₁, hclauseBag_lt c₁⟩, rfl, hclause_edge c₁ (i₂, j₂) hadj⟩
      · exact hadj.elim
    · -- Linear bag interpolation
      intro t₁ t₂ t₃ h12 h23 v ⟨hv1, hv3⟩
      simp only [X, Set.mem_ofPred_eq] at hv1 hv3 ⊢
      have h1 := Fin.le_def.mp h12
      have h2 := Fin.le_def.mp h23
      rcases v with ⟨i, j⟩ | c
      · exact ⟨hv1.1.trans h1, h2.trans hv3.2⟩
      · omega
    · -- Bag size bound `(X t).ncard ≤ (k + 1) + 1 = k + 2`
      refine ⟨Set.toFinite (X t), ?_⟩
      classical
      rw [Set.ncard_eq_toFinset_card' (X t)]
      -- Split `X t` into literal part (`Sum.inl`) and clause part (`Sum.inr`)
      set S := (X t).toFinset
      let SL : Finset (Fin k × Fin (2 * mwisQ k)) :=
        Finset.univ.filter fun p => enterBag p.1 p.2 ≤ t.val ∧ t.val ≤ exitBag p.1 p.2
      let SR : Finset (Fin (mwisQ k)) :=
        Finset.univ.filter fun c => t.val = clauseBag c
      have hcard_eq : S.card = SL.card + SR.card := by
        have hdisj : Disjoint (SL.image Sum.inl) (SR.image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_image] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1
          obtain ⟨_, _, h⟩ := hx2
          exact Sum.inl_ne_inr h.symm
        have hunion : S = SL.image Sum.inl ∪ SR.image Sum.inr := by
          ext v
          rcases v with ⟨i, j⟩ | c
          · simp [S, X, SL, SR]
          · simp [S, X, SL, SR]
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      rw [hcard_eq]
      -- `SR.card ≤ 1` because `clauseBag` is injective
      have hSR : SR.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro c₁ h₁ c₂ h₂
        simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hclauseBag_inj (h₁.symm.trans h₂)
      set b : ℕ := t.val / (k + 1)
      set r : ℕ := t.val % (k + 1)
      have ht_eq : t.val = b * (k + 1) + r := by
        have hdm := Nat.div_add_mod t.val (k + 1)
        rw [mul_comm] at hdm
        exact hdm.symm
      have hr_lt : r < k + 1 := Nat.mod_lt t.val (by omega)
      have hb_lt : b < 2 * mwisQ k := by
        have := t.isLt
        dsimp only [m] at this
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hSL_vals : ∀ p ∈ SL, p.2.val = b ∨ (p.2.val = b + 1 ∧ rank b p.1 + 1 ≤ r) := by
        intro ⟨i, j⟩ hp
        simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨henter, hexit⟩ := hp
        have hrj := hrank_lt j.val i
        have hrjm := hrank_lt (j.val - 1) i
        have hj_ge : b ≤ j.val := by
          by_contra hlt
          push Not at hlt
          have hne : j.val + 1 ≠ 2 * mwisQ k := by omega
          simp only [exitBag, hne, ↓reduceIte] at hexit
          nlinarith
        have hj_le : j.val ≤ b + 1 := by
          by_contra hgt
          push Not at hgt
          have hne0 : j.val ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hgt)
          simp only [enterBag, hne0, ↓reduceIte] at henter
          have hsub : b + 1 ≤ j.val - 1 := Nat.le_sub_one_of_lt hgt
          have hmul : (b + 1) * (k + 1) ≤ (j.val - 1) * (k + 1) := Nat.mul_le_mul_right _ hsub
          nlinarith
        by_cases hjb : j.val = b
        · exact .inl hjb
        · have hjb1 : j.val = b + 1 := by omega
          right
          refine ⟨hjb1, ?_⟩
          simp only [enterBag, hjb1, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at henter
          linarith
      have hSL_b : ∀ i : Fin k, ∀ j : Fin (2 * mwisQ k),
          (i, j) ∈ SL → j.val = b → b + 1 < 2 * mwisQ k → r ≤ rank b i + 1 := by
        intro i j hp hjb hblt
        simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : b + 1 ≠ 2 * mwisQ k := by omega
        have hexit := hp.2
        simp only [exitBag, hjb, hne, ↓reduceIte] at hexit
        linarith
      have hrank_inj : Function.Injective (rank b) := by
        intro i₁ i₂ heq
        simp only [rank] at heq
        split_ifs at heq <;> ext <;> omega
      have hSL_card : SL.card = ∑ i : Fin k, (SL.filter fun p => p.1 = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
      have hfib_sub : ∀ i : Fin k,
          (SL.filter fun p => p.1 = i).image (fun p => p.2.val) ⊆ {b, b + 1} := by
        intro i x hx
        rw [Finset.mem_image] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rcases hSL_vals p (Finset.mem_filter.mp hp).1 with h | ⟨h, _⟩ <;> simp [h]
      have hfib_inj : ∀ i : Fin k,
          Set.InjOn (fun p : Fin k × Fin (2 * mwisQ k) => p.2.val)
            (SL.filter fun p => p.1 = i) := by
        intro i p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          (Fin.ext heq)
      have hfib_le2 : ∀ i : Fin k, (SL.filter fun p => p.1 = i).card ≤ 2 := fun i =>
        calc (SL.filter fun p => p.1 = i).card
            = ((SL.filter fun p => p.1 = i).image fun p => p.2.val).card :=
              (Finset.card_image_of_injOn (hfib_inj i)).symm
          _ ≤ ({b, b + 1} : Finset ℕ).card := Finset.card_le_card (hfib_sub i)
          _ ≤ 2 := Finset.card_le_two
      have hfib_eq2 : ∀ i : Fin k, (SL.filter fun p => p.1 = i).card = 2 → rank b i + 1 = r := by
        intro i hcard2
        have hpair : ({b, b + 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
        have heq_set : (SL.filter fun p => p.1 = i).image (fun p => p.2.val) = {b, b + 1} :=
          Finset.eq_of_subset_of_card_le (hfib_sub i)
            (by rw [Finset.card_image_of_injOn (hfib_inj i), hcard2, hpair])
        have hb_mem : b ∈ (SL.filter fun p => p.1 = i).image (fun p => p.2.val) := by
          rw [heq_set]; simp
        have hb1_mem : b + 1 ∈ (SL.filter fun p => p.1 = i).image (fun p => p.2.val) := by
          rw [heq_set]; simp
        rw [Finset.mem_image] at hb_mem hb1_mem
        obtain ⟨⟨i₁, j₁⟩, h₁, hj₁⟩ := hb_mem
        obtain ⟨⟨i₂, j₂⟩, h₂, hj₂⟩ := hb1_mem
        simp only [Finset.mem_filter] at h₁ h₂
        have hi1 : i₁ = i := h₁.2
        have hi2 : i₂ = i := h₂.2
        rw [hi1] at h₁; rw [hi2] at h₂
        have hblt : b + 1 < 2 * mwisQ k := hj₂ ▸ j₂.isLt
        have hle1 : r ≤ rank b i + 1 := hSL_b i j₁ h₁.1 hj₁ hblt
        have hle2 : rank b i + 1 ≤ r := by
          rcases hSL_vals (i, j₂) h₂.1 with h | ⟨_, h⟩
          · dsimp only at h hj₂; omega
          · exact h
        omega
      have hSL_le : SL.card ≤ k + 1 := by
        rw [hSL_card]
        calc
          ∑ i : Fin k, (SL.filter fun p => p.1 = i).card
              ≤ ∑ i : Fin k, (1 + if rank b i + 1 = r then 1 else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h2 := hfib_le2 i
                by_cases he : (SL.filter fun p => p.1 = i).card = 2
                · simp only [he, hfib_eq2 i he, ↓reduceIte]; omega
                · split_ifs <;> omega
          _ = k + (Finset.univ.filter fun i : Fin k => rank b i + 1 = r).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
          _ ≤ k + 1 := by
                have h1 : (Finset.univ.filter fun i : Fin k => rank b i + 1 = r).card ≤ 1 := by
                  rw [Finset.card_le_one]
                  intro i₁ h₁ i₂ h₂
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
                  exact hrank_inj (by omega)
                omega
      omega

/-! ### Canonical Solutions and Thin Rectangles (`lem:is_thin_rects`) -/

/-- Canonical independent set $I_\rho$ of $G_k$ for assignment
$\rho : \mathrm{Fin}\, k \to \mathrm{Bool}$. -/
noncomputable def canonicalSol (k : ℕ) (ρ : Fin k → Bool) : Finset (MWISVertex k) := by
  classical
  exact Finset.univ.filter fun v =>
    match v with
    | .inl (i, j) => j.val % 2 = if ρ i then 1 else 0
    | .inr c =>
        let cl := (clauseEquiv k).symm c
        ρ cl.1.1.1 ≠ cl.2.1 ∧ ρ cl.1.1.2 ≠ cl.2.2

lemma canonicalSol_isIndepSet (k : ℕ) (ρ : Fin k → Bool) :
    (mwisGraph k).IsIndepSet (canonicalSol k ρ : Set (MWISVertex k)) := by
  classical
  intro u hu v hv _ hadj
  simp only [Finset.mem_coe, canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hlit_clause : ∀ (i : Fin k) (j : Fin (2 * mwisQ k)) (c : Fin (mwisQ k)),
      j.val % 2 = (if ρ i then 1 else 0) →
      (ρ ((clauseEquiv k).symm c).1.1.1 ≠ ((clauseEquiv k).symm c).2.1 ∧
       ρ ((clauseEquiv k).symm c).1.1.2 ≠ ((clauseEquiv k).symm c).2.2) →
      ((i, j) = clauseLit1 k c ∨ (i, j) = clauseLit2 k c) → False := by
    intro i j c hj hc hadj
    rcases hadj with h1 | h2
    · simp only [clauseLit1, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      cases h : ((clauseEquiv k).symm c).2.1 <;> cases hr : ρ ((clauseEquiv k).symm c).1.1.1 <;>
        simp_all
    · simp only [clauseLit2, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      cases h : ((clauseEquiv k).symm c).2.2 <;> cases hr : ρ ((clauseEquiv k).symm c).1.1.2 <;>
        simp_all
  rcases u with ⟨i₁, j₁⟩ | c₁ <;> rcases v with ⟨i₂, j₂⟩ | c₂
  · obtain ⟨rfl, hstep⟩ := hadj
    cases h : ρ i₁ <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hu hv <;>
      rcases hstep with h1 | h1 <;> omega
  · exact hlit_clause i₁ j₁ c₂ hu hv hadj
  · exact hlit_clause i₂ j₂ c₁ hv hu hadj
  · exact hadj

lemma canonicalSol_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (canonicalSol k) := by
  classical
  intro ρ₁ ρ₂ h
  have hq : 0 < mwisQ k := by
    rw [mwisQ_eq]
    have hch : 1 ≤ Nat.choose k 2 := by
      have : Nat.choose 2 2 ≤ Nat.choose k 2 := Nat.choose_le_choose 2 hk
      simpa using this
    omega
  funext i
  have hmem : (Sum.inl (i, ⟨1, by omega⟩) : MWISVertex k) ∈ canonicalSol k ρ₁ ↔
      (Sum.inl (i, ⟨1, by omega⟩) : MWISVertex k) ∈ canonicalSol k ρ₂ := by rw [h]
  simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases h1 : ρ₁ i <;> cases h2 : ρ₂ i <;> simp_all

/-- A pair `(𝒜, ℬ)` of families of independent sets of `G` forms an independent-set rectangle
if every `A ∈ 𝒜` and `B ∈ ℬ` are disjoint and have no edges between them. -/
def IsISRectangle {V : Type*} (G : SimpleGraph V) (𝒜 ℬ : Finset (Finset V)) : Prop :=
  (∀ A ∈ 𝒜, G.IsIndepSet (A : Set V)) ∧
  (∀ B ∈ ℬ, G.IsIndepSet (B : Set V)) ∧
  (∀ A ∈ 𝒜, ∀ B ∈ ℬ, Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)

/-- `A ∈ 𝒜` is useful in rectangle `(𝒜, ℬ)` on $G_k$ if `A ∪ B` is a canonical solution for some
`B ∈ ℬ`. -/
def IsUsefulLeft (k : ℕ) (𝒜 ℬ : Finset (Finset (MWISVertex k))) (A : Finset (MWISVertex k)) :
    Prop :=
  A ∈ 𝒜 ∧ ∃ B ∈ ℬ, ∃ ρ : Fin k → Bool, A ∪ B = canonicalSol k ρ

/-- `B ∈ ℬ` is useful in rectangle `(𝒜, ℬ)` on $G_k$ if `A ∪ B` is a canonical solution for some
`A ∈ 𝒜`. -/
def IsUsefulRight (k : ℕ) (𝒜 ℬ : Finset (Finset (MWISVertex k))) (B : Finset (MWISVertex k)) :
    Prop :=
  B ∈ ℬ ∧ ∃ A ∈ 𝒜, ∃ ρ : Fin k → Bool, A ∪ B = canonicalSol k ρ

/-- Set of literal vertices `V_{i, r} = {v_{i, j} | j % 2 = r}`. -/
def litSide (k : ℕ) (i : Fin k) (r : Bool) : Set (MWISVertex k) :=
  {v | ∃ j : Fin (2 * mwisQ k), v = .inl (i, j) ∧ j.val % 2 = if r then 1 else 0}

/-- Claim 1 of Section 3.1 (`mwis.tex:56–63`): two distinct useful sets on the same side differ on
some literal vertex `v_{i, j}`. -/
theorem is_rect_useful_diff_lit {k : ℕ} {𝒜 ℬ : Finset (Finset (MWISVertex k))}
    (hR : IsISRectangle (mwisGraph k) 𝒜 ℬ)
    {I₁ I₂ : Finset (MWISVertex k)} (h1 : IsUsefulLeft k 𝒜 ℬ I₁) (h2 : IsUsefulLeft k 𝒜 ℬ I₂)
    (hne : I₁ ≠ I₂) :
    ∃ (i : Fin k) (j : Fin (2 * mwisQ k)),
      (.inl (i, j) ∈ I₁ ∧ .inl (i, j) ∉ I₂) ∨ (.inl (i, j) ∈ I₂ ∧ .inl (i, j) ∉ I₁) := by
  classical
  by_contra hall
  push Not at hall
  have hlit_eq : ∀ i j, (.inl (i, j) : MWISVertex k) ∈ I₁ ↔ .inl (i, j) ∈ I₂ := fun i j =>
    ⟨(hall i j).1, (hall i j).2⟩
  have hex_c : ∃ c : Fin (mwisQ k),
      (.inr c ∈ I₁ ∧ .inr c ∉ I₂) ∨ (.inr c ∈ I₂ ∧ .inr c ∉ I₁) := by
    by_contra hc
    push Not at hc
    apply hne
    ext v
    rcases v with ⟨i, j⟩ | c
    · exact hlit_eq i j
    · exact ⟨(hc c).1, (hc c).2⟩
  have step : ∀ {X₁ X₂ : Finset (MWISVertex k)} {c : Fin (mwisQ k)},
      IsUsefulLeft k 𝒜 ℬ X₁ → IsUsefulLeft k 𝒜 ℬ X₂ →
      .inr c ∈ X₁ → .inr c ∉ X₂ →
      ∃ (i : Fin k) (j : Fin (2 * mwisQ k)), .inl (i, j) ∈ X₂ ∧ .inl (i, j) ∉ X₁ := by
    intro X₁ X₂ c hX₁ hX₂ hc1 hc2
    obtain ⟨hX₁A, _⟩ := hX₁
    obtain ⟨hX₂A, J₂, hJ₂B, ρ, hU⟩ := hX₂
    obtain ⟨hdisj, hnadj⟩ := hR.2.2 X₁ hX₁A J₂ hJ₂B
    have hc_not_J₂ : .inr c ∉ J₂ := Finset.disjoint_left.mp hdisj hc1
    have hc_not_can : .inr c ∉ canonicalSol k ρ := by
      rw [← hU, Finset.mem_union]
      exact not_or.mpr ⟨hc2, hc_not_J₂⟩
    simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
      not_ne_iff] at hc_not_can
    have hnb : ∃ p : Fin k × Fin (2 * mwisQ k),
        (mwisGraph k).Adj (.inr c) (.inl p) ∧ .inl p ∈ canonicalSol k ρ := by
      rcases hc_not_can with h1 | h2
      · refine ⟨clauseLit1 k c, Or.inl rfl, ?_⟩
        simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, clauseLit1]
        rw [h1]
        cases ((clauseEquiv k).symm c).2.1 <;> simp
      · refine ⟨clauseLit2 k c, Or.inr rfl, ?_⟩
        simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, clauseLit2]
        rw [h2]
        cases ((clauseEquiv k).symm c).2.2 <;> simp
    obtain ⟨⟨i, j⟩, hadj, hmem⟩ := hnb
    rw [← hU, Finset.mem_union] at hmem
    have hnotJ₂ : .inl (i, j) ∉ J₂ := fun hJ => hnadj (.inr c) hc1 (.inl (i, j)) hJ hadj
    have hmemX₂ : .inl (i, j) ∈ X₂ := hmem.resolve_right hnotJ₂
    have hnotX₁ : .inl (i, j) ∉ X₁ := fun h1 =>
      hR.1 X₁ hX₁A hc1 h1 (by simp) hadj
    exact ⟨i, j, hmemX₂, hnotX₁⟩
  rcases hex_c with ⟨c, ⟨h1c, h2c⟩ | ⟨h2c, h1c⟩⟩
  · obtain ⟨i, j, hm2, hn1⟩ := step h1 h2 h1c h2c
    exact hn1 ((hall i j).2 hm2)
  · obtain ⟨i, j, hm1, hn2⟩ := step h2 h1 h2c h1c
    exact hn2 ((hall i j).1 hm1)

/-- Claim 2 of Section 3.1 (`mwis.tex:65–73`): two distinct useful sets on the same side contain
opposite full parity sides `V_{i, r}` and `V_{i, !r}` for some variable `i`. -/
theorem is_rect_useful_opposite_sides {k : ℕ} {𝒜 ℬ : Finset (Finset (MWISVertex k))}
    (hR : IsISRectangle (mwisGraph k) 𝒜 ℬ)
    {I₁ I₂ : Finset (MWISVertex k)} (h1 : IsUsefulLeft k 𝒜 ℬ I₁) (h2 : IsUsefulLeft k 𝒜 ℬ I₂)
    (hne : I₁ ≠ I₂) :
    ∃ (i : Fin k) (r : Bool),
      litSide k i r ⊆ (I₁ : Set (MWISVertex k)) ∧
      litSide k i (!r) ⊆ (I₂ : Set (MWISVertex k)) := by
  classical
  obtain ⟨i, j₀, hdiff⟩ := is_rect_useful_diff_lit hR h1 h2 hne
  -- Given `v_{i, j₀} ∈ X₁ \ X₂` with `r = (j₀ % 2 = 1)`, show `V_{i, r} ⊆ X₁` and `V_{i, !r} ⊆ X₂`.
  have propagate : ∀ {X₁ X₂ : Finset (MWISVertex k)} (j₀ : Fin (2 * mwisQ k)),
      IsUsefulLeft k 𝒜 ℬ X₁ → IsUsefulLeft k 𝒜 ℬ X₂ →
      .inl (i, j₀) ∈ X₁ → .inl (i, j₀) ∉ X₂ →
      let r : Bool := decide (j₀.val % 2 = 1)
      litSide k i r ⊆ (X₁ : Set (MWISVertex k)) ∧
      litSide k i (!r) ⊆ (X₂ : Set (MWISVertex k)) := by
    intro X₁ X₂ j₀ hX₁ hX₂ hin1 hnotin2 r
    obtain ⟨hX₁A, J₁, hJ₁B, ρ₁, hU₁⟩ := hX₁
    obtain ⟨hX₂A, J₂, hJ₂B, ρ₂, hU₂⟩ := hX₂
    -- Determine `ρ₁ i = r` from `v_{i, j₀} ∈ X₁ ⊆ canonicalSol k ρ₁`
    have hρ₁ : ρ₁ i = r := by
      have hmem : .inl (i, j₀) ∈ canonicalSol k ρ₁ := hU₁ ▸ Finset.mem_union_left J₁ hin1
      simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h : ρ₁ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hmem <;>
        simp [r, hmem]
    have hρ₂ : ρ₂ i = !r := by
      have hnotJ₂ : .inl (i, j₀) ∉ J₂ := Finset.disjoint_left.mp (hR.2.2 X₁ hX₁A J₂ hJ₂B).1 hin1
      have hnotcan : .inl (i, j₀) ∉ canonicalSol k ρ₂ := by
        rw [← hU₂, Finset.mem_union]; exact not_or.mpr ⟨hnotin2, hnotJ₂⟩
      simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and] at hnotcan
      cases h : ρ₂ i <;> cases hr : r <;> simp_all [r]
    -- Now prove by strong induction on `d = Int.natAbs (j.val - j₀.val)`!
    have hwalk : ∀ d : ℕ, ∀ j : Fin (2 * mwisQ k),
        (j.val ≥ j₀.val ∧ j.val - j₀.val = d ∨ j₀.val ≥ j.val ∧ j₀.val - j.val = d) →
        (j.val % 2 = (if r then 1 else 0) → .inl (i, j) ∈ X₁) ∧
        (j.val % 2 = (if !r then 1 else 0) → .inl (i, j) ∈ X₂) := by
      intro d
      induction d with
      | zero =>
        intro j hdist
        have hj : j = j₀ := Fin.ext (by omega)
        subst hj
        refine ⟨fun _ => hin1, fun hmod => ?_⟩
        dsimp only [r] at hmod
        cases h2 : decide (j.val % 2 = 1)
        · simp only [h2, Bool.not_false, ↓reduceIte] at hmod
          exact absurd hmod (of_decide_eq_false h2)
        · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod
          have h1 := of_decide_eq_true h2
          omega
      | succ d ih =>
        intro j hdist
        have hjlt := j.isLt
        have hj0lt := j₀.isLt
        obtain ⟨j', hj'dist, hadj⟩ : ∃ j' : Fin (2 * mwisQ k),
            (j'.val ≥ j₀.val ∧ j'.val - j₀.val = d ∨ j₀.val ≥ j'.val ∧ j₀.val - j'.val = d) ∧
            (mwisGraph k).Adj (.inl (i, j)) (.inl (i, j')) := by
          rcases hdist with ⟨hge, hsub⟩ | ⟨hge, hsub⟩
          · refine ⟨⟨j.val - 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩,
              rfl, Or.inr (by dsimp; omega)⟩
          · refine ⟨⟨j.val + 1, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
              rfl, Or.inl rfl⟩
        have hih := ih j' hj'dist
        have hpar : j'.val % 2 ≠ j.val % 2 := by
          rcases hadj.2 with h | h <;> omega
        refine ⟨fun hmod => ?_, fun hmod => ?_⟩
        · have hj'in2 : .inl (i, j') ∈ X₂ := hih.2 (by cases hr : r <;> simp_all)
          have hmem1 : .inl (i, j) ∈ X₁ ∪ J₁ := by
            rw [hU₁]
            simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, hρ₁]
            exact hmod
          have hnotJ₁ : .inl (i, j) ∉ J₁ := fun hJ =>
            (hR.2.2 X₂ hX₂A J₁ hJ₁B).2 (.inl (i, j')) hj'in2 (.inl (i, j)) hJ hadj.symm
          exact (Finset.mem_union.mp hmem1).resolve_right hnotJ₁
        · have hj'in1 : .inl (i, j') ∈ X₁ := hih.1 (by cases hr : r <;> simp_all)
          have hmem2 : .inl (i, j) ∈ X₂ ∪ J₂ := by
            rw [hU₂]
            simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, hρ₂]
            exact hmod
          have hnotJ₂ : .inl (i, j) ∉ J₂ := fun hJ =>
            (hR.2.2 X₁ hX₁A J₂ hJ₂B).2 (.inl (i, j')) hj'in1 (.inl (i, j)) hJ hadj.symm
          exact (Finset.mem_union.mp hmem2).resolve_right hnotJ₂
    constructor
    · rintro v ⟨j, rfl, hmod⟩
      rcases le_total j₀.val j.val with h | h
      · exact (hwalk (j.val - j₀.val) j (Or.inl ⟨h, rfl⟩)).1 hmod
      · exact (hwalk (j₀.val - j.val) j (Or.inr ⟨h, rfl⟩)).1 hmod
    · rintro v ⟨j, rfl, hmod⟩
      rcases le_total j₀.val j.val with h | h
      · exact (hwalk (j.val - j₀.val) j (Or.inl ⟨h, rfl⟩)).2 hmod
      · exact (hwalk (j₀.val - j.val) j (Or.inr ⟨h, rfl⟩)).2 hmod
  rcases hdiff with ⟨hin1, hnotin2⟩ | ⟨hin2, hnotin1⟩
  · exact ⟨i, decide (j₀.val % 2 = 1), propagate j₀ h1 h2 hin1 hnotin2⟩
  · have hp := propagate j₀ h2 h1 hin2 hnotin1
    refine ⟨i, !(decide (j₀.val % 2 = 1)), hp.2, ?_⟩
    simpa [Bool.not_not] using hp.1

/-- Lemma 3.1 (`lem:is_thin_rects`): every independent-set rectangle `(𝒜, ℬ)` in $G_k$ has at most
one useful set in `𝒜` OR at most one useful set in `ℬ`. -/
theorem is_thin_rects {k : ℕ} {𝒜 ℬ : Finset (Finset (MWISVertex k))}
    (hR : IsISRectangle (mwisGraph k) 𝒜 ℬ) :
    (∀ I₁ I₂, IsUsefulLeft k 𝒜 ℬ I₁ → IsUsefulLeft k 𝒜 ℬ I₂ → I₁ = I₂) ∨
    (∀ J₁ J₂, IsUsefulRight k 𝒜 ℬ J₁ → IsUsefulRight k 𝒜 ℬ J₂ → J₁ = J₂) := by
  classical
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨I₁, I₂, hI₁, hI₂, hIne⟩, ⟨J₁, J₂, hJ₁, hJ₂, hJne⟩⟩ := hboth
  have ⟨hI₁A, J₁', hJ₁'B, ρ, hU⟩ := hI₁
  have hJ₁' : IsUsefulRight k 𝒜 ℬ J₁' := ⟨hJ₁'B, I₁, hI₁A, ρ, hU⟩
  obtain ⟨J₂', hJ₂', hJne'⟩ : ∃ J₂', IsUsefulRight k 𝒜 ℬ J₂' ∧ J₁' ≠ J₂' := by
    by_cases he : J₁' = J₁
    · exact ⟨J₂, hJ₂, he ▸ hJne⟩
    · exact ⟨J₁, hJ₁, he⟩
  have hRsym : IsISRectangle (mwisGraph k) ℬ 𝒜 :=
    ⟨hR.2.1, hR.1, fun B hB A hA =>
      ⟨(hR.2.2 A hA B hB).1.symm, fun u hu v hv hadj => (hR.2.2 A hA B hB).2 v hv u hu hadj.symm⟩⟩
  have hJ₁'L : IsUsefulLeft k ℬ 𝒜 J₁' := by
    obtain ⟨hB, A, hA, ρ', hEq⟩ := hJ₁'
    exact ⟨hB, A, hA, ρ', by rwa [Finset.union_comm]⟩
  have hJ₂'L : IsUsefulLeft k ℬ 𝒜 J₂' := by
    obtain ⟨hB, A, hA, ρ', hEq⟩ := hJ₂'
    exact ⟨hB, A, hA, ρ', by rwa [Finset.union_comm]⟩
  obtain ⟨iA, rA, hI₁side, hI₂side⟩ := is_rect_useful_opposite_sides hR hI₁ hI₂ hIne
  obtain ⟨iB, rB, hJ₁side, hJ₂side⟩ := is_rect_useful_opposite_sides hRsym hJ₁'L hJ₂'L hJne'
  have hqpos : 0 < mwisQ k := by
    by_contra hq0
    have hq' : mwisQ k = 0 := by omega
    apply hIne
    ext v
    rcases v with ⟨_, j⟩ | c
    · have := j.isLt; omega
    · have := c.isLt; omega
  have hiAB : iA ≠ iB := by
    intro heq
    subst heq
    have h0lt : 0 < 2 * mwisQ k := by omega
    have h1lt : 1 < 2 * mwisQ k := by omega
    by_cases hr : rA = rB
    · subst hr
      let j : Fin (2 * mwisQ k) := ⟨if rA then 1 else 0, by cases rA <;> (dsimp; omega)⟩
      have hmod : j.val % 2 = if rA then 1 else 0 := by cases rA <;> simp [j]
      have hm1 : .inl (iA, j) ∈ I₁ := hI₁side ⟨j, rfl, hmod⟩
      have hm2 : .inl (iA, j) ∈ J₁' := hJ₁side ⟨j, rfl, hmod⟩
      exact Finset.disjoint_left.mp (hR.2.2 I₁ hI₁A J₁' hJ₁'B).1 hm1 hm2
    · have hnot : rB = !rA := by cases rA <;> cases rB <;> simp_all
      subst hnot
      let j₁ : Fin (2 * mwisQ k) := ⟨if rA then 1 else 0, by cases rA <;> (dsimp; omega)⟩
      let j₂ : Fin (2 * mwisQ k) := ⟨if !rA then 1 else 0, by cases rA <;> (dsimp; omega)⟩
      have hm1 : .inl (iA, j₁) ∈ I₁ := hI₁side ⟨j₁, rfl, by cases rA <;> simp [j₁]⟩
      have hm2 : .inl (iA, j₂) ∈ J₁' := hJ₁side ⟨j₂, rfl, by cases rA <;> simp [j₂]⟩
      have hadj : (mwisGraph k).Adj (.inl (iA, j₁)) (.inl (iA, j₂)) := by
        refine ⟨rfl, ?_⟩
        cases rA <;> simp [j₁, j₂]
      exact (hR.2.2 I₁ hI₁A J₁' hJ₁'B).2 _ hm1 _ hm2 hadj
  -- Pick the clause `cl` on `{iA, iB}` with negations `!rA, !rB`!
  let cl : Clause2 k :=
    if h : iA < iB then (⟨(iA, iB), h⟩, !rA, !rB)
    else (⟨(iB, iA), lt_of_le_of_ne (not_lt.mp h) hiAB.symm⟩, !rB, !rA)
  let c : Fin (mwisQ k) := clauseEquiv k cl
  have hsymm : (clauseEquiv k).symm c = cl := (clauseEquiv k).symm_apply_apply cl
  -- Extract the two literal neighbors `vA` (on `iA`, parity `!rA`) and `vB` (on `iB`, parity `!rB`)
  obtain ⟨vA, vB, hadjA, hadjB, hvA_side, hvB_side, hlit_ex⟩ :
      ∃ vA vB : MWISVertex k,
        (mwisGraph k).Adj (.inr c) vA ∧ (mwisGraph k).Adj (.inr c) vB ∧
        vA ∈ litSide k iA (!rA) ∧ vB ∈ litSide k iB (!rB) ∧
        (∀ u, (mwisGraph k).Adj (.inr c) u → u = vA ∨ u = vB) := by
    by_cases h : iA < iB
    · refine ⟨.inl (clauseLit1 k c), .inl (clauseLit2 k c), Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · refine ⟨(clauseLit1 k c).2, ?_, ?_⟩
        · simp [clauseLit1, hsymm, cl, h]
        · simp only [clauseLit1, hsymm, cl, h]
          cases !rA <;> simp
      · refine ⟨(clauseLit2 k c).2, ?_, ?_⟩
        · simp [clauseLit2, hsymm, cl, h]
        · simp only [clauseLit2, hsymm, cl, h]
          cases !rB <;> simp
      · intro u hu
        rcases u with p | c'
        · rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact hu.elim
    · refine ⟨.inl (clauseLit2 k c), .inl (clauseLit1 k c), Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩
      · refine ⟨(clauseLit2 k c).2, ?_, ?_⟩
        · simp [clauseLit2, hsymm, cl, h]
        · simp only [clauseLit2, hsymm, cl, h]
          cases !rA <;> simp
      · refine ⟨(clauseLit1 k c).2, ?_, ?_⟩
        · simp [clauseLit1, hsymm, cl, h]
        · simp only [clauseLit1, hsymm, cl, h]
          cases !rB <;> simp
      · intro u hu
        rcases u with p | c'
        · rcases hu with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact hu.elim
  have hvA_I2 : vA ∈ I₂ := hI₂side hvA_side
  have hvB_J2 : vB ∈ J₂' := hJ₂side hvB_side
  have hnot_opp : ∀ {S : Finset (MWISVertex k)} {i : Fin k} {r : Bool} {v : MWISVertex k},
      (mwisGraph k).IsIndepSet (S : Set _) → litSide k i r ⊆ (S : Set _) →
      v ∈ litSide k i (!r) → v ∉ S := by
    intro S i r v hSind hside hv
    obtain ⟨j, rfl, hmod⟩ := hv
    obtain ⟨j', hj'mod, hadj⟩ : ∃ j' : Fin (2 * mwisQ k),
        j'.val % 2 = (if r then 1 else 0) ∧
        (mwisGraph k).Adj (.inl (i, j)) (.inl (i, j')) := by
      by_cases hj0 : j.val = 0
      · refine ⟨⟨1, by omega⟩, ?_, rfl, Or.inl (by dsimp; omega)⟩
        cases r <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at hmod ⊢
        omega
      · refine ⟨⟨j.val - 1, by omega⟩, ?_, rfl, Or.inr (by dsimp; omega)⟩
        dsimp only
        cases r <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] at hmod ⊢ <;> omega
    intro hin
    exact hSind hin (hside ⟨j', rfl, hj'mod⟩) ((mwisGraph k).ne_of_adj hadj) hadj
  have hvA_not_I1 : vA ∉ I₁ := hnot_opp (hR.1 I₁ hI₁A) hI₁side hvA_side
  have hvA_not_J1 : vA ∉ J₁' := Finset.disjoint_left.mp (hR.2.2 I₂ hI₂.1 J₁' hJ₁'B).1 hvA_I2
  have hvB_not_J1 : vB ∉ J₁' := hnot_opp (hR.2.1 J₁' hJ₁'B) hJ₁side hvB_side
  have hvB_not_I1 : vB ∉ I₁ := Finset.disjoint_right.mp (hR.2.2 I₁ hI₁A J₂' hJ₂'.1).1 hvB_J2
  have hc_not_J1 : .inr c ∉ J₁' := fun h =>
    (hR.2.2 I₂ hI₂.1 J₁' hJ₁'B).2 vA hvA_I2 (.inr c) h hadjA.symm
  have hc_not_I1 : .inr c ∉ I₁ := fun h =>
    (hR.2.2 I₁ hI₁A J₂' hJ₂'.1).2 (.inr c) h vB hvB_J2 hadjB
  -- Contradiction: `I₁ ∪ J₁' = canonicalSol k ρ` contains neither `w_c`, nor `vA`, nor `vB`!
  have hc_not_can : .inr c ∉ canonicalSol k ρ := by
    rw [← hU, Finset.mem_union]; exact not_or.mpr ⟨hc_not_I1, hc_not_J1⟩
  simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
    not_ne_iff] at hc_not_can
  -- Thus one of `clauseLit1 k c` or `clauseLit2 k c` lies in `canonicalSol k ρ`!
  have hlit_in : .inl (clauseLit1 k c) ∈ canonicalSol k ρ ∨
      .inl (clauseLit2 k c) ∈ canonicalSol k ρ := by
    rcases hc_not_can with h1 | h2
    · left
      simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, clauseLit1]
      rw [h1]; cases ((clauseEquiv k).symm c).2.1 <;> simp
    · right
      simp only [canonicalSol, Finset.mem_filter, Finset.mem_univ, true_and, clauseLit2]
      rw [h2]; cases ((clauseEquiv k).symm c).2.2 <;> simp
  rcases hlit_in with h1 | h2
  · have hor := hlit_ex (.inl (clauseLit1 k c)) (Or.inl rfl)
    rw [← hU, Finset.mem_union] at h1
    rcases hor with h | h <;> rw [h] at h1
    · exact h1.elim hvA_not_I1 hvA_not_J1
    · exact h1.elim hvB_not_I1 hvB_not_J1
  · have hor := hlit_ex (.inl (clauseLit2 k c)) (Or.inr rfl)
    rw [← hU, Finset.mem_union] at h2
    rcases hor with h | h <;> rw [h] at h2
    · exact h2.elim hvA_not_I1 hvA_not_J1
    · exact h2.elim hvB_not_I1 hvB_not_J1

/-! ### Lower Bound on Thin-Rectangle Circuits (`lem:mwis` and `thm:main_is`) -/

/-- Set of canonical-solution monomials $IS_{G_k}^*$. -/
noncomputable def canonicalPolys (k : ℕ) : TropicalPoly (MWISVertex k) := by
  classical
  exact Finset.univ.image fun ρ : Fin k → Bool => finsetMonomial (canonicalSol k ρ)

/-- Useful above monomials $A_w^*$ of node `w` in a circuit computing $IS_{G_k}$. -/
noncomputable def usefulAbove (k : ℕ) (Γ : TropicalCircuit (MWISVertex k)) (w : Fin Γ.size) :
    TropicalPoly (MWISVertex k) := by
  classical
  exact (Γ.abovePoly (isPoly (mwisGraph k)) w).filter fun a =>
    ∃ b ∈ Γ.belowPoly w, a + b ∈ canonicalPolys k

/-- Useful below monomials $B_w^*$ of node `w` in a circuit computing $IS_{G_k}$. -/
noncomputable def usefulBelow (k : ℕ) (Γ : TropicalCircuit (MWISVertex k)) (w : Fin Γ.size) :
    TropicalPoly (MWISVertex k) := by
  classical
  exact (Γ.belowPoly w).filter fun b =>
    ∃ a ∈ Γ.abovePoly (isPoly (mwisGraph k)) w, a + b ∈ canonicalPolys k

/-- Every node `w` with nonempty `A_w` gives an independent-set rectangle `(A_w, B_w)`, hence
either `|A_w^*| ≤ 1` or `|B_w^*| ≤ 1` (`lem:is_thin_rects`). -/
lemma node_thin (k : ℕ) (Γ : TropicalCircuit (MWISVertex k)) (w : Fin Γ.size) :
    (usefulAbove k Γ w).card ≤ 1 ∨ (usefulBelow k Γ w).card ≤ 1 := by
  classical
  let 𝒜 : Finset (Finset (MWISVertex k)) :=
    (Γ.abovePoly (isPoly (mwisGraph k)) w).image Finsupp.support
  let ℬ : Finset (Finset (MWISVertex k)) :=
    (Γ.belowPoly w).image Finsupp.support
  -- If `A_w` is empty, `usefulAbove` is empty, done.
  by_cases hAe : (Γ.abovePoly (isPoly (mwisGraph k)) w).Nonempty
  · have hA_ml : ∀ a ∈ Γ.abovePoly (isPoly (mwisGraph k)) w, IsMultilinearMonomial a := by
      intro a ha
      rw [isMultilinearMonomial_iff]
      intro x
      obtain ⟨b₀, hb₀⟩ := Γ.belowPoly_nonempty w
      have hab := (TropicalCircuit.mem_abovePoly.mp ha)
        (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hb₀)
      have hml := isMultilinearMonomial_iff.mp
        (TropicalPoly.isMultilinear_iff.mp (isPoly_isMultilinear (mwisGraph k)) (a + b₀) hab) x
      simp only [Finsupp.add_apply] at hml
      omega
    have hB_ml : ∀ b ∈ Γ.belowPoly w, IsMultilinearMonomial b := by
      intro b hb
      rw [isMultilinearMonomial_iff]
      intro x
      obtain ⟨a₀, ha₀⟩ := hAe
      have hab := (TropicalCircuit.mem_abovePoly.mp ha₀)
        (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a₀) hb)
      have hml := isMultilinearMonomial_iff.mp
        (TropicalPoly.isMultilinear_iff.mp (isPoly_isMultilinear (mwisGraph k)) (a₀ + b) hab) x
      simp only [Finsupp.add_apply] at hml
      omega
    have hpair_props : ∀ a ∈ Γ.abovePoly (isPoly (mwisGraph k)) w, ∀ b ∈ Γ.belowPoly w,
        Disjoint a.support b.support ∧
        (mwisGraph k).IsIndepSet ((a.support ∪ b.support : Finset (MWISVertex k)) : Set _) ∧
        a + b = finsetMonomial (a.support ∪ b.support) := by
      intro a ha b hb
      have hab := (TropicalCircuit.mem_abovePoly.mp ha)
        (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hb)
      have hml := TropicalPoly.isMultilinear_iff.mp (isPoly_isMultilinear (mwisGraph k)) (a + b) hab
      have hdisj : Disjoint a.support b.support := by
        rw [Finset.disjoint_left]
        intro x hxa hxb
        have h1 : 1 ≤ a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxa)
        have h2 : 1 ≤ b x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxb)
        have h3 := isMultilinearMonomial_iff.mp hml x
        simp only [Finsupp.add_apply] at h3
        omega
      have hsupp : (a + b).support = a.support ∪ b.support := by
        ext x
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
        omega
      have heq : a + b = finsetMonomial (a.support ∪ b.support) := by
        rw [← hsupp]; exact eq_finsetMonomial_support hml
      have hind : (mwisGraph k).IsIndepSet ((a.support ∪ b.support : Finset _) : Set _) := by
        rw [← finsetMonomial_mem_isPoly, ← heq]; exact hab
      exact ⟨hdisj, hind, heq⟩
    have hR : IsISRectangle (mwisGraph k) 𝒜 ℬ := by
      refine ⟨?_, ?_, ?_⟩
      · intro A hA
        rw [Finset.mem_image] at hA
        obtain ⟨a, ha, rfl⟩ := hA
        obtain ⟨b₀, hb₀⟩ := Γ.belowPoly_nonempty w
        have hind := (hpair_props a ha b₀ hb₀).2.1
        exact hind.mono (Finset.coe_subset.mpr Finset.subset_union_left)
      · intro B hB
        rw [Finset.mem_image] at hB
        obtain ⟨b, hb, rfl⟩ := hB
        obtain ⟨a₀, ha₀⟩ := hAe
        have hind := (hpair_props a₀ ha₀ b hb).2.1
        exact hind.mono (Finset.coe_subset.mpr Finset.subset_union_right)
      · intro A hA B hB
        rw [Finset.mem_image] at hA hB
        obtain ⟨a, ha, rfl⟩ := hA
        obtain ⟨b, hb, rfl⟩ := hB
        obtain ⟨hdisj, hind, _⟩ := hpair_props a ha b hb
        refine ⟨hdisj, fun u hu v hv hadj => ?_⟩
        exact hind (Finset.mem_coe.mpr (Finset.mem_union_left _ hu))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ hv))
          (fun heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hv)) hadj
    rcases is_thin_rects hR with hleft | hright
    · left
      rw [Finset.card_le_one]
      intro a₁ ha₁ a₂ ha₂
      simp only [usefulAbove, Finset.mem_filter] at ha₁ ha₂
      have hu₁ : IsUsefulLeft k 𝒜 ℬ a₁.support := by
        obtain ⟨b, hb, hcan⟩ := ha₁.2
        rw [canonicalPolys, Finset.mem_image] at hcan
        obtain ⟨ρ, _, hρ⟩ := hcan
        refine ⟨Finset.mem_image_of_mem _ ha₁.1, b.support, Finset.mem_image_of_mem _ hb, ρ, ?_⟩
        exact finsetMonomial_injective ((hpair_props a₁ ha₁.1 b hb).2.2.symm.trans hρ.symm)
      have hu₂ : IsUsefulLeft k 𝒜 ℬ a₂.support := by
        obtain ⟨b, hb, hcan⟩ := ha₂.2
        rw [canonicalPolys, Finset.mem_image] at hcan
        obtain ⟨ρ, _, hρ⟩ := hcan
        refine ⟨Finset.mem_image_of_mem _ ha₂.1, b.support, Finset.mem_image_of_mem _ hb, ρ, ?_⟩
        exact finsetMonomial_injective ((hpair_props a₂ ha₂.1 b hb).2.2.symm.trans hρ.symm)
      have hseq := hleft _ _ hu₁ hu₂
      rw [eq_finsetMonomial_support (hA_ml a₁ ha₁.1),
        eq_finsetMonomial_support (hA_ml a₂ ha₂.1), hseq]
    · right
      rw [Finset.card_le_one]
      intro b₁ hb₁ b₂ hb₂
      simp only [usefulBelow, Finset.mem_filter] at hb₁ hb₂
      have hu₁ : IsUsefulRight k 𝒜 ℬ b₁.support := by
        obtain ⟨a, ha, hcan⟩ := hb₁.2
        rw [canonicalPolys, Finset.mem_image] at hcan
        obtain ⟨ρ, _, hρ⟩ := hcan
        refine ⟨Finset.mem_image_of_mem _ hb₁.1, a.support, Finset.mem_image_of_mem _ ha, ρ, ?_⟩
        exact finsetMonomial_injective ((hpair_props a ha b₁ hb₁.1).2.2.symm.trans hρ.symm)
      have hu₂ : IsUsefulRight k 𝒜 ℬ b₂.support := by
        obtain ⟨a, ha, hcan⟩ := hb₂.2
        rw [canonicalPolys, Finset.mem_image] at hcan
        obtain ⟨ρ, _, hρ⟩ := hcan
        refine ⟨Finset.mem_image_of_mem _ hb₂.1, a.support, Finset.mem_image_of_mem _ ha, ρ, ?_⟩
        exact finsetMonomial_injective ((hpair_props a ha b₂ hb₂.1).2.2.symm.trans hρ.symm)
      have hseq := hright _ _ hu₁ hu₂
      rw [eq_finsetMonomial_support (hB_ml b₁ hb₁.1),
        eq_finsetMonomial_support (hB_ml b₂ hb₂.1), hseq]
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    simp [usefulAbove, hAe]

/-- Descent witness table for `lem:mwis`, indexed by `Fin Γ.size × Fin 3` (`3 * Γ.size` entries):
`(z, 0)` holds `A_z^* · B_z^*`, while `(z, 1)` and `(z, 2)` hold `A_z^* · B_u^*` and
`A_z^* · B_v^*` when `z` is a `maxGate u v`. -/
private noncomputable def witnessSet (k : ℕ) (Γ : TropicalCircuit (MWISVertex k)) :
    Fin Γ.size × Fin 3 → TropicalPoly (MWISVertex k)
  | (z, ⟨0, _⟩) => TropicalPoly.mul (usefulAbove k Γ z) (usefulBelow k Γ z)
  | (z, ⟨1, _⟩) =>
      match Γ.gate z with
      | .maxGate u _ _ _ => TropicalPoly.mul (usefulAbove k Γ z) (usefulBelow k Γ u)
      | _ => ∅
  | (z, ⟨2, _⟩) =>
      match Γ.gate z with
      | .maxGate _ v _ _ => TropicalPoly.mul (usefulAbove k Γ z) (usefulBelow k Γ v)
      | _ => ∅

private lemma exists_unique_witness (k : ℕ) (Γ : TropicalCircuit (MWISVertex k)) (w : Fin Γ.size)
    {c a b : Monomial (MWISVertex k)}
    (hc : c ∈ canonicalPolys k)
    (ha : a ∈ Γ.abovePoly (isPoly (mwisGraph k)) w) (hb : b ∈ Γ.belowPoly w)
    (hcab : a + b = c)
    (hAthin : (usefulAbove k Γ w).card ≤ 1) :
    ∃ tag : Fin Γ.size × Fin 3, witnessSet k Γ tag = {c} := by
  classical
  have haU : a ∈ usefulAbove k Γ w := Finset.mem_filter.mpr ⟨ha, b, hb, hcab ▸ hc⟩
  have hbU : b ∈ usefulBelow k Γ w := Finset.mem_filter.mpr ⟨hb, a, ha, hcab ▸ hc⟩
  have hsingleton_mul : ∀ {P Q : TropicalPoly (MWISVertex k)} {x y : Monomial (MWISVertex k)},
      x ∈ P → y ∈ Q → P.card ≤ 1 → Q.card ≤ 1 → x + y = c → TropicalPoly.mul P Q = {c} := by
    intro P Q x y hx hy hP hQ hxy
    have hPeq : P = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun x' hx' => Finset.card_le_one.mp hP x' hx' x hx⟩
    have hQeq : Q = {y} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hy, fun y' hy' => Finset.card_le_one.mp hQ y' hy' y hy⟩
    ext m
    simp [TropicalPoly.mem_mul, hPeq, hQeq, hxy, eq_comm]
  match hgate : Γ.gate w with
  | .constZero =>
    have hB1 : (usefulBelow k Γ w).card ≤ 1 := by
      have hsub : usefulBelow k Γ w ⊆ Γ.belowPoly w := Finset.filter_subset _ _
      have hbw : Γ.belowPoly w = TropicalPoly.one := Γ.belowPoly_constZero hgate
      exact (Finset.card_le_card hsub).trans (by rw [hbw, TropicalPoly.card_one])
    exact ⟨(w, 0), hsingleton_mul haU hbU hAthin hB1 hcab⟩
  | .input x =>
    have hB1 : (usefulBelow k Γ w).card ≤ 1 := by
      have hsub : usefulBelow k Γ w ⊆ Γ.belowPoly w := Finset.filter_subset _ _
      have hbw : Γ.belowPoly w = TropicalPoly.var x := Γ.belowPoly_input hgate
      exact (Finset.card_le_card hsub).trans (by rw [hbw, TropicalPoly.card_var])
    exact ⟨(w, 0), hsingleton_mul haU hbU hAthin hB1 hcab⟩
  | .maxGate u v hu hv =>
    have hB_eq : Γ.belowPoly w = TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly v) :=
      Γ.belowPoly_maxGate hgate
    have hbuv : b ∈ TropicalPoly.add (Γ.belowPoly u) (Γ.belowPoly v) := hB_eq ▸ hb
    have hsub_u : Γ.belowPoly u ⊆ Γ.belowPoly w := fun m hm =>
      hB_eq.symm ▸ TropicalPoly.mem_add.mpr (.inl hm)
    have hsub_v : Γ.belowPoly v ⊆ Γ.belowPoly w := fun m hm =>
      hB_eq.symm ▸ TropicalPoly.mem_add.mpr (.inr hm)
    rcases TropicalPoly.mem_add.mp hbuv with hbu | hbv
    · have hau : a ∈ Γ.abovePoly (isPoly (mwisGraph k)) u := by
        rw [TropicalCircuit.mem_abovePoly]
        exact (TropicalPoly.mul_mono Subset.rfl hsub_u).trans (TropicalCircuit.mem_abovePoly.mp ha)
      by_cases hBu1 : (usefulBelow k Γ u).card ≤ 1
      · have hbuU : b ∈ usefulBelow k Γ u := Finset.mem_filter.mpr ⟨hbu, a, hau, hcab ▸ hc⟩
        refine ⟨(w, 1), ?_⟩
        simp only [witnessSet, hgate]
        exact hsingleton_mul haU hbuU hAthin hBu1 hcab
      · have hAu1 : (usefulAbove k Γ u).card ≤ 1 := (node_thin k Γ u).resolve_right hBu1
        exact exists_unique_witness k Γ u hc hau hbu hcab hAu1
    · have hav : a ∈ Γ.abovePoly (isPoly (mwisGraph k)) v := by
        rw [TropicalCircuit.mem_abovePoly]
        exact (TropicalPoly.mul_mono Subset.rfl hsub_v).trans (TropicalCircuit.mem_abovePoly.mp ha)
      by_cases hBv1 : (usefulBelow k Γ v).card ≤ 1
      · have hbvU : b ∈ usefulBelow k Γ v := Finset.mem_filter.mpr ⟨hbv, a, hav, hcab ▸ hc⟩
        refine ⟨(w, 2), ?_⟩
        simp only [witnessSet, hgate]
        exact hsingleton_mul haU hbvU hAthin hBv1 hcab
      · have hAv1 : (usefulAbove k Γ v).card ≤ 1 := (node_thin k Γ v).resolve_right hBv1
        exact exists_unique_witness k Γ v hc hav hbv hcab hAv1
  | .addGate u v hu hv =>
    have hB_eq : Γ.belowPoly w = TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly v) :=
      Γ.belowPoly_addGate hgate
    have hbuv : b ∈ TropicalPoly.mul (Γ.belowPoly u) (Γ.belowPoly v) := hB_eq ▸ hb
    obtain ⟨bu, hbu, bv, hbv, hbubv⟩ := TropicalPoly.mem_mul.mp hbuv
    have habove_u : ∀ {a' bv'}, a' ∈ Γ.abovePoly (isPoly (mwisGraph k)) w →
        bv' ∈ Γ.belowPoly v → a' + bv' ∈ Γ.abovePoly (isPoly (mwisGraph k)) u := by
      intro a' bv' ha' hbv'
      rw [TropicalCircuit.mem_abovePoly]
      intro m hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := TropicalPoly.mem_mul.mp hm
      rw [Finset.mem_singleton.mp hm₁]
      have hmem : a' + (m₂ + bv') ∈ TropicalPoly.mul {a'} (Γ.belowPoly w) :=
        hB_eq.symm ▸ TropicalPoly.add_mem_mul (Finset.mem_singleton_self a')
          (TropicalPoly.add_mem_mul hm₂ hbv')
      have heq : a' + bv' + m₂ = a' + (m₂ + bv') := by abel
      rw [heq]; exact TropicalCircuit.mem_abovePoly.mp ha' hmem
    have habove_v : ∀ {a' bu'}, a' ∈ Γ.abovePoly (isPoly (mwisGraph k)) w →
        bu' ∈ Γ.belowPoly u → a' + bu' ∈ Γ.abovePoly (isPoly (mwisGraph k)) v := by
      intro a' bu' ha' hbu'
      rw [TropicalCircuit.mem_abovePoly]
      intro m hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := TropicalPoly.mem_mul.mp hm
      rw [Finset.mem_singleton.mp hm₁]
      have hmem : a' + (bu' + m₂) ∈ TropicalPoly.mul {a'} (Γ.belowPoly w) :=
        hB_eq.symm ▸ TropicalPoly.add_mem_mul (Finset.mem_singleton_self a')
          (TropicalPoly.add_mem_mul hbu' hm₂)
      have heq : a' + bu' + m₂ = a' + (bu' + m₂) := by abel
      rw [heq]; exact TropicalCircuit.mem_abovePoly.mp ha' hmem
    have hau := habove_u ha hbv
    have hav := habove_v ha hbu
    by_cases hBu1 : (usefulBelow k Γ u).card ≤ 1
    · by_cases hBv1 : (usefulBelow k Γ v).card ≤ 1
      · have hBw_sub : usefulBelow k Γ w ⊆
            TropicalPoly.mul (usefulBelow k Γ u) (usefulBelow k Γ v) := by
          intro b' hb'
          simp only [usefulBelow, Finset.mem_filter] at hb'
          obtain ⟨hb'w, a', ha'w, ha'b'⟩ := hb'
          rw [hB_eq] at hb'w
          obtain ⟨bu', hbu', bv', hbv', rfl⟩ := TropicalPoly.mem_mul.mp hb'w
          refine TropicalPoly.add_mem_mul ?_ ?_
          · refine Finset.mem_filter.mpr ⟨hbu', a' + bv', habove_u ha'w hbv', ?_⟩
            have : a' + bv' + bu' = a' + (bu' + bv') := by abel
            rwa [this]
          · refine Finset.mem_filter.mpr ⟨hbv', a' + bu', habove_v ha'w hbu', ?_⟩
            have : a' + bu' + bv' = a' + (bu' + bv') := by abel
            rwa [this]
        have hBw1 : (usefulBelow k Γ w).card ≤ 1 :=
          (Finset.card_le_card hBw_sub).trans
            ((TropicalPoly.card_mul_le _ _).trans (by nlinarith))
        exact ⟨(w, 0), hsingleton_mul haU hbU hAthin hBw1 hcab⟩
      · have hAv1 : (usefulAbove k Γ v).card ≤ 1 := (node_thin k Γ v).resolve_right hBv1
        exact exists_unique_witness k Γ v hc hav hbv (by rw [← hcab, ← hbubv]; abel) hAv1
    · have hAu1 : (usefulAbove k Γ u).card ≤ 1 := (node_thin k Γ u).resolve_right hBu1
      exact exists_unique_witness k Γ u hc hau hbu (by rw [← hcab, ← hbubv]; abel) hAu1
termination_by w.val

/-- Lemma 3.2 (`lem:mwis`): for every $k \ge 1$, any tropical circuit calculating $IS_{G_k}$ has
size at least $2^k / 3$ (stated equivalently without floor/division as `2 ^ k ≤ 3 * Γ.size`). -/
theorem mwis_circuit_lower_bound {k : ℕ} (hk : 1 ≤ k) (Γ : TropicalCircuit (MWISVertex k))
    (hcalc : Γ.Calculates (isPoly (mwisGraph k)) (isPoly_nonempty (mwisGraph k))) :
    2 ^ k ≤ 3 * Γ.size := by
  classical
  by_cases hk2 : 2 ≤ k
  · have hpf : Γ.poly = isPoly (mwisGraph k) :=
      TropicalCircuit.poly_eq_of_calculates (isPoly_isMultilinear (mwisGraph k)) hcalc
    have hAout : Γ.abovePoly (isPoly (mwisGraph k)) Γ.output = {0} := by
      ext a
      rw [TropicalCircuit.mem_abovePoly, Finset.mem_singleton]
      constructor
      · intro hsub
        ext v
        have hsing : finsetMonomial ({v} : Finset (MWISVertex k)) ∈ Γ.belowPoly Γ.output := by
          rw [← Γ.poly_eq_belowPoly_output, hpf, finsetMonomial_mem_isPoly]
          simp [SimpleGraph.IsIndepSet]
        have hmem := hsub (TropicalPoly.add_mem_mul (Finset.mem_singleton_self a) hsing)
        have hml := isMultilinearMonomial_iff.mp
          (TropicalPoly.isMultilinear_iff.mp (isPoly_isMultilinear (mwisGraph k)) _ hmem) v
        simp only [Finsupp.add_apply, finsetMonomial_apply, Finset.mem_singleton, ↓reduceIte] at hml
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      · rintro rfl m hm
        obtain ⟨a, ha, b, hb, rfl⟩ := TropicalPoly.mem_mul.mp hm
        rw [Finset.mem_singleton.mp ha, zero_add]
        rw [← Γ.poly_eq_belowPoly_output, hpf] at hb
        exact hb
    have hAthin : (usefulAbove k Γ Γ.output).card ≤ 1 := by
      have hsub : usefulAbove k Γ Γ.output ⊆ {0} := by
        rw [← hAout]; exact Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by simp)
    have h0out : (0 : Monomial (MWISVertex k)) ∈ Γ.abovePoly (isPoly (mwisGraph k)) Γ.output := by
      rw [hAout]; exact Finset.mem_singleton_self 0
    have hcan_sub : canonicalPolys k ⊆ Γ.belowPoly Γ.output := by
      intro c hc
      rw [canonicalPolys, Finset.mem_image] at hc
      obtain ⟨ρ, _, rfl⟩ := hc
      rw [← Γ.poly_eq_belowPoly_output, hpf, finsetMonomial_mem_isPoly]
      exact canonicalSol_isIndepSet k ρ
    have hex : ∀ c ∈ canonicalPolys k, ∃ tag : Fin Γ.size × Fin 3, witnessSet k Γ tag = {c} :=
      fun c hc => exists_unique_witness k Γ Γ.output hc h0out (hcan_sub hc) (zero_add c) hAthin
    -- Count: `2^k = |canonicalPolys k| ≤ |Fin Γ.size × Fin 3| = 3 * Γ.size`
    have hcard_can : (canonicalPolys k).card = 2 ^ k := by
      rw [canonicalPolys, Finset.card_image_of_injective _
        (fun ρ₁ ρ₂ h => canonicalSol_injective hk2 (finsetMonomial_injective h)),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle : (canonicalPolys k).card ≤ Fintype.card (Fin Γ.size × Fin 3) := by
      rw [← Finset.card_univ]
      let f : Monomial (MWISVertex k) → Fin Γ.size × Fin 3 := fun c =>
        if h : c ∈ canonicalPolys k then (hex c h).choose else (Γ.output, 0)
      have hinj : Set.InjOn f (canonicalPolys k) := by
        intro c₁ h₁ c₂ h₂ heq
        have h₁' : c₁ ∈ canonicalPolys k := h₁
        have h₂' : c₂ ∈ canonicalPolys k := h₂
        have h1 : witnessSet k Γ (f c₁) = {c₁} := by
          dsimp only [f]; split_ifs; exact (hex c₁ h₁').choose_spec
        have h2 : witnessSet k Γ (f c₂) = {c₂} := by
          dsimp only [f]; split_ifs; exact (hex c₂ h₂').choose_spec
        rw [heq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
      calc
        (canonicalPolys k).card = ((canonicalPolys k).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin Γ.size × Fin 3)).card :=
          Finset.card_le_card (Finset.subset_univ _)
    rw [hcard_can, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hle
    exact hle
  · have hk1 : k = 1 := by omega
    subst hk1
    have := Γ.size_pos
    omega

/-- Theorem 1.1 (`thm:main_is`): for every $k \ge 1$, there exists a finite simple graph $G$ of
pathwidth at most $k$ on at most $8 k^3$ vertices (with $2 \le |V|$ when $k = 1$, and $G = G_{k-1}$
for $k \ge 2$) such that every tropical circuit calculating $IS_G$ has at least $2^k / 6$ gates
(formally `2 ^ k ≤ 6 * Γ.size`). -/
theorem thm_main_is {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 8 * k ^ 3 ∧ G.pathwidth ≤ k ∧
      ∀ Γ : TropicalCircuit (Fin n),
        Γ.Calculates (isPoly G) (isPoly_nonempty G) → 2 ^ k ≤ 6 * Γ.size := by
  classical
  by_cases hk2 : 2 ≤ k
  · let e : MWISVertex (k - 1) ≃ Fin (Fintype.card (MWISVertex (k - 1))) := Fintype.equivFin _
    let G : SimpleGraph (Fin (Fintype.card (MWISVertex (k - 1)))) :=
      SimpleGraph.map e.toEmbedding (mwisGraph (k - 1))
    let iso : mwisGraph (k - 1) ≃g G :=
      { toEquiv := e
        map_rel_iff' := fun {u v} => by
          simp only [G, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨a, b, hab, ha, hb⟩
            rw [← e.injective ha, ← e.injective hb]; exact hab
          · intro h; exact ⟨u, v, h, rfl, rfl⟩ }
    refine ⟨Fintype.card (MWISVertex (k - 1)), G, ?_, ?_, ?_⟩
    · have hle := card_MWISVertex_le (k - 1)
      have hkm : k - 1 ≤ k := Nat.sub_le k 1
      have h2 : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkm 2
      have h3 : (k - 1) ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hkm 3
      have hk23 : k ^ 2 ≤ k ^ 3 := by nlinarith
      omega
    · rw [← iso.pathwidth_eq]
      exact (mwisGraph_pathwidth_le (k - 1)).trans (by omega)
    · intro Γ hcalc
      -- Pull back `Γ` along `e : MWISVertex (k - 1) ≃ Fin n` to a circuit on `MWISVertex (k - 1)`
      let Γ' : TropicalCircuit (MWISVertex (k - 1)) :=
        { size := Γ.size
          size_pos := Γ.size_pos
          gate := fun i => match Γ.gate i with
            | .constZero => .constZero
            | .input x => .input (e.symm x)
            | .maxGate u v hu hv => .maxGate u v hu hv
            | .addGate u v hu hv => .addGate u v hu hv
          output := Γ.output }
      have heval : ∀ (v : MWISVertex (k - 1) → ℝ) (i : Fin Γ.size),
          Γ'.evalNode v i = Γ.evalNode (v ∘ e.symm) i := by
        intro v i
        suffices ∀ (n : ℕ) (j : Fin Γ.size), j.val = n →
            Γ'.evalNode v j = Γ.evalNode (v ∘ e.symm) j from this i.val i rfl
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro j hj
          match h : Γ.gate j with
          | .constZero =>
            have h' : Γ'.gate j = .constZero := by simp [Γ', h]
            rw [Γ'.evalNode_constZero _ h', Γ.evalNode_constZero _ h]
          | .input x =>
            have h' : Γ'.gate j = .input (e.symm x) := by simp [Γ', h]
            rw [Γ'.evalNode_input _ h', Γ.evalNode_input _ h]
            rfl
          | .maxGate u w hu hw =>
            have h' : Γ'.gate j = .maxGate u w hu hw := by simp [Γ', h]
            rw [Γ'.evalNode_maxGate _ h', Γ.evalNode_maxGate _ h,
              ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]
          | .addGate u w hu hw =>
            have h' : Γ'.gate j = .addGate u w hu hw := by simp [Γ', h]
            rw [Γ'.evalNode_addGate _ h', Γ.evalNode_addGate _ h,
              ih u.val (by omega) u rfl, ih w.val (by omega) w rfl]
      have hcalc' : Γ'.Calculates (isPoly (mwisGraph (k - 1)))
          (isPoly_nonempty (mwisGraph (k - 1))) := by
        rw [TropicalCircuit.calculates_iff]
        intro v
        rw [Γ'.eval_eq_evalNode_output]
        change Γ'.evalNode v Γ.output = _
        rw [heval v Γ.output, ← Γ.eval_eq_evalNode_output]
        have hΓ := TropicalCircuit.calculates_iff.mp hcalc (v ∘ e.symm)
        rw [hΓ]
        -- Show `(isPoly G).evalMax _ (v ∘ e.symm) = (isPoly (mwisGraph (k-1))).evalMax _ v`
        apply le_antisymm
        · rw [TropicalPoly.evalMax_le_iff]
          intro m hm
          obtain ⟨I, hI, rfl⟩ := mem_isPoly.mp hm
          have hI' : (mwisGraph (k - 1)).IsIndepSet ((I.image e.symm : Finset _) : Set _) := by
            intro a ha b hb hab hadj
            simp only [Finset.mem_coe, Finset.mem_image] at ha hb
            obtain ⟨x, hx, rfl⟩ := ha
            obtain ⟨y, hy, rfl⟩ := hb
            exact hI hx hy (fun hxy => hab (congrArg e.symm hxy))
              (by simpa [iso] using (iso.map_rel_iff.mpr hadj))
          have hval : evalMonomial (finsetMonomial I) (v ∘ e.symm) =
              evalMonomial (finsetMonomial (I.image e.symm)) v := by
            rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial,
              Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)]
            rfl
          rw [hval]
          exact TropicalPoly.le_evalMax_of_mem _ (finsetMonomial_mem_isPoly.mpr hI')
        · rw [TropicalPoly.evalMax_le_iff]
          intro m hm
          obtain ⟨I, hI, rfl⟩ := mem_isPoly.mp hm
          have hI' : G.IsIndepSet ((I.image e : Finset _) : Set _) := by
            intro a ha b hb hab hadj
            simp only [Finset.mem_coe, Finset.mem_image] at ha hb
            obtain ⟨x, hx, rfl⟩ := ha
            obtain ⟨y, hy, rfl⟩ := hb
            exact hI hx hy (fun hxy => hab (congrArg e hxy)) (iso.map_rel_iff.mp hadj)
          have hval : evalMonomial (finsetMonomial I) v =
              evalMonomial (finsetMonomial (I.image e)) (v ∘ e.symm) := by
            rw [evalMonomial_finsetMonomial, evalMonomial_finsetMonomial,
              Finset.sum_image (fun _ _ _ _ h => e.injective h)]
            simp
          rw [hval]
          exact TropicalPoly.le_evalMax_of_mem _ (finsetMonomial_mem_isPoly.mpr hI')
      have hlb := mwis_circuit_lower_bound (k := k - 1) (by omega) Γ' hcalc'
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      dsimp only [Γ'] at hlb
      omega
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨2, completeGraph (Fin 2), by norm_num, ?_, fun Γ _ => ?_⟩
    · rw [SimpleGraph.pathwidth_completeGraph_fin]
    · have := Γ.size_pos; omega

end Papers.arxiv_2512_23121
