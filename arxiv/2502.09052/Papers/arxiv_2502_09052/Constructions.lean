module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Bipartite Extremal Constructions

This module defines and analyzes the canonical bipartite graph constructions used throughout
Caro, Patkós, and Tuza (`arXiv:2502.09052`):

1. `circulantBipartiteGraph n k`: `k`-regular spanning subgraph of
   `completeBipartiteGraph (Fin n) (Fin n)` (`k ≤ n`), connected for `2 ≤ k`.
2. `twoCompleteBipartiteGraph s a b`: disjoint union $K_{s, a - s} \cup K_{s, b - s}$ inside
   `completeBipartiteGraph (Fin a) (Fin b)` (`s ≤ a`, `s ≤ b`).
3. `blockCompleteBipartiteGraph n m`: block-diagonal union
   $\lfloor n/m \rfloor K_{m, m} \cup K_{n \bmod m, n \bmod m}$ inside
   `completeBipartiteGraph (Fin n) (Fin n)` (`0 < m`).

## Main declarations

- `Papers.arxiv_2502_09052.circulantBipartiteGraph`,
  `Papers.arxiv_2502_09052.twoCompleteBipartiteGraph`,
  `Papers.arxiv_2502_09052.blockCompleteBipartiteGraph`: canonical bipartite constructions and
  their degree, edge-count, connectivity, and forbidden-subgraph properties.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 2
constructions for Propositions 3 and 4 and Theorems 8–10.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 1. Circulant Regular Bipartite Graph -/

section Circulant

/-- The `k`-regular circulant spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`
joining `Sum.inl i` to `Sum.inr j` whenever `(j.1 + n - i.1) % n < k` (for `k ≤ n`). -/
def circulantBipartiteGraph (n k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => (j.1 + n - i.1) % n < k
    | .inr j, .inl i => (j.1 + n - i.1) % n < k
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

/-- Definitional unfolding of `circulantBipartiteGraph`. -/
lemma circulantBipartiteGraph_def (n k : ℕ) :
    (circulantBipartiteGraph n k).Adj = fun u v ↦ match u, v with
      | .inl i, .inr j => (j.1 + n - i.1) % n < k
      | .inr j, .inl i => (j.1 + n - i.1) % n < k
      | .inl _, .inl _ | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma circulantBipartiteGraph_adj_inl_inr (n k : ℕ) (i j : Fin n) :
    (circulantBipartiteGraph n k).Adj (.inl i) (.inr j) ↔ (j.1 + n - i.1) % n < k := Iff.rfl

@[simp, grind =] lemma circulantBipartiteGraph_adj_inr_inl (n k : ℕ) (j i : Fin n) :
    (circulantBipartiteGraph n k).Adj (.inr j) (.inl i) ↔ (j.1 + n - i.1) % n < k := Iff.rfl

@[simp, grind =] lemma circulantBipartiteGraph_adj_inl_inl (n k : ℕ) (i j : Fin n) :
    (circulantBipartiteGraph n k).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp, grind =] lemma circulantBipartiteGraph_adj_inr_inr (n k : ℕ) (i j : Fin n) :
    (circulantBipartiteGraph n k).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

instance instDecidableRelCirculantBipartiteGraphAdj (n k : ℕ) :
    DecidableRel (circulantBipartiteGraph n k).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable ((j.1 + n - i.1) % n < k))
  | .inr j, .inl i => inferInstanceAs (Decidable ((j.1 + n - i.1) % n < k))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

/-- `circulantBipartiteGraph n k` is a spanning subgraph of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem circulantBipartiteGraph_le (n k : ℕ) :
    circulantBipartiteGraph n k ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj
  rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢

/-- Every left vertex of `circulantBipartiteGraph n k` has degree `k` when `k ≤ n`. -/
theorem degree_circulantBipartiteGraph_inl {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (circulantBipartiteGraph n k).degree (.inl i) = k := by
  rw [← card_neighborFinset_eq_degree]
  have hn : 0 < n := i.pos
  let g : Fin k → Fin n ⊕ Fin n := fun r ↦ .inr ⟨(i.1 + r.1) % n, Nat.mod_lt _ hn⟩
  let f : Fin k ↪ Fin n ⊕ Fin n :=
    ⟨g, fun r₁ r₂ h ↦ by
      simp only [g, Sum.inr.injEq, Fin.mk.injEq] at h
      have hi := i.isLt; have hr1 := r₁.isLt; have hr2 := r₂.isLt
      ext
      by_cases h1 : i.1 + r₁.1 < n <;> by_cases h2 : i.1 + r₂.1 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
      · have m2 : (i.1 + r₂.1) % n = i.1 + r₂.1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt h1, m2] at h; omega
      · have m1 : (i.1 + r₁.1) % n = i.1 + r₁.1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [m1, Nat.mod_eq_of_lt h2] at h; omega
      · have m1 : (i.1 + r₁.1) % n = i.1 + r₁.1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have m2 : (i.1 + r₂.1) % n = i.1 + r₂.1 - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [m1, m2] at h; omega⟩
  have heq : (circulantBipartiteGraph n k).neighborFinset (.inl i) =
      (univ : Finset (Fin k)).map f := by
    ext x
    rw [mem_neighborFinset, Finset.mem_map]
    rcases x with j | j
    · simp [f, g]
    · simp only [circulantBipartiteGraph_adj_inl_inr, mem_univ, true_and]
      refine ⟨fun hmod ↦ ⟨⟨(j.1 + n - i.1) % n, hmod⟩, ?_⟩, ?_⟩
      · change g ⟨(j.1 + n - i.1) % n, hmod⟩ = .inr j
        simp only [g, Sum.inr.injEq]
        refine Fin.ext ?_
        dsimp only
        have hi := i.isLt; have hj := j.isLt
        by_cases hji : i.1 ≤ j.1
        · have hm : (j.1 + n - i.1) % n = j.1 - i.1 := by
            rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hm, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
        · have hm : (j.1 + n - i.1) % n = j.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
          rw [hm, show i.1 + (j.1 + n - i.1) = j.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
      · rintro ⟨r, hr⟩
        change g r = .inr j at hr
        simp only [g, Sum.inr.injEq, Fin.ext_iff] at hr
        rw [← hr]
        have hi := i.isLt; have hrlt := r.isLt
        by_cases hir : i.1 + r.1 < n
        · rw [Nat.mod_eq_of_lt hir,
            show (i.1 + r.1) + n - i.1 = r.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrlt hk)]
          exact hrlt
        · have hmod : (i.1 + r.1) % n = i.1 + r.1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show (i.1 + r.1 - n) + n - i.1 = r.1 by omega,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrlt hk)]
          exact hrlt
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Every right vertex of `circulantBipartiteGraph n k` has degree `k` when `k ≤ n`. -/
theorem degree_circulantBipartiteGraph_inr {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    (circulantBipartiteGraph n k).degree (.inr j) = k := by
  rw [← card_neighborFinset_eq_degree]
  have hn : 0 < n := j.pos
  let g : Fin k → Fin n ⊕ Fin n := fun r ↦ .inl ⟨(j.1 + n - r.1) % n, Nat.mod_lt _ hn⟩
  let f : Fin k ↪ Fin n ⊕ Fin n :=
    ⟨g, fun r₁ r₂ h ↦ by
      simp only [g, Sum.inl.injEq, Fin.mk.injEq] at h
      have hj := j.isLt; have hr1 := r₁.isLt; have hr2 := r₂.isLt
      ext
      by_cases h1 : r₁.1 ≤ j.1 <;> by_cases h2 : r₂.1 ≤ j.1
      · have m1 : (j.1 + n - r₁.1) % n = j.1 - r₁.1 := by
          rw [show j.1 + n - r₁.1 = (j.1 - r₁.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have m2 : (j.1 + n - r₂.1) % n = j.1 - r₂.1 := by
          rw [show j.1 + n - r₂.1 = (j.1 - r₂.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (j.1 + n - r₁.1) % n = j.1 - r₁.1 := by
          rw [show j.1 + n - r₁.1 = (j.1 - r₁.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have m2 : (j.1 + n - r₂.1) % n = j.1 + n - r₂.1 := Nat.mod_eq_of_lt (by omega)
        omega
      · have m1 : (j.1 + n - r₁.1) % n = j.1 + n - r₁.1 := Nat.mod_eq_of_lt (by omega)
        have m2 : (j.1 + n - r₂.1) % n = j.1 - r₂.1 := by
          rw [show j.1 + n - r₂.1 = (j.1 - r₂.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (j.1 + n - r₁.1) % n = j.1 + n - r₁.1 := Nat.mod_eq_of_lt (by omega)
        have m2 : (j.1 + n - r₂.1) % n = j.1 + n - r₂.1 := Nat.mod_eq_of_lt (by omega)
        omega⟩
  have heq : (circulantBipartiteGraph n k).neighborFinset (.inr j) =
      (univ : Finset (Fin k)).map f := by
    ext x
    rw [mem_neighborFinset, Finset.mem_map]
    rcases x with i | i
    · simp only [circulantBipartiteGraph_adj_inr_inl, mem_univ, true_and]
      refine ⟨fun hmod ↦ ⟨⟨(j.1 + n - i.1) % n, hmod⟩, ?_⟩, ?_⟩
      · change g ⟨(j.1 + n - i.1) % n, hmod⟩ = .inl i
        simp only [g, Sum.inl.injEq]
        refine Fin.ext ?_
        dsimp only
        have hi := i.isLt; have hj := j.isLt
        by_cases hji : i.1 ≤ j.1
        · have hm : (j.1 + n - i.1) % n = j.1 - i.1 := by
            rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hm, show j.1 + n - (j.1 - i.1) = i.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        · have hm : (j.1 + n - i.1) % n = j.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
          rw [hm, show j.1 + n - (j.1 + n - i.1) = i.1 by omega, Nat.mod_eq_of_lt hi]
      · rintro ⟨r, hr⟩
        change g r = .inl i at hr
        simp only [g, Sum.inl.injEq, Fin.ext_iff] at hr
        rw [← hr]
        have hj := j.isLt; have hrlt := r.isLt
        by_cases hrj : r.1 ≤ j.1
        · have hm : (j.1 + n - r.1) % n = j.1 - r.1 := by
            rw [show j.1 + n - r.1 = (j.1 - r.1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hm, show j.1 + n - (j.1 - r.1) = r.1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrlt hk)]
          exact hrlt
        · have hm : (j.1 + n - r.1) % n = j.1 + n - r.1 := Nat.mod_eq_of_lt (by omega)
          rw [hm, show j.1 + n - (j.1 + n - r.1) = r.1 by omega,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hrlt hk)]
          exact hrlt
    · simp [f, g]
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Every vertex of `circulantBipartiteGraph n k` has degree `k` when `k ≤ n`. -/
theorem degree_circulantBipartiteGraph {n k : ℕ} (hk : k ≤ n) (v : Fin n ⊕ Fin n) :
    (circulantBipartiteGraph n k).degree v = k := by
  rcases v with i | j
  · exact degree_circulantBipartiteGraph_inl hk i
  · exact degree_circulantBipartiteGraph_inr hk j

/-- `circulantBipartiteGraph n k` has `n * k` edges when `k ≤ n`. -/
theorem card_edgeFinset_circulantBipartiteGraph {n k : ℕ} (hk : k ≤ n) :
    #(circulantBipartiteGraph n k).edgeFinset = n * k := by
  rw [← sum_degree_inl_eq_card_edgeFinset (circulantBipartiteGraph_le n k)]
  simp [degree_circulantBipartiteGraph_inl hk]

/-- `circulantBipartiteGraph n k` is connected whenever `2 ≤ k` and `k ≤ n`. -/
theorem connected_circulantBipartiteGraph {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    (circulantBipartiteGraph n k).Connected := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by omega) hkn
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, hn⟩⟩
  refine Connected.mk fun x y ↦ ?_
  suffices hreach : ∀ z : Fin n ⊕ Fin n,
      (circulantBipartiteGraph n k).Reachable (.inl ⟨0, hn⟩) z from
    (hreach x).symm.trans (hreach y)
  have hstep : ∀ m : ℕ, (hm : m < n) →
      (circulantBipartiteGraph n k).Reachable (.inl ⟨0, hn⟩) (.inl ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      have hm0 : m < n := Nat.lt_of_succ_lt hm
      let w : Fin n := ⟨(m + 1) % n, Nat.mod_lt _ hn⟩
      have hadj1 : (circulantBipartiteGraph n k).Adj (.inl ⟨m, hm0⟩) (.inr w) := by
        simp only [circulantBipartiteGraph_adj_inl_inr, w]
        by_cases h1 : m + 1 < n
        · rw [Nat.mod_eq_of_lt h1, show m + 1 + n - m = 1 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
        · have hm_eq : m + 1 = n := by omega
          rw [hm_eq, Nat.mod_self, show 0 + n - m = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          omega
      have hadj2 : (circulantBipartiteGraph n k).Adj (.inr w) (.inl ⟨m + 1, hm⟩) := by
        simp only [circulantBipartiteGraph_adj_inr_inl, w]
        rw [Nat.mod_eq_of_lt hm, show m + 1 + n - (m + 1) = n by omega, Nat.mod_self]
        omega
      exact (ih hm0).trans (hadj1.reachable.trans hadj2.reachable)
  intro z
  rcases z with i | j
  · exact hstep i.1 i.isLt
  · have hadj : (circulantBipartiteGraph n k).Adj (.inl j) (.inr j) := by
      simp only [circulantBipartiteGraph_adj_inl_inr]
      rw [show j.1 + n - j.1 = n by omega, Nat.mod_self]
      omega
    exact (hstep j.1 j.isLt).trans hadj.reachable

end Circulant

/-! ### 2. Disjoint Two-Component Complete Bipartite Graph -/

section TwoCompleteBipartite

/-- The disjoint union $K_{s, a - s} \cup K_{s, b - s}$ realized as a spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)` (for `s ≤ a` and `s ≤ b`). -/
def twoCompleteBipartiteGraph (s a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj
    | .inl i, .inr j => (i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s)
    | .inr j, .inl i => (i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

@[simp, grind =] lemma twoCompleteBipartiteGraph_adj_inl_inr (s a b : ℕ) (i : Fin a) (j : Fin b) :
    (twoCompleteBipartiteGraph s a b).Adj (.inl i) (.inr j) ↔
      (i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s) := Iff.rfl

@[simp, grind =] lemma twoCompleteBipartiteGraph_adj_inr_inl (s a b : ℕ) (j : Fin b) (i : Fin a) :
    (twoCompleteBipartiteGraph s a b).Adj (.inr j) (.inl i) ↔
      (i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s) := Iff.rfl

@[simp, grind =] lemma twoCompleteBipartiteGraph_adj_inl_inl (s a b : ℕ) (i j : Fin a) :
    (twoCompleteBipartiteGraph s a b).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp, grind =] lemma twoCompleteBipartiteGraph_adj_inr_inr (s a b : ℕ) (i j : Fin b) :
    (twoCompleteBipartiteGraph s a b).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

instance instDecidableRelTwoCompleteBipartiteGraphAdj (s a b : ℕ) :
    DecidableRel (twoCompleteBipartiteGraph s a b).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable ((i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s)))
  | .inr j, .inl i => inferInstanceAs (Decidable ((i.1 < s ∧ s ≤ j.1) ∨ (s ≤ i.1 ∧ j.1 < s)))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

/-- `twoCompleteBipartiteGraph s a b` is a spanning subgraph of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem twoCompleteBipartiteGraph_le (s a b : ℕ) :
    twoCompleteBipartiteGraph s a b ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  intro u v hadj
  rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢

/-- `twoCompleteBipartiteGraph s a b` has `s * (a - s + (b - s))` edges when `s ≤ a` and `s ≤ b`. -/
theorem card_edgeFinset_twoCompleteBipartiteGraph {s a b : ℕ} (hsa : s ≤ a) (hsb : s ≤ b) :
    #(twoCompleteBipartiteGraph s a b).edgeFinset = s * (a - s + (b - s)) := by
  rw [← sum_degree_inl_eq_card_edgeFinset (twoCompleteBipartiteGraph_le s a b)]
  have hdeg : ∀ i : Fin a, (twoCompleteBipartiteGraph s a b).degree (.inl i) =
      if i.1 < s then b - s else s := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    by_cases his : i.1 < s
    · simp only [his, ↓reduceIte]
      have heq : (twoCompleteBipartiteGraph s a b).neighborFinset (.inl i) =
          (univ.filter fun j : Fin b ↦ s ≤ j.1).map Function.Embedding.inr := by
        ext x
        rcases x with u | j <;> simp [his, show ¬ s ≤ i.1 by omega]
      rw [heq, Finset.card_map]
      have hcard : #(univ.filter fun j : Fin b ↦ s ≤ j.1) +
          #(univ.filter fun j : Fin b ↦ ¬ s ≤ j.1) = b := by
        simpa using Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
          (fun j : Fin b ↦ s ≤ j.1)
      have hlt : #(univ.filter fun j : Fin b ↦ ¬ s ≤ j.1) = s := by
        let e : Fin s ↪ Fin b := ⟨fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.isLt hsb⟩,
          fun r₁ r₂ h ↦ by dsimp only at h; rw [Fin.mk.injEq] at h; exact Fin.ext h⟩
        have hf : univ.filter (fun j : Fin b ↦ ¬ s ≤ j.1) = univ.map e := by
          ext j
          simp only [mem_filter, mem_univ, true_and, not_le, Finset.mem_map, e, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
        rw [hf, Finset.card_map, Finset.card_fin]
      omega
    · simp only [his, ↓reduceIte]
      have heq : (twoCompleteBipartiteGraph s a b).neighborFinset (.inl i) =
          (univ.filter fun j : Fin b ↦ j.1 < s).map Function.Embedding.inr := by
        ext x
        rcases x with u | j <;> simp [his, show s ≤ i.1 by omega]
      rw [heq, Finset.card_map]
      let e : Fin s ↪ Fin b := ⟨fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.isLt hsb⟩,
        fun r₁ r₂ h ↦ by dsimp only at h; rw [Fin.mk.injEq] at h; exact Fin.ext h⟩
      have hf : univ.filter (fun j : Fin b ↦ j.1 < s) = univ.map e := by
        ext j
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map, e, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
      rw [hf, Finset.card_map, Finset.card_fin]
  simp_rw [hdeg]
  rw [Finset.sum_ite]
  have hlt_a : #(univ.filter fun i : Fin a ↦ i.1 < s) = s := by
    let e : Fin s ↪ Fin a := ⟨fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.isLt hsa⟩,
      fun r₁ r₂ h ↦ by dsimp only at h; rw [Fin.mk.injEq] at h; exact Fin.ext h⟩
    have hf : univ.filter (fun i : Fin a ↦ i.1 < s) = univ.map e := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map, e, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
    rw [hf, Finset.card_map, Finset.card_fin]
  have hge_a : #(univ.filter fun i : Fin a ↦ ¬ i.1 < s) = a - s := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin a)))
      (fun i : Fin a ↦ i.1 < s)
    simp only [card_univ, Fintype.card_fin] at hsum
    omega
  simp only [Finset.sum_const, smul_eq_mul, hlt_a, hge_a]
  ring

/-- Any connected bipartite graph `H ≤ completeBipartiteGraph (Fin p) (Fin q)` with `s + 1 ≤ p`
and `s + 1 ≤ q` does not embed into `twoCompleteBipartiteGraph s a b`. -/
theorem free_twoCompleteBipartiteGraph_of_part_gt {s a b p q : ℕ}
    {H : SimpleGraph (Fin p ⊕ Fin q)} (hconn : H.Connected)
    (hH : H ≤ completeBipartiteGraph (Fin p) (Fin q)) (hp : s + 1 ≤ p) (hq : s + 1 ≤ q) :
    H.Free (twoCompleteBipartiteGraph s a b) := by
  rintro ⟨f⟩
  obtain ⟨x₀⟩ := hconn.nonempty
  let side : Fin a ⊕ Fin b → Bool
    | .inl i => decide (i.1 < s)
    | .inr j => decide (s ≤ j.1)
  have h_inv : ∀ {u v : Fin p ⊕ Fin q} (w : H.Walk u v), side (f u) = side (f v) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u z v hadj _ ih =>
      have hadjG := f.toHom.map_adj hadj
      have hstep : side (f u) = side (f z) := by
        rcases hfu : f u with iu | ju <;> rcases hfz : f z with iz | jz <;>
          simp [hfu, hfz] at hadjG
        · simp only [side, decide_eq_decide]; omega
        · simp only [side, decide_eq_decide]; omega
      exact hstep.trans ih
  have hall : ∀ x : Fin p ⊕ Fin q, side (f x) = side (f x₀) := fun x ↦
    h_inv (hconn.preconnected x x₀).some
  by_cases hside : side (f x₀) = true
  · have hmem : ∀ x : Fin p ⊕ Fin q,
        (∃ i : Fin a, f x = .inl i ∧ i.1 < s) ∨ (∃ j : Fin b, f x = .inr j) := by
      intro x
      have hx := hall x; rw [hside] at hx
      rcases hfx : f x with i | j
      · simp only [hfx, side, decide_eq_true_eq] at hx
        exact Or.inl ⟨i, rfl, hx⟩
      · exact Or.inr ⟨j, rfl⟩
    let g : Fin p ⊕ Fin q → Fin s ⊕ Fin b := fun x ↦
      if h : (f x).isLeft then
        .inl ⟨((f x).getLeft h).1, by
          rcases hmem x with ⟨i', h', hlt⟩ | ⟨j', h'⟩
          · simp [h', hlt]
          · simp [h'] at h⟩
      else
        .inr ((f x).getRight (by cases hfx : f x <;> simp [hfx] at h ⊢))
    have hg_inl : ∀ (x : Fin p ⊕ Fin q) (i : Fin a), f x = .inl i →
        ∃ (hlt : i.1 < s), g x = .inl ⟨i.1, hlt⟩ := by
      intro x i hi
      have hleft : (f x).isLeft = true := by simp [hi]
      have hlt : i.1 < s := by
        rcases hmem x with ⟨i', h', hlt⟩ | ⟨_, h'⟩
        · rw [hi] at h'; cases h'; exact hlt
        · rw [hi] at h'; cases h'
      refine ⟨hlt, ?_⟩
      simp only [g, hleft]
      simp [hi]
    have hg_inr : ∀ (x : Fin p ⊕ Fin q) (j : Fin b), f x = .inr j → g x = .inr j := by
      intro x j hj
      have hleft : ¬ (f x).isLeft = true := by simp [hj]
      simp only [g, hleft]
      simp [hj]
    have hginj : Function.Injective g := by
      intro x₁ x₂ heq
      apply f.injective
      rcases h1 : f x₁ with i₁ | j₁ <;> rcases h2 : f x₂ with i₂ | j₂
      · obtain ⟨_, eg1⟩ := hg_inl x₁ i₁ h1
        obtain ⟨_, eg2⟩ := hg_inl x₂ i₂ h2
        rw [eg1, eg2, Sum.inl.injEq, Fin.mk.injEq] at heq
        congr 1; ext; exact heq
      · obtain ⟨_, eg1⟩ := hg_inl x₁ i₁ h1
        rw [eg1, hg_inr x₂ j₂ h2] at heq
        nomatch heq
      · obtain ⟨_, eg2⟩ := hg_inl x₂ i₂ h2
        rw [hg_inr x₁ j₁ h1, eg2] at heq
        nomatch heq
      · rw [hg_inr x₁ j₁ h1, hg_inr x₂ j₂ h2] at heq
        congr 1; exact Sum.inr.inj heq
    have hcopy : H ⊑ completeBipartiteGraph (Fin s) (Fin b) :=
      ⟨⟨⟨g, fun {u v} hadj ↦ by
        have hadjK : (completeBipartiteGraph (Fin a) (Fin b)).Adj (f u) (f v) :=
          (twoCompleteBipartiteGraph_le s a b) (f.toHom.map_adj hadj)
        rcases h1 : f u with i₁ | j₁ <;> rcases h2 : f v with i₂ | j₂
        · simp [h1, h2] at hadjK
        · obtain ⟨_, eg1⟩ := hg_inl u i₁ h1
          rw [eg1, hg_inr v j₂ h2]; simp
        · obtain ⟨_, eg2⟩ := hg_inl v i₂ h2
          rw [hg_inr u j₁ h1, eg2]; simp
        · simp [h1, h2] at hadjK⟩, hginj⟩⟩
    rcases part_le_of_isContained_completeBipartiteGraph hconn hH hcopy with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
      omega
  · have hfalse : side (f x₀) = false := Bool.eq_false_iff.mpr hside
    have hmem : ∀ x : Fin p ⊕ Fin q,
        (∃ i : Fin a, f x = .inl i) ∨ (∃ j : Fin b, f x = .inr j ∧ j.1 < s) := by
      intro x
      have hx := hall x; rw [hfalse] at hx
      rcases hfx : f x with i | j <;> simp [hfx, side] at hx ⊢
      omega
    let g : Fin p ⊕ Fin q → Fin a ⊕ Fin s := fun x ↦
      if h : (f x).isLeft then
        .inl ((f x).getLeft h)
      else
        .inr ⟨((f x).getRight (by cases hfx : f x <;> simp [hfx] at h ⊢)).1, by
          rcases hmem x with ⟨_, h'⟩ | ⟨j', h', hlt⟩
          · simp [h'] at h
          · simp [h', hlt]⟩
    have hg_inl : ∀ (x : Fin p ⊕ Fin q) (i : Fin a), f x = .inl i → g x = .inl i := by
      intro x i hi
      have hleft : (f x).isLeft = true := by simp [hi]
      simp only [g, hleft]
      simp [hi]
    have hg_inr : ∀ (x : Fin p ⊕ Fin q) (j : Fin b), f x = .inr j →
        ∃ (hlt : j.1 < s), g x = .inr ⟨j.1, hlt⟩ := by
      intro x j hj
      have hleft : ¬ (f x).isLeft = true := by simp [hj]
      have hlt : j.1 < s := by
        rcases hmem x with ⟨_, h'⟩ | ⟨j', h', hlt⟩
        · rw [hj] at h'; cases h'
        · rw [hj] at h'; cases h'; exact hlt
      refine ⟨hlt, ?_⟩
      simp only [g, hleft]
      simp [hj]
    have hginj : Function.Injective g := by
      intro x₁ x₂ heq
      apply f.injective
      rcases h1 : f x₁ with i₁ | j₁ <;> rcases h2 : f x₂ with i₂ | j₂
      · rw [hg_inl x₁ i₁ h1, hg_inl x₂ i₂ h2] at heq
        congr 1; exact Sum.inl.inj heq
      · obtain ⟨_, eg2⟩ := hg_inr x₂ j₂ h2
        rw [hg_inl x₁ i₁ h1, eg2] at heq
        nomatch heq
      · obtain ⟨_, eg1⟩ := hg_inr x₁ j₁ h1
        rw [eg1, hg_inl x₂ i₂ h2] at heq
        nomatch heq
      · obtain ⟨_, eg1⟩ := hg_inr x₁ j₁ h1
        obtain ⟨_, eg2⟩ := hg_inr x₂ j₂ h2
        rw [eg1, eg2, Sum.inr.injEq, Fin.mk.injEq] at heq
        congr 1; ext; exact heq
    have hcopy : H ⊑ completeBipartiteGraph (Fin a) (Fin s) :=
      ⟨⟨⟨g, fun {u v} hadj ↦ by
        have hadjK : (completeBipartiteGraph (Fin a) (Fin b)).Adj (f u) (f v) :=
          (twoCompleteBipartiteGraph_le s a b) (f.toHom.map_adj hadj)
        rcases h1 : f u with i₁ | j₁ <;> rcases h2 : f v with i₂ | j₂
        · simp [h1, h2] at hadjK
        · obtain ⟨_, eg2⟩ := hg_inr v j₂ h2
          rw [hg_inl u i₁ h1, eg2]; simp
        · obtain ⟨_, eg1⟩ := hg_inr u j₁ h1
          rw [eg1, hg_inl v i₂ h2]; simp
        · simp [h1, h2] at hadjK⟩, hginj⟩⟩
    rcases part_le_of_isContained_completeBipartiteGraph hconn hH hcopy with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
      omega

end TwoCompleteBipartite

/-! ### 3. Block-Diagonal Complete Bipartite Graph -/

section BlockCompleteBipartite

/-- The block-diagonal spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)` with
block size `m` (`0 < m`), joining `.inl i` and `.inr j` iff `i.1 / m = j.1 / m`. -/
def blockCompleteBipartiteGraph (n m : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => i.1 / m = j.1 / m
    | .inr j, .inl i => i.1 / m = j.1 / m
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _, h | .inr _, .inr _, h => h
    | .inl _, .inr _, h | .inr _, .inl _, h => h
  loopless.irrefl | .inl _ | .inr _ => id

@[simp, grind =] lemma blockCompleteBipartiteGraph_adj_inl_inr (n m : ℕ) (i j : Fin n) :
    (blockCompleteBipartiteGraph n m).Adj (.inl i) (.inr j) ↔ i.1 / m = j.1 / m := Iff.rfl

@[simp, grind =] lemma blockCompleteBipartiteGraph_adj_inr_inl (n m : ℕ) (j i : Fin n) :
    (blockCompleteBipartiteGraph n m).Adj (.inr j) (.inl i) ↔ i.1 / m = j.1 / m := Iff.rfl

@[simp, grind =] lemma blockCompleteBipartiteGraph_adj_inl_inl (n m : ℕ) (i j : Fin n) :
    (blockCompleteBipartiteGraph n m).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp, grind =] lemma blockCompleteBipartiteGraph_adj_inr_inr (n m : ℕ) (i j : Fin n) :
    (blockCompleteBipartiteGraph n m).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

instance instDecidableRelBlockCompleteBipartiteGraphAdj (n m : ℕ) :
    DecidableRel (blockCompleteBipartiteGraph n m).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (i.1 / m = j.1 / m))
  | .inr j, .inl i => inferInstanceAs (Decidable (i.1 / m = j.1 / m))
  | .inl _, .inl _ | .inr _, .inr _ => isFalse id

/-- `blockCompleteBipartiteGraph n m` is a spanning subgraph of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem blockCompleteBipartiteGraph_le (n m : ℕ) :
    blockCompleteBipartiteGraph n m ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  intro u v hadj
  rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢

/-- `blockCompleteBipartiteGraph n m` has `(n / m) * m ^ 2 + (n % m) ^ 2` edges (`0 < m`). -/
theorem card_edgeFinset_blockCompleteBipartiteGraph {n m : ℕ} (hm : 0 < m) :
    #(blockCompleteBipartiteGraph n m).edgeFinset = (n / m) * m ^ 2 + (n % m) ^ 2 := by
  rw [← sum_degree_inl_eq_card_edgeFinset (blockCompleteBipartiteGraph_le n m)]
  have hdeg : ∀ i : Fin n, (blockCompleteBipartiteGraph n m).degree (.inl i) =
      if i.1 / m < n / m then m else n % m := by
    intro i
    rw [← card_neighborFinset_eq_degree]
    have heq : (blockCompleteBipartiteGraph n m).neighborFinset (.inl i) =
        (univ.filter fun j : Fin n ↦ i.1 / m = j.1 / m).map Function.Embedding.inr := by
      ext x
      rcases x with u | j <;> simp
    rw [heq, Finset.card_map]
    by_cases hq : i.1 / m < n / m
    · simp only [hq, ↓reduceIte]
      let e : Fin m ↪ Fin n :=
        ⟨fun r ↦ ⟨(i.1 / m) * m + r.1, by
            calc (i.1 / m) * m + r.1 < (i.1 / m) * m + m := Nat.add_lt_add_left r.isLt _
              _ = m * (i.1 / m + 1) := by ring
              _ ≤ m * (n / m) := Nat.mul_le_mul_left m (by omega)
              _ ≤ m * (n / m) + n % m := Nat.le_add_right _ _
              _ = n := Nat.div_add_mod n m⟩,
          fun r₁ r₂ h ↦ by
            dsimp only at h
            rw [Fin.mk.injEq] at h
            exact Fin.ext (Nat.add_left_cancel h)⟩
      have hf : univ.filter (fun j : Fin n ↦ i.1 / m = j.1 / m) = univ.map e := by
        ext j
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map, e, Fin.ext_iff]
        refine ⟨fun hdiv ↦ ⟨⟨j.1 % m, Nat.mod_lt _ hm⟩, ?_⟩, ?_⟩
        · change (i.1 / m) * m + j.1 % m = j.1
          rw [hdiv, Nat.mul_comm (j.1 / m)]
          exact Nat.div_add_mod j.1 m
        · rintro ⟨r, hr⟩
          rw [← hr]
          change i.1 / m = ((i.1 / m) * m + r.1) / m
          rw [Nat.add_comm ((i.1 / m) * m), Nat.add_mul_div_right _ _ hm,
            Nat.div_eq_of_lt r.isLt, zero_add]
      rw [hf, Finset.card_map, Finset.card_fin]
    · simp only [hq, ↓reduceIte]
      have hq_eq : i.1 / m = n / m :=
        le_antisymm (Nat.div_le_div_right (le_of_lt i.isLt)) (not_lt.mp hq)
      let e : Fin (n % m) ↪ Fin n :=
        ⟨fun r ↦ ⟨(n / m) * m + r.1, by
            calc (n / m) * m + r.1 < m * (n / m) + n % m := by
                  rw [Nat.mul_comm (n / m)]; exact Nat.add_lt_add_left r.isLt _
              _ = n := Nat.div_add_mod n m⟩,
          fun r₁ r₂ h ↦ by
            dsimp only at h
            rw [Fin.mk.injEq] at h
            exact Fin.ext (Nat.add_left_cancel h)⟩
      have hf : univ.filter (fun j : Fin n ↦ i.1 / m = j.1 / m) = univ.map e := by
        ext j
        simp only [mem_filter, mem_univ, true_and, Finset.mem_map, e, Fin.ext_iff, hq_eq]
        refine ⟨fun hdiv ↦ ⟨⟨j.1 % m, ?_⟩, ?_⟩, ?_⟩
        · have h1 := Nat.div_add_mod j.1 m
          have h2 := Nat.div_add_mod n m
          have hj := j.isLt
          rw [← hdiv] at h1
          omega
        · change (n / m) * m + j.1 % m = j.1
          rw [hdiv, Nat.mul_comm (j.1 / m)]
          exact Nat.div_add_mod j.1 m
        · rintro ⟨r, hr⟩
          rw [← hr]
          change n / m = ((n / m) * m + r.1) / m
          rw [Nat.add_comm ((n / m) * m), Nat.add_mul_div_right _ _ hm,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt (Nat.le_of_lt (Nat.mod_lt n hm))),
            zero_add]
      rw [hf, Finset.card_map, Finset.card_fin]
  simp_rw [hdeg]
  rw [Finset.sum_ite]
  have hlt_cnt : #(univ.filter fun i : Fin n ↦ i.1 / m < n / m) = (n / m) * m := by
    let f : Fin (n / m) × Fin m → Fin n := fun p ↦ ⟨p.1.1 * m + p.2.1, by
      calc p.1.1 * m + p.2.1 < p.1.1 * m + m := Nat.add_lt_add_left p.2.isLt _
        _ = m * (p.1.1 + 1) := by ring
        _ ≤ m * (n / m) := Nat.mul_le_mul_left m (by omega)
        _ ≤ m * (n / m) + n % m := Nat.le_add_right _ _
        _ = n := Nat.div_add_mod n m⟩
    let e : Fin (n / m) × Fin m ↪ Fin n :=
      ⟨f, fun p₁ p₂ h ↦ by
        simp only [f, Fin.mk.injEq] at h
        have h1 : (p₁.1.1 * m + p₁.2.1) / m = p₁.1.1 := by
          rw [Nat.add_comm (p₁.1.1 * m), Nat.add_mul_div_right _ _ hm,
            Nat.div_eq_of_lt p₁.2.isLt, zero_add]
        have h2 : (p₂.1.1 * m + p₂.2.1) / m = p₂.1.1 := by
          rw [Nat.add_comm (p₂.1.1 * m), Nat.add_mul_div_right _ _ hm,
            Nat.div_eq_of_lt p₂.2.isLt, zero_add]
        have hq_eq : p₁.1.1 = p₂.1.1 := by rw [← h1, ← h2, h]
        have h' : p₂.1.1 * m + p₁.2.1 = p₂.1.1 * m + p₂.2.1 := by
          calc p₂.1.1 * m + p₁.2.1 = p₁.1.1 * m + p₁.2.1 := by rw [hq_eq]
            _ = p₂.1.1 * m + p₂.2.1 := h
        have hr_eq : p₁.2.1 = p₂.2.1 := Nat.add_left_cancel h'
        exact Prod.ext (Fin.ext hq_eq) (Fin.ext hr_eq)⟩
    have hf : univ.filter (fun i : Fin n ↦ i.1 / m < n / m) = univ.map e := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
      refine ⟨fun hdiv ↦ ⟨(⟨i.1 / m, hdiv⟩, ⟨i.1 % m, Nat.mod_lt _ hm⟩), ?_⟩, ?_⟩
      · change (i.1 / m) * m + i.1 % m = i.1
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i.1 m
      · rintro ⟨⟨q, r⟩, hr⟩
        change q.1 * m + r.1 = i.1 at hr
        rw [← hr, Nat.add_comm (q.1 * m), Nat.add_mul_div_right _ _ hm,
          Nat.div_eq_of_lt r.isLt, zero_add]
        exact q.isLt
    rw [hf, Finset.card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hge_cnt : #(univ.filter fun i : Fin n ↦ ¬ i.1 / m < n / m) = n % m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n ↦ i.1 / m < n / m)
    simp only [card_univ, Fintype.card_fin] at hsum
    have := Nat.div_add_mod n m
    nlinarith
  simp only [Finset.sum_const, smul_eq_mul, hlt_cnt, hge_cnt]
  ring

/-- Any connected bipartite graph `H ≤ completeBipartiteGraph (Fin p) (Fin q)` with `m + 1 ≤ q`
(or `m + 1 ≤ p`) does not embed into `blockCompleteBipartiteGraph n m` (`0 < m`). -/
theorem free_blockCompleteBipartiteGraph_of_part_gt {n m p q : ℕ} (hm : 0 < m)
    {H : SimpleGraph (Fin p ⊕ Fin q)} (hconn : H.Connected)
    (hH : H ≤ completeBipartiteGraph (Fin p) (Fin q)) (hmax : m + 1 ≤ max p q) :
    H.Free (blockCompleteBipartiteGraph n m) := by
  rintro ⟨f⟩
  obtain ⟨x₀⟩ := hconn.nonempty
  let blk : Fin n ⊕ Fin n → ℕ
    | .inl i => i.1 / m
    | .inr j => j.1 / m
  have h_inv : ∀ {u v : Fin p ⊕ Fin q} (w : H.Walk u v), blk (f u) = blk (f v) := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u z v hadj _ ih =>
      have hadjG : (blockCompleteBipartiteGraph n m).Adj (f u) (f z) := f.toHom.map_adj hadj
      have hstep : blk (f u) = blk (f z) := by
        rcases hfu : f u with iu | ju <;> rcases hfz : f z with iz | jz <;>
          simp only [hfu, hfz, blk, blockCompleteBipartiteGraph_adj_inl_inr,
            blockCompleteBipartiteGraph_adj_inr_inl, blockCompleteBipartiteGraph_adj_inl_inl,
            blockCompleteBipartiteGraph_adj_inr_inr] at hadjG ⊢
        · exact hadjG
        · exact hadjG.symm
      exact hstep.trans ih
  let c := blk (f x₀)
  have hall : ∀ x : Fin p ⊕ Fin q, blk (f x) = c := fun x ↦
    h_inv (hconn.preconnected x x₀).some
  let g : Fin p ⊕ Fin q → Fin m ⊕ Fin m := fun x ↦ match f x with
    | .inl i => .inl ⟨i.1 % m, Nat.mod_lt _ hm⟩
    | .inr j => .inr ⟨j.1 % m, Nat.mod_lt _ hm⟩
  have hginj : Function.Injective g := by
    intro x₁ x₂ heq
    apply f.injective
    have hc1 := hall x₁
    have hc2 := hall x₂
    rcases h1 : f x₁ with i₁ | j₁ <;> rcases h2 : f x₂ with i₂ | j₂ <;>
      simp only [g, h1, h2, blk, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at heq hc1 hc2
    · have hdiv1 := Nat.div_add_mod i₁.1 m
      have hdiv2 := Nat.div_add_mod i₂.1 m
      rw [hc1] at hdiv1; rw [hc2] at hdiv2
      congr 1; ext; omega
    · nomatch heq
    · nomatch heq
    · have hdiv1 := Nat.div_add_mod j₁.1 m
      have hdiv2 := Nat.div_add_mod j₂.1 m
      rw [hc1] at hdiv1; rw [hc2] at hdiv2
      congr 1; ext; omega
  have hcopy : H ⊑ completeBipartiteGraph (Fin m) (Fin m) :=
    ⟨⟨⟨g, fun {u v} hadj ↦ by
      have hadjK := (blockCompleteBipartiteGraph_le n m) (f.toHom.map_adj hadj)
      rcases h1 : f u with i₁ | j₁ <;> rcases h2 : f v with i₂ | j₂ <;>
        simp [g, h1, h2] at hadjK ⊢⟩, hginj⟩⟩
  rcases part_le_of_isContained_completeBipartiteGraph hconn hH hcopy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    omega

end BlockCompleteBipartite

end Papers.arxiv_2502_09052
