module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Domination.Unique

/-!
# Perfectly Dominated Extremal Graphs Attaining Fischermann's Bound

Formalization of the general extremal graph construction of Garrison Koch and Darren Narayan,
*Maximal bipartite graphs with a unique minimum dominating set* (`arXiv:2511.01719`, v1): for
every $g \ge 2$ and $n \ge 3g$, there exists a perfectly dominated, uniquely dominatable simple
graph on $n$ vertices without isolated vertices, with domination number $g$ and edge count
$\mathbf{m}(n, g) = \binom{n - g}{2} - g(g - 2)$ attaining Fischermann's bound.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Vertex carrier and equivalence**: `FischermannPerfVert`, `fischermannPerfVertEquiv`.
- **Extremal graph construction**: `fischermannPerfectGraph`, `fischermannPerfectGraph_adj`,
  `fischermannPerfectDomSet`, `mem_fischermannPerfectDomSet`, `card_fischermannPerfectDomSet`.
- **Graph properties**: `fischermannPerfectGraph_no_isolated`,
  `fischermannPerfectGraph_isPerfectDominatingSet`, `fischermannPerfectGraph_dominationNumber`,
  `fischermannPerfectGraph_isUniqueMinDominatingSet`, `fischermannPerfectGraph_ncard_edgeSet`.
- **Main theorem**:
  `exists_isPerfectlyDominated_hasUniqueMinDominatingSet_fischermannBound`.

## Source correspondence

Corresponds to `PaperDraft.tex`, Section 2.4:
- `\label{thm:PerfectGraphAllG}`:
  `exists_isPerfectlyDominated_hasUniqueMinDominatingSet_fischermannBound`
  (via `fischermannPerfectGraph` and its structural properties).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Vertex Partition and Equivalence -/

section Vertices

/-- Explicit vertex partition $D \sqcup A \sqcup B \sqcup R$ of size $3g + r$, where
`Sum.inl i` represents $x_i \in D$, `Sum.inr (.inl i)` represents $a_i \in A$,
`Sum.inr (.inr (.inl i))` represents $b_i \in B$, and `Sum.inr (.inr (.inr m))` represents
$r_m \in R$ (all 0-indexed). -/
abbrev FischermannPerfVert (g r : ℕ) : Type := Fin g ⊕ Fin g ⊕ Fin g ⊕ Fin r

/-- Canonical equivalence between `FischermannPerfVert g (n - 3 * g)` and `Fin n` when
$3g \le n$. -/
def fischermannPerfVertEquiv (n g : ℕ) (hn : 3 * g ≤ n) :
    FischermannPerfVert g (n - 3 * g) ≃ Fin n :=
  (Equiv.sumCongr (.refl _)
    ((Equiv.sumCongr (.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

end Vertices

/-! ### 2. Extremal Graph Construction and Adjacency API -/

section GraphDef

/-- The Koch–Narayan perfectly dominated extremal graph on $3g + r$ vertices $D \sqcup A \sqcup B
\sqcup R$, attaining Fischermann's edge bound $\mathbf{m}(3g + r, g)$ for $g \ge 2$. -/
def fischermannPerfectGraph (g r : ℕ) : SimpleGraph (FischermannPerfVert g r) where
  Adj
    | .inl i, .inr (.inl j) => i = j
    | .inr (.inl j), .inl i => i = j
    | .inl i, .inr (.inr (.inl j)) => i = j
    | .inr (.inr (.inl j)), .inl i => i = j
    | .inl i, .inr (.inr (.inr _)) => i.val = 0
    | .inr (.inr (.inr _)), .inl i => i.val = 0
    | .inr (.inr (.inl i)), .inr (.inl j) => j.val < i.val
    | .inr (.inl j), .inr (.inr (.inl i)) => j.val < i.val
    | .inr (.inr (.inl i)), .inr (.inr (.inr _)) => 0 < i.val
    | .inr (.inr (.inr _)), .inr (.inr (.inl i)) => 0 < i.val
    | .inr (.inl i), .inr (.inl j) => i ≠ j
    | .inr (.inr (.inr m)), .inr (.inr (.inr m')) => m ≠ m'
    | .inr (.inl _), .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inr (.inl _) => True
    | _, _ => False
  symm.symm u v h := by
    rcases u with i | i | i | m <;> rcases v with j | j | j | m' <;>
      first | exact h | exact h.symm
  loopless.irrefl u h := by
    rcases u with i | i | i | m <;> simp at h

/-- Adjacency characterization for `fischermannPerfectGraph g r` across the partition
$D \sqcup A \sqcup B \sqcup R$. -/
lemma fischermannPerfectGraph_adj (g r : ℕ) (u v : FischermannPerfVert g r) :
    (fischermannPerfectGraph g r).Adj u v ↔
      match u, v with
      | .inl i, .inr (.inl j) => i = j
      | .inr (.inl j), .inl i => i = j
      | .inl i, .inr (.inr (.inl j)) => i = j
      | .inr (.inr (.inl j)), .inl i => i = j
      | .inl i, .inr (.inr (.inr _)) => i.val = 0
      | .inr (.inr (.inr _)), .inl i => i.val = 0
      | .inr (.inr (.inl i)), .inr (.inl j) => j.val < i.val
      | .inr (.inl j), .inr (.inr (.inl i)) => j.val < i.val
      | .inr (.inr (.inl i)), .inr (.inr (.inr _)) => 0 < i.val
      | .inr (.inr (.inr _)), .inr (.inr (.inl i)) => 0 < i.val
      | .inr (.inl i), .inr (.inl j) => i ≠ j
      | .inr (.inr (.inr m)), .inr (.inr (.inr m')) => m ≠ m'
      | .inr (.inl _), .inr (.inr (.inr _)) => True
      | .inr (.inr (.inr _)), .inr (.inl _) => True
      | _, _ => False := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inl_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inl i) (.inl j) ↔ False := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inl_inr_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inl i) (.inr (.inl j)) ↔ i = j := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inl_inr_inr_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inl i) (.inr (.inr (.inl j))) ↔ i = j := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inl_inr_inr_inr (g r : ℕ) (i : Fin g) (m : Fin r) :
    (fischermannPerfectGraph g r).Adj (.inl i) (.inr (.inr (.inr m))) ↔ i.val = 0 := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inl_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inl i)) (.inl j) ↔ j = i := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inl_inr_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i ≠ j := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inl_inr_inr_inl (g r : ℕ) (j i : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inl j)) (.inr (.inr (.inl i))) ↔ j.val < i.val :=
  Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inl_inr_inr_inr (g r : ℕ) (i : Fin g) (m : Fin r) :
    (fischermannPerfectGraph g r).Adj (.inr (.inl i)) (.inr (.inr (.inr m))) ↔ True := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inl_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inl i))) (.inl j) ↔ j = i := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inl_inr_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inl i))) (.inr (.inl j)) ↔ j.val < i.val :=
  Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inl_inr_inr_inl (g r : ℕ) (i j : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inl i))) (.inr (.inr (.inl j))) ↔ False :=
  Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inl_inr_inr_inr (g r : ℕ) (i : Fin g) (m : Fin r) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inl i))) (.inr (.inr (.inr m))) ↔
      0 < i.val :=
  Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inr_inl (g r : ℕ) (m : Fin r) (i : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inr m))) (.inl i) ↔ i.val = 0 := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inr_inr_inl (g r : ℕ) (m : Fin r) (i : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inr m))) (.inr (.inl i)) ↔ True := Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inr_inr_inr_inl (g r : ℕ) (m : Fin r) (i : Fin g) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inr m))) (.inr (.inr (.inl i))) ↔
      0 < i.val :=
  Iff.rfl

@[simp]
lemma fischermannPerfectGraph_adj_inr_inr_inr_inr_inr_inr (g r : ℕ) (m m' : Fin r) :
    (fischermannPerfectGraph g r).Adj (.inr (.inr (.inr m))) (.inr (.inr (.inr m'))) ↔
      m ≠ m' :=
  Iff.rfl

/-- The canonical dominating set $D = \{x_i \mid i \in \mathrm{Fin}\; g\}$ of
`fischermannPerfectGraph g r`. -/
def fischermannPerfectDomSet (g r : ℕ) : Finset (FischermannPerfVert g r) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp]
lemma mem_fischermannPerfectDomSet {g r : ℕ} (v : FischermannPerfVert g r) :
    v ∈ fischermannPerfectDomSet g r ↔ ∃ i : Fin g, v = .inl i := by
  simp only [fischermannPerfectDomSet, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and]
  exact exists_congr fun _ ↦ eq_comm

@[simp]
lemma card_fischermannPerfectDomSet (g r : ℕ) :
    (fischermannPerfectDomSet g r).card = g := by
  simp [fischermannPerfectDomSet]

end GraphDef

/-! ### 3. Domination, Perfect Domination, and Uniqueness -/

section DominationProperties

/-- `fischermannPerfectGraph g r` has no isolated vertices whenever $g \ge 1$. -/
theorem fischermannPerfectGraph_no_isolated {g r : ℕ} (hg : 1 ≤ g)
    (v : FischermannPerfVert g r) :
    ∃ u, (fischermannPerfectGraph g r).Adj v u := by
  rcases v with i | i | i | _
  · exact ⟨.inr (.inl i), by simp⟩
  · exact ⟨.inl i, by simp⟩
  · exact ⟨.inl i, by simp⟩
  · exact ⟨.inl ⟨0, hg⟩, by simp⟩

private lemma fischermannPerfectGraph_pairwiseDisjoint_closedNeighborSet (g r : ℕ) :
    ((fischermannPerfectDomSet g r : Set (FischermannPerfVert g r))).PairwiseDisjoint
      (fischermannPerfectGraph g r).closedNeighborSet := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  rw [Finset.mem_coe, mem_fischermannPerfectDomSet] at hd₁ hd₂
  obtain ⟨i, rfl⟩ := hd₁
  obtain ⟨j, rfl⟩ := hd₂
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  rw [mem_closedNeighborSet] at hy₁ hy₂
  rcases y with k | k | k | m
  · rcases hy₁ with h₁ | h₁
    · rcases hy₂ with h₂ | h₂
      · exact hij (Sum.inl.inj h₁ |>.symm.trans (Sum.inl.inj h₂))
      · simp at h₂
    · simp at h₁
  · rcases hy₁ with h₁ | h₁
    · simp at h₁
    · rcases hy₂ with h₂ | h₂
      · simp at h₂
      · simp only [fischermannPerfectGraph_adj_inl_inr_inl] at h₁ h₂
        exact hij (h₁.trans h₂.symm)
  · rcases hy₁ with h₁ | h₁
    · simp at h₁
    · rcases hy₂ with h₂ | h₂
      · simp at h₂
      · simp only [fischermannPerfectGraph_adj_inl_inr_inr_inl] at h₁ h₂
        exact hij (h₁.trans h₂.symm)
  · rcases hy₁ with h₁ | h₁
    · simp at h₁
    · rcases hy₂ with h₂ | h₂
      · simp at h₂
      · simp only [fischermannPerfectGraph_adj_inl_inr_inr_inr] at h₁ h₂
        exact hij (Fin.ext (h₁.trans h₂.symm))

/-- The set `fischermannPerfectDomSet g r` is a perfect dominating set of
`fischermannPerfectGraph g r` for $g \ge 1$. -/
theorem fischermannPerfectGraph_isPerfectDominatingSet {g r : ℕ} (hg : 1 ≤ g) :
    (fischermannPerfectGraph g r).IsPerfectDominatingSet (fischermannPerfectDomSet g r) := by
  rw [isPerfectDominatingSet_iff_pairwiseDisjoint_closedNeighborSet]
  refine ⟨fun u hu ↦ ?_, fischermannPerfectGraph_pairwiseDisjoint_closedNeighborSet g r⟩
  rcases u with i | i | i | _
  · exact absurd (by simp) hu
  · exact ⟨.inl i, by simp, by simp⟩
  · exact ⟨.inl i, by simp, by simp⟩
  · exact ⟨.inl ⟨0, hg⟩, by simp, by simp⟩

/-- The domination number of `fischermannPerfectGraph g r` equals $g$ for $g \ge 1$. -/
theorem fischermannPerfectGraph_dominationNumber {g r : ℕ} (hg : 1 ≤ g) :
    (fischermannPerfectGraph g r).dominationNumber = g :=
  (fischermannPerfectGraph_isPerfectDominatingSet hg).isMinDominatingSet.card_eq.symm.trans
    (card_fischermannPerfectDomSet g r)

/-- For $g \ge 1$, `fischermannPerfectDomSet g r` is the unique minimum dominating set of
`fischermannPerfectGraph g r`. -/
theorem fischermannPerfectGraph_isUniqueMinDominatingSet {g r : ℕ} (hg : 1 ≤ g) :
    (fischermannPerfectGraph g r).IsUniqueMinDominatingSet (fischermannPerfectDomSet g r) := by
  rw [isUniqueMinDominatingSet_iff]
  refine ⟨(fischermannPerfectGraph_isPerfectDominatingSet hg).isMinDominatingSet, fun K hK ↦ ?_⟩
  have hKdom : (fischermannPerfectGraph g r).IsDominatingSet
      (K : Set (FischermannPerfVert g r)) := hK.isDominatingSet
  have hKcard : K.card = (fischermannPerfectDomSet g r).card := by
    rw [hK.card_eq, fischermannPerfectGraph_dominationNumber hg, card_fischermannPerfectDomSet]
  have hdisj := fischermannPerfectGraph_pairwiseDisjoint_closedNeighborSet g r
  have huniq : ∀ i : Fin g,
      ∃! k, k ∈ K ∧ k ∈ (fischermannPerfectGraph g r).closedNeighborSet (.inl i) := fun i ↦
    existsUnique_mem_closedNeighborSet_of_isDominatingSet_of_card_eq
      hdisj hKdom hKcard (by simp)
  choose k hk_spec hk_uniq using huniq
  have hK_eq_k : ∀ v ∈ K, ∃ i : Fin g, v = k i := fun v hv ↦ by
    obtain ⟨d, ⟨hdD, hvd⟩, _⟩ :=
      existsUnique_mem_of_mem_isDominatingSet_of_card_eq hdisj hKdom hKcard hv
    rw [mem_fischermannPerfectDomSet] at hdD
    obtain ⟨i, rfl⟩ := hdD
    exact ⟨i, hk_uniq i v ⟨hv, hvd⟩⟩
  have hdom_k : ∀ u : FischermannPerfVert g r,
      ∃ i : Fin g, k i ∈ (fischermannPerfectGraph g r).closedNeighborSet u := fun u ↦ by
    by_cases hu : u ∈ K
    · obtain ⟨i, hi⟩ := hK_eq_k u hu
      exact ⟨i, hi ▸ (fischermannPerfectGraph g r).self_mem_closedNeighborSet u⟩
    · obtain ⟨v, hvK, huv⟩ := hKdom u hu
      obtain ⟨i, hi⟩ := hK_eq_k v hvK
      exact ⟨i, hi ▸ Or.inr huv⟩
  have hk_cases : ∀ j : Fin g,
      k j = .inl j ∨ k j = .inr (.inl j) ∨ k j = .inr (.inr (.inl j)) ∨
        (j.val = 0 ∧ ∃ m, k j = .inr (.inr (.inr m))) := by
    intro j
    have hkj := (hk_spec j).2
    rw [mem_closedNeighborSet] at hkj
    rcases hkj with hkj | hkj
    · exact Or.inl hkj
    · rcases h_val : k j with m | m | m | m <;> rw [h_val] at hkj
      · simp at hkj
      · simp only [fischermannPerfectGraph_adj_inl_inr_inl] at hkj
        exact Or.inr (Or.inl (hkj ▸ rfl))
      · simp only [fischermannPerfectGraph_adj_inl_inr_inr_inl] at hkj
        exact Or.inr (Or.inr (Or.inl (hkj ▸ rfl)))
      · simp only [fischermannPerfectGraph_adj_inl_inr_inr_inr] at hkj
        exact Or.inr (Or.inr (Or.inr ⟨hkj, m, rfl⟩))
  have hk_xb : ∀ (n : ℕ) (hn : n < g),
      k ⟨n, hn⟩ = .inl ⟨n, hn⟩ ∨ k ⟨n, hn⟩ = .inr (.inr (.inl ⟨n, hn⟩)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let i : Fin g := ⟨n, hn⟩
      obtain ⟨j, hmem⟩ := hdom_k (.inr (.inr (.inl i)))
      have hji : j = i := by
        by_contra hne
        rcases Nat.lt_trichotomy j.val i.val with hlt | heq | hgt
        · have hj_xb : k j = .inl j ∨ k j = .inr (.inr (.inl j)) := by
            simpa [Fin.eta] using ih j.val hlt j.isLt
          rcases hj_xb with hkj | hkj <;> rw [hkj, mem_closedNeighborSet] at hmem
          · rcases hmem with hmem | hmem
            · exact absurd hmem (by simp)
            · simp only [fischermannPerfectGraph_adj_inr_inr_inl_inl] at hmem
              exact hne hmem
          · rcases hmem with hmem | hmem
            · exact hne (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hmem)))
            · exact absurd hmem (by simp)
        · exact hne (Fin.ext heq)
        · rcases hk_cases j with hkj | hkj | hkj | ⟨hj0, _⟩
          · rw [hkj, mem_closedNeighborSet] at hmem
            rcases hmem with hmem | hmem
            · exact absurd hmem (by simp)
            · simp only [fischermannPerfectGraph_adj_inr_inr_inl_inl] at hmem
              exact hne hmem
          · rw [hkj, mem_closedNeighborSet] at hmem
            rcases hmem with hmem | hmem
            · exact absurd hmem (by simp)
            · simp only [fischermannPerfectGraph_adj_inr_inr_inl_inr_inl] at hmem
              omega
          · rw [hkj, mem_closedNeighborSet] at hmem
            rcases hmem with hmem | hmem
            · exact hne (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hmem)))
            · exact absurd hmem (by simp)
          · omega
      rw [hji] at hmem
      rcases hk_cases i with hki | hki | hki | ⟨hi0, m, hki⟩
      · exact Or.inl hki
      · rw [hki, mem_closedNeighborSet] at hmem
        rcases hmem with hmem | hmem
        · exact absurd hmem (by simp)
        · simp only [fischermannPerfectGraph_adj_inr_inr_inl_inr_inl] at hmem
          omega
      · exact Or.inr hki
      · rw [hki, mem_closedNeighborSet] at hmem
        rcases hmem with hmem | hmem
        · exact absurd hmem (by simp)
        · simp only [fischermannPerfectGraph_adj_inr_inr_inl_inr_inr_inr] at hmem
          omega
  have hk_x : ∀ (d : ℕ) (i : Fin g), g - 1 - i.val = d → k i = .inl i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd
      obtain ⟨j, hmem⟩ := hdom_k (.inr (.inl i))
      have hji : j = i := by
        by_contra hne
        rcases hk_xb j.val j.isLt with hkj | hkj <;> rw [Fin.eta] at hkj
        · rw [hkj, mem_closedNeighborSet] at hmem
          rcases hmem with hmem | hmem
          · exact absurd hmem (by simp)
          · simp only [fischermannPerfectGraph_adj_inr_inl_inl] at hmem
            exact hne hmem
        · rw [hkj, mem_closedNeighborSet] at hmem
          rcases hmem with hmem | hmem
          · exact absurd hmem (by simp)
          · simp only [fischermannPerfectGraph_adj_inr_inl_inr_inr_inl] at hmem
            have hlt : g - 1 - j.val < d := by omega
            have hkx := ih (g - 1 - j.val) hlt j rfl
            rw [hkx] at hkj
            exact absurd hkj (by simp)
      rw [hji] at hmem
      rcases hk_xb i.val i.isLt with hki | hki <;> rw [Fin.eta] at hki
      · exact hki
      · rw [hki, mem_closedNeighborSet] at hmem
        rcases hmem with hmem | hmem
        · exact absurd hmem (by simp)
        · simp only [fischermannPerfectGraph_adj_inr_inl_inr_inr_inl] at hmem
          omega
  have hsub : K ⊆ fischermannPerfectDomSet g r := by
    intro v hv
    obtain ⟨i, hi⟩ := hK_eq_k v hv
    rw [hi, hk_x (g - 1 - i.val) i rfl]
    simp
  exact Finset.eq_of_subset_of_card_le hsub hKcard.symm.le

end DominationProperties

/-! ### 4. Edge Count and Main Extremal Theorem -/

section EdgeCount

private lemma sum_ite_eq_one {α : Type*} [Fintype α] (a : α) [DecidablePred (· = a)] :
    (∑ x : α, if x = a then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma sum_ite_eq'_one {α : Type*} [Fintype α] (a : α) [DecidablePred (a = ·)] :
    (∑ x : α, if a = x then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single a (fun x _ hne ↦ by simp [hne.symm])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma sum_ite_ne_fin (g : ℕ) (i : Fin g) [inst : DecidablePred (i ≠ ·)] :
    (∑ j : Fin g, if i ≠ j then 1 else 0) = g - 1 := by
  classical
  have hcongr : ∀ j : Fin g, @ite ℕ (i ≠ j) (inst j) 1 0 = if i ≠ j then 1 else 0 := fun j ↦ by
    congr 1
  rw [Finset.sum_congr rfl fun j _ ↦ hcongr j]
  have hsplit : (∑ j : Fin g, (if i = j then 1 else 0)) +
      (∑ j : Fin g, (if i ≠ j then 1 else 0)) = g := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ j : Fin g, (if i = j then 1 else 0) + (if i ≠ j then 1 else 0) = 1 :=
      fun j ↦ by by_cases hij : i = j <;> simp [hij]
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j]
    simp
  have heq : (∑ j : Fin g, (if i = j then 1 else 0)) = 1 := sum_ite_eq'_one i
  omega

private lemma sum_ite_const_nat {α : Type*} [Fintype α] (p : Prop) [Decidable p] (c : ℕ) :
    (∑ _x : α, if p then c else 0) = if p then Fintype.card α * c else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma degree_fischermann_inl (g r : ℕ) [DecidableRel (fischermannPerfectGraph g r).Adj]
    (i : Fin g) :
    (fischermannPerfectGraph g r).degree (.inl i) = 2 + if i.val = 0 then r else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, fischermannPerfectGraph_adj_inl_inl,
    fischermannPerfectGraph_adj_inl_inr_inl, fischermannPerfectGraph_adj_inl_inr_inr_inl,
    fischermannPerfectGraph_adj_inl_inr_inr_inr, ite_false, Finset.sum_const_zero, zero_add]
  rw [sum_ite_eq'_one i, sum_ite_const_nat (α := Fin r) (i.val = 0) 1]
  simp only [Fintype.card_fin, mul_one]
  omega

private lemma degree_fischermann_inr_inl {g : ℕ} (hg : 1 ≤ g) (r : ℕ)
    [DecidableRel (fischermannPerfectGraph g r).Adj] (i : Fin g) :
    (fischermannPerfectGraph g r).degree (.inr (.inl i)) =
      g + r + ∑ j : Fin g, if i.val < j.val then 1 else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, fischermannPerfectGraph_adj_inr_inl_inl,
    fischermannPerfectGraph_adj_inr_inl_inr_inl,
    fischermannPerfectGraph_adj_inr_inl_inr_inr_inl,
    fischermannPerfectGraph_adj_inr_inl_inr_inr_inr,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [sum_ite_eq_one i, sum_ite_ne_fin g i]
  omega

private lemma degree_fischermann_inr_inr_inl (g r : ℕ)
    [DecidableRel (fischermannPerfectGraph g r).Adj] (i : Fin g) :
    (fischermannPerfectGraph g r).degree (.inr (.inr (.inl i))) =
      1 + (∑ j : Fin g, if j.val < i.val then 1 else 0) + if 0 < i.val then r else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, fischermannPerfectGraph_adj_inr_inr_inl_inl,
    fischermannPerfectGraph_adj_inr_inr_inl_inr_inl,
    fischermannPerfectGraph_adj_inr_inr_inl_inr_inr_inl,
    fischermannPerfectGraph_adj_inr_inr_inl_inr_inr_inr,
    ite_false, Finset.sum_const_zero, zero_add]
  rw [sum_ite_eq_one i, sum_ite_const_nat (α := Fin r) (0 < i.val) 1]
  simp only [Fintype.card_fin, mul_one, add_assoc]

private lemma degree_fischermann_inr_inr_inr {g r : ℕ} (hg : 1 ≤ g)
    [DecidableRel (fischermannPerfectGraph g r).Adj] (m : Fin r) :
    (fischermannPerfectGraph g r).degree (.inr (.inr (.inr m))) = 2 * g + r - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  simp only [Fintype.sum_sum_type, fischermannPerfectGraph_adj_inr_inr_inr_inl,
    fischermannPerfectGraph_adj_inr_inr_inr_inr_inl,
    fischermannPerfectGraph_adj_inr_inr_inr_inr_inr_inl,
    fischermannPerfectGraph_adj_inr_inr_inr_inr_inr_inr,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hzero : (∑ j : Fin g, if j.val = 0 then 1 else 0) = 1 := by
    have hiff : ∀ j : Fin g, (j.val = 0 ↔ j = ⟨0, hg⟩) := fun j ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    rw [Finset.sum_congr rfl fun j _ ↦ if_congr (hiff j) rfl rfl]
    exact sum_ite_eq_one (⟨0, hg⟩ : Fin g)
  have hpos : (∑ j : Fin g, if 0 < j.val then 1 else 0) = g - 1 := by
    have hiff : ∀ j : Fin g, (0 < j.val ↔ (⟨0, hg⟩ : Fin g) ≠ j) := fun j ↦ by
      constructor
      · intro hlt h
        rw [← h] at hlt
        exact Nat.lt_irrefl 0 hlt
      · intro hne
        exact Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz.symm)
    rw [Finset.sum_congr rfl fun j _ ↦ if_congr (hiff j) rfl rfl]
    exact sum_ite_ne_fin g ⟨0, hg⟩
  rw [hzero, hpos, sum_ite_ne_fin r m]
  have hr : 1 ≤ r := m.pos
  omega

/-- The edge count of `fischermannPerfectGraph g r` equals Fischermann's bound
$\mathbf{m}(3g + r, g)$ whenever $g \ge 2$. -/
theorem fischermannPerfectGraph_ncard_edgeSet {g r : ℕ} (hg : 2 ≤ g) :
    (fischermannPerfectGraph g r).edgeSet.ncard = fischermannBound (3 * g + r) g := by
  classical
  let G := fischermannPerfectGraph g r
  have hg1 : 1 ≤ g := by omega
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hhand : ∑ v : FischermannPerfVert g r, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsumD : ∑ i : Fin g, G.degree (.inl i) = 2 * g + r := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_fischermann_inl g r i, Finset.sum_add_distrib]
    have hiff : ∀ i : Fin g, (i.val = 0 ↔ i = ⟨0, hg1⟩) := fun i ↦
      ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    have hr : (∑ i : Fin g, if i.val = 0 then r else 0) = r := by
      rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hiff i) rfl rfl]
      simp
    rw [hr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsumAB : (∑ i : Fin g, G.degree (.inr (.inl i))) +
      (∑ i : Fin g, G.degree (.inr (.inr (.inl i)))) =
      g * (g + r) + g + g * (g - 1) + (g - 1) * r := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_fischermann_inr_inl hg1 r i,
      Finset.sum_congr rfl fun i _ ↦ degree_fischermann_inr_inr_inl g r i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hlt_sum : (∑ i : Fin g, ∑ j : Fin g, if i.val < j.val then 1 else 0) +
        (∑ i : Fin g, ∑ j : Fin g, if j.val < i.val then 1 else 0) = g * (g - 1) := by
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin g,
          (∑ j : Fin g, if i.val < j.val then 1 else 0) +
            (∑ j : Fin g, if j.val < i.val then 1 else 0) = g - 1 := fun i ↦ by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ j : Fin g,
            (if i.val < j.val then 1 else 0) + (if j.val < i.val then 1 else 0) =
              if i ≠ j then 1 else 0 := fun j ↦ by
          rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
          · have hne : i ≠ j := fun h ↦ by subst h; omega
            simp [hlt, hne, show ¬ j.val < i.val by omega]
          · have hij : i = j := Fin.ext heq
            simp [hij]
          · have hne : i ≠ j := fun h ↦ by subst h; omega
            simp [hgt, hne, show ¬ i.val < j.val by omega]
        rw [Finset.sum_congr rfl fun j _ ↦ hpt j, sum_ite_ne_fin g i]
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
      simp
    have hpos_r : (∑ i : Fin g, if 0 < i.val then r else 0) = (g - 1) * r := by
      have hsplit : (∑ i : Fin g, if i.val = 0 then r else 0) +
          (∑ i : Fin g, if 0 < i.val then r else 0) = g * r := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ i : Fin g, (if i.val = 0 then r else 0) + (if 0 < i.val then r else 0) = r :=
          fun i ↦ by rcases Nat.eq_zero_or_pos i.val with h | h <;> simp [h, Nat.ne_of_gt]
        rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
        simp
      have hzero : (∑ i : Fin g, if i.val = 0 then r else 0) = r := by
        have hiff : ∀ i : Fin g, (i.val = 0 ↔ i = ⟨0, hg1⟩) := fun i ↦
          ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
        rw [Finset.sum_congr rfl fun i _ ↦ if_congr (hiff i) rfl rfl]
        simp
      rw [hzero] at hsplit
      have hgr : (g - 1) * r + r = g * r := by
        calc (g - 1) * r + r = (g - 1) * r + 1 * r := by ring
          _ = (g - 1 + 1) * r := by rw [← add_mul]
          _ = g * r := by rw [Nat.sub_add_cancel hg1]
      omega
    have hreassoc : ∀ (S₁ S₂ S₃ : ℕ),
        (g * g + g * r + S₁) + (g * 1 + S₂ + S₃) = g * (g + r) + g + (S₁ + S₂) + S₃ := by
      intro S₁ S₂ S₃; ring
    rw [hreassoc, hlt_sum, hpos_r]
  have hsumR : ∑ m : Fin r, G.degree (.inr (.inr (.inr m))) = r * (2 * g + r - 1) := by
    rw [Finset.sum_congr rfl fun m _ ↦ degree_fischermann_inr_inr_inr hg1 m]
    simp
  have hsum_all : ∑ v : FischermannPerfVert g r, G.degree v =
      2 * g ^ 2 + 4 * r * g + 2 * g + r ^ 2 - r := by
    have hsplit : ∑ v : FischermannPerfVert g r, G.degree v =
        (∑ i : Fin g, G.degree (.inl i)) +
          ((∑ i : Fin g, G.degree (.inr (.inl i))) +
            (∑ i : Fin g, G.degree (.inr (.inr (.inl i))))) +
          (∑ m : Fin r, G.degree (.inr (.inr (.inr m)))) := by
      simp only [Fintype.sum_sum_type]
      ring
    rw [hsplit, hsumD, hsumAB, hsumR]
    rcases r with _ | r
    · have hg_sq : g * (g - 1) = g ^ 2 - g := by
        have hg2 : g ≤ g ^ 2 := by nlinarith
        zify [hg1, hg2]
        ring
      rw [hg_sq]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Nat.sub_zero]
      have hg2 : g ≤ g ^ 2 := by nlinarith
      zify [hg2]
      ring
    · have h1 : r + 1 ≤ 2 * g ^ 2 + 4 * (r + 1) * g + 2 * g + (r + 1) ^ 2 := by nlinarith
      have h2 : 1 ≤ 2 * g + (r + 1) := by omega
      zify [hg1, h1, h2]
      ring
  have hbound := two_mul_fischermannBound_three_mul_add (r := r) hg
  have h2 : 2 * G.edgeFinset.card = 2 * fischermannBound (3 * g + r) g :=
    hhand.symm.trans (hsum_all.trans hbound.symm)
  change G.edgeSet.ncard = fischermannBound (3 * g + r) g
  rw [hncard]
  omega

/-- **Main extremal construction** (Koch–Narayan): for every $g \ge 2$ and $n \ge 3g$, there
exists a simple graph $G$ on `Fin n` without isolated vertices, with domination number $g$, a
unique minimum dominating set, a perfect dominating set, and exactly $\mathbf{m}(n, g) =
\binom{n - g}{2} - g(g - 2)$ edges. -/
theorem exists_isPerfectlyDominated_hasUniqueMinDominatingSet_fischermannBound
    {n g : ℕ} (hg : 2 ≤ g) (hn : 3 * g ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (∀ v, ∃ u, G.Adj v u) ∧
      G.dominationNumber = g ∧
      G.HasUniqueMinDominatingSet ∧
      G.IsPerfectlyDominated ∧
      G.edgeSet.ncard = fischermannBound n g := by
  let eEquiv := fischermannPerfVertEquiv n g hn
  let G₀ := fischermannPerfectGraph g (n - 3 * g)
  let e : G₀ ≃g G₀.map eEquiv := Iso.map eEquiv G₀
  have hg1 : 1 ≤ g := by omega
  refine ⟨G₀.map eEquiv, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨u₀, hu₀⟩ := fischermannPerfectGraph_no_isolated hg1 (e.symm v)
    refine ⟨e u₀, ?_⟩
    simpa [e.apply_symm_apply v] using e.map_adj_iff.mpr hu₀
  · exact e.dominationNumber_eq.symm.trans (fischermannPerfectGraph_dominationNumber hg1)
  · exact e.hasUniqueMinDominatingSet_iff.mp
      ((hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet G₀).mpr
        ⟨fischermannPerfectDomSet g (n - 3 * g),
          fischermannPerfectGraph_isUniqueMinDominatingSet hg1⟩)
  · exact e.isPerfectlyDominated_iff.mp
      ⟨fischermannPerfectDomSet g (n - 3 * g),
        fischermannPerfectGraph_isPerfectDominatingSet hg1⟩
  · have hcard_eq : (G₀.map eEquiv).edgeSet.ncard = G₀.edgeSet.ncard := by
      simp only [Set.ncard_def]
      exact Nat.card_congr e.mapEdgeSet.symm
    rw [hcard_eq, fischermannPerfectGraph_ncard_edgeSet hg, Nat.add_sub_cancel' hn]

end EdgeCount

end Papers.arxiv_2511_01719
