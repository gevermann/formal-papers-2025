module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import Papers.arxiv_2506_06934.NonDSDoubleStars
public import Papers.arxiv_2506_06934.SchwenkRecurrence

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Starlike Structure of $P_2(1, n)$ and Schwenk Derivations of $\phi(A_a)$ and $\phi(B_a)$

This module formalizes two structural and spectral components of Emily Barranca and Michael D.
Barrus, *"A characterization of all graphs cospectral to the double star $P_2(1,n)$"*
(`arXiv:2506.06934v1`), under standard Lean axioms:

1. **Starlike tree classification of $P_2(1, n)$**: branch-vertex characterization, starlike
   property for all $n \in \mathbb{N}$, and the exact singleton branch-vertex set for $n \ge 2$.
2. **Schwenk-recurrence derivation of $\phi(A_a)$**: two-step pendant-vertex deletion via
   `charpoly_adjMatrix_of_isLeaf` and explicit induced-subgraph isomorphisms onto $K_{2, a}$,
   $K_{1, a}$, and $K_1 + K_{1, a}$.
3. **Schwenk-recurrence derivation of $\phi(B_a)$**: vertex, incident-edge, and simple-cycle
   deletion at the apex vertex via `charpoly_adjMatrix_schwenk`, partitioning all cycles through
   the apex into $4$-, $6$-, and $8$-cycles of exact counts $a$, $2a(a - 1)$, and
   $2a(a - 1)(a - 2)$ with induced complements $K_{2, a - 1}$, $K_{1, a - 2}$, and
   $(a - 3) K_1$.

## Main declarations

- `Papers.arxiv_2506_06934.isBranchVertex_doubleStar_one_iff`,
  `Papers.arxiv_2506_06934.isStarlike_doubleStar_one`,
  `Papers.arxiv_2506_06934.branchVertexFinset_doubleStar_one_of_two_le`,
  `Papers.arxiv_2506_06934.card_branchVertexFinset_doubleStar_one_of_two_le`
- `Papers.arxiv_2506_06934.isLeaf_graphA_inr_inr`,
  `Papers.arxiv_2506_06934.graphADeletePendantsIso`,
  `Papers.arxiv_2506_06934.graphADeletePendantsAndHubIso`,
  `Papers.arxiv_2506_06934.graphADeleteOnePendantAndHubIso`,
  `Papers.arxiv_2506_06934.charpoly_graphA_via_schwenk`
- `Papers.arxiv_2506_06934.neighborFinset_graphB_inl_zero`,
  `Papers.arxiv_2506_06934.graphBDeleteApexIso`,
  `Papers.arxiv_2506_06934.graphBDeleteApexAndNeighborIso`,
  `Papers.arxiv_2506_06934.card_cycleVerts_mem_cyclesContaining_graphB`,
  `Papers.arxiv_2506_06934.card_cyclesContaining_graphB_four`,
  `Papers.arxiv_2506_06934.graphBDeleteFourCycleIso`,
  `Papers.arxiv_2506_06934.card_cyclesContaining_graphB_six`,
  `Papers.arxiv_2506_06934.graphBDeleteSixCycleIso`,
  `Papers.arxiv_2506_06934.card_cyclesContaining_graphB_eight`,
  `Papers.arxiv_2506_06934.graphBDeleteEightCycleIso`,
  `Papers.arxiv_2506_06934.charpoly_graphB_via_schwenk`

## Source correspondence

- `double_star_DS.tex` (`arXiv:2506.06934v1`):
  - `\label{sec: intro}` (line 135, starlike classification of $P_2(1, n)$):
    `isBranchVertex_doubleStar_one_iff`, `isStarlike_doubleStar_one`,
    `branchVertexFinset_doubleStar_one_of_two_le`, `branchVertexFinset_doubleStar_one_of_lt_two`,
    `card_branchVertexFinset_doubleStar_one_of_two_le`.
  - `\label{thm: P_2(1,even)}` & `\label{fig: Aa Ba}` (lines 194–201, Schwenk calculation of
    $\phi(A_a)$): `isLeaf_graphA_inr_inr`, `graphADeletePendantsIso`,
    `graphADeletePendantsAndHubIso`, `graphADeleteOnePendantAndHubIso`,
    `charpoly_graphA_via_schwenk`.
  - `\label{thm: P_2(1,even)}` & `\label{fig: Aa Ba}` (lines 258–266, Schwenk calculation of
    $\phi(B_a)$): `neighborFinset_graphB_inl_zero`, `graphBDeleteApexIso`,
    `graphBDeleteApexAndNeighborIso`, `card_cycleVerts_mem_cyclesContaining_graphB`,
    `card_cyclesContaining_graphB_four`, `graphBDeleteFourCycleIso`,
    `card_cyclesContaining_graphB_six`, `graphBDeleteSixCycleIso`,
    `card_cyclesContaining_graphB_eight`, `graphBDeleteEightCycleIso`,
    `charpoly_graphB_via_schwenk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Starlike Tree Property of $P_2(1, n)$ -/

/-- A vertex of the double star $P_2(1, n)$ has degree at least $3$ if and only if $n \ge 2$ and
it is the right center `.inr none`. -/
theorem isBranchVertex_doubleStar_one_iff {n : ℕ} (v : Option (Fin 1) ⊕ Option (Fin n)) :
    (doubleStar 1 n).IsBranchVertex v ↔ 2 ≤ n ∧ v = .inr none := by
  rw [isBranchVertex_iff_three_le_degree]
  rcases v with (_ | i) | (_ | j)
  · rw [degree_doubleStar_inl_none]; simp
  · rw [degree_doubleStar_inl_some]; simp
  · rw [degree_doubleStar_inr_none]; simp
  · rw [degree_doubleStar_inr_some]; simp

/-- Every double star $P_2(1, n)$ is a starlike tree. -/
theorem isStarlike_doubleStar_one (n : ℕ) : (doubleStar 1 n).IsStarlike := by
  refine ⟨isTree_doubleStar 1 n, fun u hu v hv ↦ ?_⟩
  rw [mem_branchVertexSet_iff, isBranchVertex_doubleStar_one_iff] at hu hv
  exact hu.2.trans hv.2.symm

/-- For $n \ge 2$, the right center `.inr none` is the unique branch vertex of $P_2(1, n)$. -/
theorem branchVertexFinset_doubleStar_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (doubleStar 1 n).branchVertexFinset = {.inr none} := by
  ext v
  rw [mem_branchVertexFinset, isBranchVertex_doubleStar_one_iff, Finset.mem_singleton]
  simp [hn]

/-- For $n < 2$, $P_2(1, n)$ is a path on $3$ or $4$ vertices and has no branch vertices. -/
theorem branchVertexFinset_doubleStar_one_of_lt_two {n : ℕ} (hn : n < 2) :
    (doubleStar 1 n).branchVertexFinset = ∅ := by
  ext v
  rw [mem_branchVertexFinset, isBranchVertex_doubleStar_one_iff]
  simp only [Finset.notMem_empty, iff_false, not_and]
  omega

/-- For $n \ge 2$, the double star $P_2(1, n)$ has a single vertex of degree greater than $2$. -/
theorem card_branchVertexFinset_doubleStar_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (doubleStar 1 n).branchVertexFinset.card = 1 := by
  rw [branchVertexFinset_doubleStar_one_of_two_le hn, Finset.card_singleton]

/-! ### Shared Complete-Bipartite and Empty-Graph Polynomial Helpers -/

private lemma charpoly_bot_fin_eq {R : Type*} [CommRing R] (k : ℕ) :
    ((⊥ : SimpleGraph (Fin k)).adjMatrix R).charpoly = Polynomial.X ^ k := by
  have h0 : (⊥ : SimpleGraph (Fin k)).adjMatrix R = 0 := by ext i j; simp [adjMatrix_apply]
  rw [h0, Matrix.charpoly_zero, Fintype.card_fin]

private lemma charpoly_completeBipartite_of_one_le {R : Type*} [CommRing R] {r : ℕ}
    (hr : 1 ≤ r) (s : ℕ) :
    ((completeBipartiteGraph (Fin r) (Fin s)).adjMatrix R).charpoly =
      Polynomial.X ^ (r + s) -
        Polynomial.C ((r * s : ℕ) : R) * Polynomial.X ^ (r + s - 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : (completeBipartiteGraph (Fin r) (Fin 0)).adjMatrix R = 0 := by
      ext (i | z) (j | w) <;> [simp [adjMatrix_apply]; exact w.elim0; exact z.elim0; exact z.elim0]
    rw [h0, Matrix.charpoly_zero, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    simp
  · rw [charpoly_adjMatrix_eq_map_intCast, charpoly_adjMatrix_completeBipartiteGraph_int hr hs]
    have hexp : r + s - 2 + 2 = r + s := by omega
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, mul_sub,
      ← pow_add, hexp, Nat.cast_mul]
    ring

private def induceNestedIso {V : Type*} (G : SimpleGraph V) {S U : Set V}
    {T : Set S} (hU : ∀ x, x ∈ U ↔ ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ T) :
    (G.induce S).induce T ≃g G.induce U where
  toFun x := ⟨x.1.1, (hU x.1.1).mpr ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, ((hU y.1).mp y.2).1⟩, ((hU y.1).mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ### 2. Schwenk-Recurrence Derivation of $\phi(A_a)$ -/

/-- Each pendant vertex `.inr (.inr l)` ($l \in \{0, 1\}$) of `graphA a` is a leaf. -/
theorem isLeaf_graphA_inr_inr (a : ℕ) (l : Fin 2) :
    (graphA a).IsLeaf (.inr (.inr l)) :=
  ⟨.inl 1, by simp, fun w hw ↦ by rcases w with i | (j | l') <;> simp_all⟩

/-- Deleting both pendant vertices $u_1, u_2$ from $A_a$ yields $K_{2, a}$. -/
def graphADeletePendantsIso (a : ℕ) :
    (graphA a).induce ({.inr (.inr 0), .inr (.inr 1)}ᶜ : Set _) ≃g
      completeBipartiteGraph (Fin 2) (Fin a) where
  toFun
    | ⟨.inl i, _⟩ => .inl i | ⟨.inr (.inl j), _⟩ => .inr j
    | ⟨.inr (.inr l), hl⟩ => False.elim (by fin_cases l <;> simp at hl)
  invFun | .inl i => ⟨.inl i, by simp⟩ | .inr j => ⟨.inr (.inl j), by simp⟩
  left_inv
    | ⟨.inl _, _⟩ | ⟨.inr (.inl _), _⟩ => rfl
    | ⟨.inr (.inr l), hl⟩ => False.elim (by fin_cases l <;> simp at hl)
  right_inv | .inl _ | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i | (j | l), hx⟩ <;>
      [skip; skip; exact False.elim (by fin_cases l <;> simp at hx)]
    all_goals
      rcases y with ⟨i' | (j' | l'), hy⟩ <;>
        [skip; skip; exact False.elim (by fin_cases l' <;> simp at hy)]
      all_goals simp [completeBipartiteGraph_adj]

/-- Deleting both pendant vertices $u_1, u_2$ and their hub $v_2$ from $A_a$ yields $K_{1, a}$. -/
def graphADeletePendantsAndHubIso (a : ℕ) :
    (graphA a).induce ({.inr (.inr 0), .inr (.inr 1), .inl 1}ᶜ : Set _) ≃g
      completeBipartiteGraph (Fin 1) (Fin a) where
  toFun
    | ⟨.inl 0, _⟩ => .inl 0 | ⟨.inl 1, h⟩ => False.elim (by simp at h)
    | ⟨.inr (.inl j), _⟩ => .inr j
    | ⟨.inr (.inr l), hl⟩ => False.elim (by fin_cases l <;> simp at hl)
  invFun | .inl _ => ⟨.inl 0, by simp⟩ | .inr j => ⟨.inr (.inl j), by simp⟩
  left_inv
    | ⟨.inl i, h⟩ => by fin_cases i <;> [rfl; exact False.elim (by simp at h)]
    | ⟨.inr (.inl _), _⟩ => rfl
    | ⟨.inr (.inr l), hl⟩ => False.elim (by fin_cases l <;> simp at hl)
  right_inv | .inl u => by rw [Subsingleton.elim u 0] | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i | (j | l), hx⟩ <;>
      [fin_cases i; skip; exact False.elim (by fin_cases l <;> simp at hx)]
    · rcases y with ⟨i' | (j' | l'), hy⟩ <;>
        [fin_cases i'; simp [completeBipartiteGraph_adj];
         exact False.elim (by fin_cases l' <;> simp at hy)]
      · simp
      · exact False.elim (by simp at hy)
    · exact False.elim (by simp at hx)
    · rcases y with ⟨i' | (j' | l'), hy⟩ <;>
        [fin_cases i'; simp; exact False.elim (by fin_cases l' <;> simp at hy)]
      · simp [completeBipartiteGraph_adj]
      · exact False.elim (by simp at hy)

/-- Deleting one pendant vertex $u_1$ and its hub $v_2$ from $A_a$ isolates $u_2$ and leaves
$K_1 + K_{1, a}$. -/
def graphADeleteOnePendantAndHubIso (a : ℕ) :
    (graphA a).induce ({.inr (.inr 0), .inl 1}ᶜ : Set _) ≃g
      (⊥ : SimpleGraph (Fin 1)) ⊕g completeBipartiteGraph (Fin 1) (Fin a) where
  toFun
    | ⟨.inl 0, _⟩ => .inr (.inl 0) | ⟨.inl 1, h⟩ => False.elim (by simp at h)
    | ⟨.inr (.inl j), _⟩ => .inr (.inr j)
    | ⟨.inr (.inr 0), h⟩ => False.elim (by simp at h) | ⟨.inr (.inr 1), _⟩ => .inl 0
  invFun
    | .inl _ => ⟨.inr (.inr 1), by simp⟩ | .inr (.inl _) => ⟨.inl 0, by simp⟩
    | .inr (.inr j) => ⟨.inr (.inl j), by simp⟩
  left_inv
    | ⟨.inl i, h⟩ => by fin_cases i <;> [rfl; exact False.elim (by simp at h)]
    | ⟨.inr (.inl _), _⟩ => rfl
    | ⟨.inr (.inr l), h⟩ => by fin_cases l <;> [exact False.elim (by simp at h); rfl]
  right_inv
    | .inl u => by rw [Subsingleton.elim u 0]
    | .inr (.inl u) => by rw [Subsingleton.elim u 0]
    | .inr (.inr _) => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i | (j | l), hx⟩ <;>
      [fin_cases i <;> [skip; exact False.elim (by simp at hx)]; skip;
       fin_cases l <;> [exact False.elim (by simp at hx); skip]]
    all_goals
      rcases y with ⟨i' | (j' | l'), hy⟩ <;>
        [fin_cases i' <;> [skip; exact False.elim (by simp at hy)]; skip;
         fin_cases l' <;> [exact False.elim (by simp at hy); skip]]
      all_goals dsimp at *; simp [completeBipartiteGraph_adj]

/-- Characteristic polynomial of $A_a$ derived via two successive pendant-vertex applications of
Schwenk's recurrence (`charpoly_adjMatrix_of_isLeaf`). -/
theorem charpoly_graphA_via_schwenk {R : Type*} [CommRing R] (a : ℕ) :
    ((graphA a).adjMatrix R).charpoly =
      Polynomial.X ^ (a + 4) - Polynomial.C ((2 * a + 2 : ℕ) : R) * Polynomial.X ^ (a + 2) +
        Polynomial.C ((2 * a : ℕ) : R) * Polynomial.X ^ a := by
  classical
  have hstep1 := charpoly_adjMatrix_of_isLeaf (graphA a) R (isLeaf_graphA_inr_inr a 0)
    (by simp : (graphA a).Adj (.inr (.inr 0)) (.inl 1))
  let G₁ := (graphA a).induce ({.inr (.inr 0)}ᶜ : Set _)
  let u₂' : ({.inr (.inr 0)}ᶜ : Set (Fin 2 ⊕ Fin a ⊕ Fin 2)) := ⟨.inr (.inr 1), by simp⟩
  let v₂' : ({.inr (.inr 0)}ᶜ : Set (Fin 2 ⊕ Fin a ⊕ Fin 2)) := ⟨.inl 1, by simp⟩
  have hu₂_adj : G₁.Adj u₂' v₂' := by simp [G₁, u₂', v₂']
  have hu₂_leaf : G₁.IsLeaf u₂' :=
    ⟨v₂', hu₂_adj, fun w hw ↦ Subtype.ext ((isLeaf_graphA_inr_inr a 1).eq_of_adj hw hu₂_adj)⟩
  have hstep2 := charpoly_adjMatrix_of_isLeaf G₁ R hu₂_leaf hu₂_adj
  have hiso_2a : G₁.induce ({u₂'}ᶜ : Set _) ≃g completeBipartiteGraph (Fin 2) (Fin a) :=
    (induceNestedIso (graphA a) fun x ↦ by
      simp [u₂', Set.mem_compl_iff, Set.mem_insert_iff, Subtype.ext_iff]).trans
      (graphADeletePendantsIso a)
  have hiso_1a : G₁.induce ({u₂', v₂'}ᶜ : Set _) ≃g completeBipartiteGraph (Fin 1) (Fin a) :=
    (induceNestedIso (graphA a) fun x ↦ by
      simp only [u₂', v₂', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, exists_prop]; tauto).trans (graphADeletePendantsAndHubIso a)
  rw [hstep1, hstep2, hiso_2a.charpoly_adjMatrix_eq R, hiso_1a.charpoly_adjMatrix_eq R,
    (graphADeleteOnePendantAndHubIso a).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum,
    charpoly_bot_fin_eq 1, charpoly_completeBipartite_of_one_le (by omega) a,
    charpoly_completeBipartite_of_one_le (by omega) a]
  rcases a with _ | m
  · simp [map_ofNat]; ring
  · simp only [show 2 + (m + 1) = m + 3 by omega, show m + 3 - 2 = m + 1 by omega,
      show 1 + (m + 1) = m + 2 by omega, show m + 2 - 2 = m by omega,
      show m + 1 + 4 = m + 5 by omega, pow_one, Polynomial.C_eq_natCast]
    push_cast; ring

/-! ### 3. Schwenk-Recurrence Derivation of $\phi(B_a)$ -/

/-- The apex vertex `.inl 0` of `graphB a` has exact neighbor set
`{.inr (.inl 2), .inr (.inl 3)}`. -/
theorem neighborFinset_graphB_inl_zero (a : ℕ) :
    (graphB a).neighborFinset (.inl 0) = {.inr (.inl 2), .inr (.inl 3)} := by
  ext (u | (k | j)) <;> [fin_cases u; fin_cases k; skip] <;> simp

private def completeBipartiteCongr {U₁ U₂ W₁ W₂ : Type*} (e₁ : U₁ ≃ W₁) (e₂ : U₂ ≃ W₂) :
    completeBipartiteGraph U₁ U₂ ≃g completeBipartiteGraph W₁ W₂ where
  toEquiv := Equiv.sumCongr e₁ e₂
  map_rel_iff' {x y} := by rcases x with _ | _ <;> rcases y with _ | _ <;> simp

private def completeBipartiteZeroLeftIso (W : Type*) :
    completeBipartiteGraph (Fin 0) W ≃g (⊥ : SimpleGraph W) where
  toFun | .inl z => z.elim0 | .inr w => w
  invFun w := .inr w
  left_inv | .inl z => z.elim0 | .inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with z | _ <;> [exact z.elim0; skip]
    rcases y with z | _ <;> [exact z.elim0; simp]

private def graphBInduceComplBipartiteIso {a : ℕ} {S : Set (Fin 1 ⊕ Fin 4 ⊕ Fin a)}
    (h0 : (.inl 0 : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ S) :
    (graphB a).induce Sᶜ ≃g
      completeBipartiteGraph {k : Fin 4 // (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ S}
        {j : Fin a // (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ S} where
  toFun
    | ⟨.inl u, hu⟩ => False.elim (hu (Subsingleton.elim u 0 ▸ h0))
    | ⟨.inr (.inl k), hk⟩ => .inl ⟨k, hk⟩
    | ⟨.inr (.inr j), hj⟩ => .inr ⟨j, hj⟩
  invFun | .inl ⟨k, hk⟩ => ⟨.inr (.inl k), hk⟩ | .inr ⟨j, hj⟩ => ⟨.inr (.inr j), hj⟩
  left_inv
    | ⟨.inl u, hu⟩ => False.elim (hu (Subsingleton.elim u 0 ▸ h0))
    | ⟨.inr (.inl _), _⟩ | ⟨.inr (.inr _), _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u | (k | j), hx⟩
    · exact False.elim (hx (Subsingleton.elim u 0 ▸ h0))
    · rcases y with ⟨u' | (k' | j'), hy⟩
      · exact False.elim (hy (Subsingleton.elim u' 0 ▸ h0))
      · simp
      · simp [completeBipartiteGraph_adj]
    · rcases y with ⟨u' | (k' | j'), hy⟩
      · exact False.elim (hy (Subsingleton.elim u' 0 ▸ h0))
      · simp [completeBipartiteGraph_adj]
      · simp

private def finFourRemoveEquiv (c : Fin 4) : {k : Fin 4 // k ≠ c} ≃ Fin 3 where
  toFun x := if h : x.1.1 < c.1 then ⟨x.1.1, by have := c.2; omega⟩
    else ⟨x.1.1 - 1, by have := x.1.2; have := x.2; omega⟩
  invFun i := ⟨c.succAbove i, Fin.succAbove_ne c i⟩
  left_inv := by rintro ⟨k, hk⟩; revert c k hk; decide
  right_inv := by intro i; revert c i; decide

/-- Deleting the apex vertex `.inl 0` from `graphB a` yields $K_{4, a}$. -/
def graphBDeleteApexIso (a : ℕ) :
    (graphB a).induce ({.inl 0}ᶜ : Set _) ≃g completeBipartiteGraph (Fin 4) (Fin a) :=
  (graphBInduceComplBipartiteIso (Set.mem_singleton _)).trans <|
    completeBipartiteCongr (Equiv.subtypeUnivEquiv (by simp)) (Equiv.subtypeUnivEquiv (by simp))

/-- Deleting the apex vertex `.inl 0` and any vertex `.inr (.inl c)` ($c \in \mathrm{Fin}\,4$) from
`graphB a` yields $K_{3, a}$. -/
def graphBDeleteApexAndNeighborIso (a : ℕ) (c : Fin 4) :
    (graphB a).induce ({.inl 0, .inr (.inl c)}ᶜ : Set _) ≃g
      completeBipartiteGraph (Fin 3) (Fin a) :=
  (graphBInduceComplBipartiteIso (Set.mem_insert _ _)).trans <|
    completeBipartiteCongr
      ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans (finFourRemoveEquiv c))
      (Equiv.subtypeUnivEquiv (by simp))

/-! #### Cycle Walk Helpers and $4$-, $6$-, $8$-Cycle Classification in `graphB a` -/

private lemma end_mem_tail_cons {V : Type*} {G : SimpleGraph V} {a c b : V}
    (h : G.Adj a c) (q : G.Walk c b) : b ∈ (Walk.cons h q).support.tail := by
  induction q generalizing a with
  | nil => simp
  | cons h' r ih => exact List.mem_cons_of_mem _ (ih h')

private lemma mem_support_of_mem_edges_mem {V : Type*} {G : SimpleGraph V} {a b x : V}
    {p : G.Walk a b} {e : Sym2 V} (he : e ∈ p.edges) (hx : x ∈ e) : x ∈ p.support := by
  induction p with
  | nil => simp at he
  | cons h q ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact (Sym2.mem_iff.mp hx).elim (fun h0 ↦ by simp [h0])
        (fun h1 ↦ h1 ▸ List.mem_cons_of_mem _ q.start_mem_support)
    · exact List.mem_cons_of_mem _ (ih he')

private lemma exists_mem_edges_of_mem_tail {V : Type*} {G : SimpleGraph V} {a b x : V}
    {p : G.Walk a b} (hx : x ∈ p.support.tail) : ∃ e ∈ p.edges, x ∈ e := by
  induction p with
  | nil => simp at hx
  | @cons u c _ h q ih =>
    rw [Walk.support_cons, List.tail_cons] at hx
    cases q with
    | nil =>
      rw [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨s(u, c), by simp, hx ▸ Sym2.mem_mk_right u c⟩
    | cons h' r =>
      rw [Walk.support_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨s(u, x), by simp, Sym2.mem_mk_right u x⟩
      · obtain ⟨e, he, hxe⟩ := ih (by simpa [Walk.support_cons] using hx')
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

private lemma cycleVerts_ofWalk_eq_tail_toFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} (w : G.Walk u u) (hw : w.IsCycle) :
    cycleVerts (SimpleCycle.ofWalk w hw) = w.support.tail.toFinset := by
  ext x
  rw [mem_cycleVerts_iff, List.mem_toFinset]
  simp only [SimpleCycle.mem_edges_ofWalk_iff]
  refine ⟨fun ⟨e, he, hxe⟩ ↦ ?_, exists_mem_edges_of_mem_tail⟩
  have hsup := mem_support_of_mem_edges_mem he hxe
  cases w with
  | nil => exact False.elim (hw.ne_nil rfl)
  | cons h q =>
    exact (List.mem_cons.mp hsup).elim (fun h0 ↦ h0 ▸ end_mem_tail_cons h q) id

private lemma card_cycleVerts_ofWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} (w : G.Walk u u) (hw : w.IsCycle) :
    #(cycleVerts (SimpleCycle.ofWalk w hw)) = w.length := by
  rw [cycleVerts_ofWalk_eq_tail_toFinset, List.toFinset_card_of_nodup hw.support_nodup]
  simp [Walk.length_support]

private lemma isCycle_of_three_le_length_of_tail_nodup {V : Type*} {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (h3 : 3 ≤ w.length) (hnodup : w.support.tail.Nodup) :
    w.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, fun hnil ↦ by rw [hnil] at h3; simp at h3, hnodup⟩
  have hget_tail : ∀ i (hi : i < w.length),
      w.support.tail[i]'(by simp [Walk.length_support]; omega) = w.getVert (i + 1) := by
    intro i hi
    have h1 : w.support[i + 1]'(by rw [Walk.length_support]; omega) =
        w.support.tail[i]'(by simp [Walk.length_support]; omega) := by
      cases w with | nil => simp at hi | cons _ _ => rfl
    rw [← h1, Walk.support_getElem_eq_getVert]
  have hinj : ∀ i < w.length, ∀ j < w.length, w.getVert i = w.getVert j → i = j := by
    intro i hi j hj heq
    let idx (k : ℕ) : ℕ := if k = 0 then w.length - 1 else k - 1
    have hidx_lt : ∀ k < w.length, idx k < w.support.tail.length := fun k hk ↦ by
      simp [idx, Walk.length_support]; split_ifs <;> omega
    have hidx_val : ∀ k (hk : k < w.length),
        w.support.tail[idx k]'(hidx_lt k hk) = w.getVert k := fun k hk ↦ by
      rcases k with _ | k
      · simp only [idx, ↓reduceIte]
        rw [hget_tail (w.length - 1) (by omega), show w.length - 1 + 1 = w.length by omega,
          Walk.getVert_length, Walk.getVert_zero]
      · simp only [idx, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact hget_tail k (by omega)
    have hidx_eq : idx i = idx j := (List.Nodup.getElem_inj_iff hnodup).mp
      (by rw [hidx_val i hi, hidx_val j hj, heq])
    simp only [idx] at hidx_eq; split_ifs at hidx_eq <;> omega
  have hedges_map : ∀ {a b : V} (p : G.Walk a b),
      p.edges = (List.range p.length).map (fun i ↦ s(p.getVert i, p.getVert (i + 1))) := by
    intro a b p; induction p with
    | nil => rfl
    | cons h q ih =>
      simp only [Walk.edges_cons, Walk.length_cons, List.range_succ_eq_map, List.map_cons,
        Walk.getVert_zero, Walk.getVert_cons_succ, List.map_map, Function.comp_def]
      exact congrArg _ ih
  rw [hedges_map w, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq; rw [List.mem_range] at hi hj
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj i hi j hj h1
  · exfalso
    wlog hlt : i < j generalizing i j
    · rcases Nat.eq_or_lt_of_not_lt hlt with rfl | hgt
      · exact G.ne_of_adj (w.adj_getVert_succ hi) h1
      · exact this j hj i hi heq.symm h2.symm h1.symm hgt
    have hj_eq : i + 1 = j := hinj (i + 1) (by omega) j hj h2
    by_cases hj1 : j + 1 < w.length
    · have := hinj i hi (j + 1) hj1 h1; omega
    · have hj_last : j + 1 = w.length := by omega
      have := hinj i hi 0 (by omega) (by rw [h1, hj_last, Walk.getVert_length, Walk.getVert_zero])
      omega

private def cycle4Walk (a : ℕ) (u₁ : Fin a) : (graphB a).Walk (.inl 0) (.inl 0) :=
  .cons (by simp : (graphB a).Adj (.inl 0) (.inr (.inl 2)))
    (.cons (by simp : (graphB a).Adj (.inr (.inl 2)) (.inr (.inr u₁)))
      (.cons (by simp : (graphB a).Adj (.inr (.inr u₁)) (.inr (.inl 3)))
        (.cons (by simp : (graphB a).Adj (.inr (.inl 3)) (.inl 0)) .nil)))

private def cycle4 (a : ℕ) (u₁ : Fin a) : SimpleCycle (graphB a) :=
  SimpleCycle.ofWalk (cycle4Walk a u₁) <|
    isCycle_of_three_le_length_of_tail_nodup (by simp [cycle4Walk]) (by simp [cycle4Walk])

private def cycle6Walk (a : ℕ) (q : Fin 4) (u₁ u₂ : Fin a) :
    (graphB a).Walk (.inl 0) (.inl 0) :=
  .cons (by simp : (graphB a).Adj (.inl 0) (.inr (.inl 2)))
    (.cons (by simp : (graphB a).Adj (.inr (.inl 2)) (.inr (.inr u₁)))
      (.cons (by simp : (graphB a).Adj (.inr (.inr u₁)) (.inr (.inl q)))
        (.cons (by simp : (graphB a).Adj (.inr (.inl q)) (.inr (.inr u₂)))
          (.cons (by simp : (graphB a).Adj (.inr (.inr u₂)) (.inr (.inl 3)))
            (.cons (by simp : (graphB a).Adj (.inr (.inl 3)) (.inl 0)) .nil)))))

private def cycle6 (a : ℕ) {q : Fin 4} (hq : q = 0 ∨ q = 1) {u₁ u₂ : Fin a} (hu : u₁ ≠ u₂) :
    SimpleCycle (graphB a) :=
  SimpleCycle.ofWalk (cycle6Walk a q u₁ u₂) <|
    isCycle_of_three_le_length_of_tail_nodup (by simp [cycle6Walk])
      (by rcases hq with rfl | rfl <;> simp [cycle6Walk, hu])

private def cycle8Walk (a : ℕ) (q₁ q₂ : Fin 4) (u₁ u₂ u₃ : Fin a) :
    (graphB a).Walk (.inl 0) (.inl 0) :=
  .cons (by simp : (graphB a).Adj (.inl 0) (.inr (.inl 2)))
    (.cons (by simp : (graphB a).Adj (.inr (.inl 2)) (.inr (.inr u₁)))
      (.cons (by simp : (graphB a).Adj (.inr (.inr u₁)) (.inr (.inl q₁)))
        (.cons (by simp : (graphB a).Adj (.inr (.inl q₁)) (.inr (.inr u₂)))
          (.cons (by simp : (graphB a).Adj (.inr (.inr u₂)) (.inr (.inl q₂)))
            (.cons (by simp : (graphB a).Adj (.inr (.inl q₂)) (.inr (.inr u₃)))
              (.cons (by simp : (graphB a).Adj (.inr (.inr u₃)) (.inr (.inl 3)))
                (.cons (by simp : (graphB a).Adj (.inr (.inl 3)) (.inl 0)) .nil)))))))

private def cycle8 (a : ℕ) {q₁ q₂ : Fin 4}
    (hq : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 1 ∧ q₂ = 0)) {u₁ u₂ u₃ : Fin a}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) : SimpleCycle (graphB a) :=
  SimpleCycle.ofWalk (cycle8Walk a q₁ q₂ u₁ u₂ u₃) <|
    isCycle_of_three_le_length_of_tail_nodup (by simp [cycle8Walk])
      (by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [cycle8Walk, h12, h13, h23])

private lemma cycleVerts_cycle4 (a : ℕ) (u₁ : Fin a) :
    cycleVerts (cycle4 a u₁) = {.inr (.inl 2), .inr (.inr u₁), .inr (.inl 3), .inl 0} := by
  rw [cycle4, cycleVerts_ofWalk_eq_tail_toFinset]; simp [cycle4Walk]

private lemma card_cycleVerts_cycle4 (a : ℕ) (u₁ : Fin a) :
    #(cycleVerts (cycle4 a u₁)) = 4 := by
  rw [cycle4, card_cycleVerts_ofWalk]; rfl

private lemma cycleVerts_cycle6 (a : ℕ) {q : Fin 4} (hq : q = 0 ∨ q = 1) {u₁ u₂ : Fin a}
    (hu : u₁ ≠ u₂) :
    cycleVerts (cycle6 a hq hu) =
      {.inr (.inl 2), .inr (.inr u₁), .inr (.inl q), .inr (.inr u₂), .inr (.inl 3), .inl 0} := by
  rw [cycle6, cycleVerts_ofWalk_eq_tail_toFinset]; simp [cycle6Walk]

private lemma card_cycleVerts_cycle6 (a : ℕ) {q : Fin 4} (hq : q = 0 ∨ q = 1) {u₁ u₂ : Fin a}
    (hu : u₁ ≠ u₂) : #(cycleVerts (cycle6 a hq hu)) = 6 := by
  rw [cycle6, card_cycleVerts_ofWalk]; rfl

private lemma cycleVerts_cycle8 (a : ℕ) {q₁ q₂ : Fin 4}
    (hq : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 1 ∧ q₂ = 0)) {u₁ u₂ u₃ : Fin a}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    cycleVerts (cycle8 a hq h12 h13 h23) =
      {.inr (.inl 2), .inr (.inr u₁), .inr (.inl q₁), .inr (.inr u₂), .inr (.inl q₂),
        .inr (.inr u₃), .inr (.inl 3), .inl 0} := by
  rw [cycle8, cycleVerts_ofWalk_eq_tail_toFinset]; simp [cycle8Walk]

private lemma card_cycleVerts_cycle8 (a : ℕ) {q₁ q₂ : Fin 4}
    (hq : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 1 ∧ q₂ = 0)) {u₁ u₂ u₃ : Fin a}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    #(cycleVerts (cycle8 a hq h12 h13 h23)) = 8 := by
  rw [cycle8, card_cycleVerts_ofWalk]; rfl

private lemma eq_nil_of_support_nodup {V : Type*} {G : SimpleGraph V} {x : V} {p : G.Walk x x}
    (hp : p.support.Nodup) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ r => exact False.elim ((List.nodup_cons.mp hp).1 r.end_mem_support)

private lemma mem_support_two_or_three_of_ne_inl_zero {a : ℕ} {y : Fin 1 ⊕ Fin 4 ⊕ Fin a}
    (p : (graphB a).Walk y (.inl 0)) (hy : y ≠ .inl 0) :
    (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ p.support ∨
      (.inr (.inl 3) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ p.support := by
  suffices ∀ {y t : Fin 1 ⊕ Fin 4 ⊕ Fin a} (q : (graphB a).Walk y t), t = .inl 0 → y ≠ .inl 0 →
      (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ q.support ∨
        (.inr (.inl 3) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ q.support from this p rfl hy
  intro y t q ht hy0
  induction q with
  | nil => exact False.elim (hy0 ht)
  | @cons z w _ h r ih =>
    by_cases hw : w = .inl 0
    · subst hw
      rcases z with u | (k | j)
      · simp at h
      · exact ((graphB_adj_inr_inl_inl k 0).mp h).imp (by rintro rfl; simp) (by rintro rfl; simp)
      · simp at h
    · exact (ih ht hw).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private lemma eq_single_step_of_inr_inl_three {a : ℕ}
    (p : (graphB a).Walk (.inr (.inl 3)) (.inl 0)) (hp : p.support.Nodup)
    (hno2 : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ p.support) :
    p = .cons (by simp) .nil := by
  cases p with
  | @cons _ w _ _ r =>
    have ⟨hnot3, hndr⟩ := List.nodup_cons.mp hp
    by_cases hw : w = .inl 0
    · subst hw; rw [eq_nil_of_support_nodup hndr]
    · rcases mem_support_two_or_three_of_ne_inl_zero r hw with h2 | h3
      · exact False.elim (hno2 (List.mem_cons_of_mem _ h2))
      · exact False.elim (hnot3 h3)

private lemma classify_walk_after_q1 {a : ℕ} {k₁ : Fin 4} (hk₁ : k₁ = 0 ∨ k₁ = 1)
    {u₁ : Fin a} (h0 : (graphB a).Adj (.inl 0) (.inr (.inl 2)))
    (h₁ : (graphB a).Adj (.inr (.inl 2)) (.inr (.inr u₁)))
    (h₂ : (graphB a).Adj (.inr (.inr u₁)) (.inr (.inl k₁)))
    (q₃ : (graphB a).Walk (.inr (.inl k₁)) (.inl 0))
    (hnd3 : q₃.support.Nodup)
    (hno2_q₃ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₃.support)
    (hnotu₁_q₃ : (.inr (.inr u₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₃.support) :
    (∃ (q : Fin 4) (v₁ v₂ : Fin a), (q = 0 ∨ q = 1) ∧ v₁ ≠ v₂ ∧
      Walk.cons h0 (.cons h₁ (.cons h₂ q₃)) = cycle6Walk a q v₁ v₂) ∨
    (∃ (q₁' q₂' : Fin 4) (v₁ v₂ v₃ : Fin a),
      ((q₁' = 0 ∧ q₂' = 1) ∨ (q₁' = 1 ∧ q₂' = 0)) ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      Walk.cons h0 (.cons h₁ (.cons h₂ q₃)) = cycle8Walk a q₁' q₂' v₁ v₂ v₃) := by
  cases q₃ with
  | @cons _ y₃ _ h₃ q₄ =>
    have ⟨hnotk₁_q₄, hnd4⟩ := List.nodup_cons.mp hnd3
    have hno2_q₄ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₄.support :=
      fun h ↦ hno2_q₃ (List.mem_cons_of_mem _ h)
    have hnou₁_q₄ : (.inr (.inr u₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₄.support :=
      fun h ↦ hnotu₁_q₃ (List.mem_cons_of_mem _ h)
    rcases y₃ with u | (k | u₂)
    · rcases hk₁ with rfl | rfl <;> simp at h₃
    · simp at h₃
    · have hu12 : u₁ ≠ u₂ := fun h ↦ hnou₁_q₄ (h ▸ q₄.start_mem_support)
      cases q₄ with
      | @cons _ y₄ _ h₄ q₅ =>
        have ⟨hnotu₂_q₅, hnd5⟩ := List.nodup_cons.mp hnd4
        have hno2_q₅ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₅.support :=
          fun h ↦ hno2_q₄ (List.mem_cons_of_mem _ h)
        have hnok₁_q₅ : (.inr (.inl k₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₅.support :=
          fun h ↦ hnotk₁_q₄ (List.mem_cons_of_mem _ h)
        have hnou₁_q₅ : (.inr (.inr u₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₅.support :=
          fun h ↦ hnou₁_q₄ (List.mem_cons_of_mem _ h)
        rcases y₄ with u | (k₂ | j)
        · simp at h₄
        · by_cases hk₂3 : k₂ = 3
          · subst hk₂3
            rw [eq_single_step_of_inr_inl_three q₅ hnd5 hno2_q₅]
            exact Or.inl ⟨k₁, u₁, u₂, hk₁, hu12, rfl⟩
          · have hk₂_ne2 : k₂ ≠ 2 := fun h ↦ hno2_q₅ (h ▸ q₅.start_mem_support)
            have hk₂_nek₁ : k₂ ≠ k₁ := fun h ↦ hnok₁_q₅ (h ▸ q₅.start_mem_support)
            have hq12 : (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 1 ∧ k₂ = 0) := by
              rcases hk₁ with rfl | rfl <;> fin_cases k₂ <;> simp_all
            cases q₅ with
            | @cons _ y₅ _ h₅ q₆ =>
              have ⟨hnotk₂_q₆, hnd6⟩ := List.nodup_cons.mp hnd5
              have hno2_q₆ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₆.support :=
                fun h ↦ hno2_q₅ (List.mem_cons_of_mem _ h)
              have hnok₁_q₆ : (.inr (.inl k₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₆.support :=
                fun h ↦ hnok₁_q₅ (List.mem_cons_of_mem _ h)
              have hnou₁_q₆ : (.inr (.inr u₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₆.support :=
                fun h ↦ hnou₁_q₅ (List.mem_cons_of_mem _ h)
              have hnou₂_q₆ : (.inr (.inr u₂) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₆.support :=
                fun h ↦ hnotu₂_q₅ (List.mem_cons_of_mem _ h)
              rcases y₅ with u | (k | u₃)
              · rcases hq12 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at h₅
              · simp at h₅
              · have hu13 : u₁ ≠ u₃ := fun h ↦ hnou₁_q₆ (h ▸ q₆.start_mem_support)
                have hu23 : u₂ ≠ u₃ := fun h ↦ hnou₂_q₆ (h ▸ q₆.start_mem_support)
                cases q₆ with
                | @cons _ y₆ _ h₆ q₇ =>
                  have ⟨_, hnd7⟩ := List.nodup_cons.mp hnd6
                  have hno2_q₇ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₇.support :=
                    fun h ↦ hno2_q₆ (List.mem_cons_of_mem _ h)
                  rcases y₆ with u | (k₃ | j)
                  · simp at h₆
                  · have hk₃_ne2 : k₃ ≠ 2 := fun h ↦ hno2_q₇ (h ▸ q₇.start_mem_support)
                    have hk₃_nek₁ : k₃ ≠ k₁ :=
                      fun h ↦ hnok₁_q₆ (List.mem_cons_of_mem _ (h ▸ q₇.start_mem_support))
                    have hk₃_nek₂ : k₃ ≠ k₂ :=
                      fun h ↦ hnotk₂_q₆ (List.mem_cons_of_mem _ (h ▸ q₇.start_mem_support))
                    have hk₃_eq3 : k₃ = 3 := by
                      rcases hq12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k₃ <;> simp_all
                    subst hk₃_eq3
                    rw [eq_single_step_of_inr_inl_three q₇ hnd7 hno2_q₇]
                    exact Or.inr ⟨k₁, k₂, u₁, u₂, u₃, hq12, hu12, hu13, hu23, rfl⟩
                  · simp at h₆
        · simp at h₄

private lemma classify_cycle_graphB {a : ℕ} {Z : SimpleCycle (graphB a)}
    (hZ : Z ∈ cyclesContaining (graphB a) (.inl 0)) :
    (∃ u₁ : Fin a, Z = cycle4 a u₁) ∨
    (∃ (q : Fin 4) (hq : q = 0 ∨ q = 1) (u₁ u₂ : Fin a) (hu : u₁ ≠ u₂), Z = cycle6 a hq hu) ∨
    (∃ (q₁ q₂ : Fin 4) (hq : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 1 ∧ q₂ = 0)) (u₁ u₂ u₃ : Fin a)
      (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃), Z = cycle8 a hq h12 h13 h23) := by
  obtain ⟨x₀, c₀, hc₀, rfl⟩ := Z.exists_ofWalk_eq
  have h0_mem : (.inl 0 : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ c₀.support := by
    obtain ⟨e, he, h0e⟩ := mem_cycleVerts_iff.mp (mem_cyclesContaining_iff.mp hZ)
    exact mem_support_of_mem_edges_mem (by simpa using he) h0e
  have hex_two : ∃ (h0 : (graphB a).Adj (.inl 0) (.inr (.inl 2)))
      (q₁ : (graphB a).Walk (.inr (.inl 2)) (.inl 0)) (hw : (Walk.cons h0 q₁).IsCycle),
      SimpleCycle.ofWalk c₀ hc₀ = SimpleCycle.ofWalk (Walk.cons h0 q₁) hw := by
    let c₁ := c₀.rotate (.inl 0) h0_mem
    have hc₁ : c₁.IsCycle := hc₀.rotate h0_mem
    have heq₁ : SimpleCycle.ofWalk c₀ hc₀ = SimpleCycle.ofWalk c₁ hc₁ :=
      (SimpleCycle.ofWalk_rotate c₀ hc₀ h0_mem).symm
    cases hc₁_eq : c₁ with
    | nil => exact False.elim (hc₁.ne_nil hc₁_eq)
    | @cons _ v₁ _ h₁ r₁ =>
      rcases v₁ with u | (k | j)
      · simp at h₁
      · rcases (graphB_adj_inl_inr_inl 0 k).mp h₁ with rfl | rfl
        · exact ⟨h₁, r₁, hc₁_eq ▸ hc₁, heq₁.trans (SimpleCycle.ext (by simp [hc₁_eq]))⟩
        · have hc₂ : c₁.reverse.IsCycle := hc₁.reverse
          have heq₂ : SimpleCycle.ofWalk c₀ hc₀ = SimpleCycle.ofWalk c₁.reverse hc₂ :=
            heq₁.trans (SimpleCycle.ofWalk_reverse c₁ hc₁).symm
          cases hrev : c₁.reverse with
          | nil => exact False.elim (hc₂.ne_nil hrev)
          | @cons _ v₂ _ h₂ r₂ =>
            rcases v₂ with u | (k₂ | j)
            · simp at h₂
            · rcases (graphB_adj_inl_inr_inl 0 k₂).mp h₂ with rfl | rfl
              · exact ⟨h₂, r₂, hrev ▸ hc₂, heq₂.trans (SimpleCycle.ext (by simp [hrev]))⟩
              · exfalso
                have hed : (Walk.cons h₂ r₂).edges = c₁.edges.reverse := by
                  rw [← hrev, Walk.edges_reverse]
                rw [hc₁_eq, Walk.edges_cons, Walk.edges_cons, List.reverse_cons] at hed
                have h3 : 3 ≤ (Walk.cons h₂ r₂).length := hrev ▸ hc₂.three_le_length
                cases hrr : r₁.edges.reverse with
                | nil =>
                  rw [hrr] at hed; simp only [List.nil_append, List.cons.injEq] at hed
                  rw [Walk.length_cons, ← Walk.length_edges, hed.2, List.length_nil] at h3
                  omega
                | cons a₀ l₀ =>
                  rw [hrr, List.cons_append, List.cons.injEq] at hed
                  have hnd := hrev ▸ hc₂.isTrail.edges_nodup
                  rw [Walk.edges_cons, List.nodup_cons] at hnd
                  exact hnd.1 (hed.2 ▸ by simp)
            · simp at h₂
      · simp at h₁
  obtain ⟨h0, q₁, hw, hZeq⟩ := hex_two
  have h3len : 3 ≤ (Walk.cons h0 q₁).length := hw.three_le_length
  have hnd1 : q₁.support.Nodup := by simpa using hw.support_nodup
  cases q₁ with
  | @cons _ y₁ _ h₁ q₂ =>
    have ⟨hnot2_q₂, hnd2⟩ := List.nodup_cons.mp hnd1
    rcases y₁ with u | (k | u₁)
    · fin_cases u; rw [eq_nil_of_support_nodup hnd2] at h3len; simp at h3len
    · simp at h₁
    · cases q₂ with
      | @cons _ y₂ _ h₂ q₃ =>
        have ⟨hnotu₁_q₃, hnd3⟩ := List.nodup_cons.mp hnd2
        have hno2_q₃ : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ q₃.support :=
          fun h ↦ hnot2_q₂ (List.mem_cons_of_mem _ h)
        rcases y₂ with u | (k₁ | j)
        · simp at h₂
        · by_cases hk₁3 : k₁ = 3
          · subst hk₁3
            have hq₃ := eq_single_step_of_inr_inl_three q₃ hnd3 hno2_q₃
            subst hq₃
            exact Or.inl ⟨u₁, hZeq.trans (SimpleCycle.ext rfl)⟩
          · have hk₁_ne2 : k₁ ≠ 2 := fun h ↦
              hnot2_q₂ (List.mem_cons_of_mem _ (h ▸ q₃.start_mem_support))
            have hk₁_01 : k₁ = 0 ∨ k₁ = 1 := by fin_cases k₁ <;> simp_all
            rcases classify_walk_after_q1 hk₁_01 h0 h₁ h₂ q₃ hnd3 hno2_q₃ hnotu₁_q₃ with
              ⟨q, v₁, v₂, hq, hv12, heq6⟩ |
              ⟨q₁', q₂', v₁, v₂, v₃, hq12, hv12, hv13, hv23, heq8⟩
            · exact Or.inr (Or.inl ⟨q, hq, v₁, v₂, hv12,
                hZeq.trans (SimpleCycle.ext (by simp [cycle6, heq6]))⟩)
            · exact Or.inr (Or.inr ⟨q₁', q₂', hq12, v₁, v₂, v₃, hv12, hv13, hv23,
                hZeq.trans (SimpleCycle.ext (by simp [cycle8, heq8]))⟩)
        · simp at h₂

/-- Every simple cycle containing the apex `.inl 0` in `graphB a` has $4$, $6$, or $8$ vertices. -/
theorem card_cycleVerts_mem_cyclesContaining_graphB {a : ℕ} {Z : SimpleCycle (graphB a)}
    (hZ : Z ∈ cyclesContaining (graphB a) (.inl 0)) :
    #(cycleVerts Z) = 4 ∨ #(cycleVerts Z) = 6 ∨ #(cycleVerts Z) = 8 := by
  rcases classify_cycle_graphB hZ with ⟨u₁, rfl⟩ | ⟨q, hq, u₁, u₂, hu, rfl⟩ |
    ⟨q₁, q₂, hq, u₁, u₂, u₃, h12, h13, h23, rfl⟩
  · exact Or.inl (card_cycleVerts_cycle4 a u₁)
  · exact Or.inr (Or.inl (card_cycleVerts_cycle6 a hq hu))
  · exact Or.inr (Or.inr (card_cycleVerts_cycle8 a hq h12 h13 h23))

/-- The number of $4$-cycles containing `.inl 0` in `graphB a` equals $a$. -/
theorem card_cyclesContaining_graphB_four (a : ℕ) :
    ((cyclesContaining (graphB a) (.inl 0)).filter (fun Z ↦ #(cycleVerts Z) = 4)).card = a := by
  suffices h : ((cyclesContaining (graphB a) (.inl 0)).filter (fun Z ↦ #(cycleVerts Z) = 4)).card =
      (Finset.univ : Finset (Fin a)).card by simpa using h
  refine (Finset.card_nbij (cycle4 a) (fun u₁ _ ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_)
    (fun Z hZ ↦ ?_)).symm
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, card_cycleVerts_cycle4 a u₁⟩)
    rw [mem_cyclesContaining_iff, cycleVerts_cycle4]; simp
  · have hm : (.inr (.inr u₁) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ cycleVerts (cycle4 a u₂) := by
      rw [← heq, cycleVerts_cycle4]; simp
    rw [cycleVerts_cycle4] at hm; simpa using hm
  · obtain ⟨hZc, h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hZ)
    rcases classify_cycle_graphB hZc with ⟨u₁, rfl⟩ | ⟨_, hq, _, _, hu, rfl⟩ |
      ⟨_, _, hq, _, _, _, h12, h13, h23, rfl⟩
    · exact ⟨u₁, Finset.mem_coe.mpr (Finset.mem_univ u₁), rfl⟩
    · rw [card_cycleVerts_cycle6 a hq hu] at h4; omega
    · rw [card_cycleVerts_cycle8 a hq h12 h13 h23] at h4; omega

/-- Deleting any $4$-cycle containing `.inl 0` from `graphB a` leaves $K_{2, a - 1}$. -/
noncomputable def graphBDeleteFourCycleIso {a : ℕ} {Z : SimpleCycle (graphB a)}
    (hZ : Z ∈ cyclesContaining (graphB a) (.inl 0)) (h4 : #(cycleVerts Z) = 4) :
    (graphB a).induce ((cycleVerts Z : Set _)ᶜ) ≃g
      completeBipartiteGraph (Fin 2) (Fin (a - 1)) := by
  have h0 : (.inl 0 : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ (cycleVerts Z : Set _) :=
    Finset.mem_coe.mpr (mem_cyclesContaining_iff.mp hZ)
  have hcards : Fintype.card {k : Fin 4 // (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = 2 ∧
      Fintype.card {j : Fin a // (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = a - 1 := by
    rcases classify_cycle_graphB hZ with ⟨u₁, rfl⟩ | ⟨_, hq, _, _, hu, rfl⟩ |
      ⟨_, _, hq, _, _, _, h12, h13, h23, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter fun k : Fin 4 ↦
            (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ (cycleVerts (cycle4 a u₁) : Set _)) =
            {0, 1} := by ext k; fin_cases k <;> simp [cycleVerts_cycle4]
        rw [hf]; decide
      · rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter fun j : Fin a ↦
            (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ (cycleVerts (cycle4 a u₁) : Set _)) =
            Finset.univ.erase u₁ := by
          ext j; simp [cycleVerts_cycle4]
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin]
    · rw [card_cycleVerts_cycle6 a hq hu] at h4; omega
    · rw [card_cycleVerts_cycle8 a hq h12 h13 h23] at h4; omega
  exact (graphBInduceComplBipartiteIso h0).trans <|
    completeBipartiteCongr (Fintype.equivFinOfCardEq hcards.1) (Fintype.equivFinOfCardEq hcards.2)

/-- The number of $6$-cycles containing `.inl 0` in `graphB a` equals $2 a (a - 1)$. -/
theorem card_cyclesContaining_graphB_six (a : ℕ) :
    ((cyclesContaining (graphB a) (.inl 0)).filter (fun Z ↦ #(cycleVerts Z) = 6)).card =
      2 * a * (a - 1) := by
  let dom : Finset (Fin 2 × (Fin a × Fin a)) :=
    Finset.univ ×ˢ (Finset.univ : Finset (Fin a)).offDiag
  have hdom_card : dom.card = 2 * a * (a - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin]
    rcases a with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [show (m + 1) * (m + 1) - (m + 1) = (m + 1) * m by
        rw [Nat.mul_succ, Nat.add_sub_cancel]]; ring
  rw [← hdom_card]
  let qOf : Fin 2 → Fin 4 := fun b ↦ if b = 0 then 0 else 1
  have hqOf : ∀ b : Fin 2, qOf b = 0 ∨ qOf b = 1 := fun b ↦ by fin_cases b <;> simp [qOf]
  let fn : (p : Fin 2 × (Fin a × Fin a)) → p ∈ dom → SimpleCycle (graphB a) :=
    fun p hp ↦ cycle6 a (hqOf p.1) (Finset.mem_offDiag.mp (Finset.mem_product.mp hp).2).2.2
  refine (Finset.card_bij fn (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun Z hZ ↦ ?_)).symm
  · refine Finset.mem_filter.mpr ⟨?_, card_cycleVerts_cycle6 a _ _⟩
    rw [mem_cyclesContaining_iff, cycleVerts_cycle6]; simp
  · have hu₁ : p₁.2.1 = p₂.2.1 := by
      have he : s((.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a), .inr (.inr p₁.2.1)) ∈
          (fn p₂ hp₂).edges := by rw [← heq]; simp [fn, cycle6, cycle6Walk]
      rcases hqOf p₂.1 with hq | hq <;> simpa [fn, cycle6, cycle6Walk, hq] using he
    have hu₂ : p₁.2.2 = p₂.2.2 := by
      have he : s((.inr (.inr p₁.2.2) : Fin 1 ⊕ Fin 4 ⊕ Fin a), .inr (.inl 3)) ∈
          (fn p₂ hp₂).edges := by rw [← heq]; simp [fn, cycle6, cycle6Walk]
      rcases hqOf p₂.1 with hq | hq <;> simpa [fn, cycle6, cycle6Walk, hq] using he
    have hb : p₁.1 = p₂.1 := by
      have hm : (.inr (.inl (qOf p₁.1)) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ cycleVerts (fn p₂ hp₂) := by
        rw [← heq, cycleVerts_cycle6]; simp
      rw [cycleVerts_cycle6] at hm
      have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases hfin2 p₁.1 with h1 | h1 <;> rcases hfin2 p₂.1 with h2 | h2 <;>
        simp [qOf, h1, h2] at hm ⊢
    exact Prod.ext hb (Prod.ext hu₁ hu₂)
  · obtain ⟨hZc, h6⟩ := Finset.mem_filter.mp hZ
    rcases classify_cycle_graphB hZc with ⟨u₁, rfl⟩ | ⟨q, hq, u₁, u₂, hu, rfl⟩ |
      ⟨_, _, hq, _, _, _, h12, h13, h23, rfl⟩
    · rw [card_cycleVerts_cycle4] at h6; omega
    · rcases hq with rfl | rfl
      · exact ⟨(0, (u₁, u₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hu⟩⟩,
          SimpleCycle.ext rfl⟩
      · exact ⟨(1, (u₁, u₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hu⟩⟩,
          SimpleCycle.ext rfl⟩
    · rw [card_cycleVerts_cycle8 a hq h12 h13 h23] at h6; omega

/-- Deleting any $6$-cycle containing `.inl 0` from `graphB a` leaves $K_{1, a - 2}$. -/
noncomputable def graphBDeleteSixCycleIso {a : ℕ} {Z : SimpleCycle (graphB a)}
    (hZ : Z ∈ cyclesContaining (graphB a) (.inl 0)) (h6 : #(cycleVerts Z) = 6) :
    (graphB a).induce ((cycleVerts Z : Set _)ᶜ) ≃g
      completeBipartiteGraph (Fin 1) (Fin (a - 2)) := by
  have h0 : (.inl 0 : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ (cycleVerts Z : Set _) :=
    Finset.mem_coe.mpr (mem_cyclesContaining_iff.mp hZ)
  have hcards : Fintype.card {k : Fin 4 // (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = 1 ∧
      Fintype.card {j : Fin a // (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = a - 2 := by
    rcases classify_cycle_graphB hZ with ⟨_, rfl⟩ | ⟨q, hq, u₁, u₂, hu, rfl⟩ |
      ⟨_, _, hq, _, _, _, h12, h13, h23, rfl⟩
    · rw [card_cycleVerts_cycle4] at h6; omega
    · refine ⟨?_, ?_⟩
      · rw [Fintype.card_subtype]
        rcases hq with rfl | rfl
        · have hf : (Finset.univ.filter fun k : Fin 4 ↦
              (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
                (cycleVerts (cycle6 a (.inl rfl) hu) : Set _)) = {1} := by
            ext k; fin_cases k <;> simp [cycleVerts_cycle6]
          rw [hf]; rfl
        · have hf : (Finset.univ.filter fun k : Fin 4 ↦
              (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
                (cycleVerts (cycle6 a (.inr rfl) hu) : Set _)) = {0} := by
            ext k; fin_cases k <;> simp [cycleVerts_cycle6]
          rw [hf]; rfl
      · rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter fun j : Fin a ↦
            (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉ (cycleVerts (cycle6 a hq hu) : Set _)) =
            Finset.univ \ {u₁, u₂} := by ext j; simp [cycleVerts_cycle6, not_or]
        rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_pair hu]
    · rw [card_cycleVerts_cycle8 a hq h12 h13 h23] at h6; omega
  exact (graphBInduceComplBipartiteIso h0).trans <|
    completeBipartiteCongr (Fintype.equivFinOfCardEq hcards.1) (Fintype.equivFinOfCardEq hcards.2)

/-- The number of $8$-cycles containing `.inl 0` in `graphB a` equals $2 a (a - 1) (a - 2)$. -/
theorem card_cyclesContaining_graphB_eight (a : ℕ) :
    ((cyclesContaining (graphB a) (.inl 0)).filter (fun Z ↦ #(cycleVerts Z) = 8)).card =
      2 * a * (a - 1) * (a - 2) := by
  let triples : Finset ((Fin a × Fin a) × Fin a) :=
    ((Finset.univ : Finset (Fin a)).offDiag ×ˢ Finset.univ).filter
      fun t ↦ t.2 ≠ t.1.1 ∧ t.2 ≠ t.1.2
  have htriples_card : triples.card = a * (a - 1) * (a - 2) := by
    have hbi : triples = (Finset.univ : Finset (Fin a)).offDiag.biUnion
        fun p ↦ (Finset.univ \ {p.1, p.2}).map
          ⟨fun u₃ ↦ (p, u₃), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨⟨u₁, u₂⟩, u₃⟩
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨⟨h12, _⟩, h31, h32⟩ ↦ ⟨(u₁, u₂), h12, u₃, ⟨h31, h32⟩, rfl⟩,
        fun ⟨_, h12, _, ⟨h31, h32⟩, heq⟩ ↦ by cases heq; exact ⟨⟨h12, trivial⟩, h31, h32⟩⟩
    rw [hbi, Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx₂
      exact hne (Prod.mk.inj heq).1.symm)]
    have hterm : ∀ p ∈ (Finset.univ : Finset (Fin a)).offDiag,
        ((Finset.univ \ {p.1, p.2}).map
          ⟨fun u₃ ↦ (p, u₃), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = a - 2 := fun p hp ↦ by
      rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair (Finset.mem_offDiag.mp hp).2.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin]
    rcases a with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [show (m + 1) * (m + 1) - (m + 1) = (m + 1) * m by
        rw [Nat.mul_succ, Nat.add_sub_cancel]]
  let dom : Finset (Fin 2 × ((Fin a × Fin a) × Fin a)) := Finset.univ ×ˢ triples
  have hdom_card : dom.card = 2 * a * (a - 1) * (a - 2) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, htriples_card]; ring
  rw [← hdom_card]
  let qPair : Fin 2 → Fin 4 × Fin 4 := fun b ↦ if b = 0 then (0, 1) else (1, 0)
  have hqPair : ∀ b : Fin 2, ((qPair b).1 = 0 ∧ (qPair b).2 = 1) ∨
      ((qPair b).1 = 1 ∧ (qPair b).2 = 0) := fun b ↦ by fin_cases b <;> simp [qPair]
  let fn : (x : Fin 2 × ((Fin a × Fin a) × Fin a)) → x ∈ dom → SimpleCycle (graphB a) :=
    fun x hx ↦
      let ht := Finset.mem_filter.mp (Finset.mem_product.mp hx).2
      let h12 := (Finset.mem_offDiag.mp (Finset.mem_product.mp ht.1).1).2.2
      cycle8 a (hqPair x.1) h12 ht.2.1.symm ht.2.2.symm
  refine (Finset.card_bij fn (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun Z hZ ↦ ?_)).symm
  · refine Finset.mem_filter.mpr ⟨?_, card_cycleVerts_cycle8 a _ _ _ _⟩
    rw [mem_cyclesContaining_iff, cycleVerts_cycle8]; simp
  · have ht₁ := Finset.mem_filter.mp (Finset.mem_product.mp hx₁).2
    have h12_₁ := (Finset.mem_offDiag.mp (Finset.mem_product.mp ht₁.1).1).2.2
    have ht₂ := Finset.mem_filter.mp (Finset.mem_product.mp hx₂).2
    have h12_₂ := (Finset.mem_offDiag.mp (Finset.mem_product.mp ht₂.1).1).2.2
    have hu₁ : x₁.2.1.1 = x₂.2.1.1 := by
      have he : s((.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a), .inr (.inr x₁.2.1.1)) ∈
          (fn x₂ hx₂).edges := by rw [← heq]; simp [fn, cycle8, cycle8Walk]
      rcases hqPair x₂.1 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
        simpa [fn, cycle8, cycle8Walk, hq1, hq2] using he
    have hu₃ : x₁.2.2 = x₂.2.2 := by
      have he : s((.inr (.inr x₁.2.2) : Fin 1 ⊕ Fin 4 ⊕ Fin a), .inr (.inl 3)) ∈
          (fn x₂ hx₂).edges := by rw [← heq]; simp [fn, cycle8, cycle8Walk]
      rcases hqPair x₂.1 with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩ <;>
        simpa [fn, cycle8, cycle8Walk, hq1, hq2] using he
    have hu₂ : x₁.2.1.2 = x₂.2.1.2 := by
      have hm : (.inr (.inr x₁.2.1.2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ cycleVerts (fn x₂ hx₂) := by
        rw [← heq]; dsimp only [fn]; rw [cycleVerts_cycle8]; simp
      dsimp only [fn] at hm; rw [cycleVerts_cycle8] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq,
        false_or, or_false] at hm
      rcases hm with h | h | h
      · exact False.elim (h12_₁ (hu₁.trans h.symm))
      · exact h
      · exact False.elim (ht₁.2.2 (hu₃.trans h.symm))
    have hb : x₁.1 = x₂.1 := by
      have he : s((.inr (.inr x₁.2.1.1) : Fin 1 ⊕ Fin 4 ⊕ Fin a), .inr (.inl (qPair x₁.1).1)) ∈
          (fn x₂ hx₂).edges := by rw [← heq]; simp [fn, cycle8, cycle8Walk]
      rw [hu₁] at he
      have hne12 : x₂.2.1.1 ≠ x₂.2.1.2 := h12_₂
      have hne13 : x₂.2.1.1 ≠ x₂.2.2 := ht₂.2.1.symm
      have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases hfin2 x₁.1 with h1 | h1 <;> rcases hfin2 x₂.1 with h2 | h2
      · rw [h1, h2]
      · simp [fn, cycle8, cycle8Walk, qPair, h1, h2, hne12, hne13] at he
      · simp [fn, cycle8, cycle8Walk, qPair, h1, h2, hne12, hne13] at he
      · rw [h1, h2]
    exact Prod.ext hb (Prod.ext (Prod.ext hu₁ hu₂) hu₃)
  · obtain ⟨hZc, h8⟩ := Finset.mem_filter.mp hZ
    rcases classify_cycle_graphB hZc with ⟨_, rfl⟩ | ⟨_, hq, _, _, hu, rfl⟩ |
      ⟨q₁, q₂, hq, u₁, u₂, u₃, h12, h13, h23, rfl⟩
    · rw [card_cycleVerts_cycle4] at h8; omega
    · rw [card_cycleVerts_cycle6 a hq hu] at h8; omega
    · have ht : ((u₁, u₂), u₃) ∈ triples := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          h12⟩, Finset.mem_univ _⟩, h13.symm, h23.symm⟩
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(0, ((u₁, u₂), u₃)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ht⟩,
          SimpleCycle.ext rfl⟩
      · exact ⟨(1, ((u₁, u₂), u₃)), Finset.mem_product.mpr ⟨Finset.mem_univ _, ht⟩,
          SimpleCycle.ext rfl⟩

/-- Deleting any $8$-cycle containing `.inl 0` from `graphB a` leaves $(a - 3) K_1$. -/
noncomputable def graphBDeleteEightCycleIso {a : ℕ} {Z : SimpleCycle (graphB a)}
    (hZ : Z ∈ cyclesContaining (graphB a) (.inl 0)) (h8 : #(cycleVerts Z) = 8) :
    (graphB a).induce ((cycleVerts Z : Set _)ᶜ) ≃g (⊥ : SimpleGraph (Fin (a - 3))) := by
  have h0 : (.inl 0 : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∈ (cycleVerts Z : Set _) :=
    Finset.mem_coe.mpr (mem_cyclesContaining_iff.mp hZ)
  have hcards : Fintype.card {k : Fin 4 // (.inr (.inl k) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = 0 ∧
      Fintype.card {j : Fin a // (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
      (cycleVerts Z : Set _)} = a - 3 := by
    rcases classify_cycle_graphB hZ with ⟨_, rfl⟩ | ⟨_, hq, _, _, hu, rfl⟩ |
      ⟨q₁, q₂, hq, u₁, u₂, u₃, h12, h13, h23, rfl⟩
    · rw [card_cycleVerts_cycle4] at h8; omega
    · rw [card_cycleVerts_cycle6 a hq hu] at h8; omega
    · refine ⟨?_, ?_⟩
      · rw [Fintype.card_subtype, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;>
          simp [cycleVerts_cycle8] at hk
      · rw [Fintype.card_subtype]
        have hf : (Finset.univ.filter fun j : Fin a ↦
            (.inr (.inr j) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ∉
              (cycleVerts (cycle8 a hq h12 h13 h23) : Set _)) =
            Finset.univ \ {u₁, u₂, u₃} := by
          ext j; simp [cycleVerts_cycle8, not_or]
        have h3card : ({u₁, u₂, u₃} : Finset (Fin a)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
        rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, h3card]
  exact ((graphBInduceComplBipartiteIso h0).trans <|
    completeBipartiteCongr (Fintype.equivFinOfCardEq hcards.1)
      (Fintype.equivFinOfCardEq hcards.2)).trans (completeBipartiteZeroLeftIso (Fin (a - 3)))

/-- Characteristic polynomial of $B_a$ derived directly via Schwenk's vertex- and cycle-deletion
recurrence (`charpoly_adjMatrix_schwenk`) at the apex vertex `.inl 0`. -/
theorem charpoly_graphB_via_schwenk {R : Type*} [CommRing R] (a : ℕ) :
    ((graphB a).adjMatrix R).charpoly =
      Polynomial.X ^ (a + 5) - Polynomial.C ((4 * a + 2 : ℕ) : R) * Polynomial.X ^ (a + 3) +
        Polynomial.C ((4 * a : ℕ) : R) * Polynomial.X ^ (a + 1) := by
  classical
  rw [charpoly_adjMatrix_schwenk (graphB a) R (.inl 0),
    (graphBDeleteApexIso a).charpoly_adjMatrix_eq R, neighborFinset_graphB_inl_zero,
    Finset.sum_pair (by simp : (.inr (.inl 2) : Fin 1 ⊕ Fin 4 ⊕ Fin a) ≠ .inr (.inl 3)),
    (graphBDeleteApexAndNeighborIso a 2).charpoly_adjMatrix_eq R,
    (graphBDeleteApexAndNeighborIso a 3).charpoly_adjMatrix_eq R]
  let C := cyclesContaining (graphB a) (.inl 0)
  let C₄ := C.filter fun Z ↦ #(cycleVerts Z) = 4
  let C₆ := C.filter fun Z ↦ #(cycleVerts Z) = 6
  let C₈ := C.filter fun Z ↦ #(cycleVerts Z) = 8
  have hpart : C = (C₄ ∪ C₆) ∪ C₈ := by
    ext Z; simp only [C₄, C₆, C₈, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hZ ↦ ?_, fun h ↦ by rcases h with (⟨hZ, _⟩ | ⟨hZ, _⟩) | ⟨hZ, _⟩ <;> exact hZ⟩
    rcases card_cycleVerts_mem_cyclesContaining_graphB hZ with h4 | h6 | h8
    · exact .inl (.inl ⟨hZ, h4⟩)
    · exact .inl (.inr ⟨hZ, h6⟩)
    · exact .inr ⟨hZ, h8⟩
  have hd46 : Disjoint C₄ C₆ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd468 : Disjoint (C₄ ∪ C₆) C₈ := Finset.disjoint_left.mpr fun Z h12 h8 ↦ by
    have := (Finset.mem_filter.mp h8).2
    rcases Finset.mem_union.mp h12 with h4 | h6
    · have := (Finset.mem_filter.mp h4).2; omega
    · have := (Finset.mem_filter.mp h6).2; omega
  have hsumC : (∑ Z ∈ C, (((graphB a).induce ((cycleVerts Z : Set _)ᶜ)).adjMatrix R).charpoly) =
      (a : R[X]) * ((completeBipartiteGraph (Fin 2) (Fin (a - 1))).adjMatrix R).charpoly +
      ((2 * a * (a - 1) : ℕ) : R[X]) *
        ((completeBipartiteGraph (Fin 1) (Fin (a - 2))).adjMatrix R).charpoly +
      ((2 * a * (a - 1) * (a - 2) : ℕ) : R[X]) *
        ((⊥ : SimpleGraph (Fin (a - 3))).adjMatrix R).charpoly := by
    rw [hpart, Finset.sum_union hd468, Finset.sum_union hd46,
      Finset.sum_congr rfl (fun Z hZ ↦ (graphBDeleteFourCycleIso (Finset.mem_filter.mp hZ).1
        (Finset.mem_filter.mp hZ).2).charpoly_adjMatrix_eq R),
      Finset.sum_congr rfl (fun Z hZ ↦ (graphBDeleteSixCycleIso (Finset.mem_filter.mp hZ).1
        (Finset.mem_filter.mp hZ).2).charpoly_adjMatrix_eq R),
      Finset.sum_congr rfl (fun Z hZ ↦ (graphBDeleteEightCycleIso (Finset.mem_filter.mp hZ).1
        (Finset.mem_filter.mp hZ).2).charpoly_adjMatrix_eq R),
      Finset.sum_const, Finset.sum_const, Finset.sum_const,
      card_cyclesContaining_graphB_four, card_cyclesContaining_graphB_six,
      card_cyclesContaining_graphB_eight, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsumC, charpoly_completeBipartite_of_one_le (by omega) a,
    charpoly_completeBipartite_of_one_le (by omega) a,
    charpoly_completeBipartite_of_one_le (by omega) (a - 1),
    charpoly_completeBipartite_of_one_le (by omega) (a - 2),
    charpoly_bot_fin_eq (a - 3)]
  rcases a with _ | (_ | (_ | m))
  · simp [map_ofNat]; ring
  · simp [map_ofNat]; ring
  · simp only [show 4 + 2 = 6 by omega, show 6 - 2 = 4 by omega, show 3 + 2 = 5 by omega,
      show 5 - 2 = 3 by omega, show 2 - 1 = 1 by omega, show 2 + 1 = 3 by omega,
      show 2 - 2 = 0 by omega, show 1 + 0 = 1 by omega, show 2 + 5 = 7 by omega,
      pow_zero, pow_one, Polynomial.C_eq_natCast]
    push_cast; ring
  · simp only [show 4 + (m + 3) = m + 7 by omega, show m + 7 - 2 = m + 5 by omega,
      show 3 + (m + 3) = m + 6 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 3 - 1 = m + 2 by omega, show 2 + (m + 2) = m + 4 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
      show 1 + (m + 1) = m + 2 by omega, show m + 2 - 2 = m by omega,
      show m + 3 - 3 = m by omega, show m + 3 + 5 = m + 8 by omega,
      show m + 3 + 3 = m + 6 by omega, Polynomial.C_eq_natCast]
    push_cast; ring

end Papers.arxiv_2506_06934
