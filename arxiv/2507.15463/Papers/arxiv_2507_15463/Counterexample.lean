module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2507_15463.Defs

/-!
# Augmented 3-Cube Counterexample Separating Hamilton-Connectedness and Paired 2-Coverability

This module formalizes the 8-vertex counterexample from the introduction of `arXiv:2507.15463v1` in
standard Lean axioms, proving that the converse of `IsPairedTwoCoverable.isHamiltonConnected`
fails:

1. **Carrier and graph definition**: On the canonical 3-dimensional hypercube vertex type
   `Fin 3 → Bool`, `augmentedCubeGraph` is obtained from `SimpleGraph.hypercubeGraph 3` by adding
   the two face-diagonal edges `{000, 011}` and `{100, 111}`. While `SimpleGraph.hypercubeGraph 3`
   itself is bipartite and hence not Hamilton-connected
   (`not_isHamiltonConnected_hypercubeGraph_three`), adding `{000, 011}` and `{100, 111}` destroys
   bipartiteness (`not_isBipartite_augmentedCubeGraph`).
2. **Automorphisms and Hamilton-connectedness**: `augmentedCubeGraph` admits three commuting
   involutive graph automorphisms (`flipZeroIso`, `swapOneTwoIso`, and `flipOneTwoIso`) generating
   an automorphism subgroup of order `8`. Together with walk reversal, these symmetries reduce all
   `28` unordered pairs of distinct vertices to `8` orbit representatives, each joined by an
   explicit 7-step Hamiltonian path (`isHamiltonConnected_augmentedCubeGraph`).
3. **Forced edges, neighborhood blocking, and failure of `HasP2C`**: For the disjoint terminal
   quadruple `(u = 000, v = 101; x = 100, y = 001)`, every simple path `p : 000 ↝ 101` avoiding
   `x = 100` and `y = 001` must traverse one of the edges `{011, 111}` or `{110, 111}`
   (`mem_edges_of_isPath_augmentedCubeGraph`), and therefore contains either every neighbor of
   `y = 001` or every neighbor of `x = 100` (`neighbor_mem_support_of_isPath_augmentedCubeGraph`).
   Consequently, no walk `q : 100 ↝ 001` can be vertex-disjoint from `p`
   (`not_exists_disjoint_walk_augmentedCubeGraph`), so `P2C(000, 101; 100, 001)` fails
   (`not_hasP2C_augmentedCubeGraph`).
4. **Strict separation corollaries**: `augmentedCubeGraph` is Hamilton-connected yet not paired
   2-coverable (`not_isPairedTwoCoverable_augmentedCubeGraph`,
   `exists_isHamiltonConnected_and_not_isPairedTwoCoverable`).

## Main declarations

- `Papers.arxiv_2507_15463.cubeWord`, `Papers.arxiv_2507_15463.augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.augmentedCubeGraph_adj`,
  `Papers.arxiv_2507_15463.instDecidableRelAugmentedCubeGraphAdj`,
  `Papers.arxiv_2507_15463.hypercubeGraph_le_augmentedCubeGraph`
- `Papers.arxiv_2507_15463.not_isBipartite_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.not_isHamiltonConnected_hypercubeGraph_three`
- `Papers.arxiv_2507_15463.flipZeroIso`, `Papers.arxiv_2507_15463.swapOneTwoIso`,
  `Papers.arxiv_2507_15463.flipOneTwoIso`,
  `Papers.arxiv_2507_15463.isHamiltonConnected_augmentedCubeGraph`
- `Papers.arxiv_2507_15463.mem_edges_of_isPath_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.neighbor_mem_support_of_isPath_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.not_exists_disjoint_isPath_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.not_exists_disjoint_walk_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.not_hasP2C_augmentedCubeGraph`
- `Papers.arxiv_2507_15463.not_isPairedTwoCoverable_augmentedCubeGraph`,
  `Papers.arxiv_2507_15463.exists_isHamiltonConnected_and_not_isPairedTwoCoverable`

## Source correspondence

- Section 1 and Fig. 1 of `arXiv:2507.15463v1` (the augmented 3-dimensional hypercube $G$ obtained
  from $Q_3$ by adding edges $\{000, 011\}$ and $\{100, 111\}$, its Hamilton-connectedness, and the
  non-existence of $P2C(000, 101; 100, 001)$).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. 3-Bit Words and the Augmented 3-Dimensional Hypercube Graph -/

section CubeWordAndAugmentedGraph

/-- Construct a 3-bit word in `Fin 3 → Bool` from its three Boolean coordinates `(b₀, b₁, b₂)`. -/
def cubeWord (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  ![b₀, b₁, b₂]

/-- Definitional unfolding of `cubeWord`. -/
theorem cubeWord_def (b₀ b₁ b₂ : Bool) : cubeWord b₀ b₁ b₂ = ![b₀, b₁, b₂] :=
  rfl

@[simp, grind =]
theorem cubeWord_zero (b₀ b₁ b₂ : Bool) : cubeWord b₀ b₁ b₂ 0 = b₀ :=
  rfl

@[simp, grind =]
theorem cubeWord_one (b₀ b₁ b₂ : Bool) : cubeWord b₀ b₁ b₂ 1 = b₁ :=
  rfl

@[simp, grind =]
theorem cubeWord_two (b₀ b₁ b₂ : Bool) : cubeWord b₀ b₁ b₂ 2 = b₂ :=
  rfl

@[simp]
theorem cubeWord_inj {a₀ a₁ a₂ b₀ b₁ b₂ : Bool} :
    cubeWord a₀ a₁ a₂ = cubeWord b₀ b₁ b₂ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
    by simpa using congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

/-- Every 3-bit word `w : Fin 3 → Bool` expands into the vector literal `![w 0, w 1, w 2]`. -/
theorem eta_fin_three_bool (w : Fin 3 → Bool) : w = ![w 0, w 1, w 2] := by
  ext i
  fin_cases i <;> rfl

/-- Every 3-bit word `w : Fin 3 → Bool` equals `cubeWord (w 0) (w 1) (w 2)`. -/
theorem eq_cubeWord (w : Fin 3 → Bool) : w = cubeWord (w 0) (w 1) (w 2) :=
  eta_fin_three_bool w

/-- The 8-vertex simple graph obtained from the 3-dimensional hypercube
`SimpleGraph.hypercubeGraph 3` by adding the two face-diagonal edges `{000, 011}` and
`{100, 111}`. -/
def augmentedCubeGraph : SimpleGraph (Fin 3 → Bool) :=
  SimpleGraph.hypercubeGraph 3 ⊔
    SimpleGraph.edge ![false, false, false] ![false, true, true] ⊔
    SimpleGraph.edge ![true, false, false] ![true, true, true]

/-- Definitional unfolding of `augmentedCubeGraph`. -/
theorem augmentedCubeGraph_def :
    augmentedCubeGraph =
      SimpleGraph.hypercubeGraph 3 ⊔
        SimpleGraph.edge ![false, false, false] ![false, true, true] ⊔
        SimpleGraph.edge ![true, false, false] ![true, true, true] :=
  rfl

/-- Adjacency characterization of `augmentedCubeGraph`: two vertices are adjacent if and only if
they are adjacent in `SimpleGraph.hypercubeGraph 3` or form one of the two added edges `{000, 011}`
or `{100, 111}`. -/
@[simp, grind =]
theorem augmentedCubeGraph_adj {v w : Fin 3 → Bool} :
    augmentedCubeGraph.Adj v w ↔
      (SimpleGraph.hypercubeGraph 3).Adj v w ∨
        (v = ![false, false, false] ∧ w = ![false, true, true] ∨
          v = ![false, true, true] ∧ w = ![false, false, false]) ∨
        (v = ![true, false, false] ∧ w = ![true, true, true] ∨
          v = ![true, true, true] ∧ w = ![true, false, false]) := by
  have hne₀ : (![false, false, false] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  have hne₁ : (![true, false, false] : Fin 3 → Bool) ≠ ![true, true, true] := by decide
  rw [augmentedCubeGraph_def, SimpleGraph.sup_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    SimpleGraph.edge_adj]
  refine ⟨?_, ?_⟩
  · rintro ((hhyp | ⟨h₀, -⟩) | ⟨h₁, -⟩)
    · exact Or.inl hhyp
    · exact Or.inr (Or.inl h₀)
    · exact Or.inr (Or.inr h₁)
  · rintro (hhyp | h₀ | h₁)
    · exact Or.inl (Or.inl hhyp)
    · refine Or.inl (Or.inr ⟨h₀, ?_⟩)
      rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne₀
      · exact hne₀.symm
    · refine Or.inr ⟨h₁, ?_⟩
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne₁
      · exact hne₁.symm

/-- Decidable adjacency instance for `augmentedCubeGraph`. -/
instance instDecidableRelAugmentedCubeGraphAdj : DecidableRel augmentedCubeGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ augmentedCubeGraph_adj.symm

/-- The 3-dimensional hypercube `SimpleGraph.hypercubeGraph 3` is a spanning subgraph of
`augmentedCubeGraph`. -/
theorem hypercubeGraph_le_augmentedCubeGraph :
    SimpleGraph.hypercubeGraph 3 ≤ augmentedCubeGraph :=
  le_sup_left.trans le_sup_left

/-- The added chord `{000, 011}` is an edge of `augmentedCubeGraph`. -/
theorem adj_augmentedCubeGraph_000_011 :
    augmentedCubeGraph.Adj ![false, false, false] ![false, true, true] := by
  decide

/-- The added chord `{100, 111}` is an edge of `augmentedCubeGraph`. -/
theorem adj_augmentedCubeGraph_100_111 :
    augmentedCubeGraph.Adj ![true, false, false] ![true, true, true] := by
  decide

/-- Unlike `SimpleGraph.hypercubeGraph 3`, `augmentedCubeGraph` is not bipartite because `{000,
010, 011}` spans a triangle. -/
theorem not_isBipartite_augmentedCubeGraph : ¬ augmentedCubeGraph.IsBipartite := by
  rintro ⟨c⟩
  have h₀₁ : c ![false, false, false] ≠ c ![false, true, false] :=
    c.valid (by decide : augmentedCubeGraph.Adj ![false, false, false] ![false, true, false])
  have h₁₂ : c ![false, true, false] ≠ c ![false, true, true] :=
    c.valid (by decide : augmentedCubeGraph.Adj ![false, true, false] ![false, true, true])
  have h₀₂ : c ![false, false, false] ≠ c ![false, true, true] :=
    c.valid adj_augmentedCubeGraph_000_011
  generalize c ![false, false, false] = a at h₀₁ h₀₂
  generalize c ![false, true, false] = b at h₀₁ h₁₂
  generalize c ![false, true, true] = d at h₁₂ h₀₂
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all

private lemma walk_color_parity {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), ((c u).val + p.length) % 2 = (c v).val
  | _, _, .nil => by
    simp only [SimpleGraph.Walk.length_nil, add_zero]
    exact Nat.mod_eq_of_lt (c _).isLt
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj q => by
    have hne : c u ≠ c w := c.valid hadj
    have hstep : ((c u).val + 1) % 2 = (c w).val := by
      generalize c u = a at hne ⊢
      generalize c w = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    calc
      ((c u).val + (SimpleGraph.Walk.cons hadj q).length) % 2
          = (((c u).val + 1) + q.length) % 2 := by
            rw [SimpleGraph.Walk.length_cons, Nat.add_comm q.length 1, Nat.add_assoc]
      _ = (((c u).val + 1) % 2 + q.length) % 2 := by rw [Nat.ModEq.add_right _ (Nat.mod_modEq _ 2)]
      _ = ((c w).val + q.length) % 2 := by rw [hstep]
      _ = (c v).val := walk_color_parity c q

/-- The unaugmented 3-dimensional hypercube `SimpleGraph.hypercubeGraph 3` is not
Hamilton-connected: any spanning path has odd length `7`, whereas `000` and `011` lie in the same
bipartition class and can only be joined by even-length walks. -/
theorem not_isHamiltonConnected_hypercubeGraph_three :
    ¬ IsHamiltonConnected (SimpleGraph.hypercubeGraph 3) := by
  intro hhc
  have hne : (![false, false, false] : Fin 3 → Bool) ≠ ![false, true, true] := by decide
  obtain ⟨p, hp⟩ := (isHamiltonConnected_iff.mp hhc).2 hne
  have hlen : p.length = 7 := by
    rw [hp.length_eq]
    decide
  let par : SimpleGraph.Coloring (SimpleGraph.hypercubeGraph 3) (Fin 2) :=
    SimpleGraph.Coloring.mk
      (fun x ↦ ⟨(hammingDist (![false, false, false] : Fin 3 → Bool) x) % 2,
        Nat.mod_lt _ (by decide)⟩)
      (fun {x y} hadj hcol ↦ by
        rw [eta_fin_three_bool x, eta_fin_three_bool y] at hadj hcol
        revert hadj hcol
        cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide)
  have hpar := walk_color_parity par p
  have h000 : (par ![false, false, false]).val = 0 := by decide
  have h011 : (par ![false, true, true]).val = 0 := by decide
  rw [h000, h011, hlen] at hpar
  omega

end CubeWordAndAugmentedGraph

/-! ### 2. Involutive Automorphisms and Hamilton-Connectedness -/

section AutomorphismsAndHamiltonConnected

private lemma forall_fin_three_bool {P : (Fin 3 → Bool) → Prop}
    (h : ∀ b₀ b₁ b₂ : Bool, P ![b₀, b₁, b₂]) (w : Fin 3 → Bool) : P w :=
  eta_fin_three_bool w ▸ h (w 0) (w 1) (w 2)

/-- Involutive graph automorphism of `augmentedCubeGraph` negating coordinate `0`, swapping the
two added chords `{000, 011}` and `{100, 111}`. -/
def flipZeroIso : augmentedCubeGraph ≃g augmentedCubeGraph where
  toFun w := ![!w 0, w 1, w 2]
  invFun w := ![!w 0, w 1, w 2]
  left_inv := by intro w; ext i; fin_cases i <;> simp
  right_inv := by intro w; ext i; fin_cases i <;> simp
  map_rel_iff' {x y} := by
    change augmentedCubeGraph.Adj ![!x 0, x 1, x 2] ![!y 0, y 1, y 2] ↔ augmentedCubeGraph.Adj x y
    conv_rhs => rw [eta_fin_three_bool x, eta_fin_three_bool y]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

@[simp, grind =]
theorem flipZeroIso_apply (w : Fin 3 → Bool) : flipZeroIso w = ![!w 0, w 1, w 2] := rfl

@[simp]
theorem flipZeroIso_symm : flipZeroIso.symm = flipZeroIso := rfl

/-- Involutive graph automorphism of `augmentedCubeGraph` swapping coordinates `1` and `2`, fixing
the endpoints `000`, `011`, `100`, and `111` of both added chords. -/
def swapOneTwoIso : augmentedCubeGraph ≃g augmentedCubeGraph where
  toFun w := ![w 0, w 2, w 1]
  invFun w := ![w 0, w 2, w 1]
  left_inv := by intro w; ext i; fin_cases i <;> simp
  right_inv := by intro w; ext i; fin_cases i <;> simp
  map_rel_iff' {x y} := by
    change augmentedCubeGraph.Adj ![x 0, x 2, x 1] ![y 0, y 2, y 1] ↔ augmentedCubeGraph.Adj x y
    conv_rhs => rw [eta_fin_three_bool x, eta_fin_three_bool y]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

@[simp, grind =]
theorem swapOneTwoIso_apply (w : Fin 3 → Bool) : swapOneTwoIso w = ![w 0, w 2, w 1] := rfl

@[simp]
theorem swapOneTwoIso_symm : swapOneTwoIso.symm = swapOneTwoIso := rfl

/-- Involutive graph automorphism of `augmentedCubeGraph` negating coordinates `1` and `2`
simultaneously, swapping `000 ↔ 011` and `100 ↔ 111`. -/
def flipOneTwoIso : augmentedCubeGraph ≃g augmentedCubeGraph where
  toFun w := ![w 0, !w 1, !w 2]
  invFun w := ![w 0, !w 1, !w 2]
  left_inv := by intro w; ext i; fin_cases i <;> simp
  right_inv := by intro w; ext i; fin_cases i <;> simp
  map_rel_iff' {x y} := by
    change augmentedCubeGraph.Adj ![x 0, !x 1, !x 2] ![y 0, !y 1, !y 2] ↔ augmentedCubeGraph.Adj x y
    conv_rhs => rw [eta_fin_three_bool x, eta_fin_three_bool y]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

@[simp, grind =]
theorem flipOneTwoIso_apply (w : Fin 3 → Bool) : flipOneTwoIso w = ![w 0, !w 1, !w 2] := rfl

@[simp]
theorem flipOneTwoIso_symm : flipOneTwoIso.symm = flipOneTwoIso := rfl

private def HasSpanningPath (u v : Fin 3 → Bool) : Prop :=
  ∃ p : augmentedCubeGraph.Walk u v, p.IsPath ∧ ∀ w : Fin 3 → Bool, w ∈ p.support

private lemma HasSpanningPath.symm {u v : Fin 3 → Bool} (h : HasSpanningPath u v) :
    HasSpanningPath v u := by
  obtain ⟨p, hp, hcov⟩ := h
  exact ⟨p.reverse, hp.reverse, fun w ↦ by simpa using hcov w⟩

private lemma HasSpanningPath.of_iso (e : augmentedCubeGraph ≃g augmentedCubeGraph)
    {u v : Fin 3 → Bool} (h : HasSpanningPath (e u) (e v)) : HasSpanningPath u v := by
  obtain ⟨p, hp, hcov⟩ := h
  let q : augmentedCubeGraph.Walk u v :=
    (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
  refine ⟨q, ?_, fun w ↦ ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simpa [q] using hp.support_nodup.map e.symm.injective
  · simp only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨e w, hcov (e w), e.symm_apply_apply w⟩

private lemma hasSpanningPath_of_eight
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : Fin 3 → Bool)
    (h₀₁ : augmentedCubeGraph.Adj v₀ v₁ := by decide)
    (h₁₂ : augmentedCubeGraph.Adj v₁ v₂ := by decide)
    (h₂₃ : augmentedCubeGraph.Adj v₂ v₃ := by decide)
    (h₃₄ : augmentedCubeGraph.Adj v₃ v₄ := by decide)
    (h₄₅ : augmentedCubeGraph.Adj v₄ v₅ := by decide)
    (h₅₆ : augmentedCubeGraph.Adj v₅ v₆ := by decide)
    (h₆₇ : augmentedCubeGraph.Adj v₆ v₇ := by decide)
    (hnd : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List (Fin 3 → Bool)).Nodup := by decide) :
    HasSpanningPath v₀ v₇ := by
  let p : augmentedCubeGraph.Walk v₀ v₇ :=
    .cons h₀₁ (.cons h₁₂ (.cons h₂₃ (.cons h₃₄ (.cons h₄₅ (.cons h₅₆ (.cons h₆₇ .nil))))))
  have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; exact hnd
  have hham : p.IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨hp, ?_⟩
    have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
    rw [hcard]
    rfl
  exact ⟨p, hp, hham.mem_support⟩

-- Orbit representative 1: `000 → 001 → 101 → 100 → 111 → 110 → 010 → 011`
private lemma hasSpanningPath_000_011 :
    HasSpanningPath ![false, false, false] ![false, true, true] :=
  hasSpanningPath_of_eight ![false, false, false] ![false, false, true] ![true, false, true]
    ![true, false, false] ![true, true, true] ![true, true, false] ![false, true, false]
    ![false, true, true]

-- Orbit representative 2: `000 → 001 → 011 → 010 → 110 → 111 → 101 → 100`
private lemma hasSpanningPath_000_100 :
    HasSpanningPath ![false, false, false] ![true, false, false] :=
  hasSpanningPath_of_eight ![false, false, false] ![false, false, true] ![false, true, true]
    ![false, true, false] ![true, true, false] ![true, true, true] ![true, false, true]
    ![true, false, false]

-- Orbit representative 3: `000 → 001 → 011 → 010 → 110 → 100 → 101 → 111`
private lemma hasSpanningPath_000_111 :
    HasSpanningPath ![false, false, false] ![true, true, true] :=
  hasSpanningPath_of_eight ![false, false, false] ![false, false, true] ![false, true, true]
    ![false, true, false] ![true, true, false] ![true, false, false] ![true, false, true]
    ![true, true, true]

-- Orbit representative 4: `000 → 011 → 010 → 110 → 111 → 100 → 101 → 001`
private lemma hasSpanningPath_000_001 :
    HasSpanningPath ![false, false, false] ![false, false, true] :=
  hasSpanningPath_of_eight ![false, false, false] ![false, true, true] ![false, true, false]
    ![true, true, false] ![true, true, true] ![true, false, false] ![true, false, true]
    ![false, false, true]

-- Orbit representative 5: `000 → 001 → 011 → 010 → 110 → 111 → 100 → 101`
private lemma hasSpanningPath_000_101 :
    HasSpanningPath ![false, false, false] ![true, false, true] :=
  hasSpanningPath_of_eight ![false, false, false] ![false, false, true] ![false, true, true]
    ![false, true, false] ![true, true, false] ![true, true, true] ![true, false, false]
    ![true, false, true]

-- Orbit representative 6: `001 → 000 → 011 → 111 → 101 → 100 → 110 → 010`
private lemma hasSpanningPath_001_010 :
    HasSpanningPath ![false, false, true] ![false, true, false] :=
  hasSpanningPath_of_eight ![false, false, true] ![false, false, false] ![false, true, true]
    ![true, true, true] ![true, false, true] ![true, false, false] ![true, true, false]
    ![false, true, false]

-- Orbit representative 7: `001 → 000 → 010 → 011 → 111 → 110 → 100 → 101`
private lemma hasSpanningPath_001_101 :
    HasSpanningPath ![false, false, true] ![true, false, true] :=
  hasSpanningPath_of_eight ![false, false, true] ![false, false, false] ![false, true, false]
    ![false, true, true] ![true, true, true] ![true, true, false] ![true, false, false]
    ![true, false, true]

-- Orbit representative 8: `001 → 011 → 010 → 000 → 100 → 101 → 111 → 110`
private lemma hasSpanningPath_001_110 :
    HasSpanningPath ![false, false, true] ![true, true, false] :=
  hasSpanningPath_of_eight ![false, false, true] ![false, true, true] ![false, true, false]
    ![false, false, false] ![true, false, false] ![true, false, true] ![true, true, true]
    ![true, true, false]

private lemma hasSpanningPath_zero_zero_zero :
    ∀ v : Fin 3 → Bool, ![false, false, false] ≠ v → HasSpanningPath ![false, false, false] v :=
  forall_fin_three_bool fun b₀ b₁ b₂ hv ↦ by
    cases b₀ <;> cases b₁ <;> cases b₂
    · exact (hv rfl).elim
    · exact hasSpanningPath_000_001
    · exact HasSpanningPath.of_iso swapOneTwoIso (by simpa using hasSpanningPath_000_001)
    · exact hasSpanningPath_000_011
    · exact hasSpanningPath_000_100
    · exact hasSpanningPath_000_101
    · exact HasSpanningPath.of_iso swapOneTwoIso (by simpa using hasSpanningPath_000_101)
    · exact hasSpanningPath_000_111

private lemma hasSpanningPath_of_eq_coord {v : Fin 3 → Bool} :
    ∀ u : Fin 3 → Bool, u 1 = u 2 → u ≠ v → HasSpanningPath u v :=
  forall_fin_three_bool fun u₀ u₁ u₂ hu huv ↦ by
    cases u₀ <;> cases u₁ <;> cases u₂
    · exact hasSpanningPath_zero_zero_zero v huv
    · simp at hu
    · simp at hu
    · refine HasSpanningPath.of_iso flipOneTwoIso ?_
      have h0 : flipOneTwoIso ![false, true, true] = ![false, false, false] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_zero _ (h0 ▸ flipOneTwoIso.injective.ne huv)
    · refine HasSpanningPath.of_iso flipZeroIso ?_
      have h0 : flipZeroIso ![true, false, false] = ![false, false, false] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_zero _ (h0 ▸ flipZeroIso.injective.ne huv)
    · simp at hu
    · simp at hu
    · let e := flipOneTwoIso.trans flipZeroIso
      refine HasSpanningPath.of_iso e ?_
      have h0 : e ![true, true, true] = ![false, false, false] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_zero _ (h0 ▸ e.injective.ne huv)

private lemma hasSpanningPath_zero_zero_one :
    ∀ v : Fin 3 → Bool, v 1 ≠ v 2 → ![false, false, true] ≠ v →
      HasSpanningPath ![false, false, true] v :=
  forall_fin_three_bool fun v₀ v₁ v₂ hv huv ↦ by
    cases v₀ <;> cases v₁ <;> cases v₂
    · simp at hv
    · exact (huv rfl).elim
    · exact hasSpanningPath_001_010
    · simp at hv
    · simp at hv
    · exact hasSpanningPath_001_101
    · exact hasSpanningPath_001_110
    · simp at hv

private lemma hasSpanningPath_of_ne_coord {v : Fin 3 → Bool} (hv : v 1 ≠ v 2) :
    ∀ u : Fin 3 → Bool, u 1 ≠ u 2 → u ≠ v → HasSpanningPath u v :=
  forall_fin_three_bool fun u₀ u₁ u₂ hu huv ↦ by
    cases u₀ <;> cases u₁ <;> cases u₂
    · simp at hu
    · exact hasSpanningPath_zero_zero_one v hv huv
    · refine HasSpanningPath.of_iso swapOneTwoIso ?_
      have h0 : swapOneTwoIso ![false, true, false] = ![false, false, true] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_one _ (fun h ↦ hv (by simpa using h.symm))
        (h0 ▸ swapOneTwoIso.injective.ne huv)
    · simp at hu
    · simp at hu
    · refine HasSpanningPath.of_iso flipZeroIso ?_
      have h0 : flipZeroIso ![true, false, true] = ![false, false, true] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_one _ (by simpa using hv)
        (h0 ▸ flipZeroIso.injective.ne huv)
    · let e := swapOneTwoIso.trans flipZeroIso
      refine HasSpanningPath.of_iso e ?_
      have h0 : e ![true, true, false] = ![false, false, true] := by decide
      rw [h0]
      exact hasSpanningPath_zero_zero_one _ (fun h ↦ hv (by simpa [e] using h.symm))
        (h0 ▸ e.injective.ne huv)
    · simp at hu

/-- The augmented 3-dimensional hypercube `augmentedCubeGraph` is Hamilton-connected: every pair of
distinct vertices in `Fin 3 → Bool` is joined by a spanning simple path. -/
theorem isHamiltonConnected_augmentedCubeGraph : IsHamiltonConnected augmentedCubeGraph := by
  rw [isHamiltonConnected_def]
  refine ⟨⟨![false, false, false]⟩, fun u v huv ↦ ?_⟩
  by_cases hu : u 1 = u 2
  · exact hasSpanningPath_of_eq_coord u hu huv
  · by_cases hv : v 1 = v 2
    · exact (hasSpanningPath_of_eq_coord v hv huv.symm).symm
    · exact hasSpanningPath_of_ne_coord hv u hu huv

end AutomorphismsAndHamiltonConnected

/-! ### 3. Forced Edges, Neighborhood Blocking, and Non-Existence of `P2C(000, 101; 100, 001)` -/

section NeighborhoodsAndNoP2C

/-- In `augmentedCubeGraph`, the neighbors of `101` are precisely `001`, `100`, and `111`. -/
theorem augmentedCubeGraph_adj_101_iff {w : Fin 3 → Bool} :
    augmentedCubeGraph.Adj ![true, false, true] w ↔
      w = ![false, false, true] ∨ w = ![true, false, false] ∨ w = ![true, true, true] := by
  rw [eta_fin_three_bool w]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> decide

/-- In `augmentedCubeGraph`, the neighbors of `111` are precisely `011`, `101`, `110`, and `100`. -/
theorem augmentedCubeGraph_adj_111_iff {w : Fin 3 → Bool} :
    augmentedCubeGraph.Adj ![true, true, true] w ↔
      w = ![false, true, true] ∨ w = ![true, false, true] ∨
        w = ![true, true, false] ∨ w = ![true, false, false] := by
  rw [eta_fin_three_bool w]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> decide

/-- In `augmentedCubeGraph`, the neighbors of `001` are precisely `000`, `011`, and `101`. -/
theorem augmentedCubeGraph_adj_001_iff {w : Fin 3 → Bool} :
    augmentedCubeGraph.Adj ![false, false, true] w ↔
      w = ![false, false, false] ∨ w = ![false, true, true] ∨ w = ![true, false, true] := by
  rw [eta_fin_three_bool w]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> decide

/-- In `augmentedCubeGraph`, the neighbors of `100` are precisely `000`, `101`, `110`, and `111`. -/
theorem augmentedCubeGraph_adj_100_iff {w : Fin 3 → Bool} :
    augmentedCubeGraph.Adj ![true, false, false] w ↔
      w = ![false, false, false] ∨ w = ![true, false, true] ∨
        w = ![true, true, false] ∨ w = ![true, true, true] := by
  rw [eta_fin_three_bool w]
  cases w 0 <;> cases w 1 <;> cases w 2 <;> decide

private lemma exists_first_step_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (r : G.Walk a b) :
    ∃ (c : V) (hadj : G.Adj a c) (r' : G.Walk c b), r = .cons hadj r' := by
  cases r with
  | nil => exact (hab rfl).elim
  | cons hadj r' => exact ⟨_, hadj, r', rfl⟩

/-- Every simple path `p` from `000` to `101` in `augmentedCubeGraph` that avoids `100` and `001`
must traverse one of the two edges `{011, 111}` or `{110, 111}`. -/
theorem mem_edges_of_isPath_augmentedCubeGraph
    {p : augmentedCubeGraph.Walk ![false, false, false] ![true, false, true]}
    (hp : p.IsPath) (hx : ![true, false, false] ∉ p.support)
    (hy : ![false, false, true] ∉ p.support) :
    s(![false, true, true], ![true, true, true]) ∈ p.edges ∨
      s(![true, true, false], ![true, true, true]) ∈ p.edges := by
  have hrev_path : p.reverse.IsPath := hp.reverse
  have hne₁ : (![true, false, true] : Fin 3 → Bool) ≠ ![false, false, false] := by decide
  obtain ⟨z₁, hadj₁, p₁, hp_rev⟩ := exists_first_step_of_ne hne₁ p.reverse
  have hz₁_rev : z₁ ∈ p.reverse.support := by
    rw [hp_rev]
    simp
  have hz₁_supp : z₁ ∈ p.support := by simpa using hz₁_rev
  have hz₁_eq : z₁ = ![true, true, true] := by
    rcases augmentedCubeGraph_adj_101_iff.mp hadj₁ with rfl | rfl | rfl
    · exact (hy hz₁_supp).elim
    · exact (hx hz₁_supp).elim
    · rfl
  subst hz₁_eq
  rw [hp_rev, SimpleGraph.Walk.cons_isPath_iff] at hrev_path
  obtain ⟨hp₁, h101_not_p₁⟩ := hrev_path
  have hne₂ : (![true, true, true] : Fin 3 → Bool) ≠ ![false, false, false] := by decide
  obtain ⟨z₂, hadj₂, p₂, rfl⟩ := exists_first_step_of_ne hne₂ p₁
  have hz₂_p₁ : z₂ ∈ (SimpleGraph.Walk.cons hadj₂ p₂).support := by simp
  have hz₂_rev : z₂ ∈ p.reverse.support := by
    rw [hp_rev]
    exact List.mem_cons_of_mem _ hz₂_p₁
  have hz₂_supp : z₂ ∈ p.support := by simpa using hz₂_rev
  have hedge_mem : s(z₂, ![true, true, true]) ∈ p.edges := by
    have hmem_rev : s(![true, true, true], z₂) ∈ p.reverse.edges := by
      rw [hp_rev]
      simp
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap] at hmem_rev
    exact hmem_rev
  rcases augmentedCubeGraph_adj_111_iff.mp hadj₂ with rfl | rfl | rfl | rfl
  · exact Or.inl hedge_mem
  · exact (h101_not_p₁ hz₂_p₁).elim
  · exact Or.inr hedge_mem
  · exact (hx hz₂_supp).elim

/-- Every simple path `p` from `000` to `101` in `augmentedCubeGraph` that avoids `100` and `001`
contains either every neighbor of `001` or every neighbor of `100` in its support. -/
theorem neighbor_mem_support_of_isPath_augmentedCubeGraph
    {p : augmentedCubeGraph.Walk ![false, false, false] ![true, false, true]}
    (hp : p.IsPath) (hx : ![true, false, false] ∉ p.support)
    (hy : ![false, false, true] ∉ p.support) :
    (∀ w : Fin 3 → Bool, augmentedCubeGraph.Adj ![false, false, true] w → w ∈ p.support) ∨
      (∀ w : Fin 3 → Bool, augmentedCubeGraph.Adj ![true, false, false] w → w ∈ p.support) := by
  have h000 : ![false, false, false] ∈ p.support := p.start_mem_support
  have h101 : ![true, false, true] ∈ p.support := p.end_mem_support
  rcases mem_edges_of_isPath_augmentedCubeGraph hp hx hy with he | he
  · have h011 : ![false, true, true] ∈ p.support :=
      p.fst_mem_support_of_mem_edges he
    refine Or.inl fun w hw ↦ ?_
    rcases augmentedCubeGraph_adj_001_iff.mp hw with rfl | rfl | rfl
    · exact h000
    · exact h011
    · exact h101
  · have h110 : ![true, true, false] ∈ p.support :=
      p.fst_mem_support_of_mem_edges he
    have h111 : ![true, true, true] ∈ p.support :=
      p.snd_mem_support_of_mem_edges he
    refine Or.inr fun w hw ↦ ?_
    rcases augmentedCubeGraph_adj_100_iff.mp hw with rfl | rfl | rfl | rfl
    · exact h000
    · exact h101
    · exact h110
    · exact h111

/-- In `augmentedCubeGraph`, there do not exist vertex-disjoint simple paths joining `000` to `101`
and `100` to `001`. -/
theorem not_exists_disjoint_isPath_augmentedCubeGraph :
    ¬ ∃ (p : augmentedCubeGraph.Walk ![false, false, false] ![true, false, true])
        (q : augmentedCubeGraph.Walk ![true, false, false] ![false, false, true]),
        p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support := by
  rintro ⟨p, q, hp, -, hdisj⟩
  have hx : ![true, false, false] ∉ p.support :=
    fun h ↦ hdisj h q.start_mem_support
  have hy : ![false, false, true] ∉ p.support :=
    fun h ↦ hdisj h q.end_mem_support
  rcases neighbor_mem_support_of_isPath_augmentedCubeGraph hp hx hy with hblock_y | hblock_x
  · have hne : (![false, false, true] : Fin 3 → Bool) ≠ ![true, false, false] := by decide
    obtain ⟨w, hadj, q', hq_rev⟩ := exists_first_step_of_ne hne q.reverse
    have hw_rev : w ∈ q.reverse.support := by
      rw [hq_rev]
      simp
    have hw_q : w ∈ q.support := by simpa using hw_rev
    exact hdisj (hblock_y w hadj) hw_q
  · have hne : (![true, false, false] : Fin 3 → Bool) ≠ ![false, false, true] := by decide
    obtain ⟨w, hadj, q', rfl⟩ := exists_first_step_of_ne hne q
    have hw_q : w ∈ (SimpleGraph.Walk.cons hadj q').support := by simp
    exact hdisj (hblock_x w hadj) hw_q

/-- In `augmentedCubeGraph`, there do not exist vertex-disjoint walks joining `000` to `101` and
`100` to `001`. -/
theorem not_exists_disjoint_walk_augmentedCubeGraph :
    ¬ ∃ (p : augmentedCubeGraph.Walk ![false, false, false] ![true, false, true])
        (q : augmentedCubeGraph.Walk ![true, false, false] ![false, false, true]),
        p.support.Disjoint q.support := by
  rintro ⟨p, q, hdisj⟩
  exact not_exists_disjoint_isPath_augmentedCubeGraph
    ⟨p.bypass, q.bypass, p.bypass_isPath, q.bypass_isPath, fun w hwp hwq ↦
      hdisj (p.support_bypass_subset_support hwp) (q.support_bypass_subset_support hwq)⟩

/-- `augmentedCubeGraph` does not admit paired 2-disjoint path cover paths `P2C(000, 101; 100,
001)`. -/
theorem not_hasP2C_augmentedCubeGraph :
    ¬ HasP2C augmentedCubeGraph ![false, false, false] ![true, false, true]
      ![true, false, false] ![false, false, true] := by
  intro h
  obtain ⟨p, q, hpq⟩ := hasP2C_iff.mp h
  obtain ⟨hp, hq, hdisj, -⟩ := isP2CPaths_iff.mp hpq
  exact not_exists_disjoint_isPath_augmentedCubeGraph ⟨p, q, hp, hq, hdisj⟩

end NeighborhoodsAndNoP2C

/-! ### 4. Separation of Hamilton-Connectedness and Paired 2-Coverability -/

section SeparationCorollaries

/-- The four vertices `(000, 101, 100, 001)` in `Fin 3 → Bool` form a disjoint terminal
quadruple. -/
theorem isDisjointTerminalQuadruple_augmentedCubeTerminals :
    IsDisjointTerminalQuadruple
      (![false, false, false] : Fin 3 → Bool) ![true, false, true]
      ![true, false, false] ![false, false, true] := by
  rw [isDisjointTerminalQuadruple_iff]
  decide

/-- `augmentedCubeGraph` is not paired 2-coverable. -/
theorem not_isPairedTwoCoverable_augmentedCubeGraph :
    ¬ IsPairedTwoCoverable augmentedCubeGraph := by
  intro h
  exact not_hasP2C_augmentedCubeGraph
    ((isPairedTwoCoverable_iff.mp h).2 isDisjointTerminalQuadruple_augmentedCubeTerminals)

/-- There exists a simple graph on `Fin 3 → Bool` that is Hamilton-connected but not paired
2-coverable, showing that the converse of `IsPairedTwoCoverable.isHamiltonConnected` fails. -/
theorem exists_isHamiltonConnected_and_not_isPairedTwoCoverable :
    ∃ G : SimpleGraph (Fin 3 → Bool), IsHamiltonConnected G ∧ ¬ IsPairedTwoCoverable G :=
  ⟨augmentedCubeGraph, isHamiltonConnected_augmentedCubeGraph,
    not_isPairedTwoCoverable_augmentedCubeGraph⟩

end SeparationCorollaries

end Papers.arxiv_2507_15463
