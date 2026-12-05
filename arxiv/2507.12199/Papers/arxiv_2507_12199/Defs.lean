module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Token Meeting Problem: Definitions and Structural Bounds

This module formalizes the foundational definitions, objective functions, and structural bounds
for qubit routing with commuting two-qubit gates and the associated Token Meeting Problem (TMP)
from `arXiv:2507.12199v1`.

Given a hardware graph `H : SimpleGraph V` on physical qubits `V` and an algorithm graph
`A : SimpleGraph Q` on logical qubits (tokens) `Q`, we formalize:
- finite edge matchings `IsMatchingSet H M` and their bridge to `SimpleGraph.Subgraph.IsMatching`,
- edge transpositions `edgeSwap`, matching permutations `matchingPerm`, and evolved token-to-node
  bijections `stepBijection`,
- routed circuit `FullSolution`s and TMP swap `Solution`s together with swap and step metrics,
- optimal swap and step objectives `minSwaps`, `minSteps`, and `minSwapsAt`,
- step-increase monotonicity, termination of the iterative step-increase search, swap-vs-step
  bounds, graph isomorphism invariance, spanning-subgraph monotonicity, and the zero-cost
  characterization via subgraph containment `A ⊑ H`.

## Main declarations

- `Papers.arxiv_2507_12199.IsMatchingSet`: finite edge-set matching predicate on
  `SimpleGraph V`.
- `Papers.arxiv_2507_12199.matchingSubgraph`: subgraph spanned by a finite edge set.
- `Papers.arxiv_2507_12199.edgeSwap`: transposition on `V` associated with `e : Sym2 V`.
- `Papers.arxiv_2507_12199.matchingPerm`: involution `π_M` induced by a finite edge set `M`.
- `Papers.arxiv_2507_12199.stepBijection`: token allocation `f_t : Q ≃ V` after `t` swap steps.
- `Papers.arxiv_2507_12199.FullSolution`: full routed quantum circuit with swap and gate layers.
- `Papers.arxiv_2507_12199.Solution`: Token Meeting Problem swap solution.
- `Papers.arxiv_2507_12199.minSwaps`, `minSteps`, `minSwapsAt`: optimal TMP swap/step values.
- `Papers.arxiv_2507_12199.minSwapsAt_succ_le`: step-increase monotonicity of `minSwapsAt`.
- `Papers.arxiv_2507_12199.minSwapsAt_eq_coe_iff` and `stepIncreaseSearch`: termination and
  correctness of the step-increase search algorithm.
- `Papers.arxiv_2507_12199.minSteps_le_minSwaps` and `minSwaps_le_half_card_mul_minSteps`:
  comparison bounds between minimum steps and minimum swaps.
- `Papers.arxiv_2507_12199.Solution.mapIso`, `minSwaps_congr`, `minSteps_congr`,
  `minSwapsAt_congr`: invariance under graph isomorphisms.
- `Papers.arxiv_2507_12199.subgraph_hierarchy`: monotonicity under spanning subgraphs.
- `Papers.arxiv_2507_12199.subgraph_isomorphism_iff`: zero-swap / zero-step characterization via
  subgraph containment `A ⊑ H`.

## Source correspondence

- `eq:mapping` (`content.tex` lines 210–215): `edgeSwap`, `matchingPerm`, `stepBijection`.
- Full solutions and Definitions in Section 2 (`content.tex` lines 204–260): `FullSolution`,
  `Solution`, `minSwaps`, `minSteps`, `minSwapsAt`.
- `lem:step_increase_decreases_swaps` (`content.tex` lines 266–268): `minSwapsAt_succ_le`.
- `alg:step_increase` and `prop:termination_increasing_steps` (`content.tex` lines 301–333):
  `stepIncreaseSearch`, `minSwapsAt_sub_lt_of_minSteps_le`, `minSwapsAt_eq_coe_iff`.
- `lem:mt_ml_bounds` (`content.tex` lines 346–352): `minSteps_le_minSwaps`,
  `minSwaps_le_half_card_mul_minSteps`.
- `cor:isomorphism_trafo` (`content.tex` lines 358–361): `Solution.mapIso`, `minSwaps_congr`,
  `minSteps_congr`, `minSwapsAt_congr`.
- `lem:subgraph_hierarchy` (`content.tex` lines 365–376): `subgraph_hierarchy`,
  `minSteps_le_of_isContained`, `minSwapsAt_le_of_isContained`, `minSwaps_le_of_isContained`.
- `lem:subgraph_isomorphism` (`content.tex` lines 1266–1276): `subgraph_isomorphism_iff`,
  `minSteps_eq_zero_iff_isContained`, `minSwaps_eq_zero_iff_isContained`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

private theorem exists_eq_pair_of_mem {V : Type*} {v : V} {e : Sym2 V} (hv : v ∈ e) :
    ∃ w, e = s(v, w) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨a, Sym2.eq_swap⟩

/-! ### Finite Edge Matchings and Subgraph Bridge -/

section MatchingSet

variable {V V' : Type*}

/-- A finite set of unordered vertex pairs `M : Finset (Sym2 V)` is a matching in `H` if every
pair in `M` is an edge of `H` and distinct edges in `M` share no common endpoint. -/
def IsMatchingSet (H : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ H.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

theorem isMatchingSet_def (H : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingSet H M = ((∀ e ∈ M, e ∈ H.edgeSet) ∧
      ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂) := by rfl

theorem isMatchingSet_iff (H : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingSet H M ↔ (∀ e ∈ M, e ∈ H.edgeSet) ∧
      ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂ := by rfl

@[simp]
theorem isMatchingSet_empty (H : SimpleGraph V) : IsMatchingSet H (∅ : Finset (Sym2 V)) := by
  rw [isMatchingSet_iff]; simp

@[simp, grind =]
theorem isMatchingSet_singleton {H : SimpleGraph V} {u v : V} :
    IsMatchingSet H {s(u, v)} ↔ H.Adj u v := by
  rw [isMatchingSet_iff]; simp

theorem IsMatchingSet.mem_edgeSet {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {e : Sym2 V} (he : e ∈ M) : e ∈ H.edgeSet :=
  hM.1 e he

theorem IsMatchingSet.adj_of_mem {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {u v : V} (huv : s(u, v) ∈ M) : H.Adj u v :=
  (H.mem_edgeSet).mp (hM.1 s(u, v) huv)

theorem IsMatchingSet.ne_of_mem {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {u v : V} (huv : s(u, v) ∈ M) : u ≠ v :=
  (hM.adj_of_mem huv).ne

theorem IsMatchingSet.not_isDiag_of_mem {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {e : Sym2 V} (he : e ∈ M) : ¬ e.IsDiag :=
  H.not_isDiag_of_mem_edgeSet (hM.1 e he)

theorem IsMatchingSet.disjoint_of_ne {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hne : e₁ ≠ e₂)
    {v : V} (hv : v ∈ e₁) : v ∉ e₂ :=
  hM.2 he₁ he₂ hne v hv

theorem IsMatchingSet.mono_graph {H H' : SimpleGraph V} {M : Finset (Sym2 V)}
    (hHH' : H ≤ H') (hM : IsMatchingSet H M) : IsMatchingSet H' M :=
  ⟨fun e he ↦ SimpleGraph.edgeSet_mono hHH' (hM.1 e he), hM.2⟩

theorem IsMatchingSet.subset {H : SimpleGraph V} {M' M : Finset (Sym2 V)}
    (hsub : M' ⊆ M) (hM : IsMatchingSet H M) : IsMatchingSet H M' :=
  ⟨fun e he ↦ hM.1 e (hsub he), fun _ he₁ _ he₂ hne ↦ hM.2 (hsub he₁) (hsub he₂) hne⟩

/-- Map a matching edge set along a graph isomorphism. -/
theorem IsMatchingSet.map_iso {H : SimpleGraph V} {H' : SimpleGraph V'}
    (σ : H ≃g H') {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    IsMatchingSet H' (M.map σ.toEquiv.toEmbedding.sym2Map) := by
  refine ⟨fun e' he' ↦ ?_, fun e₁' he₁' e₂' he₂' hne v' hv₁' hv₂' ↦ ?_⟩
  · rcases Finset.mem_map.mp he' with ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v => exact (H'.mem_edgeSet).mpr (σ.map_rel_iff.mpr (hM.adj_of_mem he))
  · rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
    obtain ⟨v, rfl⟩ := σ.toEquiv.surjective v'
    exact hM.2 he₁ he₂ (fun h ↦ hne (congrArg _ h)) v
      (by simpa [Function.Embedding.sym2Map] using hv₁')
      (by simpa [Function.Embedding.sym2Map] using hv₂')

/-- The subgraph of `H` formed by the edges of `H` belonging to `M` on their incident vertices. -/
def matchingSubgraph (H : SimpleGraph V) (M : Finset (Sym2 V)) : H.Subgraph where
  verts := {v : V | ∃ w, H.Adj v w ∧ s(v, w) ∈ M}
  Adj u v := H.Adj u v ∧ s(u, v) ∈ M
  adj_sub h := h.1
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩

theorem matchingSubgraph_def (H : SimpleGraph V) (M : Finset (Sym2 V)) :
    matchingSubgraph H M =
      { verts := {v : V | ∃ w, H.Adj v w ∧ s(v, w) ∈ M}
        Adj := fun u v ↦ H.Adj u v ∧ s(u, v) ∈ M
        adj_sub := fun h ↦ h.1
        edge_vert := fun h ↦ ⟨_, h⟩
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩ } := by rfl

@[simp, grind =]
theorem mem_verts_matchingSubgraph_iff (H : SimpleGraph V) (M : Finset (Sym2 V)) (v : V) :
    v ∈ (matchingSubgraph H M).verts ↔ ∃ w, H.Adj v w ∧ s(v, w) ∈ M := by rfl

@[simp, grind =]
theorem matchingSubgraph_adj_iff (H : SimpleGraph V) (M : Finset (Sym2 V)) (u v : V) :
    (matchingSubgraph H M).Adj u v ↔ H.Adj u v ∧ s(u, v) ∈ M := by rfl

/-- Bridge equivalence between `IsMatchingSet H M` and Mathlib's `SimpleGraph.Subgraph.IsMatching`
on `matchingSubgraph H M`. -/
theorem isMatchingSet_iff_matchingSubgraph (H : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsMatchingSet H M ↔
      (↑M : Set (Sym2 V)) ⊆ H.edgeSet ∧ (matchingSubgraph H M).IsMatching := by
  rw [isMatchingSet_iff]
  constructor
  · rintro ⟨hsub, hdisj⟩
    refine ⟨fun e he ↦ hsub e he, fun v hv ↦ ?_⟩
    rcases (mem_verts_matchingSubgraph_iff H M v).mp hv with ⟨w, hvw, hm⟩
    refine ⟨w, (matchingSubgraph_adj_iff H M v w).mpr ⟨hvw, hm⟩, fun w' hw' ↦ ?_⟩
    obtain ⟨hvw', hm'⟩ := (matchingSubgraph_adj_iff H M v w').mp hw'
    by_contra hne
    have hse : s(v, w') ≠ s(v, w) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne rfl
      · exact hvw.ne rfl
    exact hdisj hm' hm hse v (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w)
  · rintro ⟨hsub, hmatch⟩
    refine ⟨fun e he ↦ hsub he, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
    obtain ⟨w₁, rfl⟩ := exists_eq_pair_of_mem hv₁
    obtain ⟨w₂, rfl⟩ := exists_eq_pair_of_mem hv₂
    have hadj₁ : (matchingSubgraph H M).Adj v w₁ :=
      (matchingSubgraph_adj_iff H M v w₁).mpr ⟨(H.mem_edgeSet).mp (hsub he₁), he₁⟩
    have hadj₂ : (matchingSubgraph H M).Adj v w₂ :=
      (matchingSubgraph_adj_iff H M v w₂).mpr ⟨(H.mem_edgeSet).mp (hsub he₂), he₂⟩
    exact hne (hmatch.eq_of_adj_left hadj₁ hadj₂ ▸ rfl)

theorem IsMatchingSet.isMatching_matchingSubgraph {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (matchingSubgraph H M).IsMatching :=
  ((isMatchingSet_iff_matchingSubgraph H M).mp hM).2

theorem IsMatchingSet.edgeSet_matchingSubgraph {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (matchingSubgraph H M).edgeSet = (M : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Subgraph.mem_edgeSet, matchingSubgraph_adj_iff, Finset.mem_coe]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM.adj_of_mem h, h⟩⟩

/-- Every matching in a finite graph on `V` has at most `⌊|V| / 2⌋` edges. -/
theorem IsMatchingSet.card_le_half [Fintype V] {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : M.card ≤ Fintype.card V / 2 := by
  classical
  let endpts : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
  have hcard_two : ∀ e ∈ M, (endpts e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have heq : endpts s(u, v) = {u, v} := by ext x; simp [endpts]
      rw [heq, Finset.card_pair (hM.ne_of_mem he)]
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint endpts := fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      simp only [endpts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hM.2 he₁ he₂ hne v hv₁ hv₂
  have hle : (M.biUnion endpts).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_two, Finset.sum_const, smul_eq_mul]
    at hle
  omega

end MatchingSet

/-! ### Edge Swaps, Matching Permutations, and Step Bijections -/

section Permutations

variable {Q Q' V V' : Type*}

/-- The transposition on `V` swapping the two endpoints of `e : Sym2 V` (and `1` on diagonals). -/
noncomputable def edgeSwap (e : Sym2 V) : Equiv.Perm V :=
  let dec := Classical.decEq V
  Sym2.lift ⟨fun u v ↦ @Equiv.swap V dec u v, fun u v ↦ @Equiv.swap_comm V dec u v⟩ e

theorem edgeSwap_def (e : Sym2 V) :
    edgeSwap e = (let dec := Classical.decEq V
      Sym2.lift ⟨fun u v ↦ @Equiv.swap V dec u v, fun u v ↦ @Equiv.swap_comm V dec u v⟩ e) := by
  rfl

theorem edgeSwap_pair_eq_swap [DecidableEq V] (u v : V) :
    edgeSwap s(u, v) = Equiv.swap u v := by
  rw [edgeSwap_def, Sym2.lift_mk]; congr!

@[simp, grind =]
theorem edgeSwap_diag (v : V) : edgeSwap s(v, v) = 1 := by
  classical rw [edgeSwap_pair_eq_swap, Equiv.swap_self]; rfl

@[simp, grind =]
theorem edgeSwap_apply_left (u v : V) : edgeSwap s(u, v) u = v := by
  classical rw [edgeSwap_pair_eq_swap, Equiv.swap_apply_left]

@[simp, grind =]
theorem edgeSwap_apply_right (u v : V) : edgeSwap s(u, v) v = u := by
  classical rw [edgeSwap_pair_eq_swap, Equiv.swap_apply_right]

theorem edgeSwap_apply_of_ne_of_ne {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    edgeSwap s(u, v) x = x := by
  classical rw [edgeSwap_pair_eq_swap, Equiv.swap_apply_of_ne_of_ne hxu hxv]

theorem edgeSwap_apply_of_not_mem {e : Sym2 V} {x : V} (hx : x ∉ e) : edgeSwap e x = x := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff, not_or] at hx
    exact edgeSwap_apply_of_ne_of_ne hx.1 hx.2

@[simp, grind =]
theorem edgeSwap_self_apply (e : Sym2 V) (v : V) : edgeSwap e (edgeSwap e v) = v := by
  classical
  induction e using Sym2.ind with
  | _ u w => rw [edgeSwap_pair_eq_swap, Equiv.swap_apply_self]

@[simp, grind =]
theorem edgeSwap_symm (e : Sym2 V) : (edgeSwap e).symm = edgeSwap e := by
  ext v; exact (edgeSwap e).injective (by simp)

/-- Swaps of vertex-disjoint unordered pairs commute in `Equiv.Perm V`. -/
theorem edgeSwap_commute_of_disjoint {e₁ e₂ : Sym2 V}
    (hd : ∀ v, v ∈ e₁ → v ∉ e₂) : Commute (edgeSwap e₁) (edgeSwap e₂) := by
  classical
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hu₁ : u₁ ≠ u₂ ∧ u₁ ≠ v₂ := by
        simpa [Sym2.mem_iff] using hd u₁ (Sym2.mem_mk_left u₁ v₁)
      have hv₁ : v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
        simpa [Sym2.mem_iff] using hd v₁ (Sym2.mem_mk_right u₁ v₁)
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, edgeSwap_pair_eq_swap,
        Equiv.swap_apply_def]
      grind

private theorem edgeSwap_map_equiv (σ : V ≃ V') (e : Sym2 V) :
    edgeSwap (σ.toEmbedding.sym2Map e) = σ.symm.trans ((edgeSwap e).trans σ) := by
  induction e using Sym2.ind with
  | _ u v =>
    ext x'
    obtain ⟨x, rfl⟩ := σ.surjective x'
    have hmap : σ.toEmbedding.sym2Map s(u, v) = s(σ u, σ v) := by
      simp [Function.Embedding.sym2Map]
    simp only [hmap, Equiv.trans_apply, Equiv.symm_apply_apply]
    by_cases hxu : x = u
    · subst hxu; simp
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [edgeSwap_apply_of_ne_of_ne hxu hxv,
          edgeSwap_apply_of_ne_of_ne (σ.injective.ne hxu) (σ.injective.ne hxv)]

private theorem pairwise_commute_map_equiv_iff (σ : V ≃ V') (M : Finset (Sym2 V)) :
    ((M.map σ.toEmbedding.sym2Map : Finset (Sym2 V')) : Set (Sym2 V')).Pairwise
        (Commute on edgeSwap) ↔
      (M : Set (Sym2 V)).Pairwise (Commute on edgeSwap) := by
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    have h' := h (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ he₁))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ he₂))
      (fun heq ↦ hne (σ.toEmbedding.sym2Map.injective heq))
    change edgeSwap _ * edgeSwap _ = edgeSwap _ * edgeSwap _ at h' ⊢
    ext v
    have hv := Equiv.Perm.ext_iff.mp h' (σ v)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, edgeSwap_map_equiv,
      Equiv.trans_apply, Equiv.symm_apply_apply] at hv ⊢
    exact σ.injective hv
  · intro h e₁' he₁' e₂' he₂' hne'
    rcases Finset.mem_map.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp he₂' with ⟨e₂, he₂, rfl⟩
    have h' := h he₁ he₂ (fun heq ↦ hne' (congrArg _ heq))
    change edgeSwap _ * edgeSwap _ = edgeSwap _ * edgeSwap _ at h' ⊢
    ext v'
    obtain ⟨v, rfl⟩ := σ.surjective v'
    have hv := Equiv.Perm.ext_iff.mp h' v
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, edgeSwap_map_equiv,
      Equiv.trans_apply, Equiv.symm_apply_apply] at hv ⊢
    exact congrArg σ hv

/-- The permutation `π_M : Equiv.Perm V` induced by a finite set of edges `M : Finset (Sym2 V)`,
defined as the product of `edgeSwap e` over `e ∈ M` when these swaps pairwise commute (in
particular for every graph matching `M`), and `1` otherwise. -/
noncomputable def matchingPerm (M : Finset (Sym2 V)) : Equiv.Perm V :=
  @dite _ ((M : Set (Sym2 V)).Pairwise (Commute on edgeSwap)) (Classical.propDecidable _)
    (fun h ↦ M.noncommProd edgeSwap h) (fun _ ↦ 1)

theorem matchingPerm_def (M : Finset (Sym2 V)) :
    matchingPerm M =
      @dite _ ((M : Set (Sym2 V)).Pairwise (Commute on edgeSwap)) (Classical.propDecidable _)
        (fun h ↦ M.noncommProd edgeSwap h) (fun _ ↦ 1) := by rfl

/-- Edge swaps of any matching `M` in `H` pairwise commute. -/
theorem IsMatchingSet.pairwise_commute_edgeSwap {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (M : Set (Sym2 V)).Pairwise (Commute on edgeSwap) :=
  fun _ he₁ _ he₂ hne ↦ edgeSwap_commute_of_disjoint (hM.2 he₁ he₂ hne)

/-- For any matching `M`, `matchingPerm M` equals the product of the transpositions `edgeSwap e`
over `e ∈ M`. -/
theorem matchingPerm_eq_prod_swap {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) :
    matchingPerm M = M.noncommProd edgeSwap hM.pairwise_commute_edgeSwap := by
  rw [matchingPerm_def]
  split_ifs with h
  · rfl
  · exact absurd hM.pairwise_commute_edgeSwap h

@[simp, grind =]
theorem matchingPerm_empty : matchingPerm (∅ : Finset (Sym2 V)) = 1 := by
  rw [matchingPerm_def]
  split_ifs with h
  · exact Finset.noncommProd_empty _ _
  · exact absurd (by simp : ((∅ : Finset (Sym2 V)) : Set (Sym2 V)).Pairwise _) h

theorem matchingPerm_empty_eq_refl : matchingPerm (∅ : Finset (Sym2 V)) = Equiv.refl V :=
  matchingPerm_empty

@[simp, grind =]
theorem matchingPerm_singleton (e : Sym2 V) :
    matchingPerm ({e} : Finset (Sym2 V)) = edgeSwap e := by
  rw [matchingPerm_def]
  split_ifs with h
  · simp
  · exact absurd (by simp : (({e} : Finset (Sym2 V)) : Set (Sym2 V)).Pairwise _) h

/-- A vertex incident to no edge of a matching `M` is fixed by `matchingPerm M`. -/
theorem matchingPerm_apply_of_not_mem {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {v : V} (hv : ∀ w, s(v, w) ∉ M) :
    matchingPerm M v = v := by
  rw [matchingPerm_eq_prod_swap hM]
  induction M using Finset.cons_induction with
  | empty => rfl
  | cons e M' he ih =>
    have hM' : IsMatchingSet H M' := hM.subset (Finset.subset_cons he)
    rw [Finset.noncommProd_cons]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hve : v ∉ e := fun hmem ↦ by
      obtain ⟨w, rfl⟩ := exists_eq_pair_of_mem hmem
      exact hv w (Finset.mem_cons_self _ _)
    rw [ih hM' (fun w hw ↦ hv w (Finset.mem_cons_of_mem hw)), edgeSwap_apply_of_not_mem hve]

/-- On an edge `s(u, v) ∈ M` of a matching `M`, `matchingPerm M` sends `u` to `v`. -/
theorem matchingPerm_apply_of_mem {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {u v : V} (huv : s(u, v) ∈ M) :
    matchingPerm M u = v := by
  rw [matchingPerm_eq_prod_swap hM]
  induction M using Finset.cons_induction with
  | empty => simp at huv
  | cons e M' he ih =>
    have hM' : IsMatchingSet H M' := hM.subset (Finset.subset_cons he)
    rw [Finset.noncommProd_cons]
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rcases Finset.mem_cons.mp huv with rfl | huv'
    · have hu_not : ∀ w, s(u, w) ∉ M' := fun w huw ↦
        hM.2 (Finset.mem_cons_of_mem huw) (Finset.mem_cons_self _ _)
          (fun h ↦ he (h ▸ huw)) u (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u v)
      have hfix : M'.noncommProd edgeSwap
          (hM.pairwise_commute_edgeSwap.mono fun _ ↦ Finset.mem_cons.2 ∘ Or.inr) u = u := by
        rw [← matchingPerm_eq_prod_swap hM']
        exact matchingPerm_apply_of_not_mem hM' hu_not
      rw [hfix, edgeSwap_apply_left]
    · have hve : v ∉ e :=
        hM.2 (Finset.mem_cons_of_mem huv') (Finset.mem_cons_self _ _)
          (fun h ↦ he (h ▸ huv')) v (Sym2.mem_mk_right u v)
      rw [ih hM' huv', edgeSwap_apply_of_not_mem hve]

theorem matchingPerm_apply_of_mem_right {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) {u v : V} (huv : s(u, v) ∈ M) :
    matchingPerm M v = u :=
  matchingPerm_apply_of_mem hM (Sym2.eq_swap ▸ huv)

/-- For any matching `M`, `matchingPerm M` is an involution on `V`. -/
theorem matchingPerm_self_comp {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) (v : V) : matchingPerm M (matchingPerm M v) = v := by
  by_cases hv : ∃ w, s(v, w) ∈ M
  · rcases hv with ⟨w, hvw⟩
    rw [matchingPerm_apply_of_mem hM hvw, matchingPerm_apply_of_mem_right hM hvw]
  · push Not at hv
    rw [matchingPerm_apply_of_not_mem hM hv, matchingPerm_apply_of_not_mem hM hv]

theorem matchingPerm_involutive {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : Function.Involutive (matchingPerm M) :=
  matchingPerm_self_comp hM

theorem matchingPerm_symm {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (matchingPerm M).symm = matchingPerm M := by
  ext v; exact (matchingPerm M).injective (by simp [matchingPerm_self_comp hM])

private theorem noncommProd_of_eq {α β : Type*} [Monoid β] {s₁ s₂ : Finset α} (hs : s₁ = s₂)
    (f : α → β) (c₁ : (s₁ : Set α).Pairwise (Commute on f))
    (c₂ : (s₂ : Set α).Pairwise (Commute on f)) :
    s₁.noncommProd f c₁ = s₂.noncommProd f c₂ := by
  subst hs; rfl

/-- Equivariance of `matchingPerm` under any bijection `σ : V ≃ V'`. -/
theorem matchingPerm_map_equiv (σ : V ≃ V') (M : Finset (Sym2 V)) :
    matchingPerm (M.map σ.toEmbedding.sym2Map) =
      σ.symm.trans ((matchingPerm M).trans σ) := by
  rw [matchingPerm_def, matchingPerm_def]
  split_ifs with h' h h
  · induction M using Finset.cons_induction with
    | empty => ext v'; simp
    | cons e M₀ he ih =>
      have h₀ : (M₀ : Set (Sym2 V)).Pairwise (Commute on edgeSwap) :=
        h.mono fun _ ↦ Finset.mem_cons.2 ∘ Or.inr
      have h₀' := (pairwise_commute_map_equiv_iff σ M₀).mpr h₀
      have hmap := Finset.map_cons σ.toEmbedding.sym2Map e M₀ he
      have hc₂ : ((Finset.cons (σ.toEmbedding.sym2Map e) (M₀.map σ.toEmbedding.sym2Map)
          ((Finset.mem_map' σ.toEmbedding.sym2Map).not.mpr he) : Finset (Sym2 V')) :
          Set (Sym2 V')).Pairwise (Commute on edgeSwap) := hmap ▸ h'
      have hprod : ((Finset.cons e M₀ he).map σ.toEmbedding.sym2Map).noncommProd edgeSwap h' =
          edgeSwap (σ.toEmbedding.sym2Map e) *
            (M₀.map σ.toEmbedding.sym2Map).noncommProd edgeSwap h₀' := by
        rw [noncommProd_of_eq hmap edgeSwap h' hc₂, Finset.noncommProd_cons]
      rw [hprod, Finset.noncommProd_cons, ih h₀' h₀, edgeSwap_map_equiv]
      ext v'; simp [Equiv.Perm.coe_mul]
  · exact absurd ((pairwise_commute_map_equiv_iff σ M).mp h') h
  · exact absurd ((pairwise_commute_map_equiv_iff σ M).mpr h) h'
  · ext v'; simp

/-- Sequence of token-to-node bijections `f_t : Q ≃ V` induced by an initial bijection
`f₁ : Q ≃ V` and a list of swap edge sets `S = [M₀, ..., M_{k-1}]`, indexed from `0` so that
`t = 0` is `f₁` and `t + 1` applies `matchingPerm S[t]` after `f_t` for `t < S.length`. -/
noncomputable def stepBijection (f₁ : Q ≃ V) : List (Finset (Sym2 V)) → ℕ → (Q ≃ V)
  | _, 0 => f₁
  | [], _ + 1 => f₁
  | M :: S, t + 1 => stepBijection (f₁.trans (matchingPerm M)) S t

theorem stepBijection_def (f₁ : Q ≃ V) (S : List (Finset (Sym2 V))) (t : ℕ) :
    stepBijection f₁ S t =
      match S, t with
      | _, 0 => f₁
      | [], _ + 1 => f₁
      | M :: S', t' + 1 => stepBijection (f₁.trans (matchingPerm M)) S' t' := by
  cases S <;> cases t <;> rfl

@[simp, grind =]
theorem stepBijection_zero (f₁ : Q ≃ V) (S : List (Finset (Sym2 V))) :
    stepBijection f₁ S 0 = f₁ := by cases S <;> rfl

@[simp, grind =]
theorem stepBijection_nil (f₁ : Q ≃ V) (t : ℕ) : stepBijection f₁ [] t = f₁ := by
  cases t <;> rfl

@[simp, grind =]
theorem stepBijection_cons_succ (f₁ : Q ≃ V) (M : Finset (Sym2 V))
    (S : List (Finset (Sym2 V))) (t : ℕ) :
    stepBijection f₁ (M :: S) (t + 1) = stepBijection (f₁.trans (matchingPerm M)) S t := by rfl

/-- Recurrence `f_{t+1} = π_{M_t} ∘ f_t` for `t < S.length`. -/
theorem stepBijection_succ_of_lt (f₁ : Q ≃ V) (S : List (Finset (Sym2 V)))
    {t : ℕ} (ht : t < S.length) :
    stepBijection f₁ S (t + 1) = (stepBijection f₁ S t).trans (matchingPerm S[t]) := by
  induction S generalizing f₁ t with
  | nil => simp at ht
  | cons M S' ih =>
    cases t with
    | zero => simp
    | succ t' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at ht
      simpa using ih (f₁.trans (matchingPerm M)) ht

theorem stepBijection_of_length_le (f₁ : Q ≃ V) (S : List (Finset (Sym2 V)))
    {t : ℕ} (ht : S.length ≤ t) :
    stepBijection f₁ S t = stepBijection f₁ S S.length := by
  induction S generalizing f₁ t with
  | nil => simp
  | cons M S' ih =>
    cases t with
    | zero => simp at ht
    | succ t' =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
      simpa using ih (f₁.trans (matchingPerm M)) ht

theorem stepBijection_append_of_le (f₁ : Q ≃ V)
    (S₁ S₂ : List (Finset (Sym2 V))) {t : ℕ} (ht : t ≤ S₁.length) :
    stepBijection f₁ (S₁ ++ S₂) t = stepBijection f₁ S₁ t := by
  induction S₁ generalizing f₁ t with
  | nil =>
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0; simp
  | cons M S₁' ih =>
    cases t with
    | zero => simp
    | succ t' =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
      exact ih (f₁.trans (matchingPerm M)) ht

theorem stepBijection_append_add (f₁ : Q ≃ V)
    (S₁ S₂ : List (Finset (Sym2 V))) (t : ℕ) :
    stepBijection f₁ (S₁ ++ S₂) (S₁.length + t) =
      stepBijection (stepBijection f₁ S₁ S₁.length) S₂ t := by
  induction S₁ generalizing f₁ with
  | nil => simp
  | cons M S₁' ih =>
    simp only [List.cons_append, List.length_cons, Nat.succ_add, stepBijection_cons_succ]
    exact ih (f₁.trans (matchingPerm M))

private theorem equiv_trans_one (f₁ : Q ≃ V) : f₁.trans (1 : Equiv.Perm V) = f₁ := by
  ext q; rfl

@[simp, grind =]
theorem stepBijection_append_empty (f₁ : Q ≃ V) (S : List (Finset (Sym2 V))) (t : ℕ) :
    stepBijection f₁ (S ++ [∅]) t = stepBijection f₁ S t := by
  induction S generalizing f₁ t with
  | nil => cases t <;> simp [equiv_trans_one]
  | cons M S' ih =>
    cases t with
    | zero => simp
    | succ t' => exact ih (f₁.trans (matchingPerm M)) t'

@[simp, grind =]
theorem stepBijection_append_replicate_empty (f₁ : Q ≃ V) (S : List (Finset (Sym2 V)))
    (d t : ℕ) : stepBijection f₁ (S ++ List.replicate d ∅) t = stepBijection f₁ S t := by
  induction d generalizing S with
  | zero => simp
  | succ d' ih =>
    have hrep : List.replicate (d' + 1) (∅ : Finset (Sym2 V)) = [∅] ++ List.replicate d' ∅ := rfl
    rw [hrep, ← List.append_assoc, ih (S ++ [∅]), stepBijection_append_empty]

/-- Equivariance of `stepBijection` under bijections `σA : Q ≃ Q'` and `σH : V ≃ V'`. -/
theorem stepBijection_map_equiv (σA : Q ≃ Q') (σH : V ≃ V') (f₁ : Q ≃ V)
    (S : List (Finset (Sym2 V))) (t : ℕ) :
    stepBijection (σA.symm.trans (f₁.trans σH))
        (S.map (Finset.map σH.toEmbedding.sym2Map)) t =
      σA.symm.trans ((stepBijection f₁ S t).trans σH) := by
  induction S generalizing f₁ t with
  | nil => simp
  | cons M S' ih =>
    cases t with
    | zero => simp
    | succ t' =>
      simp only [List.map_cons, stepBijection_cons_succ, matchingPerm_map_equiv]
      have htrans : (σA.symm.trans (f₁.trans σH)).trans
            (σH.symm.trans ((matchingPerm M).trans σH)) =
          σA.symm.trans ((f₁.trans (matchingPerm M)).trans σH) := by ext q'; simp
      rw [htrans, ih (f₁.trans (matchingPerm M)) t']

end Permutations

/-! ### Full Routed Circuits and Token Meeting Problem Solutions -/

/-- A full routed circuit `(f₁, ((M₁, C₁), ..., (Mₖ, Cₖ)))` for hardware graph `H` and
algorithm graph `A`, where each layer consists of disjoint swap and gate matchings in `H`
whose pullbacks under the evolved allocations `f_i` cover the edges of `A`. -/
structure FullSolution {V Q : Type*} (H : SimpleGraph V) (A : SimpleGraph Q) where
  /-- Initial bijection `f₁ : Q ≃ V` from logical qubits to physical qubits. -/
  init : Q ≃ V
  /-- Sequence of circuit layers `(Mᵢ, Cᵢ)` of swap matchings and executed gate matchings. -/
  layers : List (Finset (Sym2 V) × Finset (Sym2 V))
  /-- Every swap layer `Mᵢ` is a matching in `H`. -/
  isMatching_swaps : ∀ L ∈ layers, IsMatchingSet H L.1
  /-- Every gate layer `Cᵢ` is a matching in `H`. -/
  isMatching_gates : ∀ L ∈ layers, IsMatchingSet H L.2
  /-- Swap gates and algorithm gates in each layer are disjoint (`Mᵢ ∩ Cᵢ = ∅`). -/
  disjoint_layers : ∀ L ∈ layers, Disjoint L.1 L.2
  /-- Exact gate coverage `⋃_{i ∈ [k]} fᵢ⁻¹(Cᵢ) = C`. -/
  gate_coverage : ∀ ⦃p q : Q⦄, A.Adj p q ↔
    ∃ t : Fin layers.length,
      s(stepBijection init (layers.map Prod.fst) t.1 p,
        stepBijection init (layers.map Prod.fst) t.1 q) ∈ (layers[t.1]).2

/-- A swap solution `(f₁, (M₁, ..., Mₖ))` to the Token Meeting Problem (TMP) instance `(H, A)`. -/
structure Solution {V Q : Type*} (H : SimpleGraph V) (A : SimpleGraph Q) where
  /-- Initial bijection `f₁ : Q ≃ V` from tokens to hardware nodes. -/
  init : Q ≃ V
  /-- Sequence of swap matchings `(M₁, ..., Mₖ)` in `H`. -/
  matchings : List (Finset (Sym2 V))
  /-- Every swap layer `Mᵢ` in `matchings` is a matching in `H`. -/
  isMatching : ∀ M ∈ matchings, IsMatchingSet H M
  /-- Adjacency condition: every connection `{p, q}` of `A` becomes adjacent in `H` at some
  step `t ≤ matchings.length`. -/
  adj_cond : ∀ ⦃p q : Q⦄, A.Adj p q →
    ∃ t ≤ matchings.length,
      H.Adj (stepBijection init matchings t p) (stepBijection init matchings t q)

section SolutionsAndMetrics

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

/-- Circuit depth `k` of a full solution. -/
def FullSolution.depth (F : FullSolution H A) : ℕ := F.layers.length

theorem FullSolution.depth_def (F : FullSolution H A) : F.depth = F.layers.length := by rfl

@[simp, grind =]
theorem FullSolution.depth_mk (init : Q ≃ V)
    (layers : List (Finset (Sym2 V) × Finset (Sym2 V))) (hs hg hd hc) :
    (FullSolution.mk (H := H) (A := A) init layers hs hg hd hc).depth = layers.length := by rfl

/-- Total number of inserted swap gates `∑ᵢ |Mᵢ|` in a full solution. -/
def FullSolution.numSwaps (F : FullSolution H A) : ℕ := (F.layers.map fun L ↦ L.1.card).sum

theorem FullSolution.numSwaps_def (F : FullSolution H A) :
    F.numSwaps = (F.layers.map fun L ↦ L.1.card).sum := by rfl

@[simp, grind =]
theorem FullSolution.numSwaps_mk (init : Q ≃ V)
    (layers : List (Finset (Sym2 V) × Finset (Sym2 V))) (hs hg hd hc) :
    (FullSolution.mk (H := H) (A := A) init layers hs hg hd hc).numSwaps =
      (layers.map fun L ↦ L.1.card).sum := by rfl

/-- Number of time steps `k` in a TMP solution. -/
def Solution.numSteps (S : Solution H A) : ℕ := S.matchings.length

theorem Solution.numSteps_def (S : Solution H A) : S.numSteps = S.matchings.length := by rfl

@[simp, grind =]
theorem Solution.numSteps_mk (init : Q ≃ V) (matchings : List (Finset (Sym2 V))) (hm ha) :
    (Solution.mk (H := H) (A := A) init matchings hm ha).numSteps = matchings.length := by rfl

/-- Total number of swaps `∑_{t=1}^k |M_t|` in a TMP solution. -/
def Solution.numSwaps (S : Solution H A) : ℕ := (S.matchings.map Finset.card).sum

theorem Solution.numSwaps_def (S : Solution H A) :
    S.numSwaps = (S.matchings.map Finset.card).sum := by rfl

@[simp, grind =]
theorem Solution.numSwaps_mk (init : Q ≃ V) (matchings : List (Finset (Sym2 V))) (hm ha) :
    (Solution.mk (H := H) (A := A) init matchings hm ha).numSwaps =
      (matchings.map Finset.card).sum := by rfl

/-- Every `FullSolution` induces a valid TMP `Solution` retaining its swap layers. -/
def FullSolution.toSolution (F : FullSolution H A) : Solution H A where
  init := F.init
  matchings := F.layers.map Prod.fst
  isMatching M hM := by
    rcases List.mem_map.mp hM with ⟨L, hL, rfl⟩
    exact F.isMatching_swaps L hL
  adj_cond p q hpq := by
    obtain ⟨t, ht⟩ := F.gate_coverage.mp hpq
    exact ⟨t.1, by rw [List.length_map]; exact Nat.le_of_lt t.isLt,
      (F.isMatching_gates (F.layers[t.1]) (List.getElem_mem _)).adj_of_mem ht⟩

@[simp, grind =]
theorem FullSolution.init_toSolution (F : FullSolution H A) : F.toSolution.init = F.init := by rfl

@[simp, grind =]
theorem FullSolution.matchings_toSolution (F : FullSolution H A) :
    F.toSolution.matchings = F.layers.map Prod.fst := by rfl

@[simp, grind =]
theorem FullSolution.numSteps_toSolution (F : FullSolution H A) :
    F.toSolution.numSteps = F.depth := by
  simp [FullSolution.toSolution, FullSolution.depth_def]

@[simp, grind =]
theorem FullSolution.numSwaps_toSolution (F : FullSolution H A) :
    F.toSolution.numSwaps = F.numSwaps := by
  simp [FullSolution.toSolution, FullSolution.numSwaps_def, List.map_map, Function.comp_def]

/-- Every `FullSolution` of depth `k` also induces a TMP `Solution` with `k - 1` swap steps by
dropping the trailing swap layer `Mₖ` (since gates in `Cₖ` execute under `fₖ`). -/
def FullSolution.toTrimmedSolution (F : FullSolution H A) : Solution H A where
  init := F.init
  matchings := (F.layers.map Prod.fst).dropLast
  isMatching M hM := by
    rcases List.mem_map.mp (List.dropLast_subset _ hM) with ⟨L, hL, rfl⟩
    exact F.isMatching_swaps L hL
  adj_cond p q hpq := by
    obtain ⟨t, ht⟩ := F.gate_coverage.mp hpq
    have hgate := F.isMatching_gates (F.layers[t.1]) (List.getElem_mem _)
    set S := F.layers.map Prod.fst
    have hS_ne : S ≠ [] := List.ne_nil_of_length_pos
      (by simp only [S, List.length_map]; exact Nat.zero_lt_of_lt t.isLt)
    have hlen : t.1 ≤ S.dropLast.length := by
      simp only [S, List.length_dropLast, List.length_map]; omega
    have hbij : stepBijection F.init S.dropLast t.1 = stepBijection F.init S t.1 := by
      have happ := List.dropLast_append_getLast hS_ne
      calc stepBijection F.init S.dropLast t.1
          = stepBijection F.init (S.dropLast ++ [S.getLast hS_ne]) t.1 :=
            (stepBijection_append_of_le F.init S.dropLast [S.getLast hS_ne] hlen).symm
        _ = stepBijection F.init S t.1 := by rw [happ]
    exact ⟨t.1, hlen, hbij.symm ▸ hgate.adj_of_mem ht⟩

@[simp, grind =]
theorem FullSolution.init_toTrimmedSolution (F : FullSolution H A) :
    F.toTrimmedSolution.init = F.init := by rfl

@[simp, grind =]
theorem FullSolution.matchings_toTrimmedSolution (F : FullSolution H A) :
    F.toTrimmedSolution.matchings = (F.layers.map Prod.fst).dropLast := by rfl

@[simp, grind =]
theorem FullSolution.numSteps_toTrimmedSolution (F : FullSolution H A) :
    F.toTrimmedSolution.numSteps = F.depth - 1 := by
  simp [FullSolution.toTrimmedSolution, FullSolution.depth_def]

theorem FullSolution.numSwaps_toTrimmedSolution_le (F : FullSolution H A) :
    F.toTrimmedSolution.numSwaps ≤ F.numSwaps := by
  rw [← F.numSwaps_toSolution]
  simp only [FullSolution.toTrimmedSolution, FullSolution.toSolution, Solution.numSwaps_mk]
  set S := F.layers.map Prod.fst
  by_cases hS : S = []
  · simp [hS]
  · conv_rhs => rw [← List.dropLast_append_getLast hS]
    simp

end SolutionsAndMetrics

/-! ### Optimal Swap and Step Metrics -/

/-- Minimum number of swaps `MS(H, A)` over all solutions to `(H, A)` (`⊤` if none exists). -/
noncomputable def minSwaps {V Q : Type*} (H : SimpleGraph V) (A : SimpleGraph Q) : ℕ∞ :=
  ⨅ S : Solution H A, (S.numSwaps : ℕ∞)

/-- Minimum number of steps `MT(H, A)` over all solutions to `(H, A)` (`⊤` if none exists). -/
noncomputable def minSteps {V Q : Type*} (H : SimpleGraph V) (A : SimpleGraph Q) : ℕ∞ :=
  ⨅ S : Solution H A, (S.numSteps : ℕ∞)

/-- Minimum number of swaps `MS(H, A, t)` among solutions with `t` steps (`⊤` if none exists). -/
noncomputable def minSwapsAt {V Q : Type*} (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    ℕ∞ :=
  ⨅ (S : Solution H A) (_ : S.numSteps = t), (S.numSwaps : ℕ∞)

section MetricAPI

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

theorem minSwaps_def (H : SimpleGraph V) (A : SimpleGraph Q) :
    minSwaps H A = ⨅ S : Solution H A, (S.numSwaps : ℕ∞) := by rfl

theorem minSteps_def (H : SimpleGraph V) (A : SimpleGraph Q) :
    minSteps H A = ⨅ S : Solution H A, (S.numSteps : ℕ∞) := by rfl

theorem minSwapsAt_def (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    minSwapsAt H A t = ⨅ (S : Solution H A) (_ : S.numSteps = t), (S.numSwaps : ℕ∞) := by rfl

theorem Solution.minSwaps_le (S : Solution H A) : minSwaps H A ≤ (S.numSwaps : ℕ∞) :=
  iInf_le _ S

theorem Solution.minSteps_le (S : Solution H A) : minSteps H A ≤ (S.numSteps : ℕ∞) :=
  iInf_le _ S

theorem Solution.minSwapsAt_le (S : Solution H A) {t : ℕ} (ht : S.numSteps = t) :
    minSwapsAt H A t ≤ (S.numSwaps : ℕ∞) :=
  iInf₂_le S ht

theorem FullSolution.minSwaps_le (F : FullSolution H A) : minSwaps H A ≤ (F.numSwaps : ℕ∞) := by
  simpa using F.toSolution.minSwaps_le

theorem minSwaps_le_minSwapsAt (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    minSwaps H A ≤ minSwapsAt H A t :=
  le_iInf₂ fun S _ ↦ S.minSwaps_le

theorem minSwaps_eq_iInf_minSwapsAt (H : SimpleGraph V) (A : SimpleGraph Q) :
    minSwaps H A = ⨅ t : ℕ, minSwapsAt H A t :=
  le_antisymm (le_iInf (minSwaps_le_minSwapsAt H A))
    (le_iInf fun S ↦ (iInf_le _ S.numSteps).trans (S.minSwapsAt_le rfl))

@[simp, grind =]
theorem minSwaps_eq_top_iff : minSwaps H A = ⊤ ↔ IsEmpty (Solution H A) :=
  ENat.iInf_natCast_eq_top

theorem minSwaps_ne_top_iff : minSwaps H A ≠ ⊤ ↔ Nonempty (Solution H A) :=
  ENat.iInf_natCast_ne_top

@[simp, grind =]
theorem minSteps_eq_top_iff : minSteps H A = ⊤ ↔ IsEmpty (Solution H A) :=
  ENat.iInf_natCast_eq_top

theorem minSteps_ne_top_iff : minSteps H A ≠ ⊤ ↔ Nonempty (Solution H A) :=
  ENat.iInf_natCast_ne_top

@[simp, grind =]
theorem minSwapsAt_eq_top_iff {t : ℕ} :
    minSwapsAt H A t = ⊤ ↔ ∀ S : Solution H A, S.numSteps ≠ t := by
  rw [minSwapsAt_def, iInf_eq_top]; simp

theorem minSwapsAt_ne_top_iff {t : ℕ} :
    minSwapsAt H A t ≠ ⊤ ↔ ∃ S : Solution H A, S.numSteps = t := by
  rw [ne_eq, minSwapsAt_eq_top_iff]; push Not; rfl

theorem minSwaps_eq_natCast_iff {k : ℕ} :
    minSwaps H A = (k : ℕ∞) ↔
      (∃ S : Solution H A, S.numSwaps = k) ∧ ∀ S : Solution H A, k ≤ S.numSwaps := by
  rw [minSwaps_def, ENat.iInf_eq_natCast_iff]; simp

theorem minSteps_eq_natCast_iff {k : ℕ} :
    minSteps H A = (k : ℕ∞) ↔
      (∃ S : Solution H A, S.numSteps = k) ∧ ∀ S : Solution H A, k ≤ S.numSteps := by
  rw [minSteps_def, ENat.iInf_eq_natCast_iff]; simp

theorem minSwapsAt_eq_natCast_iff {t k : ℕ} :
    minSwapsAt H A t = (k : ℕ∞) ↔
      (∃ S : Solution H A, S.numSteps = t ∧ S.numSwaps = k) ∧
        ∀ S : Solution H A, S.numSteps = t → k ≤ S.numSwaps := by
  have heq : minSwapsAt H A t =
      ⨅ S : {S : Solution H A // S.numSteps = t}, (S.1.numSwaps : ℕ∞) := by
    rw [minSwapsAt_def, iInf_subtype]
  rw [heq, ENat.iInf_eq_natCast_iff]; simp

theorem exists_solution_numSwaps_eq_minSwaps (h : Nonempty (Solution H A)) :
    ∃ S : Solution H A, (S.numSwaps : ℕ∞) = minSwaps H A := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (minSwaps_ne_top_iff.mpr h)
  obtain ⟨⟨S, hS⟩, _⟩ := minSwaps_eq_natCast_iff.mp hk.symm
  exact ⟨S, by rw [← hk, hS]⟩

theorem exists_solution_numSteps_eq_minSteps (h : Nonempty (Solution H A)) :
    ∃ S : Solution H A, (S.numSteps : ℕ∞) = minSteps H A := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (minSteps_ne_top_iff.mpr h)
  obtain ⟨⟨S, hS⟩, _⟩ := minSteps_eq_natCast_iff.mp hk.symm
  exact ⟨S, by rw [← hk, hS]⟩

theorem exists_solution_numSwaps_eq_minSwapsAt {t : ℕ} (h : ∃ S : Solution H A, S.numSteps = t) :
    ∃ S : Solution H A, S.numSteps = t ∧ (S.numSwaps : ℕ∞) = minSwapsAt H A t := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (minSwapsAt_ne_top_iff.mpr h)
  obtain ⟨⟨S, ht, hS⟩, _⟩ := minSwapsAt_eq_natCast_iff.mp hk.symm
  exact ⟨S, ht, by rw [← hk, hS]⟩

theorem minSteps_eq_sInf_of_nonempty (h : Nonempty (Solution H A)) :
    minSteps H A = ((sInf {t : ℕ | ∃ S : Solution H A, S.numSteps = t} : ℕ) : ℕ∞) := by
  obtain ⟨S₀, hS₀⟩ := exists_solution_numSteps_eq_minSteps h
  rw [← hS₀]
  congr 1
  apply le_antisymm
  · refine le_csInf ⟨S₀.numSteps, S₀, rfl⟩ ?_
    rintro t ⟨S, rfl⟩
    exact Nat.cast_le.mp (hS₀.symm ▸ S.minSteps_le)
  · exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨S₀, rfl⟩

end MetricAPI

/-! ### Step Padding, Empty-Step Removal, and Step-Increase Search -/

section StepIncrease

variable {V Q : Type*} {H : SimpleGraph V} {A : SimpleGraph Q}

/-- Pad a TMP solution with `d` trailing empty swap steps, preserving `numSwaps` and adding `d`
to `numSteps`. -/
def Solution.padSteps (S : Solution H A) (d : ℕ) : Solution H A where
  init := S.init
  matchings := S.matchings ++ List.replicate d ∅
  isMatching M hM := by
    rcases List.mem_append.mp hM with hM | hM
    · exact S.isMatching M hM
    · rw [(List.mem_replicate.mp hM).2]; exact isMatchingSet_empty H
  adj_cond p q hpq := by
    obtain ⟨t, ht, hadj⟩ := S.adj_cond hpq
    exact ⟨t, by rw [List.length_append]; exact Nat.le_add_right_of_le ht, by simpa using hadj⟩

@[simp, grind =]
theorem Solution.init_padSteps (S : Solution H A) (d : ℕ) : (S.padSteps d).init = S.init := by rfl

@[simp, grind =]
theorem Solution.matchings_padSteps (S : Solution H A) (d : ℕ) :
    (S.padSteps d).matchings = S.matchings ++ List.replicate d ∅ := by rfl

@[simp, grind =]
theorem Solution.numSteps_padSteps (S : Solution H A) (d : ℕ) :
    (S.padSteps d).numSteps = S.numSteps + d := by
  simp [Solution.padSteps, Solution.numSteps_def]

@[simp, grind =]
theorem Solution.numSwaps_padSteps (S : Solution H A) (d : ℕ) :
    (S.padSteps d).numSwaps = S.numSwaps := by
  simp [Solution.padSteps, Solution.numSwaps_def]

/-- Append one empty swap step to a TMP solution. -/
def Solution.appendEmpty (S : Solution H A) : Solution H A := S.padSteps 1

@[simp, grind =]
theorem Solution.init_appendEmpty (S : Solution H A) : S.appendEmpty.init = S.init := by rfl

@[simp, grind =]
theorem Solution.matchings_appendEmpty (S : Solution H A) :
    S.appendEmpty.matchings = S.matchings ++ [∅] := by rfl

@[simp, grind =]
theorem Solution.numSteps_appendEmpty (S : Solution H A) :
    S.appendEmpty.numSteps = S.numSteps + 1 := S.numSteps_padSteps 1

@[simp, grind =]
theorem Solution.numSwaps_appendEmpty (S : Solution H A) :
    S.appendEmpty.numSwaps = S.numSwaps := S.numSwaps_padSteps 1

private def cardPosPred (V : Type*) : Finset (Sym2 V) → Bool := fun M ↦ decide (0 < M.card)

private theorem exists_step_dropEmpty (f₁ : Q ≃ V) (S : List (Finset (Sym2 V)))
    {t : ℕ} (ht : t ≤ S.length) :
    ∃ t' ≤ (S.filter (cardPosPred V)).length,
      stepBijection f₁ (S.filter (cardPosPred V)) t' = stepBijection f₁ S t := by
  induction S generalizing f₁ t with
  | nil =>
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0; exact ⟨0, le_rfl, rfl⟩
  | cons M S' ih =>
    by_cases hM : 0 < M.card
    · have hp : cardPosPred V M = true := decide_eq_true hM
      rw [List.filter_cons_of_pos hp]
      cases t with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ t₁ =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
        obtain ⟨t', ht', heq⟩ := ih (f₁.trans (matchingPerm M)) ht
        exact ⟨t' + 1, Nat.succ_le_succ ht', heq⟩
    · have hM0 : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hM)
      subst hM0
      have hp : ¬ cardPosPred V ∅ = true := by simp [cardPosPred]
      rw [List.filter_cons_of_neg hp]
      cases t with
      | zero =>
        obtain ⟨t', ht', heq⟩ := ih f₁ (Nat.zero_le S'.length)
        exact ⟨t', ht', by simpa using heq⟩
      | succ t₁ =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
        obtain ⟨t', ht', heq⟩ := ih f₁ ht
        exact ⟨t', ht', by simpa [equiv_trans_one] using heq⟩

/-- Remove all empty matchings from a TMP solution, preserving `numSwaps` and ensuring every
remaining step performs at least one swap (`numSteps ≤ numSwaps`). -/
def Solution.dropEmpty (S : Solution H A) : Solution H A where
  init := S.init
  matchings := S.matchings.filter (cardPosPred V)
  isMatching M hM := S.isMatching M (List.mem_of_mem_filter hM)
  adj_cond p q hpq := by
    obtain ⟨t, ht, hadj⟩ := S.adj_cond hpq
    obtain ⟨t', ht', heq⟩ := exists_step_dropEmpty S.init S.matchings ht
    exact ⟨t', ht', heq.symm ▸ hadj⟩

@[simp, grind =]
theorem Solution.init_dropEmpty (S : Solution H A) : S.dropEmpty.init = S.init := by rfl

private theorem sum_card_filter_pos (L : List (Finset (Sym2 V))) :
    ((L.filter (cardPosPred V)).map Finset.card).sum = (L.map Finset.card).sum := by
  induction L with
  | nil => rfl
  | cons M L' ih =>
    by_cases hM : 0 < M.card
    · have hp : cardPosPred V M = true := decide_eq_true hM
      rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih]
    · have hp : ¬ cardPosPred V M = true := by simp [cardPosPred, hM]
      rw [List.filter_cons_of_neg hp, List.map_cons, List.sum_cons,
        Nat.eq_zero_of_not_pos hM, zero_add, ih]

private theorem length_le_sum_card_of_forall_pos {L : List (Finset (Sym2 V))}
    (hpos : ∀ M ∈ L, 1 ≤ M.card) : L.length ≤ (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons M L' ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hpos M List.mem_cons_self
    have h2 := ih fun M' hM' ↦ hpos M' (List.mem_cons_of_mem M hM')
    omega

@[simp, grind =]
theorem Solution.numSwaps_dropEmpty (S : Solution H A) :
    S.dropEmpty.numSwaps = S.numSwaps := by
  rw [Solution.dropEmpty, Solution.numSwaps_mk, S.numSwaps_def]
  exact sum_card_filter_pos S.matchings

theorem Solution.numSteps_dropEmpty_le_numSteps (S : Solution H A) :
    S.dropEmpty.numSteps ≤ S.numSteps :=
  List.length_filter_le _ _

theorem Solution.numSteps_dropEmpty_le_numSwaps (S : Solution H A) :
    S.dropEmpty.numSteps ≤ S.dropEmpty.numSwaps := by
  rw [Solution.dropEmpty, Solution.numSteps_mk, Solution.numSwaps_mk]
  refine length_le_sum_card_of_forall_pos fun M hM ↦ ?_
  have hp : cardPosPred V M = true := (List.mem_filter.mp hM).2
  exact of_decide_eq_true hp

/-- Increasing the allowed step count cannot increase the minimum number of swaps:
`MS(H, A, t + 1) ≤ MS(H, A, t)`. -/
theorem minSwapsAt_succ_le (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    minSwapsAt H A (t + 1) ≤ minSwapsAt H A t := by
  refine le_iInf₂ fun S ht ↦ ?_
  rw [← S.numSwaps_appendEmpty]
  exact S.appendEmpty.minSwapsAt_le (by rw [S.numSteps_appendEmpty, ht])

theorem minSwapsAt_anti (H : SimpleGraph V) (A : SimpleGraph Q) : Antitone (minSwapsAt H A) :=
  antitone_nat_of_succ_le (minSwapsAt_succ_le H A)

theorem minSwapsAt_ne_top_iff_minSteps_le {t : ℕ} :
    minSwapsAt H A t ≠ ⊤ ↔ minSteps H A ≤ (t : ℕ∞) := by
  rw [minSwapsAt_ne_top_iff]
  constructor
  · rintro ⟨S, rfl⟩; exact S.minSteps_le
  · intro hle
    have hne_top : minSteps H A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top t) hle
    obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps (minSteps_ne_top_iff.mp hne_top)
    have hSt : S.numSteps ≤ t := Nat.cast_le.mp (hS ▸ hle)
    exact ⟨S.padSteps (t - S.numSteps), by rw [S.numSteps_padSteps]; omega⟩

theorem minSwapsAt_eq_top_of_lt_minSteps {t : ℕ} (ht : (t : ℕ∞) < minSteps H A) :
    minSwapsAt H A t = ⊤ := by
  by_contra hne
  exact not_le_of_gt ht (minSwapsAt_ne_top_iff_minSteps_le.mp hne)

/-- Strict decrease of `MS(H, A, t) - t` for `t ≥ MT(H, A)`: if `minSwapsAt H A t = s` and
`minSwapsAt H A (t + 1) = s'`, then `s' - (t + 1) < s - t`. -/
theorem minSwapsAt_sub_lt_of_minSteps_le {t s s' : ℕ}
    (hs : minSwapsAt H A t = (s : ℕ∞)) (hs' : minSwapsAt H A (t + 1) = (s' : ℕ∞)) :
    (s' : ℤ) - (t + 1 : ℤ) < (s : ℤ) - (t : ℤ) := by
  have hle : s' ≤ s := Nat.cast_le.mp (hs ▸ hs' ▸ minSwapsAt_succ_le H A t)
  omega

/-- Strict antitonicity of `t ↦ MS(H, A, t) - t` on `{t : ℕ | MT(H, A) ≤ t}`. -/
theorem strictAntiOn_minSwapsAt_sub (H : SimpleGraph V) (A : SimpleGraph Q) :
    StrictAntiOn (fun t : ℕ ↦ ((minSwapsAt H A t).toNat : ℤ) - (t : ℤ))
      {t : ℕ | minSteps H A ≤ (t : ℕ∞)} := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  obtain ⟨s₁, hs₁⟩ := ENat.ne_top_iff_exists.mp (minSwapsAt_ne_top_iff_minSteps_le.mpr ht₁)
  obtain ⟨s₂, hs₂⟩ := ENat.ne_top_iff_exists.mp (minSwapsAt_ne_top_iff_minSteps_le.mpr ht₂)
  have hle : s₂ ≤ s₁ := Nat.cast_le.mp (hs₁ ▸ hs₂ ▸ minSwapsAt_anti H A (Nat.le_of_lt hlt))
  rw [← hs₁, ← hs₂, ENat.toNat_natCast, ENat.toNat_natCast]
  omega

/-- For any step budget `t` at least the optimal swap count `s = MS(H, A)`, padding a
swap-optimal empty-free solution achieves `MS(H, A, t) = MS(H, A)`. -/
theorem minSwapsAt_eq_minSwaps_of_ge {t s : ℕ} (hs : minSwaps H A = (s : ℕ∞)) (ht : s ≤ t) :
    minSwapsAt H A t = minSwaps H A := by
  apply le_antisymm _ (minSwaps_le_minSwapsAt H A t)
  obtain ⟨⟨S, hS⟩, _⟩ := minSwaps_eq_natCast_iff.mp hs
  let S' := S.dropEmpty
  have hS'_swaps : S'.numSwaps = s := by rw [Solution.numSwaps_dropEmpty, hS]
  have hS'_steps : S'.numSteps ≤ t :=
    (S.numSteps_dropEmpty_le_numSwaps.trans (le_of_eq hS'_swaps)).trans ht
  let S'' := S'.padSteps (t - S'.numSteps)
  calc minSwapsAt H A t
      ≤ (S''.numSwaps : ℕ∞) := S''.minSwapsAt_le (by rw [Solution.numSteps_padSteps]; omega)
    _ = minSwaps H A := by rw [Solution.numSwaps_padSteps, hS'_swaps, hs]

/-- Termination criterion for the step-increase search: `MS(H, A, t) = t` holds if and only if
`MS(H, A) = t`. -/
theorem minSwapsAt_eq_coe_iff (H : SimpleGraph V) (A : SimpleGraph Q) (t : ℕ) :
    minSwapsAt H A t = (t : ℕ∞) ↔ minSwaps H A = (t : ℕ∞) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ by rw [minSwapsAt_eq_minSwaps_of_ge ht le_rfl, ht]⟩
  have ht_mem : t ∈ {u : ℕ | minSteps H A ≤ (u : ℕ∞)} :=
    minSwapsAt_ne_top_iff_minSteps_le.mp (ht ▸ ENat.natCast_ne_top t)
  have hne : Nonempty (Solution H A) :=
    minSteps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top t) ht_mem)
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (minSwaps_ne_top_iff.mpr hne)
  have hss : minSwapsAt H A s = (s : ℕ∞) := by
    rw [minSwapsAt_eq_minSwaps_of_ge hs.symm le_rfl, ← hs]
  have hs_mem : s ∈ {u : ℕ | minSteps H A ≤ (u : ℕ∞)} :=
    minSwapsAt_ne_top_iff_minSteps_le.mp (hss ▸ ENat.natCast_ne_top s)
  have hts : t = s := (strictAntiOn_minSwapsAt_sub H A).injOn ht_mem hs_mem (by simp [ht, hss])
  rw [hts, ← hs]

/-- Whenever a solution exists, there is a step count `t` satisfying `MS(H, A, t) = t`. -/
theorem exists_minSwapsAt_eq_coe (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) : ∃ t : ℕ, minSwapsAt H A t = (t : ℕ∞) := by
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (minSwaps_ne_top_iff.mpr h)
  exact ⟨t, (minSwapsAt_eq_coe_iff H A t).mpr ht.symm⟩

/-- Iterative step-increase search scanning `t = 0, 1, ...` and returning the first `t`
satisfying `MS(H, A, t) = t`. -/
noncomputable def stepIncreaseSearch (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_minSwapsAt_eq_coe H A h)

theorem stepIncreaseSearch_def (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    stepIncreaseSearch H A h =
      @Nat.find _ (Classical.decPred _) (exists_minSwapsAt_eq_coe H A h) := by rfl

theorem stepIncreaseSearch_spec (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    minSwapsAt H A (stepIncreaseSearch H A h) = (stepIncreaseSearch H A h : ℕ∞) := by
  rw [stepIncreaseSearch_def]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_minSwapsAt_eq_coe H A h)

@[simp, grind =]
theorem stepIncreaseSearch_coe_eq_minSwaps (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) :
    (stepIncreaseSearch H A h : ℕ∞) = minSwaps H A :=
  ((minSwapsAt_eq_coe_iff H A (stepIncreaseSearch H A h)).mp
    (stepIncreaseSearch_spec H A h)).symm

theorem lt_stepIncreaseSearch_iff (H : SimpleGraph V) (A : SimpleGraph Q)
    (h : Nonempty (Solution H A)) {t : ℕ} :
    t < stepIncreaseSearch H A h ↔ (t : ℕ∞) < minSwapsAt H A t := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hgt : (t : ℕ∞) < minSwaps H A := by
      rw [← stepIncreaseSearch_coe_eq_minSwaps H A h, Nat.cast_lt]; exact hlt
    exact hgt.trans_le (minSwaps_le_minSwapsAt H A t)
  · by_contra hge
    have hle : stepIncreaseSearch H A h ≤ t := Nat.not_lt.mp hge
    have hanti := minSwapsAt_anti H A hle
    rw [stepIncreaseSearch_spec H A h] at hanti
    exact not_lt_of_ge (hanti.trans (Nat.cast_le.mpr hle)) hlt

end StepIncrease

/-! ### Swap-vs-Step Bounds, Isomorphism Invariance, Subgraph Hierarchy, and Zero-Cost Lemma -/

section BoundsAndHierarchy

variable {V V' Q Q' : Type*}

/-- For every TMP instance `(H, A)`, the minimum number of steps does not exceed the minimum
number of swaps: `MT(H, A) ≤ MS(H, A)`. -/
theorem minSteps_le_minSwaps (H : SimpleGraph V) (A : SimpleGraph Q) :
    minSteps H A ≤ minSwaps H A := by
  refine le_iInf fun S ↦ ?_
  calc minSteps H A ≤ (S.dropEmpty.numSteps : ℕ∞) := S.dropEmpty.minSteps_le
    _ ≤ (S.dropEmpty.numSwaps : ℕ∞) := Nat.cast_le.mpr S.numSteps_dropEmpty_le_numSwaps
    _ = (S.numSwaps : ℕ∞) := by rw [S.numSwaps_dropEmpty]

private theorem sum_card_le_mul_length {α : Type*} {c : ℕ} {L : List (Finset α)}
    (hb : ∀ M ∈ L, M.card ≤ c) : (L.map Finset.card).sum ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons M L' ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have h1 := hb M List.mem_cons_self
    have h2 := ih fun M' hM' ↦ hb M' (List.mem_cons_of_mem M hM')
    omega

/-- Every TMP solution on a finite hardware graph `H` satisfies
`S.numSwaps ≤ (|V| / 2) * S.numSteps`. -/
theorem Solution.numSwaps_le_half_card_mul_numSteps [Fintype V]
    {H : SimpleGraph V} {A : SimpleGraph Q} (S : Solution H A) :
    S.numSwaps ≤ (Fintype.card V / 2) * S.numSteps := by
  rw [S.numSwaps_def, S.numSteps_def]
  exact sum_card_le_mul_length fun M hM ↦ (S.isMatching M hM).card_le_half

/-- Whenever `(H, A)` admits at least one solution on a finite hardware graph `H`,
`MS(H, A) ≤ ⌊|V| / 2⌋ * MT(H, A)`. -/
theorem minSwaps_le_half_card_mul_minSteps_of_nonempty [Fintype V]
    (H : SimpleGraph V) (A : SimpleGraph Q) (h : Nonempty (Solution H A)) :
    minSwaps H A ≤ ((Fintype.card V / 2 : ℕ) : ℕ∞) * minSteps H A := by
  obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps h
  rw [← hS, ← Nat.cast_mul]
  exact S.minSwaps_le.trans (Nat.cast_le.mpr S.numSwaps_le_half_card_mul_numSteps)

/-- For every finite TMP instance `(H, A)` with `|Q| = |V|`,
`MS(H, A) ≤ ⌊|V| / 2⌋ * MT(H, A)`. -/
theorem minSwaps_le_half_card_mul_minSteps [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hcard : Fintype.card Q = Fintype.card V) :
    minSwaps H A ≤ ((Fintype.card V / 2 : ℕ) : ℕ∞) * minSteps H A := by
  by_cases hne : Nonempty (Solution H A)
  · exact minSwaps_le_half_card_mul_minSteps_of_nonempty H A hne
  · by_cases hv : Fintype.card V ≤ 1
    · have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hv)
      let S₀ : Solution H A :=
        { init := Fintype.equivOfCardEq hcard, matchings := [], isMatching := by simp,
          adj_cond := fun p q hpq ↦ False.elim (A.ne_of_adj hpq (Subsingleton.elim p q)) }
      exact absurd ⟨S₀⟩ hne
    · have hdiv_ne : ((Fintype.card V / 2 : ℕ) : ℕ∞) ≠ 0 := by
        exact_mod_cast (by omega : Fintype.card V / 2 ≠ 0)
      have hempty : IsEmpty (Solution H A) := not_nonempty_iff.mp hne
      rw [minSwaps_eq_top_iff.mpr hempty, minSteps_eq_top_iff.mpr hempty, ENat.mul_top hdiv_ne]

/-- Transport a TMP solution along graph isomorphisms `σH : H ≃g H'` and `σA : A ≃g A'`. -/
def Solution.mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) : Solution H' A' where
  init := σA.toEquiv.symm.trans (S.init.trans σH.toEquiv)
  matchings := S.matchings.map (Finset.map σH.toEquiv.toEmbedding.sym2Map)
  isMatching M' hM' := by
    rcases List.mem_map.mp hM' with ⟨M, hM, rfl⟩
    exact (S.isMatching M hM).map_iso σH
  adj_cond p' q' hpq' := by
    obtain ⟨t, ht, hadj⟩ := S.adj_cond (σA.symm.map_rel_iff.mpr hpq')
    exact ⟨t, by simpa using ht, by rw [stepBijection_map_equiv]; exact σH.map_rel_iff.mpr hadj⟩

theorem Solution.init_mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) :
    (S.mapIso σH σA).init = σA.toEquiv.symm.trans (S.init.trans σH.toEquiv) := by rfl

theorem Solution.matchings_mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) :
    (S.mapIso σH σA).matchings = S.matchings.map (Finset.map σH.toEquiv.toEmbedding.sym2Map) := by
  rfl

@[simp, grind =]
theorem Solution.numSteps_mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) : (S.mapIso σH σA).numSteps = S.numSteps := by
  simp [Solution.mapIso, Solution.numSteps_def]

@[simp, grind =]
theorem Solution.numSwaps_mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) : (S.mapIso σH σA).numSwaps = S.numSwaps := by
  simp [Solution.mapIso, Solution.numSwaps_def, List.map_map, Function.comp_def]

@[simp, grind =]
theorem Solution.stepBijection_mapIso {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A')
    (S : Solution H A) (t : ℕ) :
    stepBijection (S.mapIso σH σA).init (S.mapIso σH σA).matchings t =
      σA.toEquiv.symm.trans ((stepBijection S.init S.matchings t).trans σH.toEquiv) :=
  stepBijection_map_equiv σA.toEquiv σH.toEquiv S.init S.matchings t

/-- Isomorphic TMP instances have the same minimum swap count `MS(H, A) = MS(H', A')`. -/
theorem minSwaps_congr {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A') :
    minSwaps H A = minSwaps H' A' :=
  le_antisymm
    (le_iInf fun S' ↦ by simpa using (S'.mapIso σH.symm σA.symm).minSwaps_le)
    (le_iInf fun S ↦ by simpa using (S.mapIso σH σA).minSwaps_le)

/-- Isomorphic TMP instances have the same minimum step count `MT(H, A) = MT(H', A')`. -/
theorem minSteps_congr {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A') :
    minSteps H A = minSteps H' A' :=
  le_antisymm
    (le_iInf fun S' ↦ by simpa using (S'.mapIso σH.symm σA.symm).minSteps_le)
    (le_iInf fun S ↦ by simpa using (S.mapIso σH σA).minSteps_le)

/-- Isomorphic TMP instances have the same step-bounded swap count
`MS(H, A, t) = MS(H', A', t)`. -/
theorem minSwapsAt_congr {H : SimpleGraph V} {H' : SimpleGraph V'}
    {A : SimpleGraph Q} {A' : SimpleGraph Q'} (σH : H ≃g H') (σA : A ≃g A') (t : ℕ) :
    minSwapsAt H A t = minSwapsAt H' A' t :=
  le_antisymm
    (le_iInf₂ fun S' ht ↦ by
      simpa using (S'.mapIso σH.symm σA.symm).minSwapsAt_le (by simpa using ht))
    (le_iInf₂ fun S ht ↦ by
      simpa using (S.mapIso σH σA).minSwapsAt_le (by simpa using ht))

/-- Spanning-subgraph monotonicity on fixed vertex sets: adding edges to `H` (`H ≤ H'`) and
deleting edges from `A` (`A' ≤ A`) preserves every TMP solution. -/
def Solution.mono {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (S : Solution H A) : Solution H' A' where
  init := S.init
  matchings := S.matchings
  isMatching M hM := (S.isMatching M hM).mono_graph hH
  adj_cond _ _ hpq := let ⟨t, ht, hadj⟩ := S.adj_cond (hA hpq); ⟨t, ht, hH hadj⟩

@[simp, grind =]
theorem Solution.init_mono {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (S : Solution H A) :
    (S.mono hH hA).init = S.init := by rfl

@[simp, grind =]
theorem Solution.matchings_mono {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (S : Solution H A) :
    (S.mono hH hA).matchings = S.matchings := by rfl

@[simp, grind =]
theorem Solution.numSteps_mono {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (S : Solution H A) :
    (S.mono hH hA).numSteps = S.numSteps := by rfl

@[simp, grind =]
theorem Solution.numSwaps_mono {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (S : Solution H A) :
    (S.mono hH hA).numSwaps = S.numSwaps := by rfl

theorem minSteps_mono_of_le {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) : minSteps H' A' ≤ minSteps H A :=
  le_iInf fun S ↦ (S.mono hH hA).minSteps_le

theorem minSwapsAt_mono_of_le {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) (t : ℕ) : minSwapsAt H' A' t ≤ minSwapsAt H A t :=
  le_iInf₂ fun S ht ↦ (S.mono hH hA).minSwapsAt_le ht

theorem minSwaps_mono_of_le {H H' : SimpleGraph V} {A' A : SimpleGraph Q}
    (hH : H ≤ H') (hA : A' ≤ A) : minSwaps H' A' ≤ minSwaps H A :=
  le_iInf fun S ↦ (S.mono hH hA).minSwaps_le

private theorem exists_equiv_le_comap_of_isContained {W U : Type*} [Fintype W] [Fintype U]
    {G : SimpleGraph W} {G' : SimpleGraph U} (hcard : Fintype.card W = Fintype.card U)
    (hsub : G ⊑ G') : ∃ e : W ≃ U, G ≤ G'.comap e := by
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp hsub
  exact ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩), hf⟩

/-- Spanning-subgraph hierarchy for `minSteps`: on finite instances with matching vertex/token
cardinalities, if `A' ⊑ A` and `H ⊑ H'`, then `MT(H', A') ≤ MT(H, A)`. -/
theorem minSteps_le_of_isContained [Fintype V] [Fintype V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} {H' : SimpleGraph V'} {A : SimpleGraph Q} {A' : SimpleGraph Q'}
    (hV : Fintype.card V = Fintype.card V') (hQ : Fintype.card Q' = Fintype.card Q)
    (hH : H ⊑ H') (hA : A' ⊑ A) : minSteps H' A' ≤ minSteps H A := by
  obtain ⟨eH, heH⟩ := exists_equiv_le_comap_of_isContained hV hH
  obtain ⟨eA, heA⟩ := exists_equiv_le_comap_of_isContained hQ hA
  rw [← minSteps_congr (SimpleGraph.Iso.comap eH H') SimpleGraph.Iso.refl,
    ← minSteps_congr SimpleGraph.Iso.refl (SimpleGraph.Iso.comap eA A)]
  exact minSteps_mono_of_le heH heA

/-- Spanning-subgraph hierarchy for `minSwapsAt`: on finite instances with matching vertex/token
cardinalities, if `A' ⊑ A` and `H ⊑ H'`, then `MS(H', A', t) ≤ MS(H, A, t)`. -/
theorem minSwapsAt_le_of_isContained [Fintype V] [Fintype V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} {H' : SimpleGraph V'} {A : SimpleGraph Q} {A' : SimpleGraph Q'}
    (hV : Fintype.card V = Fintype.card V') (hQ : Fintype.card Q' = Fintype.card Q)
    (hH : H ⊑ H') (hA : A' ⊑ A) (t : ℕ) : minSwapsAt H' A' t ≤ minSwapsAt H A t := by
  obtain ⟨eH, heH⟩ := exists_equiv_le_comap_of_isContained hV hH
  obtain ⟨eA, heA⟩ := exists_equiv_le_comap_of_isContained hQ hA
  rw [← minSwapsAt_congr (SimpleGraph.Iso.comap eH H') SimpleGraph.Iso.refl t,
    ← minSwapsAt_congr SimpleGraph.Iso.refl (SimpleGraph.Iso.comap eA A) t]
  exact minSwapsAt_mono_of_le heH heA t

/-- Spanning-subgraph hierarchy for `minSwaps`: on finite instances with matching vertex/token
cardinalities, if `A' ⊑ A` and `H ⊑ H'`, then `MS(H', A') ≤ MS(H, A)`. -/
theorem minSwaps_le_of_isContained [Fintype V] [Fintype V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} {H' : SimpleGraph V'} {A : SimpleGraph Q} {A' : SimpleGraph Q'}
    (hV : Fintype.card V = Fintype.card V') (hQ : Fintype.card Q' = Fintype.card Q)
    (hH : H ⊑ H') (hA : A' ⊑ A) : minSwaps H' A' ≤ minSwaps H A := by
  rw [minSwaps_eq_iInf_minSwapsAt H' A', minSwaps_eq_iInf_minSwapsAt H A]
  exact iInf_mono (minSwapsAt_le_of_isContained hV hQ hH hA)

/-- Combined spanning-subgraph hierarchy theorem on `n`-node TMP instances: if `A' ⊑ A` and
`H ⊑ H'`, then `MT(H', A') ≤ MT(H, A)`, `∀ t, MS(H', A', t) ≤ MS(H, A, t)`, and
`MS(H', A') ≤ MS(H, A)`. -/
theorem subgraph_hierarchy [Fintype V] [Fintype V'] [Fintype Q] [Fintype Q']
    {H : SimpleGraph V} {H' : SimpleGraph V'} {A : SimpleGraph Q} {A' : SimpleGraph Q'}
    (hV : Fintype.card V = Fintype.card V') (hQ : Fintype.card Q' = Fintype.card Q)
    (hH : H ⊑ H') (hA : A' ⊑ A) :
    minSteps H' A' ≤ minSteps H A ∧
      (∀ t : ℕ, minSwapsAt H' A' t ≤ minSwapsAt H A t) ∧
      minSwaps H' A' ≤ minSwaps H A :=
  ⟨minSteps_le_of_isContained hV hQ hH hA,
    minSwapsAt_le_of_isContained hV hQ hH hA,
    minSwaps_le_of_isContained hV hQ hH hA⟩

/-- Unconditional equivalence `MS(H, A) = 0 ↔ MT(H, A) = 0`. -/
theorem minSwaps_eq_zero_iff_minSteps_eq_zero (H : SimpleGraph V) (A : SimpleGraph Q) :
    minSwaps H A = 0 ↔ minSteps H A = 0 := by
  refine ⟨fun h0 ↦ nonpos_iff_eq_zero.mp (h0 ▸ minSteps_le_minSwaps H A), fun h0 ↦ ?_⟩
  obtain ⟨S, hS⟩ := ENat.iInf_eq_zero.mp h0
  have hlen : S.matchings = [] := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hS)
  have hswaps : S.numSwaps = 0 := by rw [S.numSwaps_def, hlen]; rfl
  exact nonpos_iff_eq_zero.mp (by simpa [hswaps] using S.minSwaps_le)

theorem isContained_of_minSteps_eq_zero {H : SimpleGraph V} {A : SimpleGraph Q}
    (h0 : minSteps H A = 0) : A ⊑ H := by
  obtain ⟨S, hS⟩ := ENat.iInf_eq_zero.mp h0
  have hlen : S.matchings = [] := List.eq_nil_of_length_eq_zero (Nat.cast_eq_zero.mp hS)
  refine SimpleGraph.isContained_iff_exists_le_comap.mpr ⟨S.init.toEmbedding, fun p q hpq ↦ ?_⟩
  obtain ⟨t, ht, hadj⟩ := S.adj_cond hpq
  have ht0 : t = 0 := by rw [hlen, List.length_nil] at ht; exact Nat.le_zero.mp ht
  subst ht0
  rw [stepBijection_zero] at hadj
  exact SimpleGraph.comap_adj.mpr hadj

/-- On finite TMP instances with `|Q| = |V|`, `MT(H, A) = 0` holds if and only if `A` is
isomorphic to a subgraph of `H` (`A ⊑ H`). -/
theorem minSteps_eq_zero_iff_isContained [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hcard : Fintype.card Q = Fintype.card V) :
    minSteps H A = 0 ↔ A ⊑ H := by
  refine ⟨isContained_of_minSteps_eq_zero, fun hsub ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_le_comap_of_isContained hcard hsub
  let S : Solution H A :=
    { init := e, matchings := [], isMatching := by simp,
      adj_cond := fun p q hpq ↦ ⟨0, le_rfl, SimpleGraph.comap_adj.mp (he hpq)⟩ }
  exact nonpos_iff_eq_zero.mp (by simpa [S] using S.minSteps_le)

theorem minSwaps_eq_zero_iff_isContained [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hcard : Fintype.card Q = Fintype.card V) :
    minSwaps H A = 0 ↔ A ⊑ H :=
  (minSwaps_eq_zero_iff_minSteps_eq_zero H A).trans (minSteps_eq_zero_iff_isContained H A hcard)

/-- Zero-cost subgraph isomorphism characterization: on finite TMP instances with `|Q| = |V|`,
`MS(H, A) = 0 ↔ MT(H, A) = 0` and `MT(H, A) = 0 ↔ A ⊑ H`. -/
theorem subgraph_isomorphism_iff [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (A : SimpleGraph Q) (hcard : Fintype.card Q = Fintype.card V) :
    (minSwaps H A = 0 ↔ minSteps H A = 0) ∧ (minSteps H A = 0 ↔ A ⊑ H) :=
  ⟨minSwaps_eq_zero_iff_minSteps_eq_zero H A, minSteps_eq_zero_iff_isContained H A hcard⟩

end BoundsAndHierarchy

end Papers.arxiv_2507_12199
