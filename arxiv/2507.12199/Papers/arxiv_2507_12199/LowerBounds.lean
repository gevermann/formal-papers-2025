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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2507_12199.Defs
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_12199.UpperBounds

/-!
# Token Meeting Problem: Swap and Step Lower Bounds and the Tree Step Conjecture

This module formalizes swap and step lower bounds for the Token Meeting Problem (TMP), tight
quadratic-swap / linear-step instance families, degree-sequence step-gain bounds, linear step
lower bounds for trees against complete graphs (with the `n = 2` boundary counterexample), and
the open tree-step `Θ(n)` conjecture from `arXiv:2507.12199v1`.

## Main declarations

- `Papers.arxiv_2507_12199.edgeSwapGain` and `deltaPrime`: single-swap newly-adjacent pair bound
  and hardware swap-gain parameter `Δ'(H)`.
- `Papers.arxiv_2507_12199.newlySatConnections`: algorithm connections newly satisfied between
  two token-to-node bijections.
- `Papers.arxiv_2507_12199.card_edgeFinset_le_add_deltaPrime_mul_numSwaps` and
  `div_deltaPrime_le_minSwaps`: general swap lower bounds in terms of `Δ'(H)`.
- `Papers.arxiv_2507_12199.maxDegree_lower_bound_minSwaps` and
  `maxDegree_lower_bound_minSteps`: swap and step lower bounds for `(H, K_n)` in terms of
  `H.maxDegree`.
- `Papers.arxiv_2507_12199.exists_connected_family_quad_swaps_linear_steps`: existence of
  connected hardware families with `Ω(n ^ 2)` (hence `Θ(n ^ 2)`) swaps and `Ω(n)` steps.
- `Papers.arxiv_2507_12199.sortedDegrees` and `stepGainBound`: non-increasing degree sequence
  and parallel matching step-gain parameter `D(H)`.
- `Papers.arxiv_2507_12199.card_edgeFinset_le_add_stepGainBound_mul_numSteps` and
  `div_stepGainBound_le_minSteps`: general step lower bounds in terms of `D(H)`.
- `Papers.arxiv_2507_12199.half_card_sub_one_le_minSteps_tree` and
  `pathGraph_two_tree_step_bound_counterexample`: sharp `(n - 1) / 2` step lower bound for trees
  of order `n ≠ 2` and the `P_2` counterexample at `n = 2`.
- `Papers.arxiv_2507_12199.treeStepsThetaConjecture`: open conjecture that `MT(H_n, K_n) ∈ Θ(n)`
  for every family of trees, together with equivalent formulations and unconditional verification
  on star trees.

## Source correspondence

- `def:bound_swaps` and inline degree chain (`content.tex` lines 450–461): `edgeSwapGain`,
  `deltaPrime`, `deltaPrime_le_sup_degree_add_sub_two`, `deltaPrime_le_two_mul_maxDegree_sub_two`.
- `lem:lower_swap_bound` (`content.tex` lines 463–476): `card_newlySatConnections_edgeSwap_le`,
  `card_newlySatConnections_matchingPerm_le`, `card_edgeFinset_le_add_deltaPrime_mul_numSwaps`,
  `card_edgeFinset_le_add_deltaPrime_mul_minSwaps`, `div_deltaPrime_le_numSwaps`,
  `div_deltaPrime_le_minSwaps`.
- `lem:lower_bounds_by_max_degree` (`content.tex` lines 479–489):
  `two_le_maxDegree_of_connected`, `maxDegree_lower_bound_minSwaps`,
  `maxDegree_lower_bound_minSteps`, `family_lower_bounds_by_maxDegree`.
- `result:existence_of_quad_swap_instances` (`content.tex` lines 492–497):
  `bounded_maxDegree_family_swaps_steps`, `pathGraph_swaps_isTheta_sq`,
  `exists_connected_family_quad_swaps_linear_steps`.
- `lem:lower_step_bound` (`content.tex` lines 502–534): `sortedDegrees`, `stepGainBound`,
  `card_newlySatConnections_le_stepGainBound`,
  `card_edgeFinset_le_add_stepGainBound_mul_numSteps`, `div_stepGainBound_le_minSteps`.
- `cor:lower_step_bound_trees` (`content.tex` lines 537–554):
  `half_card_sub_one_le_minSteps_tree`, `pathGraph_two_tree_step_bound_counterexample`,
  `linear_isBigO_minSteps_tree_family`.
- `conjecture:tree_steps` (`content.tex` lines 563–565): `treeStepsThetaConjecture`,
  `treeStepsThetaConjecture_iff_isBigO`, `treeStepsThetaConjecture_iff_forall_type`,
  `minSteps_starGraph_isTheta_linear`, `treeStepsThetaConjecture_apply_family`.

## Formalization Notes

- `cor:lower_step_bound_trees` (`content.tex` lines 537–554, `arXiv:2507.12199v1`) states
  `MT(H, K_n) ≥ (n - 1) / 2` for every tree `H` on `n` nodes without excluding `n = 2`. In the
  proof (`content.tex` lines 550–552), dividing by `|E| - 1 = n - 2` and canceling `n - 2` is
  invalid at `n = 2`, where `H = P_2 ≅ K_2` satisfies `MT(P_2, K_2) = 0 < 1 / 2 = (2 - 1) / 2`.
  We formalize this genuine-carrier counterexample in
  `pathGraph_two_tree_step_bound_counterexample` and prove the sharp repaired bound
  `half_card_sub_one_le_minSteps_tree` for all finite trees with `Fintype.card V ≠ 2` (which
  implies the unconditional `Ω(n)` asymptotic lower bound `linear_isBigO_minSteps_tree_family` for
  all tree families).
-/

public section

namespace Papers.arxiv_2507_12199

open Asymptotics Filter Function SimpleGraph

/-! ### Single-Swap Gain Parameter `Δ'(H)` -/

section SwapGainParameter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Upper bound `|N(i) ∪ N(j)| - |N(i) ∩ N(j)| - 2` on the number of connections that can newly
become adjacent when executing a swap across `{i, j}` in hardware graph `H`. -/
def edgeSwapGain (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) : ℕ :=
  (H.neighborFinset i ∪ H.neighborFinset j).card -
    (H.neighborFinset i ∩ H.neighborFinset j).card - 2

theorem edgeSwapGain_def (H : SimpleGraph V) [DecidableRel H.Adj] :
    edgeSwapGain H = fun i j ↦
      (H.neighborFinset i ∪ H.neighborFinset j).card -
        (H.neighborFinset i ∩ H.neighborFinset j).card - 2 := by rfl

@[simp, grind =]
theorem edgeSwapGain_apply (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) :
    edgeSwapGain H i j =
      (H.neighborFinset i ∪ H.neighborFinset j).card -
        (H.neighborFinset i ∩ H.neighborFinset j).card - 2 := by rfl

theorem edgeSwapGain_comm (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) :
    edgeSwapGain H i j = edgeSwapGain H j i := by
  simp only [edgeSwapGain_apply, Finset.union_comm, Finset.inter_comm]

/-- For every edge `H.Adj i j`, `{i, j}` lies in `(N(i) ∪ N(j)) \ (N(i) ∩ N(j))`, so there is no
`ℕ`-subtraction truncation in `edgeSwapGain H i j`. -/
theorem edgeSwapGain_add_two_mul_inter_add_two {H : SimpleGraph V} [DecidableRel H.Adj]
    {i j : V} (hij : H.Adj i j) :
    edgeSwapGain H i j + 2 * (H.neighborFinset i ∩ H.neighborFinset j).card + 2 =
      H.degree i + H.degree j := by
  have hsum := Finset.card_union_add_card_inter (H.neighborFinset i) (H.neighborFinset j)
  rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hsum
  have hsub : ({i, j} : Finset V) ⊆
      (H.neighborFinset i ∪ H.neighborFinset j) \
        (H.neighborFinset i ∩ H.neighborFinset j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, H.mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact ⟨Or.inr hij.symm, fun h ↦ H.loopless.irrefl x h.1⟩
    · exact ⟨Or.inl hij, fun h ↦ H.loopless.irrefl x h.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hij.ne, Finset.card_sdiff_of_subset Finset.inter_subset_union] at hc
  rw [edgeSwapGain_apply]; omega

/-- Exclusive-neighbor decomposition of `edgeSwapGain H i j` for any hardware edge `H.Adj i j`. -/
theorem edgeSwapGain_eq_card_sdiff_add {H : SimpleGraph V} [DecidableRel H.Adj]
    {i j : V} (hij : H.Adj i j) :
    edgeSwapGain H i j =
      (H.neighborFinset i \ insert j (H.neighborFinset j)).card +
        (H.neighborFinset j \ insert i (H.neighborFinset i)).card := by
  have heq₁ : H.neighborFinset i \ insert j (H.neighborFinset j) =
      (H.neighborFinset i \ H.neighborFinset j).erase j := Finset.sdiff_insert _ _ _
  have heq₂ : H.neighborFinset j \ insert i (H.neighborFinset i) =
      (H.neighborFinset j \ H.neighborFinset i).erase i := Finset.sdiff_insert _ _ _
  have hc₁ := Finset.card_erase_add_one (s := H.neighborFinset i \ H.neighborFinset j)
    (by simp [H.mem_neighborFinset, hij] : j ∈ _)
  have hc₂ := Finset.card_erase_add_one (s := H.neighborFinset j \ H.neighborFinset i)
    (by simp [H.mem_neighborFinset, hij.symm] : i ∈ _)
  have hs₁ := Finset.card_sdiff_add_card_inter (H.neighborFinset i) (H.neighborFinset j)
  have hs₂ := Finset.card_sdiff_add_card_inter (H.neighborFinset j) (H.neighborFinset i)
  rw [H.card_neighborFinset_eq_degree] at hs₁ hs₂
  rw [Finset.inter_comm] at hs₂
  have hgain := edgeSwapGain_add_two_mul_inter_add_two hij
  rw [heq₁, heq₂]; omega

theorem edgeSwapGain_le_degree_add_sub_two (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) :
    edgeSwapGain H i j ≤ H.degree i + H.degree j - 2 := by
  have hsum := Finset.card_union_add_card_inter (H.neighborFinset i) (H.neighborFinset j)
  rw [H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hsum
  rw [edgeSwapGain_apply]; omega

/-- Maximum single-swap newly-adjacent connection gain `Δ'(H)` over all edges of `H` (`0` if `H`
has no edges). -/
def deltaPrime (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  H.edgeFinset.sup (Sym2.lift ⟨edgeSwapGain H, edgeSwapGain_comm H⟩)

theorem deltaPrime_def (H : SimpleGraph V) [DecidableRel H.Adj] :
    deltaPrime H = H.edgeFinset.sup (Sym2.lift ⟨edgeSwapGain H, edgeSwapGain_comm H⟩) := by rfl

@[simp, grind =]
theorem deltaPrime_bot : deltaPrime (⊥ : SimpleGraph V) = 0 := by simp [deltaPrime_def]

theorem edgeSwapGain_le_deltaPrime {H : SimpleGraph V} [DecidableRel H.Adj]
    {i j : V} (hij : H.Adj i j) : edgeSwapGain H i j ≤ deltaPrime H :=
  Finset.le_sup (f := Sym2.lift ⟨edgeSwapGain H, edgeSwapGain_comm H⟩)
    (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hij))

@[simp, grind =]
theorem deltaPrime_le_iff {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} :
    deltaPrime H ≤ k ↔ ∀ i j, H.Adj i j → edgeSwapGain H i j ≤ k := by
  rw [deltaPrime_def, Finset.sup_le_iff]
  exact ⟨fun h i j hij ↦ h s(i, j) (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hij)),
    fun h e he ↦ Sym2.ind (fun i j he' ↦ h i j (H.mem_edgeSet.mp (H.mem_edgeFinset.mp he'))) e he⟩

/-- First inequality in the degree chain for `Δ'(H)`:
`Δ'(H) ≤ max_{{i,j} ∈ E(H)} (deg(i) + deg(j) - 2)`. -/
theorem deltaPrime_le_sup_degree_add_sub_two (H : SimpleGraph V) [DecidableRel H.Adj] :
    deltaPrime H ≤ H.edgeFinset.sup
      (Sym2.lift ⟨fun i j ↦ H.degree i + H.degree j - 2, fun i j ↦ by dsimp; rw [add_comm]⟩) := by
  rw [deltaPrime_le_iff]
  intro i j hij
  exact (edgeSwapGain_le_degree_add_sub_two H i j).trans
    (Finset.le_sup (f := Sym2.lift ⟨fun a b ↦ H.degree a + H.degree b - 2,
      fun a b ↦ by dsimp; rw [add_comm]⟩) (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hij)))

omit [DecidableEq V] in
/-- Second inequality in the degree chain for `Δ'(H)`:
`max_{{i,j} ∈ E(H)} (deg(i) + deg(j) - 2) ≤ 2 * Δ(H) - 2`. -/
theorem sup_degree_add_sub_two_le_two_mul_maxDegree_sub_two
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.edgeFinset.sup
      (Sym2.lift ⟨fun i j ↦ H.degree i + H.degree j - 2, fun i j ↦ by dsimp; rw [add_comm]⟩) ≤
      2 * H.maxDegree - 2 := by
  rw [Finset.sup_le_iff]
  intro e _
  induction e using Sym2.ind with
  | _ i j =>
    have hi := H.degree_le_maxDegree i; have hj := H.degree_le_maxDegree j
    change H.degree i + H.degree j - 2 ≤ 2 * H.maxDegree - 2; omega

/-- Combined degree upper bound `Δ'(H) ≤ 2 * Δ(H) - 2`. -/
theorem deltaPrime_le_two_mul_maxDegree_sub_two (H : SimpleGraph V) [DecidableRel H.Adj] :
    deltaPrime H ≤ 2 * H.maxDegree - 2 :=
  (deltaPrime_le_sup_degree_add_sub_two H).trans
    (sup_degree_add_sub_two_le_two_mul_maxDegree_sub_two H)

end SwapGainParameter

/-! ### Newly Satisfied Connections and Swap Lower Bound -/

section LowerSwapBound

variable {V Q : Type*} [Fintype V] [DecidableEq V] [Fintype Q]

/-- Set of connections `c ∈ A.edgeFinset` that are not adjacent in `H` under allocation `f`
(`Sym2.map f c ∉ H.edgeFinset`) and become adjacent in `H` under `f'`
(`Sym2.map f' c ∈ H.edgeFinset`). -/
def newlySatConnections (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f f' : Q ≃ V) : Finset (Sym2 Q) :=
  A.edgeFinset.filter fun c ↦ Sym2.map f c ∉ H.edgeFinset ∧ Sym2.map f' c ∈ H.edgeFinset

theorem newlySatConnections_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] :
    newlySatConnections H A = fun f f' : Q ≃ V ↦
      A.edgeFinset.filter fun c ↦
        Sym2.map f c ∉ H.edgeFinset ∧ Sym2.map f' c ∈ H.edgeFinset := by rfl

@[simp, grind =]
theorem mem_newlySatConnections_iff {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} [DecidableRel A.Adj] {f f' : Q ≃ V} {c : Sym2 Q} :
    c ∈ newlySatConnections H A f f' ↔
      c ∈ A.edgeSet ∧ Sym2.map f c ∉ H.edgeSet ∧ Sym2.map f' c ∈ H.edgeSet := by
  simp [newlySatConnections]

@[simp, grind =]
theorem newlySatConnections_self (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f : Q ≃ V) :
    newlySatConnections H A f f = ∅ := by ext c; simp

theorem newlySatConnections_triangle [DecidableEq Q] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f₁ f₂ f₃ : Q ≃ V) :
    newlySatConnections H A f₁ f₃ ⊆
      newlySatConnections H A f₁ f₂ ∪ newlySatConnections H A f₂ f₃ := by
  intro c hc
  rw [mem_newlySatConnections_iff] at hc
  rw [Finset.mem_union, mem_newlySatConnections_iff, mem_newlySatConnections_iff]
  exact if h₂ : Sym2.map f₂ c ∈ H.edgeSet then Or.inl ⟨hc.1, hc.2.1, h₂⟩
    else Or.inr ⟨hc.1, h₂, hc.2.2⟩

private theorem mem_image_sdiff_of_swap {H : SimpleGraph V} [DecidableRel H.Adj]
    {u v y : V} (huv : H.Adj u v) (hnot : ¬ H.Adj u y)
    (hadj : H.Adj (edgeSwap s(u, v) u) (edgeSwap s(u, v) y)) :
    s(u, y) ∈ (H.neighborFinset v \ insert u (H.neighborFinset u)).image (fun w ↦ s(u, w)) := by
  have hyu : y ≠ u := fun h ↦ hadj.ne (congrArg (edgeSwap s(u, v)) h.symm)
  have hyv : y ≠ v := fun h ↦ hnot (h ▸ huv)
  rw [edgeSwap_apply_left, edgeSwap_apply_of_ne_of_ne hyu hyv] at hadj
  exact Finset.mem_image.mpr ⟨y, by simp [H.mem_neighborFinset, hadj, hyu, hnot], rfl⟩

/-- Single-swap gain bound: swapping tokens across an edge `H.Adj u v` creates at most
`edgeSwapGain H u v` newly satisfied connections of `A`. -/
theorem card_newlySatConnections_edgeSwap_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f : Q ≃ V) {u v : V} (huv : H.Adj u v) :
    (newlySatConnections H A f (f.trans (edgeSwap s(u, v)))).card ≤ edgeSwapGain H u v := by
  let S₁ := (H.neighborFinset u \ insert v (H.neighborFinset v)).image (fun w ↦ s(v, w))
  let S₂ := (H.neighborFinset v \ insert u (H.neighborFinset u)).image (fun w ↦ s(u, w))
  have hsub : (newlySatConnections H A f (f.trans (edgeSwap s(u, v)))).map
      f.toEmbedding.sym2Map ⊆ S₁ ∪ S₂ := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨c, hc, rfl⟩
    obtain ⟨_, hnot, hadj'⟩ := mem_newlySatConnections_iff.mp hc
    induction c using Sym2.ind with
    | _ p q =>
      have hnot_pq : ¬ H.Adj (f p) (f q) := fun h ↦ hnot (H.mem_edgeSet.mpr h)
      have hadj_sw : H.Adj (edgeSwap s(u, v) (f p)) (edgeSwap s(u, v) (f q)) :=
        H.mem_edgeSet.mp hadj'
      have hit : (f p = u ∨ f p = v) ∨ (f q = u ∨ f q = v) := by
        by_contra hnone; push Not at hnone
        rw [edgeSwap_apply_of_ne_of_ne hnone.1.1 hnone.1.2,
          edgeSwap_apply_of_ne_of_ne hnone.2.1 hnone.2.2] at hadj_sw
        exact hnot_pq hadj_sw
      change s(f p, f q) ∈ S₁ ∪ S₂; rw [Finset.mem_union]
      rcases hit with (hp | hp) | (hq | hq)
      · rw [hp] at hnot_pq hadj_sw ⊢
        exact Or.inr (mem_image_sdiff_of_swap huv hnot_pq hadj_sw)
      · rw [hp] at hnot_pq hadj_sw ⊢
        exact Or.inl (mem_image_sdiff_of_swap huv.symm hnot_pq (Sym2.eq_swap ▸ hadj_sw))
      · rw [hq] at hnot_pq hadj_sw ⊢; rw [Sym2.eq_swap]
        exact Or.inr (mem_image_sdiff_of_swap huv (fun h ↦ hnot_pq h.symm) hadj_sw.symm)
      · rw [hq] at hnot_pq hadj_sw ⊢; rw [Sym2.eq_swap]
        exact Or.inl (mem_image_sdiff_of_swap huv.symm (fun h ↦ hnot_pq h.symm)
          (Sym2.eq_swap ▸ hadj_sw.symm))
  calc (newlySatConnections H A f (f.trans (edgeSwap s(u, v)))).card
      = ((newlySatConnections H A f (f.trans (edgeSwap s(u, v)))).map
          f.toEmbedding.sym2Map).card := (Finset.card_map _).symm
    _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ (H.neighborFinset u \ insert v (H.neighborFinset v)).card +
          (H.neighborFinset v \ insert u (H.neighborFinset u)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = edgeSwapGain H u v := (edgeSwapGain_eq_card_sdiff_add huv).symm

/-- Decomposing a matching `M` into `M.card` single-edge swaps bounds newly satisfied connections
in one matching step by `deltaPrime H * M.card`. -/
theorem card_newlySatConnections_matchingPerm_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f : Q ≃ V)
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    (newlySatConnections H A f (f.trans (matchingPerm M))).card ≤ deltaPrime H * M.card := by
  classical
  induction M using Finset.cons_induction generalizing f with
  | empty =>
    have hf : f.trans (matchingPerm (∅ : Finset (Sym2 V))) = f := by ext q; simp
    rw [hf]; simp
  | cons e M' he ih =>
    have hM' : IsMatchingSet H M' := hM.subset (Finset.subset_cons he)
    have htrans : f.trans (matchingPerm (Finset.cons e M' he)) =
        (f.trans (matchingPerm M')).trans (edgeSwap e) := by
      rw [matchingPerm_eq_prod_swap hM, matchingPerm_eq_prod_swap hM', Finset.noncommProd_cons]
      ext x; rfl
    have he_bound : (newlySatConnections H A (f.trans (matchingPerm M'))
        ((f.trans (matchingPerm M')).trans (edgeSwap e))).card ≤ deltaPrime H := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv := hM.adj_of_mem (Finset.mem_cons_self _ _)
        exact (card_newlySatConnections_edgeSwap_le A _ huv).trans
          (edgeSwapGain_le_deltaPrime huv)
    rw [htrans, Finset.card_cons, Nat.mul_succ]
    exact (Finset.card_le_card (newlySatConnections_triangle H A _ _ _)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih f hM') he_bound))

private def initSatConnections (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f : Q ≃ V) : Finset (Sym2 Q) :=
  A.edgeFinset.filter fun c ↦ Sym2.map f c ∈ H.edgeFinset

private theorem card_initSatConnections_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f : Q ≃ V) :
    (initSatConnections H A f).card ≤ H.edgeFinset.card := by
  rw [← Finset.card_map f.toEmbedding.sym2Map]
  refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_map.mp he with ⟨c, hc, rfl⟩
  exact (Finset.mem_filter.mp hc).2

private noncomputable def trajNewlySat [DecidableEq Q] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (f₁ : Q ≃ V) :
    List (Finset (Sym2 V)) → Finset (Sym2 Q)
  | [] => ∅
  | M :: L =>
    newlySatConnections H A f₁ (f₁.trans (matchingPerm M)) ∪
      trajNewlySat H A (f₁.trans (matchingPerm M)) L

private theorem subset_init_union_trajNewlySat [DecidableEq Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) [DecidableRel A.Adj]
    (f₁ : Q ≃ V) (L : List (Finset (Sym2 V))) {c : Sym2 Q} (hc : c ∈ A.edgeFinset)
    (hsat : ∃ t ≤ L.length, Sym2.map (stepBijection f₁ L t) c ∈ H.edgeFinset) :
    c ∈ initSatConnections H A f₁ ∪ trajNewlySat H A f₁ L := by
  induction L generalizing f₁ with
  | nil =>
    obtain ⟨t, ht, hmem⟩ := hsat
    cases Nat.le_zero.mp ht
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, by simpa using hmem⟩)
  | cons M L' ih =>
    by_cases h0 : Sym2.map f₁ c ∈ H.edgeFinset
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, h0⟩)
    · obtain ⟨t, ht, hmem⟩ := hsat
      cases t with
      | zero => exact absurd (by simpa using hmem) h0
      | succ t' =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at ht
        rw [stepBijection_cons_succ] at hmem
        rcases Finset.mem_union.mp (ih (f₁.trans (matchingPerm M)) ⟨t', ht, hmem⟩) with hi₂ | ht₂
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hc, h0, (Finset.mem_filter.mp hi₂).2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ ht₂)

private theorem card_edgeFinset_le_add_sum_of_step_bound
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} [DecidableRel A.Adj]
    {B : Finset (Sym2 V) → ℕ}
    (hB : ∀ M, IsMatchingSet H M → ∀ f : Q ≃ V,
      (newlySatConnections H A f (f.trans (matchingPerm M))).card ≤ B M)
    (S : Solution H A) :
    A.edgeFinset.card ≤ H.edgeFinset.card + (S.matchings.map B).sum := by
  classical
  have htraj : ∀ (f₁ : Q ≃ V) (L : List (Finset (Sym2 V))),
      (∀ M ∈ L, IsMatchingSet H M) → (trajNewlySat H A f₁ L).card ≤ (L.map B).sum := by
    intro f₁ L hL
    induction L generalizing f₁ with
    | nil => simp [trajNewlySat]
    | cons M L' ih =>
      simp only [trajNewlySat, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hB M (hL M List.mem_cons_self) f₁)
        (ih (f₁.trans (matchingPerm M)) fun M' hM' ↦ hL M' (List.mem_cons_of_mem _ hM')))
  have hcov : A.edgeFinset ⊆
      initSatConnections H A S.init ∪ trajNewlySat H A S.init S.matchings := fun c hc ↦ by
    refine subset_init_union_trajNewlySat H A S.init S.matchings hc ?_
    induction c using Sym2.ind with
    | _ p q =>
      obtain ⟨t, ht, hadj⟩ := S.adj_cond (A.mem_edgeSet.mp (A.mem_edgeFinset.mp hc))
      exact ⟨t, ht, H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj)⟩
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_initSatConnections_le H A S.init)
      (htraj S.init S.matchings S.isMatching)))

private theorem sum_map_const_mul_card {α : Type*} (d : ℕ) (L : List (Finset α)) :
    (L.map fun M ↦ d * M.card).sum = d * (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons M L' ih => simp [ih, Nat.mul_add]

/-- Unconditional division-free swap lower bound for every TMP solution `S : Solution H A`:
`|E(A)| ≤ |E(H)| + Δ'(H) * S.numSwaps`. -/
theorem card_edgeFinset_le_add_deltaPrime_mul_numSwaps
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} [DecidableRel A.Adj]
    (S : Solution H A) :
    A.edgeFinset.card ≤ H.edgeFinset.card + deltaPrime H * S.numSwaps := by
  rw [S.numSwaps_def, ← sum_map_const_mul_card]
  exact card_edgeFinset_le_add_sum_of_step_bound
    (fun M hM f ↦ card_newlySatConnections_matchingPerm_le A f hM) S

/-- Swap lower bound in `ℕ∞` whenever `(H, A)` admits at least one solution:
`|E(A)| ≤ |E(H)| + Δ'(H) * MS(H, A)`. -/
theorem card_edgeFinset_le_add_deltaPrime_mul_minSwaps_of_nonempty
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) [DecidableRel A.Adj]
    (h : Nonempty (Solution H A)) :
    (A.edgeFinset.card : ℕ∞) ≤
      (H.edgeFinset.card : ℕ∞) + (deltaPrime H : ℕ∞) * minSwaps H A := by
  obtain ⟨S, hS⟩ := exists_solution_numSwaps_eq_minSwaps h
  rw [← hS]; exact_mod_cast card_edgeFinset_le_add_deltaPrime_mul_numSwaps S

/-- Swap lower bound in `ℕ∞` whenever `0 < deltaPrime H`:
`|E(A)| ≤ |E(H)| + Δ'(H) * MS(H, A)`. -/
theorem card_edgeFinset_le_add_deltaPrime_mul_minSwaps
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) [DecidableRel A.Adj]
    (hpos : 0 < deltaPrime H) :
    (A.edgeFinset.card : ℕ∞) ≤
      (H.edgeFinset.card : ℕ∞) + (deltaPrime H : ℕ∞) * minSwaps H A := by
  by_cases hne : Nonempty (Solution H A)
  · exact card_edgeFinset_le_add_deltaPrime_mul_minSwaps_of_nonempty H A hne
  · have hempty : IsEmpty (Solution H A) := not_nonempty_iff.mp hne
    have hne0 : (deltaPrime H : ℕ∞) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [minSwaps_eq_top_iff.mpr hempty, ENat.mul_top hne0]; simp

/-- Guarded real division lower bound on `S.numSwaps` for any `S : Solution H A` when
`0 < deltaPrime H`: `(|E(A)| - |E(H)|) / Δ'(H) ≤ S.numSwaps`. -/
theorem div_deltaPrime_le_numSwaps {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} [DecidableRel A.Adj] (hpos : 0 < deltaPrime H) (S : Solution H A) :
    ((A.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) / (deltaPrime H : ℝ) ≤
      (S.numSwaps : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
  have hnat : (A.edgeFinset.card : ℝ) ≤
      (H.edgeFinset.card : ℝ) + (deltaPrime H : ℝ) * (S.numSwaps : ℝ) := by
    exact_mod_cast card_edgeFinset_le_add_deltaPrime_mul_numSwaps S
  linarith

/-- Guarded real division lower bound on `MS(H, A)` when `0 < deltaPrime H` and a solution exists:
`(|E(A)| - |E(H)|) / Δ'(H) ≤ (minSwaps H A).toNat`. -/
theorem div_deltaPrime_le_minSwaps (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : SimpleGraph Q) [DecidableRel A.Adj] (hpos : 0 < deltaPrime H)
    (h : Nonempty (Solution H A)) :
    ((A.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) / (deltaPrime H : ℝ) ≤
      ((minSwaps H A).toNat : ℝ) := by
  obtain ⟨S, hS⟩ := exists_solution_numSwaps_eq_minSwaps h
  have htoNat : (minSwaps H A).toNat = S.numSwaps := by rw [← hS, ENat.toNat_natCast]
  rw [htoNat]; exact div_deltaPrime_le_numSwaps hpos S

end LowerSwapBound

/-! ### Lower Bounds in Terms of Maximum Degree and Tight Quadratic Swap Families -/

section MaxDegreeBounds

variable {V Q : Type*}

/-- Every finite connected graph on at least `3` vertices has maximum degree at least `2`. -/
theorem two_le_maxDegree_of_connected [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (hn : 3 ≤ Fintype.card V) : 2 ≤ H.maxDegree := by
  classical
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hle_edges : T.edgeFinset.card ≤ H.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTH)
  have hsum : 2 * H.edgeFinset.card = ∑ v : V, H.degree v :=
    H.sum_degrees_eq_twice_card_edges.symm
  have hdeg_le : ∑ v : V, H.degree v ≤ Fintype.card V * H.maxDegree :=
    (Finset.sum_le_sum fun v _ ↦ H.degree_le_maxDegree v).trans (by simp)
  by_contra hlt
  have hle1 : H.maxDegree ≤ 1 := by omega
  have hmul : Fintype.card V * H.maxDegree ≤ Fintype.card V := by
    simpa using Nat.mul_le_mul_left (Fintype.card V) hle1
  omega

private theorem two_mul_card_edgeFinset_top [Fintype Q] [DecidableEq Q] :
    2 * (⊤ : SimpleGraph Q).edgeFinset.card = Fintype.card Q * (Fintype.card Q - 1) := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card Q)).two_dvd]

/-- Maximum-degree swap lower bound for `(H, K_n)` with `H` connected, `2 ≤ H.maxDegree`, and
`|Q| = |V| = n`: `n * (n - Δ(H) - 1) / (4 * Δ(H) - 4) ≤ MS(H, K_n)`. -/
theorem maxDegree_lower_bound_minSwaps [Fintype V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.Connected) (hΔ : 2 ≤ H.maxDegree)
    (hcard : Fintype.card Q = Fintype.card V) :
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - (H.maxDegree : ℝ) - 1)) /
        (4 * (H.maxDegree : ℝ) - 4) ≤
      ((minSwaps H (⊤ : SimpleGraph Q)).toNat : ℝ) := by
  classical
  obtain ⟨S₀, _, _⟩ := exists_solution_quad_upper_bound H (⊤ : SimpleGraph Q) hH hcard
  obtain ⟨S, hS⟩ := exists_solution_numSwaps_eq_minSwaps ⟨S₀⟩
  have htoNat : (minSwaps H (⊤ : SimpleGraph Q)).toNat = S.numSwaps := by
    rw [← hS, ENat.toNat_natCast]
  rw [htoNat]
  set n := Fintype.card V; set d := H.maxDegree
  have hn1 : 1 ≤ n := @Fintype.card_pos V _ hH.nonempty
  have hbase := card_edgeFinset_le_add_deltaPrime_mul_numSwaps S
  have hdp_mul : deltaPrime H * S.numSwaps ≤ (2 * d - 2) * S.numSwaps :=
    Nat.mul_le_mul_right _ (deltaPrime_le_two_mul_maxDegree_sub_two H)
  have h2H : 2 * H.edgeFinset.card ≤ n * d := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_le_sum fun v _ ↦ H.degree_le_maxDegree v).trans (by simp [n, d])
  have h2K : 2 * (⊤ : SimpleGraph Q).edgeFinset.card = n * (n - 1) := by
    rw [two_mul_card_edgeFinset_top, hcard]
  have hcomb_nat : n * (n - 1) ≤ n * d + 2 * ((2 * d - 2) * S.numSwaps) := by omega
  have hcast : (((n * (n - 1) : ℕ) : ℝ)) ≤
      (((n * d + 2 * ((2 * d - 2) * S.numSwaps) : ℕ) : ℝ)) := Nat.cast_le.mpr hcomb_nat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one,
    Nat.cast_sub (by omega : 2 ≤ 2 * d)] at hcast
  have hdR : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hΔ
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (d : ℝ) - 4)]; linarith

/-- Maximum-degree step lower bound for `(H, K_n)` with `H` connected, `2 ≤ H.maxDegree`, and
`|Q| = |V| = n`: `(n - Δ(H) - 1) / (2 * Δ(H) - 2) ≤ MT(H, K_n)`. -/
theorem maxDegree_lower_bound_minSteps [Fintype V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.Connected) (hΔ : 2 ≤ H.maxDegree)
    (hcard : Fintype.card Q = Fintype.card V) :
    ((Fintype.card V : ℝ) - (H.maxDegree : ℝ) - 1) / (2 * (H.maxDegree : ℝ) - 2) ≤
      ((minSteps H (⊤ : SimpleGraph Q)).toNat : ℝ) := by
  obtain ⟨S₀, _, _⟩ := exists_solution_quad_upper_bound H (⊤ : SimpleGraph Q) hH hcard
  obtain ⟨S_sw, hS_sw⟩ := exists_solution_numSwaps_eq_minSwaps ⟨S₀⟩
  obtain ⟨S_st, hS_st⟩ := exists_solution_numSteps_eq_minSteps ⟨S₀⟩
  have hle_enat := minSwaps_le_half_card_mul_minSteps H (⊤ : SimpleGraph Q) hcard
  rw [← hS_sw, ← hS_st, ← Nat.cast_mul] at hle_enat
  have h2le : 2 * S_sw.numSwaps ≤ Fintype.card V * S_st.numSteps := by
    have hle_nat := Nat.cast_le.mp hle_enat
    have hdiv := Nat.mul_div_le (Fintype.card V) 2
    calc 2 * S_sw.numSwaps ≤ (2 * (Fintype.card V / 2)) * S_st.numSteps := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hle_nat
      _ ≤ Fintype.card V * S_st.numSteps := Nat.mul_le_mul_right _ hdiv
  have hswaps_real := maxDegree_lower_bound_minSwaps H hH hΔ hcard
  rw [← hS_sw, ENat.toNat_natCast] at hswaps_real
  rw [← hS_st, ENat.toNat_natCast]
  set n := Fintype.card V; set d := H.maxDegree
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (@Fintype.card_pos V _ hH.nonempty)
  have hdR : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hΔ
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (d : ℝ) - 4)] at hswaps_real
  have h2R : 2 * (S_sw.numSwaps : ℝ) ≤ (n : ℝ) * (S_st.numSteps : ℝ) := by exact_mod_cast h2le
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (d : ℝ) - 2)]; nlinarith

/-- Indexed-family maximum-degree swap and step lower bounds on connected `n`-vertex graphs for
`3 ≤ n`. -/
theorem family_lower_bounds_by_maxDegree {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (H n).Adj]
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hH : ∀ n, 1 ≤ n → (H n).Connected) :
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℝ) * ((n : ℝ) - ((H n).maxDegree : ℝ) - 1)) /
          (4 * ((H n).maxDegree : ℝ) - 4) ≤
        ((minSwaps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ) ∧
      ((n : ℝ) - ((H n).maxDegree : ℝ) - 1) / (2 * ((H n).maxDegree : ℝ) - 2) ≤
        ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ) := by
  intro n hn
  have hconn := hH n (by omega)
  have hΔ := two_le_maxDegree_of_connected hconn (by rw [hV n]; exact hn)
  have hcard : Fintype.card (Q n) = Fintype.card (V n) := (hQ n).trans (hV n).symm
  exact ⟨by simpa [hV n] using maxDegree_lower_bound_minSwaps (H n) hconn hΔ hcard,
    by simpa [hV n] using maxDegree_lower_bound_minSteps (H n) hconn hΔ hcard⟩

/-- Every connected `n`-vertex hardware family with bounded maximum degree `Δ` requires `Ω(n ^ 2)`
swaps (hence `Θ(n ^ 2)` swaps) and `Ω(n)` steps against `K_n`. -/
theorem bounded_maxDegree_family_swaps_steps {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (H n).Adj]
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hH : ∀ n, 1 ≤ n → (H n).Connected) {Δ : ℕ} (hdeg : ∀ n, (H n).maxDegree ≤ Δ) :
    ((fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop]
        fun n : ℕ ↦ ((minSwaps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ)) ∧
      ((fun n : ℕ ↦ ((minSwaps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ)) =Θ[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ)) := by
  let D := max Δ 2
  have hD2 : 2 ≤ D := le_max_right Δ 2
  have hsw_omega : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ ((minSwaps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (8 * (D : ℝ) - 8)
      (Filter.eventually_atTop.mpr ⟨2 * D + 2, fun n hn ↦ ?_⟩)
    have hn3 : 3 ≤ n := by omega
    have hsw := (family_lower_bounds_by_maxDegree H hV hQ hH n hn3).1
    have hd2 : (2 : ℝ) ≤ ((H n).maxDegree : ℝ) := Nat.ofNat_le_cast.mpr
      (two_le_maxDegree_of_connected (hH n (by omega)) (by rw [hV n]; exact hn3))
    have hdD : ((H n).maxDegree : ℝ) ≤ (D : ℝ) :=
      Nat.cast_le.mpr ((hdeg n).trans (le_max_left Δ 2))
    have hnR : 2 * (D : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)] at hsw
    rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ)), Real.norm_natCast]; nlinarith
  have hst_omega : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (4 * (D : ℝ) - 4)
      (Filter.eventually_atTop.mpr ⟨2 * D + 2, fun n hn ↦ ?_⟩)
    have hn3 : 3 ≤ n := by omega
    have hst := (family_lower_bounds_by_maxDegree H hV hQ hH n hn3).2
    have hd2 : (2 : ℝ) ≤ ((H n).maxDegree : ℝ) := Nat.ofNat_le_cast.mpr
      (two_le_maxDegree_of_connected (hH n (by omega)) (by rw [hV n]; exact hn3))
    have hdD : ((H n).maxDegree : ℝ) ≤ (D : ℝ) :=
      Nat.cast_le.mpr ((hdeg n).trans (le_max_left Δ 2))
    have hnR : 2 * (D : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by linarith)] at hst
    rw [Real.norm_natCast, Real.norm_natCast]; nlinarith
  have hsw_O := (minSwaps_isBigO_sq H (fun n ↦ (⊤ : SimpleGraph (Q n))) hV hQ hH).2
  exact ⟨hsw_omega, ⟨hsw_O, hsw_omega⟩, hst_omega⟩

theorem maxDegree_pathGraph_le_two (n : ℕ) : (SimpleGraph.pathGraph n).maxDegree ≤ 2 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
  have hsub : ((SimpleGraph.pathGraph n).neighborFinset u).map Fin.valEmbedding ⊆
      ({u.1 - 1, u.1 + 1} : Finset ℕ) := fun k hk ↦ by
    rcases Finset.mem_map.mp hk with ⟨v, hv, rfl⟩
    have hadj := SimpleGraph.pathGraph_adj.mp
      (((SimpleGraph.pathGraph n).mem_neighborFinset u v).mp hv)
    simp only [Fin.valEmbedding_apply, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- On path graphs `P_n`, the minimum swap count against `K_n` is `Θ(n ^ 2)` and the minimum step
count is `Ω(n)`. -/
theorem pathGraph_swaps_isTheta_sq :
    ((fun n : ℕ ↦ ((minSwaps (SimpleGraph.pathGraph n) (⊤ : SimpleGraph (Fin n))).toNat : ℝ))
        =Θ[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦
          ((minSteps (SimpleGraph.pathGraph n) (⊤ : SimpleGraph (Fin n))).toNat : ℝ)) := by
  have h := bounded_maxDegree_family_swaps_steps SimpleGraph.pathGraph
    (fun n ↦ Fintype.card_fin n) (fun n ↦ Fintype.card_fin n)
    (fun _ hn ↦ SimpleGraph.connected_pathGraph.mpr (by omega)) maxDegree_pathGraph_le_two
  exact ⟨h.2.1, h.2.2⟩

/-- Existence of a family of connected `n`-vertex hardware graphs `(H_n)_{n ≥ 1}` whose minimum
swap count against `K_n` is `Ω(n ^ 2)` and whose minimum step count against `K_n` is `Ω(n)`. -/
theorem exists_connected_family_quad_swaps_linear_steps :
    ∃ H : ∀ n : ℕ, SimpleGraph (Fin n),
      (∀ n, 1 ≤ n → (H n).Connected) ∧
      ((fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop]
        fun n : ℕ ↦ ((minSwaps (H n) (⊤ : SimpleGraph (Fin n))).toNat : ℝ)) ∧
      ((fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Fin n))).toNat : ℝ)) := by
  refine ⟨SimpleGraph.pathGraph, fun _ hn ↦ SimpleGraph.connected_pathGraph.mpr (by omega), ?_⟩
  have h := bounded_maxDegree_family_swaps_steps SimpleGraph.pathGraph
    (fun n ↦ Fintype.card_fin n) (fun n ↦ Fintype.card_fin n)
    (fun _ hn ↦ SimpleGraph.connected_pathGraph.mpr (by omega)) maxDegree_pathGraph_le_two
  exact ⟨h.1, h.2.2⟩

end MaxDegreeBounds

/-! ### Degree-Sequence Step-Gain Bound `D(H)` and Step Lower Bound -/

section LowerStepBound

/-- Non-increasing degree sequence `d_1 ≥ … ≥ d_n` of a finite simple graph `H`. -/
def sortedDegrees {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] : List ℕ :=
  ((Finset.univ : Finset V).val.map fun v ↦ H.degree v).sort (· ≥ ·)

theorem sortedDegrees_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    sortedDegrees H =
      ((Finset.univ : Finset V).val.map fun v ↦ H.degree v).sort (· ≥ ·) := by rfl

@[simp, grind =]
theorem length_sortedDegrees {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (sortedDegrees H).length = Fintype.card V := by simp [sortedDegrees]

theorem pairwise_sortedDegrees {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (sortedDegrees H).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

private theorem sum_take_succ_le_add {a : ℕ} {L : List ℕ} (ha : ∀ b ∈ L, b ≤ a) :
    ∀ {k : ℕ}, k < L.length → (L.take (k + 1)).sum ≤ a + (L.take k).sum := by
  induction L with
  | nil => intro _ hk; simp at hk
  | cons b L' ih =>
    intro k hk
    cases k with
    | zero => simpa using ha b List.mem_cons_self
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      have hrec := ih (fun c hc ↦ ha c (List.mem_cons_of_mem _ hc)) hk
      simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem multiset_sum_le_sum_take_of_le :
    ∀ (L : List ℕ), L.Pairwise (· ≥ ·) → ∀ {m : Multiset ℕ},
      m ≤ (L : Multiset ℕ) → m.sum ≤ (L.take m.card).sum
  | [], _, m, hm => by rw [Multiset.le_zero.mp hm]; simp
  | a :: L', hpair, m, hm => by
    obtain ⟨ha_ge, hpair'⟩ := List.pairwise_cons.mp hpair
    by_cases ha : a ∈ m
    · have hm_eq := (Multiset.cons_erase ha).symm
      have hm' : m.erase a ≤ (L' : Multiset ℕ) := by
        refine (Multiset.cons_le_cons_iff a).mp ?_
        simpa [← hm_eq] using hm
      have hrec := multiset_sum_le_sum_take_of_le L' hpair' hm'
      conv_lhs => rw [hm_eq]
      conv_rhs => rw [hm_eq]
      simp only [Multiset.sum_cons, Multiset.card_cons, List.take_succ_cons, List.sum_cons]
      omega
    · have hm' : m ≤ (L' : Multiset ℕ) := Multiset.le_iff_count.mpr fun x ↦ by
        by_cases hxa : x = a
        · subst hxa; simp [Multiset.count_eq_zero.mpr ha]
        · have hcnt := (Multiset.le_iff_count.mp hm) x
          rwa [← Multiset.cons_coe, Multiset.count_cons_of_ne hxa] at hcnt
      rcases hcard : m.card with _ | k
      · rw [Multiset.card_eq_zero.mp hcard]; simp
      · have hk_lt : k < L'.length := by
          have hle := Multiset.card_le_card hm'
          rw [hcard, Multiset.coe_card] at hle; omega
        have hrec := multiset_sum_le_sum_take_of_le L' hpair' hm'
        rw [hcard] at hrec
        exact hrec.trans (sum_take_succ_le_add ha_ge hk_lt)

/-- Subset-sum dominance of `sortedDegrees H`: the sum of vertex degrees over any `S : Finset V`
is at most the sum of the `S.card` largest degrees of `H`. -/
theorem sum_degree_le_sum_take_sortedDegrees {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    ∑ v ∈ S, H.degree v ≤ ((sortedDegrees H).take S.card).sum := by
  have hle : S.val.map (fun v ↦ H.degree v) ≤ (sortedDegrees H : Multiset ℕ) := by
    rw [sortedDegrees_def, Multiset.sort_eq]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
  simpa [Finset.sum_val] using multiset_sum_le_sum_take_of_le _ (pairwise_sortedDegrees H) hle

private theorem sum_take_succ_eq_add_getD :
    ∀ (L : List ℕ) {i : ℕ}, i < L.length → (L.take (i + 1)).sum = (L.take i).sum + L.getD i 0
  | [], _, hi => by simp at hi
  | a :: L', 0, _ => by simp
  | a :: L', i + 1, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    simp [sum_take_succ_eq_add_getD L' hi, Nat.add_assoc]

private theorem sum_range_pair_sortedDegrees_eq_take (L : List ℕ) {K : ℕ}
    (hK : 2 * K ≤ L.length) :
    ∑ k ∈ Finset.range K, ((L.getD (2 * k) 0 : ℤ) + (L.getD (2 * k + 1) 0 : ℤ) - 2) =
      ((L.take (2 * K)).sum : ℤ) - 2 * (K : ℤ) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    have h1 := sum_take_succ_eq_add_getD L (i := 2 * K') (by omega)
    have h2 := sum_take_succ_eq_add_getD L (i := 2 * K' + 1) (by omega)
    have heq : 2 * (K' + 1) = 2 * K' + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih (by omega), heq, h2, h1]
    push_cast; ring

/-- Matching-size-`K` candidate bound `min(∑_{k=1}^K (d_{2k-1} + d_{2k} - 2), |E(H)| - K)`. -/
def stepGainTerm {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (K : ℕ) : ℤ :=
  min (∑ k ∈ Finset.range K,
      (((sortedDegrees H).getD (2 * k) 0 : ℤ) +
        ((sortedDegrees H).getD (2 * k + 1) 0 : ℤ) - 2))
    ((H.edgeFinset.card : ℤ) - (K : ℤ))

theorem stepGainTerm_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    stepGainTerm H = fun K ↦
      min (∑ k ∈ Finset.range K,
          (((sortedDegrees H).getD (2 * k) 0 : ℤ) +
            ((sortedDegrees H).getD (2 * k + 1) 0 : ℤ) - 2))
        ((H.edgeFinset.card : ℤ) - (K : ℤ)) := by rfl

@[simp, grind =]
theorem stepGainTerm_apply {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (K : ℕ) :
    stepGainTerm H K =
      min (∑ k ∈ Finset.range K,
          (((sortedDegrees H).getD (2 * k) 0 : ℤ) +
            ((sortedDegrees H).getD (2 * k + 1) 0 : ℤ) - 2))
        ((H.edgeFinset.card : ℤ) - (K : ℤ)) := by rfl

/-- Step-gain parameter `D(H)` bounding newly satisfied connections in a single parallel swap
step (`0` when `|V| ≤ 1`). -/
def stepGainBound {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℤ :=
  if h : (Finset.Icc 1 (Fintype.card V / 2)).Nonempty then
    (Finset.Icc 1 (Fintype.card V / 2)).sup' h (stepGainTerm H)
  else 0

theorem stepGainBound_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    stepGainBound H =
      if h : (Finset.Icc 1 (Fintype.card V / 2)).Nonempty then
        (Finset.Icc 1 (Fintype.card V / 2)).sup' h (stepGainTerm H)
      else 0 := by rfl

/-- Nonnegative `ℕ`-valued truncation `max(0, D(H))` of `stepGainBound H`. -/
def stepGainBoundNat {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : ℕ :=
  (stepGainBound H).toNat

theorem stepGainBoundNat_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : stepGainBoundNat H = (stepGainBound H).toNat := by rfl

/-- Whenever `H` has at least one edge, `0 ≤ stepGainBound H`. -/
theorem stepGainBound_nonneg_of_edgeFinset_nonempty {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hne : H.edgeFinset.Nonempty) :
    0 ≤ stepGainBound H := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)
    have hcard2 : 2 ≤ Fintype.card V := by
      simpa [Finset.card_pair huv.ne] using Finset.card_le_univ ({u, v} : Finset V)
    have hmem1 : 1 ∈ Finset.Icc 1 (Fintype.card V / 2) := by
      rw [Finset.mem_Icc]; omega
    rw [stepGainBound_def]
    split_ifs with h_icc
    · refine le_trans ?_ (Finset.le_sup' (stepGainTerm H) hmem1)
      rw [stepGainTerm_apply, le_min_iff]
      have hsum2 : 2 ≤ ((sortedDegrees H).take 2).sum := by
        have hsub := sum_degree_le_sum_take_sortedDegrees H ({u, v} : Finset V)
        rw [Finset.card_pair huv.ne, Finset.sum_pair huv.ne] at hsub
        have hu1 : 1 ≤ H.degree u := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (H.mem_neighborFinset u v).mpr huv⟩
        have hv1 : 1 ≤ H.degree v := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset v u).mpr huv.symm⟩
        omega
      have hpair := sum_range_pair_sortedDegrees_eq_take (sortedDegrees H) (K := 1)
        (by simp; omega)
      rw [Nat.mul_one] at hpair
      have hedge1 : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), he⟩
      rw [hpair]; omega
    · exact absurd ⟨1, hmem1⟩ h_icc

/-- Single-step gain bound: for any bijection `f : Q ≃ V` and matching `M` of `H`, the newly
satisfied connections between `f` and `f.trans (matchingPerm M)` satisfy both the edge-complement
bound `|E(H)| - |M|` and the degree-sequence bound, hence have cardinality at most
`max 0 (stepGainBound H)`. -/
theorem card_newlySatConnections_le_stepGainBound {V Q : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] {H : SimpleGraph V} [DecidableRel H.Adj] (A : SimpleGraph Q)
    [DecidableRel A.Adj] (f : Q ≃ V) {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    ((newlySatConnections H A f (f.trans (matchingPerm M))).card : ℤ) ≤
      max 0 (stepGainBound H) := by
  by_cases hMe : M.Nonempty
  · let f' := f.trans (matchingPerm M)
    let N := (newlySatConnections H A f f').map f'.toEmbedding.sym2Map
    have hN_card : N.card = (newlySatConnections H A f f').card := Finset.card_map _
    have hM_sub : M ⊆ H.edgeFinset := fun e he ↦ H.mem_edgeFinset.mpr (hM.mem_edgeSet he)
    have hN_sdiff : N ⊆ H.edgeFinset \ M := by
      intro e' he'
      rcases Finset.mem_map.mp he' with ⟨c, hc, rfl⟩
      obtain ⟨_, hnot_f, hadj_f'⟩ := mem_newlySatConnections_iff.mp hc
      refine Finset.mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr hadj_f', fun hm ↦ hnot_f ?_⟩
      induction c using Sym2.ind with
      | _ p q =>
        change s(f' p, f' q) ∈ M at hm
        have hp_inv : f p = matchingPerm M (f' p) := by
          simp [f', matchingPerm_self_comp hM]
        have hq_inv : f q = matchingPerm M (f' q) := by
          simp [f', matchingPerm_self_comp hM]
        change s(f p, f q) ∈ H.edgeSet
        rw [hp_inv, hq_inv, matchingPerm_apply_of_mem hM hm,
          matchingPerm_apply_of_mem_right hM hm, Sym2.eq_swap]
        exact hM.mem_edgeSet hm
    have hbound_edge : (N.card : ℤ) ≤ (H.edgeFinset.card : ℤ) - (M.card : ℤ) := by
      have hc := (Finset.card_le_card hN_sdiff).trans
        (le_of_eq (Finset.card_sdiff_of_subset hM_sub))
      have hle := Finset.card_le_card hM_sub
      omega
    let endpts : Sym2 V → Finset V := fun e ↦ Finset.univ.filter (· ∈ e)
    let VM := M.biUnion endpts
    have hVM_card : VM.card = 2 * M.card := by
      have hcard2 : ∀ e ∈ M, (endpts e).card = 2 := fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have heq : endpts s(u, v) = {u, v} := by ext x; simp [endpts]
          rw [heq, Finset.card_pair (hM.ne_of_mem he)]
      have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint endpts := fun e₁ he₁ e₂ he₂ hne ↦
        Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
          simp only [endpts, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          exact hM.disjoint_of_ne he₁ he₂ hne hv₁ hv₂
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul,
        Nat.mul_comm]
    let incCand : V → Finset (Sym2 V) := fun v ↦
      ((H.neighborFinset v).filter (fun z ↦ s(v, z) ∉ M)).image (fun z ↦ s(v, z))
    have hN_inc : N ⊆ VM.biUnion incCand := by
      intro e' he'
      have hsdiff := Finset.mem_sdiff.mp (hN_sdiff he')
      rcases Finset.mem_map.mp he' with ⟨c, hc, rfl⟩
      obtain ⟨_, hnot_f, hadj_f'⟩ := mem_newlySatConnections_iff.mp hc
      induction c using Sym2.ind with
      | _ p q =>
        have hit_VM : f' p ∈ VM ∨ f' q ∈ VM := by
          by_contra hnone; push Not at hnone
          have hp_out : ∀ w, s(f' p, w) ∉ M := fun w hw ↦
            hnone.1 (Finset.mem_biUnion.mpr ⟨s(f' p, w), hw, by simp [endpts]⟩)
          have hq_out : ∀ w, s(f' q, w) ∉ M := fun w hw ↦
            hnone.2 (Finset.mem_biUnion.mpr ⟨s(f' q, w), hw, by simp [endpts]⟩)
          have hp_eq : f p = f' p := by
            calc f p = matchingPerm M (f' p) := by simp [f', matchingPerm_self_comp hM]
              _ = f' p := matchingPerm_apply_of_not_mem hM hp_out
          have hq_eq : f q = f' q := by
            calc f q = matchingPerm M (f' q) := by simp [f', matchingPerm_self_comp hM]
              _ = f' q := matchingPerm_apply_of_not_mem hM hq_out
          change s(f p, f q) ∉ H.edgeSet at hnot_f
          rw [hp_eq, hq_eq] at hnot_f
          exact hnot_f hadj_f'
        change s(f' p, f' q) ∈ VM.biUnion incCand
        rcases hit_VM with hpv | hqv
        · refine Finset.mem_biUnion.mpr ⟨f' p, hpv, Finset.mem_image.mpr ⟨f' q, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr (H.mem_edgeSet.mp hadj_f'), hsdiff.2⟩
        · refine Finset.mem_biUnion.mpr ⟨f' q, hqv, Finset.mem_image.mpr ⟨f' p, ?_, Sym2.eq_swap⟩⟩
          exact Finset.mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr (H.mem_edgeSet.mp hadj_f').symm,
              Sym2.eq_swap ▸ hsdiff.2⟩
    have hinc_card : ∀ v ∈ VM, (incCand v).card + 1 ≤ H.degree v := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, heM, hve⟩
      have hve' : v ∈ e := (Finset.mem_filter.mp hve).2
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve' with rfl | rfl
        · have hb_mem : b ∈ H.neighborFinset v :=
            (H.mem_neighborFinset v b).mpr (hM.adj_of_mem heM)
          have hsub_er : (H.neighborFinset v).filter (fun z ↦ s(v, z) ∉ M) ⊆
              (H.neighborFinset v).erase b := fun z hz ↦ by
            obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_erase.mpr ⟨fun hzb ↦ hz2 (hzb ▸ heM), hz1⟩
          have her := Finset.card_erase_add_one hb_mem
          have himg : (incCand v).card ≤ ((H.neighborFinset v).erase b).card :=
            Finset.card_image_le.trans (Finset.card_le_card hsub_er)
          rw [← H.card_neighborFinset_eq_degree]; omega
        · have ha_mem : a ∈ H.neighborFinset v :=
            (H.mem_neighborFinset v a).mpr (hM.adj_of_mem heM).symm
          have hsub_er : (H.neighborFinset v).filter (fun z ↦ s(v, z) ∉ M) ⊆
              (H.neighborFinset v).erase a := fun z hz ↦ by
            obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_erase.mpr ⟨fun hza ↦ hz2 (hza ▸ Sym2.eq_swap ▸ heM), hz1⟩
          have her := Finset.card_erase_add_one ha_mem
          have himg : (incCand v).card ≤ ((H.neighborFinset v).erase a).card :=
            Finset.card_image_le.trans (Finset.card_le_card hsub_er)
          rw [← H.card_neighborFinset_eq_degree]; omega
    have hsum_deg : N.card + VM.card ≤ ((sortedDegrees H).take (2 * M.card)).sum := by
      have h1 : N.card ≤ ∑ v ∈ VM, (incCand v).card :=
        (Finset.card_le_card hN_inc).trans Finset.card_biUnion_le
      have h2 : ∑ v ∈ VM, ((incCand v).card + 1) ≤ ∑ v ∈ VM, H.degree v :=
        Finset.sum_le_sum hinc_card
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one] at h2
      have h3 := sum_degree_le_sum_take_sortedDegrees H VM
      rw [hVM_card] at h3; omega
    have hK_le : M.card ≤ Fintype.card V / 2 := hM.card_le_half
    have hK_pos : 1 ≤ M.card := Finset.card_pos.mpr hMe
    have hK_mem : M.card ∈ Finset.Icc 1 (Fintype.card V / 2) := Finset.mem_Icc.mpr ⟨hK_pos, hK_le⟩
    have hpair_eq := sum_range_pair_sortedDegrees_eq_take (sortedDegrees H) (K := M.card)
      (by rw [length_sortedDegrees]; omega)
    have hterm : (N.card : ℤ) ≤ stepGainTerm H M.card := by
      rw [stepGainTerm, le_min_iff, hpair_eq]
      exact ⟨by omega, hbound_edge⟩
    have hsup : stepGainTerm H M.card ≤ stepGainBound H := by
      rw [stepGainBound_def]
      split_ifs with h_icc
      · exact Finset.le_sup' (stepGainTerm H) hK_mem
      · exact absurd ⟨M.card, hK_mem⟩ h_icc
    rw [← hN_card]
    exact (hterm.trans hsup).trans (le_max_right 0 _)
  · have hM0 : M = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMe
    subst hM0
    have hf : f.trans (matchingPerm (∅ : Finset (Sym2 V))) = f := by ext q; simp
    rw [hf, newlySatConnections_self]
    exact le_max_left 0 _

theorem card_newlySatConnections_le_stepGainBoundNat {V Q : Type*} [Fintype V] [DecidableEq V]
    [Fintype Q] {H : SimpleGraph V} [DecidableRel H.Adj] (A : SimpleGraph Q)
    [DecidableRel A.Adj] (f : Q ≃ V) {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    (newlySatConnections H A f (f.trans (matchingPerm M))).card ≤ stepGainBoundNat H := by
  have hz := card_newlySatConnections_le_stepGainBound A f hM
  rw [stepGainBoundNat_def]; omega

private theorem sum_map_const {α : Type*} (c : ℕ) (L : List α) :
    (L.map fun _ ↦ c).sum = c * L.length := by
  induction L with
  | nil => simp
  | cons _ L' ih => rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

/-- Division-free step lower bound in `ℕ` for every TMP solution `S : Solution H A`:
`|E(A)| ≤ |E(H)| + stepGainBoundNat H * S.numSteps`. -/
theorem card_edgeFinset_le_add_stepGainBoundNat_mul_numSteps {V Q : Type*} [Fintype V]
    [Fintype Q] {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} [DecidableRel A.Adj] (S : Solution H A) :
    A.edgeFinset.card ≤ H.edgeFinset.card + stepGainBoundNat H * S.numSteps := by
  classical
  rw [S.numSteps_def, ← sum_map_const]
  exact card_edgeFinset_le_add_sum_of_step_bound
    (fun M hM f ↦ card_newlySatConnections_le_stepGainBoundNat A f hM) S

/-- Division-free step lower bound in `ℤ` for every TMP solution `S : Solution H A`:
`|E(A)| ≤ |E(H)| + max 0 (stepGainBound H) * S.numSteps`. -/
theorem card_edgeFinset_le_add_stepGainBound_mul_numSteps {V Q : Type*} [Fintype V]
    [Fintype Q] {H : SimpleGraph V} [DecidableRel H.Adj]
    {A : SimpleGraph Q} [DecidableRel A.Adj] (S : Solution H A) :
    (A.edgeFinset.card : ℤ) ≤
      (H.edgeFinset.card : ℤ) + max 0 (stepGainBound H) * (S.numSteps : ℤ) := by
  have hnat := card_edgeFinset_le_add_stepGainBoundNat_mul_numSteps S
  have hcast : ((stepGainBoundNat H : ℤ)) = max 0 (stepGainBound H) := by
    rw [stepGainBoundNat_def]; omega
  have hz : (A.edgeFinset.card : ℤ) ≤
      (H.edgeFinset.card : ℤ) + (stepGainBoundNat H : ℤ) * (S.numSteps : ℤ) := by
    exact_mod_cast hnat
  rwa [hcast] at hz

/-- Guarded real division lower bound on `S.numSteps` when `0 < stepGainBound H`:
`(|E(A)| - |E(H)|) / D(H) ≤ S.numSteps`. -/
theorem div_stepGainBound_le_numSteps {V Q : Type*} [Fintype V] [Fintype Q]
    {H : SimpleGraph V} [DecidableRel H.Adj] {A : SimpleGraph Q} [DecidableRel A.Adj]
    (hpos : 0 < stepGainBound H) (S : Solution H A) :
    ((A.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) / (stepGainBound H : ℝ) ≤
      (S.numSteps : ℝ) := by
  have hposR : (0 : ℝ) < (stepGainBound H : ℝ) := Int.cast_pos.mpr hpos
  rw [div_le_iff₀ hposR]
  have hz := card_edgeFinset_le_add_stepGainBound_mul_numSteps S
  rw [max_eq_right (le_of_lt hpos)] at hz
  have hR : (A.edgeFinset.card : ℝ) ≤
      (H.edgeFinset.card : ℝ) + (stepGainBound H : ℝ) * (S.numSteps : ℝ) := by exact_mod_cast hz
  linarith

/-- Guarded real division lower bound on `MT(H, A)` when `0 < stepGainBound H` and a solution
exists: `(|E(A)| - |E(H)|) / D(H) ≤ (minSteps H A).toNat`. -/
theorem div_stepGainBound_le_minSteps {V Q : Type*} [Fintype V] [Fintype Q]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : SimpleGraph Q) [DecidableRel A.Adj]
    (hpos : 0 < stepGainBound H) (h : Nonempty (Solution H A)) :
    ((A.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) / (stepGainBound H : ℝ) ≤
      ((minSteps H A).toNat : ℝ) := by
  obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps h
  have htoNat : (minSteps H A).toNat = S.numSteps := by rw [← hS, ENat.toNat_natCast]
  rw [htoNat]; exact div_stepGainBound_le_numSteps hpos S

end LowerStepBound

/-! ### Step Lower Bounds for Trees, the `n = 2` Counterexample, and the Tree Conjecture -/

section TreeStepBoundsAndConjecture

/-- Sharp linear step lower bound for finite trees against complete graphs: for every finite tree
`H : SimpleGraph V` with `Fintype.card V ≠ 2` and `Fintype.card Q = Fintype.card V`,
`(|V| - 1) / 2 ≤ MT(H, K_n)`. -/
theorem half_card_sub_one_le_minSteps_tree {V Q : Type*} [Fintype V] [Fintype Q]
    (H : SimpleGraph V) (hT : H.IsTree) (hne2 : Fintype.card V ≠ 2)
    (hcard : Fintype.card Q = Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) / 2 ≤ ((minSteps H (⊤ : SimpleGraph Q)).toNat : ℝ) := by
  classical
  set n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
    have hnonneg : (0 : ℝ) ≤ ((minSteps H (⊤ : SimpleGraph Q)).toNat : ℝ) := Nat.cast_nonneg _
    linarith
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨S₀, _, _⟩ := exists_solution_quad_upper_bound H (⊤ : SimpleGraph Q) hT.connected hcard
    obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps ⟨S₀⟩
    have htoNat : (minSteps H (⊤ : SimpleGraph Q)).toNat = S.numSteps := by
      rw [← hS, ENat.toNat_natCast]
    rw [htoNat]
    have hH_edges : H.edgeFinset.card + 1 = n := hT.card_edgeFinset
    have hD_le : stepGainBound H ≤ (n : ℤ) - 2 := by
      have hne_icc : (Finset.Icc 1 (n / 2)).Nonempty :=
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      rw [stepGainBound_def]
      split_ifs with h_icc
      · rw [Finset.sup'_le_iff]
        intro K hK
        have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hK).1
        have hmin : stepGainTerm H K ≤ (H.edgeFinset.card : ℤ) - (K : ℤ) := min_le_right _ _
        omega
      · exact absurd hne_icc h_icc
    have hD_nat : stepGainBoundNat H ≤ n - 2 := by rw [stepGainBoundNat_def]; omega
    have hstep := card_edgeFinset_le_add_stepGainBoundNat_mul_numSteps S
    have hmul : stepGainBoundNat H * S.numSteps ≤ (n - 2) * S.numSteps :=
      Nat.mul_le_mul_right _ hD_nat
    have h2K : 2 * (⊤ : SimpleGraph Q).edgeFinset.card = n * (n - 1) := by
      rw [two_mul_card_edgeFinset_top, hcard]
    have hcomb_nat : n * (n - 1) ≤ 2 * (n - 1) + 2 * ((n - 2) * S.numSteps) := by omega
    have hcast : (((n * (n - 1) : ℕ) : ℝ)) ≤
        (((2 * (n - 1) + 2 * ((n - 2) * S.numSteps) : ℕ) : ℝ)) := Nat.cast_le.mpr hcomb_nat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
    nlinarith

/-- Genuine-carrier counterexample to the unguarded `n = 2` case of the `(n - 1) / 2` tree step
bound: `SimpleGraph.pathGraph 2` is a 2-vertex tree satisfying
`MT(P_2, K_2) = 0 < 1 / 2 = (2 - 1) / 2`. -/
theorem pathGraph_two_tree_step_bound_counterexample :
    (SimpleGraph.pathGraph 2).IsTree ∧
      Fintype.card (Fin 2) = 2 ∧
      (((minSteps (SimpleGraph.pathGraph 2) (⊤ : SimpleGraph (Fin 2))).toNat : ℝ) <
        ((Fintype.card (Fin 2) : ℝ) - 1) / 2) := by
  refine ⟨SimpleGraph.isTree_pathGraph_add_one 1, Fintype.card_fin 2, ?_⟩
  have hzero : minSteps (SimpleGraph.pathGraph 2) (⊤ : SimpleGraph (Fin 2)) = 0 :=
    (minSteps_eq_zero_iff_isContained (SimpleGraph.pathGraph 2) (⊤ : SimpleGraph (Fin 2))
      rfl).mpr (by rw [SimpleGraph.pathGraph_two_eq_top]; exact SimpleGraph.Iso.refl.isContained)
  rw [hzero, Fintype.card_fin]
  norm_num

/-- Unconditional `Ω(n)` step lower bound across every `n`-vertex family of trees against
`K_n`. -/
theorem linear_isBigO_minSteps_tree_family {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (H : ∀ n, SimpleGraph (V n)) (hV : ∀ n, Fintype.card (V n) = n)
    (hQ : ∀ n, Fintype.card (Q n) = n) (hT : ∀ n, 1 ≤ n → (H n).IsTree) :
    (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  have hle := half_card_sub_one_le_minSteps_tree (H n) (hT n (by omega))
    (by rw [hV n]; omega) ((hQ n).trans (hV n).symm)
  rw [hV n] at hle
  have hnR : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [Real.norm_natCast, Real.norm_natCast]; linarith

/-- Open conjecture that `MT(H_n, K_n) ∈ Θ(n)` holds for every family of trees
`(H_{n+1})_{n ∈ ℕ}` on `n + 1` vertices. -/
def treeStepsThetaConjecture : Prop :=
  ∀ H : ∀ n : ℕ, SimpleGraph (Fin (n + 1)),
    (∀ n, (H n).IsTree) →
      (fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))

theorem treeStepsThetaConjecture_def :
    treeStepsThetaConjecture =
      (∀ H : ∀ n : ℕ, SimpleGraph (Fin (n + 1)),
        (∀ n, (H n).IsTree) →
          (fun n : ℕ ↦
            ((minSteps (H n) (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))) := by rfl

@[simp, grind =]
theorem treeStepsThetaConjecture_iff :
    treeStepsThetaConjecture ↔
      ∀ H : ∀ n : ℕ, SimpleGraph (Fin (n + 1)),
        (∀ n, (H n).IsTree) →
          (fun n : ℕ ↦
            ((minSteps (H n) (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) := by rfl

private theorem linear_succ_isBigO_minSteps_fin_tree
    (H : ∀ n : ℕ, SimpleGraph (Fin (n + 1))) (hT : ∀ n, (H n).IsTree) :
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hle := half_card_sub_one_le_minSteps_tree (H n) (hT n)
    (by simp; omega) rfl
  simp only [Fintype.card_fin] at hle
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [Real.norm_natCast, Real.norm_natCast]
  push_cast at hle ⊢; linarith

/-- Equivalence of `treeStepsThetaConjecture` with the `O(n + 1)` upper-bound half alone, since
the `Ω(n + 1)` lower-bound half holds unconditionally for all tree families. -/
theorem treeStepsThetaConjecture_iff_isBigO :
    treeStepsThetaConjecture ↔
      ∀ H : ∀ n : ℕ, SimpleGraph (Fin (n + 1)),
        (∀ n, (H n).IsTree) →
          (fun n : ℕ ↦
            ((minSteps (H n) (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) :=
  ⟨fun h H hT ↦ (h H hT).1, fun h H hT ↦ ⟨h H hT, linear_succ_isBigO_minSteps_fin_tree H hT⟩⟩

/-- Conditional application of `treeStepsThetaConjecture` to any `Type*`-valued `n`-vertex family
of trees `(H n)_{n ≥ 1}` against `K_n`. -/
theorem treeStepsThetaConjecture_apply_family {V Q : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
    (hConj : treeStepsThetaConjecture) (H : ∀ n, SimpleGraph (V n))
    (hV : ∀ n, Fintype.card (V n) = n) (hQ : ∀ n, Fintype.card (Q n) = n)
    (hT : ∀ n, 1 ≤ n → (H n).IsTree) :
    (fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨?_, linear_isBigO_minSteps_tree_family H hV hQ hT⟩
  let eV : ∀ n, Fin (n + 1) ≃ V (n + 1) := fun n ↦
    Fintype.equivOfCardEq ((Fintype.card_fin (n + 1)).trans (hV (n + 1)).symm)
  let eQ : ∀ n, Fin (n + 1) ≃ Q (n + 1) := fun n ↦
    Fintype.equivOfCardEq ((Fintype.card_fin (n + 1)).trans (hQ (n + 1)).symm)
  let H' : ∀ n, SimpleGraph (Fin (n + 1)) := fun n ↦ (H (n + 1)).comap (eV n)
  have hIsoH : ∀ n, H' n ≃g H (n + 1) := fun n ↦ SimpleGraph.Iso.comap (eV n) (H (n + 1))
  have hIsoQ : ∀ n, (⊤ : SimpleGraph (Fin (n + 1))) ≃g (⊤ : SimpleGraph (Q (n + 1))) :=
    fun n ↦ { toEquiv := eQ n, map_rel_iff' := by simp }
  have hT' : ∀ n, (H' n).IsTree := fun n ↦ (hIsoH n).isTree_iff.mpr (hT (n + 1) (Nat.succ_pos n))
  obtain ⟨c, hc⟩ := (hConj H' hT').1.bound
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  refine Asymptotics.IsBigO.of_bound c (Filter.eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk := hN k (by omega)
  rwa [minSteps_congr (hIsoH k) (hIsoQ k)] at hk

/-- Universe-polymorphic equivalence of `treeStepsThetaConjecture` with the `Θ(n)` statement
across all `Type u`-valued `n`-vertex tree families. -/
theorem treeStepsThetaConjecture_iff_forall_type.{u} :
    treeStepsThetaConjecture ↔
      ∀ (V Q : ℕ → Type u) [∀ n, Fintype (V n)] [∀ n, Fintype (Q n)]
        (H : ∀ n, SimpleGraph (V n)),
        (∀ n, Fintype.card (V n) = n) → (∀ n, Fintype.card (Q n) = n) →
        (∀ n, 1 ≤ n → (H n).IsTree) →
          (fun n : ℕ ↦ ((minSteps (H n) (⊤ : SimpleGraph (Q n))).toNat : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨fun hConj V Q _ _ H hV hQ hT ↦ treeStepsThetaConjecture_apply_family hConj H hV hQ hT,
    fun hAll ↦ treeStepsThetaConjecture_iff_isBigO.mpr fun H hT ↦ ?_⟩
  let V : ℕ → Type u := fun n ↦ ULift (Fin n)
  let H_u : ∀ n, SimpleGraph (V n) := fun n ↦
    match n with
    | 0 => ⊥
    | k + 1 => (H k).comap Equiv.ulift.toEmbedding
  have hV : ∀ n, Fintype.card (V n) = n := fun n ↦ by simp [V]
  have hIso : ∀ k, H_u (k + 1) ≃g H k := fun k ↦ SimpleGraph.Iso.comap Equiv.ulift (H k)
  have hIsoTop : ∀ k, (⊤ : SimpleGraph (V (k + 1))) ≃g (⊤ : SimpleGraph (Fin (k + 1))) :=
    fun _ ↦ { toEquiv := Equiv.ulift, map_rel_iff' := by simp }
  have hTu : ∀ n, 1 ≤ n → (H_u n).IsTree := by
    rintro (_ | k) hn
    · omega
    · exact (hIso k).isTree_iff.mpr (hT k)
  obtain ⟨c, hc⟩ := (hAll V V H_u hV hV hTu).1.bound
  rw [Filter.eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc
  refine Asymptotics.IsBigO.of_bound c (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hk' := hN (k + 1) (by omega)
  rwa [minSteps_congr (hIso k) (hIsoTop k)] at hk'

/-- Unconditional verification of the `Θ(n)` tree-step law on the star-tree family
`K_{1, n}` (`SimpleGraph.starGraph (0 : Fin (n + 1))`). -/
theorem minSteps_starGraph_isTheta_linear :
    (∀ n : ℕ, (SimpleGraph.starGraph (0 : Fin (n + 1))).IsTree) ∧
      ((fun n : ℕ ↦
        ((minSteps (SimpleGraph.starGraph (0 : Fin (n + 1)))
          (⊤ : SimpleGraph (Fin (n + 1)))).toNat : ℝ)) =Θ[Filter.atTop]
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) := by
  have hT : ∀ n : ℕ, (SimpleGraph.starGraph (0 : Fin (n + 1))).IsTree :=
    fun n ↦ SimpleGraph.isTree_starGraph (0 : Fin (n + 1))
  refine ⟨hT, ?_, linear_succ_isBigO_minSteps_fin_tree _ hT⟩
  refine Asymptotics.IsBigO.of_bound' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hexact := minSteps_starGraph_fin (n := n + 1) (by omega)
  have hzero : (⟨0, Nat.zero_lt_of_lt (by omega : 2 ≤ n + 1)⟩ : Fin (n + 1)) = 0 := rfl
  rw [hzero] at hexact
  rw [hexact, ENat.toNat_natCast, Real.norm_natCast, Real.norm_natCast]
  exact Nat.cast_le.mpr (by omega)

end TreeStepBoundsAndConjecture

end Papers.arxiv_2507_12199
