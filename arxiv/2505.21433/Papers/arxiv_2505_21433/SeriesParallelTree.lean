module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21433.RoundingAlgorithm
public import Papers.arxiv_2505_21433.SeriesParallelDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Emek–Peleg `Construct_Tree` Algorithm and Spanning-Tree Invariants (Section 5)

This module formalizes Emek and Peleg's recursive spanning-tree algorithm `Construct_Tree`
(`main.tex:675-683`) on series-parallel composition traces and proves its core invariants for
Mallek and Simonov, *Optimal Approximations for the Requirement Cut Problem on Sparse Graph
Classes* (`arXiv:2505.21433`):

- `uniformFinsetPMF` and `depPiPMF`: finite uniform and dependent product `PMF` constructions with
  expectation identities.
- `constructTree`: exact implementation of Emek–Peleg `Construct_Tree` (`main.tex:675-683`).
- `edgeOverlap`, `edgeOffPath`, `edgeOverlap_add_edgeOffPath`: overlap and off-path decomposition
  of every leaf edge's unique tree path against the `(src, dst)`-path.
- `constructTree_support_spec`, `constructTree_isTree`, `constructTree_dist_src_dst`: every tree
  in the support of `constructTree T` is a spanning tree of `baseGraph T` with `(src, dst)`
  distance equal to `T.spDist`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section FinitePMFHelpers

/-- Uniform `PMF` on a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  ⟨fun a ↦ if a ∈ s then ((s.card : ENNReal))⁻¹ else 0, by
    have hcard_ne0 : (s.card : ENNReal) ≠ 0 := by
      exact_mod_cast hs.card_pos.ne'
    have hcard_ne_top : (s.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top s.card
    have hsum : (∑ a ∈ s, if a ∈ s then ((s.card : ENNReal))⁻¹ else 0) = 1 := by
      have hconst : (∑ a ∈ s, if a ∈ s then ((s.card : ENNReal))⁻¹ else 0) =
          ∑ _a ∈ s, ((s.card : ENNReal))⁻¹ :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hcard_ne0 hcard_ne_top]
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero fun a ha ↦ by simp [ha]⟩

/-- Support characterization of `uniformFinsetPMF`. -/
theorem mem_support_uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (a : α) :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [PMF.mem_support_iff]
  change (if a ∈ s then ((s.card : ENNReal))⁻¹ else 0) ≠ 0 ↔ a ∈ s
  by_cases ha : a ∈ s
  · simp only [ha, ↓reduceIte, iff_true, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.natCast_ne_top s.card
  · simp [ha]

/-- Dependent finite product `PMF` over `Fin k`. -/
noncomputable def depPiPMF {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  ⟨fun x ↦ ∏ i : Fin k, p i (x i), by
    have hsum : (∑ x : ∀ i, α i, ∏ i : Fin k, p i (x i)) = 1 := by
      rw [← Fintype.prod_sum (f := fun i a ↦ p i a)]
      have heach : ∀ i : Fin k, ∑ a : α i, p i a = 1 := fun i ↦ by
        simpa [tsum_fintype] using (p i).tsum_coe
      simp_rw [heach]
      exact Finset.prod_const_one
    exact hsum ▸ hasSum_fintype _⟩

/-- Support characterization of `depPiPMF`. -/
theorem mem_support_depPiPMF {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    x ∈ (depPiPMF p).support ↔ ∀ i : Fin k, x i ∈ (p i).support := by
  simp only [PMF.mem_support_iff]
  change (∏ i : Fin k, p i (x i)) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  simp

/-- Expectation under `PMF.pure a` evaluates `f a`. -/
theorem pmfExpect_pure {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  rw [pmfExpect_eq_sum]
  have hterm : ∀ x : α, (PMF.pure a x).toReal * f x = if x = a then f a else 0 := by
    intro x
    rw [PMF.pure_apply]
    by_cases h : x = a
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-- Expectation depends only on values on the support of `p`. -/
theorem pmfExpect_congr_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a = g a) :
    pmfExpect p f = pmfExpect p g := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Monotonicity of expectation on the support of `p`. -/
theorem pmfExpect_mono_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    pmfExpect p f ≤ pmfExpect p g := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Additivity of `pmfExpect`. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    pmfExpect p (fun a ↦ f a + g a) = pmfExpect p f + pmfExpect p g := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, pmfExpect_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Scalar multiplication law for `pmfExpect`. -/
theorem pmfExpect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect p (fun a ↦ c * f a) = c * pmfExpect p f := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Tower law (expectation under `PMF.bind`). -/
theorem pmfExpect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → PMF β)
    (g : β → ℝ) :
    pmfExpect (p.bind f) g = pmfExpect p (fun a ↦ pmfExpect (f a) g) := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  have hmass : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)]
    apply Finset.sum_congr rfl
    intro a _
    exact ENNReal.toReal_mul
  simp_rw [hmass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [pmfExpect_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Pushforward law (expectation under `PMF.map`). -/
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (g : β → ℝ) :
    pmfExpect (p.map f) g = pmfExpect p (fun a ↦ g (f a)) := by
  rw [PMF.map, pmfExpect_bind]
  apply pmfExpect_congr_support
  intro a _
  exact pmfExpect_pure (f a) g

/-- Expectation under `uniformFinsetPMF` is the arithmetic mean over `s`. -/
theorem pmfExpect_uniformFinsetPMF {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) :
    pmfExpect (uniformFinsetPMF s hs) f = (∑ a ∈ s, f a) / (s.card : ℝ) := by
  rw [pmfExpect_eq_sum]
  have hterm : ∀ a : α,
      (uniformFinsetPMF s hs a).toReal * f a =
        if a ∈ s then f a / (s.card : ℝ) else 0 := by
    intro a
    change (if a ∈ s then ((s.card : ENNReal))⁻¹ else 0).toReal * f a = _
    by_cases ha : a ∈ s
    · simp only [ha, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
    · simp [ha]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_div]

/-- Marginalization of a single-coordinate expectation under `depPiPMF`. -/
theorem pmfExpect_depPiPMF_coord {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (i₀ : Fin k) (g : α i₀ → ℝ) :
    pmfExpect (depPiPMF p) (fun x ↦ g (x i₀)) = pmfExpect (p i₀) g := by
  classical
  rw [pmfExpect_eq_sum]
  let factor : (i : Fin k) → α i → ℝ := fun i a ↦
    if h : i = i₀ then (p i a).toReal * g (h ▸ a) else (p i a).toReal
  have hprod : ∀ x : ∀ i, α i,
      (depPiPMF p x).toReal * g (x i₀) = ∏ i : Fin k, factor i (x i) := by
    intro x
    change (∏ i : Fin k, p i (x i)).toReal * g (x i₀) = _
    rw [ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (p i (x i)).toReal) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ factor i (x i)) (Finset.mem_univ i₀)]
    have hfactor_i₀ : factor i₀ (x i₀) = (p i₀ (x i₀)).toReal * g (x i₀) := by
      simp [factor]
    have hrest :
        ∏ i ∈ Finset.univ.erase i₀, factor i (x i) =
          ∏ i ∈ Finset.univ.erase i₀, (p i (x i)).toReal := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [factor, hne]
    rw [hfactor_i₀, hrest]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum (f := factor)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ a : α i, factor i a) (Finset.mem_univ i₀)]
  have hsum_i₀ : ∑ a : α i₀, factor i₀ a = pmfExpect (p i₀) g := by
    rw [pmfExpect_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [factor]
  have hsum_other : ∀ i ∈ Finset.univ.erase i₀, ∑ a : α i, factor i a = 1 := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have h1 : ∑ a : α i, factor i a = ∑ a : α i, (p i a).toReal :=
      Finset.sum_congr rfl fun a _ ↦ by simp [factor, hne]
    rw [h1, ← ENNReal.toReal_sum fun a _ ↦ (p i).apply_ne_top a]
    have htot : (∑ a : α i, p i a) = 1 := by simpa [tsum_fintype] using (p i).tsum_coe
    rw [htot, ENNReal.toReal_one]
  rw [hsum_i₀, Finset.prod_eq_one hsum_other, mul_one]

end FinitePMFHelpers

section ConstructTreeAlgorithm

/-- Deterministic choice of a shortest `(src, dst)`-path child in a parallel node. -/
noncomputable def shortestChild (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) : Fin k :=
  Classical.choose (SPTrace.exists_spDist_parallel_eq k hk cs)

/-- `shortestChild` attains the minimum `spDist` of a parallel node. -/
theorem shortestChild_spDist (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    (cs (shortestChild k hk cs)).spDist = (SPTrace.parallel k hk cs).spDist :=
  Classical.choose_spec (SPTrace.exists_spDist_parallel_eq k hk cs)

/-- Leaves of `T` lying on the unique `(src T, dst T)`-path of `keptGraph T F` (when `keptGraph T F`
is a tree; empty otherwise). -/
noncomputable def srcDstLeaves (T : SPTrace) (F : Leaf T → Bool) : Finset (Leaf T) := by
  classical
  exact if h : (keptGraph T F).IsTree then
    Finset.univ.filter fun e : Leaf T ↦
      F e = true ∧ leafEdge T e ∈ treePathEdgeSet h (src T) (dst T)
  else ∅

/-- Single-child modification step in a parallel composition of Emek–Peleg's `Construct_Tree`
(`main.tex:682`): keep the shortest child untouched, and for every other child delete one leaf
chosen uniformly at random from its unique `(src, dst)`-path. -/
noncomputable def parallelChildStep (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) (i : Fin k)
    (F : Leaf (cs i) → Bool) : PMF (Leaf (cs i) → Bool) :=
  if i = shortestChild k hk cs then
    PMF.pure F
  else
    if hs : (srcDstLeaves (cs i) F).Nonempty then
      (uniformFinsetPMF (srcDstLeaves (cs i) F) hs).map fun e_del e ↦
        if e = e_del then false else F e
    else
      PMF.pure F

/-- **Emek–Peleg `Construct_Tree` Algorithm** (`main.tex:675-683`): recursively samples a random
spanning tree `F : Leaf T → Bool` of the series-parallel graph represented by composition trace
`T`. -/
noncomputable def constructTree : (T : SPTrace) → PMF (Leaf T → Bool)
  | .edge => PMF.pure (fun _ ↦ true)
  | .series _ _ cs =>
      (depPiPMF fun i ↦ constructTree (cs i)).map fun fs ⟨i, e⟩ ↦ fs i e
  | .parallel k hk cs =>
      (depPiPMF fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)).map
        fun fs ⟨i, e⟩ ↦ fs i e

/-- Equation lemma for `constructTree` at `.edge`. -/
theorem constructTree_edge : constructTree .edge = PMF.pure (fun _ ↦ true) := by rfl

/-- Equation lemma for `constructTree` at `.series`. -/
theorem constructTree_series (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    constructTree (.series k hk cs) =
      (depPiPMF fun i ↦ constructTree (cs i)).map fun fs ⟨i, e⟩ ↦ fs i e := by rfl

/-- Equation lemma for `constructTree` at `.parallel`. -/
theorem constructTree_parallel (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace) :
    constructTree (.parallel k hk cs) =
      (depPiPMF fun i ↦ (constructTree (cs i)).bind (parallelChildStep k hk cs i)).map
        fun fs ⟨i, e⟩ ↦ fs i e := by rfl

/-- Membership characterization for `srcDstLeaves` on a tree. -/
theorem mem_srcDstLeaves_iff {T : SPTrace} {F : Leaf T → Bool} (h : (keptGraph T F).IsTree)
    (e : Leaf T) :
    e ∈ srcDstLeaves T F ↔
      F e = true ∧ leafEdge T e ∈ treePathEdgeSet h (src T) (dst T) := by
  classical
  unfold srcDstLeaves
  simp only [h, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `parallelChildStep` keeps the shortest child untouched. -/
theorem parallelChildStep_shortest (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    (F : Leaf (cs (shortestChild k hk cs)) → Bool) :
    parallelChildStep k hk cs (shortestChild k hk cs) F = PMF.pure F := by
  unfold parallelChildStep
  simp

/-- `parallelChildStep` deletes a uniform `(src, dst)`-path leaf on non-shortest children. -/
theorem parallelChildStep_other (k : ℕ) (hk : 2 ≤ k) (cs : Fin k → SPTrace)
    {j : Fin k} (hj : j ≠ shortestChild k hk cs) (F : Leaf (cs j) → Bool)
    (hs : (srcDstLeaves (cs j) F).Nonempty) :
    parallelChildStep k hk cs j F =
      (uniformFinsetPMF (srcDstLeaves (cs j) F) hs).map fun e_del e ↦
        if e = e_del then false else F e := by
  unfold parallelChildStep
  simp [hj, hs]

/-- Number of edges on the unique `(u_e, v_e)`-path of `keptGraph T F` that lie on the unique
`(src T, dst T)`-path (zero if `keptGraph T F` is not a tree). -/
noncomputable def edgeOverlap (T : SPTrace) (F : Leaf T → Bool) (e : Leaf T) : ℕ := by
  classical
  exact if h : (keptGraph T F).IsTree then
    (treePathEdgeSet h (endpoints T e).1 (endpoints T e).2 ∩
      treePathEdgeSet h (src T) (dst T)).card
  else 0

/-- Evaluation of `edgeOverlap` when `keptGraph T F` is a tree. -/
theorem edgeOverlap_of_isTree {T : SPTrace} {F : Leaf T → Bool}
    (h : (keptGraph T F).IsTree) (e : Leaf T) :
    edgeOverlap T F e =
      (treePathEdgeSet h (endpoints T e).1 (endpoints T e).2 ∩
        treePathEdgeSet h (src T) (dst T)).card := by
  classical
  unfold edgeOverlap
  simp only [h, ↓reduceDIte]

/-- Number of edges on the unique `(u_e, v_e)`-path of `keptGraph T F` that do not lie on the unique
`(src T, dst T)`-path (zero if `keptGraph T F` is not a tree). -/
noncomputable def edgeOffPath (T : SPTrace) (F : Leaf T → Bool) (e : Leaf T) : ℕ := by
  classical
  exact if h : (keptGraph T F).IsTree then
    (treePathEdgeSet h (endpoints T e).1 (endpoints T e).2 \
      treePathEdgeSet h (src T) (dst T)).card
  else 0

/-- Evaluation of `edgeOffPath` when `keptGraph T F` is a tree. -/
theorem edgeOffPath_of_isTree {T : SPTrace} {F : Leaf T → Bool}
    (h : (keptGraph T F).IsTree) (e : Leaf T) :
    edgeOffPath T F e =
      (treePathEdgeSet h (endpoints T e).1 (endpoints T e).2 \
        treePathEdgeSet h (src T) (dst T)).card := by
  classical
  unfold edgeOffPath
  simp only [h, ↓reduceDIte]

/-- On any spanning tree `F`, `edgeOverlap + edgeOffPath` equals the tree distance between the
endpoints of `e`. -/
theorem edgeOverlap_add_edgeOffPath {T : SPTrace} {F : Leaf T → Bool}
    (h : (keptGraph T F).IsTree) (e : Leaf T) :
    edgeOverlap T F e + edgeOffPath T F e =
      (keptGraph T F).dist (endpoints T e).1 (endpoints T e).2 := by
  rw [edgeOverlap_of_isTree h, edgeOffPath_of_isTree h, Finset.card_inter_add_card_sdiff,
    card_treePathEdgeSet_eq_dist]

end ConstructTreeAlgorithm

section TreeInvariantsAndPathUpdates

/-- When `leafEdge T` is injective on kept leaves, the edge count of `keptGraph T F` equals the
number of kept leaves. -/
private lemma card_edgeFinset_keptGraph_of_injOn {T : SPTrace} {F : Leaf T → Bool}
    [DecidableRel (keptGraph T F).Adj]
    (hInj : Set.InjOn (leafEdge T) {e : Leaf T | F e = true}) :
    (keptGraph T F).edgeFinset.card = (Finset.univ.filter fun e : Leaf T ↦ F e = true).card := by
  have himg : (keptGraph T F).edgeFinset =
      (Finset.univ.filter fun e : Leaf T ↦ F e = true).image (leafEdge T) := by
    ext ed
    induction ed using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, keptGraph_adj, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [himg, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
  exact hInj he₁.2 he₂.2 heq

/-- Deleting one kept leaf `e_del` under injectivity produces `deleteEdges {leafEdge T e_del}`. -/
theorem keptGraph_update_false_eq_deleteEdges {T : SPTrace} {F : Leaf T → Bool}
    (hInj : Set.InjOn (leafEdge T) {e : Leaf T | F e = true})
    {e_del : Leaf T} (hdel : F e_del = true) :
    keptGraph T (fun e ↦ if e = e_del then false else F e) =
      (keptGraph T F).deleteEdges {leafEdge T e_del} := by
  ext u v
  rw [keptGraph_adj, SimpleGraph.deleteEdges_adj, keptGraph_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, hFe, heq⟩
    by_cases h : e = e_del
    · simp [h] at hFe
    · simp only [h, ↓reduceIte] at hFe
      refine ⟨⟨e, hFe, heq⟩, ?_⟩
      intro hEq
      exact h (hInj hFe hdel (heq.trans hEq))
  · rintro ⟨⟨e, hFe, heq⟩, hne⟩
    have h : e ≠ e_del := by
      intro hEq
      subst hEq
      exact hne heq.symm
    exact ⟨e, by simp [h, hFe], heq⟩

/-- Under a spanning tree `F`, `srcDstLeaves T F` maps onto `treePathEdgeSet h (src T) (dst T)`. -/
theorem image_leafEdge_srcDstLeaves {T : SPTrace} {F : Leaf T → Bool}
    (hTree : (keptGraph T F).IsTree) :
    (srcDstLeaves T F).image (leafEdge T) = treePathEdgeSet hTree (src T) (dst T) := by
  classical
  ext ed
  unfold srcDstLeaves
  simp only [hTree, ↓reduceDIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨_, hmem⟩, rfl⟩
    exact hmem
  · intro hmem
    have hed : ed ∈ (keptGraph T F).edgeSet := treePathEdgeSet_subset_edgeSet hTree _ _ hmem
    induction ed using Sym2.ind with
    | _ u v =>
      obtain ⟨e, hFe, heq⟩ := (keptGraph_adj T F u v).mp hed
      exact ⟨e, ⟨hFe, heq.symm ▸ hmem⟩, heq⟩

/-- Under injectivity on kept leaves, `(srcDstLeaves T F).card = (keptGraph T F).dist src dst`. -/
theorem card_srcDstLeaves_eq_dist {T : SPTrace} {F : Leaf T → Bool}
    (hInj : Set.InjOn (leafEdge T) {e : Leaf T | F e = true})
    (hTree : (keptGraph T F).IsTree) :
    (srcDstLeaves T F).card = (keptGraph T F).dist (src T) (dst T) := by
  classical
  rw [← card_treePathEdgeSet_eq_dist hTree, ← image_leafEdge_srcDstLeaves hTree]
  symm
  apply Finset.card_image_of_injOn
  intro e₁ he₁ e₂ he₂ heq
  unfold srcDstLeaves at he₁ he₂
  simp only [hTree, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and] at he₁ he₂
  exact hInj he₁.1 he₂.1 heq

/-- Mapping a path through an injective graph homomorphism preserves `treePathEdgeSet`. -/
theorem treePathEdgeSet_map_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree)
    (φ : G →g H) (hφ : Function.Injective φ) (u v : V) :
    treePathEdgeSet hH (φ u) (φ v) =
      (treePathEdgeSet hG u v).image (Sym2.map φ) := by
  let p := treeUniquePath hG u v
  have hp_map : (p.1.map φ).IsPath := p.2.map hφ
  rw [treePathEdgeSet_eq_of_isPath hH hp_map, treePathEdgeSet_eq_edges_toFinset]
  ext ed
  simp only [List.mem_toFinset, SimpleGraph.Walk.edges_map, List.mem_map, Finset.mem_image, p]

/-- Symmetric difference of disjoint finite sets equals their union. -/
theorem symmDiff_disjoint_union {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Disjoint A B) : symmDiff A B = A ∪ B := by
  ext x
  rw [Finset.mem_symmDiff, Finset.mem_union]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl ⟨hx, Finset.disjoint_left.mp h hx⟩
    · exact Or.inr ⟨hx, Finset.disjoint_right.mp h hx⟩

/-- **Core Structural Invariant of `constructTree`**: every `F ∈ (constructTree T).support` has
no parallel kept edges, yields a spanning tree `keptGraph T F`, and preserves the exact terminal
distance `(keptGraph T F).dist (src T) (dst T) = T.spDist`. -/
theorem constructTree_support_spec :
    ∀ (T : SPTrace) (F : Leaf T → Bool), F ∈ (constructTree T).support →
      Set.InjOn (leafEdge T) {e : Leaf T | F e = true} ∧
      (keptGraph T F).IsTree ∧
      (keptGraph T F).dist (src T) (dst T) = T.spDist
  | .edge, F, hF => by
      classical
      rw [constructTree, PMF.mem_support_pure_iff] at hF
      subst hF
      have hInj : Set.InjOn (leafEdge .edge) {e : Leaf .edge | true = true} := by
        intro e₁ _ e₂ _ _
        cases e₁; cases e₂; rfl
      have hadj_sd : (keptGraph .edge (fun _ ↦ true)).Adj (src .edge) (dst .edge) := by
        rw [keptGraph_adj]
        exact ⟨(), rfl, by rw [leafEdge_eq, endpoints_edge]⟩
      have hconn : (keptGraph .edge (fun _ ↦ true)).Connected := by
        refine ⟨fun u v ↦ ?_⟩
        rcases u with bu | eu <;> rcases v with bv | ev
        · cases bu <;> cases bv
          · exact SimpleGraph.Reachable.refl _
          · exact hadj_sd.reachable
          · exact hadj_sd.symm.reachable
          · exact SimpleGraph.Reachable.refl _
        · exact ev.elim
        · exact eu.elim
        · exact eu.elim
      have hcard : (keptGraph .edge (fun _ ↦ true)).edgeFinset.card + 1 =
          Fintype.card (SPVertex .edge) := by
        rw [card_edgeFinset_keptGraph_of_injOn hInj]
        change (Finset.univ.filter fun _ : Unit ↦ true = true).card + 1 =
          Fintype.card (Bool ⊕ Empty)
        simp
      have hTree : (keptGraph .edge (fun _ ↦ true)).IsTree :=
        isTree_of_connected_of_card_edgeFinset hconn hcard
      have hdist : (keptGraph .edge (fun _ ↦ true)).dist (src .edge) (dst .edge) =
          SPTrace.edge.spDist := by
        rw [← card_treePathEdgeSet_eq_dist hTree, SPTrace.spDist_edge]
        have hp : (SimpleGraph.Walk.cons hadj_sd SimpleGraph.Walk.nil).IsPath := by
          simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
            SimpleGraph.Walk.support_nil, List.mem_singleton, true_and]
          exact src_ne_dst .edge
        rw [treePathEdgeSet_eq_of_isPath hTree hp]
        simp
      exact ⟨hInj, hTree, hdist⟩
  | .series k hk cs, F, hF => by
      classical
      rw [constructTree, PMF.mem_support_map_iff] at hF
      obtain ⟨fs, hfs, rfl⟩ := hF
      rw [mem_support_depPiPMF] at hfs
      have hIH : ∀ i : Fin k,
          Set.InjOn (leafEdge (cs i)) {e : Leaf (cs i) | fs i e = true} ∧
          (keptGraph (cs i) (fs i)).IsTree ∧
          (keptGraph (cs i) (fs i)).dist (src (cs i)) (dst (cs i)) = (cs i).spDist :=
        fun i ↦ constructTree_support_spec (cs i) (fs i) (hfs i)
      let F' : Leaf (.series k hk cs) → Bool := fun ⟨i, e⟩ ↦ fs i e
      have hInj : Set.InjOn (leafEdge (.series k hk cs)) {e | F' e = true} := by
        rintro ⟨i₁, e₁⟩ h1 ⟨i₂, e₂⟩ h2 heq
        by_cases hij : i₁ = i₂
        · subst hij
          rw [leafEdge_eq, leafEdge_eq, endpoints_series, endpoints_series] at heq
          have heq' : leafEdge (cs i₁) e₁ = leafEdge (cs i₁) e₂ := by
            rw [leafEdge_eq, leafEdge_eq]
            apply Sym2.map.injective (seriesEmbed_injective k hk cs i₁)
            exact heq
          have he := (hIH i₁).1 h1 h2 heq'
          subst he; rfl
        · exfalso
          rw [leafEdge_eq, leafEdge_eq, endpoints_series, endpoints_series] at heq
          exact seriesEmbed_pair_ne hij (endpoints_ne (cs i₁) e₁) heq
      -- Homomorphism from each child `i` into the series graph.
      let hom (i : Fin k) :
          keptGraph (cs i) (fs i) →g keptGraph (.series k hk cs) F' :=
        ⟨seriesEmbed k hk cs i, by
          intro u v huv
          obtain ⟨e, hFe, heq⟩ := (keptGraph_adj (cs i) (fs i) u v).mp huv
          rw [keptGraph_adj]
          refine ⟨⟨i, e⟩, hFe, ?_⟩
          rw [leafEdge_eq, endpoints_series]
          rw [leafEdge_eq] at heq
          exact congrArg (Sym2.map (seriesEmbed k hk cs i)) heq⟩
      have hchain : ∀ m : ℕ, ∀ hm : m < k,
          (keptGraph (.series k hk cs) F').Reachable (src (.series k hk cs))
            (seriesEmbed k hk cs ⟨m, hm⟩ (src (cs ⟨m, hm⟩))) := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [seriesEmbed_src_zero]
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hchild : (keptGraph (.series k hk cs) F').Reachable
              (seriesEmbed k hk cs ⟨m, by omega⟩ (src (cs ⟨m, by omega⟩)))
              (seriesEmbed k hk cs ⟨m, by omega⟩ (dst (cs ⟨m, by omega⟩))) :=
            ((hIH ⟨m, by omega⟩).2.1.connected _ _).map (hom ⟨m, by omega⟩)
          rw [seriesEmbed_dst_eq_src_succ k hk cs m hm] at hchild
          exact hprev.trans hchild
      have hconn : (keptGraph (.series k hk cs) F').Connected := by
        have hsrc_all : ∀ v : SPVertex (.series k hk cs),
            (keptGraph (.series k hk cs) F').Reachable (src (.series k hk cs)) v := by
          intro v
          obtain ⟨i, u, rfl⟩ := seriesEmbed_surj_exists k hk cs v
          have hu : (keptGraph (.series k hk cs) F').Reachable
              (seriesEmbed k hk cs i (src (cs i))) (seriesEmbed k hk cs i u) :=
            ((hIH i).2.1.connected _ _).map (hom i)
          exact (hchain i.1 i.2).trans hu
        exact ⟨fun u v ↦ (hsrc_all u).symm.trans (hsrc_all v)⟩
      have hcard : (keptGraph (.series k hk cs) F').edgeFinset.card + 1 =
          Fintype.card (SPVertex (.series k hk cs)) := by
        rw [card_edgeFinset_keptGraph_of_injOn hInj, card_spVertex_series]
        have hpart :
            (Finset.univ.filter fun p : Leaf (.series k hk cs) ↦ F' p = true).card =
              ∑ i : Fin k, (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card := by
          have hbij : (Finset.univ.filter fun p : Leaf (.series k hk cs) ↦ F' p = true) =
              Finset.univ.sigma fun i : Fin k ↦
                Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true := by
            ext ⟨i, e⟩
            simp [F']
          rw [hbij, Finset.card_sigma]
        rw [hpart]
        have heach : ∀ i : Fin k,
            (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card =
              Fintype.card (SPVertex (cs i)) - 1 := by
          intro i
          rw [← card_edgeFinset_keptGraph_of_injOn (hIH i).1]
          have := (hIH i).2.1.card_edgeFinset
          omega
        simp_rw [heach]
        omega
      have hTree : (keptGraph (.series k hk cs) F').IsTree :=
        isTree_of_connected_of_card_edgeFinset hconn hcard
      -- Compute `treePathEdgeSet hTree (src _) (dst _)` as disjoint union over children.
      have hseg : ∀ i : Fin k,
          treePathEdgeSet hTree (seriesEmbed k hk cs i (src (cs i)))
            (seriesEmbed k hk cs i (dst (cs i))) =
            (treePathEdgeSet (hIH i).2.1 (src (cs i)) (dst (cs i))).image
              (Sym2.map (seriesEmbed k hk cs i)) :=
        fun i ↦ treePathEdgeSet_map_of_injective (hIH i).2.1 hTree (hom i)
          (seriesEmbed_injective k hk cs i) _ _
      have hdisj : ∀ (i j : Fin k), i ≠ j →
          Disjoint
            ((treePathEdgeSet (hIH i).2.1 (src (cs i)) (dst (cs i))).image
              (Sym2.map (seriesEmbed k hk cs i)))
            ((treePathEdgeSet (hIH j).2.1 (src (cs j)) (dst (cs j))).image
              (Sym2.map (seriesEmbed k hk cs j))) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro ed h1 h2
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp h2
        have h1' : e₁ ∈ (keptGraph (cs i) (fs i)).edgeSet :=
          treePathEdgeSet_subset_edgeSet (hIH i).2.1 _ _ he₁
        have h2' : e₂ ∈ (keptGraph (cs j) (fs j)).edgeSet :=
          treePathEdgeSet_subset_edgeSet (hIH j).2.1 _ _ he₂
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            have hne1 : u₁ ≠ v₁ := (keptGraph (cs i) (fs i)).ne_of_adj h1'
            exact seriesEmbed_pair_ne hij hne1 heq.symm
      have hprefix : ∀ (m : ℕ) (hm : m < k),
          treePathEdgeSet hTree (src (.series k hk cs))
            (seriesEmbed k hk cs ⟨m, hm⟩ (dst (cs ⟨m, hm⟩))) =
          (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m).biUnion fun i ↦
            (treePathEdgeSet (hIH i).2.1 (src (cs i)) (dst (cs i))).image
              (Sym2.map (seriesEmbed k hk cs i)) := by
        intro m
        induction m with
        | zero =>
          intro hm
          rw [← seriesEmbed_src_zero k hk cs, hseg ⟨0, hm⟩]
          have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ 0) = {⟨0, hm⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [hfilt, Finset.singleton_biUnion]
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          rw [treePathEdgeSet_symmDiff hTree _
            (seriesEmbed k hk cs ⟨m, by omega⟩ (dst (cs ⟨m, by omega⟩))) _,
            hprev, seriesEmbed_dst_eq_src_succ k hk cs m hm, hseg ⟨m + 1, hm⟩]
          have hdisj_step : Disjoint
              ((Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m).biUnion fun i ↦
                (treePathEdgeSet (hIH i).2.1 (src (cs i)) (dst (cs i))).image
                  (Sym2.map (seriesEmbed k hk cs i)))
              ((treePathEdgeSet (hIH ⟨m + 1, hm⟩).2.1 (src (cs ⟨m + 1, hm⟩))
                (dst (cs ⟨m + 1, hm⟩))).image
                (Sym2.map (seriesEmbed k hk cs ⟨m + 1, hm⟩))) := by
            rw [Finset.disjoint_biUnion_left]
            intro i hi
            have hilt : i.1 ≤ m := (Finset.mem_filter.mp hi).2
            exact hdisj i ⟨m + 1, hm⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          rw [symmDiff_disjoint_union hdisj_step]
          have hins : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m + 1) =
              insert ⟨m + 1, hm⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ m) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hins, Finset.biUnion_insert, Finset.union_comm]
      have hfull_path :
          treePathEdgeSet hTree (src (.series k hk cs)) (dst (.series k hk cs)) =
          Finset.univ.biUnion fun i : Fin k ↦
            (treePathEdgeSet (hIH i).2.1 (src (cs i)) (dst (cs i))).image
              (Sym2.map (seriesEmbed k hk cs i)) := by
        have hlast := hprefix (k - 1) (by omega)
        rw [seriesEmbed_dst_last] at hlast
        have hall : (Finset.univ.filter fun i : Fin k ↦ i.1 ≤ k - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        rwa [hall] at hlast
      have hdist : (keptGraph (.series k hk cs) F').dist
          (src (.series k hk cs)) (dst (.series k hk cs)) = (SPTrace.series k hk cs).spDist := by
        rw [← card_treePathEdgeSet_eq_dist hTree, hfull_path, SPTrace.spDist_series,
          Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_image_of_injective _ (Sym2.map.injective (seriesEmbed_injective k hk cs i)),
          card_treePathEdgeSet_eq_dist, (hIH i).2.2]
      exact ⟨hInj, hTree, hdist⟩
  | .parallel k hk cs, F, hF => by
      classical
      rw [constructTree, PMF.mem_support_map_iff] at hF
      obtain ⟨fs, hfs, rfl⟩ := hF
      rw [mem_support_depPiPMF] at hfs
      let kstar := shortestChild k hk cs
      -- Extract the pre-deletion tree `F_orig i` and (for `i ≠ kstar`) deleted leaf `e_del i`.
      have hchild_spec : ∀ i : Fin k,
          ∃ F₀ : Leaf (cs i) → Bool,
            F₀ ∈ (constructTree (cs i)).support ∧
            ((i = kstar ∧ fs i = F₀) ∨
             (i ≠ kstar ∧ ∃ e_del ∈ srcDstLeaves (cs i) F₀,
               fs i = fun e ↦ if e = e_del then false else F₀ e)) := by
        intro i
        have hi := hfs i
        rw [PMF.mem_support_bind_iff] at hi
        obtain ⟨F₀, hF₀, hstep⟩ := hi
        refine ⟨F₀, hF₀, ?_⟩
        unfold parallelChildStep at hstep
        by_cases hik : i = kstar
        · simp only [kstar, hik, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
          exact Or.inl ⟨hik, hstep⟩
        · simp only [kstar, hik, ↓reduceIte] at hstep
          obtain ⟨hInj0, hTree0, hdist0⟩ := constructTree_support_spec (cs i) F₀ hF₀
          have hne : (srcDstLeaves (cs i) F₀).Nonempty := by
            rw [← Finset.card_pos, card_srcDstLeaves_eq_dist hInj0 hTree0, hdist0]
            exact (cs i).spDist_pos
          simp only [hne, ↓reduceDIte, PMF.mem_support_map_iff] at hstep
          obtain ⟨e_del, he_del, hfeq⟩ := hstep
          rw [mem_support_uniformFinsetPMF] at he_del
          exact Or.inr ⟨hik, e_del, he_del, hfeq.symm⟩
      choose F₀ hF₀ hF₀_step using hchild_spec
      have hIH : ∀ i : Fin k,
          Set.InjOn (leafEdge (cs i)) {e : Leaf (cs i) | F₀ i e = true} ∧
          (keptGraph (cs i) (F₀ i)).IsTree ∧
          (keptGraph (cs i) (F₀ i)).dist (src (cs i)) (dst (cs i)) = (cs i).spDist :=
        fun i ↦ constructTree_support_spec (cs i) (F₀ i) (hF₀ i)
      -- For every `i ≠ kstar`, child `i` has `fs i` obtained by deleting one bridge on the
      -- `(src, dst)`-path, so `src` and `dst` are NOT adjacent in `keptGraph (cs i) (fs i)`.
      have hnot_reach_other : ∀ i : Fin k, i ≠ kstar →
          ¬(keptGraph (cs i) (fs i)).Reachable (src (cs i)) (dst (cs i)) := by
        intro i hik
        rcases hF₀_step i with ⟨hEq, _⟩ | ⟨_, e_del, he_del, hfeq⟩
        · exact absurd hEq hik
        · unfold srcDstLeaves at he_del
          simp only [(hIH i).2.1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
            true_and] at he_del
          rw [hfeq, keptGraph_update_false_eq_deleteEdges (hIH i).1 he_del.1]
          exact (mem_treePathEdgeSet_iff_not_reachable (hIH i).2.1 _).mp he_del.2
      have hInj_child : ∀ i : Fin k,
          Set.InjOn (leafEdge (cs i)) {e : Leaf (cs i) | fs i e = true} := by
        intro i e₁ h1 e₂ h2 heq
        rcases hF₀_step i with ⟨_, hfeq⟩ | ⟨_, e_del, _, hfeq⟩
        · rw [hfeq] at h1 h2; exact (hIH i).1 h1 h2 heq
        · rw [hfeq] at h1 h2
          have h1' : F₀ i e₁ = true := by
            by_cases h : e₁ = e_del <;> simp_all
          have h2' : F₀ i e₂ = true := by
            by_cases h : e₂ = e_del <;> simp_all
          exact (hIH i).1 h1' h2' heq
      let F' : Leaf (.parallel k hk cs) → Bool := fun ⟨i, e⟩ ↦ fs i e
      have hInj : Set.InjOn (leafEdge (.parallel k hk cs)) {e | F' e = true} := by
        rintro ⟨i₁, e₁⟩ h1 ⟨i₂, e₂⟩ h2 heq
        by_cases hij : i₁ = i₂
        · subst hij
          rw [leafEdge_eq, leafEdge_eq, endpoints_parallel, endpoints_parallel] at heq
          have heq' : leafEdge (cs i₁) e₁ = leafEdge (cs i₁) e₂ := by
            rw [leafEdge_eq, leafEdge_eq]
            exact Sym2.map.injective (parallelEmbed_injective k hk cs i₁) heq
          have he := hInj_child i₁ h1 h2 heq'
          subst he; rfl
        · exfalso
          rw [leafEdge_eq, leafEdge_eq, endpoints_parallel, endpoints_parallel] at heq
          obtain ⟨hs1, hs2⟩ := parallelEmbed_pair_eq_imp_src_dst hij (endpoints_ne (cs i₁) e₁) heq
          by_cases h1k : i₁ = kstar
          · have h2k : i₂ ≠ kstar := fun h ↦ hij (h1k.trans h.symm)
            have hadj : (keptGraph (cs i₂) (fs i₂)).Adj (src (cs i₂)) (dst (cs i₂)) :=
              (keptGraph_adj _ _ _ _).mpr ⟨e₂, h2, (leafEdge_eq _ _).trans hs2⟩
            exact hnot_reach_other i₂ h2k hadj.reachable
          · have hadj : (keptGraph (cs i₁) (fs i₁)).Adj (src (cs i₁)) (dst (cs i₁)) :=
              (keptGraph_adj _ _ _ _).mpr ⟨e₁, h1, (leafEdge_eq _ _).trans hs1⟩
            exact hnot_reach_other i₁ h1k hadj.reachable
      -- Homomorphism from each child `i` into the parallel graph.
      let hom (i : Fin k) :
          keptGraph (cs i) (fs i) →g keptGraph (.parallel k hk cs) F' :=
        ⟨parallelEmbed k hk cs i, by
          intro u v huv
          obtain ⟨e, hFe, heq⟩ := (keptGraph_adj (cs i) (fs i) u v).mp huv
          rw [keptGraph_adj]
          refine ⟨⟨i, e⟩, hFe, ?_⟩
          rw [leafEdge_eq, endpoints_parallel]
          rw [leafEdge_eq] at heq
          exact congrArg (Sym2.map (parallelEmbed k hk cs i)) heq⟩
      have hkstar_eq : fs kstar = F₀ kstar := by
        rcases hF₀_step kstar with ⟨_, h⟩ | ⟨hne, _⟩
        · exact h
        · exact absurd rfl hne
      have hsrc_dst_reach : (keptGraph (.parallel k hk cs) F').Reachable
          (src (.parallel k hk cs)) (dst (.parallel k hk cs)) := by
        have h0 := (hIH kstar).2.1.connected (src (cs kstar)) (dst (cs kstar))
        rw [← hkstar_eq] at h0
        have h1 := h0.map (hom kstar)
        change (keptGraph (.parallel k hk cs) F').Reachable
          (parallelEmbed k hk cs kstar (src (cs kstar)))
          (parallelEmbed k hk cs kstar (dst (cs kstar))) at h1
        rwa [parallelEmbed_src, parallelEmbed_dst] at h1
      have hconn : (keptGraph (.parallel k hk cs) F').Connected := by
        have hsrc_all : ∀ v : SPVertex (.parallel k hk cs),
            (keptGraph (.parallel k hk cs) F').Reachable (src (.parallel k hk cs)) v := by
          intro v
          obtain ⟨i, u, rfl⟩ := parallelEmbed_surj_exists k hk cs v
          by_cases hik : i = kstar
          · subst hik
            have h0 := (hIH kstar).2.1.connected (src (cs kstar)) u
            rw [← hkstar_eq] at h0
            have h1 := h0.map (hom kstar)
            change (keptGraph (.parallel k hk cs) F').Reachable
              (parallelEmbed k hk cs kstar (src (cs kstar)))
              (parallelEmbed k hk cs kstar u) at h1
            rwa [parallelEmbed_src] at h1
          · rcases hF₀_step i with ⟨hEq, _⟩ | ⟨_, e_del, he_del, hfeq⟩
            · exact absurd hEq hik
            · unfold srcDstLeaves at he_del
              simp only [(hIH i).2.1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
                true_and] at he_del
              have hdel_graph : keptGraph (cs i) (fs i) =
                  (keptGraph (cs i) (F₀ i)).deleteEdges
                    {s((endpoints (cs i) e_del).1, (endpoints (cs i) e_del).2)} := by
                rw [hfeq, ← leafEdge_eq]
                exact keptGraph_update_false_eq_deleteEdges (hIH i).1 he_del.1
              have hadj_del : (keptGraph (cs i) (F₀ i)).Adj
                  (endpoints (cs i) e_del).1 (endpoints (cs i) e_del).2 :=
                (keptGraph_adj _ _ _ _).mpr ⟨e_del, he_del.1, leafEdge_eq _ _⟩
              have hnot_sd :
                  ¬((keptGraph (cs i) (F₀ i)).deleteEdges
                    {s((endpoints (cs i) e_del).1, (endpoints (cs i) e_del).2)}).Reachable
                    (src (cs i)) (dst (cs i)) := by
                rw [← leafEdge_eq]
                exact (mem_treePathEdgeSet_iff_not_reachable (hIH i).2.1 _).mp he_del.2
              have hu_side :=
                reachable_endpoint_of_deleteEdges_singleton (hIH i).2.1 hadj_del u
              have hs_side :=
                reachable_endpoint_of_deleteEdges_singleton (hIH i).2.1 hadj_del (src (cs i))
              have ht_side :=
                reachable_endpoint_of_deleteEdges_singleton (hIH i).2.1 hadj_del (dst (cs i))
              have hu_st : (keptGraph (cs i) (fs i)).Reachable (src (cs i)) u ∨
                  (keptGraph (cs i) (fs i)).Reachable (dst (cs i)) u := by
                rw [hdel_graph]
                rcases hs_side with hsa | hsb <;> rcases ht_side with hta | htb
                · exact absurd (hsa.trans hta.symm) hnot_sd
                · rcases hu_side with hua | hub
                  · exact Or.inl (hsa.trans hua.symm)
                  · exact Or.inr (htb.trans hub.symm)
                · rcases hu_side with hua | hub
                  · exact Or.inr (hta.trans hua.symm)
                  · exact Or.inl (hsb.trans hub.symm)
                · exact absurd (hsb.trans htb.symm) hnot_sd
              rcases hu_st with hsu | htu
              · have h1 := hsu.map (hom i)
                change (keptGraph (.parallel k hk cs) F').Reachable
                  (parallelEmbed k hk cs i (src (cs i)))
                  (parallelEmbed k hk cs i u) at h1
                rwa [parallelEmbed_src] at h1
              · have h1 := htu.map (hom i)
                change (keptGraph (.parallel k hk cs) F').Reachable
                  (parallelEmbed k hk cs i (dst (cs i)))
                  (parallelEmbed k hk cs i u) at h1
                rw [parallelEmbed_dst] at h1
                exact hsrc_dst_reach.trans h1
        exact ⟨fun u v ↦ (hsrc_all u).symm.trans (hsrc_all v)⟩
      have hcard : (keptGraph (.parallel k hk cs) F').edgeFinset.card + 1 =
          Fintype.card (SPVertex (.parallel k hk cs)) := by
        rw [card_edgeFinset_keptGraph_of_injOn hInj, card_spVertex_parallel]
        have hpart :
            (Finset.univ.filter fun p : Leaf (.parallel k hk cs) ↦ F' p = true).card =
              ∑ i : Fin k, (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card := by
          have hbij : (Finset.univ.filter fun p : Leaf (.parallel k hk cs) ↦ F' p = true) =
              Finset.univ.sigma fun i : Fin k ↦
                Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true := by
            ext ⟨i, e⟩; simp [F']
          rw [hbij, Finset.card_sigma]
        rw [hpart]
        have hkstar_card :
            (Finset.univ.filter fun e : Leaf (cs kstar) ↦ fs kstar e = true).card =
              Fintype.card (SPVertex (cs kstar)) - 1 := by
          rw [hkstar_eq, ← card_edgeFinset_keptGraph_of_injOn (hIH kstar).1]
          have := (hIH kstar).2.1.card_edgeFinset
          omega
        have hother_card : ∀ i : Fin k, i ≠ kstar →
            (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card =
              Fintype.card (SPVertex (cs i)) - 2 := by
          intro i hik
          rcases hF₀_step i with ⟨hEq, _⟩ | ⟨_, e_del, he_del, hfeq⟩
          · exact absurd hEq hik
          · unfold srcDstLeaves at he_del
            simp only [(hIH i).2.1, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
              true_and] at he_del
            have herase :
                (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true) =
                  (Finset.univ.filter fun e : Leaf (cs i) ↦ F₀ i e = true).erase e_del := by
              ext e
              rw [hfeq, Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
              by_cases h : e = e_del <;> simp [h]
            rw [herase, Finset.card_erase_of_mem (by simp [he_del.1]),
              ← card_edgeFinset_keptGraph_of_injOn (hIH i).1]
            have := (hIH i).2.1.card_edgeFinset
            omega
        have hsplit :=
          (Finset.add_sum_erase Finset.univ
            (fun i : Fin k ↦ (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card)
            (Finset.mem_univ kstar)).symm
        have hsplitV :=
          (Finset.add_sum_erase Finset.univ
            (fun i : Fin k ↦ Fintype.card (SPVertex (cs i)) - 2)
            (Finset.mem_univ kstar)).symm
        have hge2 : 2 ≤ Fintype.card (SPVertex (cs kstar)) := by
          change 2 ≤ Fintype.card (Bool ⊕ IntVertex (cs kstar))
          rw [Fintype.card_sum, Fintype.card_bool]
          omega
        have hsum_eq :
            ∑ i ∈ Finset.univ.erase kstar,
              (Finset.univ.filter fun e : Leaf (cs i) ↦ fs i e = true).card =
            ∑ i ∈ Finset.univ.erase kstar, (Fintype.card (SPVertex (cs i)) - 2) :=
          Finset.sum_congr rfl fun i hi ↦ hother_card i (Finset.mem_erase.mp hi).1
        rw [hsplit, hsplitV, hkstar_card, hsum_eq]
        omega
      have hTree : (keptGraph (.parallel k hk cs) F').IsTree :=
        isTree_of_connected_of_card_edgeFinset hconn hcard
      have hdist : (keptGraph (.parallel k hk cs) F').dist
          (src (.parallel k hk cs)) (dst (.parallel k hk cs)) =
          (SPTrace.parallel k hk cs).spDist := by
        have hTree_kstar : (keptGraph (cs kstar) (fs kstar)).IsTree := by
          rw [hkstar_eq]; exact (hIH kstar).2.1
        have hmap := treePathEdgeSet_map_of_injective hTree_kstar hTree (hom kstar)
          (parallelEmbed_injective k hk cs kstar) (src (cs kstar)) (dst (cs kstar))
        change treePathEdgeSet hTree (parallelEmbed k hk cs kstar (src (cs kstar)))
          (parallelEmbed k hk cs kstar (dst (cs kstar))) =
          (treePathEdgeSet hTree_kstar (src (cs kstar)) (dst (cs kstar))).image
            (Sym2.map (parallelEmbed k hk cs kstar)) at hmap
        rw [← card_treePathEdgeSet_eq_dist hTree, ← parallelEmbed_src k hk cs kstar,
          ← parallelEmbed_dst k hk cs kstar, hmap,
          Finset.card_image_of_injective _
            (Sym2.map.injective (parallelEmbed_injective k hk cs kstar)),
          card_treePathEdgeSet_eq_dist, ← shortestChild_spDist k hk cs]
        simpa [hkstar_eq] using (hIH kstar).2.2
      exact ⟨hInj, hTree, hdist⟩

/-- Every output in the support of `constructTree T` yields a spanning tree `keptGraph T F`. -/
theorem constructTree_isTree (T : SPTrace) {F : Leaf T → Bool}
    (hF : F ∈ (constructTree T).support) : (keptGraph T F).IsTree :=
  (constructTree_support_spec T F hF).2.1

/-- Every output in the support of `constructTree T` preserves the exact `(src, dst)` distance
`T.spDist`. -/
theorem constructTree_dist_src_dst (T : SPTrace) {F : Leaf T → Bool}
    (hF : F ∈ (constructTree T).support) :
    (keptGraph T F).dist (src T) (dst T) = T.spDist :=
  (constructTree_support_spec T F hF).2.2


end TreeInvariantsAndPathUpdates

end Papers.arxiv_2505_21433
