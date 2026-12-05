module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs
public import Papers.arxiv_2501_02136.Traversal
public import Papers.arxiv_2501_02136.UnboundedMedium
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded-degree forest orientation (`prop:ub-3`) and Theorem 1.2 (`thm:upper-bound-arb`)

This module formalizes:

* **Algorithm 2 (`alg:large-r`) and Proposition 3.6 (`prop:ub-3`)**: an `Õ(n / r)`-probe randomized
  LCA (`randForestSmallR`) that `r`-orients any `n`-vertex forest for any `1 ≤ r` with high
  probability `≥ 1 - n^{-c}` using only adjacency-list and degree probes.
* **Theorem 1.2 (`thm:upper-bound-arb`)**: the combined unbounded-degree upper bound joining
  Propositions 3.4, 3.5, and 3.6 (`prop_ub_1`, `prop_ub_2`, `prop_ub_3`).

## Main definitions

* `Papers.arxiv_2501_02136.detForestSmallR`: deterministic truncated instance of Algorithm 2
  given a random edge coloring.
* `Papers.arxiv_2501_02136.randForestSmallR`: randomized Algorithm 2 (`RandLCA`).

## Main results

* `Papers.arxiv_2501_02136.prop_ub_3`: Proposition 3.6 (`prop:ub-3`), proved for all `1 ≤ r`
  (covering in particular `r ≤ n^{1/2}`).
* `Papers.arxiv_2501_02136.thm_upper_bound_arb`: Theorem 1.2 (`thm:upper-bound-arb`).
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph
open scoped ENNReal

/-! ### Graph-theoretic tree deletion and parent-edge injection helpers -/

/-- Deleting an edge `s(u, v)` splits the connected component of `u` in `H` into the components of
`u` and `v` in `H \ {s(u, v)}`. -/
private theorem compVerts_subset_deleteEdges_union {n : ℕ} (H : SimpleGraph (Fin n)) (u v : Fin n) :
    let H' := H.deleteEdges {s(u, v)}
    compVerts H u ⊆ compVerts H' u ∪ compVerts H' v := by
  intro H' x hx
  have hreach : H.Reachable u x := mem_compVerts.mp hx
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : Fin n} (w : H.Walk a b),
      (H'.Reachable u a ∨ H'.Reachable v a) → (H'.Reachable u b ∨ H'.Reachable v b) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a y b hay rest ih =>
        intro ha
        apply ih
        by_cases hEq : s(a, y) = s(u, v)
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, hy⟩ | ⟨_, hy⟩
          · exact Or.inr (by rw [hy])
          · exact Or.inl (by rw [hy])
        · have hay' : H'.Adj a y := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hay, by simpa using hEq⟩
          rcases ha with hua | hva
          · exact Or.inl (hua.trans hay'.reachable)
          · exact Or.inr (hva.trans hay'.reachable)
  rcases hwalk p (Or.inl (Reachable.refl u)) with hux | hvx
  · exact Finset.mem_union_left _ (mem_compVerts.mpr hux)
  · exact Finset.mem_union_right _ (mem_compVerts.mpr hvx)

/-- In an acyclic graph `G'`, every vertex `x ∈ (compVerts G' r).erase r` has a unique parent
neighbor `p` with `G'.Adj x p` and `G'.dist r p + 1 = G'.dist r x`. -/
private theorem exists_parent_of_mem_erase {n : ℕ} {G' : SimpleGraph (Fin n)} (hG' : G'.IsAcyclic)
    {r x : Fin n} (hx : x ∈ (compVerts G' r).erase r) :
    ∃ p : Fin n, G'.Adj x p ∧ G'.dist r p + 1 = G'.dist r x := by
  rcases Finset.mem_erase.mp hx with ⟨hne, hmem⟩
  have hrx : G'.Reachable r x := mem_compVerts.mp hmem
  obtain ⟨w, hw⟩ := hrx.exists_walk_length_eq_dist
  cases hrev : w.reverse with
  | nil =>
      exfalso
      have hlen : w.length = 0 := by
        have := congrArg Walk.length hrev
        simpa using this
      exact hne (Walk.eq_of_length_eq_zero hlen).symm
  | @cons _ p _ hxp rest =>
      refine ⟨p, hxp, ?_⟩
      have hcases := isAcyclic_dist_adj_cases hG' hrx hxp
      have hdp : G'.dist r p ≤ rest.length := by simpa using G'.dist_le rest.reverse
      have hlen : w.length = rest.length + 1 := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_cons] at this
        exact this
      omega

/-- Parent vertex of `x` toward root `r` in acyclic graph `G'`. -/
private noncomputable def treeParent {n : ℕ} {G' : SimpleGraph (Fin n)} (hG' : G'.IsAcyclic)
    (r : Fin n) (x : (compVerts G' r).erase r) : Fin n :=
  Classical.choose (exists_parent_of_mem_erase hG' x.2)

/-- Parent edge (as a canonical `EdgeQuery`) of `x` toward root `r` in acyclic graph `G'`. -/
private noncomputable def treeParentEdge {n : ℕ} {G' : SimpleGraph (Fin n)} (hG' : G'.IsAcyclic)
    (r : Fin n) (x : (compVerts G' r).erase r) : EdgeQuery n :=
  EdgeQuery.ofNe (Classical.choose_spec (exists_parent_of_mem_erase hG' x.2)).1.ne

private theorem treeParentEdge_inj {n : ℕ} {G' : SimpleGraph (Fin n)} (hG' : G'.IsAcyclic)
    (r : Fin n) : Function.Injective (treeParentEdge hG' r) := by
  intro x y hEq
  have hx := Classical.choose_spec (exists_parent_of_mem_erase hG' x.2)
  have hy := Classical.choose_spec (exists_parent_of_mem_erase hG' y.2)
  have hsym : s(x.1, treeParent hG' r x) = s(y.1, treeParent hG' r y) := by
    have h1 := congrArg EdgeQuery.toSym2 hEq
    simpa [treeParentEdge, treeParent, EdgeQuery.toSym2_ofNe] using h1
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨hxy, -⟩ | ⟨hxy, hyx⟩
  · exact Subtype.ext hxy
  · exfalso
    have h1 : G'.dist r (treeParent hG' r x) + 1 = G'.dist r x.1 := hx.2
    have h2 : G'.dist r (treeParent hG' r y) + 1 = G'.dist r y.1 := hy.2
    rw [hyx, hxy] at h1
    omega

private theorem treeParentEdge_ne_deleted {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (e : EdgeQuery n) (r : Fin n) :
    let G' := G.deleteEdges {s(e.u, e.v)}
    let hG' : G'.IsAcyclic := hG.anti (SimpleGraph.deleteEdges_le _)
    ∀ x : (compVerts G' r).erase r, treeParentEdge hG' r x ≠ e := by
  intro G' hG' x hEq
  have hadj : G'.Adj x.1 (treeParent hG' r x) :=
    (Classical.choose_spec (exists_parent_of_mem_erase hG' x.2)).1
  rw [SimpleGraph.deleteEdges_adj] at hadj
  have he_sym : e.toSym2 = s(e.u, e.v) := by
    have h1 := EdgeQuery.toSym2_ofNe (ne_of_lt e.lt)
    rwa [EdgeQuery.ofNe_of_lt e.lt] at h1
  have hsym : s(x.1, treeParent hG' r x) = s(e.u, e.v) := by
    have h1 := congrArg EdgeQuery.toSym2 hEq
    rw [he_sym] at h1
    simpa [treeParentEdge, treeParent, EdgeQuery.toSym2_ofNe] using h1
  exact hadj.2 (by simpa using hsym)

/-- If `x ≠ r` lies in the component of `r` in a filtered subgraph `H' ≤ G'` (with `G'` acyclic),
then the `G'`-parent edge of `x` must itself be an edge of `H'`. -/
private theorem treeParentEdge_adj_of_mem_sub {n : ℕ} {G' H' : SimpleGraph (Fin n)}
    (hG' : G'.IsAcyclic) (hle : H' ≤ G') {r : Fin n} (x : (compVerts G' r).erase r)
    (hxH : x.1 ∈ compVerts H' r) :
    H'.Adj x.1 (treeParent hG' r x) := by
  have hne : x.1 ≠ r := (Finset.mem_erase.mp x.2).1
  have hrxH : H'.Reachable r x.1 := mem_compVerts.mp hxH
  obtain ⟨w0⟩ := hrxH
  let w := w0.toPath
  have hstep : ∀ {a b : Fin n} (q : H'.Walk a b), a ≠ b →
      ∃ z, ∃ h : H'.Adj a z, ∃ rest : H'.Walk z b, q = Walk.cons h rest := by
    intro a b q hab
    cases q with
    | nil => exact absurd rfl hab
    | cons h rest => exact ⟨_, h, rest, rfl⟩
  obtain ⟨z, hxz, rest, hrev⟩ := hstep w.1.reverse hne
  have hxzG : G'.Adj x.1 z := hle hxz
  have hrxG : G'.Reachable r x.1 := mem_compVerts.mp (Finset.mem_erase.mp x.2).2
  have hwG_path : (w.1.map (Hom.ofLE hle)).IsPath :=
    Walk.IsPath.mk' (by simp [Walk.support_map])
  have hdist_x : G'.dist r x.1 = w.1.length := by
    obtain ⟨q, hq⟩ := hrxG.exists_walk_length_eq_dist
    have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
    have heq : w.1.map (Hom.ofLE hle) = q :=
      congrArg Subtype.val ((hG'.subsingleton_path r x.1).elim ⟨_, hwG_path⟩ ⟨q, hqp⟩)
    have hlen := congrArg Walk.length heq
    simp only [Walk.length_map, hq] at hlen
    exact hlen.symm
  have hdist_z : G'.dist r z ≤ rest.length := by
    simpa using G'.dist_le (rest.reverse.map (Hom.ofLE hle))
  have hlen : w.1.length = rest.length + 1 := by
    have := congrArg Walk.length hrev
    simp only [Walk.length_reverse, Walk.length_cons] at this
    exact this
  have hp := Classical.choose_spec (exists_parent_of_mem_erase hG' x.2)
  have hdp : G'.dist r (treeParent hG' r x) + 1 = G'.dist r x.1 := hp.2
  have hz_eq : z = treeParent hG' r x :=
    isAcyclic_eq_of_adj_of_dist_lt hG' hrxG hxzG hp.1 (by omega) (by omega)
  rwa [← hz_eq]

/-! ### Algorithm 2 (`alg:large-r`) and Proposition 3.6 (`prop:ub-3`) -/

/-- Untruncated decision tree for Algorithm 2 (`alg:large-r`) once `du = deg e.u` and `dv = deg e.v`
have been probed. -/
noncomputable def detForestSmallRBody {n : ℕ} (thresh m : ℕ) (col : EdgeQuery n → Fin m)
    (e : EdgeQuery n) (du dv : ℕ) : ProbeTree n EdgeDir :=
  if thresh ≤ du then ProbeTree.ret .backward
  else if thresh ≤ dv then ProbeTree.ret .forward
  else
    (dfsThreshold thresh (fun q ↦ decide (col q = col e)) e.u).map fun p ↦
      orientByComponent p.1 p.2 e

/-- Untruncated deterministic instance of Algorithm 2 (`alg:large-r`). -/
noncomputable def detForestSmallRUnbounded {n : ℕ} (thresh m : ℕ) (col : EdgeQuery n → Fin m) :
    DetLCA n (EdgeQuery n) EdgeDir :=
  ⟨fun e ↦
    ProbeTree.probe (.degree e.u) fun du ↦
      ProbeTree.probe (.degree e.v) fun dv ↦
        detForestSmallRBody thresh m col e du dv⟩

/-- Truncated deterministic instance of Algorithm 2 (`alg:large-r`) with probe budget `B`. -/
noncomputable def detForestSmallR {n : ℕ} (thresh m B : ℕ) (col : EdgeQuery n → Fin m) :
    DetLCA n (EdgeQuery n) EdgeDir :=
  (detForestSmallRUnbounded thresh m col).truncate B .forward

/-- Randomized Algorithm 2 (`alg:large-r`) with `m` edge colors (`1 ≤ m`), degree threshold
`thresh`, and probe budget `B`. -/
noncomputable def randForestSmallR {n : ℕ} (thresh m B : ℕ) [NeZero m] :
    RandLCA n (EdgeQuery n) EdgeDir :=
  (Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).map
    (detForestSmallR thresh m B)

/-- Every deterministic instance of Algorithm 2 uses only adjacency-list and degree probes. -/
theorem detForestSmallR_usesOnlyListAndDegree {n : ℕ} (thresh m B : ℕ)
    (col : EdgeQuery n → Fin m) :
    (detForestSmallR thresh m B col).UsesOnlyListAndDegree := by
  refine DetLCA.usesOnlyListAndDegree_truncate B EdgeDir.forward ?_
  rw [DetLCA.usesOnlyListAndDegree_iff]
  intro e
  refine (ProbeTree.usesOnlyListAndDegree_probe_degree e.u _).mpr fun du ↦
    (ProbeTree.usesOnlyListAndDegree_probe_degree e.v _).mpr fun dv ↦ ?_
  dsimp only [detForestSmallRBody]
  split_ifs
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_ret _
  · exact ProbeTree.usesOnlyListAndDegree_map _
      (dfsThreshold_usesOnlyListAndDegree thresh _ e.u)

/-- Single-endpoint Chernoff tail bound for the sum of non-large vertex degrees discovered in a
single color class of `G \ {e}` (proof of `prop:ub-3`, L540–543). -/
private theorem forest_endpoint_tail_le {n m thresh : ℕ} {r c : ℝ} [NeZero m]
    (hn : 2 ≤ n) (hc : 0 ≤ c) (hr_ge5 : 5 ≤ r)
    (hm_le : r / 10 < (m : ℝ)) (hthresh_ge : 5 * (n : ℝ) / r ≤ (thresh : ℝ))
    (G : GraphInput n) (hG : G.graph.IsAcyclic) (e : EdgeQuery n) (root : Fin n) :
    let G' := G.graph.deleteEdges {s(e.u, e.v)}
    let hG' : G'.IsAcyclic := hG.anti (SimpleGraph.deleteEdges_le _)
    let S : Finset (Fin n) := (compVerts G' root).erase root
    let δ : ℝ := (c + 3) * Real.log (n : ℝ)
    ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).toOuterMeasure
      {col : EdgeQuery n → Fin m |
        (1 + δ) * 4 ≤ ∑ x : S,
          if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
            (G.deg x.1 : ℝ) / (thresh : ℝ) else 0}).toReal ≤
      (n : ℝ) ^ (-(c + 3)) := by
  classical
  intro G' hG' S δ
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hδ_ge1 : (1 : ℝ) ≤ δ := by
    have : (3 / 2 : ℝ) ≤ (c + 3) * Real.log (n : ℝ) := by nlinarith
    linarith
  have hr_pos : (0 : ℝ) < r := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hthresh_pos : (0 : ℝ) < (thresh : ℝ) := by
    have : (0 : ℝ) < 5 * (n : ℝ) / r := by positivity
    linarith
  let Bad : Set (EdgeQuery n → Fin m) :=
    {col | (1 + δ) * 4 ≤ ∑ x : S,
      if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
        (G.deg x.1 : ℝ) / (thresh : ℝ) else 0}
  -- Condition on the color `c₀ = col e` via `uniformOfFintype_update`.
  have hupd := Cslib.Probability.PMF.uniformOfFintype_update (ι := EdgeQuery n) (γ := Fin m) e
  rw [← hupd]
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  have hper_color : ∀ c₀ : Fin m,
      (((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).map
        fun col ↦ Function.update col e c₀).toOuterMeasure Bad).toReal ≤
      (n : ℝ) ^ (-(c + 3)) := by
    intro c₀
    rw [PMF.toOuterMeasure_map_apply]
    let emb : S ↪ EdgeQuery n := ⟨treeParentEdge hG' root, treeParentEdge_inj hG' root⟩
    let score : S → Fin m → ℝ := fun x colx ↦
      if colx = c₀ ∧ G.deg x.1 < thresh then (G.deg x.1 : ℝ) / (thresh : ℝ) else 0
    have hpre_eq : (fun col ↦ Function.update col e c₀) ⁻¹' Bad =
        (fun col (x : S) ↦ col (emb x)) ⁻¹'
          {outcome : S → Fin m | (1 + δ) * 4 ≤ ∑ x : S, score x (outcome x)} := by
      ext col
      simp only [Set.mem_preimage, Bad, Set.mem_ofPred_eq, score, emb]
      have hterm : ∀ x : S,
          (if Function.update col e c₀ (treeParentEdge hG' root x) =
                Function.update col e c₀ e ∧ G.deg x.1 < thresh then
              (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) =
          (if col (treeParentEdge hG' root x) = c₀ ∧ G.deg x.1 < thresh then
              (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) := by
        intro x
        have hne : treeParentEdge hG' root x ≠ e := treeParentEdge_ne_deleted hG e root x
        rw [Function.update_of_ne hne, Function.update_self]
      simp_rw [hterm]
      rfl
    rw [hpre_eq, ← PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
      ← Cslib.Probability.PMF.pi_uniformOfFintype]
    have hscore_Icc : ∀ (x : S) (a : Fin m),
        a ∈ (Cslib.Probability.PMF.uniformOfFintype (Fin m)).support →
        score x a ∈ Set.Icc (0 : ℝ) 1 := by
      intro x a _
      simp only [score, Set.mem_Icc]
      split_ifs with h
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hthresh_pos]
        exact_mod_cast h.2.le
      · exact ⟨le_refl 0, zero_le_one⟩
    have hmean_le : ∑ x : S, ∑ a : Fin m,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) a).toReal * score x a ≤ 4 := by
      have hinner : ∀ x : S, ∑ a : Fin m,
          ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) a).toReal * score x a ≤
          ((m : ℝ))⁻¹ * ((G.deg x.1 : ℝ) / (thresh : ℝ)) := by
        intro x
        have hcast : ∀ a : Fin m,
            ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) a).toReal = ((m : ℝ))⁻¹ := by
          intro a
          rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hcast, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_score : ∑ a : Fin m, score x a =
            if G.deg x.1 < thresh then (G.deg x.1 : ℝ) / (thresh : ℝ) else 0 := by
          by_cases hlt : G.deg x.1 < thresh
          · simp [score, hlt]
          · simp [score, hlt]
        rw [hsum_score]
        split_ifs
        · exact le_refl _
        · positivity
      have hsum_deg : ∑ x : S, (G.deg x.1 : ℝ) ≤ 2 * (n : ℝ) := by
        have h1 : ∑ x : S, G.deg x.1 = ∑ x ∈ S, G.deg x := Finset.sum_coe_sort S G.deg
        have h2 : ∑ x ∈ S, G.deg x ≤ ∑ v : Fin n, G.deg v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have h3 : ∑ v : Fin n, G.deg v ≤ 2 * n := by
          have hArb : HasArboricityLe G.graph 1 := hasArboricityLe_one_iff.mpr hG
          have h4 := hArb.sum_degree_le_mul
          simp only [Fintype.card_fin, mul_one] at h4
          simpa [G.deg_eq_degree] using h4
        have hnat : ∑ x : S, G.deg x.1 ≤ 2 * n := by omega
        exact_mod_cast hnat
      calc ∑ x : S, ∑ a : Fin m,
              ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) a).toReal * score x a
          ≤ ∑ x : S, ((m : ℝ))⁻¹ * ((G.deg x.1 : ℝ) / (thresh : ℝ)) :=
              Finset.sum_le_sum fun x _ ↦ hinner x
        _ = ((m : ℝ))⁻¹ * ((∑ x : S, (G.deg x.1 : ℝ)) / (thresh : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_div]
        _ ≤ ((m : ℝ))⁻¹ * ((2 * (n : ℝ)) / (thresh : ℝ)) := by
              gcongr
        _ ≤ (10 / r) * ((2 * (n : ℝ)) / (5 * (n : ℝ) / r)) := by
              have hm_inv : ((m : ℝ))⁻¹ ≤ 10 / r := by
                rw [inv_le_iff_one_le_mul₀ hm_pos]
                have := (div_lt_iff₀ (show (0 : ℝ) < 10 by norm_num)).mp hm_le
                have hdiv : 10 / r * (m : ℝ) = (10 * (m : ℝ)) / r := by ring
                rw [hdiv, one_le_div hr_pos]
                linarith
              gcongr
        _ = 4 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
              field_simp
              ring
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (fun _ : S ↦ Cslib.Probability.PMF.uniformOfFintype (Fin m))
      score hscore_Icc hmean_le (by linarith : 0 ≤ δ)
    refine hch.trans ?_
    have hexp_n : Real.exp (-δ) = (n : ℝ) ^ (-(c + 3)) := by
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < n by positivity)]
      congr 1; simp only [δ]; ring
    rw [← hexp_n]
    refine Real.exp_le_exp.mpr ?_
    have h2d : 2 + δ ≤ 3 * δ := by linarith
    have hquot : δ ≤ δ ^ 2 * 4 / (2 + δ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 + δ)]
      nlinarith
    linarith
  calc ∑ c₀ : Fin m, ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) c₀).toReal *
          (((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).map
            fun col ↦ Function.update col e c₀).toOuterMeasure Bad).toReal
      ≤ ∑ c₀ : Fin m, ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) c₀).toReal *
          (n : ℝ) ^ (-(c + 3)) := by
        refine Finset.sum_le_sum fun c₀ _ ↦
          mul_le_mul_of_nonneg_left (hper_color c₀) ENNReal.toReal_nonneg
    _ = (∑ c₀ : Fin m, ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) c₀).toReal) *
          (n : ℝ) ^ (-(c + 3)) := (Finset.sum_mul ..).symm
    _ = (n : ℝ) ^ (-(c + 3)) := by
        have hsum1 : ∑ c₀ : Fin m,
            ((Cslib.Probability.PMF.uniformOfFintype (Fin m)) c₀).toReal = 1 := by
          have hcard : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
            ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          exact mul_inv_cancel₀ hcard
        rw [hsum1, one_mul]

/-- Deterministic correctness of Algorithm 2 on any edge coloring `col` where every forest edge
with non-large endpoints fits within probe budget `B`. -/
private theorem detForestSmallR_isROrientationOn_of_good {n thresh m B : ℕ} {r : ℝ}
    (hB_ge2 : 2 ≤ B) (G : GraphInput n) (hG : G.graph.IsAcyclic) (col : EdgeQuery n → Fin m)
    (hbound : ((Finset.univ.filter fun v : Fin n ↦ thresh ≤ G.deg v).card : ℝ) + (m : ℝ) ≤ r)
    (hgood : ∀ e : EdgeQuery n, G.graph.Adj e.u e.v → G.deg e.u < thresh → G.deg e.v < thresh →
      (detForestSmallRUnbounded thresh m col).probeCount G e ≤ B) :
    (detForestSmallR thresh m B col).IsROrientationOn G r := by
  classical
  set Lset : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ thresh ≤ G.deg v
  have hlarge_eval : ∀ e : EdgeQuery n, thresh ≤ G.deg e.u ∨ thresh ≤ G.deg e.v →
      (detForestSmallR thresh m B col).eval G e =
        if thresh ≤ G.deg e.u then .backward else .forward := by
    intro e hL
    have hpc : (detForestSmallRUnbounded thresh m col).probeCount G e ≤ B := by
      simp only [detForestSmallRUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_probe,
        GraphInput.answer_degree, detForestSmallRBody]
      rcases hL with hu | hv
      · simp only [hu, ↓reduceIte, ProbeTree.probeCount_ret]; omega
      · by_cases hu : thresh ≤ G.deg e.u
        · simp only [hu, ↓reduceIte, ProbeTree.probeCount_ret]; omega
        · simp only [hu, hv, ↓reduceIte, ProbeTree.probeCount_ret]; omega
    rw [detForestSmallR, DetLCA.eval_truncate_of_le _ _ _ _ _ hpc]
    simp only [detForestSmallRUnbounded, DetLCA.eval_mk, ProbeTree.eval_probe,
      GraphInput.answer_degree, detForestSmallRBody]
    rcases hL with hu | hv
    · simp [hu]
    · by_cases hu : thresh ≤ G.deg e.u <;> simp [hu, hv]
  rw [DetLCA.isROrientationOn_iff]
  intro w
  rw [(detForestSmallR thresh m B col).outDegree_toOrientation G w]
  set outN : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    ∃ h : G.graph.Adj w x,
      (w < x ∧ (detForestSmallR thresh m B col).eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
      (x < w ∧ (detForestSmallR thresh m B col).eval G (EdgeQuery.ofNe h.ne) = .backward)
  by_cases hwL : thresh ≤ G.deg w
  · have hsub : outN ⊆ Lset := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
      · rw [EdgeQuery.ofNe_of_lt hlt] at hdir
        rw [hlarge_eval ⟨w, x, hlt⟩ (Or.inl hwL)] at hdir
        simp [hwL] at hdir
      · rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
        rw [hlarge_eval ⟨x, w, hgt⟩ (Or.inr hwL)] at hdir
        by_contra hxnot
        have hxlt : ¬ thresh ≤ G.deg x := by simpa [Lset] using hxnot
        simp [hxlt] at hdir
    have hcard : (outN.card : ℝ) ≤ (Lset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  · push Not at hwL
    let outLow : Finset (Fin n) := outN.filter fun x ↦ G.deg x < thresh
    have hsplit : outN ⊆ Lset ∪ outLow := by
      intro x hx
      by_cases hxL : thresh ≤ G.deg x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hxL⟩)
    let H : Fin m → SimpleGraph (Fin n) := fun c₀ ↦
      filteredGraph G.graph (fun q ↦ decide (col q = c₀)) (fun v ↦ decide (G.deg v < thresh))
    let outCol : Fin m → Finset (Fin n) := fun c₀ ↦
      Finset.univ.filter fun x : Fin n ↦
        ∃ h : (H c₀).Adj w x,
          (w < x ∧ orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w)
            (EdgeQuery.ofNe h.ne) = .forward) ∨
          (x < w ∧ orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w)
            (EdgeQuery.ofNe h.ne) = .backward)
    have hlow_sub : outLow ⊆ Finset.univ.biUnion outCol := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxO, hxlt⟩
      rcases (Finset.mem_filter.mp hxO).2 with ⟨hadj, hcase⟩
      let q : EdgeQuery n := EdgeQuery.ofNe hadj.ne
      let c₀ : Fin m := col q
      refine Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_univ c₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, ?_⟩⟩
      have hHadj : (H c₀).Adj w x :=
        (filteredGraph_adj G.graph _ _ w x).mpr
          ⟨hadj, by simp [hwL], by simp [hxlt], hadj.ne, by simp [q, c₀]⟩
      have hq_adj : G.graph.Adj q.u q.v := by
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · simpa [q, EdgeQuery.ofNe_of_lt hlt] using hadj
        · simpa [q, EdgeQuery.ofNe_of_gt hgt] using hadj.symm
      have hq_u : G.deg q.u < thresh := by
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · simpa [q, EdgeQuery.ofNe_of_lt hlt] using hwL
        · simpa [q, EdgeQuery.ofNe_of_gt hgt] using hxlt
      have hq_v : G.deg q.v < thresh := by
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · simpa [q, EdgeQuery.ofNe_of_lt hlt] using hxlt
        · simpa [q, EdgeQuery.ofNe_of_gt hgt] using hwL
      have hpc : (detForestSmallRUnbounded thresh m col).probeCount G q ≤ B :=
        hgood q hq_adj hq_u hq_v
      have heval_q : (detForestSmallR thresh m B col).eval G q =
          orientByComponent (compVerts (H c₀) w) (compEdges (H c₀) w) q := by
        rw [detForestSmallR, DetLCA.eval_truncate_of_le _ _ _ _ _ hpc]
        simp only [detForestSmallRUnbounded, DetLCA.eval_mk, ProbeTree.eval_probe,
          GraphInput.answer_degree, detForestSmallRBody, not_le.mpr hq_u, not_le.mpr hq_v,
          ↓reduceIte, ProbeTree.eval_map]
        have hdfs := dfsThreshold_eval_eq G thresh (fun q' ↦ decide (col q' = c₀)) hq_u
        change orientByComponent
          ((dfsThreshold thresh (fun q' ↦ decide (col q' = c₀)) q.u).eval G).1
          ((dfsThreshold thresh (fun q' ↦ decide (col q' = c₀)) q.u).eval G).2 q = _
        rw [hdfs]
        have hreach : (H c₀).Reachable q.u w := by
          rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
          · simp [q, EdgeQuery.ofNe_of_lt hlt]
          · simp only [q, EdgeQuery.ofNe_of_gt hgt]
            exact hHadj.symm.reachable
        rw [compVerts_eq_of_reachable hreach, compEdges_eq_of_reachable hreach]
      refine ⟨hHadj, ?_⟩
      rcases hcase with ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩
      · left; exact ⟨hlt, heval_q.symm.trans hdir⟩
      · right; exact ⟨hgt, heval_q.symm.trans hdir⟩
    have houtLow_card : outLow.card ≤ m := by
      calc outLow.card
          ≤ (Finset.univ.biUnion outCol).card := Finset.card_le_card hlow_sub
        _ ≤ ∑ c₀ : Fin m, (outCol c₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _c₀ : Fin m, 1 := Finset.sum_le_sum fun c₀ _ ↦
              card_orientByComponent_away_le_one (filteredGraph_isAcyclic hG _ _) w
        _ = m := by simp
    have hcard : outN.card ≤ Lset.card + m :=
      (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left houtLow_card _))
    have hcast : (outN.card : ℝ) ≤ (Lset.card : ℝ) + (m : ℝ) := by exact_mod_cast hcard
    linarith

/-- Helper: on a forest `G`, the degree sum over `compVerts H e.u` for a non-large edge `e` is
bounded by `G.deg e.u + G.deg e.v` plus `thresh` times the endpoint parent-edge score sums. -/
private theorem sum_deg_compVerts_le {n m thresh : ℕ} (G : GraphInput n) (hG : G.graph.IsAcyclic)
    (col : EdgeQuery n → Fin m) (e : EdgeQuery n)
    (hu_low : G.deg e.u < thresh) (hv_low : G.deg e.v < thresh) :
    let H := filteredGraph G.graph (fun q ↦ decide (col q = col e))
      (fun v ↦ decide (G.deg v < thresh))
    let G' := G.graph.deleteEdges {s(e.u, e.v)}
    let hG' : G'.IsAcyclic := hG.anti (SimpleGraph.deleteEdges_le _)
    let Su : Finset (Fin n) := (compVerts G' e.u).erase e.u
    let Sv : Finset (Fin n) := (compVerts G' e.v).erase e.v
    (∑ x ∈ compVerts H e.u, (G.deg x : ℝ)) ≤
      (thresh : ℝ) + (thresh : ℝ) +
        (∑ x : Su, if col (treeParentEdge hG' e.u x) = col e ∧ G.deg x.1 < thresh then
          (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) * (thresh : ℝ) +
        (∑ x : Sv, if col (treeParentEdge hG' e.v x) = col e ∧ G.deg x.1 < thresh then
          (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) * (thresh : ℝ) := by
  classical
  intro H G' hG' Su Sv
  have hthresh_pos : (0 : ℝ) < (thresh : ℝ) := by exact_mod_cast (by omega : 0 < thresh)
  let H' := H.deleteEdges {s(e.u, e.v)}
  have hH'_le : H' ≤ G' := by
    intro a b hab
    rw [SimpleGraph.deleteEdges_adj] at hab ⊢
    exact ⟨filteredGraph_le _ _ _ hab.1, hab.2⟩
  have hsub_endpoint : ∀ root : Fin n, G.deg root < thresh →
      let S : Finset (Fin n) := (compVerts G' root).erase root
      ∑ x ∈ compVerts H' root, (G.deg x : ℝ) ≤
        (thresh : ℝ) +
          (∑ x : S, if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
            (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) * (thresh : ℝ) := by
    intro root hroot S
    have hsubS : (compVerts H' root).erase root ⊆ S := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxH⟩
      exact Finset.mem_erase.mpr ⟨hne, mem_compVerts.mpr ((mem_compVerts.mp hxH).mono hH'_le)⟩
    have hsplit_root : ∑ x ∈ compVerts H' root, (G.deg x : ℝ) =
        (G.deg root : ℝ) + ∑ x ∈ (compVerts H' root).erase root, (G.deg x : ℝ) :=
      (Finset.add_sum_erase _ _ (self_mem_compVerts H' root)).symm
    rw [hsplit_root]
    have hroot_le : (G.deg root : ℝ) ≤ (thresh : ℝ) := by exact_mod_cast hroot.le
    have hmul_eq : (∑ x : S, if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
          (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) * (thresh : ℝ) =
        ∑ x : S, if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
          (G.deg x.1 : ℝ) else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · exact div_mul_cancel₀ _ (ne_of_gt hthresh_pos)
      · simp
    rw [hmul_eq]
    have hrest : ∑ x ∈ (compVerts H' root).erase root, (G.deg x : ℝ) ≤
        ∑ x : S, if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
          (G.deg x.1 : ℝ) else 0 := by
      let Sgood : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ (compVerts H' root).erase root
      calc ∑ x ∈ (compVerts H' root).erase root, (G.deg x : ℝ)
          = ∑ x ∈ Sgood, (G.deg x.1 : ℝ) := by
              symm
              refine Finset.sum_nbij (fun x : S ↦ x.1)
                (fun x hx ↦ (Finset.mem_filter.mp hx).2)
                (fun x _ y _ h ↦ Subtype.ext h)
                (fun y hy ↦ ⟨⟨y, hsubS hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
                (fun _ _ ↦ rfl)
        _ ≤ ∑ x ∈ Sgood, (if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
              (G.deg x.1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxH' : x.1 ∈ compVerts H' root :=
                (Finset.mem_erase.mp (Finset.mem_filter.mp hx).2).2
              have hadjH' : H'.Adj x.1 (treeParent hG' root x) :=
                treeParentEdge_adj_of_mem_sub hG' hH'_le x hxH'
              have hadjH : H.Adj x.1 (treeParent hG' root x) :=
                (SimpleGraph.deleteEdges_adj.mp hadjH').1
              rcases (filteredGraph_adj G.graph _ _ _ _).mp hadjH with ⟨-, hxact, -, hne, hk⟩
              have hdeg : G.deg x.1 < thresh := by simpa using hxact
              have hcol : col (treeParentEdge hG' root x) = col e := by
                have hq_eq : EdgeQuery.ofNe hne = treeParentEdge hG' root x := rfl
                rw [hq_eq] at hk
                simpa using hk
              simp [hcol, hdeg]
        _ ≤ ∑ x : S, if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
              (G.deg x.1 : ℝ) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦ by split_ifs <;> positivity
    linarith
  have hcu := hsub_endpoint e.u hu_low
  have hcv := hsub_endpoint e.v hv_low
  have hunion : ∑ x ∈ compVerts H e.u, (G.deg x : ℝ) ≤
      ∑ x ∈ compVerts H' e.u, (G.deg x : ℝ) + ∑ x ∈ compVerts H' e.v, (G.deg x : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (compVerts_subset_deleteEdges_union H e.u e.v)
      fun x _ _ ↦ Nat.cast_nonneg (α := ℝ) (G.deg x)
    have h2 := Finset.sum_union_inter (s₁ := compVerts H' e.u) (s₂ := compVerts H' e.v)
      (f := fun x ↦ (G.deg x : ℝ))
    have h3 : (0 : ℝ) ≤ ∑ x ∈ compVerts H' e.u ∩ compVerts H' e.v, (G.deg x : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  linarith

/-- **Proposition 3.6** (`prop:ub-3`, `arXiv:2501.02136`): for any `n ≥ 2`, confidence exponent
`c ≥ 0`, and `1 ≤ r` (covering in particular the regime `r ≤ n^{1/2}`), there exists a randomized
LCA using only adjacency-list and degree probes with worst-case probe complexity at most
`190 * (c + 3) * ((n / r) * log n)` per edge query that `r`-orients every `n`-vertex forest with
probability at least `1 - n^{-c}`. -/
theorem prop_ub_3 {n : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c) (hr_ge1 : 1 ≤ r) :
    ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
      (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
      (∀ D ∈ A.support, ∀ G e,
        (D.probeCount G e : ℝ) ≤ 190 * (c + 3) * ((n : ℝ) / r * Real.log (n : ℝ))) ∧
      ∀ G : GraphInput n, G.graph.IsAcyclic →
        1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal := by
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hr_pos : (0 : ℝ) < r := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Case 1: `1 ≤ r < 5` (deterministic 1-orientation via full-component DFS, budget `4n + 3`).
  by_cases hr5 : r < 5
  · let D0 : DetLCA n (EdgeQuery n) EdgeDir := detForestSmallR (n + 1) 1 (4 * n + 3) (fun _ ↦ 0)
    refine ⟨PMF.pure D0, ?_, ?_, ?_⟩
    · intro D hD
      have hEq : D = D0 := by simpa using hD
      rw [hEq]
      exact detForestSmallR_usesOnlyListAndDegree _ _ _ _
    · intro D hD G e
      have hEq : D = D0 := by simpa using hD
      rw [hEq]
      have hpc : D0.probeCount G e ≤ 4 * n + 3 := DetLCA.probeCount_truncate_le _ _ _ _ _
      have hcast : (D0.probeCount G e : ℝ) ≤ 4 * (n : ℝ) + 3 := by exact_mod_cast hpc
      have h5 : (n : ℝ) / 5 ≤ (n : ℝ) / r :=
        div_le_div_of_nonneg_left hn_pos.le hr_pos hr5.le
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hprod : (n : ℝ) / 10 ≤ (n : ℝ) / r * Real.log (n : ℝ) := by nlinarith
      nlinarith
    · intro G hG
      have hori : D0.IsROrientationOn G r := by
        refine detForestSmallR_isROrientationOn_of_good (by omega) G hG (fun _ ↦ 0) ?_ ?_
        · have hempty : (Finset.univ.filter fun v : Fin n ↦ n + 1 ≤ G.deg v) = ∅ := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_le]
            exact Nat.lt_succ_of_le (G.deg_le v)
          rw [hempty]
          simpa using hr_ge1
        · intro e _ hu_low _
          simp only [detForestSmallRUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_probe,
            GraphInput.answer_degree, detForestSmallRBody, not_le.mpr hu_low,
            not_le.mpr (Nat.lt_succ_of_le (G.deg_le e.v)), ↓reduceIte, ProbeTree.probeCount_map]
          have hdfs := dfsThreshold_probeCount_le G (n + 1)
            (fun _ ↦ decide True) hu_low
          have hsum_le : ∑ x ∈ compVerts
              (filteredGraph G.graph (fun _ ↦ decide True)
                (fun v ↦ decide (G.deg v < n + 1))) e.u, G.deg x ≤ 2 * n := by
            classical
            calc _ ≤ ∑ v : Fin n, G.deg v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              _ ≤ 2 * n := by
                  have hArb : HasArboricityLe G.graph 1 := hasArboricityLe_one_iff.mpr hG
                  have h4 := hArb.sum_degree_le_mul
                  simp only [Fintype.card_fin, mul_one] at h4
                  simpa [G.deg_eq_degree] using h4
          omega
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : D0 ∈ {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r} := hori
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      have hnc : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := by positivity
      linarith
  · push Not at hr5
    -- Case 2: `n < r` (trivial `0`-probe orientation).
    by_cases hrn : (n : ℝ) < r
    · let D0 : DetLCA n (EdgeQuery n) EdgeDir := ⟨fun _ ↦ ProbeTree.ret .forward⟩
      refine ⟨PMF.pure D0, ?_, ?_, ?_⟩
      · intro D hD
        have hEq : D = D0 := by simpa using hD
        rw [hEq, DetLCA.usesOnlyListAndDegree_iff]
        intro e
        exact ProbeTree.usesOnlyListAndDegree_ret EdgeDir.forward
      · intro D hD G e
        have hEq : D = D0 := by simpa using hD
        rw [hEq]
        have hpc : D0.probeCount G e = 0 := by
          simp [D0, DetLCA.probeCount_mk, ProbeTree.probeCount_ret]
        rw [hpc, Nat.cast_zero]
        have hpos : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
        positivity
      · intro G _
        have hori : D0.IsROrientationOn G r := by
          classical
          rw [DetLCA.isROrientationOn_iff]
          intro v
          rw [D0.outDegree_toOrientation G v]
          have hsub : (Finset.univ.filter fun w : Fin n ↦
              ∃ h : G.graph.Adj v w,
                (v < w ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
                (w < v ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .backward)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hcard : (Finset.univ.filter fun w : Fin n ↦
              ∃ h : G.graph.Adj v w,
                (v < w ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
                (w < v ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .backward)).card ≤ n := by
            simpa using Finset.card_le_card hsub
          have hcast : ((Finset.univ.filter fun w : Fin n ↦
              ∃ h : G.graph.Adj v w,
                (v < w ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
                (w < v ∧ D0.eval G (EdgeQuery.ofNe h.ne) = .backward)).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hcard
          linarith
        rw [PMF.toOuterMeasure_pure_apply]
        have hmem : D0 ∈ {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r} := hori
        simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
        have hnc : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := by positivity
        linarith
    · -- Case 3: `5 ≤ r ≤ n` (Algorithm 2 with `m = ⌊r / 5⌋`, `thresh = ⌈5 n / r⌉`).
      push Not at hrn
      let m : ℕ := Nat.floor (r / 5)
      have hm_ge1 : 1 ≤ m := Nat.le_floor (by linarith)
      let _ : NeZero m := ⟨by omega⟩
      have hm_le : (m : ℝ) ≤ r / 5 := Nat.floor_le (by linarith)
      have hm_gt : r / 10 < (m : ℝ) := by
        have hlt := Nat.lt_floor_add_one (r / 5)
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        linarith
      let thresh : ℕ := Nat.ceil (5 * (n : ℝ) / r)
      have hthresh_ge : 5 * (n : ℝ) / r ≤ (thresh : ℝ) := Nat.le_ceil _
      have hthresh_le : (thresh : ℝ) ≤ 6 * (n : ℝ) / r := by
        have hceil : (thresh : ℝ) ≤ 5 * (n : ℝ) / r + 1 :=
          (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 5 * (n : ℝ) / r by positivity)).le
        have hone : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr hrn
        have h5 : 5 * (n : ℝ) / r = 5 * ((n : ℝ) / r) := by ring
        have h6 : 6 * (n : ℝ) / r = 6 * ((n : ℝ) / r) := by ring
        linarith
      let δ : ℝ := (c + 3) * Real.log (n : ℝ)
      have hδ_ge : (3 / 2 : ℝ) ≤ δ := by
        have : (3 : ℝ) ≤ c + 3 := by linarith
        nlinarith
      let B : ℕ := 3 + 2 * Nat.ceil ((10 + 8 * δ) * (thresh : ℝ))
      refine ⟨randForestSmallR thresh m B, ?_, ?_, ?_⟩
      · intro D hD
        rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
        exact detForestSmallR_usesOnlyListAndDegree thresh m B col
      · intro D hD G e
        rcases (PMF.mem_support_map_iff _ _ _).mp hD with ⟨col, -, rfl⟩
        have hpc : (detForestSmallR thresh m B col).probeCount G e ≤ B :=
          DetLCA.probeCount_truncate_le _ _ _ _ _
        have hcast : ((detForestSmallR thresh m B col).probeCount G e : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast hpc
        have hB_le : (B : ℝ) ≤ 190 * (c + 3) * ((n : ℝ) / r * Real.log (n : ℝ)) := by
          have hnonneg : 0 ≤ (10 + 8 * δ) * (thresh : ℝ) := by positivity
          have hceil := (Nat.ceil_lt_add_one hnonneg).le
          have hB_cast : (B : ℝ) = 3 + 2 * (Nat.ceil ((10 + 8 * δ) * (thresh : ℝ)) : ℝ) := by
            simp only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          have h10 : 10 + 8 * δ ≤ 15 * δ := by linarith
          have hprod_le : (10 + 8 * δ) * (thresh : ℝ) ≤ 90 * δ * ((n : ℝ) / r) := by
            calc (10 + 8 * δ) * (thresh : ℝ)
                ≤ (15 * δ) * (6 * (n : ℝ) / r) :=
                  mul_le_mul h10 hthresh_le (Nat.cast_nonneg _) (by linarith)
              _ = 90 * δ * ((n : ℝ) / r) := by ring
          have hone : (1 : ℝ) ≤ (n : ℝ) / r := (one_le_div hr_pos).mpr hrn
          have hδ_prod : (3 / 2 : ℝ) ≤ δ * ((n : ℝ) / r) := by nlinarith
          have hrew : δ * ((n : ℝ) / r) = (c + 3) * ((n : ℝ) / r * Real.log (n : ℝ)) := by
            simp only [δ]; ring
          linarith
        exact hcast.trans hB_le
      · intro G hG
        classical
        have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (randForestSmallR (n := n) thresh m B)
          {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}
        suffices hfail :
            ((randForestSmallR (n := n) thresh m B).toOuterMeasure
              {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}ᶜ).toReal ≤
            (n : ℝ) ^ (-c) by linarith
        rw [randForestSmallR, PMF.toOuterMeasure_map_apply]
        -- Bound `|Lset| + m ≤ r`.
        have hL_bound :
            ((Finset.univ.filter fun v : Fin n ↦ thresh ≤ G.deg v).card : ℝ) + (m : ℝ) ≤ r := by
          set Lset : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ thresh ≤ G.deg v
          have hsum_deg : ∑ v : Fin n, (G.deg v : ℝ) ≤ 2 * (n : ℝ) := by
            have hArb : HasArboricityLe G.graph 1 := hasArboricityLe_one_iff.mpr hG
            have h4 := hArb.sum_degree_le_mul
            simp only [Fintype.card_fin, mul_one] at h4
            have h5 : ∑ v : Fin n, G.deg v ≤ 2 * n := by simpa [G.deg_eq_degree] using h4
            exact_mod_cast h5
          have hmul : (Lset.card : ℝ) * (5 * (n : ℝ) / r) ≤ 2 * (n : ℝ) := by
            calc (Lset.card : ℝ) * (5 * (n : ℝ) / r)
                ≤ (Lset.card : ℝ) * (thresh : ℝ) :=
                  mul_le_mul_of_nonneg_left hthresh_ge (Nat.cast_nonneg _)
              _ = ∑ _v ∈ Lset, (thresh : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ v ∈ Lset, (G.deg v : ℝ) :=
                  Finset.sum_le_sum fun v hv ↦ by exact_mod_cast (Finset.mem_filter.mp hv).2
              _ ≤ ∑ v : Fin n, (G.deg v : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
              _ ≤ 2 * (n : ℝ) := hsum_deg
          have hL_le : (Lset.card : ℝ) ≤ 2 * r / 5 := by
            have h1 := (mul_le_mul_iff_left₀ hr_pos).mpr hmul
            have hl : (Lset.card : ℝ) * (5 * (n : ℝ) / r) * r =
                (Lset.card : ℝ) * (5 * (n : ℝ)) := by field_simp
            have h2 : (Lset.card : ℝ) * (5 * (n : ℝ)) ≤ (2 * r / 5) * (5 * (n : ℝ)) := by
              have : (2 * r / 5) * (5 * (n : ℝ)) = 2 * (n : ℝ) * r := by ring
              linarith
            exact le_of_mul_le_mul_right h2 (by positivity)
          linarith
        let badPair : EdgeQuery n × Bool → Set (EdgeQuery n → Fin m) := fun p ↦
          let e := p.1
          let root := if p.2 then e.u else e.v
          let G' := G.graph.deleteEdges {s(e.u, e.v)}
          let hG' : G'.IsAcyclic := hG.anti (SimpleGraph.deleteEdges_le _)
          let S : Finset (Fin n) := (compVerts G' root).erase root
          {col : EdgeQuery n → Fin m |
            (1 + δ) * 4 ≤ ∑ x : S,
              if col (treeParentEdge hG' root x) = col e ∧ G.deg x.1 < thresh then
                (G.deg x.1 : ℝ) / (thresh : ℝ) else 0}
        have hsub : detForestSmallR thresh m B ⁻¹'
            {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r}ᶜ ⊆
            ⋃ p ∈ (Finset.univ : Finset (EdgeQuery n × Bool)), badPair p := by
          intro col hcol
          by_contra hnot
          apply hcol
          refine detForestSmallR_isROrientationOn_of_good (by omega) G hG col hL_bound ?_
          intro e hadj hu_low hv_low
          have hnot_u : col ∉ badPair (e, true) := fun h ↦
            hnot (Set.mem_biUnion (Finset.mem_univ (e, true)) h)
          have hnot_v : col ∉ badPair (e, false) := fun h ↦
            hnot (Set.mem_biUnion (Finset.mem_univ (e, false)) h)
          have hnot_u' : (∑ x : (compVerts (G.graph.deleteEdges {s(e.u, e.v)}) e.u).erase e.u,
              if col (treeParentEdge (hG.anti (SimpleGraph.deleteEdges_le _)) e.u x) = col e ∧
                  G.deg x.1 < thresh then (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) <
              (1 + δ) * 4 := by
            simpa [badPair] using hnot_u
          have hnot_v' : (∑ x : (compVerts (G.graph.deleteEdges {s(e.u, e.v)}) e.v).erase e.v,
              if col (treeParentEdge (hG.anti (SimpleGraph.deleteEdges_le _)) e.v x) = col e ∧
                  G.deg x.1 < thresh then (G.deg x.1 : ℝ) / (thresh : ℝ) else 0) <
              (1 + δ) * 4 := by
            simpa [badPair] using hnot_v
          simp only [detForestSmallRUnbounded, DetLCA.probeCount_mk, ProbeTree.probeCount_probe,
            GraphInput.answer_degree, detForestSmallRBody, not_le.mpr hu_low, not_le.mpr hv_low,
            ↓reduceIte, ProbeTree.probeCount_map]
          have hdfs := dfsThreshold_probeCount_le G thresh
            (fun q ↦ decide (col q = col e)) hu_low
          have hsum_deg := sum_deg_compVerts_le G hG col e hu_low hv_low
          have hthresh_nonneg : (0 : ℝ) ≤ (thresh : ℝ) := Nat.cast_nonneg thresh
          have hsum_le : (∑ x ∈ compVerts
              (filteredGraph G.graph (fun q ↦ decide (col q = col e))
                (fun v ↦ decide (G.deg v < thresh))) e.u, (G.deg x : ℝ)) ≤
              (10 + 8 * δ) * (thresh : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right hnot_u'.le hthresh_nonneg
            have h2 := mul_le_mul_of_nonneg_right hnot_v'.le hthresh_nonneg
            linarith
          have hsum_nat : ∑ x ∈ compVerts
              (filteredGraph G.graph (fun q ↦ decide (col q = col e))
                (fun v ↦ decide (G.deg v < thresh))) e.u, G.deg x ≤
              Nat.ceil ((10 + 8 * δ) * (thresh : ℝ)) := by
            have hcast : ((∑ x ∈ compVerts
                (filteredGraph G.graph (fun q ↦ decide (col q = col e))
                  (fun v ↦ decide (G.deg v < thresh))) e.u, G.deg x : ℕ) : ℝ) ≤
                (10 + 8 * δ) * (thresh : ℝ) := by
              simpa [Nat.cast_sum] using hsum_le
            exact_mod_cast hcast.trans (Nat.le_ceil _)
          omega
        have hmono := ENNReal.toReal_mono
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).toOuterMeasure.mono hsub)
        refine hmono.trans ((pmf_toOuterMeasure_biUnion_toReal_le _ Finset.univ badPair).trans ?_)
        calc ∑ p : EdgeQuery n × Bool,
                ((Cslib.Probability.PMF.uniformOfFintype (EdgeQuery n → Fin m)).toOuterMeasure
                  (badPair p)).toReal
            ≤ ∑ _p : EdgeQuery n × Bool, (n : ℝ) ^ (-(c + 3)) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              exact forest_endpoint_tail_le hn hc hr5 hm_gt hthresh_ge G hG p.1
                (if p.2 then p.1.u else p.1.v)
          _ = (Fintype.card (EdgeQuery n × Bool) : ℝ) * (n : ℝ) ^ (-(c + 3)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (2 * (n : ℝ) ^ 2) * (n : ℝ) ^ (-(c + 3)) := by
              have hcard : Fintype.card (EdgeQuery n × Bool) ≤ 2 * n ^ 2 := by
                rw [Fintype.card_prod, Fintype.card_bool]
                have := card_edgeQuery_le_sq n
                omega
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ ((n : ℝ) ^ 3) * (n : ℝ) ^ (-(c + 3)) := by
              have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have hle : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
              exact mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (n : ℝ) ^ (-c) := by
              rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast (n : ℝ) 3).symm,
                ← Real.rpow_add hn_pos]
              congr 1; ring

/-! ### Theorem 1.2 (`thm:upper-bound-arb`): combined unbounded-degree upper bounds -/

/-- **Theorem 1.2** (`thm:upper-bound-arb`, `arXiv:2501.02136`, rephrasing of Propositions 3.4,
3.5, and 3.6):
1. For any `n ≥ 2`, arboricity `α ≥ 1`, confidence exponent `c ≥ 0`, and
   `r ≥ 10 (α^2 n)^{1/3}`, there is a randomized LCA (using only adjacency-list and degree probes)
   that `r`-orients every `n`-vertex graph of arboricity at most `α` with probability at least
   `1 - n^{-c}` using at most `(16 + 1200 (c + 2)) * (max (α n / r^2) 1 * log n)` probes per edge
   query.
2. Moreover, for forests (`α = 1`, `G.graph.IsAcyclic`), for every `r ≥ 1` there is a randomized
   LCA (using only adjacency-list and degree probes) that `r`-orients every `n`-vertex forest with
   probability at least `1 - n^{-c}` using at most `190 * (c + 3) * ((n / r) * log n)` probes per
   edge query. -/
theorem thm_upper_bound_arb {n α : ℕ} {r c : ℝ} (hn : 2 ≤ n) (hα : 1 ≤ α) (hc : 0 ≤ c) :
    (10 * ((α : ℝ) ^ 2 * n) ^ ((1 : ℝ) / 3) ≤ r →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (16 + 1200 * (c + 2)) * (max ((α : ℝ) * n / r ^ 2) 1 * Real.log (n : ℝ))) ∧
        ∀ G : GraphInput n, HasArboricityLe G.graph α →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal) ∧
    (1 ≤ r →
      ∃ A : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤ 190 * (c + 3) * ((n : ℝ) / r * Real.log (n : ℝ))) ∧
        ∀ G : GraphInput n, G.graph.IsAcyclic →
          1 - (n : ℝ) ^ (-c) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal) := by
  refine ⟨?_, fun hr1 ↦ prop_ub_3 hn hc hr1⟩
  intro hr_low
  by_cases hr_hi : r ≤ Real.sqrt (2 * (α : ℝ) * n)
  · obtain ⟨A, huse, hpc, hsucc⟩ := prop_ub_2 hn hα hc hr_low hr_hi
    refine ⟨A, huse, fun D hD G e ↦ (hpc D hD G e).trans ?_, hsucc⟩
    have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith [half_le_log_of_two_le hn]
    have hmax : (α : ℝ) * n / r ^ 2 ≤ max ((α : ℝ) * n / r ^ 2) 1 := le_max_left _ _
    have hcoeff : (0 : ℝ) ≤ 16 + 1200 * (c + 2) := by linarith
    gcongr
  · push Not at hr_hi
    obtain ⟨A, huse, hpc, hori⟩ := prop_ub_1 n α
    refine ⟨PMF.pure A, ?_, ?_, ?_⟩
    · intro D hD
      have hEq : D = A := by simpa using hD
      rw [hEq]
      exact huse
    · intro D hD G e
      have hEq : D = A := by simpa using hD
      rw [hEq]
      have h2 : (A.probeCount G e : ℝ) ≤ 2 := by exact_mod_cast hpc G e
      have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
      have hmax : (1 : ℝ) ≤ max ((α : ℝ) * n / r ^ 2) 1 := le_max_right _ _
      have hprod : (1 / 2 : ℝ) ≤ max ((α : ℝ) * n / r ^ 2) 1 * Real.log (n : ℝ) := by nlinarith
      nlinarith
    · intro G hG
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : A ∈ {D : DetLCA n (EdgeQuery n) EdgeDir | D.IsROrientationOn G r} :=
        (hori G hG).mono hr_hi.le
      simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
      have hnc : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := by positivity
      linarith

end Papers.arxiv_2501_02136
