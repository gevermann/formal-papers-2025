module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import CslibFrontier.Algorithms.WordRAM.Dijkstra.LogLinear
public import Papers.arxiv_2506_12921.Algorithm

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Complexity Bridge to `CslibFrontier` Dijkstra (Binary Heap and Word-RAM)

This file bridges the simplicial shortest-path problem of Chakraborty, Choudhury, and Mukherjee
(`arXiv:2506.12921`, Section 3 Complexity paragraph) for natural-number weights to the verified
graph Dijkstra implementations in `CslibFrontier`:

- `toDijkstraListInstance`: converts a finite `ℕ`-weighted `d`-complex `(K, wNat)` with a source
  `σ₀` and vertex indexing `e : SimplexOfDim K (d - 1) ≃ Fin n` into a
  `Cslib.Algorithms.Dijkstra.ListInstance` `G` on `n = |X_{d-1}|` vertices and
  `G.m = d * (d + 1) * |X^d|` directed edges (`toDijkstraListInstance_m`).
- `toDijkstraListInstance_dist_eq`: proves exact distance equivalence between
  `Cslib.Algorithms.Dijkstra.ListInstance.dist` and `weightedDist (ofNatWeight K d wNat) hd`.
- `simplicial_dijkstra_cslib_correct`: transfers `Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`
  to weighted `d`-complexes.
- `simplicial_dijkstra_binaryHeap_costHoare` and `simplicial_dijkstra_binaryHeap_logLinear`:
  transfers `Cslib.Algorithms.Lean.Dijkstra.costHoare_dijkstra` and `exists_costHoare_logLinear`,
  giving `O((d * (d + 1) * m + 1) log₂ n)` binary-heap operation cost (hence `O_d((n + m) log₂ n)`
  for fixed dimension `d`).
- `simplicial_dijkstra_wordRAM_logLinear`: transfers
  `Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement` to give a concrete Word-RAM program
  computing all simplicial shortest-path distances in `O((d * (d + 1) * m + 1) (⌊log₂ n⌋ + 1))`
  instructions.
-/

public section

namespace Papers.arxiv_2506_12921

section NatWeights

variable {ι : Type*}

/-- Promote a `ℕ`-valued weight function on `d`-simplices to a real-valued `WeightedDComplex`. -/
abbrev ofNatWeight (K : AbstractSimplicialComplex ι) (d : ℕ)
    (wNat : SimplexOfDim K d → ℕ) : WeightedDComplex ι d :=
  ⟨K, fun τ => (wNat τ : ℝ)⟩

/-- Every `ℕ`-weighted `d`-complex has nonnegative real weights. -/
theorem nonnegWeight_ofNatWeight (K : AbstractSimplicialComplex ι) (d : ℕ)
    (wNat : SimplexOfDim K d → ℕ) : (ofNatWeight K d wNat).NonnegWeight :=
  WeightedDComplex.nonnegWeight_iff.mpr fun τ => Nat.cast_nonneg (wNat τ)

end NatWeights

section ListInstanceReduction

variable {ι : Type*} [DecidableEq ι]

/-- The adjacency-list Dijkstra instance (`Cslib.Algorithms.Dijkstra.ListInstance`) associated to
a finite `ℕ`-weighted `d`-complex `(K, wNat)`, vertex enumeration `e : X_{d-1} ≃ Fin n`, and
starting `(d - 1)`-simplex `σ₀`. -/
@[expose]
noncomputable def toDijkstraListInstance [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) : Cslib.Algorithms.Dijkstra.ListInstance where
  n := n
  adj u := (neighborSet K d (e.symm u)).toList.map fun σ' =>
    let _ := Classical.propDecidable (IsNeighbor K d (e.symm u) σ')
    if h : IsNeighbor K d (e.symm u) σ' then (e σ', wNat h.toDSimplex)
    else (e σ', 0)
  source := e σ₀

/-- The number of vertices of `toDijkstraListInstance` is `n = |X_{d-1}|`. -/
theorem toDijkstraListInstance_n [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) :
    (toDijkstraListInstance wNat e σ₀).n = Nat.card (SimplexOfDim K (d - 1)) := by
  classical
  have hfin : Finite (SimplexOfDim K (d - 1)) := finite_simplexOfDim K (d - 1)
  cases nonempty_fintype (SimplexOfDim K (d - 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_fin]
  rfl

/-- The total number of directed adjacency-list edges of `toDijkstraListInstance` equals
`d * (d + 1) * |X^d|`. -/
theorem toDijkstraListInstance_m [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) :
    (toDijkstraListInstance wNat e σ₀).m = d * (d + 1) * Nat.card (SimplexOfDim K d) := by
  classical
  have hfin : Finite (SimplexOfDim K (d - 1)) := finite_simplexOfDim K (d - 1)
  cases nonempty_fintype (SimplexOfDim K (d - 1))
  change ∑ u : Fin n, ((neighborSet K d (e.symm u)).toList.map _).length = _
  simp only [List.length_map, Finset.length_toList]
  rw [Equiv.sum_comp e.symm (fun σ => (neighborSet K d σ).card)]
  have huniv : allSimplices K (d - 1) = Finset.univ := by
    ext x; simp [mem_allSimplices]
  rw [← huniv, sum_card_neighborSet_eq K hd]

/-- Adjacency-list membership characterization for `toDijkstraListInstance`. -/
private theorem mem_adj_toDijkstraListInstance_iff [Finite ι] {K : AbstractSimplicialComplex ι}
    {d n : ℕ} (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) (u v : Fin n) (c : ℕ) :
    (v, c) ∈ (toDijkstraListInstance wNat e σ₀).adj u ↔
      ∃ h : IsNeighbor K d (e.symm u) (e.symm v), c = wNat h.toDSimplex := by
  change (v, c) ∈ (neighborSet K d (e.symm u)).toList.map _ ↔ _
  simp only [List.mem_map, Finset.mem_toList, mem_neighborSet]
  constructor
  · rintro ⟨σ', hnb, heq⟩
    simp only [hnb, ↓reduceDIte, Prod.mk.injEq] at heq
    have hσ' : σ' = e.symm v := by rw [← heq.1, Equiv.symm_apply_apply]
    subst hσ'
    exact ⟨hnb, heq.2.symm⟩
  · rintro ⟨hnb, rfl⟩
    refine ⟨e.symm v, hnb, ?_⟩
    simp only [hnb, ↓reduceDIte, Equiv.apply_symm_apply]

/-- The weight matrix entry of `(toDijkstraListInstance wNat e σ₀).toInstance` at `(e σ₁, e σ₂)`
is `some (wNat h.toDSimplex)` whenever `h : IsNeighbor K d σ₁ σ₂`. -/
theorem toDijkstraListInstance_weight_some [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ σ₁ σ₂ : SimplexOfDim K (d - 1)) (h : IsNeighbor K d σ₁ σ₂) :
    (toDijkstraListInstance wNat e σ₀).toInstance.weight (e σ₁) (e σ₂) =
      some (wNat h.toDSimplex) := by
  refine (Cslib.Algorithms.Dijkstra.ListInstance.lightest_eq_some_iff
    (G := toDijkstraListInstance wNat e σ₀) (u := e σ₁) (v := e σ₂)).mpr ?_
  constructor
  · refine (mem_adj_toDijkstraListInstance_iff wNat e σ₀ (e σ₁) (e σ₂) _).mpr ?_
    refine ⟨by simpa only [Equiv.symm_apply_apply] using h, ?_⟩
    congr 1
    exact Subtype.ext (by simp [Equiv.symm_apply_apply])
  · intro c' hc'
    obtain ⟨h', rfl⟩ := (mem_adj_toDijkstraListInstance_iff wNat e σ₀ (e σ₁) (e σ₂) c').mp hc'
    have hEq : h.toDSimplex = h'.toDSimplex :=
      Subtype.ext (by simp [Equiv.symm_apply_apply])
    rw [hEq]

/-- The weight matrix entry of `(toDijkstraListInstance wNat e σ₀).toInstance` at `(e σ₁, e σ₂)`
is `none` when `σ₁` and `σ₂` are not neighbors. -/
theorem toDijkstraListInstance_weight_none [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ σ₁ σ₂ : SimplexOfDim K (d - 1)) (h : ¬ IsNeighbor K d σ₁ σ₂) :
    (toDijkstraListInstance wNat e σ₀).toInstance.weight (e σ₁) (e σ₂) = none := by
  refine (Cslib.Algorithms.Dijkstra.ListInstance.lightest_eq_none_iff
    (G := toDijkstraListInstance wNat e σ₀) (u := e σ₁) (v := e σ₂)).mpr ?_
  intro c hc
  obtain ⟨hnb, _⟩ := (mem_adj_toDijkstraListInstance_iff wNat e σ₀ (e σ₁) (e σ₂) c).mp hc
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hnb
  exact h hnb

private theorem walkWeight_copy {d : ℕ} (W : WeightedDComplex ι d) (hd : 1 ≤ d)
    {a a' b b' : SimplexOfDim W.complex (d - 1)}
    (p : (neighborGraph W.complex d hd).Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight W hd (p.copy ha hb) = walkWeight W hd p := by
  subst ha hb
  rfl

/-- Convert a `Quiver.Path` in `(toDijkstraListInstance wNat e σ₀).toInstance` into a walk in
`neighborGraph K d hd` of identical weight. -/
private theorem exists_walk_of_quiverPath [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1))
    {u v : (toDijkstraListInstance wNat e σ₀).toInstance.Vertex}
    (p : Quiver.Path u v) :
    ∃ (w : (neighborGraph K d hd).Walk (e.symm u) (e.symm v)) (k : ℕ),
      p.addWeight (toDijkstraListInstance wNat e σ₀).toInstance.arrowWeight = (k : ℕ∞) ∧
      walkWeight (ofNatWeight K d wNat) hd w = (k : ℝ) := by
  induction p with
  | nil =>
    refine ⟨.nil, 0, ?_, ?_⟩
    · exact Quiver.Path.addWeight_nil _ _
    · simpa only [Nat.cast_zero] using walkWeight_nil (ofNatWeight K d wNat) hd _
  | @cons b c p' arr ih =>
    obtain ⟨w', k', hk', hww'⟩ := ih
    let bF : Fin n := b
    let cF : Fin n := c
    have hbF : e (e.symm bF) = bF := Equiv.apply_symm_apply e bF
    have hcF : e (e.symm cF) = cF := Equiv.apply_symm_apply e cF
    have hweight : (toDijkstraListInstance wNat e σ₀).toInstance.weight bF cF = some arr.1 := arr.2
    have hnb : IsNeighbor K d (e.symm bF) (e.symm cF) := by
      by_contra hnot
      have hnone := toDijkstraListInstance_weight_none wNat e σ₀ (e.symm bF) (e.symm cF) hnot
      rw [hbF, hcF] at hnone
      have hcontra : (none : Option ℕ) = some arr.1 := hnone.symm.trans hweight
      exact nomatch hcontra
    have hsome := toDijkstraListInstance_weight_some wNat e σ₀ (e.symm bF) (e.symm cF) hnb
    rw [hbF, hcF] at hsome
    have hceq : arr.1 = wNat hnb.toDSimplex := Option.some.inj (hweight.symm.trans hsome)
    refine ⟨w'.append (.cons (neighborGraph_adj.mpr hnb) .nil), k' + arr.1, ?_, ?_⟩
    · rw [Quiver.Path.addWeight_cons, hk']
      change (k' : ℕ∞) + (arr.1 : ℕ∞) = ((k' + arr.1 : ℕ) : ℕ∞)
      rw [Nat.cast_add]
    · rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hww', Nat.cast_add]
      change (k' : ℝ) + (wNat hnb.toDSimplex : ℝ) = (k' : ℝ) + (arr.1 : ℝ)
      rw [hceq]

/-- Convert a walk in `neighborGraph K d hd` into a `Quiver.Path` in
`(toDijkstraListInstance wNat e σ₀).toInstance` of identical weight. -/
private theorem exists_quiverPath_of_walk [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) {σ₁ σ₂ : SimplexOfDim K (d - 1)}
    (w : (neighborGraph K d hd).Walk σ₁ σ₂) :
    ∃ (p : Quiver.Path (V := (toDijkstraListInstance wNat e σ₀).toInstance.Vertex)
        (e σ₁) (e σ₂)) (k : ℕ),
      p.addWeight (toDijkstraListInstance wNat e σ₀).toInstance.arrowWeight = (k : ℕ∞) ∧
      walkWeight (ofNatWeight K d wNat) hd w = (k : ℝ) := by
  set I := (toDijkstraListInstance wNat e σ₀).toInstance
  induction w with
  | nil =>
    refine ⟨.nil, 0, ?_, ?_⟩
    · exact Quiver.Path.addWeight_nil _ _
    · simpa only [Nat.cast_zero] using walkWeight_nil (ofNatWeight K d wNat) hd _
  | @cons a b c hab w' ih =>
    obtain ⟨p', k', hk', hww'⟩ := ih
    have hnb : IsNeighbor K d a b := neighborGraph_adj.mp hab
    have hsome := toDijkstraListInstance_weight_some wNat e σ₀ a b hnb
    let ea : I.Vertex := e a
    let eb : I.Vertex := e b
    let arr : Quiver.Hom (V := I.Vertex) ea eb := ⟨wNat hnb.toDSimplex, hsome⟩
    let p1 : Quiver.Path (V := I.Vertex) ea eb := Quiver.Path.nil.cons arr
    refine ⟨p1.comp p', wNat hnb.toDSimplex + k', ?_, ?_⟩
    · have hcomp := Quiver.Path.addWeight_comp (V := I.Vertex) I.arrowWeight p1 p'
      have hcons := Quiver.Path.addWeight_cons (V := I.Vertex) I.arrowWeight
        (Quiver.Path.nil (a := ea)) arr
      have hnil := Quiver.Path.addWeight_nil (V := I.Vertex) I.arrowWeight ea
      rw [hcomp, show p1 = Quiver.Path.nil.cons arr from rfl, hcons, hnil, zero_add, hk']
      change (wNat hnb.toDSimplex : ℕ∞) + (k' : ℕ∞) = ((wNat hnb.toDSimplex + k' : ℕ) : ℕ∞)
      rw [Nat.cast_add]
    · rw [walkWeight_cons (ofNatWeight K d wNat) hd hab w', hww', Nat.cast_add]

/-- **Exact distance correspondence** between `Cslib.Algorithms.Dijkstra.ListInstance.dist` on
`toDijkstraListInstance wNat e σ₀` and `weightedDist` on the weighted `d`-complex
`ofNatWeight K d wNat`. -/
theorem toDijkstraListInstance_dist_eq [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ σ₁ σ₂ : SimplexOfDim K (d - 1)) :
    WithTop.map (Nat.cast : ℕ → ℝ)
        ((toDijkstraListInstance wNat e σ₀).dist (e σ₁) (e σ₂)) =
      weightedDist (ofNatWeight K d wNat) hd σ₁ σ₂ := by
  set G := toDijkstraListInstance wNat e σ₀
  have hnn := nonnegWeight_ofNatWeight K d wNat
  by_cases hreach : (neighborGraph K d hd).Reachable σ₁ σ₂
  · have hfin : weightedDist (ofNatWeight K d wNat) hd σ₁ σ₂ < ⊤ :=
      lt_top_iff_ne_top.mpr
        ((weightedDist_eq_top_iff_not_reachable hnn).not.mpr (not_not.mpr hreach))
    obtain ⟨q, hq⟩ := exists_shortest_dPath hfin
    obtain ⟨p₀, k₀, hp₀, hwk₀⟩ := exists_quiverPath_of_walk hd wNat e σ₀ q.1
    have hG_le : G.dist (e σ₁) (e σ₂) ≤ (k₀ : ℕ∞) := by
      rw [← hp₀]
      exact iInf_le _ p₀
    have hG_ne_top : G.dist (e σ₁) (e σ₂) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hG_le
    obtain ⟨m, hm⟩ : ∃ m : ℕ, G.dist (e σ₁) (e σ₂) = (m : ℕ∞) :=
      WithTop.ne_top_iff_exists.mp hG_ne_top |>.imp fun _ h => h.symm
    have hm_le : m ≤ k₀ := by
      have : (m : ℕ∞) ≤ (k₀ : ℕ∞) := hm ▸ hG_le
      exact_mod_cast this
    have hex_min : ∃ p : Quiver.Path (V := G.toInstance.Vertex) (e σ₁) (e σ₂),
        p.addWeight G.toInstance.arrowWeight = (m : ℕ∞) := by
      by_contra hno
      push Not at hno
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ G.dist (e σ₁) (e σ₂) := by
        refine le_iInf fun p => ?_
        have hle_m : (m : ℕ∞) ≤ p.addWeight G.toInstance.arrowWeight := hm ▸ iInf_le _ p
        have hne_m : p.addWeight G.toInstance.arrowWeight ≠ (m : ℕ∞) := hno p
        have hlt : (m : ℕ∞) < p.addWeight G.toInstance.arrowWeight :=
          lt_of_le_of_ne hle_m hne_m.symm
        cases hw : p.addWeight G.toInstance.arrowWeight with
        | top => exact le_top
        | coe r =>
          rw [hw] at hlt
          have hmr : m < r := by exact_mod_cast hlt
          exact_mod_cast (show m + 1 ≤ r by omega)
      rw [hm] at hge
      have : m + 1 ≤ m := by exact_mod_cast hge
      omega
    obtain ⟨pMin, hpMin⟩ := hex_min
    obtain ⟨wMin, kMin, hkMin, hwwMin⟩ := exists_walk_of_quiverPath hd wNat e σ₀ pMin
    have hkm : kMin = m := by
      have : (kMin : ℕ∞) = (m : ℕ∞) := hkMin.symm.trans hpMin
      exact_mod_cast this
    have hcopy : walkWeight (ofNatWeight K d wNat) hd
        (wMin.copy (Equiv.symm_apply_apply e σ₁) (Equiv.symm_apply_apply e σ₂)) =
        walkWeight (ofNatWeight K d wNat) hd wMin :=
      walkWeight_copy (ofNatWeight K d wNat) hd wMin _ _
    have hwd_le : weightedDist (ofNatWeight K d wNat) hd σ₁ σ₂ ≤ (m : ℝ) := by
      have h1 := weightedDist_le_walk hnn
        (wMin.copy (Equiv.symm_apply_apply e σ₁) (Equiv.symm_apply_apply e σ₂))
      rwa [hcopy, hwwMin, hkm] at h1
    rw [hm]
    change ((m : ℝ) : WithTop ℝ) = weightedDist (ofNatWeight K d wNat) hd σ₁ σ₂
    refine le_antisymm ?_ hwd_le
    rw [← hq, hwk₀]
    exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm_le)
  · have htop : weightedDist (ofNatWeight K d wNat) hd σ₁ σ₂ = ⊤ :=
      (weightedDist_eq_top_iff_not_reachable hnn).mpr hreach
    have hG_top : G.dist (e σ₁) (e σ₂) = ⊤ := by
      refine eq_top_iff.mpr (le_iInf fun p => ?_)
      obtain ⟨w, _, _, _⟩ := exists_walk_of_quiverPath hd wNat e σ₀ p
      exact absurd ⟨w.copy (Equiv.symm_apply_apply e σ₁) (Equiv.symm_apply_apply e σ₂)⟩ hreach
    rw [hG_top, htop]
    rfl

end ListInstanceReduction

section CslibFrontierComplexity

variable {ι : Type*} [DecidableEq ι]

open Cslib.Algorithms.Lean.Dijkstra Cslib.DataStructure Cslib.DataStructure.PriorityQueue

/-- **Correctness via `CslibFrontier` Dijkstra client**: running `Cslib.Algorithms.Lean.Dijkstra`
on `toDijkstraListInstance wNat e σ₀` terminates in a valid history whose distance map equals
`weightedDist (ofNatWeight K d wNat) hd σ₀` at every `(d - 1)`-simplex. -/
theorem simplicial_dijkstra_cslib_correct [Finite ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) {Kmax Vmax : ℕ}
    (hK : (toDijkstraListInstance wNat e σ₀).n *
      (toDijkstraListInstance wNat e σ₀).maxWeight ≤ Kmax)
    (hV : (toDijkstraListInstance wNat e σ₀).n *
      (toDijkstraListInstance wNat e σ₀).maxWeight < Vmax) :
    let G := toDijkstraListInstance wNat e σ₀
    (spec G.n Kmax Vmax).ValidHistory (init G)
        ((spec G.n Kmax Vmax).clientHistory (init G) (dijkstra G.source)) ∧
      HasDistances G ((spec G.n Kmax Vmax).clientState (init G) (dijkstra G.source)) ∧
      ∀ σ : SimplexOfDim K (d - 1),
        WithTop.map (Nat.cast : ℕ → ℝ) (G.dist (e σ₀) (e σ)) =
          weightedDist (ofNatWeight K d wNat) hd σ₀ σ := by
  have hc := dijkstra_correct (toDijkstraListInstance wNat e σ₀) hK hV
  exact ⟨hc.1, hc.2, fun σ => toDijkstraListInstance_dist_eq hd wNat e σ₀ σ₀ σ⟩

/-- **Exact priority-queue cost Hoare triple on weighted `d`-complexes**: under priority-queue
charges bounded by `cI`, `cE`, `cD` per insert / extract-min / decrease-key operation, the
`CslibFrontier` Dijkstra client on a `ℕ`-weighted `d`-complex with `n = |X_{d-1}|` and
`m = |X^d|` is correct and incurs total charge at most
`budget cI cE cD n (d * (d + 1) * m)`. -/
theorem simplicial_dijkstra_binaryHeap_costHoare [Finite ι] {K : AbstractSimplicialComplex ι}
    {d n : ℕ} (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) {Kmax Vmax : ℕ}
    (hK : (toDijkstraListInstance wNat e σ₀).n *
      (toDijkstraListInstance wNat e σ₀).maxWeight ≤ Kmax)
    (hV : (toDijkstraListInstance wNat e σ₀).n *
      (toDijkstraListInstance wNat e σ₀).maxWeight < Vmax)
    (pqCharge : IndexedMinPQ.State (toDijkstraListInstance wNat e σ₀).n →
      IndexedMinPQ.Op (toDijkstraListInstance wNat e σ₀).n → ℕ)
    {cI cE cD : ℕ}
    (hI : ∀ q v k, pqCharge q (.insert v k) ≤ cI)
    (hE : ∀ q, pqCharge q .extractMin ≤ cE)
    (hD : ∀ q v k, pqCharge q (.decreaseKey v k) ≤ cD) :
    let G := toDijkstraListInstance wNat e σ₀
    (spec G.n Kmax Vmax).CostHoare (charge pqCharge) (· = init G) (dijkstra G.source)
      (fun _ => HasDistances G)
      (fun _ => budget cI cE cD
        (Nat.card (SimplexOfDim K (d - 1))) (d * (d + 1) * Nat.card (SimplexOfDim K d))) := by
  have h := costHoare_dijkstra (toDijkstraListInstance wNat e σ₀) hK hV pqCharge hI hE hD
  have hn := toDijkstraListInstance_n wNat e σ₀
  have hm := toDijkstraListInstance_m hd wNat e σ₀
  simpa only [hn, hm] using h

/-- **Asymptotic binary-heap runtime bound** (`O((d * (d + 1) * m + 1) log₂ n)`, hence
`O_d((n + m) log₂ n)` for fixed dimension `d`): transferred directly from
`Cslib.Algorithms.Lean.Dijkstra.exists_costHoare_logLinear`. -/
theorem simplicial_dijkstra_binaryHeap_logLinear (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, E) : ℕ × ℕ) => ((E + 1) * Nat.log 2 n : ℝ)) ∧
      ∀ {ι : Type*} [Finite ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d n : ℕ},
        1 ≤ d → ∀ (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
        (σ₀ : SimplexOfDim K (d - 1)) (Kmax Vmax : ℕ),
        (toDijkstraListInstance wNat e σ₀).n *
          (toDijkstraListInstance wNat e σ₀).maxWeight ≤ Kmax →
        (toDijkstraListInstance wNat e σ₀).n *
          (toDijkstraListInstance wNat e σ₀).maxWeight < Vmax →
        ∀ pqCharge : IndexedMinPQ.State (toDijkstraListInstance wNat e σ₀).n →
            IndexedMinPQ.Op (toDijkstraListInstance wNat e σ₀).n → ℕ,
          (∀ q o, pqCharge q o ≤ C * (Nat.log 2 (toDijkstraListInstance wNat e σ₀).n + 1)) →
          (spec (toDijkstraListInstance wNat e σ₀).n Kmax Vmax).CostHoare
            (charge pqCharge) (· = init (toDijkstraListInstance wNat e σ₀))
            (dijkstra (toDijkstraListInstance wNat e σ₀).source)
            (fun _ => HasDistances (toDijkstraListInstance wNat e σ₀))
            (fun _ => f (Nat.card (SimplexOfDim K (d - 1)),
              d * (d + 1) * Nat.card (SimplexOfDim K d))) := by
  obtain ⟨f, hmono, hbigO, hcost⟩ := exists_costHoare_logLinear C
  refine ⟨f, hmono, hbigO, ?_⟩
  intro ι _ _ K d n hd wNat e σ₀ Kmax Vmax hK hV pqCharge hpq
  have h := hcost (toDijkstraListInstance wNat e σ₀) Kmax Vmax hK hV pqCharge hpq
  have hn := toDijkstraListInstance_n wNat e σ₀
  have hm := toDijkstraListInstance_m hd wNat e σ₀
  simpa only [hn, hm] using h

/-- **Word-RAM log-linear shortest-path theorem for weighted `d`-complexes**: instantiates
`Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement` on `toDijkstraListInstance wNat e σ₀`,
showing there is a single flat Word-RAM program that computes all shortest `d`-path distances
from `σ₀` in `O((d * (d + 1) * |X^d| + 1) (⌊log₂ |X_{d-1}|⌋ + 1))` instructions. -/
theorem simplicial_dijkstra_wordRAM_logLinear :
    ∃ (r : ℕ) (prog : Cslib.WordRAM.Program .exact r) (C : ℕ),
      ∀ {ι : Type*} [Finite ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {d n : ℕ}
        (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
        (σ₀ : SimplexOfDim K (d - 1)) (w : ℕ),
        Cslib.WordRAM.Fits w
          (8 * ((toDijkstraListInstance wNat e σ₀).n + (toDijkstraListInstance wNat e σ₀).m + 2) *
            ((toDijkstraListInstance wNat e σ₀).maxWeight + 2)) →
        ∃ t steps,
          Cslib.WordRAM.Runs w prog (.init (toDijkstraListInstance wNat e σ₀).encode) t steps ∧
          (∃ v, Cslib.WordRAM.step w prog t = .halt v) ∧
          steps + 1 ≤ C * (d * (d + 1) * Nat.card (SimplexOfDim K d) + 1) *
            (Nat.log 2 (Nat.card (SimplexOfDim K (d - 1))) + 1) ∧
          ∀ σ : SimplexOfDim K (d - 1),
            WithTop.map (Nat.cast : ℕ → ℝ)
              (Cslib.Algorithms.WordRAM.Dijkstra.decodeDist
                (t.data.mem ((toDijkstraListInstance wNat e σ₀).outAddr (e σ)))) =
              weightedDist (ofNatWeight K d wNat) hd σ₀ σ := by
  obtain ⟨r, prog, C, hspec⟩ := Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement
  refine ⟨r, prog, C, ?_⟩
  intro ι _ _ K d n hd wNat e σ₀ w hFits
  obtain ⟨t, steps, hrun, hhalt, htime, hdist⟩ := hspec (toDijkstraListInstance wNat e σ₀) w hFits
  have hn := toDijkstraListInstance_n wNat e σ₀
  have hm := toDijkstraListInstance_m hd wNat e σ₀
  refine ⟨t, steps, hrun, hhalt, ?_, ?_⟩
  · simpa only [hn, hm] using htime
  · intro σ
    rw [hdist (e σ), Cslib.Algorithms.WordRAM.Dijkstra.decodeDist_encodeDist]
    exact toDijkstraListInstance_dist_eq hd wNat e σ₀ σ₀ σ

end CslibFrontierComplexity

end Papers.arxiv_2506_12921
