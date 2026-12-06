module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukrit Chakraborty, Prasanta Choudhury,
   Arindam Mukherjee, "Shortest Paths in a Weighted Simplicial Complex", arXiv:2506.12921v1,
   https://arxiv.org/abs/2506.12921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Dijkstra.Cost
public import CslibFrontier.Algorithms.WordRAM.Dijkstra.LogLinear
public import Papers.arxiv_2506_12921.Algorithm

import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Complexity Analysis and `CslibFrontier` Bridge (Binary Heap, Memory, and Word-RAM)

This file formalizes the time and memory complexity analysis from Section 3 (Complexity paragraph,
`main.tex:793–795`) of Chakraborty, Choudhury, and Mukherjee, *Shortest Paths in a Weighted
Simplicial Complex* (`arXiv:2506.12921v1`), both for **arbitrary nonnegative real weights** and (via
`CslibFrontier`) for `ℕ`-weighted Word-RAM execution:

- **General nonnegative real weights (`W : WeightedDComplex ι d`, `W.NonnegWeight`)**:
  - `siftUpSteps_le_log` and `siftDownSteps_le_log`: binary-heap sift depth on `n` entries is at
    most `⌊log₂ n⌋` (`O(log n)` per `extract-min` / `decrease-key`).
  - `simplicial_dijkstra_real_binaryHeap_cost_le` and
    `simplicial_dijkstra_real_binaryHeap_logLinear`: any terminating execution of Algorithm 1 on a
    nonnegatively real-weighted `d`-complex computes exact `weightedDist` in
    `O((n + C(d + 1, 2) m) log n)` binary-heap operations (`O((n + m) log n)` for fixed `d`).
  - `simplicialDijkstraMemory`, `simplicial_dijkstra_memory_eq`, and
    `simplicial_dijkstra_memory_linear`: exact `3 * n + (d + 1) * m` (incidence representation)
    and `3 * n + d * (d + 1) * m` (neighbor-list representation) space accounting across tentative
    distances, visited flags, priority queue, and adjacency information, giving `O(n + m)` total
    memory for any fixed `d`.
- **`ℕ`-weighted `CslibFrontier` & Word-RAM bridge** (since `Cslib.Algorithms.Dijkstra.ListInstance`
  and `Cslib.WordRAM` operate on `ℕ` words):
  - `toDijkstraListInstance`, `toDijkstraListInstance_dist_eq`,
    `toDijkstraListInstance_encode_length`, `simplicial_dijkstra_cslib_correct`
  - `simplicial_dijkstra_binaryHeap_costHoare`, `simplicial_dijkstra_binaryHeap_logLinear`
  - `simplicial_dijkstra_wordRAM_logLinear`: flat Word-RAM execution in
    `O_d((m + 1) log n)` instructions on an encoded input of `n + 2 * d * (d + 1) * m + 3`
    (`O_d(n + m)`) words.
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

/-- The encoded Word-RAM input word list for a `ℕ`-weighted `d`-complex (`1 ≤ d`) has length
`n + 2 * d * (d + 1) * m + 3` (`O_d(n + m)` words), where `n = |X_{d-1}|` and `m = |X^d|`. -/
theorem toDijkstraListInstance_encode_length [Finite ι] {K : AbstractSimplicialComplex ι}
    {d n : ℕ} (hd : 1 ≤ d) (wNat : SimplexOfDim K d → ℕ) (e : SimplexOfDim K (d - 1) ≃ Fin n)
    (σ₀ : SimplexOfDim K (d - 1)) :
    (toDijkstraListInstance wNat e σ₀).encode.length =
      Nat.card (SimplexOfDim K (d - 1)) +
        2 * (d * (d + 1) * Nat.card (SimplexOfDim K d)) + 3 := by
  rw [Cslib.Algorithms.Dijkstra.ListInstance.encode_length,
    toDijkstraListInstance_n wNat e σ₀, toDijkstraListInstance_m hd wNat e σ₀]

end CslibFrontierComplexity

section RealWeightComplexity

variable {ι : Type*}

/-- Number of parent-halving steps (`i ↦ i / 2`) in a 1-indexed binary heap `siftUp` from
position `i` to the root `1`. -/
def siftUpSteps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | i + 2 => 1 + siftUpSteps ((i + 2) / 2)

/-- Every `siftUp` in a binary heap of size at most `n` takes at most `⌊log₂ n⌋` steps. -/
theorem siftUpSteps_le_log : ∀ {i n : ℕ}, 1 ≤ i → i ≤ n → siftUpSteps i ≤ Nat.log 2 n := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro n hi hin
    match i with
    | 0 => omega
    | 1 =>
      simp [siftUpSteps]
    | k + 2 =>
      simp only [siftUpSteps]
      have hdiv_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ge : 1 ≤ (k + 2) / 2 := by omega
      have hdiv_le : (k + 2) / 2 ≤ n / 2 := Nat.div_le_div_right hin
      have hsub := ih ((k + 2) / 2) hdiv_lt hdiv_ge hdiv_le
      have hn2 : 2 ≤ n := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by omega) hn2
      omega

/-- Number of child-doubling levels (`i ↦ 2 * i`) in a 1-indexed binary heap `siftDown` of size
`n` starting from position `i`. -/
def siftDownSteps (n i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ 2 * i ≤ n then 1 + siftDownSteps n (2 * i) else 0
termination_by n - i
decreasing_by omega

private theorem siftDownSteps_le_sub_log (n : ℕ) :
    ∀ k i : ℕ, n - i = k → 1 ≤ i → i ≤ n → siftDownSteps n i ≤ Nat.log 2 n - Nat.log 2 i := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hk hi hin
    rw [siftDownSteps]
    split_ifs with hcond
    · have h2i_ge : 1 ≤ 2 * i := by omega
      have h2i_le : 2 * i ≤ n := hcond.2
      have hlt : n - 2 * i < k := by omega
      have hrec := ih (n - 2 * i) hlt (2 * i) rfl h2i_ge h2i_le
      have hlog2i : Nat.log 2 (2 * i) = Nat.log 2 i + 1 := by
        have h2i2 : 2 ≤ 2 * i := by omega
        rw [Nat.log_of_one_lt_of_le (by omega) h2i2, show 2 * i / 2 = i by omega]
      have hlog_le : Nat.log 2 i + 1 ≤ Nat.log 2 n := by
        rw [← hlog2i]
        exact Nat.log_mono_right h2i_le
      omega
    · exact Nat.zero_le _

/-- Every `siftDown` in a binary heap of size `n` takes at most `⌊log₂ n⌋` steps. -/
theorem siftDownSteps_le_log {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    siftDownSteps n i ≤ Nat.log 2 n :=
  (siftDownSteps_le_sub_log n (n - i) i rfl hi hin).trans (Nat.sub_le _ _)

/-- Total runtime operation cost of a terminating execution `trace` of Algorithm 1 on an
arbitrary real-weighted `d`-complex `W` starting from state `s₀`, charging `cInit` per
`(d - 1)`-simplex initialization/insertion, `cExtract` per `extract-min`, `cDecrease` per strict
`decrease-key`, and `cRelax` per inner-loop neighbor check. -/
noncomputable def realBinaryHeapCost [Finite ι] [DecidableEq ι] {d : ℕ}
    (W : WeightedDComplex ι d) (s₀ : DijkstraState W.complex d)
    (trace : List (SimplexOfDim W.complex (d - 1)))
    (cInit cExtract cDecrease cRelax : ℕ) : ℕ :=
  Nat.card (SimplexOfDim W.complex (d - 1)) * cInit +
    trace.length * cExtract +
    strictDecreaseKeyCount W s₀ trace * cDecrease +
    relaxationCount W s₀ trace * cRelax

/-- Unfolding formula for `realBinaryHeapCost`. -/
theorem realBinaryHeapCost_eq [Finite ι] [DecidableEq ι] {d : ℕ}
    (W : WeightedDComplex ι d) (s₀ : DijkstraState W.complex d)
    (trace : List (SimplexOfDim W.complex (d - 1)))
    (cInit cExtract cDecrease cRelax : ℕ) :
    realBinaryHeapCost W s₀ trace cInit cExtract cDecrease cRelax =
      Nat.card (SimplexOfDim W.complex (d - 1)) * cInit +
        trace.length * cExtract +
        strictDecreaseKeyCount W s₀ trace * cDecrease +
        relaxationCount W s₀ trace * cRelax := by rfl

/-- **Explicit binary-heap runtime bound for arbitrary nonnegative real weights** (`main.tex:793`):
for every finite weighted `d`-complex `W` (`1 ≤ d`, `W.NonnegWeight`) with `n = |X_{d-1}|` and
`m = |X^d|`, every terminating execution of Algorithm 1 computes `weightedDist` and incurs total
cost at most `C * (2 * n + 2 * Nat.choose (d + 1) 2 * m) * (Nat.log 2 n + 1)` whenever each
heap operation costs at most `C * (⌊log₂ n⌋ + 1)` and each neighbor check costs at most `C`. -/
theorem simplicial_dijkstra_real_binaryHeap_cost_le [Finite ι] [DecidableEq ι] {d : ℕ}
    (hd : 1 ≤ d) {W : WeightedDComplex ι d} (hw : W.NonnegWeight)
    {σ₀ : SimplexOfDim W.complex (d - 1)} {sFinal : DijkstraState W.complex d}
    {trace : List (SimplexOfDim W.complex (d - 1))}
    (htrace : DijkstraTrace W (DijkstraState.init W.complex d σ₀) sFinal trace)
    {C cInit cExtract cDecrease cRelax : ℕ}
    (hcInit : cInit ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1))
    (hcExtract : cExtract ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1))
    (hcDecrease : cDecrease ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1))
    (hcRelax : cRelax ≤ C) :
    (∀ σ : SimplexOfDim W.complex (d - 1), sFinal.dist σ = weightedDist W hd σ₀ σ) ∧
      realBinaryHeapCost W (DijkstraState.init W.complex d σ₀) trace
          cInit cExtract cDecrease cRelax ≤
        C * (2 * Nat.card (SimplexOfDim W.complex (d - 1)) +
              2 * Nat.choose (d + 1) 2 * Nat.card (SimplexOfDim W.complex d)) *
          (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1) := by
  refine ⟨algorithm_correct hw htrace, ?_⟩
  set n := Nat.card (SimplexOfDim W.complex (d - 1))
  set m := Nat.card (SimplexOfDim W.complex d)
  set L := Nat.log 2 n + 1
  have hlen : trace.length ≤ n := htrace.length_le_card
  have hrel : relaxationCount W (DijkstraState.init W.complex d σ₀) trace ≤
      Nat.choose (d + 1) 2 * m := relaxationCount_le hd htrace
  have hdec : strictDecreaseKeyCount W (DijkstraState.init W.complex d σ₀) trace ≤
      Nat.choose (d + 1) 2 * m := strictDecreaseKeyCount_le hd htrace
  have h1 : n * cInit ≤ n * (C * L) := Nat.mul_le_mul_left n hcInit
  have h2 : trace.length * cExtract ≤ n * (C * L) :=
    (Nat.mul_le_mul_right cExtract hlen).trans (Nat.mul_le_mul_left n hcExtract)
  have h3 : strictDecreaseKeyCount W (DijkstraState.init W.complex d σ₀) trace * cDecrease ≤
      (Nat.choose (d + 1) 2 * m) * (C * L) :=
    (Nat.mul_le_mul_right cDecrease hdec).trans (Nat.mul_le_mul_left _ hcDecrease)
  have h4 : relaxationCount W (DijkstraState.init W.complex d σ₀) trace * cRelax ≤
      (Nat.choose (d + 1) 2 * m) * (C * L) := by
    have hC : C ≤ C * L := Nat.le_mul_of_pos_right C (Nat.succ_pos _)
    exact (Nat.mul_le_mul_right cRelax hrel).trans
      (Nat.mul_le_mul_left _ (hcRelax.trans hC))
  unfold realBinaryHeapCost
  calc
    n * cInit + trace.length * cExtract +
        strictDecreaseKeyCount W (DijkstraState.init W.complex d σ₀) trace * cDecrease +
        relaxationCount W (DijkstraState.init W.complex d σ₀) trace * cRelax
      ≤ n * (C * L) + n * (C * L) + (Nat.choose (d + 1) 2 * m) * (C * L) +
          (Nat.choose (d + 1) 2 * m) * (C * L) := by omega
    _ = C * (2 * n + 2 * Nat.choose (d + 1) 2 * m) * L := by ring

/-- **Asymptotic `O((n + m) log n)` binary-heap runtime for arbitrary nonnegative real weights**
(`main.tex:793`): for any fixed `d ≥ 1` and heap operation factor `C`, there is a monotone bound
`f(n, m) = O((n + m) log n)` as `n → ∞` (uniformly in `m`) bounding the total runtime cost of
every terminating execution of Algorithm 1 on any nonnegatively real-weighted `d`-complex. -/
theorem simplicial_dijkstra_real_binaryHeap_logLinear (d : ℕ) (hd : 1 ≤ d) (C : ℕ) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.comap Prod.fst Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((n + m) * Nat.log 2 n : ℝ)) ∧
      ∀ {ι : Type*} [Finite ι] [DecidableEq ι] {W : WeightedDComplex ι d}
        (_hw : W.NonnegWeight) {σ₀ : SimplexOfDim W.complex (d - 1)}
        {sFinal : DijkstraState W.complex d}
        {trace : List (SimplexOfDim W.complex (d - 1))},
        DijkstraTrace W (DijkstraState.init W.complex d σ₀) sFinal trace →
        ∀ cInit cExtract cDecrease cRelax : ℕ,
          cInit ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1) →
          cExtract ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1) →
          cDecrease ≤ C * (Nat.log 2 (Nat.card (SimplexOfDim W.complex (d - 1))) + 1) →
          cRelax ≤ C →
          (∀ σ : SimplexOfDim W.complex (d - 1),
            sFinal.dist σ = weightedDist W hd σ₀ σ) ∧
          realBinaryHeapCost W (DijkstraState.init W.complex d σ₀) trace
              cInit cExtract cDecrease cRelax ≤
            f (Nat.card (SimplexOfDim W.complex (d - 1)),
               Nat.card (SimplexOfDim W.complex d)) := by
  let f : ℕ × ℕ → ℕ := fun (n, m) =>
    C * (2 * n + 2 * Nat.choose (d + 1) 2 * m) * (Nat.log 2 n + 1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ⟨hn, hm⟩
    dsimp only [f]
    gcongr
  · refine Asymptotics.IsBigO.of_bound
        ((4 * C * (1 + Nat.choose (d + 1) 2) : ℕ) : ℝ) ?_
    filter_upwards [Filter.preimage_mem_comap (Filter.Ici_mem_atTop 2)] with ⟨n, m⟩ hn
    have hn2 : 2 ≤ n := hn
    have hlog_pos : 1 ≤ Nat.log 2 n :=
      Nat.log_pos (by omega) hn2
    have hL : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
    have hnm : 2 * n + 2 * Nat.choose (d + 1) 2 * m ≤
        2 * (1 + Nat.choose (d + 1) 2) * (n + m) := by
      have h1 : 2 * n ≤ 2 * (1 + Nat.choose (d + 1) 2) * n := by
        nlinarith
      have h2 : 2 * Nat.choose (d + 1) 2 * m ≤ 2 * (1 + Nat.choose (d + 1) 2) * m := by
        nlinarith
      linarith
    have hbound : f (n, m) ≤
        (4 * C * (1 + Nat.choose (d + 1) 2)) * ((n + m) * Nat.log 2 n) := by
      calc
        f (n, m) = C * (2 * n + 2 * Nat.choose (d + 1) 2 * m) * (Nat.log 2 n + 1) := rfl
        _ ≤ C * (2 * (1 + Nat.choose (d + 1) 2) * (n + m)) * (2 * Nat.log 2 n) := by gcongr
        _ = (4 * C * (1 + Nat.choose (d + 1) 2)) * ((n + m) * Nat.log 2 n) := by ring
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    dsimp only
    simpa only [Nat.cast_mul, Nat.cast_add] using (Nat.cast_le (α := ℝ).mpr hbound)
  · intro ι _ _ W hw σ₀ sFinal trace htrace cInit cExtract cDecrease cRelax hcI hcE hcD hcR
    exact simplicial_dijkstra_real_binaryHeap_cost_le hd hw htrace hcI hcE hcD hcR

/-- At every step of a `DijkstraTrace`, the number of unvisited `(d - 1)`-simplices (and hence the
active priority-queue occupancy) is at most `n = |X_{d-1}|`. -/
theorem DijkstraTrace.unvisited_card_le [Finite ι] [DecidableEq ι] {d : ℕ}
    {W : WeightedDComplex ι d} (s : DijkstraState W.complex d) :
    (allSimplices W.complex (d - 1) \ s.visited).card ≤
      Nat.card (SimplexOfDim W.complex (d - 1)) := by
  classical
  calc
    (allSimplices W.complex (d - 1) \ s.visited).card
      ≤ (allSimplices W.complex (d - 1)).card := Finset.card_le_card Finset.sdiff_subset
    _ = Nat.card (SimplexOfDim W.complex (d - 1)) := card_allSimplices W.complex (d - 1)

/-- Memory footprint (`main.tex:795`) of Algorithm 1 on a finite `d`-complex `K` using the
`d`-simplex incidence representation: tentative distance array (`n`), visited boolean flags (`n`),
priority queue (`≤ n`), and incident `d`-simplex lists (`∑_{σ ∈ X_{d-1}} deg_K(σ)`). -/
noncomputable def simplicialDijkstraMemory [Finite ι] (K : AbstractSimplicialComplex ι)
    (d : ℕ) : ℕ :=
  Nat.card (SimplexOfDim K (d - 1)) +
    Nat.card (SimplexOfDim K (d - 1)) +
    Nat.card (SimplexOfDim K (d - 1)) +
    ∑ σ ∈ allSimplices K (d - 1), degree K d σ

/-- Unfolding formula for `simplicialDijkstraMemory`. -/
theorem simplicialDijkstraMemory_def [Finite ι] (K : AbstractSimplicialComplex ι) (d : ℕ) :
    simplicialDijkstraMemory K d =
      Nat.card (SimplexOfDim K (d - 1)) +
        Nat.card (SimplexOfDim K (d - 1)) +
        Nat.card (SimplexOfDim K (d - 1)) +
        ∑ σ ∈ allSimplices K (d - 1), degree K d σ := by
  unfold simplicialDijkstraMemory
  rfl

/-- Memory footprint of Algorithm 1 on a finite `d`-complex `K` when storing explicit neighbor
lists `S_σ` for every `σ ∈ X_{d-1}`. -/
noncomputable def simplicialDijkstraNeighborMemory [Finite ι] [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) : ℕ :=
  Nat.card (SimplexOfDim K (d - 1)) +
    Nat.card (SimplexOfDim K (d - 1)) +
    Nat.card (SimplexOfDim K (d - 1)) +
    ∑ σ ∈ allSimplices K (d - 1), (neighborSet K d σ).card

/-- Unfolding formula for `simplicialDijkstraNeighborMemory`. -/
theorem simplicialDijkstraNeighborMemory_def [Finite ι] [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    simplicialDijkstraNeighborMemory K d =
      Nat.card (SimplexOfDim K (d - 1)) +
        Nat.card (SimplexOfDim K (d - 1)) +
        Nat.card (SimplexOfDim K (d - 1)) +
        ∑ σ ∈ allSimplices K (d - 1), (neighborSet K d σ).card := by
  unfold simplicialDijkstraNeighborMemory
  rfl

/-- Exact memory formulas (`main.tex:795`) for arbitrary finite `d`-complexes (`1 ≤ d`):
`3 * n + (d + 1) * m` with incident `d`-simplex lists, and `3 * n + d * (d + 1) * m` with
explicit neighbor lists. -/
theorem simplicial_dijkstra_memory_eq [Finite ι] [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {d : ℕ} (hd : 1 ≤ d) :
    simplicialDijkstraMemory K d =
        3 * Nat.card (SimplexOfDim K (d - 1)) + (d + 1) * Nat.card (SimplexOfDim K d) ∧
      simplicialDijkstraNeighborMemory K d =
        3 * Nat.card (SimplexOfDim K (d - 1)) +
          d * (d + 1) * Nat.card (SimplexOfDim K d) := by
  have hinc : ∑ σ ∈ allSimplices K (d - 1), degree K d σ =
      (d + 1) * Nat.card (SimplexOfDim K d) := sum_degree_eq_mul_card K hd
  have hnb : ∑ σ ∈ allSimplices K (d - 1), (neighborSet K d σ).card =
      d * (d + 1) * Nat.card (SimplexOfDim K d) :=
    sum_card_neighborSet_eq K hd
  constructor
  · simp only [simplicialDijkstraMemory, hinc]
    ring
  · simp only [simplicialDijkstraNeighborMemory, hnb]
    ring

/-- **Linear `O(n + m)` memory complexity for arbitrary nonnegative real weights** (`main.tex:795`):
for any fixed `d ≥ 1`, there is a monotone function `f(n, m) = O(n + m)` bounding the total
memory requirement of Algorithm 1 (distance table, visited array, priority queue, and
incidence/neighbor adjacency structures) on every finite weighted `d`-complex `W`. -/
theorem simplicial_dijkstra_memory_linear (d : ℕ) (hd : 1 ≤ d) :
    ∃ f : ℕ × ℕ → ℕ, Monotone f ∧
      (fun p => (f p : ℝ)) =O[Filter.atTop]
        (fun ((n, m) : ℕ × ℕ) => ((n + m : ℕ) : ℝ)) ∧
      ∀ {ι : Type*} [Finite ι] [DecidableEq ι] (W : WeightedDComplex ι d),
        simplicialDijkstraMemory W.complex d ≤
            f (Nat.card (SimplexOfDim W.complex (d - 1)),
               Nat.card (SimplexOfDim W.complex d)) ∧
          simplicialDijkstraNeighborMemory W.complex d ≤
            f (Nat.card (SimplexOfDim W.complex (d - 1)),
               Nat.card (SimplexOfDim W.complex d)) := by
  let f : ℕ × ℕ → ℕ := fun (n, m) => (d * (d + 1) + 3) * (n + m)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ ⟨hn, hm⟩
    dsimp only [f]
    gcongr
  · refine Asymptotics.IsBigO.of_bound ((d * (d + 1) + 3 : ℕ) : ℝ) ?_
    refine Filter.Eventually.of_forall fun ⟨n, m⟩ => ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [f]
    exact_mod_cast (le_rfl : (d * (d + 1) + 3) * (n + m) ≤ (d * (d + 1) + 3) * (n + m))
  · intro ι _ _ W
    obtain ⟨hmem, hnb⟩ := simplicial_dijkstra_memory_eq W.complex hd
    have hdle : d + 1 ≤ d * (d + 1) := by nlinarith
    constructor
    · rw [hmem]
      dsimp only [f]
      nlinarith
    · rw [hnb]
      dsimp only [f]
      nlinarith

end RealWeightComplexity

end Papers.arxiv_2506_12921
