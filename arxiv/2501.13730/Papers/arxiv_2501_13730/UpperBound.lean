/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Combinatorics.EdgeColoring.Vizing
import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily
import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Minor-Universality Upper Bounds for Hypercubes and Product Graphs

This module proves the upper bounds on minor-universality for binary hypercubes $Q_d$ and finite
Cartesian box products $G_1 \mathbin{\square} \cdots \mathbin{\square} G_n$ of bounded-order
graphs, following the sphere-cut and constant-degree expander obstruction method:

1. **Spectral-to-Cheeger bridge**: deriving the edge-isoperimetric lower bound
   $(d - \mu) / 2 \le h_E(G)$ for every `(d, μ)`-spectral expander (`1 ≤ d`) from the
   Alon--Milman / Tanner Cheeger inequality.
2. **Hamming spheres and discrete intermediate value**: exact cardinality of Hamming spheres in
   `SimpleGraph.uniformHammingGraph` and the sphere-crossing property for walks.
3. **Sphere-cut non-minor obstruction**: excluding any bounded-degree expander as a minor of
   `SimpleGraph.uniformHammingGraph n k` once every Hamming sphere is small relative to its vertex
   count, via Vizing's edge-coloring theorem and disjointness of minor branch sets.
4. **Analytic sphere-size bounds**: Stirling-based upper bounds on $\binom{d}{r}$ and
   $\binom{n}{r} k^r$ via the Hellinger--Kullback--Leibler divergence inequality.
5. **Non-universality upper bounds**: embedding finite box products of graphs of order at most `k`
   into `SimpleGraph.uniformHammingGraph n k`, and constructing isolated-vertex-free expander
   non-minors with $O(k^n / \sqrt{n})$ edges for `SimpleGraph.piBoxProd` and $O(2^d / \sqrt{d})$
   edges for `SimpleGraph.hypercubeGraph`.

## Main declarations

- `SimpleGraph.IsSpectralExpander.mul_card_le_outCutArcCount`,
  `SimpleGraph.IsSpectralExpander.edgeIsoperimetric_ge`,
  `SimpleGraph.mul_card_le_outCutArcCount_of_le_edgeIsoperimetric`.
- `SimpleGraph.card_hammingSphere_uniformHammingGraph`,
  `SimpleGraph.exists_mem_support_hammingDist_eq`.
- `SimpleGraph.not_isMinor_uniformHammingGraph_of_expander`.
- `SimpleGraph.choose_lt_two_pow_div_sqrt`,
  `SimpleGraph.exists_const_choose_mul_pow_le`.
- `SimpleGraph.piBoxProd_isMinor_uniformHammingGraph`,
  `SimpleGraph.exists_const_not_isMinor_uniformHammingGraph`,
  `SimpleGraph.exists_const_not_isMinor_piBoxProd`,
  `SimpleGraph.exists_const_not_isMinor_hypercubeGraph`.

## Source correspondence

Corresponds to `main.tex`
(`\label{sec: Upper bound - minors in the hypercube}`):
- Cheeger constant bridge: `SimpleGraph.IsSpectralExpander.edgeIsoperimetric_ge`,
  `SimpleGraph.IsSpectralExpander.mul_card_le_outCutArcCount`,
  `SimpleGraph.mul_card_le_outCutArcCount_of_le_edgeIsoperimetric`.
- Sphere cardinality, discrete intermediate value, and expander non-minor obstruction:
  `SimpleGraph.card_hammingSphere_uniformHammingGraph`,
  `SimpleGraph.exists_mem_support_hammingDist_eq`,
  `SimpleGraph.not_isMinor_uniformHammingGraph_of_expander`.
- Binomial and $q$-ary sphere upper bounds: `SimpleGraph.choose_lt_two_pow_div_sqrt`,
  `SimpleGraph.exists_const_choose_mul_pow_le`.
- `\label{thm: upper bound}`: `SimpleGraph.exists_const_not_isMinor_hypercubeGraph`.
- Generalized product-graph upper bound: `SimpleGraph.piBoxProd_isMinor_uniformHammingGraph`,
  `SimpleGraph.exists_const_not_isMinor_uniformHammingGraph`,
  `SimpleGraph.exists_const_not_isMinor_piBoxProd`.
-/

@[expose] public section

namespace Papers.arxiv_2501_13730

open _root_.SimpleGraph
open Finset
open scoped Nat

namespace SimpleGraph

/-! ### 1. Spectral-to-Cheeger Isoperimetric Bridge -/

section CheegerBridge

private lemma outCutArcCount_toDigraph_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.toDigraph.outCutArcCount U = G.edgeCutCount U := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
  congr 1
  ext p
  simp

private lemma two_le_card_of_isSpectralExpander {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 1 ≤ d) :
    2 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have hdeg : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree, hG.isRegularOfDegree.degree_eq v₀]
    omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hdeg
  have hne : v₀ ≠ w₀ := G.ne_of_adj ((G.mem_neighborFinset v₀ w₀).mp hw₀)
  have _ : Nontrivial V := ⟨⟨v₀, w₀, hne⟩⟩
  exact Fintype.one_lt_card

/-- In a `(d, μ)`-spectral expander `G` with `1 ≤ d`, every vertex subset `U` of size at most half
the vertices satisfies `((d - μ) / 2) * |U| ≤ |E(U, Uᶜ)|`. -/
theorem IsSpectralExpander.mul_card_le_outCutArcCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 1 ≤ d) {U : Finset V}
    (hU : 2 * U.card ≤ Fintype.card V) :
    ((d : ℝ) - μ) / 2 * (U.card : ℝ) ≤ (G.toDigraph.outCutArcCount U : ℝ) := by
  classical
  by_cases hdμ : (d : ℝ) - μ ≤ 0
  · have hlhs : ((d : ℝ) - μ) / 2 * (U.card : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hdμ zero_le_two)
        (Nat.cast_nonneg _)
    exact hlhs.trans (Nat.cast_nonneg _)
  · push Not at hdμ
    have h2 : 2 ≤ Fintype.card V := two_le_card_of_isSpectralExpander hG hd
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcheeger := G.one_sub_second_eig_mul_le_edgeCutCount hG.connected hG.isRegularOfDegree
      hd h2 U
    dsimp only at hcheeger
    have hθ₁_eq : (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩ =
        G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ) := by
      rw [G.eigenvalues₀_normAdjMatrix_eq hd_pos, ← G.adjEigenvalues_def]
    have hlam₁_le : G.adjEigenvalues ⟨1, h2⟩ ≤ μ :=
      (abs_le.mp (hG.abs_adjEigenvalues_le (i := ⟨1, h2⟩) (by simp))).2
    have hgap : (d : ℝ) - μ ≤
        (1 - (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩) * (d : ℝ) := by
      rw [hθ₁_eq]
      have hmul : (1 - G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ)) * (d : ℝ) =
          (d : ℝ) - G.adjEigenvalues ⟨1, h2⟩ := by
        field_simp [hd_pos.ne']
      linarith
    have hcompl : (Fintype.card V : ℝ) / 2 ≤ (Fintype.card V : ℝ) - (U.card : ℝ) := by
      have hU_r : 2 * (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hU
      linarith
    have hstep : (Fintype.card V : ℝ) * (((d : ℝ) - μ) / 2 * (U.card : ℝ)) ≤
        (Fintype.card V : ℝ) * (G.edgeCutCount U : ℝ) := by
      calc (Fintype.card V : ℝ) * (((d : ℝ) - μ) / 2 * (U.card : ℝ))
          = ((d : ℝ) - μ) * (U.card : ℝ) * ((Fintype.card V : ℝ) / 2) := by ring
        _ ≤ ((1 - (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩) * (d : ℝ)) *
              (U.card : ℝ) * ((Fintype.card V : ℝ) - (U.card : ℝ)) := by
            have h1 : ((d : ℝ) - μ) * (U.card : ℝ) ≤
                ((1 - (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩) * (d : ℝ)) *
                  (U.card : ℝ) :=
              mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg _)
            have h2' : 0 ≤ (1 - (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩) * (d : ℝ) *
                (U.card : ℝ) :=
              mul_nonneg (hdμ.le.trans hgap) (Nat.cast_nonneg _)
            exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
              (mul_le_mul_of_nonneg_left hcompl h2')
        _ = (1 - (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩) *
              ((d : ℝ) * (U.card : ℝ) * ((Fintype.card V : ℝ) - (U.card : ℝ))) := by ring
        _ ≤ (Fintype.card V : ℝ) * (G.edgeCutCount U : ℝ) := hcheeger
    rw [outCutArcCount_toDigraph_eq_edgeCutCount]
    exact le_of_mul_le_mul_left hstep hn_pos

/-- Every `(d, μ)`-spectral expander `G` with `1 ≤ d` has edge-isoperimetric (Cheeger) constant
at least `(d - μ) / 2`. -/
theorem IsSpectralExpander.edgeIsoperimetric_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (hd : 1 ≤ d) :
    ((d : ℝ) - μ) / 2 ≤ G.edgeIsoperimetric := by
  have h2 : 2 ≤ Fintype.card V := two_le_card_of_isSpectralExpander hG hd
  obtain ⟨A, hApos, hAhalf, hAeq⟩ := G.exists_finset_edgeIsoperimetric_eq h2
  rw [hAeq, le_div_iff₀ (Nat.cast_pos.mpr hApos)]
  exact IsSpectralExpander.mul_card_le_outCutArcCount hG hd hAhalf

/-- Any lower bound `h ≤ G.edgeIsoperimetric` yields the cut inequality
`h * |U| ≤ |E(U, Uᶜ)|` for every subset `U` with `2 * |U| ≤ |V|`. -/
theorem mul_card_le_outCutArcCount_of_le_edgeIsoperimetric {V : Type*} [Fintype V]
    {G : SimpleGraph V} {h : ℝ} (hh : h ≤ G.edgeIsoperimetric) {U : Finset V}
    (hU : 2 * U.card ≤ Fintype.card V) :
    h * (U.card : ℝ) ≤ (G.toDigraph.outCutArcCount U : ℝ) := by
  by_cases hU0 : U.card = 0
  · simp [hU0]
  · have hUpos : 0 < U.card := Nat.pos_of_ne_zero hU0
    exact (le_div_iff₀ (Nat.cast_pos.mpr hUpos)).mp (hh.trans (G.edgeIsoperimetric_le_div hUpos hU))

end CheegerBridge

/-! ### 2. Hamming Sphere Cardinality and Discrete Intermediate Value -/

section HammingSpheres

/-- For `1 ≤ k`, the Hamming sphere of radius `r` centered at `x₀` in `Fin n → Fin k` has
cardinality `n.choose r * (k - 1) ^ r`. -/
theorem card_hammingSphere_uniformHammingGraph {n k : ℕ} (hk : 1 ≤ k) (x₀ : Fin n → Fin k)
    (r : ℕ) :
    #(Finset.univ.filter fun x : Fin n → Fin k ↦ hammingDist x₀ x = r) =
      n.choose r * (k - 1) ^ r := by
  cases k with
  | zero => omega
  | succ m =>
    have h : (Finset.univ.filter fun x : Fin n → Fin (m + 1) ↦ hammingDist x₀ x = r) =
        TauCeti.hammingSphere x₀ r := by
      ext x
      simp
    rw [h, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_fin,
      Fintype.card_fin]

/-- Discrete intermediate value theorem for Hamming distance along walks in
`SimpleGraph.uniformHammingGraph n k`: any walk from `a` to `b` with
`hammingDist x₀ a ≤ r ≤ hammingDist x₀ b` visits a vertex at Hamming distance exactly `r` from
`x₀`. -/
theorem exists_mem_support_hammingDist_eq {n k r : ℕ} {x₀ a b : Fin n → Fin k}
    (w : (uniformHammingGraph n k).Walk a b)
    (ha : hammingDist x₀ a ≤ r) (hb : r ≤ hammingDist x₀ b) :
    ∃ z ∈ w.support, hammingDist x₀ z = r := by
  induction w with
  | @nil u =>
    exact ⟨u, Walk.start_mem_support _, by omega⟩
  | @cons u v c hadj w' ih =>
    by_cases hu : hammingDist x₀ u = r
    · exact ⟨u, Walk.start_mem_support _, hu⟩
    · have huv : hammingDist u v = 1 := uniformHammingGraph_adj_iff_hammingDist_eq_one.mp hadj
      have htri : hammingDist x₀ v ≤ hammingDist x₀ u + hammingDist u v :=
        hammingDist_triangle x₀ u v
      have hv : hammingDist x₀ v ≤ r := by omega
      obtain ⟨z, hz, hzr⟩ := ih hv hb
      exact ⟨z, List.mem_cons_of_mem u hz, hzr⟩

end HammingSpheres

/-! ### 3. Sphere-Cut Non-Minor Obstruction -/

section NonMinorObstruction

private lemma exists_walk_union_branchSets {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {B : V → Set W} (hB : IsMinorModel H G B) {u v : V} (huv : H.Adj u v)
    {a b : W} (ha : a ∈ B u) (hb : b ∈ B v) :
    ∃ p : G.Walk a b, ∀ z ∈ p.support, z ∈ B u ∨ z ∈ B v := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
  obtain ⟨w₁⟩ := (hB.connected u).preconnected ⟨a, ha⟩ ⟨x, hx⟩
  obtain ⟨w₂⟩ := (hB.connected v).preconnected ⟨y, hy⟩ ⟨b, hb⟩
  let ι₁ : G.induce (B u) →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  let ι₂ : G.induce (B v) →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  let p₁ : G.Walk a x := w₁.map ι₁
  let p₂ : G.Walk y b := w₂.map ι₂
  refine ⟨p₁.append (Walk.cons hxy p₂), fun z hz ↦ ?_⟩
  rw [Walk.support_append, List.mem_append] at hz
  rcases hz with hz₁ | hz₂
  · rw [Walk.support_map, List.mem_map] at hz₁
    rcases hz₁ with ⟨⟨z', hz'⟩, _, rfl⟩
    exact Or.inl hz'
  · have hz₂' : z ∈ (Walk.cons hxy p₂).support := List.mem_of_mem_tail hz₂
    rw [Walk.support_cons, List.mem_cons] at hz₂'
    rcases hz₂' with rfl | hz₂''
    · exact Or.inl hx
    · rw [Walk.support_map, List.mem_map] at hz₂''
      rcases hz₂'' with ⟨⟨z', hz'⟩, _, rfl⟩
      exact Or.inr hz'

/-- **Sphere-cut non-minor obstruction**: if a finite graph `H` has maximum degree at most `d₀` and
Cheeger constant at least `h`, and `S` upper-bounds every Hamming sphere volume of
`SimpleGraph.uniformHammingGraph n k` (`0 < k`) with `10 * S ≤ |V(H)|` and
`(d₀ + 1) * S ≤ (4 / 10) * h * |V(H)|`, then `H` is not a minor of
`SimpleGraph.uniformHammingGraph n k`. -/
theorem not_isMinor_uniformHammingGraph_of_expander {V : Type*} [Fintype V] {H : SimpleGraph V}
    [H.LocallyFinite] {n k d₀ : ℕ} {h S : ℝ} (hk : 0 < k) (hdeg : ∀ v : V, H.degree v ≤ d₀)
    (hh : h ≤ H.edgeIsoperimetric)
    (hS : ∀ r : ℕ, r ≤ n → ((n.choose r * (k - 1) ^ r : ℕ) : ℝ) ≤ S)
    (hSm : 10 * S ≤ (Fintype.card V : ℝ))
    (hcut : ((d₀ + 1 : ℕ) : ℝ) * S ≤ (4 / 10 : ℝ) * h * (Fintype.card V : ℝ)) :
    ¬ H.IsMinor (uniformHammingGraph n k) := by
  classical
  rintro ⟨B, hB⟩
  let m : ℕ := Fintype.card V
  let x₀ : Fin n → Fin k := fun _ ↦ ⟨0, hk⟩
  let f : V → (Fin n → Fin k) := fun v ↦ (hB.nonempty v).some
  have hf_mem : ∀ v : V, f v ∈ B v := fun v ↦ (hB.nonempty v).some_mem
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
  let sph : ℕ → Finset (Fin n → Fin k) := fun r ↦
    Finset.univ.filter fun x ↦ hammingDist x₀ x = r
  let U : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ hammingDist x₀ (f v) < r
  let L : ℕ → Finset V := fun r ↦ Finset.univ.filter fun v ↦ hammingDist x₀ (f v) = r
  have hS_ge_one : (1 : ℝ) ≤ S := by
    have h0 := hS 0 (Nat.zero_le n)
    simpa using h0
  have hL_le : ∀ r : ℕ, r ≤ n → ((L r).card : ℝ) ≤ S := fun r hr ↦ by
    have hcard_le : (L r).card ≤ (sph r).card := by
      refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun u _ v _ huv ↦ hf_inj huv)
      simp only [Finset.mem_coe, L, sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv
    have hsph_eq : (sph r).card = n.choose r * (k - 1) ^ r :=
      card_hammingSphere_uniformHammingGraph hk x₀ r
    have hle_nat : (L r).card ≤ n.choose r * (k - 1) ^ r := hsph_eq ▸ hcard_le
    exact (Nat.cast_le.mpr hle_nat).trans (hS r hr)
  have hU_succ : ∀ r : ℕ, (U (r + 1)).card = (U r).card + (L r).card := fun r ↦ by
    have hunion : U (r + 1) = U r ∪ L r := by
      ext v
      simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (U r) (L r) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hUn_add : m = (U n).card + (L n).card := by
    have hunion : (Finset.univ : Finset V) = U n ∪ L n := by
      ext v
      simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      have hle : hammingDist x₀ (f v) ≤ n := by
        simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := x₀) (y := f v))
      omega
    have hdisj : Disjoint (U n) (L n) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      omega
    have hcard_univ : m = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    rw [hcard_univ, hunion, Finset.card_union_of_disjoint hdisj]
  let R : Finset ℕ := (Finset.range (n + 1)).filter fun r ↦ 2 * (U r).card ≤ m
  have h0R : 0 ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
    have hU0 : U 0 = ∅ := by ext v; simp [U]
    simp [hU0]
  let r : ℕ := R.max' ⟨0, h0R⟩
  have hrR : r ∈ R := Finset.max'_mem R ⟨0, h0R⟩
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrR).1)
  have hr_half : 2 * (U r).card ≤ m := (Finset.mem_filter.mp hrR).2
  have hr_ne_n : r ≠ n := by
    intro hreq
    have hUn_half : 2 * ((U n).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (hreq ▸ hr_half)
    have hLn_le : ((L n).card : ℝ) ≤ S := hL_le n le_rfl
    have hsum : (m : ℝ) = ((U n).card : ℝ) + ((L n).card : ℝ) := by exact_mod_cast hUn_add
    linarith
  have hr_lt : r < n := Nat.lt_of_le_of_ne hr_le hr_ne_n
  have hr1_notR : r + 1 ∉ R := fun hmem ↦ by
    have hle := Finset.le_max' R (r + 1) hmem
    omega
  have hr1_gt : m < 2 * (U (r + 1)).card := by
    have hnot : ¬ (2 * (U (r + 1)).card ≤ m) := fun hle ↦
      hr1_notR (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    omega
  have hUr_gt : (4 / 10 : ℝ) * (m : ℝ) < ((U r).card : ℝ) := by
    have hr1_r : (m : ℝ) < 2 * ((U (r + 1)).card : ℝ) := by exact_mod_cast hr1_gt
    have hsucc_r : ((U (r + 1)).card : ℝ) = ((U r).card : ℝ) + ((L r).card : ℝ) := by
      exact_mod_cast hU_succ r
    have hLr_le : ((L r).card : ℝ) ≤ S := hL_le r hr_le
    linarith
  have hh_pos : 0 < h := by
    have hS_pos : 0 < S := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hd_pos : (0 : ℝ) < ((d₀ + 1 : ℕ) : ℝ) := by positivity
    have hprod_pos : 0 < (4 / 10 : ℝ) * h * (m : ℝ) :=
      lt_of_lt_of_le (mul_pos hd_pos hS_pos) hcut
    nlinarith
  have hcut_gt : (4 / 10 : ℝ) * h * (m : ℝ) < (H.toDigraph.outCutArcCount (U r) : ℝ) := by
    have hcheeg := mul_card_le_outCutArcCount_of_le_edgeIsoperimetric hh hr_half
    have hmul_lt : (4 / 10 : ℝ) * h * (m : ℝ) < h * ((U r).card : ℝ) := by
      have := mul_lt_mul_of_pos_left hUr_gt hh_pos
      linarith
    exact hmul_lt.trans_le hcheeg
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (H.colorable_lineGraph_add_one_of_forall_degree_le d₀ hdeg)
  let E_cut : Finset H.edgeSet :=
    Finset.univ.filter fun e : H.edgeSet ↦ ∃ u ∈ U r, ∃ v ∉ U r, e.1 = s(u, v)
  have hE_card : E_cut.card = H.toDigraph.outCutArcCount (U r) := by
    rw [H.outCutArcCount_toDigraph_eq_card_crossingEdges (U r)]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by
        obtain ⟨u, hu, v, hv, huv⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr e.2, u, hu, v, hv, huv⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun e he ↦ by
        obtain ⟨heH, u, hu, v, hv, huv⟩ := Finset.mem_filter.mp he
        exact ⟨⟨e, H.mem_edgeFinset.mp heH⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, v, hv, huv⟩, rfl⟩)
  have hne_col : (Finset.univ : Finset (Fin (d₀ + 1))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_succ d₀⟩, Finset.mem_univ _⟩
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d₀ + 1)))
    (fun a ↦ (E_cut.filter fun e ↦ c e = a).card) hne_col
  let M : Finset H.edgeSet := E_cut.filter fun e ↦ c e = a₀
  have hpigeon : E_cut.card ≤ (d₀ + 1) * M.card := by
    have hsum : E_cut.card = ∑ a : Fin (d₀ + 1), (E_cut.filter fun e ↦ c e = a).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := E_cut) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
      refine h.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      congr 1
      ext e
      simp
    calc E_cut.card
        = ∑ a : Fin (d₀ + 1), (E_cut.filter fun e ↦ c e = a).card := hsum
      _ ≤ ∑ _a : Fin (d₀ + 1), M.card :=
          Finset.sum_le_sum fun a _ ↦ ha₀_max a (Finset.mem_univ a)
      _ = (d₀ + 1) * M.card := by simp
  have hM_wit : ∀ e ∈ M, ∃ z : Fin n → Fin k, z ∈ sph r ∧ ∃ w ∈ e.1, z ∈ B w := by
    intro e heM
    have heE : e ∈ E_cut := (Finset.mem_filter.mp heM).1
    obtain ⟨u, hu, v, hv, huv_eq⟩ := (Finset.mem_filter.mp heE).2
    have huv_adj : H.Adj u v := by
      have he_mem : s(u, v) ∈ H.edgeSet := huv_eq ▸ e.2
      exact (H.mem_edgeSet).mp he_mem
    obtain ⟨p, hp⟩ := exists_walk_union_branchSets hB huv_adj (hf_mem u) (hf_mem v)
    have hfu_lt : hammingDist x₀ (f u) < r := (Finset.mem_filter.mp hu).2
    have hfv_ge : r ≤ hammingDist x₀ (f v) := by
      have hnot : ¬ (hammingDist x₀ (f v) < r) := fun hlt ↦
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
      omega
    obtain ⟨z, hz_supp, hz_dist⟩ := exists_mem_support_hammingDist_eq p hfu_lt.le hfv_ge
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_dist⟩, ?_⟩
    rcases hp z hz_supp with hzu | hzv
    · exact ⟨u, huv_eq.symm ▸ Sym2.mem_mk_left u v, hzu⟩
    · exact ⟨v, huv_eq.symm ▸ Sym2.mem_mk_right u v, hzv⟩
  let g : H.edgeSet → (Fin n → Fin k) := fun e ↦
    if hM : e ∈ M then (hM_wit e hM).choose else x₀
  have hM_le_sph : M.card ≤ (sph r).card := by
    refine Finset.card_le_card_of_injOn g (fun e heM ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · have heM' : e ∈ M := heM
      simp only [Finset.mem_coe, g, heM', ↓reduceDIte]
      exact (hM_wit e heM').choose_spec.1
    · have he₁M : e₁ ∈ M := he₁
      have he₂M : e₂ ∈ M := he₂
      simp only [g, he₁M, he₂M, ↓reduceDIte] at heq
      obtain ⟨w₁, hw₁e, hw₁B⟩ := (hM_wit e₁ he₁M).choose_spec.2
      obtain ⟨w₂, hw₂e, hw₂B⟩ := (hM_wit e₂ he₂M).choose_spec.2
      have hw_eq : w₁ = w₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hB.disjoint hne) hw₁B (heq ▸ hw₂B)
      subst hw_eq
      by_contra hne
      have hadj : H.lineGraph.Adj e₁ e₂ :=
        lineGraph_adj_iff_exists.mpr ⟨hne, w₁, hw₁e, hw₂e⟩
      have hc₁ : c e₁ = a₀ := (Finset.mem_filter.mp he₁M).2
      have hc₂ : c e₂ = a₀ := (Finset.mem_filter.mp he₂M).2
      exact hc hadj (hc₁.trans hc₂.symm)
  have hM_le_S : (M.card : ℝ) ≤ S := by
    have hle_nat : M.card ≤ n.choose r * (k - 1) ^ r :=
      (card_hammingSphere_uniformHammingGraph hk x₀ r) ▸ hM_le_sph
    exact (Nat.cast_le.mpr hle_nat).trans (hS r hr_le)
  have hE_le : (H.toDigraph.outCutArcCount (U r) : ℝ) ≤ ((d₀ + 1 : ℕ) : ℝ) * S := by
    rw [← hE_card]
    calc (E_cut.card : ℝ)
        ≤ ((d₀ + 1 : ℕ) : ℝ) * (M.card : ℝ) := by exact_mod_cast hpigeon
      _ ≤ ((d₀ + 1 : ℕ) : ℝ) * S := mul_le_mul_of_nonneg_left hM_le_S (Nat.cast_nonneg _)
  linarith

end NonMinorObstruction

/-! ### 4. Analytic Sphere-Size Upper Bounds -/

section AnalyticBounds

private lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hden_pos :
      0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  have hmul := (div_le_iff₀ hden_pos).mp hanti
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul zero_le_two _
  have hcoeff : Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
  calc (((m + 1)! : ℕ) : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := hmul
    _ = (Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by rw [hsqrt]; ring
    _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by rw [hcoeff]

private lemma choose_le_stirling_ratio {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) :
    (n.choose r : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) *
        (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
        ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) := by
  have hn1 : 1 ≤ n := by omega
  have hnr1 : 1 ≤ n - r := by omega
  have hr_le : r ≤ n := by omega
  have hchoose_eq : (n.choose r : ℝ) = (n ! : ℝ) / ((r ! : ℝ) * ((n - r)! : ℝ)) := by
    have hnat : n.choose r * (r ! * (n - r)!) = n ! := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hr_le
    have hreal : (n.choose r : ℝ) * ((r ! : ℝ) * ((n - r)! : ℝ)) = (n ! : ℝ) := by
      exact_mod_cast hnat
    have hden_ne : (r ! : ℝ) * ((n - r)! : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden_ne hreal
  have hnum := factorial_le_stirling_upper hn1
  have hden₁ := Stirling.le_factorial_stirling r
  have hden₂ := Stirling.le_factorial_stirling (n - r)
  have hden_prod :
      (Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r) *
        (Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ)) * (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r)) ≤
      (r ! : ℝ) * ((n - r)! : ℝ) :=
    mul_le_mul hden₁ hden₂ (by positivity) (by positivity)
  have hdiv_le : (n ! : ℝ) / ((r ! : ℝ) * ((n - r)! : ℝ)) ≤
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r) *
          (Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ)) *
            (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r))) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden_prod
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi * r) * Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ)) =
        2 * Real.pi * Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hrew : (2 * Real.pi * (r : ℝ)) * (2 * Real.pi * ((n - r : ℕ) : ℝ)) =
        (2 * Real.pi) ^ 2 * ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hexp_pow : (Real.exp 1) ^ r * (Real.exp 1) ^ (n - r) = (Real.exp 1) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  have hident :
      (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r) *
          (Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ)) *
            (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r))) =
      (Real.exp 1 / (2 * Real.pi)) *
        (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
        ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnr_ne : ((n - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsr_ne : Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) ≠ 0 := by positivity
    calc (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
            ((Real.sqrt (2 * Real.pi * r) * ((r : ℝ) / Real.exp 1) ^ r) *
              (Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ)) *
                (((n - r : ℕ) : ℝ) / Real.exp 1) ^ (n - r)))
        = (Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / (Real.exp 1) ^ n)) /
            ((Real.sqrt (2 * Real.pi * r) * Real.sqrt (2 * Real.pi * ((n - r : ℕ) : ℝ))) *
              (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) /
                ((Real.exp 1) ^ r * (Real.exp 1) ^ (n - r)))) := by
          simp only [div_pow]; ring
      _ = (Real.exp 1 * Real.sqrt n * ((n : ℝ) ^ n / (Real.exp 1) ^ n)) /
            ((2 * Real.pi * Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              (((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)) / (Real.exp 1) ^ n)) := by
          rw [hsqrt_prod, hexp_pow]
      _ = (Real.exp 1 / (2 * Real.pi)) *
            (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
            ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) := by
          field_simp [hpi_ne, he_ne, hr_ne, hnr_ne, hsr_ne]
  rw [hchoose_eq]
  exact hdiv_le.trans_eq hident

private lemma neg_kl_le_neg_sq_div_four {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    a * Real.log (p / a) + (1 - a) * Real.log ((1 - p) / (1 - a)) ≤ -((a - p) ^ 2 / 4) := by
  have ha1' : 0 < 1 - a := sub_pos.mpr ha1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hlog1 : Real.log (p / a) = 2 * Real.log (Real.sqrt (p / a)) := by
    rw [Real.log_sqrt (by positivity)]; ring
  have hlog2 : Real.log ((1 - p) / (1 - a)) = 2 * Real.log (Real.sqrt ((1 - p) / (1 - a))) := by
    rw [Real.log_sqrt (by positivity)]; ring
  have hle1 : Real.log (Real.sqrt (p / a)) ≤ Real.sqrt (p / a) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hle2 : Real.log (Real.sqrt ((1 - p) / (1 - a))) ≤ Real.sqrt ((1 - p) / (1 - a)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hmul1 : a * Real.sqrt (p / a) = Real.sqrt a * Real.sqrt p := by
    have hsa : Real.sqrt a ≠ 0 := by positivity
    rw [Real.sqrt_div hp0.le]
    calc a * (Real.sqrt p / Real.sqrt a)
        = (Real.sqrt a * Real.sqrt a) * (Real.sqrt p / Real.sqrt a) := by
            rw [Real.mul_self_sqrt ha0.le]
      _ = Real.sqrt a * Real.sqrt p := by field_simp [hsa]
  have hmul2 : (1 - a) * Real.sqrt ((1 - p) / (1 - a)) = Real.sqrt (1 - a) * Real.sqrt (1 - p) := by
    have hsa : Real.sqrt (1 - a) ≠ 0 := by positivity
    rw [Real.sqrt_div hp1'.le]
    calc (1 - a) * (Real.sqrt (1 - p) / Real.sqrt (1 - a))
        = (Real.sqrt (1 - a) * Real.sqrt (1 - a)) * (Real.sqrt (1 - p) / Real.sqrt (1 - a)) := by
            rw [Real.mul_self_sqrt ha1'.le]
      _ = Real.sqrt (1 - a) * Real.sqrt (1 - p) := by field_simp [hsa]
  have hhell : a * Real.log (p / a) + (1 - a) * Real.log ((1 - p) / (1 - a)) ≤
      -((Real.sqrt a - Real.sqrt p) ^ 2 + (Real.sqrt (1 - a) - Real.sqrt (1 - p)) ^ 2) := by
    have h1 : a * Real.log (p / a) ≤ 2 * (Real.sqrt a * Real.sqrt p - a) := by
      rw [hlog1]
      have := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ 2 * a)
      linarith [hmul1]
    have h2 : (1 - a) * Real.log ((1 - p) / (1 - a)) ≤
        2 * (Real.sqrt (1 - a) * Real.sqrt (1 - p) - (1 - a)) := by
      rw [hlog2]
      have := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 2 * (1 - a))
      linarith [hmul2]
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hp0.le, Real.sq_sqrt ha1'.le, Real.sq_sqrt hp1'.le]
  have hdiff : a - p = (Real.sqrt a - Real.sqrt p) * (Real.sqrt a + Real.sqrt p) := by
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hp0.le]
  have hsum_le : Real.sqrt a + Real.sqrt p ≤ 2 := by
    have h1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1.le
    have h2 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1.le
    linarith
  have hsq : (a - p) ^ 2 ≤ 4 * (Real.sqrt a - Real.sqrt p) ^ 2 := by
    have hsum_nn : 0 ≤ Real.sqrt a + Real.sqrt p := by positivity
    have hsq_sum : (Real.sqrt a + Real.sqrt p) ^ 2 ≤ 4 := by nlinarith
    calc (a - p) ^ 2
        = (Real.sqrt a - Real.sqrt p) ^ 2 * (Real.sqrt a + Real.sqrt p) ^ 2 := by
            rw [hdiff, mul_pow]
      _ ≤ (Real.sqrt a - Real.sqrt p) ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
      _ = 4 * (Real.sqrt a - Real.sqrt p) ^ 2 := by ring
  nlinarith [sq_nonneg (Real.sqrt (1 - a) - Real.sqrt (1 - p))]

private lemma pow_mul_div_le_add_one_pow_mul_exp {n r : ℕ} {x : ℝ} (hx : 0 < x)
    (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) :
    x ^ r * ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) ≤
      (x + 1) ^ n * Real.exp (-((n : ℝ) * ((r : ℝ) / (n : ℝ) - x / (x + 1)) ^ 2 / 4)) := by
  have hr_le : r ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1_pos : 0 < x + 1 := by linarith
  let a : ℝ := (r : ℝ) / (n : ℝ)
  let p : ℝ := x / (x + 1)
  have ha0 : 0 < a := div_pos hr_pos hn_pos
  have ha1 : a < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
  have hp0 : 0 < p := div_pos hx hx1_pos
  have hp1 : p < 1 := (div_lt_one hx1_pos).mpr (by linarith)
  have h1ma : 1 - a = ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
    dsimp only [a]
    rw [hsub]
    field_simp [hn_pos.ne']
  have h1mp : 1 - p = 1 / (x + 1) := by
    dsimp only [p]
    field_simp [hx1_pos.ne']
    ring
  have hratio_eq :
      (x ^ r * ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)))) / (x + 1) ^ n =
        (p / a) ^ r * ((1 - p) / (1 - a)) ^ (n - r) := by
    have hpa : p / a = x * (n : ℝ) / ((x + 1) * (r : ℝ)) := by
      dsimp only [p, a]; field_simp [hx1_pos.ne', hr_pos.ne', hn_pos.ne']
    have hqa : (1 - p) / (1 - a) = (n : ℝ) / ((x + 1) * ((n - r : ℕ) : ℝ)) := by
      rw [h1mp, h1ma]; field_simp [hx1_pos.ne', hnr_pos.ne', hn_pos.ne']
    rw [hpa, hqa, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
    have hnpow : (n : ℝ) ^ r * (n : ℝ) ^ (n - r) = (n : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    have hxpow : (x + 1) ^ r * (x + 1) ^ (n - r) = (x + 1) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    calc (x ^ r * ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)))) / (x + 1) ^ n
        = (x ^ r * ((n : ℝ) ^ r * (n : ℝ) ^ (n - r))) /
            (((x + 1) ^ r * (x + 1) ^ (n - r)) * ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r))) := by
          rw [hnpow, hxpow]; ring
      _ = x ^ r * (n : ℝ) ^ r / ((x + 1) ^ r * (r : ℝ) ^ r) *
            ((n : ℝ) ^ (n - r) / ((x + 1) ^ (n - r) * ((n - r : ℕ) : ℝ) ^ (n - r))) := by
          ring
  have hkl := neg_kl_le_neg_sq_div_four ha0 ha1 hp0 hp1
  have hlog_le : Real.log ((p / a) ^ r * ((1 - p) / (1 - a)) ^ (n - r)) ≤
      -((n : ℝ) * (a - p) ^ 2 / 4) := by
    have hpa_pos : 0 < p / a := div_pos hp0 ha0
    have hqa_pos : 0 < (1 - p) / (1 - a) := div_pos (sub_pos.mpr hp1) (sub_pos.mpr ha1)
    rw [Real.log_mul (pow_pos hpa_pos r).ne' (pow_pos hqa_pos (n - r)).ne', Real.log_pow,
      Real.log_pow]
    have hr_eq : (r : ℝ) = (n : ℝ) * a := by dsimp only [a]; field_simp [hn_pos.ne']
    have hnr_eq : ((n - r : ℕ) : ℝ) = (n : ℝ) * (1 - a) := by rw [h1ma]; field_simp [hn_pos.ne']
    rw [hr_eq, hnr_eq]
    have hmul := mul_le_mul_of_nonneg_left hkl hn_pos.le
    linarith
  have hexp_le : (p / a) ^ r * ((1 - p) / (1 - a)) ^ (n - r) ≤
      Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4)) := by
    have hpos : 0 < (p / a) ^ r * ((1 - p) / (1 - a)) ^ (n - r) := by
      have hpa_pos : 0 < p / a := div_pos hp0 ha0
      have hqa_pos : 0 < (1 - p) / (1 - a) := div_pos (sub_pos.mpr hp1) (sub_pos.mpr ha1)
      positivity
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_le
  rw [← hratio_eq] at hexp_le
  exact (div_le_iff₀ (pow_pos hx1_pos n)).mp hexp_le |>.trans_eq (mul_comm _ _)

/-- Explicit Stirling upper bound on binomial coefficients: for every `d ≥ 1` and every `r`,
`(d.choose r : ℝ) < (Real.sqrt 2 * Real.exp 1 / Real.sqrt Real.pi) * (2 ^ d / Real.sqrt d)`. -/
theorem choose_lt_two_pow_div_sqrt {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    (d.choose r : ℝ) <
      (Real.sqrt 2 * Real.exp 1 / Real.sqrt Real.pi) * ((2 : ℝ) ^ d / Real.sqrt d) := by
  have hmid : (d.choose r : ℝ) ≤ (d.choose (d / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle r d
  refine lt_of_le_of_lt hmid ?_
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.reduceDiv, Nat.choose_zero_right, Nat.cast_one, pow_one, Real.sqrt_one, div_one]
    have hpi4 : Real.sqrt Real.pi < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_mul_eq_mul_div, one_lt_div hpi_pos]
    nlinarith
  · have hd2 : 2 ≤ d := by omega
    let m : ℕ := d / 2
    have hm1 : 1 ≤ m := by omega
    have hmd : m + 1 ≤ d := by omega
    have hst := choose_le_stirling_ratio hm1 hmd
    have hkl := pow_mul_div_le_add_one_pow_mul_exp (x := (1 : ℝ)) zero_lt_one hm1 hmd
    have hpow_le : (d : ℝ) ^ d / ((m : ℝ) ^ m * ((d - m : ℕ) : ℝ) ^ (d - m)) ≤ (2 : ℝ) ^ d := by
      have hexp1 : Real.exp (-((d : ℝ) * ((m : ℝ) / (d : ℝ) - 1 / (1 + 1)) ^ 2 / 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (d : ℝ) * ((m : ℝ) / (d : ℝ) - 1 / (1 + 1)) ^ 2 / 4 := by positivity
        linarith
      have h11 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [one_pow, one_mul, h11] at hkl
      exact hkl.trans (by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) d])
    have hprod_ge : (2 : ℝ) * (d : ℝ) ^ 2 ≤ 9 * ((m : ℝ) * ((d - m : ℕ) : ℝ)) := by
      have hnat : 2 * d ^ 2 ≤ 9 * (m * (d - m)) := by
        have hdm : d = 2 * m ∨ d = 2 * m + 1 := by omega
        rcases hdm with heq | heq
        · rw [heq, show 2 * m - m = m by omega]; nlinarith
        · rw [heq, show 2 * m + 1 - m = m + 1 by omega]; nlinarith
      exact_mod_cast hnat
    have hsqrt_ge : Real.sqrt 2 / 3 * (d : ℝ) ≤ Real.sqrt ((m : ℝ) * ((d - m : ℕ) : ℝ)) := by
      have hle : (Real.sqrt 2 / 3 * (d : ℝ)) ^ 2 ≤ (m : ℝ) * ((d - m : ℕ) : ℝ) := by
        rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
        linarith
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr hle
    have hsqrt_div : Real.sqrt d / Real.sqrt ((m : ℝ) * ((d - m : ℕ) : ℝ)) ≤
        3 / (Real.sqrt 2 * Real.sqrt d) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hsm_pos : 0 < Real.sqrt ((m : ℝ) * ((d - m : ℕ) : ℝ)) := by
        have : 0 < (m : ℝ) * ((d - m : ℕ) : ℝ) := by
          have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < ((d - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        exact Real.sqrt_pos.mpr this
      rw [div_le_div_iff₀ hsm_pos (mul_pos hs2_pos hsd_pos)]
      calc Real.sqrt d * (Real.sqrt 2 * Real.sqrt d)
          = Real.sqrt 2 * (Real.sqrt d * Real.sqrt d) := by ring
        _ = Real.sqrt 2 * (d : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le]
        _ = 3 * (Real.sqrt 2 / 3 * (d : ℝ)) := by ring
        _ ≤ 3 * Real.sqrt ((m : ℝ) * ((d - m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)
    have hbound : (d.choose m : ℝ) ≤
        (3 * Real.exp 1 / (2 * Real.sqrt 2 * Real.pi)) * ((2 : ℝ) ^ d / Real.sqrt d) := by
      have h1 : (Real.exp 1 / (2 * Real.pi)) *
            (Real.sqrt d / Real.sqrt ((m : ℝ) * ((d - m : ℕ) : ℝ))) *
            ((d : ℝ) ^ d / ((m : ℝ) ^ m * ((d - m : ℕ) : ℝ) ^ (d - m))) ≤
          (Real.exp 1 / (2 * Real.pi)) * (3 / (Real.sqrt 2 * Real.sqrt d)) * (2 : ℝ) ^ d := by
        have hstep1 := mul_le_mul_of_nonneg_left hsqrt_div
          (by positivity : (0 : ℝ) ≤ Real.exp 1 / (2 * Real.pi))
        exact mul_le_mul hstep1 hpow_le (by positivity) (by positivity)
      refine (hst.trans h1).trans_eq ?_
      ring
    have hconst_lt : 3 * Real.exp 1 / (2 * Real.sqrt 2 * Real.pi) <
        Real.sqrt 2 * Real.exp 1 / Real.sqrt Real.pi := by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hspi_gt_one : 1 < Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
      rw [div_lt_div_iff₀ (by positivity) hspi_pos]
      have hrhs : Real.sqrt 2 * Real.exp 1 * (2 * Real.sqrt 2 * Real.pi) =
          4 * Real.exp 1 * Real.pi := by
        calc Real.sqrt 2 * Real.exp 1 * (2 * Real.sqrt 2 * Real.pi)
            = 2 * (Real.sqrt 2 * Real.sqrt 2) * Real.exp 1 * Real.pi := by ring
          _ = 2 * 2 * Real.exp 1 * Real.pi := by rw [Real.mul_self_sqrt zero_le_two]
          _ = 4 * Real.exp 1 * Real.pi := by ring
      rw [hrhs]
      have hspi_lt_pi : Real.sqrt Real.pi < Real.pi := by
        calc Real.sqrt Real.pi = Real.sqrt Real.pi * 1 := (mul_one _).symm
          _ < Real.sqrt Real.pi * Real.sqrt Real.pi :=
              mul_lt_mul_of_pos_left hspi_gt_one hspi_pos
          _ = Real.pi := Real.mul_self_sqrt hpi_pos.le
      nlinarith
    have hfactor_pos : 0 < (2 : ℝ) ^ d / Real.sqrt d := by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact hbound.trans_lt (mul_lt_mul_of_pos_right hconst_lt hfactor_pos)

/-- For every `k ≥ 1`, there exists a constant `B > 0` such that
`(n.choose r : ℝ) * k ^ r ≤ B * ((k + 1) ^ n / Real.sqrt n)` for all `n ≥ 1` and `r ≤ n`. -/
theorem exists_const_choose_mul_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r ≤ n →
      (n.choose r : ℝ) * (k : ℝ) ^ r ≤ B * ((k + 1 : ℝ) ^ n / Real.sqrt n) := by
  let kr : ℝ := (k : ℝ)
  have hkr1 : 1 ≤ kr := Nat.one_le_cast.mpr hk
  have hkr_pos : 0 < kr := by linarith
  have hkr1_pos : 0 < kr + 1 := by linarith
  let B₁ : ℝ := Real.exp 1 / Real.pi * (kr + 1)
  let B₂ : ℝ := Real.exp 1 / (2 * Real.pi) * (16 * Real.sqrt 2 * (kr + 1) ^ 2)
  let B : ℝ := max kr (max B₁ B₂)
  refine ⟨B, lt_of_lt_of_le hkr_pos (le_max_left _ _), fun n hn r hr ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_le_n : Real.sqrt n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.sqrt_le_left hn_pos.le]
    nlinarith
  have hfactor_nn : 0 ≤ (kr + 1) ^ n / Real.sqrt n := by positivity
  by_cases hbdry : r = 0 ∨ r = n
  · have hkrn : (n.choose r : ℝ) * kr ^ r ≤ kr ^ n := by
      rcases hbdry with rfl | rfl
      · simp [one_le_pow₀ hkr1]
      · simp
    have hbern : (n : ℝ) / kr ≤ (1 + 1 / kr) ^ n := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / kr by
        have : (0 : ℝ) ≤ 1 / kr := by positivity
        linarith) n
      have hdiv : (n : ℝ) * (1 / kr) = (n : ℝ) / kr := by ring
      linarith
    have hpow_le : kr ^ n * (n : ℝ) ≤ kr * (kr + 1) ^ n := by
      have h1 : (kr + 1) ^ n = kr ^ n * (1 + 1 / kr) ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp [hkr_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hbern (pow_nonneg hkr_pos.le n)
      rw [← h1] at h2
      have h3 : kr ^ n * ((n : ℝ) / kr) * kr = kr ^ n * (n : ℝ) := by field_simp [hkr_pos.ne']
      have h4 := mul_le_mul_of_nonneg_right h2 hkr_pos.le
      linarith
    have hstep : kr ^ n ≤ kr * ((kr + 1) ^ n / Real.sqrt n) := by
      rw [mul_div_assoc', le_div_iff₀ hsn_pos]
      exact (mul_le_mul_of_nonneg_left hsn_le_n (pow_nonneg hkr_pos.le n)).trans hpow_le
    exact hkrn.trans (hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfactor_nn))
  · push Not at hbdry
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hbdry.1
    have hrn : r + 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hst := choose_le_stirling_ratio hr1 hrn
    have hkl := pow_mul_div_le_add_one_pow_mul_exp hkr_pos hr1 hrn
    let a : ℝ := (r : ℝ) / (n : ℝ)
    let p : ℝ := kr / (kr + 1)
    let δ : ℝ := 1 / (2 * (kr + 1))
    have hmain : (n.choose r : ℝ) * kr ^ r ≤
        (Real.exp 1 / (2 * Real.pi)) *
          (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
          ((kr + 1) ^ n * Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4))) := by
      calc (n.choose r : ℝ) * kr ^ r
          ≤ ((Real.exp 1 / (2 * Real.pi)) *
                (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
                ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)))) * kr ^ r :=
              mul_le_mul_of_nonneg_right hst (pow_nonneg hkr_pos.le r)
        _ = (Real.exp 1 / (2 * Real.pi)) *
              (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              (kr ^ r * ((n : ℝ) ^ n / ((r : ℝ) ^ r * ((n - r : ℕ) : ℝ) ^ (n - r)))) := by ring
        _ ≤ (Real.exp 1 / (2 * Real.pi)) *
              (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              ((kr + 1) ^ n * Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4))) :=
              mul_le_mul_of_nonneg_left hkl (by positivity)
    by_cases hclose : |a - p| ≤ δ
    · have hclose' := abs_le.mp hclose
      have ha_lo : δ ≤ a := by
        have hp_sub : p - δ = (2 * kr - 1) / (2 * (kr + 1)) := by
          dsimp only [p, δ]; field_simp [hkr1_pos.ne']
        have hge : δ ≤ p - δ := by
          rw [hp_sub]
          dsimp only [δ]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith [hclose'.1]
      have h1ma_lo : δ ≤ 1 - a := by
        have hp_add : 1 - (p + δ) = δ := by
          dsimp only [p, δ]; field_simp [hkr1_pos.ne']; ring
        linarith [hclose'.2]
      have hprod_lo : δ ^ 2 * (n : ℝ) ^ 2 ≤ (r : ℝ) * ((n - r : ℕ) : ℝ) := by
        have hr_eq : (r : ℝ) = a * (n : ℝ) := by dsimp only [a]; field_simp [hn_pos.ne']
        have hnr_eq : ((n - r : ℕ) : ℝ) = (1 - a) * (n : ℝ) := by
          rw [Nat.cast_sub hr]; dsimp only [a]; field_simp [hn_pos.ne']
        rw [hr_eq, hnr_eq]
        have hmul : δ * δ ≤ a * (1 - a) :=
          mul_le_mul ha_lo h1ma_lo (by positivity) (by positivity)
        have h1 : δ ^ 2 * (n : ℝ) ^ 2 = (δ * δ) * (n : ℝ) ^ 2 := by ring
        have h2 : a * (n : ℝ) * ((1 - a) * (n : ℝ)) = (a * (1 - a)) * (n : ℝ) ^ 2 := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      have hsqrt_lo : δ * (n : ℝ) ≤ Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by
        have hsq : (δ * (n : ℝ)) ^ 2 ≤ (r : ℝ) * ((n - r : ℕ) : ℝ) := by
          rw [mul_pow]; exact hprod_lo
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
      have hsqrt_div : Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) ≤
          2 * (kr + 1) / Real.sqrt n := by
        have hsm_pos : 0 < Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by
          have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        rw [div_le_div_iff₀ hsm_pos hsn_pos]
        calc Real.sqrt n * Real.sqrt n
            = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          _ = 2 * (kr + 1) * (δ * (n : ℝ)) := by
              dsimp only [δ]; field_simp [hkr1_pos.ne']
          _ ≤ 2 * (kr + 1) * Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_lo (by positivity)
      have hexp_le : Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (n : ℝ) * (a - p) ^ 2 / 4 := by positivity
        linarith
      have hB₁_bound : (n.choose r : ℝ) * kr ^ r ≤ B₁ * ((kr + 1) ^ n / Real.sqrt n) := by
        have hstep1 : (Real.exp 1 / (2 * Real.pi)) *
              (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              ((kr + 1) ^ n * Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4))) ≤
            (Real.exp 1 / (2 * Real.pi)) * (2 * (kr + 1) / Real.sqrt n) * ((kr + 1) ^ n * 1) := by
          have hA := mul_le_mul_of_nonneg_left hsqrt_div
            (by positivity : (0 : ℝ) ≤ Real.exp 1 / (2 * Real.pi))
          have hB' := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hkr1_pos.le n)
          exact mul_le_mul hA hB' (by positivity) (by positivity)
        refine (hmain.trans hstep1).trans_eq ?_
        dsimp only [B₁]
        ring
      have hB₁_le : B₁ ≤ B := (le_max_left B₁ B₂).trans (le_max_right kr _)
      exact hB₁_bound.trans (mul_le_mul_of_nonneg_right hB₁_le hfactor_nn)
    · push Not at hclose
      have hprod_ge : (n : ℝ) / 2 ≤ (r : ℝ) * ((n - r : ℕ) : ℝ) := by
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
        have hnr_ge1 : (1 : ℝ) ≤ ((n - r : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hsum : (r : ℝ) + ((n - r : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hr
        have hn2_r : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
        nlinarith [mul_nonneg (sub_nonneg.mpr hr_ge1) (sub_nonneg.mpr hnr_ge1)]
      have hsqrt_div : Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) ≤ Real.sqrt 2 := by
        have hsm_pos : 0 < Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ)) := by
          have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have : (0 : ℝ) < ((n - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        rw [div_le_iff₀ hsm_pos, ← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt (by linarith)
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      have hsq_ge : δ ^ 2 ≤ (a - p) ^ 2 := by
        rw [← sq_abs (a - p)]
        exact pow_le_pow_left₀ hδ_pos.le hclose.le 2
      have hx_ge : (n : ℝ) * δ ^ 2 / 4 ≤ (n : ℝ) * (a - p) ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hsq_ge hn_pos.le
        linarith
      have hx_pos : 0 < (n : ℝ) * (a - p) ^ 2 / 4 := by
        have : 0 < (n : ℝ) * δ ^ 2 / 4 := by positivity
        linarith
      have hexp_le : Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4)) ≤
          16 * (kr + 1) ^ 2 / Real.sqrt n := by
        have h1 : (n : ℝ) * (a - p) ^ 2 / 4 ≤ Real.exp ((n : ℝ) * (a - p) ^ 2 / 4) := by
          have := Real.add_one_le_exp ((n : ℝ) * (a - p) ^ 2 / 4)
          linarith
        have h2 : Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4)) ≤
            ((n : ℝ) * (a - p) ^ 2 / 4)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hx_pos h1
        have h3 : ((n : ℝ) * (a - p) ^ 2 / 4)⁻¹ ≤ ((n : ℝ) * δ ^ 2 / 4)⁻¹ :=
          inv_anti₀ (by positivity) hx_ge
        have h4 : ((n : ℝ) * δ ^ 2 / 4)⁻¹ = 16 * (kr + 1) ^ 2 / (n : ℝ) := by
          dsimp only [δ]; field_simp [hkr1_pos.ne', hn_pos.ne']; ring
        have h5 : 16 * (kr + 1) ^ 2 / (n : ℝ) ≤ 16 * (kr + 1) ^ 2 / Real.sqrt n :=
          div_le_div_of_nonneg_left (by positivity) hsn_pos hsn_le_n
        exact (h2.trans h3).trans (h4.le.trans h5)
      have hB₂_bound : (n.choose r : ℝ) * kr ^ r ≤ B₂ * ((kr + 1) ^ n / Real.sqrt n) := by
        have hstep1 : (Real.exp 1 / (2 * Real.pi)) *
              (Real.sqrt n / Real.sqrt ((r : ℝ) * ((n - r : ℕ) : ℝ))) *
              ((kr + 1) ^ n * Real.exp (-((n : ℝ) * (a - p) ^ 2 / 4))) ≤
            (Real.exp 1 / (2 * Real.pi)) * Real.sqrt 2 *
              ((kr + 1) ^ n * (16 * (kr + 1) ^ 2 / Real.sqrt n)) := by
          have hA := mul_le_mul_of_nonneg_left hsqrt_div
            (by positivity : (0 : ℝ) ≤ Real.exp 1 / (2 * Real.pi))
          have hB' := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hkr1_pos.le n)
          exact mul_le_mul hA hB' (by positivity) (by positivity)
        refine (hmain.trans hstep1).trans_eq ?_
        dsimp only [B₂]
        ring
      have hB₂_le : B₂ ≤ B := (le_max_right B₁ B₂).trans (le_max_right kr _)
      exact hB₂_bound.trans (mul_le_mul_of_nonneg_right hB₂_le hfactor_nn)

end AnalyticBounds

/-! ### 5. Minor-Universality Upper Bounds for Hypercubes and Product Graphs -/

section UpperBounds

/-- Every finite Cartesian box product of `n` simple graphs each having at most `k` vertices is a
minor (in fact, a subgraph) of `SimpleGraph.uniformHammingGraph n k`. -/
theorem piBoxProd_isMinor_uniformHammingGraph {n k : ℕ} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) (hcard : ∀ i, Fintype.card (V i) ≤ k) :
    (piBoxProd G).IsMinor (uniformHammingGraph n k) := by
  let f : (∀ i, V i) → (Fin n → Fin k) := fun x i ↦
    Fin.castLE (hcard i) (Fintype.equivFin (V i) (x i))
  have hf_inj : Function.Injective f := fun x y hxy ↦ funext fun i ↦
    (Fintype.equivFin (V i)).injective (Fin.castLE_injective (hcard i) (congrFun hxy i))
  refine _root_.SimpleGraph.IsMinor.of_injective_of_adj hf_inj fun x y hadj ↦ ?_
  rcases hadj with ⟨i, hi_adj, heq⟩
  refine ⟨i, ?_, fun j hj ↦ ?_⟩
  · intro hfi
    exact (G i).ne_of_adj hi_adj
      ((Fintype.equivFin (V i)).injective (Fin.castLE_injective (hcard i) hfi))
  · simp [f, heq j hj]

private lemma one_le_pow_div_sqrt {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (k : ℝ) ^ n / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_le_n : Real.sqrt n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [Real.sqrt_le_left hn_pos.le]
    nlinarith
  have hn_le_kn : (n : ℝ) ≤ (k : ℝ) ^ n := by
    have h2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
    have h2k : 2 ^ n ≤ k ^ n := Nat.pow_le_pow_left hk n
    exact_mod_cast h2.trans h2k
  exact (one_le_div hsn_pos).mpr (hsn_le_n.trans hn_le_kn)

private lemma exists_const_not_isMinor_uniformHammingGraph_of_sphere_bound {k : ℕ} (hk : 2 ≤ k)
    {B : ℝ} (hB_pos : 0 < B)
    (hB : ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r ≤ n →
      ((n.choose r * (k - 1) ^ r : ℕ) : ℝ) ≤ B * ((k : ℝ) ^ n / Real.sqrt n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∀ v, ∃ w, H.Adj v w) ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (k : ℝ) ^ n / Real.sqrt n ∧
        ¬ H.IsMinor (uniformHammingGraph n k) := by
  obtain ⟨d₀, hd₀, N₀, hfam⟩ :=
    exists_isSpectralExpander_family (ε := (1 / 2 : ℝ)) (δ := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 10 * ((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)
  have hα_pos : 0 < α := by positivity
  let C : ℝ := ((d₀ : ℝ) / 2) * ((N₀ : ℝ) + 1 + 2 * α * B)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  let S : ℝ := B * ((k : ℝ) ^ n / Real.sqrt n)
  have hS_pos : 0 < S := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let N : ℕ := max N₀ ⌈2 * α * S⌉₊
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_ge_req : 2 * α * S ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * α * S)).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hN_le : (N : ℝ) ≤ (N₀ : ℝ) + 2 * α * S + 1 := by
    dsimp only [N]
    rcases max_cases N₀ ⌈2 * α * S⌉₊ with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq]
      have : 0 ≤ 2 * α * S := by positivity
      linarith
    · rw [hEq]
      have hceil_lt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * α * S)
      have hN₀_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
      linarith
  obtain ⟨m, ⟨hm_lo, hm_hi⟩, H, hH⟩ := hfam N hN_ge_N₀
  refine ⟨m, H, ?_, ?_, ?_⟩
  · classical
    intro v
    have hdeg_pos : 0 < (H.neighborFinset v).card := by
      rw [H.card_neighborFinset_eq_degree, hH.isRegularOfDegree.degree_eq v]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
    exact ⟨w, (H.mem_neighborFinset v w).mp hw⟩
  · classical
    have hedge_card : (H.edgeSet.ncard : ℝ) = ((d₀ : ℝ) / 2) * (m : ℝ) := by
      have hnc : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
      have htwice : 2 * H.edgeFinset.card = m * d₀ := by
        have hsum := H.sum_degrees_eq_twice_card_edges
        have hdeg_sum : ∑ v : Fin m, H.degree v = m * d₀ := by
          simp [hH.isRegularOfDegree.degree_eq]
        omega
      have htwice_r : (2 : ℝ) * (H.edgeSet.ncard : ℝ) = (m : ℝ) * (d₀ : ℝ) := by
        rw [hnc]
        exact_mod_cast htwice
      linarith
    have h1_le : (1 : ℝ) ≤ (k : ℝ) ^ n / Real.sqrt n := one_le_pow_div_sqrt hk hn
    have hN_bound : (N : ℝ) ≤ ((N₀ : ℝ) + 1 + 2 * α * B) * ((k : ℝ) ^ n / Real.sqrt n) := by
      calc (N : ℝ)
          ≤ ((N₀ : ℝ) + 1) * 1 + 2 * α * B * ((k : ℝ) ^ n / Real.sqrt n) := by
            dsimp only [S] at hN_le; linarith
        _ ≤ ((N₀ : ℝ) + 1) * ((k : ℝ) ^ n / Real.sqrt n) +
              2 * α * B * ((k : ℝ) ^ n / Real.sqrt n) := by
            gcongr
        _ = ((N₀ : ℝ) + 1 + 2 * α * B) * ((k : ℝ) ^ n / Real.sqrt n) := by ring
    calc (H.edgeSet.ncard : ℝ)
        = ((d₀ : ℝ) / 2) * (m : ℝ) := hedge_card
      _ ≤ ((d₀ : ℝ) / 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hm_hi (by positivity)
      _ ≤ ((d₀ : ℝ) / 2) * (((N₀ : ℝ) + 1 + 2 * α * B) * ((k : ℝ) ^ n / Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left hN_bound (by positivity)
      _ = C * (k : ℝ) ^ n / Real.sqrt n := by dsimp only [C]; ring
  · classical
    have hh : (d₀ : ℝ) / 4 ≤ H.edgeIsoperimetric := by
      have hcheeg := IsSpectralExpander.edgeIsoperimetric_ge hH hd₀
      linarith
    have hm_ge_αS : α * S ≤ (m : ℝ) := by linarith
    have hcard_fin : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
    have hSm : 10 * S ≤ (Fintype.card (Fin m) : ℝ) := by
      rw [hcard_fin]
      have hα_ge : (10 : ℝ) ≤ α := by
        dsimp only [α]
        rw [le_div_iff₀ hd₀_pos]
        have : (d₀ : ℝ) ≤ ((d₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d₀
        linarith
      exact (mul_le_mul_of_nonneg_right hα_ge hS_pos.le).trans hm_ge_αS
    have hcut : ((d₀ + 1 : ℕ) : ℝ) * S ≤
        (4 / 10 : ℝ) * ((d₀ : ℝ) / 4) * (Fintype.card (Fin m) : ℝ) := by
      rw [hcard_fin]
      have h1 : (4 / 10 : ℝ) * ((d₀ : ℝ) / 4) * (α * S) = ((d₀ + 1 : ℕ) : ℝ) * S := by
        dsimp only [α]
        field_simp [hd₀_pos.ne']
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hm_ge_αS (by positivity)
    exact not_isMinor_uniformHammingGraph_of_expander (by omega : 0 < k)
      (fun v ↦ (hH.isRegularOfDegree.degree_eq v).le) hh (hB n hn) hSm hcut

/-- For every `k ≥ 2`, there exists a constant `C > 0` such that for every `n ≥ 1`, there is an
isolated-vertex-free finite graph `H` with at most `C * k ^ n / Real.sqrt n` edges that is not a
minor of `SimpleGraph.uniformHammingGraph n k`. -/
theorem exists_const_not_isMinor_uniformHammingGraph {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∀ v, ∃ w, H.Adj v w) ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (k : ℝ) ^ n / Real.sqrt n ∧
        ¬ H.IsMinor (uniformHammingGraph n k) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_const_choose_mul_pow_le (k := k - 1) (by omega)
  refine exists_const_not_isMinor_uniformHammingGraph_of_sphere_bound hk hB_pos fun n hn r hr ↦ ?_
  have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    simp
  have hcast : ((n.choose r * (k - 1) ^ r : ℕ) : ℝ) =
      (n.choose r : ℝ) * ((k - 1 : ℕ) : ℝ) ^ r := by push_cast; rfl
  rw [hcast, ← hk_eq]
  exact hB n hn r hr

/-- **Minor-universality upper bound for Cartesian box products**: for every `k ≥ 2`, there exists
a constant `C > 0` such that for every `n ≥ 1` and every family of `n` finite graphs `G i` each
having at most `k` vertices, there exists an isolated-vertex-free finite graph `H` with at most
`C * k ^ n / Real.sqrt n` edges that is not a minor of `SimpleGraph.piBoxProd G`. -/
theorem exists_const_not_isMinor_piBoxProd.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (V : Fin n → Type u) [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)),
        (∀ i, Fintype.card (V i) ≤ k) →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
          (∀ v, ∃ w, H.Adj v w) ∧
          (H.edgeSet.ncard : ℝ) ≤ C * (k : ℝ) ^ n / Real.sqrt n ∧
          ¬ H.IsMinor (piBoxProd G) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_not_isMinor_uniformHammingGraph hk
  refine ⟨C, hC_pos, fun n hn V _ G hcard ↦ ?_⟩
  obtain ⟨m, H, hnoiso, hedges, hnotminor⟩ := hC n hn
  exact ⟨m, H, hnoiso, hedges, fun hmin ↦
    hnotminor (hmin.trans (piBoxProd_isMinor_uniformHammingGraph G hcard))⟩

/-- **Minor-universality upper bound for binary hypercubes**: there exists an absolute constant
`C > 0` such that for every `d ≥ 1`, there exists an isolated-vertex-free finite graph `H` with at
most `C * 2 ^ d / Real.sqrt d` edges that is not a minor of `SimpleGraph.hypercubeGraph d`. -/
theorem exists_const_not_isMinor_hypercubeGraph :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        (∀ v, ∃ w, H.Adj v w) ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (2 : ℝ) ^ d / Real.sqrt d ∧
        ¬ H.IsMinor (hypercubeGraph d) := by
  let B : ℝ := Real.sqrt 2 * Real.exp 1 / Real.sqrt Real.pi
  have hB_pos : 0 < B := by
    have : 0 < Real.pi := Real.pi_pos
    positivity
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_const_not_isMinor_uniformHammingGraph_of_sphere_bound (k := 2) le_rfl hB_pos
      fun d hd r _ ↦ by
        simpa [B] using (choose_lt_two_pow_div_sqrt hd r).le
  refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
  obtain ⟨m, H, hnoiso, hedges, hnotminor⟩ := hC d hd
  refine ⟨m, H, hnoiso, by simpa using hedges, fun hmin ↦ hnotminor ?_⟩
  exact (uniformHammingGraphTwoIsoHypercubeGraph d).isMinor_congr_right.mpr hmin

end UpperBounds

end SimpleGraph

end Papers.arxiv_2501_13730
