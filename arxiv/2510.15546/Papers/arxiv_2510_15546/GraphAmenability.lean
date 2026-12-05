module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regularity, Følner Amenability, and Graph Quadratic Forms

Formalizes the infinite-graph regularity, Følner vertex-boundary amenability, and Dirichlet /
signless Laplacian quadratic-form infrastructure of Section 7 of Ennaceur and Jadlaoui
(`arXiv:2510.15546`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `IsRegularOfDeg`, `IsRegularOfDeg.locallyFinite`, `IsRegularOfDeg.isRegularOfDegree`.
* `innerVertexBoundary`, `innerVertexBoundaryFinset`, `ncard_innerVertexBoundary`,
  `IsGraphAmenable`, `IsGraphAmenable.exists_finset_lt`, `isGraphAmenable_of_bounded_lattice`.
* `graphDirichletEnergy`, `graphSignlessEnergy`, `tsum_neighborSet_eq_sum`,
  `graphDirichletEnergy_eq_tsum_neighborFinset`, `graphSignlessEnergy_eq_tsum_neighborFinset`,
  `IsRegularOfDeg.summable_dirichletEnergy`.
* `not_isBipartite_of_triangle`, `hypercubicParityColor`,
  `hypercubicParityColor_ne_of_sum_abs_eq_one`, `isRegularOfDeg_hypercubic`,
  `isRegularOfDeg_bipartiteSublattice`.

## Source correspondence

* Section `sharp` (`0712_v26.tex`, lines 1388–1413, 1465–1493): Følner amenability
  (`IsGraphAmenable`), inner vertex boundary (`innerVertexBoundary`), and vertex/signless
  quadratic forms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Regularity, amenability, and quadratic forms on infinite graphs -/

/-- A simple graph `G` is regular of finite degree `d` if every vertex admits an explicit `Finset`
of `d` adjacent neighbors. -/
def IsRegularOfDeg {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, ∃ s : Finset V, (∀ u, u ∈ s ↔ G.Adj v u) ∧ s.card = d

lemma isRegularOfDeg_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    IsRegularOfDeg G d = ∀ v : V, ∃ s : Finset V, (∀ u, u ∈ s ↔ G.Adj v u) ∧ s.card = d := rfl

/-- Every graph satisfying `IsRegularOfDeg G d` is locally finite. -/
@[instance_reducible]
noncomputable def IsRegularOfDeg.locallyFinite {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) : G.LocallyFinite :=
  fun v ↦ Fintype.ofFinset (hG v).choose fun u ↦ (hG v).choose_spec.1 u

/-- Any locally finite graph satisfying `IsRegularOfDeg G d` satisfies `G.IsRegularOfDegree d`. -/
theorem IsRegularOfDeg.isRegularOfDegree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hG : IsRegularOfDeg G d) : G.IsRegularOfDegree d := by
  intro v
  rcases hG v with ⟨s, hs, hcard⟩
  have hfin : G.neighborFinset v = s := by ext u; exact (G.mem_neighborFinset v u).trans (hs u).symm
  rw [← G.card_neighborFinset_eq_degree v, hfin, hcard]

/-- The inner vertex boundary `{x ∈ Ω | ∃ y ∉ Ω, G.Adj x y}` of a finite vertex set `Ω`. -/
def innerVertexBoundary {V : Type*} (G : SimpleGraph V) (Ω : Finset V) : Set V :=
  { x ∈ (Ω : Set V) | ∃ y ∉ Ω, G.Adj x y }

lemma innerVertexBoundary_def {V : Type*} (G : SimpleGraph V) (Ω : Finset V) :
    innerVertexBoundary G Ω = { x ∈ (Ω : Set V) | ∃ y ∉ Ω, G.Adj x y } := rfl

@[simp]
lemma mem_innerVertexBoundary {V : Type*} {G : SimpleGraph V} {Ω : Finset V} {x : V} :
    x ∈ innerVertexBoundary G Ω ↔ x ∈ Ω ∧ ∃ y ∉ Ω, G.Adj x y := Iff.rfl

/-- The inner vertex boundary of `Ω` as a `Finset`. -/
noncomputable def innerVertexBoundaryFinset {V : Type*} (G : SimpleGraph V) (Ω : Finset V) :
    Finset V :=
  @Finset.filter V (fun x ↦ ∃ y ∉ Ω, G.Adj x y) (Classical.decPred _) Ω

@[simp]
lemma mem_innerVertexBoundaryFinset {V : Type*} {G : SimpleGraph V} {Ω : Finset V} {x : V} :
    x ∈ innerVertexBoundaryFinset G Ω ↔ x ∈ Ω ∧ ∃ y ∉ Ω, G.Adj x y := by
  simp [innerVertexBoundaryFinset]

@[simp, norm_cast]
lemma coe_innerVertexBoundaryFinset {V : Type*} (G : SimpleGraph V) (Ω : Finset V) :
    (innerVertexBoundaryFinset G Ω : Set V) = innerVertexBoundary G Ω := by ext x; simp

/-- The `Set.ncard` of `innerVertexBoundary G Ω` equals `(innerVertexBoundaryFinset G Ω).card`. -/
theorem ncard_innerVertexBoundary {V : Type*} (G : SimpleGraph V) (Ω : Finset V) :
    (innerVertexBoundary G Ω).ncard = (innerVertexBoundaryFinset G Ω).card := by
  rw [← coe_innerVertexBoundaryFinset, Set.ncard_coe_finset]

/-- A graph `G` is amenable if it admits a Følner sequence of nonempty finite vertex sets `Ω R`
whose inner vertex boundary ratio `#(∂Ω R) / #(Ω R)` tends to `0` as `R → ∞`. -/
def IsGraphAmenable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ Ω : ℕ → Finset V, (∀ R, (Ω R).Nonempty) ∧
    Filter.Tendsto (fun R ↦ ((innerVertexBoundaryFinset G (Ω R)).card : ℝ) / ((Ω R).card : ℝ))
      Filter.atTop (nhds 0)

lemma isGraphAmenable_def {V : Type*} (G : SimpleGraph V) :
    IsGraphAmenable G = ∃ Ω : ℕ → Finset V, (∀ R, (Ω R).Nonempty) ∧
      Filter.Tendsto (fun R ↦ ((innerVertexBoundaryFinset G (Ω R)).card : ℝ) / ((Ω R).card : ℝ))
        Filter.atTop (nhds 0) := rfl

/-- Every amenable graph admits nonempty finite subsets of arbitrarily small inner vertex boundary
ratio. -/
theorem IsGraphAmenable.exists_finset_lt {V : Type*} {G : SimpleGraph V} (hG : IsGraphAmenable G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Finset V, Ω.Nonempty ∧
      ((innerVertexBoundaryFinset G Ω).card : ℝ) < ε * (Ω.card : ℝ) := by
  rcases hG with ⟨Ω, hne, htend⟩
  rcases Metric.tendsto_atTop.mp htend ε hε with ⟨N, hN⟩
  refine ⟨Ω N, hne N, ?_⟩
  have hpos : (0 : ℝ) < ((Ω N).card : ℝ) := Nat.cast_pos.mpr (hne N).card_pos
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact (div_lt_iff₀ hpos).mp hdist

/-- Unweighted vertex Dirichlet quadratic form
`(1/2) ∑' x, ∑' y : G.neighborSet x, ‖u x - u y‖²` of `u : V → ℂ` on a simple graph `G`. -/
noncomputable def graphDirichletEnergy {V : Type*} (G : SimpleGraph V) (u : V → ℂ) : ℝ :=
  ∑' x : V, (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2

lemma graphDirichletEnergy_def {V : Type*} (G : SimpleGraph V) (u : V → ℂ) :
    graphDirichletEnergy G u = ∑' x : V, (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2 := rfl

/-- Unweighted signless Laplacian quadratic form
`(1/2) ∑' x, ∑' y : G.neighborSet x, ‖u x + u y‖²` of `u : V → ℂ` on a simple graph `G`. -/
noncomputable def graphSignlessEnergy {V : Type*} (G : SimpleGraph V) (u : V → ℂ) : ℝ :=
  ∑' x : V, (∑' y : G.neighborSet x, ‖u x + u y‖ ^ 2) / 2

lemma graphSignlessEnergy_def {V : Type*} (G : SimpleGraph V) (u : V → ℂ) :
    graphSignlessEnergy G u = ∑' x : V, (∑' y : G.neighborSet x, ‖u x + u y‖ ^ 2) / 2 := rfl

/-- Rewriting `∑' y : G.neighborSet x, f y` as a finite sum over an explicit neighbor `Finset`. -/
theorem tsum_neighborSet_eq_sum {V : Type*} {G : SimpleGraph V} {x : V} {s : Finset V}
    (hs : ∀ y, y ∈ s ↔ G.Adj x y) (f : V → ℝ) :
    (∑' y : G.neighborSet x, f y) = ∑ y ∈ s, f y := by
  have hset : (s : Set V) = G.neighborSet x := by
    ext y; exact (mem_coe.trans (hs y)).trans (G.mem_neighborSet x y).symm
  calc
    (∑' y : G.neighborSet x, f y) = ∑' y : (s : Set V), f y :=
      (Set.equivOfEq hset.symm).tsum_eq (fun y : (s : Set V) ↦ f y)
    _ = ∑ y ∈ s, f y := Finset.tsum_subtype s f

/-- On a locally finite graph, `graphDirichletEnergy` equals the `neighborFinset` series. -/
theorem graphDirichletEnergy_eq_tsum_neighborFinset {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (u : V → ℂ) :
    graphDirichletEnergy G u = ∑' x : V, (∑ y ∈ G.neighborFinset x, ‖u x - u y‖ ^ 2) / 2 := by
  rw [graphDirichletEnergy]
  exact tsum_congr fun x ↦ by
    rw [tsum_neighborSet_eq_sum (fun y ↦ G.mem_neighborFinset x y) (fun y ↦ ‖u x - u y‖ ^ 2)]

/-- On a locally finite graph, `graphSignlessEnergy` equals the `neighborFinset` series. -/
theorem graphSignlessEnergy_eq_tsum_neighborFinset {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (u : V → ℂ) :
    graphSignlessEnergy G u = ∑' x : V, (∑ y ∈ G.neighborFinset x, ‖u x + u y‖ ^ 2) / 2 := by
  rw [graphSignlessEnergy]
  exact tsum_congr fun x ↦ by
    rw [tsum_neighborSet_eq_sum (fun y ↦ G.mem_neighborFinset x y) (fun y ↦ ‖u x + u y‖ ^ 2)]

private lemma lp_two_norm_sq_eq_tsum {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma lp_two_summable_norm_sq {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ ‖u x‖ ^ 2) := by
  simpa using (lp.memℓp u).summable (p := (2 : ℝ≥0∞)) (by norm_num)

private lemma complex_norm_sub_sq_le (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

/-- On any `d`-regular graph, the Dirichlet quadratic form summand is summable for every
`u ∈ ℓ²(V, ℂ)`. -/
theorem IsRegularOfDeg.summable_dirichletEnergy {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : IsRegularOfDeg G d) (u : lp (fun _ : V ↦ ℂ) 2) :
    Summable (fun x : V ↦ (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2) := by
  classical
  let nb : V → Finset V := fun v ↦ (hG v).choose
  have hnb_mem : ∀ v w, w ∈ nb v ↔ G.Adj v w := fun v w ↦ (hG v).choose_spec.1 w
  have hnb_card : ∀ v, (nb v).card = d := fun v ↦ (hG v).choose_spec.2
  have hrew : (fun x : V ↦ (∑' y : G.neighborSet x, ‖u x - u y‖ ^ 2) / 2) =
      fun x : V ↦ (∑ y ∈ nb x, ‖u x - u y‖ ^ 2) / 2 := by
    funext x
    exact congrArg (· / 2) (tsum_neighborSet_eq_sum (hnb_mem x) fun y ↦ ‖u x - u y‖ ^ 2)
  rw [hrew]
  refine summable_of_sum_le
    (fun x ↦ div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two)
    (c := 2 * (d : ℝ) * ‖u‖ ^ 2) fun s ↦ ?_
  let t : Finset V := s.biUnion nb
  have h1 : ∑ x ∈ s, ∑ _y ∈ nb x, ‖u x‖ ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := by
    calc
      ∑ x ∈ s, ∑ _y ∈ nb x, ‖u x‖ ^ 2
          = (d : ℝ) * ∑ x ∈ s, ‖u x‖ ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_
            rw [sum_const, hnb_card x, nsmul_eq_mul]
      _ ≤ (d : ℝ) * ‖u‖ ^ 2 := by
            gcongr; rw [lp_two_norm_sq_eq_tsum]
            exact (lp_two_summable_norm_sq u).sum_le_tsum s fun _ _ ↦ sq_nonneg _
  have h2 : ∑ x ∈ s, ∑ y ∈ nb x, ‖u y‖ ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := by
    calc
      ∑ x ∈ s, ∑ y ∈ nb x, ‖u y‖ ^ 2
          = ∑ x ∈ s, ∑ y ∈ t, if y ∈ nb x then ‖u y‖ ^ 2 else 0 := by
            refine sum_congr rfl fun x hx ↦ ?_
            rw [← sum_filter]; congr 1; ext y
            simp only [mem_filter, t, mem_biUnion]
            exact ⟨fun hy ↦ ⟨⟨x, hx, hy⟩, hy⟩, fun hy ↦ hy.2⟩
      _ = ∑ y ∈ t, ∑ x ∈ s, if y ∈ nb x then ‖u y‖ ^ 2 else 0 := sum_comm
      _ ≤ ∑ y ∈ t, (d : ℝ) * ‖u y‖ ^ 2 := by
            refine sum_le_sum fun y _ ↦ ?_
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; gcongr
            rw [← hnb_card y]; refine card_le_card fun x hx ↦ ?_
            exact (hnb_mem y x).mpr ((hnb_mem x y).mp (mem_filter.mp hx).2).symm
      _ = (d : ℝ) * ∑ y ∈ t, ‖u y‖ ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ‖u‖ ^ 2 := by
            gcongr; rw [lp_two_norm_sq_eq_tsum]
            exact (lp_two_summable_norm_sq u).sum_le_tsum t fun _ _ ↦ sq_nonneg _
  calc
    ∑ x ∈ s, (∑ y ∈ nb x, ‖u x - u y‖ ^ 2) / 2
        ≤ ∑ x ∈ s, (∑ y ∈ nb x, (2 * ‖u x‖ ^ 2 + 2 * ‖u y‖ ^ 2)) / 2 := by
          gcongr with x _ y _; exact complex_norm_sub_sq_le (u x) (u y)
    _ = ∑ x ∈ s, ∑ y ∈ nb x, ‖u x‖ ^ 2 + ∑ x ∈ s, ∑ y ∈ nb x, ‖u y‖ ^ 2 := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    _ ≤ 2 * (d : ℝ) * ‖u‖ ^ 2 := by linarith

/-! ### Private reusable helpers for bipartiteness, amenability, and regularity -/

/-- Any graph containing a triangle is not bipartite. -/
theorem not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsBipartite := by
  rintro ⟨C⟩
  have h1 : C u ≠ C v := C.valid huv
  have h2 : C v ≠ C w := C.valid hvw
  have h3 : C w ≠ C u := C.valid hwu
  omega

private def latticeBox (r : ℕ) (R : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma mem_latticeBox {r : ℕ} {R : ℕ} {p : Fin r → ℤ} :
    p ∈ latticeBox r R ↔ ∀ i : Fin r, -(R : ℤ) ≤ p i ∧ p i ≤ (R : ℤ) := by
  simp [latticeBox]

private lemma card_latticeBox (r : ℕ) (R : ℕ) :
    (latticeBox r R).card = (2 * R + 1) ^ r := by
  have h : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  simp [latticeBox, h]

private lemma latticeBox_subset_succ (r : ℕ) (R : ℕ) :
    latticeBox r R ⊆ latticeBox r (R + 1) := by
  intro p hp; rw [mem_latticeBox] at hp ⊢; intro i; specialize hp i; omega

/-- Any graph embedded with coordinate steps bounded by `1` in `(Fin r → ℤ) × F` (for finite
nonempty `F`) is amenable via growing lattice boxes. -/
theorem isGraphAmenable_of_bounded_lattice {V : Type*} {F : Type*} {r : ℕ}
    [Finite F] [Nonempty F] {G : SimpleGraph V} (e : V ≃ (Fin r → ℤ) × F)
    (hadj : ∀ u v : V, G.Adj u v → ∀ i : Fin r, |(e v).1 i - (e u).1 i| ≤ 1) :
    IsGraphAmenable G := by
  classical
  let _ := Fintype.ofFinite F
  let Ω : ℕ → Finset V := fun R ↦
    ((latticeBox r (R + 1)) ×ˢ (univ : Finset F)).map e.symm.toEmbedding
  refine ⟨Ω, ?_, ?_⟩
  · intro R
    obtain ⟨f₀⟩ := ‹Nonempty F›
    refine ⟨e.symm (0, f₀), ?_⟩
    rw [mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
    simp only [mem_product, mem_univ, and_true, mem_latticeBox, Pi.zero_apply]
    intro _; omega
  · have hF_pos : 0 < Fintype.card F := Fintype.card_pos
    have hcard_Ω : ∀ R, (Ω R).card = (2 * R + 3) ^ r * Fintype.card F := by
      intro R; rw [card_map, card_product, card_univ, card_latticeBox]; ring_nf
    have hbdry_le : ∀ R, (innerVertexBoundaryFinset G (Ω R)).card ≤
        ((2 * R + 3) ^ r - (2 * R + 1) ^ r) * Fintype.card F := by
      intro R
      classical
      let shell : Finset V :=
        (((latticeBox r (R + 1)) \ (latticeBox r R)) ×ˢ (univ : Finset F)).map e.symm.toEmbedding
      have hsub : innerVertexBoundaryFinset G (Ω R) ⊆ shell := by
        intro x hx
        rcases mem_innerVertexBoundaryFinset.mp hx with ⟨hxΩ, y, hyΩ, hxy⟩
        simp only [shell, Ω, mem_map_equiv, Equiv.symm_symm, mem_product, mem_sdiff,
          mem_univ, and_true] at hxΩ hyΩ ⊢
        refine ⟨hxΩ, fun hx_in ↦ hyΩ ?_⟩
        rw [mem_latticeBox] at hx_in ⊢
        intro i
        have hstep := abs_le.mp (hadj x y hxy i)
        have hxi := hx_in i
        omega
      calc
        (innerVertexBoundaryFinset G (Ω R)).card ≤ shell.card := card_le_card hsub
        _ = ((latticeBox r (R + 1)).card - (latticeBox r R).card) * Fintype.card F := by
          rw [card_map, card_product, card_univ, card_sdiff_of_subset (latticeBox_subset_succ r R)]
        _ = ((2 * R + 3) ^ r - (2 * R + 1) ^ r) * Fintype.card F := by
          rw [card_latticeBox, card_latticeBox]; ring_nf
    let g : ℕ → ℝ := fun R ↦ 1 - (1 - 2 / (2 * (R : ℝ) + 3)) ^ r
    have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun R : ℕ ↦ 2 * (R : ℝ) + 3) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
      have hdiv : Filter.Tendsto (fun R : ℕ ↦ (2 : ℝ) / (2 * (R : ℝ) + 3)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlin
      have hone : Filter.Tendsto (fun R : ℕ ↦ (1 : ℝ) - 2 / (2 * (R : ℝ) + 3))
          Filter.atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have hpow : Filter.Tendsto (fun R : ℕ ↦ ((1 : ℝ) - 2 / (2 * (R : ℝ) + 3)) ^ r)
          Filter.atTop (nhds 1) := by simpa using hone.pow r
      simpa [g] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tend
      (fun _ ↦ by positivity) (fun R ↦ ?_)
    have hle_nat : (2 * R + 1) ^ r ≤ (2 * R + 3) ^ r := Nat.pow_le_pow_left (by omega) r
    have h2R3_pos : (0 : ℝ) < 2 * (R : ℝ) + 3 := by positivity
    calc
      ((innerVertexBoundaryFinset G (Ω R)).card : ℝ) / ((Ω R).card : ℝ)
          ≤ ((((2 * R + 3) ^ r - (2 * R + 1) ^ r) * Fintype.card F : ℕ) : ℝ) /
              (((2 * R + 3) ^ r * Fintype.card F : ℕ) : ℝ) := by
            rw [hcard_Ω R]; gcongr; exact hbdry_le R
      _ = ((2 * (R : ℝ) + 3) ^ r - (2 * (R : ℝ) + 1) ^ r) * (Fintype.card F : ℝ) /
            ((2 * (R : ℝ) + 3) ^ r * (Fintype.card F : ℝ)) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_nat]; push_cast; rfl
      _ = ((2 * (R : ℝ) + 3) ^ r - (2 * (R : ℝ) + 1) ^ r) / (2 * (R : ℝ) + 3) ^ r :=
            mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hF_pos.ne')
      _ = 1 - ((2 * (R : ℝ) + 1) / (2 * (R : ℝ) + 3)) ^ r := by
            rw [sub_div, div_self (by positivity), div_pow]
      _ = g R := by
            have hfrac : (2 * (R : ℝ) + 1) / (2 * (R : ℝ) + 3) =
                1 - 2 / (2 * (R : ℝ) + 3) := by field_simp [h2R3_pos.ne']; ring
            rw [hfrac]

private lemma hypercubic_sum_abs_eq_one_iff {r : ℕ} (d : Fin r → ℤ) :
    ∑ j : Fin r, |d j| = 1 ↔ ∃ i : Fin r, d = Pi.single i 1 ∨ d = Pi.single i (-1) := by
  constructor
  · intro hsum
    have hex : ∃ i : Fin r, d i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Fin r, |d j| = 0 := sum_eq_zero fun j _ ↦ by simp [hall j]
      omega
    rcases hex with ⟨i, hi⟩
    have hsplit := add_sum_erase univ (fun j ↦ |d j|) (mem_univ i)
    have hge1 : 1 ≤ |d i| := by
      have hnn := abs_nonneg (d i)
      have hne : |d i| ≠ 0 := abs_ne_zero.mpr hi
      omega
    have hrest_nn : 0 ≤ ∑ j ∈ univ.erase i, |d j| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hrest : ∑ j ∈ univ.erase i, |d j| = 0 := by omega
    have hzero : ∀ j : Fin r, j ≠ i → d j = 0 := by
      intro j hji
      have hle : |d j| ≤ 0 :=
        (single_le_sum (fun _ _ ↦ abs_nonneg _) (mem_erase.mpr ⟨hji, mem_univ j⟩)).trans hrest.le
      have hnn := abs_nonneg (d j)
      exact abs_eq_zero.mp (by omega)
    have hdi : |d i| = 1 := by omega
    rcases eq_or_eq_neg_of_abs_eq hdi with hd1 | hd1
    · refine ⟨i, Or.inl ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact hd1
      · rw [Pi.single_eq_of_ne hj]; exact hzero j hj
    · refine ⟨i, Or.inr ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact hd1
      · rw [Pi.single_eq_of_ne hj]; exact hzero j hj
  · rintro ⟨i, rfl | rfl⟩
    · rw [sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
    · rw [sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

/-- Any graph on `Fin r → ℤ` whose edges are `ℓ¹`-unit steps is `(2 * r)`-regular. -/
theorem isRegularOfDeg_hypercubic (r : ℕ) (G : SimpleGraph (Fin r → ℤ))
    (hadj : ∀ x y, G.Adj x y ↔ ∑ j : Fin r, |y j - x j| = 1) :
    IsRegularOfDeg G (2 * r) := by
  intro x
  let step : Fin r × Bool → (Fin r → ℤ) := fun p ↦ x + Pi.single p.1 (if p.2 then 1 else -1)
  have hinj : Function.Injective step := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hd : Pi.single i₁ (if b₁ then (1 : ℤ) else -1) =
        Pi.single i₂ (if b₂ then (1 : ℤ) else -1) := add_left_cancel (a := x) h
    by_cases hij : i₁ = i₂
    · subst hij
      have hv := congrFun hd i₁; rw [Pi.single_eq_same, Pi.single_eq_same] at hv
      cases b₁ <;> cases b₂ <;> simp_all
    · exfalso
      have hv := congrFun hd i₁; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hv
      cases b₁ <;> omega
  refine ⟨(univ : Finset (Fin r × Bool)).map ⟨step, hinj⟩, ?_, ?_⟩
  · intro y
    rw [hadj, show (fun j ↦ |y j - x j|) = fun j ↦ |(y - x) j| from rfl,
      hypercubic_sum_abs_eq_one_iff]
    simp only [mem_map, mem_univ, true_and, Prod.exists, Bool.exists_bool, step]
    constructor
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inr (by ext j; have hj := congrFun h j; simp at hj ⊢; omega)⟩
      · exact ⟨i, Or.inl (by ext j; have hj := congrFun h j; simp at hj ⊢; omega)⟩
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inr (by ext j; have hj := congrFun h j; simp at hj ⊢; omega)⟩
      · exact ⟨i, Or.inl (by ext j; have hj := congrFun h j; simp at hj ⊢; omega)⟩
  · rw [card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma sum_emod_two_eq {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have ha2 := h a (mem_insert_self a s)
    have hs2 := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    omega

/-- Coordinate-sum parity color in `Fin 2` on the `r`-dimensional integer lattice `Fin r → ℤ`. -/
def hypercubicParityColor {r : ℕ} (x : Fin r → ℤ) : Fin 2 :=
  ⟨((∑ i : Fin r, x i) % 2).toNat, by
    have h1 : 0 ≤ (∑ i : Fin r, x i) % 2 := Int.emod_nonneg _ (by omega)
    have h2 : (∑ i : Fin r, x i) % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

@[simp]
lemma hypercubicParityColor_val {r : ℕ} (x : Fin r → ℤ) :
    (hypercubicParityColor x).val = ((∑ i : Fin r, x i) % 2).toNat := rfl

lemma hypercubicParityColor_ne_of_sum_abs_eq_one {r : ℕ} {x y : Fin r → ℤ}
    (h : ∑ i : Fin r, |y i - x i| = 1) :
    hypercubicParityColor x ≠ hypercubicParityColor y := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [hypercubicParityColor] at hval
  have hmod : (∑ i : Fin r, (y i - x i)) % 2 = (∑ i : Fin r, |y i - x i|) % 2 := by
    refine sum_emod_two_eq univ _ _ fun i _ ↦ ?_
    rcases le_or_gt 0 (y i - x i) with hi | hi
    · rw [abs_of_nonneg hi]
    · rw [abs_of_neg hi]; omega
  rw [h, sum_sub_distrib] at hmod
  omega

/-- Regularity criterion for bipartite graphs on `A × Bool` with finite translation set `T`. -/
theorem isRegularOfDeg_bipartiteSublattice {A : Type*} [AddCommGroup A]
    (G : SimpleGraph (A × Bool)) {d : ℕ} (T : Finset A) (hcard : T.card = d)
    (hadj_ft : ∀ x y : A, G.Adj (x, false) (y, true) ↔ y - x ∈ T)
    (hno_same : ∀ x y : A, ∀ b : Bool, ¬ G.Adj (x, b) (y, b)) :
    IsRegularOfDeg G d := by
  rintro ⟨x, b⟩
  cases b
  · refine ⟨T.map ⟨fun t ↦ (x + t, true), fun _ _ h ↦ add_left_cancel (congrArg Prod.fst h)⟩,
      ?_, by rw [card_map, hcard]⟩
    rintro ⟨y, c⟩
    cases c
    · rw [mem_map]
      exact ⟨fun ⟨t, _, hxt⟩ ↦ Bool.noConfusion (congrArg Prod.snd hxt),
        fun h ↦ (hno_same x y false h).elim⟩
    · rw [hadj_ft, mem_map]
      constructor
      · rintro ⟨t, ht, hxt⟩
        have hy : x + t = y := congrArg Prod.fst hxt
        rw [← hy, add_sub_cancel_left]; exact ht
      · intro hy
        exact ⟨y - x, hy, Prod.ext (add_sub_cancel x y) rfl⟩
  · refine ⟨T.map ⟨fun t ↦ (x - t, false), fun t₁ t₂ h ↦ by
        have h1 : x + -t₁ = x + -t₂ := by simpa [sub_eq_add_neg] using congrArg Prod.fst h
        exact neg_inj.mp (add_left_cancel h1)⟩, ?_, by rw [card_map, hcard]⟩
    rintro ⟨y, c⟩
    cases c
    · rw [G.adj_comm, hadj_ft, mem_map]
      constructor
      · rintro ⟨t, ht, hxt⟩
        have hy : x - t = y := congrArg Prod.fst hxt
        rw [← hy, sub_sub_cancel]; exact ht
      · intro hy
        exact ⟨x - y, hy, Prod.ext (sub_sub_cancel x y) rfl⟩
    · rw [mem_map]
      exact ⟨fun ⟨t, _, hxt⟩ ↦ Bool.noConfusion (congrArg Prod.snd hxt),
        fun h ↦ (hno_same x y true h).elim⟩


end Papers.arxiv_2510_15546
