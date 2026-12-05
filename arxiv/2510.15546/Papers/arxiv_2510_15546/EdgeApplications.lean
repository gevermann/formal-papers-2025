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

public import Papers.arxiv_2510_15546.EdgeLineBounds
public import Papers.arxiv_2510_15546.EllipticSimilarity

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FinCases

/-!
# Edge-Laplacian Applications: Anderson–Morley Refinement and Weighted Extension

Formalizes `rem:anderson-morley`, `tab:lattices-combined` common-neighbor counts, and
`prop:weighted-extension` / `eq:nat-bound` (Section 7.2 of Ennaceur and Jadlaoui,
`arXiv:2510.15546`) under standard Lean axioms. Re-exports `EdgeLineBounds`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:
* `card_neighborFinset_union_eq`, `card_neighborFinset_union_le_lineGraph_degree_add_two`,
  `card_neighborFinset_union_lt_of_triangle`, `laplacian_eigenvalue_le_sup_edge_neighbor_union`,
  `opNorm_normHodgeBoundedOp_zero_le_of_forall_union`,
  `opNorm_normHodgeBoundedOp_one_le_edge_neighbor_union`,
  `card_inter_neighborFinset_eq_zero_of_isBipartite`,
  `card_inter_neighborSet_{triangular,fcc,kagome}LatticeGraph` (`rem:anderson-morley`).
* `bddAbove_normalizedDegree_of_lineGraph_degree_le`, `weightOnUnoriented_zero_bounds_of_m₀`,
  `weightOnUnoriented_one_bounds_of_m₁`, `prop_weighted_extension_one_sided`,
  `prop_weighted_extension` (`prop:weighted-extension`, `eq:nat-bound`).

## Source correspondence & errata

Corresponds to `0712_v26.tex` (`rem:anderson-morley` lines
1560–1571; `prop:weighted-extension` & `eq:nat-bound` lines 1598–1646). Source discrepancies: None.
-/

public section

noncomputable section

open Finset SimpleGraph
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2510_15546

/-! ### 3. Rojo–Soto–Rojo / Das refinement of Anderson–Morley (`rem:anderson-morley`) -/

section AndersonMorley

/-- Exact inclusion-exclusion count for the union of neighbor sets across an edge
(`rem:anderson-morley`). -/
theorem card_neighborFinset_union_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (u v : V) :
    (G.neighborFinset u ∪ G.neighborFinset v).card =
      G.degree u + G.degree v - (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have h := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree u, G.card_neighborFinset_eq_degree v] at h
  omega

/-- The neighbor-union bound never exceeds `deg_{L(G)}({u, v}) + 2`. -/
theorem card_neighborFinset_union_le_lineGraph_degree_add_two {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [G.lineGraph.LocallyFinite] [DecidableEq V] {u v : V}
    (he : s(u, v) ∈ G.edgeSet) :
    (G.neighborFinset u ∪ G.neighborFinset v).card ≤ (G.lineGraph).degree ⟨s(u, v), he⟩ + 2 := by
  have huv := G.mem_edgeSet.mp he
  have h1u := one_le_degree_of_adj huv
  have h1v := one_le_degree_of_adj huv.symm
  rw [card_neighborFinset_union_eq, lineGraph_degree_mk G he]
  omega

/-- Strict improvement whenever `{u, v}` lies in a triangle. -/
theorem card_neighborFinset_union_lt_of_triangle {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [G.lineGraph.LocallyFinite] [DecidableEq V] {u v : V}
    (he : s(u, v) ∈ G.edgeSet) (htri : ∃ w, G.Adj u w ∧ G.Adj v w) :
    (G.neighborFinset u ∪ G.neighborFinset v).card < (G.lineGraph).degree ⟨s(u, v), he⟩ + 2 := by
  obtain ⟨w, hwu, hwv⟩ := htri
  have hw_pos : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u w).mpr hwu, (G.mem_neighborFinset v w).mpr hwv⟩⟩
  have huv := G.mem_edgeSet.mp he
  have h1u := one_le_degree_of_adj huv
  have h1v := one_le_degree_of_adj huv.symm
  rw [card_neighborFinset_union_eq, lineGraph_degree_mk G he]
  omega

/-- **Rojo–Soto–Rojo / Das eigenvalue bound (`rem:anderson-morley`)**, real case: every eigenvalue
`μ` of `Δ₀` on a finite graph satisfies `μ ≤ B` whenever `|N(u) ∪ N(v)| ≤ B` on every edge. -/
theorem laplacian_eigenvalue_le_of_forall_union {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {B : ℕ}
    (hB : ∀ u v, G.Adj u v → (G.neighborFinset u ∪ G.neighborFinset v).card ≤ B)
    {f : V → ℝ} (hf_ne : f ≠ 0) {μ : ℝ}
    (hf : ∀ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) = μ * f x) :
    μ ≤ (B : ℝ) := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hμ : μ ≤ 0
  · linarith [Nat.cast_nonneg (α := ℝ) B]
  · have hμ_pos : 0 < μ := lt_of_not_ge hμ
    let P : Finset (V × V) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
    have hP : P.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have hzero : ∀ x y, ¬ G.Adj x y := fun x y hadj ↦ by
        have hm : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        rw [hE] at hm; exact Finset.notMem_empty _ hm
      exact hf_ne <| funext fun x ↦ by
        have hx := hf x
        have hem : G.neighborFinset x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
          hzero x y ((G.mem_neighborFinset x y).mp hy)
        rw [hem, Finset.sum_empty] at hx
        exact (mul_eq_zero.mp hx.symm).resolve_left hμ_pos.ne'
    obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := Finset.exists_max_image P (fun p ↦ f p.1 - f p.2) hP
    have huv : G.Adj u v := (Finset.mem_filter.mp huv_mem).2
    have hdiff_pos : 0 < f u - f v := by
      by_contra hle
      have hle' : f u - f v ≤ 0 := le_of_not_gt hle
      have hconst : ∀ x y, G.Adj x y → f x - f y = 0 := fun x y hxy ↦ by
        have h1 := huv_max (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
        have h2 := huv_max (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩)
        linarith
      exact hf_ne <| funext fun x ↦ by
        have hx := hf x
        have hs0 : ∑ y ∈ G.neighborFinset x, (f x - f y) = 0 :=
          Finset.sum_eq_zero fun y hy ↦ hconst x y ((G.mem_neighborFinset x y).mp hy)
        rw [hs0] at hx
        exact (mul_eq_zero.mp hx.symm).resolve_left hμ_pos.ne'
    set s₁ := G.neighborFinset u
    set s₂ := G.neighborFinset v
    have hsum1 : ∑ x ∈ s₁, (f u - f x) =
        ∑ x ∈ s₁ \ s₂, (f u - f x) + ∑ w ∈ s₁ ∩ s₂, (f u - f w) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s₁) (s₂ := s₂)),
        Finset.sdiff_inter_self_left]
    have hsum2 : -(∑ y ∈ s₂, (f v - f y)) =
        ∑ y ∈ s₂ \ s₁, (f y - f v) + ∑ w ∈ s₁ ∩ s₂, (f w - f v) := by
      rw [← Finset.sum_neg_distrib,
        ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s₁) (s₂ := s₂)),
        Finset.sdiff_inter_self_right]
      simp [neg_sub]
    have hle1 : ∑ x ∈ s₁ \ s₂, (f u - f x) ≤ ((s₁ \ s₂).card : ℝ) * (f u - f v) :=
      (Finset.sum_le_sum fun x hx ↦ huv_max (u, x) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1⟩)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hle2 : ∑ y ∈ s₂ \ s₁, (f y - f v) ≤ ((s₂ \ s₁).card : ℝ) * (f u - f v) :=
      (Finset.sum_le_sum fun y hy ↦ huv_max (y, v) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          ((G.mem_neighborFinset v y).mp (Finset.mem_sdiff.mp hy).1).symm⟩)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have heq_inter : ∑ w ∈ s₁ ∩ s₂, (f u - f w) + ∑ w ∈ s₁ ∩ s₂, (f w - f v) =
        ((s₁ ∩ s₂).card : ℝ) * (f u - f v) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun w _ ↦
        (by ring : (f u - f w) + (f w - f v) = f u - f v), Finset.sum_const, nsmul_eq_mul]
    have hcard_union : (s₁ \ s₂).card + (s₂ \ s₁).card + (s₁ ∩ s₂).card = (s₁ ∪ s₂).card := by
      have h1 := Finset.card_sdiff_add_card_inter s₂ s₁
      have h2 := Finset.card_union_add_card_inter s₁ s₂
      have h3 := Finset.card_sdiff_add_card_inter s₁ s₂
      rw [Finset.inter_comm] at h1; omega
    have hprod : μ * (f u - f v) ≤ ((s₁ ∪ s₂).card : ℝ) * (f u - f v) := by
      calc μ * (f u - f v)
          = (∑ x ∈ s₁, (f u - f x)) + -(∑ y ∈ s₂, (f v - f y)) := by rw [hf u, hf v]; ring
        _ = (∑ x ∈ s₁ \ s₂, (f u - f x)) + (∑ y ∈ s₂ \ s₁, (f y - f v)) +
              (∑ w ∈ s₁ ∩ s₂, (f u - f w) + ∑ w ∈ s₁ ∩ s₂, (f w - f v)) := by
            rw [hsum1, hsum2]; ring
        _ ≤ ((s₁ \ s₂).card : ℝ) * (f u - f v) + ((s₂ \ s₁).card : ℝ) * (f u - f v) +
              ((s₁ ∩ s₂).card : ℝ) * (f u - f v) := add_le_add (add_le_add hle1 hle2) heq_inter.le
        _ = ((s₁ ∪ s₂).card : ℝ) * (f u - f v) := by
            have hcast : ((s₁ \ s₂).card : ℝ) + (s₂ \ s₁).card + (s₁ ∩ s₂).card =
                (s₁ ∪ s₂).card := by exact_mod_cast hcard_union
            rw [← add_mul, ← add_mul, hcast]
    exact (le_of_mul_le_mul_right hprod hdiff_pos).trans (by exact_mod_cast hB u v huv)

/-- Complex-eigenvector version of `laplacian_eigenvalue_le_of_forall_union`. -/
theorem laplacian_complex_eigenvalue_le_of_forall_union {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {B : ℕ}
    (hB : ∀ u v, G.Adj u v → (G.neighborFinset u ∪ G.neighborFinset v).card ≤ B)
    {f : V → ℂ} (hf_ne : f ≠ 0) {μ : ℝ}
    (hf : ∀ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) = (μ : ℂ) * f x) :
    μ ≤ (B : ℝ) := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (funext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have hre : ∀ x : V, ∑ y ∈ G.neighborFinset x, ((f x).re - (f y).re) = μ * (f x).re := fun x ↦ by
    simpa [Complex.sub_re] using congr_arg Complex.re (hf x)
  have him : ∀ x : V, ∑ y ∈ G.neighborFinset x, ((f x).im - (f y).im) = μ * (f x).im := fun x ↦ by
    simpa [Complex.sub_im] using congr_arg Complex.im (hf x)
  by_cases hr : (f x₀).re ≠ 0
  · exact laplacian_eigenvalue_le_of_forall_union G hB (fun h ↦ hr (congr_fun h x₀)) hre
  · have hi : (f x₀).im ≠ 0 := fun him0 ↦ hx₀ (Complex.ext (not_ne_iff.mp hr) him0)
    exact laplacian_eigenvalue_le_of_forall_union G hB (fun h ↦ hi (congr_fun h x₀)) him

/-- **Rojo–Soto–Rojo / Das bound (`rem:anderson-morley`)** in `G.edgeFinset.sup` form. -/
theorem laplacian_eigenvalue_le_sup_edge_neighbor_union {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] {f : V → ℝ} (hf_ne : f ≠ 0)
    {μ : ℝ} (hf : ∀ x : V, ∑ y ∈ G.neighborFinset x, (f x - f y) = μ * f x) :
    μ ≤ ((G.edgeFinset.sup (fun e : Sym2 V ↦
      (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card) : ℕ) : ℝ) := by
  refine laplacian_eigenvalue_le_of_forall_union G (fun u v huv ↦ ?_) hf_ne hf
  have hsub : G.neighborFinset u ∪ G.neighborFinset v =
      (s(u, v) : Sym2 V).toFinset.biUnion fun w ↦ G.neighborFinset w := by
    ext w; simp [Finset.mem_biUnion, Sym2.mem_toFinset]
  rw [hsub]
  exact Finset.le_sup (f := fun e : Sym2 V ↦ (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card)
    (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))

private def lpEquivFun (V : Type*) [Fintype V] : lp (fun _ : V ↦ ℂ) 2 ≃ₗ[ℂ] (V → ℂ) where
  toFun f v := f v
  invFun g := ⟨g, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (hasSum_fintype _).summable⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def localUnitZeroCochainEquivLp {V : Type*} (G : SimpleGraph V) :
    skewL2Subspace (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph 0 ≃ₗᵢ[ℂ]
      lp (fun _ : V ↦ ℂ) 2 :=
  (skewL2SubspaceZeroTransport
    (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph G).trans (zeroCochainEquivLp G)

private lemma localUnitZeroCochainEquivLp_apply {V : Type*} (G : SimpleGraph V)
    (y : skewL2Subspace (WeightedFlagComplex.unit G 1 le_rfl).graph.toSimpleGraph 0) (v : V) :
    localUnitZeroCochainEquivLp G y v =
      y.1 ⟨fun _ ↦ v, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩ := by
  rw [localUnitZeroCochainEquivLp, LinearIsometryEquiv.trans_apply, zeroCochainEquivLp_apply]
  exact skewL2SubspaceZeroTransport_apply _ G y _

private lemma localUnitZeroCochainEquivLp_normHodgeBoundedOp_zero_apply {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite]
    (hlf : (WeightedFlagComplex.unit G 1 le_rfl).graph.IsLocallyFinite)
    (hbd : BddAbove (Set.range (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree))
    (f : lp (fun _ : V ↦ ℂ) 2) (u : V) :
    ((localUnitZeroCochainEquivLp G).conjStarAlgEquiv
      (normHodgeBoundedOp (WeightedFlagComplex.unit G 1 le_rfl) 0 (Nat.zero_le 1)
        hlf.hasFiniteUpDegrees (hasBoundedRawDownDeg_zero _)
        ((hasBoundedRawUpDeg_zero_iff _).mpr hbd)) f) u =
      ∑ w ∈ G.neighborFinset u, (f u - f w) := by
  let S := WeightedFlagComplex.unit G 1 le_rfl
  let U₀ := localUnitZeroCochainEquivLp G
  let w0 : skewL2Subspace S.graph.toSimpleGraph 0 := U₀.symm f
  have hfin_cl : Finite (OrderedClique S.graph.toSimpleGraph 0) :=
    Finite.of_injective (fun x : OrderedClique S.graph.toSimpleGraph 0 ↦ x.1 0)
      fun x y h ↦ OrderedClique.ext fun i ↦ by rw [Fin.eq_zero i]; exact h
  have hw0_mem : w0 ∈ compactUnweightedSkewCore S 0 (Nat.zero_le 1) := by
    rw [mem_compactUnweightedSkewCore_iff]; exact Set.toFinite _
  let w : compactUnweightedSkewCore S 0 (Nat.zero_le 1) := ⟨w0, hw0_mem⟩
  let x_u : OrderedClique S.graph.toSimpleGraph 0 :=
    ⟨fun _ ↦ u, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩
  have hunit_eval : ∀ (y : skewL2Subspace S.graph.toSimpleGraph 0)
      (q : OrderedClique S.graph.toSimpleGraph 0),
      unweightedToCochain y q = U₀ y (q.1 0) := fun y q ↦ by
    rw [unweightedToCochain_def, localUnitZeroCochainEquivLp_apply]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
      mul_one]
    exact congr_arg y.1 (OrderedClique.ext fun i ↦ by rw [Fin.eq_zero i])
  have hT := congr_fun (unweightedToCochain_normHodgeBoundedOp S 0 (Nat.zero_le 1)
    hlf.hasFiniteUpDegrees (hasBoundedRawDownDeg_zero S)
    ((hasBoundedRawUpDeg_zero_iff S).mpr hbd) w) x_u
  change U₀ (normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees
      (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd) w.1) u = _
  rw [← hunit_eval _ x_u, hT, normalizedSkewHodgeFun_def, normalizedSkewDownFun_zero, zero_add,
    normalizedSkewUpFun_def]
  have hwt0 : ∀ y : OrderedClique S.graph.toSimpleGraph 0, S.weightOnClique y = 1 := fun y ↦
    WeightedFlagComplex.unit_weightOnClique le_rfl (by omega) y
  have hwt1 : ∀ y : OrderedClique S.graph.toSimpleGraph 1, S.weightOnClique y = 1 := fun y ↦
    WeightedFlagComplex.unit_weightOnClique le_rfl le_rfl y
  have hdiv : (fun y ↦ unweightedToCochain w.1 y / (Real.sqrt (S.weightOnClique y) : ℂ)) =
      unweightedToCochain w.1 := funext fun y ↦ by rw [hwt0 y, Real.sqrt_one, Complex.ofReal_one,
        div_one]
  rw [hwt0 x_u, Real.sqrt_one, Complex.ofReal_one, one_mul, hdiv, upBlockFun_eq S zero_lt_one,
    hwt0 x_u, Complex.ofReal_one, inv_one, one_mul]
  have hcn_eq : commonNeighbors S.graph.toSimpleGraph x_u = G.neighborSet u := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, x_u]
    refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
    · have h0 := h 0; change (WeightedGraph.unit G).toSimpleGraph.Adj u z at h0
      rwa [WeightedGraph.unit_toSimpleGraph] at h0
    · rw [Fin.eq_zero j]; change (WeightedGraph.unit G).toSimpleGraph.Adj u z
      rwa [WeightedGraph.unit_toSimpleGraph]
  let e : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x_u } ≃ G.neighborFinset u :=
    { toFun := fun z ↦ ⟨z.1, (G.mem_neighborFinset u z.1).mpr
        ((G.mem_neighborSet u z.1).mp ((Set.ext_iff.mp hcn_eq z.1).mp z.2))⟩
      invFun := fun z ↦ ⟨z.1, (Set.ext_iff.mp hcn_eq z.1).mpr
        ((G.mem_neighborSet u z.1).mpr ((G.mem_neighborFinset u z.1).mp z.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let fv : V → ℂ := fun v ↦ f v
  have hterm : ∀ z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x_u },
      (S.weightOnClique (x_u.insertAt 0 z.1 z.2) : ℂ) *
        (unweightedToCochain w.1 x_u +
          ∑ i : Fin 1, ((-1 : ℂ) ^ ((i : ℕ) + 1)) *
            unweightedToCochain w.1 ((x_u.insertAt 0 z.1 z.2).face i.succ)) =
      fv u - fv z.1 := fun z ↦ by
    rw [hwt1 _, Complex.ofReal_one, one_mul, Fin.sum_univ_one]
    have hx_val : unweightedToCochain w.1 x_u = fv u := by
      rw [hunit_eval w.1 x_u]
      change U₀ (U₀.symm f) u = fv u
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hz_val : unweightedToCochain w.1 ((x_u.insertAt 0 z.1 z.2).face (0 : Fin 1).succ) =
        fv z.1 := by
      rw [hunit_eval]
      have h0 : (((x_u.insertAt 0 z.1 z.2).face (0 : Fin 1).succ).1 0) = z.1 := by
        rw [OrderedClique.face_apply]; rfl
      rw [h0]; change U₀ (U₀.symm f) z.1 = fv z.1; rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hx_val, hz_val]; simp; ring
  let g : G.neighborFinset u → ℂ := fun w ↦ fv u - fv w.1
  calc (∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x_u },
        (S.weightOnClique (x_u.insertAt 0 z.1 z.2) : ℂ) *
          (unweightedToCochain w.1 x_u +
            ∑ i : Fin 1, ((-1 : ℂ) ^ ((i : ℕ) + 1)) *
              unweightedToCochain w.1 ((x_u.insertAt 0 z.1 z.2).face i.succ)))
      = ∑' z, g (e z) := tsum_congr hterm
    _ = ∑' w : G.neighborFinset u, g w := Equiv.tsum_eq e g
    _ = ∑ w : G.neighborFinset u, g w := tsum_fintype g
    _ = ∑ w ∈ G.neighborFinset u, (fv u - fv w) :=
        Finset.sum_coe_sort (G.neighborFinset u) (fun w ↦ fv u - fv w)

/-- Finite-graph operator-norm bound via Rojo–Soto–Rojo / Das (`rem:anderson-morley`):
`‖\widetilde{Δ}_0‖ ≤ B` whenever `|N(u) ∪ N(v)| ≤ B` on all adjacent edges. -/
theorem opNorm_normHodgeBoundedOp_zero_le_of_forall_union {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {B : ℕ}
    (hB : ∀ u v, G.Adj u v → (G.neighborFinset u ∪ G.neighborFinset v).card ≤ B) :
    let S := WeightedFlagComplex.unit G 1 le_rfl
    let hlf := isLocallyFinite_unit G
    have hbd : BddAbove (Set.range S.graph.normalizedDegree) :=
      Set.Finite.bddAbove (Set.finite_range _)
    ‖normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)‖ ≤ (B : ℝ) := by
  let _ := Fintype.ofFinite V
  intro S hlf hbd
  let U₀ := localUnitZeroCochainEquivLp G
  let T₀ := normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees
    (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)
  let T := U₀.conjStarAlgEquiv T₀
  have hnorm_eq : ‖T₀‖ = ‖T‖ := by
    rw [show T = U₀.conjStarAlgEquiv T₀ from rfl, LinearIsometryEquiv.conjStarAlgEquiv_apply,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  rw [hnorm_eq]
  have hT_sym : (T : lp (fun _ : V ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : V ↦ ℂ) 2).IsSymmetric := by
    have hT₀_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees
        (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd))
    intro x y
    change ⟪U₀ (T₀ (U₀.symm x)), y⟫_ℂ = ⟪x, U₀ (T₀ (U₀.symm y))⟫_ℂ
    conv_lhs => rhs; rw [← U₀.apply_symm_apply y]
    conv_rhs => lhs; rw [← U₀.apply_symm_apply x]
    rw [U₀.inner_map_map, U₀.inner_map_map]
    exact hT₀_sym _ _
  have hT_pos : ∀ x : lp (fun _ : V ↦ ℂ) 2, 0 ≤ (⟪T x, x⟫_ℂ).re := fun x ↦ by
    have hp := (ContinuousLinearMap.isPositive_def'.mp
      (isPositive_normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees
        (hasBoundedRawDownDeg_zero S) ((hasBoundedRawUpDeg_zero_iff S).mpr hbd))).2 (U₀.symm x)
    have hre : ⟪T x, x⟫_ℂ = ⟪T₀ (U₀.symm x), U₀.symm x⟫_ℂ := by
      change ⟪U₀ (T₀ (U₀.symm x)), x⟫_ℂ = _
      conv_lhs => rhs; rw [← U₀.apply_symm_apply x]
      exact U₀.inner_map_map _ _
    rwa [hre]
  let _ : FiniteDimensional ℂ (lp (fun _ : V ↦ ℂ) 2) := (lpEquivFun V).symm.finiteDimensional
  let n := Module.finrank ℂ (lp (fun _ : V ↦ ℂ) 2)
  let b := hT_sym.eigenvectorBasis (rfl : Module.finrank ℂ (lp (fun _ : V ↦ ℂ) 2) = n)
  let μ := hT_sym.eigenvalues (rfl : Module.finrank ℂ (lp (fun _ : V ↦ ℂ) 2) = n)
  have hμ_le : ∀ i : Fin n, μ i ^ 2 ≤ (B : ℝ) ^ 2 := fun i ↦ by
    have hbi_ne : (b i : V → ℂ) ≠ 0 := by
      intro h0
      have hnorm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      have hbi0 : b i = 0 := by ext v; exact congr_fun h0 v
      rw [hbi0, norm_zero] at hnorm; norm_num at hnorm
    have happ := hT_sym.apply_eigenvectorBasis rfl i
    have heig : ∀ u : V, ∑ w ∈ G.neighborFinset u, (b i u - b i w) = (μ i : ℂ) * b i u :=
        fun u ↦ by
      rw [← localUnitZeroCochainEquivLp_normHodgeBoundedOp_zero_apply G hlf hbd (b i) u]
      exact congr_arg (fun z : lp (fun _ : V ↦ ℂ) 2 ↦ z u) happ
    have hle_B : μ i ≤ (B : ℝ) :=
      laplacian_complex_eigenvalue_le_of_forall_union G hB hbi_ne heig
    have hnn : 0 ≤ μ i := by
      have hinner := hT_pos (b i)
      have he : T (b i) = (μ i : ℂ) • b i := happ
      rw [he, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one i] at hinner
      simpa using hinner
    exact pow_le_pow_left₀ hnn hle_B 2
  refine T.opNorm_le_bound (Nat.cast_nonneg B) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg B) (norm_nonneg x))).mp ?_
  rw [← b.sum_sq_norm_inner_right (T x), mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinner : ⟪b i, T x⟫_ℂ = (μ i : ℂ) * ⟪b i, x⟫_ℂ := by
    change ⟪b i, (T : _ →ₗ[ℂ] _) x⟫_ℂ = _
    rw [← hT_sym (b i) x]
    have he : (T : _ →ₗ[ℂ] _) (b i) = (μ i : ℂ) • b i := hT_sym.apply_eigenvectorBasis rfl i
    rw [he, inner_smul_left, Complex.conj_ofReal]
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (hμ_le i) (sq_nonneg _)

/-- Finite-graph edge and vertex Laplacian norm bound (`rem:anderson-morley`):
`‖\widetilde{Δ}_1‖ = ‖\widetilde{Δ}_0‖ ≤ max_{e ∈ E(G)} |N(u) ∪ N(v)|`. -/
theorem opNorm_normHodgeBoundedOp_one_le_edge_neighbor_union {V : Type*} [Finite V]
    [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] :
    let S := WeightedFlagComplex.unit G 1 le_rfl
    let hlf := isLocallyFinite_unit G
    have hbd : BddAbove (Set.range S.graph.normalizedDegree) :=
      Set.Finite.bddAbove (Set.finite_range _)
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)‖ =
      ‖normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees (hasBoundedRawDownDeg_zero S)
        ((hasBoundedRawUpDeg_zero_iff S).mpr hbd)‖ ∧
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees ((hasBoundedRawDownDeg_one_iff S).mpr hbd)
        (hasBoundedRawUpDeg_of_ge S le_rfl)‖ ≤
      ((G.edgeFinset.sup (fun e : Sym2 V ↦
        (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card) : ℕ) : ℝ) := by
  intro S hlf hbd
  have heq := opNorm_normHodgeBoundedOp_one_eq_zero S hlf.hasFiniteUpDegrees hbd
  refine ⟨heq, heq.trans_le (opNorm_normHodgeBoundedOp_zero_le_of_forall_union G fun u v huv ↦ ?_)⟩
  have hsub : G.neighborFinset u ∪ G.neighborFinset v =
      (s(u, v) : Sym2 V).toFinset.biUnion fun w ↦ G.neighborFinset w := by
    ext w; simp [Finset.mem_biUnion, Sym2.mem_toFinset]
  rw [hsub]
  exact Finset.le_sup (f := fun e : Sym2 V ↦ (e.toFinset.biUnion fun v ↦ G.neighborFinset v).card)
    (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))

/-- Bipartite graphs are triangle-free: common-neighbor count is `0` on every edge. -/
theorem card_inter_neighborFinset_eq_zero_of_isBipartite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableEq V] (hbi : G.IsBipartite) {u v : V} (huv : G.Adj u v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card = 0 ∧
      (G.neighborFinset u ∪ G.neighborFinset v).card = G.degree u + G.degree v := by
  have hem : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwu, hwv⟩
    exact not_isBipartite_of_triangle huv ((G.mem_neighborFinset v w).mp hwv)
      ((G.mem_neighborFinset u w).mp hwu).symm hbi
  refine ⟨by rw [hem, Finset.card_empty], ?_⟩
  rw [card_neighborFinset_union_eq, hem, Finset.card_empty, Nat.sub_zero]

/-- **Remark `rem:anderson-morley` (Table 1)**: on `triangularLatticeGraph`, every edge has
`2` common neighbors and neighbor-union cardinality `10` (vs `2d = 12`). -/
theorem card_inter_neighborSet_triangularLatticeGraph {p q : ℤ × ℤ}
    (hpq : triangularLatticeGraph.Adj p q) :
    (triangularLatticeGraph.neighborSet p ∩ triangularLatticeGraph.neighborSet q).ncard = 2 ∧
      (triangularLatticeGraph.neighborSet p ∪ triangularLatticeGraph.neighborSet q).ncard =
        10 := by
  let _ := isRegularOfDeg_triangularLatticeGraph.locallyFinite
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}
  have hpq' : (q.1 - p.1, q.2 - p.2) ∈ S := (triangularLatticeGraph_adj p q).mp hpq
  have hdec : ∀ d ∈ S, (S.filter fun u ↦ (u.1 - d.1, u.2 - d.2) ∈ S).card = 2 := by decide
  have hinter : (triangularLatticeGraph.neighborFinset p ∩
      triangularLatticeGraph.neighborFinset q).card = 2 := by
    rw [← hdec (q.1 - p.1, q.2 - p.2) hpq']
    refine Finset.card_bij (fun r _ ↦ (r.1 - p.1, r.2 - p.2)) (fun r hr ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ Prod.ext (by have := congr_arg Prod.fst h; dsimp at this; omega)
        (by have := congr_arg Prod.snd h; dsimp at this; omega))
      (fun u hu ↦ ?_)
    · rcases Finset.mem_inter.mp hr with ⟨hrp, hrq⟩
      have hrp' : (r.1 - p.1, r.2 - p.2) ∈ S :=
        (triangularLatticeGraph_adj p r).mp ((triangularLatticeGraph.mem_neighborFinset p r).mp hrp)
      have hrq' : (r.1 - q.1, r.2 - q.2) ∈ S :=
        (triangularLatticeGraph_adj q r).mp ((triangularLatticeGraph.mem_neighborFinset q r).mp hrq)
      refine Finset.mem_filter.mpr ⟨hrp', ?_⟩
      rwa [show (r.1 - p.1 - (q.1 - p.1), r.2 - p.2 - (q.2 - p.2)) = (r.1 - q.1, r.2 - q.2) from
        Prod.ext (by omega) (by omega)]
    · rcases Finset.mem_filter.mp hu with ⟨hu₁, hu₂⟩
      refine ⟨(p.1 + u.1, p.2 + u.2), Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
      · refine (triangularLatticeGraph.mem_neighborFinset _ _).mpr ?_
        rw [triangularLatticeGraph_adj]
        rwa [show (p.1 + u.1 - p.1, p.2 + u.2 - p.2) = u from Prod.ext (by omega) (by omega)]
      · refine (triangularLatticeGraph.mem_neighborFinset _ _).mpr ?_
        rw [triangularLatticeGraph_adj]
        rwa [show (p.1 + u.1 - q.1, p.2 + u.2 - q.2) = (u.1 - (q.1 - p.1), u.2 - (q.2 - p.2))
          from Prod.ext (by omega) (by omega)]
  have hreg := isRegularOfDeg_triangularLatticeGraph.isRegularOfDegree
  have hunion : (triangularLatticeGraph.neighborFinset p ∪
      triangularLatticeGraph.neighborFinset q).card = 10 := by
    rw [card_neighborFinset_union_eq, hinter, hreg p, hreg q]
  rw [← triangularLatticeGraph.coe_neighborFinset p, ← triangularLatticeGraph.coe_neighborFinset q,
    ← Finset.coe_inter, ← Finset.coe_union, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨hinter, hunion⟩

/-- **Remark `rem:anderson-morley` (Table 1)**: on `fccLatticeGraph`, every edge has `4` common
neighbors and neighbor-union cardinality `20` (vs `2d = 24`). -/
theorem card_inter_neighborSet_fccLatticeGraph {x y : Fin 3 → ℤ}
    (hxy : fccLatticeGraph.Adj x y) :
    (fccLatticeGraph.neighborSet x ∩ fccLatticeGraph.neighborSet y).ncard = 4 ∧
      (fccLatticeGraph.neighborSet x ∪ fccLatticeGraph.neighborSet y).ncard = 20 := by
  let _ := isRegularOfDeg_fccLatticeGraph.locallyFinite
  obtain ⟨d, hd⟩ : ∃ d : FccIdx, y = x + fccStep d := by
    have hm := (mem_fccNeighbors x y).mpr hxy
    simp only [fccNeighbors_def, Finset.mem_map, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨d, rfl⟩; exact ⟨d, rfl⟩
  have hdec : ∀ d : FccIdx, ((Finset.univ : Finset FccIdx).filter fun e₁ ↦
      fccStep e₁ - fccStep d ∈ (Finset.univ : Finset FccIdx).image fccStep).card = 4 := by decide
  have hinter : (fccLatticeGraph.neighborFinset x ∩ fccLatticeGraph.neighborFinset y).card = 4 := by
    rw [← hdec d]
    refine Finset.card_bij (fun z hz ↦ by
        have hzx : z ∈ fccNeighbors x := (mem_fccNeighbors x z).mpr
          ((fccLatticeGraph.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1)
        exact (Finset.mem_map.mp hzx).choose)
      (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) (fun e₁ he₁ ↦ ?_)
    · have hzx : z ∈ fccNeighbors x := (mem_fccNeighbors x z).mpr
        ((fccLatticeGraph.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1)
      have hzy : z ∈ fccNeighbors y := (mem_fccNeighbors y z).mpr
        ((fccLatticeGraph.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz).2)
      have he₁ : x + fccStep (Finset.mem_map.mp hzx).choose = z :=
        (Finset.mem_map.mp hzx).choose_spec.2
      obtain ⟨e₂, -, he₂⟩ := Finset.mem_map.mp hzy
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨e₂, Finset.mem_univ _, ?_⟩⟩
      change y + fccStep e₂ = z at he₂
      change fccStep e₂ = fccStep (Finset.mem_map.mp hzx).choose - fccStep d
      rw [eq_sub_iff_add_eq, add_comm]
      apply add_left_cancel (a := x)
      rw [← add_assoc, ← hd]
      exact he₂.trans he₁.symm
    · have hzx₁ : z₁ ∈ fccNeighbors x := (mem_fccNeighbors x z₁).mpr
        ((fccLatticeGraph.mem_neighborFinset x z₁).mp (Finset.mem_inter.mp hz₁).1)
      have hzx₂ : z₂ ∈ fccNeighbors x := (mem_fccNeighbors x z₂).mpr
        ((fccLatticeGraph.mem_neighborFinset x z₂).mp (Finset.mem_inter.mp hz₂).1)
      have h1 : x + fccStep (Finset.mem_map.mp hzx₁).choose = z₁ :=
        (Finset.mem_map.mp hzx₁).choose_spec.2
      have h2 : x + fccStep (Finset.mem_map.mp hzx₂).choose = z₂ :=
        (Finset.mem_map.mp hzx₂).choose_spec.2
      rw [← h1, ← h2]; exact congr_arg (fun idx ↦ x + fccStep idx) h
    · rcases Finset.mem_filter.mp he₁ with ⟨_, he₁'⟩
      obtain ⟨e₂, -, he₂⟩ := Finset.mem_image.mp he₁'
      have hz_x : x + fccStep e₁ ∈ fccLatticeGraph.neighborFinset x :=
        (fccLatticeGraph.mem_neighborFinset _ _).mpr ((mem_fccNeighbors x _).mp
          (Finset.mem_map.mpr ⟨e₁, Finset.mem_univ _, rfl⟩))
      have hz_y : x + fccStep e₁ ∈ fccLatticeGraph.neighborFinset y := by
        refine (fccLatticeGraph.mem_neighborFinset _ _).mpr ((mem_fccNeighbors y _).mp ?_)
        refine Finset.mem_map.mpr ⟨e₂, Finset.mem_univ _, ?_⟩
        change y + fccStep e₂ = x + fccStep e₁
        rw [hd, he₂, add_assoc, add_sub_cancel]
      refine ⟨x + fccStep e₁, Finset.mem_inter.mpr ⟨hz_x, hz_y⟩, ?_⟩
      have hzx : x + fccStep e₁ ∈ fccNeighbors x := (mem_fccNeighbors x _).mpr
        ((fccLatticeGraph.mem_neighborFinset _ _).mp hz_x)
      exact fccStep_injective (add_left_cancel ((Finset.mem_map.mp hzx).choose_spec.2))
  have hreg := isRegularOfDeg_fccLatticeGraph.isRegularOfDegree
  have hunion :
      (fccLatticeGraph.neighborFinset x ∪ fccLatticeGraph.neighborFinset y).card = 20 := by
    rw [card_neighborFinset_union_eq, hinter, hreg x, hreg y]
  rw [← fccLatticeGraph.coe_neighborFinset x, ← fccLatticeGraph.coe_neighborFinset y,
    ← Finset.coe_inter, ← Finset.coe_union, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨hinter, hunion⟩

/-- **Remark `rem:anderson-morley` (Table 1)**: on `kagomeLatticeGraph`, every edge has `1`
common neighbor and neighbor-union cardinality `7` (vs `2d = 8`). -/
theorem card_inter_neighborSet_kagomeLatticeGraph {u v : (ℤ × ℤ) × Fin 3}
    (huv : kagomeLatticeGraph.Adj u v) :
    (kagomeLatticeGraph.neighborSet u ∩ kagomeLatticeGraph.neighborSet v).ncard = 1 ∧
      (kagomeLatticeGraph.neighborSet u ∪ kagomeLatticeGraph.neighborSet v).ncard = 7 := by
  let _ := isRegularOfDeg_kagomeLatticeGraph.locallyFinite
  rcases u with ⟨⟨a, b⟩, i⟩
  let shift : (ℤ × ℤ) × Fin 3 → (ℤ × ℤ) × Fin 3 := fun p ↦ ((p.1.1 - a, p.1.2 - b), p.2)
  have hshift_adj : ∀ (dx dy : ℤ) (p q : (ℤ × ℤ) × Fin 3),
      kagomeLatticeGraph.Adj ((p.1.1 - dx, p.1.2 - dy), p.2)
        ((q.1.1 - dx, q.1.2 - dy), q.2) ↔ kagomeLatticeGraph.Adj p q := by
    intro dx dy ⟨⟨x₁, y₁⟩, j₁⟩ ⟨⟨x₂, y₂⟩, j₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;> simp <;> omega
  have hdec : ∀ (i₀ : Fin 3) (w : (ℤ × ℤ) × Fin 3), w ∈ kagomeNeighbors ((0, 0), i₀) →
      (kagomeNeighbors ((0, 0), i₀) ∩ kagomeNeighbors w).card = 1 := by decide
  have hw0 : shift v ∈ kagomeNeighbors ((0, 0), i) := by
    have h := (hshift_adj a b ((a, b), i) v).mpr huv
    simpa [shift] using h
  have hinter : (kagomeLatticeGraph.neighborFinset ((a, b), i) ∩
      kagomeLatticeGraph.neighborFinset v).card = 1 := by
    rw [← hdec i (shift v) hw0]
    refine Finset.card_bij (fun z _ ↦ shift z) (fun z hz ↦ ?_)
      (fun z₁ _ z₂ _ h ↦ by
        have h' : ((z₁.1.1 - a, z₁.1.2 - b), z₁.2) = ((z₂.1.1 - a, z₂.1.2 - b), z₂.2) := h
        simp only [Prod.mk.injEq] at h'
        exact Prod.ext (Prod.ext (by omega) (by omega)) h'.2)
      (fun w hw ↦ ?_)
    · rcases Finset.mem_inter.mp hz with ⟨hzu, hzv⟩
      have h1 := (hshift_adj a b ((a, b), i) z).mpr
        ((kagomeLatticeGraph.mem_neighborFinset _ _).mp hzu)
      have h2 := (hshift_adj a b v z).mpr ((kagomeLatticeGraph.mem_neighborFinset _ _).mp hzv)
      exact Finset.mem_inter.mpr ⟨by simpa [shift] using h1, by simpa [shift] using h2⟩
    · rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      let z : (ℤ × ℤ) × Fin 3 := ((w.1.1 + a, w.1.2 + b), w.2)
      refine ⟨z, Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · refine (kagomeLatticeGraph.mem_neighborFinset _ _).mpr ?_
        have h1 := (hshift_adj a b ((a, b), i) z).mp
        simp only [sub_self, add_sub_cancel_right, kagomeLatticeGraph_adj, z] at h1
        exact h1 hw1
      · refine (kagomeLatticeGraph.mem_neighborFinset _ _).mpr ?_
        have h2 := (hshift_adj a b v z).mp
        simp only [add_sub_cancel_right, kagomeLatticeGraph_adj, z] at h2
        exact h2 (by simpa [shift] using hw2)
      · ext <;> simp [shift, z]
  have hreg := isRegularOfDeg_kagomeLatticeGraph.isRegularOfDegree
  have hunion : (kagomeLatticeGraph.neighborFinset ((a, b), i) ∪
      kagomeLatticeGraph.neighborFinset v).card = 7 := by
    rw [card_neighborFinset_union_eq, hinter, hreg _, hreg v]
  rw [← kagomeLatticeGraph.coe_neighborFinset _, ← kagomeLatticeGraph.coe_neighborFinset v,
    ← Finset.coe_inter, ← Finset.coe_union, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨hinter, hunion⟩

end AndersonMorley

/-! ### 4. Weighted extension (`prop:weighted-extension`, `eq:nat-bound`) -/

section WeightedExtension

variable {V : Type*}

/-- Under uniform comparability `c₀ ≤ m₀`, `m₁ ≤ C₁` (`0 < c₀`, `0 ≤ C₁`) and bounded line-graph
degree `≤ L`, `normalizedDegree` is bounded above by `(C₁ / c₀) * (L + 1)`. -/
theorem bddAbove_normalizedDegree_of_lineGraph_degree_le (S : WeightedFlagComplex V 1)
    (hlf : S.graph.IsLocallyFinite) [S.graph.toSimpleGraph.lineGraph.LocallyFinite] {L : ℕ}
    (hL : ∀ e : S.graph.toSimpleGraph.edgeSet, (S.graph.toSimpleGraph.lineGraph).degree e ≤ L)
    {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁)
    (hm₀ : ∀ x : V, c₀ ≤ S.graph.m₀ x)
    (hm₁ : ∀ ⦃x y : V⦄, S.graph.toSimpleGraph.Adj x y → S.graph.m₁ x y ≤ C₁) :
    BddAbove (Set.range S.graph.normalizedDegree) := by
  let G := S.graph.toSimpleGraph
  let _ : G.LocallyFinite := fun v ↦ let _ := (hlf v).to_subtype; Fintype.ofFinite _
  refine ⟨(C₁ / c₀) * ((L : ℝ) + 1), ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [WeightedGraph.normalizedDegree_def,
    tsum_eq_sum (s := G.neighborFinset v) fun y hy ↦
      WeightedGraph.m₁_eq_zero_iff_not_adj.mpr fun hadj ↦ hy ((G.mem_neighborFinset v y).mpr hadj)]
  have hsum_le : ∑ y ∈ G.neighborFinset v, S.graph.m₁ v y ≤ (G.degree v : ℝ) * C₁ := by
    calc ∑ y ∈ G.neighborFinset v, S.graph.m₁ v y
        ≤ ∑ _ ∈ G.neighborFinset v, C₁ :=
          Finset.sum_le_sum fun y hy ↦ hm₁ ((G.mem_neighborFinset v y).mp hy)
      _ = (G.degree v : ℝ) * C₁ := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hdeg_le : (G.degree v : ℝ) ≤ (L : ℝ) + 1 := by
    exact_mod_cast degree_le_of_lineGraph_degree_le G hL v
  have hinv_le : (S.graph.m₀ v)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ (hm₀ v)
  calc (S.graph.m₀ v)⁻¹ * ∑ y ∈ G.neighborFinset v, S.graph.m₁ v y
      ≤ c₀⁻¹ * ((G.degree v : ℝ) * C₁) :=
        mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ ↦ S.graph.m₁_nonneg _ _)
          (inv_nonneg.mpr hc₀.le)
    _ ≤ c₀⁻¹ * (((L : ℝ) + 1) * C₁) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdeg_le hC₁) (inv_nonneg.mpr hc₀.le)
    _ = (C₁ / c₀) * ((L : ℝ) + 1) := by ring

/-- Transport of vertex-weight bounds to `S.weightOnUnoriented` at degree `0`. -/
theorem weightOnUnoriented_zero_bounds_of_m₀ (S : WeightedFlagComplex V 1) {c₀ C₀ : ℝ}
    (hm₀ : ∀ x : V, c₀ ≤ S.graph.m₀ x ∧ S.graph.m₀ x ≤ C₀)
    (s : UnorientedSimplex S.graph.toSimpleGraph 0) :
    c₀ ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C₀ := by
  obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ s
  rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    WeightedFlagComplex.weightOnClique_def, S.weight_zero]
  exact hm₀ (x.1 0)

/-- Transport of edge-weight bounds to `S.weightOnUnoriented` at degree `1`. -/
theorem weightOnUnoriented_one_bounds_of_m₁ (S : WeightedFlagComplex V 1) {c₁ C₁ : ℝ}
    (hm₁ : ∀ ⦃x y : V⦄, S.graph.toSimpleGraph.Adj x y → c₁ ≤ S.graph.m₁ x y ∧ S.graph.m₁ x y ≤ C₁)
    (s : UnorientedSimplex S.graph.toSimpleGraph 1) :
    c₁ ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C₁ := by
  obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ s
  rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
    WeightedFlagComplex.weightOnClique_def, S.weight_one]
  exact hm₁ (x.adj (by decide))

/-- One-sided weighted extension (`prop:weighted-extension`, `eq:nat-bound`): only `c₀ ≤ m₀` and
`m₁ ≤ C₁` enter the bound `‖Δ₁‖ = ‖\widetilde{Δ}_1‖ ≤ (C₁ / c₀)(Δ(L(G)) + 2)`. -/
theorem prop_weighted_extension_one_sided (S : WeightedFlagComplex V 1)
    (hlf : S.graph.IsLocallyFinite) [S.graph.toSimpleGraph.lineGraph.LocallyFinite] {L : ℕ}
    (hL : ∀ e : S.graph.toSimpleGraph.edgeSet, (S.graph.toSimpleGraph.lineGraph).degree e ≤ L)
    {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁)
    (hm₀ : ∀ x : V, c₀ ≤ S.graph.m₀ x)
    (hm₁ : ∀ ⦃x y : V⦄, S.graph.toSimpleGraph.Adj x y → S.graph.m₁ x y ≤ C₁) :
    let hbd := bddAbove_normalizedDegree_of_lineGraph_degree_le S hlf hL hc₀ hC₁ hm₀ hm₁
    let hdn := (hasBoundedRawDownDeg_one_iff S).mpr hbd
    let hup := hasBoundedRawUpDeg_of_ge S le_rfl
    schurDegreeSup (topWeightedKernel S) ≤ (C₁ / c₀) * (L : ℝ) ∧
    sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ 2 * (C₁ / c₀) ∧
    (hodgeBlockOp S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (normHodgeBlockPMap S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (hodgeBlockOp S 1 le_rfl hlf).closure =
      ((weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup :
        _ →ₗ[ℂ] _).toPMap ⊤) ∧
    ‖weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ =
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ∧
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤
      (C₁ / c₀) * ((L : ℝ) + 2) := by
  intro hbd hdn hup
  let _ : S.graph.toSimpleGraph.LocallyFinite := fun v ↦
    let _ := (hlf v).to_subtype
    Fintype.ofFinite _
  have hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (1 - 1),
      c₀ ≤ S.weightOnUnoriented τ := fun τ ↦ by
    obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ τ
    rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
      WeightedFlagComplex.weightOnClique_def, S.weight_zero]
    exact hm₀ (x.1 0)
  have hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph 1,
      S.weightOnUnoriented σ ≤ C₁ := fun σ ↦ by
    obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ σ
    rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
      WeightedFlagComplex.weightOnClique_def, S.weight_one]
    exact hm₁ (x.adj (by decide))
  have hL' : ∀ e : S.graph.toSimpleGraph.edgeSet,
      ((S.graph.toSimpleGraph.lineGraph).neighborSet e).ncard ≤ L := fun e ↦ by
    rw [S.graph.toSimpleGraph.lineGraph.ncard_neighborSet]; exact hL e
  have htr := lineComplexOne_neighborSet_finite_and_ncard_le S.graph.toSimpleGraph hL'
  have hschur : schurDegreeSup (topWeightedKernel S) ≤ (C₁ / c₀) * (L : ℝ) := by
    simpa [mul_comm] using
      schurDegreeSup_topWeightedKernel_le_of_line_degree S hc₀ hC₁ hlo hhi htr.1 htr.2
  have hVsup : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|) ∧
      sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ 2 * (C₁ / c₀) := by
    simpa [one_add_one_eq_two] using topDiagPotential_sup_le_of_bounds S hc₀ hC₁ hlo hhi
  have hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))) := by
    refine ⟨(L : ℝ) * (C₁ / c₀), ?_⟩
    rintro _ ⟨σ, rfl⟩
    exact schurDegree_topWeightedKernel_le_of_line_degree S hc₀ hC₁ hlo hhi (htr.1 σ) (htr.2 σ)
  have hesa_h := isEssentiallySelfAdjoint_hodgeBlockOp_top S hlf hA1 hVsup.1
  have hesa_n := isEssentiallySelfAdjoint_normHodgeBlockPMap S 1 le_rfl hlf hdn hup
  have htop_eq := topHodgeBoundedOp_eq_weightedHodgeBoundedOp S hlf hA1 hVsup.1 hdn hup
  have hcl : (hodgeBlockOp S 1 le_rfl hlf).closure =
      ((weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup :
        _ →ₗ[ℂ] _).toPMap ⊤) := by
    rw [closure_hodgeBlockOp_top_eq S hlf hA1 hVsup.1, htop_eq]
  have hnorm_eq := opNorm_weightedHodgeBoundedOp_eq S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup
  have hnorm_le :
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤
        (C₁ / c₀) * ((L : ℝ) + 2) := by
    rw [← hnorm_eq, ← htop_eq]
    calc ‖topHodgeBoundedOp S _ hA1 hVsup.1‖
        ≤ schurDegreeSup (topWeightedKernel S) + sSup (Set.range fun σ ↦ |topDiagPotential S σ|) :=
          opNorm_topHodgeBoundedOp_le S _ hA1 hVsup.1
      _ ≤ (C₁ / c₀) * (L : ℝ) + 2 * (C₁ / c₀) := add_le_add hschur hVsup.2
      _ = (C₁ / c₀) * ((L : ℝ) + 2) := by ring
  exact ⟨hschur, hVsup.2, hesa_h, hesa_n, hcl, hnorm_eq, hnorm_le⟩

/-- **Proposition `prop:weighted-extension` & Equation `eq:nat-bound`**: under bounded line-graph
degree `deg_{L(G)}(e) ≤ L` and uniform comparability `0 < c₀ ≤ m₀(x) ≤ C₀`,
`0 < c₁ ≤ m₁(x, y) ≤ C₁` (`0 ≤ C₁`), `Δ₁` and `\widetilde{Δ}_1` are essentially self-adjoint,
satisfy `‖Δ₁‖ = ‖\widetilde{Δ}_1‖ ≤ (C₁ / c₀)(L + 2)`, and intertwine via quantitative elliptic
similarity (`lem:elliptic-similarity`) at degrees `0` and `1`. -/
theorem prop_weighted_extension (S : WeightedFlagComplex V 1)
    (hlf : S.graph.IsLocallyFinite) [S.graph.toSimpleGraph.lineGraph.LocallyFinite] {L : ℕ}
    (hL : ∀ e : S.graph.toSimpleGraph.edgeSet, (S.graph.toSimpleGraph.lineGraph).degree e ≤ L)
    {c₀ C₀ c₁ C₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hm₀ : ∀ x : V, c₀ ≤ S.graph.m₀ x ∧ S.graph.m₀ x ≤ C₀)
    (hm₁ : ∀ ⦃x y : V⦄, S.graph.toSimpleGraph.Adj x y →
      c₁ ≤ S.graph.m₁ x y ∧ S.graph.m₁ x y ≤ C₁) :
    let hbd := bddAbove_normalizedDegree_of_lineGraph_degree_le S hlf hL hc₀ hC₁
      (fun x ↦ (hm₀ x).1) (fun _ _ h ↦ (hm₁ h).2)
    let hdn0 := hasBoundedRawDownDeg_zero S
    let hup0 := (hasBoundedRawUpDeg_zero_iff S).mpr hbd
    let hdn1 := (hasBoundedRawDownDeg_one_iff S).mpr hbd
    let hup1 := hasBoundedRawUpDeg_of_ge S le_rfl
    let hb0 := weightOnUnoriented_zero_bounds_of_m₀ S hm₀
    let hb1 := weightOnUnoriented_one_bounds_of_m₁ S hm₁
    let J0 := weightedToUnweightedIdCLE S 0 (Nat.zero_le 1) hc₀ hb0
    let M0half := weightSqrtOp S 0 fun s ↦ (hb0 s).2
    let M0invhalf := weightInvSqrtOp S 0 hc₀ fun s ↦ (hb0 s).1
    let J1 := weightedToUnweightedIdCLE S 1 le_rfl hc₁ hb1
    let M1half := weightSqrtOp S 1 fun s ↦ (hb1 s).2
    let M1invhalf := weightInvSqrtOp S 1 hc₁ fun s ↦ (hb1 s).1
    schurDegreeSup (topWeightedKernel S) ≤ (C₁ / c₀) * (L : ℝ) ∧
    sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ 2 * (C₁ / c₀) ∧
    (hodgeBlockOp S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (normHodgeBlockPMap S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (hodgeBlockOp S 1 le_rfl hlf).closure =
      ((weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1 :
        _ →ₗ[ℂ] _).toPMap ⊤) ∧
    ‖weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1‖ =
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1‖ ∧
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1‖ ≤
      (C₁ / c₀) * ((L : ℝ) + 2) ∧
    ‖M0half‖ ≤ Real.sqrt C₀ ∧ ‖M0invhalf‖ ≤ (Real.sqrt c₀)⁻¹ ∧
    normHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees hdn0 hup0 =
      M0half ∘L (J0 : _ →L[ℂ] _) ∘L
        weightedHodgeBoundedOp S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees hdn0 hup0 ∘L
          (J0.symm : _ →L[ℂ] _) ∘L M0invhalf ∧
    ‖M1half‖ ≤ Real.sqrt C₁ ∧ ‖M1invhalf‖ ≤ (Real.sqrt c₁)⁻¹ ∧
    normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1 =
      M1half ∘L (J1 : _ →L[ℂ] _) ∘L
        weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1 ∘L
          (J1.symm : _ →L[ℂ] _) ∘L M1invhalf := by
  intro hbd hdn0 hup0 hdn1 hup1 hb0 hb1 J0 M0half M0invhalf J1 M1half M1invhalf
  have hmain := prop_weighted_extension_one_sided S hlf hL hc₀ hC₁
    (fun x ↦ (hm₀ x).1) (fun _ _ h ↦ (hm₁ h).2)
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2,
    opNorm_weightSqrtOp_le S 0 fun s ↦ (hb0 s).2,
    opNorm_weightInvSqrtOp_le S 0 hc₀ fun s ↦ (hb0 s).1,
    elliptic_similarity_bounded S 0 (Nat.zero_le 1) hlf.hasFiniteUpDegrees hdn0 hup0 hc₀ hb0,
    opNorm_weightSqrtOp_le S 1 fun s ↦ (hb1 s).2,
    opNorm_weightInvSqrtOp_le S 1 hc₁ fun s ↦ (hb1 s).1,
    elliptic_similarity_bounded S 1 le_rfl hlf.hasFiniteUpDegrees hdn1 hup1 hc₁ hb1⟩

end WeightedExtension

end Papers.arxiv_2510_15546

end
