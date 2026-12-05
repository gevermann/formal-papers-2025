module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.IntrinsicPseudometric
public import PaperLib.AlgebraicTopology.MergeTree.BottleneckStability
public import Papers.arxiv_2509_02755.NoIsometry

import Mathlib.Tactic.Linarith

/-!
# Section 2 Background: Merge Trees, Bottleneck Distance, Intrinsic Metrics, and Good Maps

This module formalizes the Section 2 background theory, remarks, counterexamples, and structural
equivalences of `arXiv:2509.02755` on canonical shared carriers (`MergeTree`, `MT`, `Barcode`,
`PartialMatching`, `LabeledMergeTree`, `Metric.pathLength`, `Metric.intrinsicDist`, and
`Metric.IsIntrinsicGeodesic`), proved under standard Lean axioms: unique least common ancestors,
branch-point realization, strictly increasing shift-flow paths and order-reparameterization
uniqueness, shift semigroup and interleaving commutation laws, `IsLeast` attainment and metric
laws of $d_{\mathrm{I}}$, Elder Rule order-independence and branch-point characterization,
`IsLeast` attainment and stability $d_{\mathrm{B}} \le d_{\mathrm{I}}$, finiteness and
non-separation of $d_{\mathrm{B}}$ on $\mathrm{MT}$, $\widehat{d}_{\mathrm{I}} = d_{\mathrm{I}}$
and the $d_{\mathrm{B}}$-topology teleportation counterexample, and the finite-fiber
$\mathrm{LCA}$ plus downward complement characterization of $\delta$-good maps.

## Main declarations

- `Papers.arxiv_2509_02755.lca_eq_iff`, `Papers.arxiv_2509_02755.existsUnique_lca_of_leaves`,
  `Papers.arxiv_2509_02755.lcaFinset_eq_iff`,
  `Papers.arxiv_2509_02755.existsUnique_lca_finset`,
  `Papers.arxiv_2509_02755.exists_strictMono_path_iShift`,
  `Papers.arxiv_2509_02755.unique_reparam_strictMono_path`,
  `Papers.arxiv_2509_02755.iShift_comp_eq`,
  `Papers.arxiv_2509_02755.interleaving_comm_iShift`,
  `Papers.arxiv_2509_02755.lem_infint`, `Papers.arxiv_2509_02755.isLeast_interleavingDist`,
  `Papers.arxiv_2509_02755.lem_intmetric`.
- `Papers.arxiv_2509_02755.elderRule_order_indep_and_branchPoints`,
  `Papers.arxiv_2509_02755.isLeast_bottleneckDist`,
  `Papers.arxiv_2509_02755.bottleneckRealDist_elderBarcode_le_interleavingDist`,
  `Papers.arxiv_2509_02755.thm_bottle_le_interleaving`,
  `Papers.arxiv_2509_02755.bottleneck_lt_top_on_MT`,
  `Papers.arxiv_2509_02755.exists_ne_mt_bottleneck_eq_zero`.
- `Papers.arxiv_2509_02755.thm_intrinsic_interleaving_eq`,
  `Papers.arxiv_2509_02755.thm_intrinsic_interleaving_toReal_eq`,
  `Papers.arxiv_2509_02755.intrinsic_bottleneck_in_bottleneckTopology_counterexample`.
- `Papers.arxiv_2509_02755.interleaving_le_labeledInterleaving`,
  `Papers.arxiv_2509_02755.finite_levelSet`, `Papers.arxiv_2509_02755.finite_fiber_of_shift`,
  `Papers.arxiv_2509_02755.monotone_of_shift`,
  `Papers.arxiv_2509_02755.mem_range_of_le_of_shift`,
  `Papers.arxiv_2509_02755.isGoodMap_iff_paper`,
  `Papers.arxiv_2509_02755.isGoodMap_iff_paper_conds`,
  `Papers.arxiv_2509_02755.goodMap_of_interleaving`,
  `Papers.arxiv_2509_02755.isLeast_interleavingDist_isGoodMap`.

## Source correspondence

- David Beers and Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  `arXiv:2509.02755` (`main.tex`, Section 2
  `\label{sec:background}`, lines 63–316):
  - Subsection 2.1 (lines 65–186): `\label{def:mt}`, line 102, line 115,
    and `\label{lem:intmetric}`.
  - Subsection 2.2 (lines 188–240): `\label{rmk:elderruleph}` (lines 190–212), line 226,
    `\label{thm:bottlelessthaninterleaving}` (lines 234–237), and lines 239–240.
  - Subsection 2.3 (lines 241–284): `\label{def:intrinsic}` (lines 245–263), topology remark on
    lines 274–277, and `\label{thm:dI}` / `\label{prop:intrinsicinterleaving}` (lines 280–283).
  - Subsection 2.4 (lines 285–316): line 302, lines 306–313 (resolving primed height-function
    notation on `T` and `T'`), and line 315.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology
open ExtendedPersistence
open scoped ENNReal Topology unitInterval

/-! ### 1. Merge Trees, Ancestor Shift Flow, and the Interleaving Metric -/

section MergeTreesAndInterleaving

/-- Characterization of `T.lca x y` as the least upper bound of `x` and `y` in `T`. -/
theorem lca_eq_iff {V : Type*} [Fintype V] (T : MergeTree V) (x y z : T) :
    ((x ≤ z ∧ y ≤ z) ∧ ∀ z' : T, x ≤ z' → y ≤ z' → z ≤ z') ↔ z = T.lca x y :=
  ⟨fun ⟨⟨hxz, hyz⟩, hmin⟩ ↦ le_antisymm
    (hmin (T.lca x y) (T.le_lca_left x y) (T.le_lca_right x y)) (T.lca_le hxz hyz),
   fun h ↦ h ▸ ⟨⟨T.le_lca_left x y, T.le_lca_right x y⟩, fun _ hx hy ↦ T.lca_le hx hy⟩⟩

/-- Every pair of points `x, y` in a merge tree `T` admits a unique least common ancestor
(realized by `T.lca x y`), and distinct leaves merge at a branch point of `T`. -/
theorem existsUnique_lca_of_leaves {V : Type*} [Fintype V] (T : MergeTree V) (x y : T) :
    (∃! z : T, (x ≤ z ∧ y ≤ z) ∧ ∀ z' : T, x ≤ z' → y ≤ z' → z ≤ z') ∧
      (T.IsLeaf x → T.IsLeaf y → x ≠ y → T.IsBranchPoint (T.lca x y)) :=
  ⟨⟨T.lca x y, (lca_eq_iff T x y _).mpr rfl, fun _ hz ↦ (lca_eq_iff T x y _).mp hz⟩,
    fun hx hy hne ↦ (T.isBranchPoint_def (T.lca x y)).symm ▸ ⟨x, y, hx, hy, hne, rfl⟩⟩

/-- Characterization of `T.lcaFinset S hS` as the least upper bound of `S : Finset T`. -/
theorem lcaFinset_eq_iff {V : Type*} [Fintype V] (T : MergeTree V) (S : Finset T)
    (hS : S.Nonempty) (z : T) :
    ((∀ x ∈ S, x ≤ z) ∧ ∀ z' : T, (∀ x ∈ S, x ≤ z') → z ≤ z') ↔ z = T.lcaFinset S hS := by
  obtain ⟨hub, hleast⟩ := T.lcaFinset_spec S hS
  exact ⟨fun ⟨hz_ub, hz_min⟩ ↦ le_antisymm (hz_min _ hub) (hleast z hz_ub),
    fun h ↦ h ▸ ⟨hub, hleast⟩⟩

/-- Every nonempty finite subset `S : Finset T` of a merge tree `T` admits a unique least common
ancestor, realized by `T.lcaFinset S hS`. -/
theorem existsUnique_lca_finset {V : Type*} [Fintype V] (T : MergeTree V)
    (S : Finset T) (hS : S.Nonempty) :
    ∃! z : T, (∀ x ∈ S, x ≤ z) ∧ ∀ z' : T, (∀ x ∈ S, x ≤ z') → z ≤ z' :=
  ⟨T.lcaFinset S hS, (lcaFinset_eq_iff T S hS _).mpr rfl,
    fun _ hz ↦ (lcaFinset_eq_iff T S hS _).mp hz⟩

private lemma le_point_of_strictMono_path {V : Type*} [Fintype V] (T : MergeTree V)
    {x y : T} (γ : Path x y) (hγ : StrictMono (fun t : unitInterval ↦ T (γ t)))
    (t : unitInterval) : x ≤ γ t := by
  rcases eq_or_lt_of_le (Subtype.coe_le_coe.mp t.2.1 : (0 : unitInterval) ≤ t) with ht0 | ht_pos
  · rw [← ht0, γ.source]
  · let scale : unitInterval → unitInterval := fun u ↦
      ⟨(u : ℝ) * (t : ℝ), mul_nonneg u.2.1 t.2.1,
        (mul_le_of_le_one_left t.2.1 u.2.2).trans t.2.2⟩
    have hcont : Continuous scale := Continuous.subtype_mk
      (continuous_subtype_val.mul continuous_const) _
    have hs0 : γ (scale 0) = x := by
      rw [show scale 0 = 0 from Subtype.ext (by simp [scale]), γ.source]
    have hs1 : γ (scale 1) = γ t := by rw [show scale 1 = t from Subtype.ext (by simp [scale])]
    let γ' : Path x (γ t) := ⟨⟨fun u ↦ γ (scale u), γ.continuous.comp hcont⟩, hs0, hs1⟩
    refine (T.le_iff x (γ t)).mpr (Or.inr ⟨γ', fun u₁ u₂ hu ↦ hγ ?_⟩)
    exact Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_right (Subtype.coe_lt_coe.mpr hu)
      (Subtype.coe_lt_coe.mpr ht_pos))

/-- For `0 < ε` and `x : T`, there exists a path `γ` from `x` to `T.iShift ε hε.le x` along which
`T` is strictly increasing with `T (γ 1) = T x + ε`, and every strictly `T`-increasing path
from `x` ending at height `T x + ε` terminates at `T.iShift ε hε.le x`. -/
theorem exists_strictMono_path_iShift {V : Type*} [Fintype V] (T : MergeTree V)
    (x : T) {ε : ℝ} (hε : 0 < ε) :
    (∃ γ : Path x (T.iShift ε hε.le x),
        StrictMono (fun t : unitInterval ↦ T (γ t)) ∧ T (γ 1) = T x + ε) ∧
      ∀ {y : T} (γ : Path x y),
        StrictMono (fun t : unitInterval ↦ T (γ t)) → T (γ 1) = T x + ε →
        y = T.iShift ε hε.le x := by
  refine ⟨?_, fun {y} γ hγ hT1 ↦ ?_⟩
  · rcases (T.le_iff x (T.iShift ε hε.le x)).mp (T.le_iShift ε hε.le x) with heq | ⟨γ, hγ⟩
    · exfalso; have h := congrArg T heq; rw [T.toFun_iShift] at h; linarith
    · exact ⟨γ, hγ, by rw [γ.target, T.toFun_iShift]⟩
  · rw [γ.target] at hT1
    exact (T.iShift_eq_of_le hε.le ((T.le_iff x y).mpr (Or.inr ⟨γ, hγ⟩)) hT1).symm

/-- Any two paths `γ₁, γ₂ : Path x y` in a merge tree `T` along which `T` is strictly increasing
differ by a unique order-isomorphism reparameterization `φ : unitInterval ≃o unitInterval`. -/
theorem unique_reparam_strictMono_path {V : Type*} [Fintype V] (T : MergeTree V)
    {x y : T} (γ₁ γ₂ : Path x y)
    (hγ₁ : StrictMono (fun t : unitInterval ↦ T (γ₁ t)))
    (hγ₂ : StrictMono (fun t : unitInterval ↦ T (γ₂ t))) :
    ∃! φ : unitInterval ≃o unitInterval, ∀ t : unitInterval, γ₁ t = γ₂ (φ t) := by
  have hsurj : ∀ {a b : T} (α β : Path a b),
      StrictMono (fun t : unitInterval ↦ T (α t)) →
      ∀ t : unitInterval, ∃ s : unitInterval, T (β s) = T (α t) := fun α β hα t ↦ by
    have hmem : T (α t) ∈ Set.Icc (T (β 0)) (T (β 1)) :=
      ⟨(congrArg T (β.source.trans α.source.symm)).le.trans
        (hα.monotone (Subtype.coe_le_coe.mp t.2.1)),
       (hα.monotone (Subtype.coe_le_coe.mp t.2.2)).trans_eq
        (congrArg T (α.target.trans β.target.symm))⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      (T.continuous.comp β.continuous).continuousOn hmem
    exact ⟨s, hs⟩
  choose φ_fn hφ_eq using hsurj γ₁ γ₂ hγ₁
  choose ψ_fn hψ_eq using hsurj γ₂ γ₁ hγ₂
  have hφ_mono : StrictMono φ_fn := fun a b hab ↦
    hγ₂.lt_iff_lt.mp (by rw [hφ_eq a, hφ_eq b]; exact hγ₁ hab)
  let φ : unitInterval ≃o unitInterval :=
    ⟨⟨φ_fn, ψ_fn, fun t ↦ hγ₁.injective ((hψ_eq (φ_fn t)).trans (hφ_eq t)),
      fun s ↦ hγ₂.injective ((hφ_eq (ψ_fn s)).trans (hψ_eq s))⟩, hφ_mono.le_iff_le⟩
  refine ⟨φ, fun t ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hx₁ := le_point_of_strictMono_path T γ₁ hγ₁ t
    exact (T.existsUnique_ancestor_of_le x (T.monotone_toFun hx₁)).unique
      ⟨hx₁, rfl⟩ ⟨le_point_of_strictMono_path T γ₂ hγ₂ (φ t), hφ_eq t⟩
  · ext t
    exact congrArg Subtype.val (hγ₂.injective ((congrArg T (hφ' t)).symm.trans (hφ_eq t).symm))

/-- Semigroup law `(T.iShift ε hε) ∘ (T.iShift δ hδ) = T.iShift (ε + δ) (add_nonneg hε hδ)`. -/
theorem iShift_comp_eq {V : Type*} [Fintype V] (T : MergeTree V)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (T.iShift ε hε) ∘ (T.iShift δ hδ) = T.iShift (ε + δ) (add_nonneg hε hδ) :=
  funext fun x ↦ (T.iShift_eq_of_le (add_nonneg hε hδ)
    ((T.le_iShift δ hδ x).trans (T.le_iShift ε hε (T.iShift δ hδ x)))
    (by rw [T.toFun_iShift, T.toFun_iShift]; ring)).symm

/-- Both maps of an `ε`-interleaving `(α, β)` commute with `iShift t ht` for every `t ≥ 0`. -/
theorem interleaving_comm_iShift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}
    (h : T.IsInterleaving T' ε α β) {t : ℝ} (ht : 0 ≤ t) :
    (T'.iShift t ht) ∘ α = α ∘ (T.iShift t ht) ∧
      (T.iShift t ht) ∘ β = β ∘ (T'.iShift t ht) :=
  ⟨funext fun x ↦ (h.comm_iShift_fwd t ht x).symm,
   funext fun x' ↦ (h.comm_iShift_bwd t ht x').symm⟩

/-- Attainment of the interleaving distance: if `T.interleavingDist T' = ε`, then `T` and `T'`
are `ε`-interleaved. -/
theorem lem_infint {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : MergeTree V₁) (T' : MergeTree V₂) {ε : ℝ} (hε : T.interleavingDist T' = ε) :
    ∃ (α : C(T, T')) (β : C(T', T)), T.IsInterleaving T' ε α β :=
  hε ▸ T.exists_isInterleaving_of_interleavingDist T'

/-- The interleaving distance `T.interleavingDist T'` is the minimum (`IsLeast`) of all
parameters `ε` admitting an `ε`-interleaving between `T` and `T'`. -/
theorem isLeast_interleavingDist {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : MergeTree V₁) (T' : MergeTree V₂) :
    IsLeast {ε : ℝ | ∃ (α : C(T, T')) (β : C(T', T)), T.IsInterleaving T' ε α β}
      (T.interleavingDist T') :=
  ⟨T.exists_isInterleaving_of_interleavingDist T', fun _ ⟨_, _, h⟩ ↦ T.interleavingDist_le h⟩

/-- Metric axioms for the interleaving distance on merge trees up to isomorphism: finiteness,
nonnegativity, symmetry, triangle inequality, and zero distance iff isomorphic. -/
theorem lem_intmetric {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) (T₃ : MergeTree V₃) :
    (∃ (ε : ℝ) (α : C(T₁, T₂)) (β : C(T₂, T₁)), T₁.IsInterleaving T₂ ε α β) ∧
      0 ≤ T₁.interleavingDist T₂ ∧
      T₁.interleavingDist T₂ = T₂.interleavingDist T₁ ∧
      T₁.interleavingDist T₃ ≤ T₁.interleavingDist T₂ + T₂.interleavingDist T₃ ∧
      (T₁.interleavingDist T₂ = 0 ↔ Nonempty (T₁.Iso T₂)) :=
  ⟨T₁.exists_isInterleaving_upper_bound T₂, T₁.interleavingDist_nonneg T₂,
   T₁.interleavingDist_symm T₂, T₁.interleavingDist_triangle T₂ T₃,
   T₁.interleavingDist_eq_zero_iff_nonempty_iso T₂⟩

end MergeTreesAndInterleaving

/-! ### 2. Elder Rule, Bottleneck Distance, and Stability -/

section BottleneckAndStability

/-- Reordering equal-height leaves leaves `T.elderBarcodeWith` unchanged, and the branch points
of `T` are precisely the Elder Rule death points `T.elderDeath ord₁ i hi` for `0 < i`. -/
theorem elderRule_order_indep_and_branchPoints {V : Type*} [Fintype V]
    (T : MergeTree V) (ord₁ ord₂ : T.MonoLeafOrder) :
    T.elderBarcodeWith ord₁ = T.elderBarcodeWith ord₂ ∧
      ∀ b : T, T.IsBranchPoint b ↔
        ∃ (i : Fin T.leaves.card) (hi : 0 < i.val), T.elderDeath ord₁ i hi = b :=
  ⟨T.elderBarcodeWith_eq_of_eq ord₁ ord₂, fun _ ↦
    ⟨T.exists_elderDeath_eq_of_isBranchPoint ord₁, fun ⟨i, hi, h⟩ ↦
      h ▸ T.isBranchPoint_elderDeath ord₁ i hi⟩⟩

/-- For finite barcodes `B` and `B'`, `bottleneckDist B B'` is attained as the minimum
(`IsLeast`) of `PartialMatching.cost` over all partial matchings between `B` and `B'`. -/
theorem isLeast_bottleneckDist (B B' : Barcode) :
    IsLeast (Set.range fun M : PartialMatching B B' ↦ M.cost) (bottleneckDist B B') :=
  let ⟨M, hM⟩ := exists_partialMatching_cost_eq B B'
  ⟨⟨M, hM⟩, by rintro _ ⟨N, rfl⟩; exact bottleneckDist_le_cost N⟩

/-- Tree-level bottleneck stability: the bottleneck distance between Elder Rule barcodes is
bounded above by the interleaving distance. -/
theorem bottleneckRealDist_elderBarcode_le_interleavingDist {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    bottleneckRealDist T₁.elderBarcode T₂.elderBarcode ≤ T₁.interleavingDist T₂ :=
  MergeTree.bottleneckRealDist_le_interleavingDist T₁ T₂

/-- On `MT`, the bottleneck distance is bounded above by the interleaving distance
(`d_B ≤ d_I`). -/
theorem thm_bottle_le_interleaving (x y : MT) :
    MT.bottleneckPseudoMetric.dist x y ≤ Dist.dist x y :=
  MT.bottleneckPseudoMetric_dist_le_dist x y

/-- On `MT`, the extended bottleneck distance between Elder Rule barcodes is finite (`< ⊤`). -/
theorem bottleneck_lt_top_on_MT (x y : MT) :
    bottleneckDist (MT.elderBarcode x) (MT.elderBarcode y) < ⊤ :=
  bottleneckDist_lt_top_of_infiniteCount_eq
    ((MT.elderBarcode_infiniteCount x).trans (MT.elderBarcode_infiniteCount y).symm)

/-- Non-separation of the bottleneck pseudometric on `MT`: there exist non-isomorphic merge trees
in `MT` at zero bottleneck distance. -/
theorem exists_ne_mt_bottleneck_eq_zero :
    ∃ x y : MT, x ≠ y ∧ MT.bottleneckPseudoMetric.dist x y = 0 :=
  ⟨(curryTree₁ 1 2 zero_lt_one).toMT, (curryTree₂ 1 2 zero_lt_one).toMT,
   curryTree₁_toMT_ne_curryTree₂ zero_lt_one, curryTree₁_bottleneckDist_eq_zero zero_lt_one⟩

end BottleneckAndStability

/-! ### 3. Intrinsic Pseudometrics, Topology Dependence, and Geodesic Realization of $d_I$ -/

section IntrinsicDistances

/-- On `MT` (with the interleaving topology), the intrinsic interleaving distance coincides with
`ENNReal.ofReal (Dist.dist x y)`. -/
theorem thm_intrinsic_interleaving_eq (x y : MT) :
    Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace x y =
      ENNReal.ofReal (Dist.dist x y) :=
  AlgebraicTopology.intrinsicDist_eq_dist_MT x y

/-- Real-valued equality `(Metric.intrinsicDist ... x y).toReal = Dist.dist x y` on `MT`. -/
theorem thm_intrinsic_interleaving_toReal_eq (x y : MT) :
    (Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace x y).toReal = Dist.dist x y := by
  rw [thm_intrinsic_interleaving_eq, ENNReal.toReal_ofReal dist_nonneg]

private lemma intrinsicDist_self_top_eq_zero_of_dist_eq_zero {X : Type*}
    (d : PseudoMetricSpace X) {x y : X} (hxy : d.dist x y = 0) :
    @Metric.intrinsicDist X d.toUniformSpace.toTopologicalSpace d x y = 0 := by
  let τ : TopologicalSpace X := d.toUniformSpace.toTopologicalSpace
  let γ_fn : unitInterval → X := fun t ↦ if t = 0 then x else y
  have hsub : ∀ {a b : X}, d.dist a b = 0 → ∀ {U : Set X}, @IsOpen X τ U → a ∈ U → b ∈ U := by
    intro a b hab U hU ha
    obtain ⟨r, hr, hball⟩ := (@Metric.isOpen_iff X d U).mp hU a ha
    exact hball (show d.dist b a < r by rw [d.dist_comm, hab]; exact hr)
  have hcont : @Continuous unitInterval X _ τ γ_fn := by
    rw [@continuous_def unitInterval X _ τ]; intro U hU
    by_cases hx : x ∈ U
    · have hy : y ∈ U := hsub hxy hU hx
      have hpre : γ_fn ⁻¹' U = Set.univ := Set.eq_univ_of_forall fun t ↦ by
        change (if t = 0 then x else y) ∈ U; split_ifs <;> assumption
      rw [hpre]; exact isOpen_univ
    · have hy : y ∉ U := fun hy ↦ hx (hsub (d.dist_comm x y ▸ hxy) hU hy)
      have hpre : γ_fn ⁻¹' U = ∅ := Set.eq_empty_of_forall_notMem fun t ↦ by
        change (if t = 0 then x else y) ∉ U; split_ifs <;> assumption
      rw [hpre]; exact isOpen_empty
  let γ : @Path X τ x y := ⟨@ContinuousMap.mk unitInterval X _ τ γ_fn hcont,
    ite_eq_left_iff.mpr fun h00 ↦ absurd rfl h00,
    ite_eq_right_iff.mpr fun h10 ↦ absurd h10 one_ne_zero⟩
  have hstep : ∀ u v : unitInterval, d.dist (γ u) (γ v) = 0 := fun u v ↦ by
    change d.dist (if u = 0 then x else y) (if v = 0 then x else y) = 0
    split_ifs <;> simp [d.dist_comm, hxy]
  have hlen : @Metric.pathLength X τ d x y γ = 0 := by
    rw [@Metric.pathLength_def X τ d x y γ, ENNReal.iSup_eq_zero]; rintro ⟨n, t, -⟩
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hstep, ENNReal.ofReal_zero]
  exact le_zero_iff.mp ((@Metric.intrinsicDist_le_pathLength X τ d x y γ).trans_eq hlen)

/-- Equipping `MT` with the topology induced by `MT.bottleneckPseudoMetric` rather than the
interleaving topology allows paths to teleport at zero bottleneck length between distinct merge
trees, yielding `intrinsicDist = 0` while `0 < Dist.dist x y`. -/
theorem intrinsic_bottleneck_in_bottleneckTopology_counterexample :
    ∃ x y : MT,
      @Metric.intrinsicDist MT
        MT.bottleneckPseudoMetric.toUniformSpace.toTopologicalSpace
        MT.bottleneckPseudoMetric x y = 0 ∧
      0 < Dist.dist x y :=
  ⟨(curryTree₁ 1 2 zero_lt_one).toMT, (curryTree₂ 1 2 zero_lt_one).toMT,
   intrinsicDist_self_top_eq_zero_of_dist_eq_zero MT.bottleneckPseudoMetric
     (curryTree₁_bottleneckDist_eq_zero zero_lt_one), curryTree₁_dist_pos zero_lt_one⟩

end IntrinsicDistances

/-! ### 4. Labeled Merge Trees and $\delta$-Good Maps -/

section LabeledAndGoodMaps

/-- Forgetting vertex labels does not increase distance: the interleaving distance between the
underlying merge trees is at most their labeled interleaving distance. -/
theorem interleaving_le_labeledInterleaving {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {n : ℕ} (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n) :
    L₁.tree.interleavingDist L₂.tree ≤ L₁.labeledInterleavingDist L₂ :=
  L₁.interleavingDist_le_labeledInterleavingDist L₂

/-- Every height level set `{x : T | T x = c}` of a cellular merge tree `T` is finite. -/
theorem finite_levelSet {V : Type*} [Fintype V] (T : MergeTree V) (c : ℝ) :
    {x : T | T x = c}.Finite := by
  classical
  have : Finite T.leaves := Finset.finite_toSet T.leaves
  let pickLeaf : {x : T | T x = c} → T.leaves := fun u ↦
    ⟨(T.exists_leaf_le u.1).choose, (T.exists_leaf_le u.1).choose_spec.1⟩
  refine Finite.of_injective pickLeaf fun u₁ u₂ h ↦ Subtype.ext ?_
  have hl : (pickLeaf u₁ : T) = (pickLeaf u₂ : T) := congrArg Subtype.val h
  have hle₁ : (pickLeaf u₁ : T) ≤ u₁.1 := (T.exists_leaf_le u₁.1).choose_spec.2
  have hle₂ : (pickLeaf u₁ : T) ≤ u₂.1 := hl ▸ (T.exists_leaf_le u₂.1).choose_spec.2
  have hc : T u₁.1 = T u₂.1 := u₁.2.trans u₂.2.symm
  rcases T.totalOrder_above hle₁ hle₂ with h12 | h21
  · exact eq_of_le_of_not_lt h12 fun hlt ↦ (T.strictMono_of_le hlt).ne hc
  · exact (eq_of_le_of_not_lt h21 fun hlt ↦ (T.strictMono_of_le hlt).ne hc.symm).symm

/-- Every fiber `α ⁻¹' {w}` of a continuous height-shifting map `α : C(T, T')`
(`T' (α x) = T x + δ`) between cellular merge trees is finite. -/
theorem finite_fiber_of_shift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (hshift : ∀ x : T, T' (α x) = T x + δ) (w : T') : (α ⁻¹' {w}).Finite :=
  (finite_levelSet T (T' w - δ)).subset fun x hx ↦ by
    have h := hshift x; rw [show α x = w from hx] at h; change T x = T' w - δ; linarith

/-- Any continuous map `α : C(T, T')` shifting heights by `δ` (`T' (α x) = T x + δ`) is monotone
with respect to the ancestor partial orders on `T` and `T'`. -/
theorem monotone_of_shift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (hshift : ∀ x : T, T' (α x) = T x + δ) : Monotone α := fun u v huv ↦ by
  rcases (T.le_iff u v).mp huv with rfl | ⟨γ, hγ⟩
  · exact le_rfl
  · refine (T'.le_iff (α u) (α v)).mpr (Or.inr ⟨γ.map α.continuous, fun s t hst ↦ ?_⟩)
    change T' (α (γ s)) < T' (α (γ t)); rw [hshift (γ s), hshift (γ t)]; linarith [hγ hst]

private lemma map_iShift_of_shift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (hshift : ∀ x : T, T' (α x) = T x + δ) {t : ℝ} (ht : 0 ≤ t) (u : T) :
    α (T.iShift t ht u) = T'.iShift t ht (α u) :=
  (T'.iShift_eq_of_le ht (monotone_of_shift hshift (T.le_iShift t ht u))
    (by rw [hshift, T.toFun_iShift, hshift]; ring)).symm

/-- For any continuous height-shifting map `α : C(T, T')` (`T' (α x) = T x + δ`), its image
`Set.range α` is upward-closed in the ancestor order on `T'`. -/
theorem mem_range_of_le_of_shift {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (hshift : ∀ x : T, T' (α x) = T x + δ) {y z : T'}
    (hy : y ∈ Set.range α) (hyz : y ≤ z) : z ∈ Set.range α := by
  obtain ⟨u, rfl⟩ := hy
  have ht : 0 ≤ T' z - T' (α u) := sub_nonneg.mpr (T'.monotone_toFun hyz)
  exact ⟨T.iShift (T' z - T' (α u)) ht u,
    (map_iShift_of_shift hshift ht u).trans (T'.iShift_eq_of_le ht hyz (by ring))⟩

private lemma lcaFinset_fiber_le_of_pairwise {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (hshift : ∀ x : T, T' (α x) = T x + δ)
    (hlca : ∀ w ∈ Set.range α, ∀ u v : T, α u = w → α v = w → T (T.lca u v) - T u ≤ 2 * δ)
    (w : T') (hw : w ∈ Set.range α) (hfin : (α ⁻¹' {w}).Finite)
    (hne : hfin.toFinset.Nonempty) :
    ∀ u ∈ α ⁻¹' {w}, T (T.lcaFinset hfin.toFinset hne) - T u ≤ 2 * δ := by
  classical
  intro u hu; have ⟨u₀, hu₀S⟩ := hne
  have hu₀ : α u₀ = w := hfin.mem_toFinset.mp hu₀S
  have hu_eq : α u = w := hu
  have hTu : T u = T u₀ := by linarith [hshift u, hshift u₀, congrArg T' (hu_eq.trans hu₀.symm)]
  obtain ⟨z_max, hz_mem, hz_max⟩ :=
    Finset.exists_max_image (hfin.toFinset.image (T.lca u₀)) T (hne.image _)
  obtain ⟨v, hvS, hv_eq⟩ := Finset.mem_image.mp hz_mem
  have hv : α v = w := hfin.mem_toFinset.mp hvS
  have hlca_le : T.lcaFinset hfin.toFinset hne ≤ T.lca u₀ v := by
    refine (T.lcaFinset_spec hfin.toFinset hne).2 (T.lca u₀ v) fun x hxS ↦ ?_
    rcases T.totalOrder_above (T.le_lca_left u₀ x) (T.le_lca_left u₀ v) with hxv | hvx
    · exact (T.le_lca_right u₀ x).trans hxv
    · have hTx : T (T.lca u₀ x) ≤ T (T.lca u₀ v) :=
        hv_eq ▸ hz_max _ (Finset.mem_image_of_mem _ hxS)
      have heq : T.lca u₀ v = T.lca u₀ x :=
        eq_of_le_of_not_lt hvx fun hlt ↦ (not_lt_of_ge hTx) (T.strictMono_of_le hlt)
      exact heq ▸ T.le_lca_right u₀ x
  linarith [T.monotone_toFun hlca_le, hlca w hw u₀ v hu₀ hv]

private lemma exists_range_le_of_downward {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')}
    (h0 : 0 ≤ δ) (hshift : ∀ x : T, T' (α x) = T x + δ)
    (hdown : ∀ w : T', w ∉ Set.range α → ∀ x' : T', x' ≤ w → T' w - T' x' ≤ 2 * δ)
    (x' : T') : ∃ z ∈ Set.range α, x' ≤ z ∧ T' z - T' x' ≤ 2 * δ := by
  let u₀ : T := MergeTreeSpace.toTree T.root
  let z₀ : T' := T'.lca x' (α u₀)
  have hz₀_mem : z₀ ∈ Set.range α :=
    mem_range_of_le_of_shift hshift ⟨u₀, rfl⟩ (T'.le_lca_right x' (α u₀))
  have hx'z₀ : x' ≤ z₀ := T'.le_lca_left x' (α u₀)
  let R : ℝ := T' z₀ - T' x'
  have hR : 0 ≤ R := sub_nonneg.mpr (T'.monotone_toFun hx'z₀)
  let φ : ℝ → T' := fun t ↦ T'.iShift (max t 0) (le_max_right t 0) x'
  have hφ_cont : Continuous φ := T'.continuous_iShift.comp
    (((continuous_id.max continuous_const).subtype_mk fun t ↦ le_max_right t 0).prodMk
      continuous_const)
  let C : Set T' := α '' {u : T | T u ≤ T' z₀ - δ}
  have hC_closed : IsClosed C := ((T.isCompact_sublevel (T' z₀ - δ)).image α.continuous).isClosed
  let K : Set ℝ := Set.Icc 0 R ∩ φ ⁻¹' C
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (hC_closed.preimage hφ_cont)) Set.inter_subset_left
  have hφR : φ R = z₀ := T'.iShift_eq_of_le (le_max_right R 0) hx'z₀
    (by rw [max_eq_left hR]; dsimp [R]; ring)
  have hz₀C : z₀ ∈ C := let ⟨u, hu⟩ := hz₀_mem
    ⟨u, by have h := hshift u; rw [hu] at h; change T u ≤ T' z₀ - δ; linarith, hu⟩
  have hK_nonempty : K.Nonempty := ⟨R, ⟨hR, le_rfl⟩, by rw [Set.mem_preimage, hφR]; exact hz₀C⟩
  obtain ⟨t₀, ⟨⟨ht₀_nonneg, ht₀R⟩, ht₀C⟩, ht₀_min⟩ := hK_compact.exists_isLeast hK_nonempty
  have hφt₀ : φ t₀ = T'.iShift t₀ ht₀_nonneg x' := T'.iShift_eq_of_le (le_max_right t₀ 0)
    (T'.le_iShift t₀ ht₀_nonneg x') (by rw [T'.toFun_iShift, max_eq_left ht₀_nonneg])
  obtain ⟨u_t, -, hu_t⟩ := ht₀C
  refine ⟨T'.iShift t₀ ht₀_nonneg x', ⟨u_t, hu_t.trans hφt₀⟩, T'.le_iShift t₀ ht₀_nonneg x', ?_⟩
  rw [T'.toFun_iShift]; suffices t₀ ≤ 2 * δ by linarith
  by_contra hgt; push Not at hgt
  let s : ℝ := (2 * δ + t₀) / 2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsR : s ≤ R := by dsimp [s]; linarith
  have hs_lt : s < t₀ := by dsimp [s]; linarith
  let w_s : T' := T'.iShift s hs0 x'
  have hw_s_not : w_s ∉ Set.range α := fun ⟨u, hu⟩ ↦ by
    have hφs : φ s = w_s := T'.iShift_eq_of_le (le_max_right s 0) (T'.le_iShift s hs0 x')
      (by rw [T'.toFun_iShift, max_eq_left hs0])
    refine (ht₀_min ⟨⟨hs0, hsR⟩, u, ?_, hu.trans hφs.symm⟩).not_gt hs_lt
    have h1 := hshift u; rw [hu, T'.toFun_iShift] at h1
    change T u ≤ T' z₀ - δ; dsimp [R] at hsR; linarith
  have hbound := hdown w_s hw_s_not x' (T'.le_iShift s hs0 x')
  rw [T'.toFun_iShift] at hbound; dsimp [s] at hbound; linarith

/-- Equivalence between `MergeTree.IsGoodMap` and the finite-fiber `lcaFinset` plus downward
complement characterization of a `δ`-good map (`0 ≤ δ` explicit). -/
theorem isGoodMap_iff_paper {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : MergeTree V₁) (T' : MergeTree V₂) (δ : ℝ) (α : C(T, T')) :
    T.IsGoodMap T' δ α ↔
      0 ≤ δ ∧ (∀ x : T, T' (α x) = T x + δ) ∧
      (∀ w ∈ Set.range α, ∀ (hfin : (α ⁻¹' {w}).Finite) (hne : hfin.toFinset.Nonempty),
        ∀ u ∈ α ⁻¹' {w}, T (T.lcaFinset hfin.toFinset hne) - T u ≤ 2 * δ) ∧
      (∀ w : T', w ∉ Set.range α → ∀ x' : T', x' ≤ w → T' w - T' x' ≤ 2 * δ) := by
  rw [MergeTree.isGoodMap_iff]
  refine ⟨fun ⟨h0, hshift, hlca, hnot⟩ ↦
    ⟨h0, hshift, lcaFinset_fiber_le_of_pairwise hshift hlca, fun w hw x' hxw ↦ ?_⟩,
    fun ⟨h0, hshift, hlcaFin, hdown⟩ ↦ ⟨h0, hshift, fun w hw u v hu hv ↦ ?_,
      fun x' _ ↦ exists_range_le_of_downward h0 hshift hdown x'⟩⟩
  · obtain ⟨z, hz_mem, hxz, hTz⟩ := hnot x' fun hx' ↦ hw (mem_range_of_le_of_shift hshift hx' hxw)
    rcases T'.totalOrder_above hxw hxz with hwz | hzw
    · linarith [T'.monotone_toFun hwz]
    · exact absurd (mem_range_of_le_of_shift hshift hz_mem hzw) hw
  · have hfin := finite_fiber_of_shift hshift w
    have huS : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr hu
    have hvS : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hv
    let hne : hfin.toFinset.Nonempty := ⟨u, huS⟩
    linarith [T.monotone_toFun (T.lca_le ((T.lcaFinset_spec hfin.toFinset hne).1 u huS)
      ((T.lcaFinset_spec hfin.toFinset hne).1 v hvS)), hlcaFin w hw hfin hne u hu]

/-- Three-condition characterization of `MergeTree.IsGoodMap` without assuming `0 ≤ δ` a priori:
nonemptiness of `T` and the fiber `lcaFinset` bound automatically force `0 ≤ δ`. -/
theorem isGoodMap_iff_paper_conds {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : MergeTree V₁) (T' : MergeTree V₂) (δ : ℝ) (α : C(T, T')) :
    T.IsGoodMap T' δ α ↔
      (∀ x : T, T' (α x) = T x + δ) ∧
      (∀ w ∈ Set.range α, ∀ (hfin : (α ⁻¹' {w}).Finite) (hne : hfin.toFinset.Nonempty),
        ∀ u ∈ α ⁻¹' {w}, T (T.lcaFinset hfin.toFinset hne) - T u ≤ 2 * δ) ∧
      (∀ w : T', w ∉ Set.range α → ∀ x' : T', x' ≤ w → T' w - T' x' ≤ 2 * δ) := by
  rw [isGoodMap_iff_paper]
  refine ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨hshift, hlcaFin, hdown⟩ ↦
    ⟨?_, hshift, hlcaFin, hdown⟩⟩
  let u₀ : T := MergeTreeSpace.toTree T.root
  have hfin := finite_fiber_of_shift hshift (α u₀)
  have hu₀S : u₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr rfl
  let hne : hfin.toFinset.Nonempty := ⟨u₀, hu₀S⟩
  linarith [T.monotone_toFun ((T.lcaFinset_spec hfin.toFinset hne).1 u₀ hu₀S),
    hlcaFin (α u₀) ⟨u₀, rfl⟩ hfin hne u₀ rfl]

/-- If `(α, β)` is a `δ`-interleaving between `T` and `T'`, then `α` is a `δ`-good map. -/
theorem goodMap_of_interleaving {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T : MergeTree V₁} {T' : MergeTree V₂} {δ : ℝ} {α : C(T, T')} {β : C(T', T)}
    (h : T.IsInterleaving T' δ α β) : T.IsGoodMap T' δ α :=
  h.isGoodMap_fwd

/-- The interleaving distance `T.interleavingDist T'` is the minimum (`IsLeast`) of all
parameters `δ` admitting a `δ`-good map from `T` to `T'`. -/
theorem isLeast_interleavingDist_isGoodMap {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T : MergeTree V₁) (T' : MergeTree V₂) :
    IsLeast {δ : ℝ | ∃ α : C(T, T'), T.IsGoodMap T' δ α} (T.interleavingDist T') := by
  refine ⟨let ⟨α, _, h⟩ := T.exists_isInterleaving_of_interleavingDist T'; ⟨α, h.isGoodMap_fwd⟩,
    fun δ ⟨α, hα⟩ ↦ ?_⟩
  obtain ⟨L₁, L₂, hT₁, hT₂, hLdist⟩ := MergeTree.exists_labeled_of_isGoodMap T T' hα
  have hdist := L₁.interleavingDist_le_labeledInterleavingDist L₂
  rw [hT₁, hT₂] at hdist; exact hdist.trans hLdist

end LabeledAndGoodMaps

end Papers.arxiv_2509_02755
