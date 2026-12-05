module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.LittleLipschitzSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sector and Singleton Bases and Dense Subspaces of `LittleLipschitzSpace` and `C₀(V, ℂ)`

Formalized under standard Lean axioms for `arXiv:2505.02397` (§2, ll. 246–286; §3, l. 624).

## Main declarations

- `Papers.arxiv_2505_02397.sectorIndicatorFun`, `Papers.arxiv_2505_02397.sectorIndicatorLip`,
  `Papers.arxiv_2505_02397.partialVec`, `Papers.arxiv_2505_02397.singletonIndicatorFun`,
  `Papers.arxiv_2505_02397.singletonIndicatorLip`: indicators `χ_{S_w}`, `∂^{(w)}`, `χ_{\{w\}}`.
- `Papers.arxiv_2505_02397.c00Submodule`, `Papers.arxiv_2505_02397.sigma00Submodule`,
  `Papers.arxiv_2505_02397.suppHeight`, `Papers.arxiv_2505_02397.mem_c00Submodule_iff`,
  `Papers.arxiv_2505_02397.mem_c00Submodule_iff_bddAbove`,
  `Papers.arxiv_2505_02397.mem_sigma00Submodule_iff`,
  `Papers.arxiv_2505_02397.mem_sigma00Submodule_hasse_nat_iff`: subspaces `c_{00}(T)`,
  `Σ_{00}(T)`, support height `|supp(x)|`, and support/path-sum characterizations.
- `Papers.arxiv_2505_02397.dense_c00Submodule`,
  `Papers.arxiv_2505_02397.dense_sigma00Submodule`,
  `Papers.arxiv_2505_02397.dense_span_sectorIndicatorLip`,
  `Papers.arxiv_2505_02397.dense_span_singletonIndicatorLip`: density in `C₀(V, ℂ)` and
  `LittleLipschitzSpace hG o`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
- Section 2 (`\label{Sec_2:preliminar}`, lines 246–286) and Section 3 (`\label{The:NN_0}`, l. 624).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology
open scoped ZeroAtInfty

section IndicatorBasis

variable {V : Type*} {G : SimpleGraph V}

/-- Indicator function `χ_{S_w} : V → ℂ` of the sector below `w` in `(G, o)`. -/
def sectorIndicatorFun (hG : G.IsTree) (o w : V) : V → ℂ := Set.indicator (hG.sector o w) 1

theorem sectorIndicatorFun_def (hG : G.IsTree) (o w : V) :
    sectorIndicatorFun hG o w = Set.indicator (hG.sector o w) 1 := (rfl)

@[simp] theorem sectorIndicatorFun_apply (hG : G.IsTree) (o w v : V) :
    sectorIndicatorFun hG o w v = Set.indicator (hG.sector o w) (fun _ ↦ (1 : ℂ)) v := (rfl)

private lemma norm_indicator_singleton_le_one (w v : V) :
    ‖Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v‖ ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs <;> simp

/-- The sector indicator `χ_{S_w}` belongs to `LittleLipschitzSpace hG o`. -/
def sectorIndicatorLip (hG : G.IsTree) (o w : V) : LittleLipschitzSpace hG o where
  toFun := sectorIndicatorFun hG o w
  bddAbove_diff' := ⟨1, by
    rintro _ ⟨⟨v, hv⟩, rfl⟩; dsimp only
    rw [sectorIndicatorFun_apply, sectorIndicatorFun_apply, indicator_sector_sub_treeParent hG hv w]
    exact norm_indicator_singleton_le_one w v⟩
  tendsto_diff' := tendsto_const_nhds.congr' <|
    Filter.eventually_comap.mpr <| Filter.mem_atTop_sets.mpr
      ⟨G.vertexLength o w + 1, fun _ hn v hv_len ↦ by
        dsimp only
        have hvo : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv_len; omega
        rw [sectorIndicatorFun_apply, sectorIndicatorFun_apply,
          indicator_sector_sub_treeParent hG hvo w,
          Set.indicator_of_notMem (by rintro rfl; omega : v ∉ ({w} : Set V)), norm_zero]⟩

@[simp] theorem sectorIndicatorLip_apply (hG : G.IsTree) (o w v : V) :
    sectorIndicatorLip hG o w v = sectorIndicatorFun hG o w v := (rfl)

/-- Applying `diffMap` to `sectorIndicatorLip hG o w` yields the indicator of `{w}`. -/
theorem diffMap_sectorIndicatorLip (hG : G.IsTree) (o w v : V) :
    diffMap hG o (sectorIndicatorLip hG o w) v =
      Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v := by
  by_cases hv : v = o
  · subst hv; rw [diffMap_root]; exact indicator_sector_root hG v w
  · rw [diffMap_ne_root hG o _ hv]; exact indicator_sector_sub_treeParent hG hv w

/-- Under `littleLipschitzEquivC0`, the sector indicator `χ_{S_w}` maps to `e^{(w)}`. -/
theorem littleLipschitzEquivC0_sectorIndicatorLip [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree) (o w : V) :
    littleLipschitzEquivC0 hG o (sectorIndicatorLip hG o w) =
      ZeroAtInftyContinuousMap.single w (1 : ℂ) := by
  ext v; rw [littleLipschitzEquivC0_apply, diffMap_sectorIndicatorLip,
    ZeroAtInftyContinuousMap.single_apply]; by_cases h : v = w <;> simp [h]

/-- Under `(littleLipschitzEquivC0 hG o).symm`, `e^{(w)}` maps to `χ_{S_w}`. -/
theorem littleLipschitzEquivC0_symm_single [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree) (o w : V) :
    (littleLipschitzEquivC0 hG o).symm (ZeroAtInftyContinuousMap.single w (1 : ℂ)) =
      sectorIndicatorLip hG o w :=
  (littleLipschitzEquivC0 hG o).symm_apply_eq.mpr
    (littleLipschitzEquivC0_sectorIndicatorLip hG o w).symm

/-- The vector `∂^{(w)} := e^{(w)} - ∑ u ∈ childrenFinset o w, e^{(u)}` in `C₀(V, ℂ)`. -/
def partialVec [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o w : V) : C₀(V, ℂ) :=
  let _ := Classical.decEq V
  ZeroAtInftyContinuousMap.single w (1 : ℂ) -
    ∑ u ∈ hG.childrenFinset o w, ZeroAtInftyContinuousMap.single u (1 : ℂ)

/-- Explicit formula for `partialVec` when `[DecidableEq V]` is available. -/
theorem partialVec_eq [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) (o w : V) :
    partialVec hG o w = ZeroAtInftyContinuousMap.single w (1 : ℂ) -
      ∑ u ∈ hG.childrenFinset o w, ZeroAtInftyContinuousMap.single u (1 : ℂ) := by
  ext v; dsimp [partialVec]
  simp only [FunLike.coe_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply,
    ZeroAtInftyContinuousMap.single_apply]
  congr 1
  · split_ifs <;> simp_all
  · exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp_all

/-- Coordinatewise evaluation of `partialVec hG o w`. -/
theorem partialVec_apply [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o w v : V) :
    partialVec hG o w v = Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v -
      ∑ u ∈ hG.childrenFinset o w, Set.indicator ({u} : Set V) (fun _ ↦ (1 : ℂ)) v := by
  classical
  rw [partialVec_eq]; simp only [FunLike.coe_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.coe_sum,
    Finset.sum_apply, ZeroAtInftyContinuousMap.single_apply]; congr 1

/-- Indicator function `χ_{\{w\}} : V → ℂ` of a singleton vertex `{w}`. -/
def singletonIndicatorFun (w : V) : V → ℂ := Set.indicator {w} 1

theorem singletonIndicatorFun_def (w : V) : singletonIndicatorFun w = Set.indicator {w} 1 := (rfl)

@[simp] theorem singletonIndicatorFun_apply (w v : V) :
    singletonIndicatorFun w v = Set.indicator ({w} : Set V) (fun _ ↦ (1 : ℂ)) v := (rfl)

/-- The singleton indicator `χ_{\{w\}}` belongs to `LittleLipschitzSpace hG o`. -/
def singletonIndicatorLip (hG : G.IsTree) (o w : V) : LittleLipschitzSpace hG o where
  toFun := singletonIndicatorFun w
  bddAbove_diff' := ⟨2, by
    rintro _ ⟨⟨v, _⟩, rfl⟩; dsimp only
    exact (norm_sub_le _ _).trans ((add_le_add (norm_indicator_singleton_le_one w v)
      (norm_indicator_singleton_le_one w (hG.treeParent o v))).trans_eq (by norm_num))⟩
  tendsto_diff' := tendsto_const_nhds.congr' <|
    Filter.eventually_comap.mpr <| Filter.mem_atTop_sets.mpr
      ⟨G.vertexLength o w + 2, fun _ hn v hv_len ↦ by
        dsimp only
        have hvo : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv_len; omega
        have hp : hG.treeParent o v ∉ ({w} : Set V) := fun h ↦ by
          rw [Set.mem_singleton_iff] at h
          have := hG.vertexLength_treeParent_add_one hvo; rw [h] at this; omega
        rw [singletonIndicatorFun_apply, singletonIndicatorFun_apply,
          Set.indicator_of_notMem (by rintro rfl; omega : v ∉ ({w} : Set V)),
          Set.indicator_of_notMem hp, sub_self, norm_zero]⟩

@[simp] theorem singletonIndicatorLip_apply (hG : G.IsTree) (o w v : V) :
    singletonIndicatorLip hG o w v = singletonIndicatorFun w v := (rfl)

/-- Under `littleLipschitzEquivC0`, the singleton indicator `χ_{\{w\}}` maps to `∂^{(w)}`. -/
theorem littleLipschitzEquivC0_singletonIndicatorLip [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o w : V) :
    littleLipschitzEquivC0 hG o (singletonIndicatorLip hG o w) = partialVec hG o w := by
  ext v; rw [littleLipschitzEquivC0_apply, partialVec_apply]
  by_cases hv : v = o
  · subst hv; rw [diffMap_root]; exact indicator_singleton_root hG v w
  · rw [diffMap_ne_root hG o _ hv]; exact indicator_singleton_sub_treeParent hG hv w

/-- Under `(littleLipschitzEquivC0 hG o).symm`, `∂^{(w)}` maps to `χ_{\{w\}}`. -/
theorem littleLipschitzEquivC0_symm_partialVec [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o w : V) :
    (littleLipschitzEquivC0 hG o).symm (partialVec hG o w) = singletonIndicatorLip hG o w :=
  (littleLipschitzEquivC0 hG o).symm_apply_eq.mpr
    (littleLipschitzEquivC0_singletonIndicatorLip hG o w).symm

end IndicatorBasis

section SubspacesAndSupport

variable {V : Type*} {G : SimpleGraph V}

/-- The finitely supported subspace `c_{00}(V) := span { e^{(w)} | w ∈ V }` of `C₀(V, ℂ)`. -/
def c00Submodule (V : Type*) [TopologicalSpace V] [DiscreteTopology V] : Submodule ℂ C₀(V, ℂ) :=
  let _ := Classical.decEq V
  Submodule.span ℂ (Set.range fun w : V ↦ ZeroAtInftyContinuousMap.single w (1 : ℂ))

/-- Span formula for `c00Submodule V` when `[DecidableEq V]` is available. -/
theorem c00Submodule_eq_span (V : Type*) [TopologicalSpace V] [DiscreteTopology V]
    [DecidableEq V] :
    c00Submodule V =
      Submodule.span ℂ (Set.range fun w : V ↦ ZeroAtInftyContinuousMap.single w (1 : ℂ)) := by
  rw [c00Submodule]; congr 1; ext x; simp only [Set.mem_range]
  constructor <;> rintro ⟨w, rfl⟩ <;> exact ⟨w, by
    ext v; simp only [ZeroAtInftyContinuousMap.single_apply]; split_ifs <;> simp_all⟩

/-- Every coordinate vector `single w c` belongs to `c00Submodule V`. -/
theorem single_mem_c00Submodule [TopologicalSpace V] [DiscreteTopology V] [DecidableEq V]
    (w : V) (c : ℂ) : ZeroAtInftyContinuousMap.single w c ∈ c00Submodule V := by
  rw [c00Submodule_eq_span, ← ZeroAtInftyContinuousMap.smul_single_one]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨w, rfl⟩)

/-- The linear subspace `Σ_{00}(T) := span { ∂^{(w)} | w ∈ V }` of `C₀(V, ℂ)`. -/
def sigma00Submodule [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) : Submodule ℂ C₀(V, ℂ) :=
  Submodule.span ℂ (Set.range fun w : V ↦ partialVec hG o w)

theorem sigma00Submodule_def [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) :
    sigma00Submodule hG o = Submodule.span ℂ (Set.range fun w : V ↦ partialVec hG o w) := (rfl)

/-- Every vector `partialVec hG o w` belongs to `sigma00Submodule hG o`. -/
theorem partialVec_mem_sigma00Submodule [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o w : V) :
    partialVec hG o w ∈ sigma00Submodule hG o := Submodule.subset_span ⟨w, rfl⟩

/-- `sigma00Submodule hG o` is contained in `c00Submodule V`. -/
theorem sigma00Submodule_le_c00Submodule [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o : V) : sigma00Submodule hG o ≤ c00Submodule V := by
  classical
  rw [sigma00Submodule_def, Submodule.span_le]; rintro _ ⟨w, rfl⟩; dsimp only
  rw [SetLike.mem_coe, partialVec_eq]; exact Submodule.sub_mem _ (single_mem_c00Submodule w 1)
    (Submodule.sum_mem _ fun u _ ↦ single_mem_c00Submodule u 1)

/-- Support height `|supp(x)| := sup { |v| | x v ≠ 0 }` (`0` if empty or unbounded). -/
def suppHeight (G : SimpleGraph V) (o : V) (x : V → ℂ) : ℕ :=
  sSup ((G.vertexLength o) '' Function.support x)

theorem suppHeight_def (G : SimpleGraph V) (o : V) (x : V → ℂ) :
    suppHeight G o x = sSup ((G.vertexLength o) '' Function.support x) := (rfl)

@[simp] theorem suppHeight_zero (G : SimpleGraph V) (o : V) :
    suppHeight G o 0 = 0 := by simp [suppHeight_def]

/-- Bounded-height supports satisfy `|v| ≤ suppHeight G o x` for `v ∈ support x`. -/
theorem vertexLength_le_suppHeight {o : V} {x : V → ℂ}
    (hbdd : BddAbove ((G.vertexLength o) '' Function.support x))
    {v : V} (hv : v ∈ Function.support x) : G.vertexLength o v ≤ suppHeight G o x :=
  le_csSup hbdd ⟨v, hv, rfl⟩

/-- Vertices deeper than `suppHeight G o x` lie outside bounded-height supports. -/
theorem eq_zero_of_suppHeight_lt {o : V} {x : V → ℂ}
    (hbdd : BddAbove ((G.vertexLength o) '' Function.support x))
    {v : V} (hv : suppHeight G o x < G.vertexLength o v) : x v = 0 := by
  by_contra hne; exact (not_le_of_gt hv) (vertexLength_le_suppHeight hbdd hne)

/-- Membership in `c00Submodule V` is equivalent to having finite support. -/
theorem mem_c00Submodule_iff [TopologicalSpace V] [DiscreteTopology V] (x : C₀(V, ℂ)) :
    x ∈ c00Submodule V ↔ (Function.support x).Finite := by
  classical
  constructor
  · intro hx; rw [c00Submodule_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy; exact (Set.finite_singleton w).subset fun v hv ↦ by
        by_contra hvw; exact hv (ZeroAtInftyContinuousMap.single_eq_of_ne hvw 1)
    | zero => simp
    | add y z _ _ hy hz => exact (hy.union hz).subset (Function.support_add y z)
    | smul c y _ hy => exact hy.subset (Function.support_const_smul_subset c y)
  · intro hfin
    rw [show x = ∑ w ∈ hfin.toFinset, x w • ZeroAtInftyContinuousMap.single w (1 : ℂ) by
      ext v; simp only [ZeroAtInftyContinuousMap.smul_single_one,
        ZeroAtInftyContinuousMap.sum_single_apply, Set.Finite.mem_toFinset, Function.mem_support]
      split_ifs with hv <;> [rfl; exact not_not.mp hv]]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (single_mem_c00Submodule w 1)

/-- In a locally finite tree, `x ∈ c00Submodule V ↔ BddAbove (vertexLength o '' support x)`. -/
theorem mem_c00Submodule_iff_bddAbove [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (x : C₀(V, ℂ)) :
    x ∈ c00Submodule V ↔ BddAbove ((G.vertexLength o) '' Function.support x) := by
  rw [mem_c00Submodule_iff]
  exact ⟨fun h ↦ (h.image (G.vertexLength o)).bddAbove,
    fun ⟨N, hN⟩ ↦ (hG.finite_vertexLength_le o N).subset fun v hv ↦ hN ⟨v, hv, rfl⟩⟩

/-- `x ∈ sigma00Submodule hG o` iff `antidiffMap hG o x` has finite support. -/
theorem mem_sigma00Submodule_iff_finite_support_antidiffMap [TopologicalSpace V]
    [DiscreteTopology V] [G.LocallyFinite] (hG : G.IsTree) (o : V) (x : C₀(V, ℂ)) :
    x ∈ sigma00Submodule hG o ↔ (Function.support (antidiffMap hG o x)).Finite := by
  classical
  constructor
  · intro hx; rw [sigma00Submodule_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [show antidiffMap hG o (partialVec hG o w) = singletonIndicatorFun w by
        ext v; rw [antidiffMap_eq_sum, ← littleLipschitzEquivC0_symm_apply (hG := hG) (o := o),
          littleLipschitzEquivC0_symm_partialVec, singletonIndicatorLip_apply]]
      exact (Set.finite_singleton w).subset fun v hv ↦ by by_contra hvw; exact hv (by simp [hvw])
    | zero =>
      rw [show antidiffMap hG o ⇑(0 : C₀(V, ℂ)) = 0 by ext v; simp [antidiffMap_eq_sum],
        Function.support_zero]; exact Set.finite_empty
    | add y z _ _ hy hz =>
      rw [show antidiffMap hG o ⇑(y + z) = antidiffMap hG o y + antidiffMap hG o z by
        ext v; simp [antidiffMap_eq_sum, Finset.sum_add_distrib]]
      exact (hy.union hz).subset (Function.support_add _ _)
    | smul c y _ hy =>
      rw [show antidiffMap hG o ⇑(c • y) = c • antidiffMap hG o y by
        ext v; simp [antidiffMap_eq_sum, Finset.mul_sum]]
      exact hy.subset (Function.support_const_smul_subset c _)
  · intro hfin; let s : Finset V := hfin.toFinset
    have hpre : (littleLipschitzEquivC0 hG o).symm x =
        ∑ w ∈ s, antidiffMap hG o x w • singletonIndicatorLip hG o w := by
      ext v; change antidiffMap hG o x v = _; rw [LittleLipschitzSpace.sum_apply]
      by_cases hvs : v ∈ s
      · rw [Finset.sum_eq_single v (fun w _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hvs h)]
        simp
      · rw [show antidiffMap hG o x v = 0 by
          simpa [s, Set.Finite.mem_toFinset, Function.mem_support] using hvs]
        exact (Finset.sum_eq_zero fun w hw ↦ by simp [show v ≠ w from fun h ↦ hvs (h ▸ hw)]).symm
    rw [show x = ∑ w ∈ s, antidiffMap hG o x w • partialVec hG o w by
      simpa [map_sum, map_smul, littleLipschitzEquivC0_singletonIndicatorLip] using
        congrArg (littleLipschitzEquivC0 hG o) hpre]
    exact Submodule.sum_mem _ fun w _ ↦
      Submodule.smul_mem _ _ (partialVec_mem_sigma00Submodule hG o w)

private lemma antidiffMap_eq_zero_of_suppHeight_le [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o : V) (x : C₀(V, ℂ)) (hx : x ∈ c00Submodule V)
    (hsum : ∀ v : V, G.vertexLength o v = suppHeight G o x → antidiffMap hG o x v = 0) :
    ∀ k : ℕ, ∀ u : V, G.vertexLength o u = suppHeight G o x + k → antidiffMap hG o x u = 0 := by
  have hbdd := (mem_c00Submodule_iff_bddAbove hG o x).mp hx
  intro k; induction k with
  | zero => exact fun u hu ↦ hsum u (by simpa using hu)
  | succ k ih =>
    rintro u hu
    have hu_ne : u ≠ o := by rintro rfl; rw [vertexLength_self] at hu; omega
    have := hG.vertexLength_treeParent_add_one hu_ne
    rw [antidiffMap_eq_add_treeParent hG o x hu_ne, eq_zero_of_suppHeight_lt hbdd (by omega),
      zero_add]
    exact ih _ (by omega)

/-- Eq. L282 (antidifference form): `x ∈ Σ_{00}(T)` iff `x ∈ c_{00}(T)` and `antidiffMap hG o x`
vanishes at height `suppHeight G o x`. -/
theorem mem_sigma00Submodule_iff_antidiffMap [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] {hG : G.IsTree} {o : V} (hTree : IsPaperRootedTree G hG o)
    (x : C₀(V, ℂ)) :
    x ∈ sigma00Submodule hG o ↔
      x ∈ c00Submodule V ∧
        ∀ v : V, G.vertexLength o v = suppHeight G o x → antidiffMap hG o x v = 0 := by
  classical
  constructor
  · intro hx; refine ⟨sigma00Submodule_le_c00Submodule hG o hx, fun v hv_len ↦ ?_⟩
    have hfin := (mem_sigma00Submodule_iff_finite_support_antidiffMap hG o x).mp hx
    have hbdd := (mem_c00Submodule_iff_bddAbove hG o x).mp
      (sigma00Submodule_le_c00Submodule hG o hx)
    by_contra hfv
    obtain ⟨z, hzS, hz_max⟩ := (hfin.toFinset.filter (hG.IsAncestor o v)).exists_max_image
      (G.vertexLength o)
      ⟨v, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hfv, hG.isAncestor_refl o v⟩⟩
    obtain ⟨hz_supp, hvz⟩ := Finset.mem_filter.mp hzS
    have hfz : antidiffMap hG o x z ≠ 0 := hfin.mem_toFinset.mp hz_supp
    obtain ⟨w, hw_child⟩ := (isPaperRootedTree_iff.mp hTree) z
    have hfw : antidiffMap hG o x w = 0 := by
      by_contra hne
      have := hz_max w (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hne,
        hG.isAncestor_trans hvz hw_child.isAncestor⟩)
      have := hw_child.vertexLength_eq; omega
    have hxw : x w = -antidiffMap hG o x z := by
      have hdiff := congrFun (diffMap_antidiffMap hG o x) w
      rw [diffMap_ne_root hG o _ hw_child.ne_root, hfw,
        hG.isAncestor_treeParent_of_isChild hw_child, zero_sub] at hdiff
      exact hdiff.symm
    have := vertexLength_le_suppHeight hbdd (by rw [hxw, neg_ne_zero]; exact hfz : x w ≠ 0)
    have := hw_child.vertexLength_eq; have := hG.vertexLength_le_of_isAncestor hvz; omega
  · rintro ⟨hx, hsum⟩; rw [mem_sigma00Submodule_iff_finite_support_antidiffMap]
    refine (hG.finite_vertexLength_le o (suppHeight G o x)).subset fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hgt
    exact hu (antidiffMap_eq_zero_of_suppHeight_le hG o x hx hsum
      (G.vertexLength o u - suppHeight G o x) u (by omega))

/-- Eq. L282: `x ∈ Σ_{00}(T)` iff `x ∈ c_{00}(T)` and root-path sums vanish at height `|supp(x)|`.
-/
theorem mem_sigma00Submodule_iff [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    [DecidableEq V] {hG : G.IsTree} {o : V} (hTree : IsPaperRootedTree G hG o) (x : C₀(V, ℂ)) :
    x ∈ sigma00Submodule hG o ↔
      x ∈ c00Submodule V ∧
        ∀ v : V, G.vertexLength o v = suppHeight G o x → ∑ w ∈ hG.ancestorFinset o v, x w = 0 := by
  rw [mem_sigma00Submodule_iff_antidiffMap hTree]; simp_rw [antidiffMap_eq_sum]

/-- Every element of `c00Submodule ℕ` is summable. -/
theorem summable_of_mem_c00Submodule {x : C₀(ℕ, ℂ)} (hx : x ∈ c00Submodule ℕ) :
    Summable (x : ℕ → ℂ) :=
  summable_of_ne_finset_zero (s := ((mem_c00Submodule_iff x).mp hx).toFinset) fun _ hk ↦ by
    simpa using hk

/-- For `x ∈ c00Submodule ℕ`, `∑' k, x k` equals the sum over `Finset.range (suppHeight _ 0 x + 1)`.
-/
theorem tsum_eq_sum_range_suppHeight {x : C₀(ℕ, ℂ)} (hx : x ∈ c00Submodule ℕ) :
    ∑' k : ℕ, x k = ∑ k ∈ Finset.range (suppHeight (hasse ℕ) 0 x + 1), x k := by
  have hbdd := (mem_c00Submodule_iff_bddAbove isTree_hasse_nat 0 x).mp hx
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact eq_zero_of_suppHeight_lt hbdd (by rw [vertexLength_hasse_nat]; omega)

/-- Eq. L624 specialization for `(SimpleGraph.hasse ℕ, 0)`: `x ∈ Σ_{00}(ℕ₀)` iff `x ∈ c_{00}(ℕ₀)`
and `∑ k ∈ Finset.range (suppHeight (hasse ℕ) 0 x + 1), x k = 0`. -/
theorem mem_sigma00Submodule_hasse_nat_iff (x : C₀(ℕ, ℂ)) :
    x ∈ sigma00Submodule isTree_hasse_nat 0 ↔
      x ∈ c00Submodule ℕ ∧ ∑ k ∈ Finset.range (suppHeight (hasse ℕ) 0 x + 1), x k = 0 := by
  rw [mem_sigma00Submodule_iff isPaperRootedTree_hasse_nat]
  refine ⟨fun ⟨hx, hsum⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hsum⟩ ↦ ⟨hx, fun v hv ↦ ?_⟩⟩
  · simpa [ancestorFinset_hasse_nat] using hsum _ (vertexLength_hasse_nat _)
  · rw [vertexLength_hasse_nat] at hv; rwa [hv, ancestorFinset_hasse_nat]

/-- Infinite-sum characterization on `(SimpleGraph.hasse ℕ, 0)` (Eq. L624): `x ∈ Σ_{00}(ℕ₀)` iff
`x ∈ c_{00}(ℕ₀)` and `∑' k : ℕ, x k = 0`. -/
theorem mem_sigma00Submodule_hasse_nat_iff_tsum (x : C₀(ℕ, ℂ)) :
    x ∈ sigma00Submodule isTree_hasse_nat 0 ↔ x ∈ c00Submodule ℕ ∧ ∑' k : ℕ, x k = 0 := by
  rw [mem_sigma00Submodule_hasse_nat_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by rw [tsum_eq_sum_range_suppHeight hx, h]⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, by rw [← tsum_eq_sum_range_suppHeight hx, h]⟩⟩

end SubspacesAndSupport

section Density

variable {V : Type*} {G : SimpleGraph V}

/-- `c00Submodule V` is dense in `C₀(V, ℂ)`. -/
theorem dense_c00Submodule (V : Type*) [TopologicalSpace V] [DiscreteTopology V] :
    Dense (c00Submodule V : Set C₀(V, ℂ)) := by
  classical
  rw [c00Submodule_eq_span]; exact ZeroAtInftyContinuousMap.dense_span_single_one

private noncomputable def cutoffWeight (N m k : ℕ) : ℝ :=
  if k ≤ N then 1 else if k ≤ N + m + 1 then 1 - ((k - N : ℕ) : ℝ) / ((m : ℝ) + 1) else 0

private lemma cutoffWeight_eq_one {N m k : ℕ} (hk : k ≤ N) : cutoffWeight N m k = 1 := by
  simp [cutoffWeight, hk]

private lemma cutoffWeight_eq_zero {N m k : ℕ} (hk : N + m + 1 ≤ k) : cutoffWeight N m k = 0 := by
  unfold cutoffWeight; split_ifs
  · omega
  · simp [show k - N = m + 1 by omega, div_self (by positivity : (m : ℝ) + 1 ≠ 0)]
  · rfl

private lemma abs_cutoffWeight_succ_sub (N m k : ℕ) :
    |cutoffWeight N m (k + 1) - cutoffWeight N m k| ≤ 1 / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rcases le_or_gt (k + 1) N with h1 | h1
  · rw [cutoffWeight_eq_one h1, cutoffWeight_eq_one (by omega), sub_self, abs_zero]; positivity
  · rcases le_or_gt (k + 1) (N + m + 1) with h2 | h2
    · have hsub_eq : ∀ {j}, N ≤ j → j ≤ N + m + 1 →
          cutoffWeight N m j = 1 - ((j - N : ℕ) : ℝ) / ((m : ℝ) + 1) := fun {j} hj1 hj2 ↦ by
        unfold cutoffWeight; split_ifs with h1
        · rw [show j = N by omega]; simp
        · rfl
      rw [hsub_eq (by omega) h2, hsub_eq (by omega) (by omega), show
          (1 - ((k + 1 - N : ℕ) : ℝ) / ((m : ℝ) + 1)) -
            (1 - ((k - N : ℕ) : ℝ) / ((m : ℝ) + 1)) = -(1 / ((m : ℝ) + 1)) by
          rw [show k + 1 - N = k - N + 1 by omega, Nat.cast_add, Nat.cast_one]; ring,
        abs_neg, abs_of_pos (div_pos one_pos hm_pos)]
    · rw [cutoffWeight_eq_zero (by omega), cutoffWeight_eq_zero (by omega), sub_self, abs_zero]
      positivity

/-- Density of `sigma00Submodule hG o` in `C₀(V, ℂ)` for locally finite `(G, o)`. -/
theorem dense_sigma00Submodule [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) : Dense (sigma00Submodule hG o : Set C₀(V, ℂ)) := by
  classical
  suffices hsub : (c00Submodule V : Set C₀(V, ℂ)) ⊆
      closure (sigma00Submodule hG o : Set C₀(V, ℂ)) from
    dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset
      ((dense_c00Submodule V).closure_eq ▸ closure_minimal hsub isClosed_closure))
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  have hx_fin := (mem_c00Submodule_iff x).mp hx
  have hbdd := (mem_c00Submodule_iff_bddAbove hG o x).mp hx
  let s : Finset V := hx_fin.toFinset; let C : ℝ := ∑ w ∈ s, ‖x w‖
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbound : ∀ v : V, ‖antidiffMap hG o x v‖ ≤ C := fun v ↦ by
    rw [antidiffMap_eq_sum, show ∑ w ∈ hG.ancestorFinset o v, x w =
        ∑ w ∈ hG.ancestorFinset o v ∩ s, x w from
      (Finset.sum_subset Finset.inter_subset_left fun w _ hw ↦ by
        by_contra hxw; exact hw (Finset.mem_inter.mpr ⟨‹_›, hx_fin.mem_toFinset.mpr hxw⟩)).symm]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
  have hdenom : 0 < 1 + C := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hC_nonneg)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hε hdenom)
  let N : ℕ := suppHeight G o x + 1
  let f : V → ℂ := fun z ↦ cutoffWeight N m (G.vertexLength o z) • antidiffMap hG o x z
  have hdiff_supp : (Function.support (diffMap hG o f)).Finite := by
    refine (hG.finite_vertexLength_le o (N + m + 2)).subset fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hgt
    have hz_ne : z ≠ o := by rintro rfl; rw [vertexLength_self] at hgt; omega
    have := hG.vertexLength_treeParent_add_one hz_ne
    apply hz; rw [diffMap_ne_root hG o f hz_ne]
    simp [f, cutoffWeight_eq_zero (N := N) (m := m) (k := G.vertexLength o z) (by omega),
      cutoffWeight_eq_zero (N := N) (m := m) (k := G.vertexLength o (hG.treeParent o z))
        (by omega)]
  let xm : C₀(V, ℂ) := ZeroAtInftyContinuousMap.mkOfDiscrete (diffMap hG o f)
    (tendsto_const_nhds.congr' ((Filter.eventually_cofinite.mpr hdiff_supp).mono fun _ h ↦ h.symm))
  refine ⟨xm, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_sigma00Submodule_iff_finite_support_antidiffMap,
      show antidiffMap hG o xm = f by
        ext z; rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
        exact congrFun (antidiffMap_diffMap _ _ _) z]
    refine (hG.finite_vertexLength_le o (N + m + 1)).subset fun z hz ↦ ?_
    rw [Set.mem_ofPred_eq]; by_contra hgt
    have hc := cutoffWeight_eq_zero (N := N) (m := m) (k := G.vertexLength o z) (by omega)
    exact hz (by simp [f, hc])
  · have hnorm_le : ‖xm - x‖ ≤ (1 / ((m : ℝ) + 1)) * C := by
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun z ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      by_cases hle : G.vertexLength o z ≤ N
      · rw [show diffMap hG o f z - x z = 0 by
          by_cases hzo : z = o
          · subst hzo; simp [f, cutoffWeight_eq_one (Nat.zero_le _)]
          · have := hG.vertexLength_treeParent_add_one hzo
            rw [diffMap_ne_root hG o f hzo]; dsimp only [f]
            rw [cutoffWeight_eq_one hle, cutoffWeight_eq_one (N := N) (m := m) (by omega),
              one_smul, one_smul, ← diffMap_ne_root hG o _ hzo, diffMap_antidiffMap, sub_self],
          norm_zero]; positivity
      · have hz_ne : z ≠ o := by rintro rfl; rw [vertexLength_self] at hle; omega
        have hxz : x z = 0 := eq_zero_of_suppHeight_lt hbdd (by omega)
        rw [diffMap_ne_root hG o f hz_ne, hxz, sub_zero]; dsimp only [f]
        rw [antidiffMap_eq_add_treeParent hG o x hz_ne, hxz, zero_add, ← sub_smul, norm_smul,
          Real.norm_eq_abs, ← hG.vertexLength_treeParent_add_one hz_ne]
        exact mul_le_mul (abs_cutoffWeight_succ_sub N m (G.vertexLength o (hG.treeParent o z)))
          (hbound (hG.treeParent o z)) (norm_nonneg _) (by positivity)
    rw [_root_.dist_comm, dist_eq_norm]; refine hnorm_le.trans_lt ?_
    rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
    · simpa [← hC0] using hε
    · calc (1 / ((m : ℝ) + 1)) * C < (ε / (1 + C)) * C := mul_lt_mul_of_pos_right hm hC_pos
        _ ≤ (ε / (1 + C)) * (1 + C) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := div_mul_cancel₀ ε hdenom.ne'

private lemma dense_span_symm_of_dense_span [TopologicalSpace V] [DiscreteTopology V]
    [G.LocallyFinite] (hG : G.IsTree) (o : V) {b : V → C₀(V, ℂ)}
    {g : V → LittleLipschitzSpace hG o}
    (hb : ∀ w, (littleLipschitzEquivC0 hG o).symm (b w) = g w)
    (hdense : Dense (Submodule.span ℂ (Set.range b) : Set C₀(V, ℂ))) :
    Dense (Submodule.span ℂ (Set.range g) : Set (LittleLipschitzSpace hG o)) := by
  let e := littleLipschitzEquivC0 hG o
  rw [Metric.dense_iff]; intro f r hr
  obtain ⟨x, hx_ball, hx_mem⟩ := Metric.dense_iff.mp hdense (e f) r hr
  refine ⟨e.symm x, ?_, by
    clear hx_ball
    induction hx_mem using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; rw [hb]; exact Submodule.subset_span ⟨w, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball ⊢
  rwa [← e.symm.norm_map (x - e f), map_sub, e.symm_apply_apply] at hx_ball

/-- `[CoEas2010, Theorem 2.3]`: the linear span of the sector indicators `χ_{S_w}` is dense in
`LittleLipschitzSpace hG o` for any locally finite rooted tree `(G, o)`. -/
theorem dense_span_sectorIndicatorLip [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    Dense (Submodule.span ℂ (Set.range (sectorIndicatorLip hG o)) :
      Set (LittleLipschitzSpace hG o)) := by
  let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
  classical
  exact dense_span_symm_of_dense_span hG o (littleLipschitzEquivC0_symm_single hG o)
    (by simpa only [← c00Submodule_eq_span] using dense_c00Submodule V)

/-- `[ColonnaMar2025, Lemma 2.3]`: the linear span of the singleton indicators `χ_{\{w\}}` is
dense in `LittleLipschitzSpace hG o` for any locally finite rooted tree `(G, o)`. -/
theorem dense_span_singletonIndicatorLip [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    Dense (Submodule.span ℂ (Set.range (singletonIndicatorLip hG o)) :
      Set (LittleLipschitzSpace hG o)) := by
  let _ : TopologicalSpace V := ⊥; have _ : DiscreteTopology V := ⟨rfl⟩
  exact dense_span_symm_of_dense_span hG o (littleLipschitzEquivC0_symm_partialVec hG o)
    (by simpa only [← sigma00Submodule_def] using dense_sigma00Submodule hG o)

end Density

end Papers.arxiv_2505_02397
