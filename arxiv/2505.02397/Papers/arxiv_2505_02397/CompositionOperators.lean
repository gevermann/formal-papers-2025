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

public import Papers.arxiv_2505_02397.LipschitzBasis
public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity.RolewiczShift

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Composition Operators on Lipschitz and Little Lipschitz Spaces of a Rooted Tree

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 2.2, lines 288–375).

## Main declarations

- `Papers.arxiv_2505_02397.compLipFun`, `compLipCLMOfMapsTo`, `compLipCLM`,
  `mapsTo_lipschitzSpace_iff_isTreeLipschitzMap`: Closed Graph Theorem and Allen--Colonna--Easley
  characterization (`[ACoEas2014, Theorem 3.2]`).
- `Papers.arxiv_2505_02397.compLittleCLMOfMapsTo`, `isTreeLipschitzMap_of_mapsTo_little`,
  `tendsto_comp_of_isTreeLipschitzMap_of_tendsto_vertexLength`, `compLittleCLMOfTreeLipschitz`,
  `not_mapsTo_little_of_oscillating_lipschitz`: `[ColonnaMar2025, Theorem 3.1]` and
  counterexample on `hasse ℕ`.
- `Papers.arxiv_2505_02397.compConjLp`, `compConjC0`, `lipschitzEquivLp_compLipCLM`,
  `littleLipschitzEquivC0_compLittleCLM`, and dynamical conjugacy equivalences (`Rem:2-conjugacy`).
- `Papers.arxiv_2505_02397.opNorm_compLipCLM`, `opNorm_compLittleCLM`: norm (`Cor:norm`).
- `Papers.arxiv_2505_02397.c0ProjZeroCLM`, `succShiftMatrix`,
  `compConjC0_succ_eq_proj_add_backwardShift`, `compConjC0_succ_apply_eq_tsum`: `Exa:NN_0`.

## Source correspondence

Corresponds to `2026_03_25_arXiv_Lipschitz_rooted_trees.tex`:
Subsection 2.2 (`\label{SubSec_2.2:composition}`, ll. 288–295), Remark 2.2
(`\label{Rem:2-conjugacy}`, ll. 296–310), Corollary 2.3 (`\label{Cor:norm}`, ll. 314–346), and
Example 2.4 (`\label{Exa:NN_0}`, ll. 350–375).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology
open scoped ENNReal ZeroAtInfty

section ClosedGraphAndBoundedness

variable {V : Type*} {G : SimpleGraph V}

/-- Precomposition `C_φ(f) = f ∘ φ` on vertex functions `V → ℂ`. -/
def compLipFun (φ : V → V) (f : V → ℂ) : V → ℂ := f ∘ φ

theorem compLipFun_def (φ : V → V) (f : V → ℂ) : compLipFun φ f = f ∘ φ := by rfl

@[simp] theorem compLipFun_apply (φ : V → V) (f : V → ℂ) (v : V) :
    compLipFun φ f v = f (φ v) := by rfl

private lemma tendsto_apply_of_tendsto_lip {hG : G.IsTree} {o : V} {u : ℕ → LipschitzSpace hG o}
    {x : LipschitzSpace hG o} (hu : Tendsto u atTop (𝓝 x)) (v : V) :
    Tendsto (fun n : ℕ ↦ u n v) atTop (𝓝 (x v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ LipschitzSpace.norm_apply_le_vertexLength_add_one_mul (u n - x) v)
    (by simpa only [mul_zero] using
      (tendsto_const_nhds (x := (G.vertexLength o v : ℝ) + 1)).mul hu)

private lemma tendsto_apply_of_tendsto_little {hG : G.IsTree} {o : V}
    {u : ℕ → LittleLipschitzSpace hG o} {x : LittleLipschitzSpace hG o}
    (hu : Tendsto u atTop (𝓝 x)) (v : V) : Tendsto (fun n : ℕ ↦ u n v) atTop (𝓝 (x v)) :=
  tendsto_apply_of_tendsto_lip (u := fun n ↦ (u n).toLipFun) (x := x.toLipFun)
    (by rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢; exact hu) v

private lemma norm_sub_le_mul_walk_of_support {hG : G.IsTree} {o : V} (f : LipschitzSpace hG o)
    {δ : ℝ} {a b : V} (p : G.Walk a b)
    (hp : ∀ z ∈ p.support, ‖f z - f (hG.treeParent o z)‖ ≤ δ) :
    ‖f a - f b‖ ≤ δ * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z hxy tail ih =>
    have hstep : ‖f x - f y‖ ≤ δ := by
      rcases adj_imp_treeParent_eq hG o hxy with ⟨_, hpar⟩ | ⟨_, hpar⟩
      · simpa only [hpar] using hp x (Walk.start_mem_support _)
      · rw [norm_sub_rev]; simpa only [hpar] using hp y
          (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x (Walk.start_mem_support tail))
    have htail := ih fun w hw ↦ hp w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x hw)
    calc ‖f x - f z‖ = ‖(f x - f y) + (f y - f z)‖ := by ring_nf
      _ ≤ ‖f x - f y‖ + ‖f y - f z‖ := norm_add_le _ _
      _ ≤ δ + δ * (tail.length : ℝ) := add_le_add hstep htail
      _ = δ * ((Walk.cons hxy tail).length : ℝ) := by
        rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

private lemma norm_sub_le_norm_mul_dist {hG : G.IsTree} {o : V} (f : LipschitzSpace hG o)
    (a b : V) : ‖f a - f b‖ ≤ ‖f‖ * (G.dist a b : ℝ) := by
  simpa only [hG.uniquePath_length_eq_dist a b] using
    norm_sub_le_mul_walk_of_support f (hG.uniquePath a b) fun z _ ↦ f.norm_diff_parent_le_of_all z

/-- Continuous linear composition operator on `LipschitzSpace hG o` via the Closed Graph Theorem
whenever `f ∘ φ` preserves boundedness of edge differences. -/
def compLipCLMOfMapsTo (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖)) :
    LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  let L : LipschitzSpace hG o →ₗ[ℂ] LipschitzSpace hG o :=
    { toFun := fun f ↦ LipschitzSpace.ofBddAbove (compLipFun φ f) (hmap f)
      map_add' := fun _ _ ↦ LipschitzSpace.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LipschitzSpace.ext fun _ ↦ rfl }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun _ _ _ hu hTu ↦ LipschitzSpace.ext fun v ↦
    tendsto_nhds_unique (tendsto_apply_of_tendsto_lip hTu v) (tendsto_apply_of_tendsto_lip hu (φ v))

@[simp] theorem compLipCLMOfMapsTo_apply (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖))
    (f : LipschitzSpace hG o) (v : V) : compLipCLMOfMapsTo hG o φ hmap f v = f (φ v) := by rfl

private lemma norm_dist_sub_dist_treeParent_le_one (hG : G.IsTree) {o v : V} (hv : v ≠ o)
    (w : V) :
    ‖((G.dist v w : ℂ) - (G.dist o w : ℂ)) -
      ((G.dist (hG.treeParent o v) w : ℂ) - (G.dist o w : ℂ))‖ ≤ 1 := by
  have heq : ((G.dist v w : ℂ) - (G.dist o w : ℂ)) -
      ((G.dist (hG.treeParent o v) w : ℂ) - (G.dist o w : ℂ)) =
      (((G.dist v w : ℤ) - (G.dist (hG.treeParent o v) w : ℤ) : ℤ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_intCast]
  have hadj : G.dist v (hG.treeParent o v) = 1 := by
    rw [G.dist_comm, dist_eq_one_iff_adj.mpr (hG.adj_treeParent hv)]
  have h1 : G.dist v w ≤ 1 + G.dist (hG.treeParent o v) w := by
    simpa only [hadj] using hG.connected.dist_triangle (u := v) (v := hG.treeParent o v) (w := w)
  have h2 : G.dist (hG.treeParent o v) w ≤ 1 + G.dist v w := by
    rw [G.dist_comm] at hadj
    simpa only [hadj] using hG.connected.dist_triangle (u := hG.treeParent o v) (v := v) (w := w)
  exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ :
    |(G.dist v w : ℤ) - (G.dist (hG.treeParent o v) w : ℤ)| ≤ 1)

private def distDiffLip (hG : G.IsTree) (o w : V) : LipschitzSpace hG o where
  toFun u := (G.dist u w : ℂ) - (G.dist o w : ℂ)
  bddAbove_diff' :=
    ⟨1, by rintro _ ⟨⟨v, hv⟩, rfl⟩; exact norm_dist_sub_dist_treeParent_le_one hG hv w⟩

private lemma norm_distDiffLip_le_one (hG : G.IsTree) (o w : V) : ‖distDiffLip hG o w‖ ≤ 1 :=
  (LipschitzSpace.norm_le_iff zero_le_one).mpr
    ⟨by change ‖(G.dist o w : ℂ) - (G.dist o w : ℂ)‖ ≤ 1; simp,
     fun v hv ↦ norm_dist_sub_dist_treeParent_le_one hG hv w⟩

/-- Allen--Colonna--Easley boundedness characterization (`[ACoEas2014, Theorem 3.2]`): `C_φ` maps
`LipschitzSpace hG o` into itself if and only if `φ` is a tree Lipschitz self-map. -/
theorem mapsTo_lipschitzSpace_iff_isTreeLipschitzMap (hG : G.IsTree) (o : V) (φ : V → V) :
    (∀ f : LipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖)) ↔ IsTreeLipschitzMap G φ := by
  constructor
  · intro hmap; let T := compLipCLMOfMapsTo hG o φ hmap
    rw [isTreeLipschitzMap_iff_bddAbove_parent hG o φ]; refine ⟨Nat.floor ‖T‖, ?_⟩
    rintro _ ⟨⟨u, hu⟩, rfl⟩; let w := φ (hG.treeParent o u); let fw := distDiffLip hG o w
    have hval : ‖T fw u - T fw (hG.treeParent o u)‖ =
        (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ) := by
      change ‖((G.dist (φ u) w : ℂ) - (G.dist o w : ℂ)) -
        ((G.dist w w : ℂ) - (G.dist o w : ℂ))‖ = _
      rw [G.dist_self, Nat.cast_zero, zero_sub, sub_neg_eq_add, sub_add_cancel,
        Complex.norm_natCast]
    exact (Nat.le_floor_iff (norm_nonneg T)).mpr <| by
      calc (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ)
          = ‖T fw u - T fw (hG.treeParent o u)‖ := hval.symm
        _ ≤ ‖T fw‖ := (T fw).norm_diff_parent_le hu
        _ ≤ ‖T‖ * ‖fw‖ := T.le_opNorm fw
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (norm_distDiffLip_le_one hG o w) (norm_nonneg T)
        _ = ‖T‖ := mul_one ‖T‖
  · intro hφ f; refine ⟨‖f‖ * treeLipschitzConst G φ, ?_⟩; rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hadj : (G.dist v (hG.treeParent o v) : ℝ) = 1 := by
      rw [G.dist_comm, dist_eq_one_iff_adj.mpr (hG.adj_treeParent hv), Nat.cast_one]
    calc ‖f (φ v) - f (φ (hG.treeParent o v))‖
        ≤ ‖f‖ * (G.dist (φ v) (φ (hG.treeParent o v)) : ℝ) := norm_sub_le_norm_mul_dist f _ _
      _ ≤ ‖f‖ * (treeLipschitzConst G φ * (G.dist v (hG.treeParent o v) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (dist_map_le_treeLipschitzConst_mul hG hφ v (hG.treeParent o v)) (norm_nonneg f)
      _ = ‖f‖ * treeLipschitzConst G φ := by rw [hadj, mul_one]

/-- Bounded composition operator `C_φ` on `LipschitzSpace hG o` induced by a tree Lipschitz
self-map `φ`. -/
def compLipCLM (hG : G.IsTree) (o : V) {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    LipschitzSpace hG o →L[ℂ] LipschitzSpace hG o :=
  compLipCLMOfMapsTo hG o φ ((mapsTo_lipschitzSpace_iff_isTreeLipschitzMap hG o φ).mpr hφ)

@[simp] theorem compLipCLM_apply (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ) (f : LipschitzSpace hG o) (v : V) :
    compLipCLM hG o hφ f v = f (φ v) := by rfl

/-- Continuous linear composition operator on `LittleLipschitzSpace hG o` via the Closed Graph
Theorem whenever `C_φ` maps `LittleLipschitzSpace hG o` into itself. -/
def compLittleCLMOfMapsTo (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  let L : LittleLipschitzSpace hG o →ₗ[ℂ] LittleLipschitzSpace hG o :=
    { toFun := fun f ↦ ⟨compLipFun φ f, (hmap f).1, (hmap f).2⟩
      map_add' := fun _ _ ↦ LittleLipschitzSpace.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LittleLipschitzSpace.ext fun _ ↦ rfl }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun _ _ _ hu hTu ↦ LittleLipschitzSpace.ext fun v ↦
    tendsto_nhds_unique (tendsto_apply_of_tendsto_little hTu v)
      (tendsto_apply_of_tendsto_little hu (φ v))

@[simp] theorem compLittleCLMOfMapsTo_apply (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))
    (f : LittleLipschitzSpace hG o) (v : V) :
    compLittleCLMOfMapsTo hG o φ hmap f v = f (φ v) := by rfl

private lemma sum_sectorIndicatorLip_apply [DecidableEq V] (hG : G.IsTree) (o : V)
    (S : Finset V) (v : V) :
    (∑ z ∈ S, sectorIndicatorLip hG o z) v = ((S ∩ hG.ancestorFinset o v).card : ℂ) := by
  classical
  rw [LittleLipschitzSpace.sum_apply]
  have hcongr : (∑ z ∈ S, sectorIndicatorLip hG o z v) =
      ∑ z ∈ S, if z ∈ hG.ancestorFinset o v then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by
      by_cases hz : z ∈ hG.ancestorFinset o v
      · simp only [hz, ↓reduceIte, sectorIndicatorLip_apply, sectorIndicatorFun_apply]
        exact Set.indicator_of_mem ((hG.mem_sector_iff).mpr (hG.mem_ancestorFinset_iff.mp hz)) _
      · simp only [hz, ↓reduceIte, sectorIndicatorLip_apply, sectorIndicatorFun_apply]
        exact Set.indicator_of_notMem
          (fun h ↦ hz (hG.mem_ancestorFinset_iff.mpr (hG.mem_sector_iff.mp h))) _
  rw [hcongr, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_sectorIndicatorLip_root [DecidableEq V] (hG : G.IsTree) (o : V)
    (S : Finset V) : (∑ z ∈ S, sectorIndicatorLip hG o z) o = if o ∈ S then 1 else 0 := by
  rw [sum_sectorIndicatorLip_apply, hG.ancestorFinset_root]; by_cases ho : o ∈ S <;> simp [ho]

private lemma sum_sectorIndicatorLip_sub_treeParent [DecidableEq V] (hG : G.IsTree) (o : V)
    (S : Finset V) {v : V} (hv : v ≠ o) :
    (∑ z ∈ S, sectorIndicatorLip hG o z) v -
        (∑ z ∈ S, sectorIndicatorLip hG o z) (hG.treeParent o v) = if v ∈ S then 1 else 0 := by
  classical
  rw [LittleLipschitzSpace.sum_apply, LittleLipschitzSpace.sum_apply, ← Finset.sum_sub_distrib]
  have hcongr : (∑ z ∈ S, (sectorIndicatorLip hG o z v -
        sectorIndicatorLip hG o z (hG.treeParent o v))) =
      ∑ z ∈ S, if z = v then (1 : ℂ) else 0 := Finset.sum_congr rfl fun z _ ↦ by
    simp only [sectorIndicatorLip_apply, sectorIndicatorFun_apply,
      indicator_sector_sub_treeParent hG hv z]
    by_cases hvz : z = v <;> simp [hvz]
  rw [hcongr, Finset.sum_ite_eq']

private def pathDiffLip (hG : G.IsTree) (o a b : V) : LittleLipschitzSpace hG o :=
  let _ := Classical.decEq V
  (∑ z ∈ treePathDiffFinset hG o a b, sectorIndicatorLip hG o z) -
    (∑ z ∈ treePathDiffFinset hG o b a, sectorIndicatorLip hG o z)

private lemma norm_pathDiffLip_le_one (hG : G.IsTree) (o a b : V) :
    ‖pathDiffLip hG o a b‖ ≤ 1 := by
  classical
  refine (LipschitzSpace.norm_le_iff (f := (pathDiffLip hG o a b).toLipFun) zero_le_one).mpr
    ⟨?_, fun v hv ↦ ?_⟩
  · change ‖pathDiffLip hG o a b o‖ ≤ 1; dsimp only [pathDiffLip]
    have h1 : o ∉ treePathDiffFinset hG o a b := by
      rw [mem_treePathDiffFinset_iff]; exact fun h ↦ h.2 (hG.isAncestor_root o b)
    have h2 : o ∉ treePathDiffFinset hG o b a := by
      rw [mem_treePathDiffFinset_iff]; exact fun h ↦ h.2 (hG.isAncestor_root o a)
    rw [LittleLipschitzSpace.sub_apply, sum_sectorIndicatorLip_root, sum_sectorIndicatorLip_root]
    simp [h1, h2]
  · change ‖pathDiffLip hG o a b v - pathDiffLip hG o a b (hG.treeParent o v)‖ ≤ 1
    dsimp only [pathDiffLip]; simp only [LittleLipschitzSpace.sub_apply]
    rw [sub_sub_sub_comm, sum_sectorIndicatorLip_sub_treeParent hG o _ hv,
      sum_sectorIndicatorLip_sub_treeParent hG o _ hv]
    by_cases hv1 : v ∈ treePathDiffFinset hG o a b
    · simp [hv1, Finset.disjoint_left.mp (disjoint_treePathDiffFinset hG o a b) hv1]
    · by_cases hv2 : v ∈ treePathDiffFinset hG o b a <;> simp [hv1, hv2]

private lemma pathDiffLip_sub_eq_dist (hG : G.IsTree) (o a b : V) :
    pathDiffLip hG o a b a - pathDiffLip hG o a b b = (G.dist a b : ℂ) := by
  classical
  have hsub : ∀ u v, treePathDiffFinset hG o u v ∩ hG.ancestorFinset o u =
      treePathDiffFinset hG o u v := fun u v ↦
    Finset.inter_eq_left.mpr (by rw [treePathDiffFinset_def]; exact Finset.sdiff_subset)
  have hdisj : ∀ u v, treePathDiffFinset hG o u v ∩ hG.ancestorFinset o v = ∅ := fun u v ↦
    Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, mem_treePathDiffFinset_iff, hG.mem_ancestorFinset_iff,
        Finset.notMem_empty, iff_false]; tauto
  dsimp only [pathDiffLip]
  simp only [LittleLipschitzSpace.sub_apply, sum_sectorIndicatorLip_apply,
    hsub a b, hsub b a, hdisj b a, hdisj a b, Finset.card_empty, Nat.cast_zero, sub_zero,
    zero_sub, sub_neg_eq_add]
  exact_mod_cast card_treePathDiffFinset_add hG o a b

/-- Necessity of `IsTreeLipschitzMap G φ` for `C_φ` to map `LittleLipschitzSpace hG o` into
itself, witnessed on finitely supported path-difference vectors. -/
theorem isTreeLipschitzMap_of_mapsTo_little (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :
    IsTreeLipschitzMap G φ := by
  let T := compLittleCLMOfMapsTo hG o φ hmap
  rw [isTreeLipschitzMap_iff_bddAbove_parent hG o φ]
  refine ⟨Nat.floor ‖T‖, ?_⟩; rintro _ ⟨⟨u, hu⟩, rfl⟩
  let g := pathDiffLip hG o (φ u) (φ (hG.treeParent o u))
  exact (Nat.le_floor_iff (norm_nonneg T)).mpr <| by
    calc (G.dist (φ u) (φ (hG.treeParent o u)) : ℝ)
        = ‖T g u - T g (hG.treeParent o u)‖ := by
          rw [compLittleCLMOfMapsTo_apply, compLittleCLMOfMapsTo_apply, pathDiffLip_sub_eq_dist,
            Complex.norm_natCast]
      _ ≤ ‖T g‖ := (T g).toLipFun.norm_diff_parent_le hu
      _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (norm_pathDiffLip_le_one hG o _ _) (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖

/-- Sufficiency condition (`[ColonnaMar2025, Theorem 3.1]`): if `φ` is tree-Lipschitz and
`G.vertexLength o (φ v) → ∞` as `G.vertexLength o v → ∞`, then `C_φ` preserves the vanishing
difference condition of `LittleLipschitzSpace hG o`. -/
theorem tendsto_comp_of_isTreeLipschitzMap_of_tendsto_vertexLength (hG : G.IsTree) (o : V)
    {φ : V → V} (hφ : IsTreeLipschitzMap G φ)
    (htend : Tendsto (fun v : V ↦ G.vertexLength o (φ v))
      (Filter.comap (G.vertexLength o) Filter.atTop) Filter.atTop)
    (f : LittleLipschitzSpace hG o) :
    Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let L := treeLipschitzConst G φ; have hL : 0 ≤ L := treeLipschitzConst_nonneg G φ
  let δ := (ε / 2) / (L + 1); have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.mem_atTop_sets.mp
    (Filter.eventually_comap.mp (f.tendsto_diff'.eventually (Iio_mem_nhds hδ)))
  have hv_ne_ev : ∀ᶠ v in Filter.comap (G.vertexLength o) Filter.atTop, 1 ≤ G.vertexLength o v :=
    Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨1, fun _ hm _ hm' ↦ hm'.symm ▸ hm⟩)
  have hlen_ev := htend.eventually (Filter.eventually_atTop.mpr
    ⟨N₀ + Nat.floor L, fun (_ : ℕ) (h : N₀ + Nat.floor L ≤ _) ↦ h⟩)
  filter_upwards [hv_ne_ev, hlen_ev] with v hv_len hφ_len
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hv : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv_len; omega
  have hdist_le : (G.dist (φ v) (φ (hG.treeParent o v)) : ℝ) ≤ L := by
    have hadj : (G.dist v (hG.treeParent o v) : ℝ) = 1 := by
      rw [G.dist_comm, dist_eq_one_iff_adj.mpr (hG.adj_treeParent hv), Nat.cast_one]
    simpa only [hadj, mul_one] using
      dist_map_le_treeLipschitzConst_mul hG hφ v (hG.treeParent o v)
  have hdist_floor := (Nat.le_floor_iff hL).mpr hdist_le
  have hwalk := norm_sub_le_mul_walk_of_support f.toLipFun (δ := δ)
    (hG.uniquePath (φ v) (φ (hG.treeParent o v))) fun z hz ↦ by
      have hsplit := hG.dist_add_dist_eq_of_mem_uniquePath_support hz
      have htri := hG.connected.dist_triangle (u := o) (v := z) (w := φ v)
      rw [G.dist_comm (u := z) (v := φ v)] at htri; rw [G.vertexLength_def] at hφ_len
      exact (hN₀ (G.vertexLength o z) (by rw [G.vertexLength_def]; omega) z rfl).le
  rw [hG.uniquePath_length_eq_dist] at hwalk
  calc ‖f (φ v) - f (φ (hG.treeParent o v))‖
      ≤ δ * (G.dist (φ v) (φ (hG.treeParent o v)) : ℝ) := hwalk
    _ ≤ δ * L := mul_le_mul_of_nonneg_left hdist_le hδ.le
    _ = (ε / 2) * (L / (L + 1)) := by dsimp only [δ]; ring
    _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hε).le
    _ < ε := by linarith

/-- Combined mapping package for `LittleLipschitzSpace hG o` induced by `IsTreeLipschitzMap` and
diverging root lengths. -/
theorem mapsTo_little_of_isTreeLipschitzMap (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ)
    (htend : Tendsto (fun v : V ↦ G.vertexLength o (φ v))
      (Filter.comap (G.vertexLength o) Filter.atTop) Filter.atTop)
    (f : LittleLipschitzSpace hG o) :
    BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
    Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0) :=
  ⟨(mapsTo_lipschitzSpace_iff_isTreeLipschitzMap hG o φ).mpr hφ f.toLipFun,
    tendsto_comp_of_isTreeLipschitzMap_of_tendsto_vertexLength hG o hφ htend f⟩

/-- Bounded composition operator `C_φ` on `LittleLipschitzSpace hG o` induced by a tree Lipschitz
self-map `φ` whose image root lengths tend to infinity (`[ColonnaMar2025, Theorem 3.1]`). -/
def compLittleCLMOfTreeLipschitz (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ)
    (htend : Tendsto (fun v : V ↦ G.vertexLength o (φ v))
      (Filter.comap (G.vertexLength o) Filter.atTop) Filter.atTop) :
    LittleLipschitzSpace hG o →L[ℂ] LittleLipschitzSpace hG o :=
  compLittleCLMOfMapsTo hG o φ (mapsTo_little_of_isTreeLipschitzMap hG o hφ htend)

@[simp] theorem compLittleCLMOfTreeLipschitz_apply (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ)
    (htend : Tendsto (fun v : V ↦ G.vertexLength o (φ v))
      (Filter.comap (G.vertexLength o) Filter.atTop) Filter.atTop)
    (f : LittleLipschitzSpace hG o) (v : V) :
    compLittleCLMOfTreeLipschitz hG o hφ htend f v = f (φ v) := by rfl

/-- Explicit counterexample on `(SimpleGraph.hasse ℕ, 0)`: the oscillating map
`φ j := if Even j then 0 else 1` is tree-Lipschitz with constant `L_φ = 1`, yet `C_φ` does not
map `sectorIndicatorLip isTree_hasse_nat 0 1` into `LittleLipschitzSpace`. -/
theorem not_mapsTo_little_of_oscillating_lipschitz :
    let φ : ℕ → ℕ := fun j ↦ if Even j then 0 else 1
    ∃ hφ : IsTreeLipschitzMap (hasse ℕ) φ,
      treeLipschitzConst (hasse ℕ) φ = 1 ∧
      compLipCLM isTree_hasse_nat 0 hφ
          (LittleLipschitzSpace.toLip isTree_hasse_nat 0
            (sectorIndicatorLip isTree_hasse_nat 0 1)) ∉
        LittleLipschitzSpace.littleLipschitzSubmodule isTree_hasse_nat 0 := by
  intro φ
  have hstep : ∀ {j : ℕ}, j ≠ 0 →
      (hasse ℕ).dist (φ j) (φ (isTree_hasse_nat.treeParent 0 j)) = 1 := by
    intro j hj; rw [treeParent_hasse_nat hj, dist_hasse_nat]
    rcases j with _ | k
    · exact absurd rfl hj
    · simp only [Nat.add_sub_cancel, φ, Nat.even_add_one]
      by_cases hk : Even k <;> simp [hk, Nat.dist]
  have hφ : IsTreeLipschitzMap (hasse ℕ) φ := by
    rw [isTreeLipschitzMap_iff_bddAbove_parent isTree_hasse_nat 0 φ]
    exact ⟨1, by rintro _ ⟨⟨j, hj⟩, rfl⟩; exact (hstep hj).le⟩
  have hL : treeLipschitzConst (hasse ℕ) φ = 1 := by
    rw [treeLipschitzConst_eq_iSup_parent isTree_hasse_nat 0 hφ]
    have : Nonempty {v : ℕ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact (iSup_congr fun ⟨j, hj⟩ ↦ by rw [hstep hj, Nat.cast_one]).trans ciSup_const
  refine ⟨hφ, hL, ?_⟩
  rw [LittleLipschitzSpace.mem_littleLipschitzSubmodule_iff, Metric.tendsto_nhds]; intro htend
  obtain ⟨N, hN⟩ :=
    Filter.mem_atTop_sets.mp (Filter.eventually_comap.mp (htend (1 / 2) (by norm_num)))
  let v : ℕ := 2 * (N + 1)
  have hmem := hN ((hasse ℕ).vertexLength 0 v)
    (by rw [vertexLength_hasse_nat]; dsimp only [v]; omega) v rfl
  have hv0 : v ≠ 0 := by dsimp only [v]; omega
  have hev_v : Even v := ⟨N + 1, by dsimp only [v]; omega⟩
  have hodd_par : ¬Even (v - 1) := fun hpar ↦
    (Nat.even_add_one.mp (Nat.sub_add_cancel (by omega : 1 ≤ v) ▸ hev_v)) hpar
  simp only [compLipCLM_apply, LittleLipschitzSpace.toLip_apply, sectorIndicatorLip_apply,
    sectorIndicatorFun_apply, treeParent_hasse_nat hv0, φ, hev_v, hodd_par,
    sector_hasse_nat] at hmem
  norm_num at hmem

end ClosedGraphAndBoundedness

section Conjugacy

variable {V : Type*} {G : SimpleGraph V}

/-- Conjugated composition operator `D ∘ C_φ ∘ D⁻¹` on `lp (fun _ : V ↦ ℂ) ∞`. -/
def compConjLp (hG : G.IsTree) (o : V) {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    lp (fun _ : V ↦ ℂ) ∞ →L[ℂ] lp (fun _ : V ↦ ℂ) ∞ :=
  let e := (LipschitzSpace.lipschitzEquivLp hG o).toContinuousLinearEquiv
  e.toContinuousLinearMap ∘L compLipCLM hG o hφ ∘L e.symm.toContinuousLinearMap

/-- Commutative diagram relating `compLipCLM` and `compConjLp` via `lipschitzEquivLp`. -/
theorem lipschitzEquivLp_compLipCLM (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ) (f : LipschitzSpace hG o) :
    LipschitzSpace.lipschitzEquivLp hG o (compLipCLM hG o hφ f) =
      compConjLp hG o hφ (LipschitzSpace.lipschitzEquivLp hG o f) := by simp [compConjLp]

private lemma opNorm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F)
    (T : E →L[ℂ] E) :
    ‖e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖T‖ := by
  let S := e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T) fun y ↦ by
      change ‖e (T (e.symm y))‖ ≤ ‖T‖ * ‖y‖
      rw [e.norm_map, ← e.symm.norm_map y]; exact T.le_opNorm (e.symm y))
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) fun x ↦ by
      have hS : S (e x) = e (T x) := by simp [S]
      rw [← e.norm_map (T x), ← hS, ← e.norm_map x]; exact S.le_opNorm (e x))

/-- Conjugation by `lipschitzEquivLp` preserves operator norm. -/
theorem opNorm_compConjLp (hG : G.IsTree) (o : V) {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    ‖compConjLp hG o hφ‖ = ‖compLipCLM hG o hφ‖ :=
  opNorm_conj_linearIsometryEquiv (LipschitzSpace.lipschitzEquivLp hG o) (compLipCLM hG o hφ)

/-- Conjugated composition operator `D ∘ C_φ ∘ D⁻¹` on `C₀(V, ℂ)`. -/
def compConjC0 [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :
    C₀(V, ℂ) →L[ℂ] C₀(V, ℂ) :=
  let e₀ := (LittleLipschitzSpace.littleLipschitzEquivC0 hG o).toContinuousLinearEquiv
  e₀.toContinuousLinearMap ∘L compLittleCLMOfMapsTo hG o φ hmap ∘L e₀.symm.toContinuousLinearMap

section C0Conjugacy

variable [TopologicalSpace V] [DiscreteTopology V] [G.LocallyFinite] (hG : G.IsTree) (o : V)
  (φ : V → V)
  (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
    ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
    Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
      (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0))

/-- Pointwise evaluation of `compConjC0`. -/
theorem compConjC0_apply (x : C₀(V, ℂ)) :
    compConjC0 hG o φ hmap x = LittleLipschitzSpace.littleLipschitzEquivC0 hG o
      (compLittleCLMOfMapsTo hG o φ hmap
        ((LittleLipschitzSpace.littleLipschitzEquivC0 hG o).symm x)) := by rfl

/-- Commutative diagram relating `compLittleCLMOfMapsTo` and `compConjC0`. -/
theorem littleLipschitzEquivC0_compLittleCLM (f : LittleLipschitzSpace hG o) :
    LittleLipschitzSpace.littleLipschitzEquivC0 hG o (compLittleCLMOfMapsTo hG o φ hmap f) =
      compConjC0 hG o φ hmap (LittleLipschitzSpace.littleLipschitzEquivC0 hG o f) := by
  simp [compConjC0]

/-- Conjugation by `littleLipschitzEquivC0` preserves operator norm. -/
theorem opNorm_compConjC0 :
    ‖compConjC0 hG o φ hmap‖ = ‖compLittleCLMOfMapsTo hG o φ hmap‖ :=
  opNorm_conj_linearIsometryEquiv (LittleLipschitzSpace.littleLipschitzEquivC0 hG o)
    (compLittleCLMOfMapsTo hG o φ hmap)

/-- `compConjC0` and `compLittleCLMOfMapsTo` share hypercyclicity. -/
theorem isHypercyclic_compConjC0_iff :
    Dynamics.IsHypercyclic (compConjC0 hG o φ hmap) ↔
      Dynamics.IsHypercyclic (compLittleCLMOfMapsTo hG o φ hmap) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.isHypercyclic_conj_iff _

/-- `compConjC0` and `compLittleCLMOfMapsTo` share frequent hypercyclicity. -/
theorem isFrequentlyHypercyclic_compConjC0_iff :
    Dynamics.IsFrequentlyHypercyclic (compConjC0 hG o φ hmap) ↔
      Dynamics.IsFrequentlyHypercyclic (compLittleCLMOfMapsTo hG o φ hmap) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.isFrequentlyHypercyclic_conj_iff _

/-- `compConjC0` and `compLittleCLMOfMapsTo` share density of periodic points. -/
theorem dense_periodicPts_compConjC0_iff :
    Dense (Function.periodicPts ⇑(compConjC0 hG o φ hmap)) ↔
      Dense (Function.periodicPts ⇑(compLittleCLMOfMapsTo hG o φ hmap)) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.dense_periodicPts_conj_iff _

/-- `compConjC0` and `compLittleCLMOfMapsTo` share Devaney chaos. -/
theorem isDevaneyChaotic_compConjC0_iff :
    Dynamics.IsDevaneyChaotic ⇑(compConjC0 hG o φ hmap) ↔
      Dynamics.IsDevaneyChaotic ⇑(compLittleCLMOfMapsTo hG o φ hmap) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.isDevaneyChaotic_conj_iff _

/-- `compConjC0` and `compLittleCLMOfMapsTo` share topological mixing. -/
theorem isTopologicallyMixing_compConjC0_iff :
    Dynamics.IsTopologicallyMixing ⇑(compConjC0 hG o φ hmap) ↔
      Dynamics.IsTopologicallyMixing ⇑(compLittleCLMOfMapsTo hG o φ hmap) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.isTopologicallyMixing_conj_iff _

/-- `compConjC0` and `compLittleCLMOfMapsTo` share the Frequent Hypercyclicity Criterion. -/
theorem satisfiesFrequentHypercyclicityCriterion_compConjC0_iff :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion (compConjC0 hG o φ hmap) ↔
      Dynamics.SatisfiesFrequentHypercyclicityCriterion (compLittleCLMOfMapsTo hG o φ hmap) :=
  (LittleLipschitzSpace.littleLipschitzEquivC0
    hG o).toContinuousLinearEquiv.satisfiesFrequentHypercyclicityCriterion_conj_iff _

end C0Conjugacy

end Conjugacy

section NormFormula

variable {V : Type*} {G : SimpleGraph V}

private def rootSumLip (hG : G.IsTree) (o w : V) : LittleLipschitzSpace hG o :=
  let _ := Classical.decEq V
  ∑ z ∈ hG.ancestorFinset o w, sectorIndicatorLip hG o z

private lemma norm_rootSumLip_le_one (hG : G.IsTree) (o w : V) : ‖rootSumLip hG o w‖ ≤ 1 := by
  classical
  refine (LipschitzSpace.norm_le_iff (f := (rootSumLip hG o w).toLipFun) zero_le_one).mpr
    ⟨?_, fun v hv ↦ ?_⟩
  · change ‖rootSumLip hG o w o‖ ≤ 1
    dsimp only [rootSumLip]; rw [sum_sectorIndicatorLip_root]; simp [root_mem_ancestorFinset hG o w]
  · change ‖rootSumLip hG o w v - rootSumLip hG o w (hG.treeParent o v)‖ ≤ 1
    dsimp only [rootSumLip]
    rw [sum_sectorIndicatorLip_sub_treeParent hG o _ hv]
    split_ifs <;> simp

private lemma rootSumLip_apply_self (hG : G.IsTree) (o w : V) :
    rootSumLip hG o w w = (1 + (G.vertexLength o w : ℝ) : ℂ) := by
  classical
  dsimp only [rootSumLip]
  rw [sum_sectorIndicatorLip_apply, Finset.inter_self, hG.card_ancestorFinset]; push_cast; ring

private lemma opNorm_compLipCLM_le (hG : G.IsTree) (o : V) {φ : V → V}
    (hφ : IsTreeLipschitzMap G φ) :
    ‖compLipCLM hG o hφ‖ ≤ max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) := by
  have hnonneg : 0 ≤ max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) :=
    le_max_of_le_right (treeLipschitzConst_nonneg G φ)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun f ↦ ?_
  rw [LipschitzSpace.norm_le_iff (mul_nonneg hnonneg (norm_nonneg f))]; refine ⟨?_, fun v hv ↦ ?_⟩
  · calc ‖compLipCLM hG o hφ f o‖ = ‖f (φ o)‖ := rfl
      _ ≤ ((G.vertexLength o (φ o) : ℝ) + 1) * ‖f‖ :=
          LipschitzSpace.norm_apply_le_vertexLength_add_one_mul f (φ o)
      _ = (1 + (G.vertexLength o (φ o) : ℝ)) * ‖f‖ := by ring
      _ ≤ max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)
  · have hadj : (G.dist v (hG.treeParent o v) : ℝ) = 1 := by
      rw [G.dist_comm, dist_eq_one_iff_adj.mpr (hG.adj_treeParent hv), Nat.cast_one]
    calc ‖compLipCLM hG o hφ f v - compLipCLM hG o hφ f (hG.treeParent o v)‖
        = ‖f (φ v) - f (φ (hG.treeParent o v))‖ := rfl
      _ ≤ ‖f‖ * (G.dist (φ v) (φ (hG.treeParent o v)) : ℝ) := norm_sub_le_norm_mul_dist f _ _
      _ ≤ ‖f‖ * (treeLipschitzConst G φ * (G.dist v (hG.treeParent o v) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (dist_map_le_treeLipschitzConst_mul hG hφ v (hG.treeParent o v)) (norm_nonneg f)
      _ = treeLipschitzConst G φ * ‖f‖ := by rw [hadj, mul_one, mul_comm]
      _ ≤ max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg f)

private lemma opNorm_ge_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FunLike E V ℂ] (hG : G.IsTree) (o : V) {φ : V → V} (hφ : IsTreeLipschitzMap G φ)
    (T : E →L[ℂ] E) (embed : LittleLipschitzSpace hG o → E)
    (hembed_coe : ∀ (g : LittleLipschitzSpace hG o) (v : V), embed g v = g v)
    (hembed_norm : ∀ g : LittleLipschitzSpace hG o, ‖embed g‖ = ‖g‖)
    (hT : ∀ (g : E) (v : V), T g v = g (φ v)) (hroot_le : ∀ g : E, ‖g o‖ ≤ ‖g‖)
    (hdiff_le : ∀ (g : E) {v : V}, v ≠ o → ‖g v - g (hG.treeParent o v)‖ ≤ ‖g‖) :
    max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) ≤ ‖T‖ := by
  refine max_le (by
    let g := embed (rootSumLip hG o (φ o))
    calc 1 + (G.vertexLength o (φ o) : ℝ) = ‖T g o‖ := by
          rw [hT g o, hembed_coe, rootSumLip_apply_self]; norm_cast
      _ ≤ ‖T g‖ := hroot_le (T g)
      _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
          ((hembed_norm _).le.trans (norm_rootSumLip_le_one hG o (φ o))) (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖) ?_
  by_cases hnt : Nontrivial V
  · obtain ⟨u, hu, hu_eq⟩ := exists_dist_parent_eq_treeLipschitzConst hG o hφ
    let g := embed (pathDiffLip hG o (φ u) (φ (hG.treeParent o u)))
    calc treeLipschitzConst G φ = ‖T g u - T g (hG.treeParent o u)‖ := by
          rw [hT g u, hT g (hG.treeParent o u), hembed_coe, hembed_coe, pathDiffLip_sub_eq_dist,
            Complex.norm_natCast, hu_eq]
      _ ≤ ‖T g‖ := hdiff_le (T g) hu
      _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
          ((hembed_norm _).le.trans (norm_pathDiffLip_le_one hG o _ _)) (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖
  · exact (show treeLipschitzConst G φ ≤ 0 by
      rw [treeLipschitzConst_def]
      exact Real.iSup_le (fun p ↦ False.elim (hnt ⟨⟨p.1.1, p.1.2, p.2⟩⟩)) le_rfl).trans
      (norm_nonneg T)

/-- Exact operator norm of `compLipCLM hG o hφ` (`‖C_φ‖ = max (1 + |φ(o)|) L_φ`). -/
theorem opNorm_compLipCLM (hG : G.IsTree) (o : V) {φ : V → V} (hφ : IsTreeLipschitzMap G φ) :
    ‖compLipCLM hG o hφ‖ = max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) :=
  le_antisymm (opNorm_compLipCLM_le hG o hφ) <|
    opNorm_ge_of_comp hG o hφ (compLipCLM hG o hφ) LittleLipschitzSpace.toLipFun
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) LipschitzSpace.norm_root_le
      fun g _ hv ↦ g.norm_diff_parent_le hv

/-- Exact operator norm of `compLittleCLMOfMapsTo hG o φ hmap` (`‖C_φ‖ = max (1 + |φ(o)|) L_φ`). -/
theorem opNorm_compLittleCLM (hG : G.IsTree) (o : V) (φ : V → V)
    (hmap : ∀ f : LittleLipschitzSpace hG o, BddAbove (Set.range fun v : {v : V // v ≠ o} ↦
      ‖f (φ v.1) - f (φ (hG.treeParent o v.1))‖) ∧
      Tendsto (fun v : V ↦ ‖f (φ v) - f (φ (hG.treeParent o v))‖)
        (Filter.comap (G.vertexLength o) Filter.atTop) (𝓝 0)) :
    ‖compLittleCLMOfMapsTo hG o φ hmap‖ =
      max (1 + (G.vertexLength o (φ o) : ℝ)) (treeLipschitzConst G φ) := by
  have hφ := isTreeLipschitzMap_of_mapsTo_little hG o φ hmap
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (le_max_of_le_right (treeLipschitzConst_nonneg G φ)) fun f ↦
      (compLipCLM hG o hφ).le_opNorm f.toLipFun |>.trans
        (mul_le_mul_of_nonneg_right (opNorm_compLipCLM_le hG o hφ) (norm_nonneg f))) ?_
  exact opNorm_ge_of_comp hG o hφ (compLittleCLMOfMapsTo hG o φ hmap) id (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun g ↦ g.toLipFun.norm_root_le)
    fun g _ hv ↦ g.toLipFun.norm_diff_parent_le hv

end NormFormula

section SuccShiftExample

/-- The successor map `j ↦ j + 1` on `(SimpleGraph.hasse ℕ, 0)` is tree-Lipschitz. -/
theorem isTreeLipschitzMap_succ_hasse_nat : IsTreeLipschitzMap (hasse ℕ) (fun j : ℕ ↦ j + 1) := by
  rw [isTreeLipschitzMap_iff_bddAbove_parent isTree_hasse_nat 0]
  exact ⟨1, by rintro _ ⟨⟨j, hj⟩, rfl⟩; dsimp only; rw [treeParent_hasse_nat hj, dist_hasse_nat,
    Nat.dist]; omega⟩

/-- The Lipschitz constant of `j ↦ j + 1` on `(SimpleGraph.hasse ℕ, 0)` equals `1`. -/
theorem treeLipschitzConst_succ_hasse_nat :
    treeLipschitzConst (hasse ℕ) (fun j : ℕ ↦ j + 1) = 1 := by
  rw [treeLipschitzConst_eq_iSup_parent isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat]
  have : Nonempty {v : ℕ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine (iSup_congr fun ⟨j, hj⟩ ↦ ?_).trans ciSup_const
  rw [treeParent_hasse_nat hj, dist_hasse_nat,
    show Nat.dist (j + 1) (j - 1 + 1) = 1 by rw [Nat.dist]; omega, Nat.cast_one]

/-- Vertex lengths diverge under `j ↦ j + 1` along `comap ((hasse ℕ).vertexLength 0) atTop`. -/
theorem tendsto_vertexLength_succ_hasse_nat :
    Tendsto (fun v : ℕ ↦ (hasse ℕ).vertexLength 0 (v + 1))
      (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) Filter.atTop := by
  have h0 : Tendsto (fun v : ℕ ↦ (hasse ℕ).vertexLength 0 v)
      (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) Filter.atTop := tendsto_comap
  simp_rw [vertexLength_hasse_nat] at h0 ⊢
  simpa [Function.comp_def] using (tendsto_add_atTop_nat 1).comp h0

/-- Operator norm of `C_φ` for `φ(j) = j + 1` on `LittleLipschitzSpace isTree_hasse_nat 0`
equals `2`. -/
theorem opNorm_compLittleCLM_succ_hasse_nat :
    ‖compLittleCLMOfTreeLipschitz isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
        tendsto_vertexLength_succ_hasse_nat‖ = 2 := by
  rw [compLittleCLMOfTreeLipschitz, opNorm_compLittleCLM, vertexLength_hasse_nat,
    treeLipschitzConst_succ_hasse_nat]; norm_num

/-- Inverse-isomorphism evaluation: `(D⁻¹ x) j = ∑ k ∈ Finset.range (j + 1), x k`. -/
theorem littleLipschitzEquivC0_symm_hasse_nat_apply (x : C₀(ℕ, ℂ)) (j : ℕ) :
    (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).symm x j =
      ∑ k ∈ Finset.range (j + 1), x k := by
  rw [LittleLipschitzSpace.littleLipschitzEquivC0_symm_apply, ancestorFinset_hasse_nat]

/-- Action `(C_φ (D⁻¹ x)) j = ∑ k ∈ Finset.range (j + 2), x k` for `φ(j) = j + 1`. -/
theorem compLittle_succ_symm_apply (x : C₀(ℕ, ℂ)) (j : ℕ) :
    compLittleCLMOfTreeLipschitz isTree_hasse_nat 0 isTreeLipschitzMap_succ_hasse_nat
        tendsto_vertexLength_succ_hasse_nat
        ((LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).symm x) j =
      ∑ k ∈ Finset.range (j + 2), x k := by
  rw [compLittleCLMOfTreeLipschitz_apply, littleLipschitzEquivC0_symm_hasse_nat_apply]

/-- Zero-coordinate evaluation of `\hat{C_φ}` for `φ(j) = j + 1`: `\hat{C_φ}(x) 0 = x 0 + x 1`. -/
theorem compConjC0_succ_apply_zero (x : C₀(ℕ, ℂ)) :
    compConjC0 isTree_hasse_nat 0 (fun j ↦ j + 1)
      (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0
        isTreeLipschitzMap_succ_hasse_nat tendsto_vertexLength_succ_hasse_nat) x 0 =
      x 0 + x 1 := by
  rw [compConjC0_apply, LittleLipschitzSpace.littleLipschitzEquivC0_apply, diffMap_root]
  simp only [compLittleCLMOfMapsTo_apply, littleLipschitzEquivC0_symm_hasse_nat_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_one]

/-- Positive-coordinate evaluation of `\hat{C_φ}` for `φ(j) = j + 1`:
`\hat{C_φ}(x) (i + 1) = x (i + 2)`. -/
theorem compConjC0_succ_apply_succ (x : C₀(ℕ, ℂ)) (i : ℕ) :
    compConjC0 isTree_hasse_nat 0 (fun j ↦ j + 1)
      (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0
        isTreeLipschitzMap_succ_hasse_nat tendsto_vertexLength_succ_hasse_nat) x (i + 1) =
      x (i + 2) := by
  rw [compConjC0_apply, LittleLipschitzSpace.littleLipschitzEquivC0_apply,
    diffMap_ne_root isTree_hasse_nat 0 _ (Nat.add_one_ne_zero i),
    treeParent_hasse_nat (Nat.add_one_ne_zero i), Nat.add_sub_cancel]
  simp only [compLittleCLMOfMapsTo_apply, littleLipschitzEquivC0_symm_hasse_nat_apply]
  rw [show i + 1 + 2 = (i + 2) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]

/-- Coordinate projection `P_0 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ)` onto the `0`-th coordinate. -/
def c0ProjZeroCLM : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  (ZeroAtInftyContinuousMap.singleCLM ℂ (0 : ℕ)).comp
    (ZeroAtInftyContinuousMap.evalCLM ℂ (0 : ℕ))

@[simp] theorem c0ProjZeroCLM_apply (x : C₀(ℕ, ℂ)) (i : ℕ) :
    c0ProjZeroCLM x i = if i = 0 then x 0 else 0 := by
  simp only [c0ProjZeroCLM, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
    ZeroAtInftyContinuousMap.singleCLM_apply, ZeroAtInftyContinuousMap.single_apply]

/-- Operator decomposition `\hat{C_φ} = P_0 + B` for `φ(j) = j + 1` on `C₀(ℕ, ℂ)`. -/
theorem compConjC0_succ_eq_proj_add_backwardShift :
    compConjC0 isTree_hasse_nat 0 (fun j ↦ j + 1)
        (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0
          isTreeLipschitzMap_succ_hasse_nat tendsto_vertexLength_succ_hasse_nat) =
      c0ProjZeroCLM + Dynamics.c0BackwardShift := by
  ext x i; rcases i with _ | i
  · rw [compConjC0_succ_apply_zero]; simp
  · rw [compConjC0_succ_apply_succ]; simp

/-- Infinite matrix `A_φ = (a_{i,j})_{i,j ∈ ℕ}` representing `\hat{C_φ} = P_0 + B` for
`φ(j) = j + 1`, with `a_{0,0} = a_{0,1} = 1`, `a_{i, i+1} = 1` for `i ≥ 1`, and `0` elsewhere. -/
def succShiftMatrix (i j : ℕ) : ℂ :=
  if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0) else (if j = i + 1 then 1 else 0)

theorem succShiftMatrix_def (i j : ℕ) :
    succShiftMatrix i j =
      if i = 0 then (if j = 0 ∨ j = 1 then 1 else 0) else (if j = i + 1 then 1 else 0) := by rfl

/-- Matrix-series representation `\hat{C_φ}(x)_i = ∑' j, A_φ(i, j) * x_j` for `φ(j) = j + 1`. -/
theorem compConjC0_succ_apply_eq_tsum (x : C₀(ℕ, ℂ)) (i : ℕ) :
    compConjC0 isTree_hasse_nat 0 (fun j ↦ j + 1)
      (mapsTo_little_of_isTreeLipschitzMap isTree_hasse_nat 0
        isTreeLipschitzMap_succ_hasse_nat tendsto_vertexLength_succ_hasse_nat) x i =
      ∑' j : ℕ, succShiftMatrix i j * x j := by
  rcases i with _ | i
  · rw [compConjC0_succ_apply_zero, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [succShiftMatrix_def, hj.1, hj.2], Finset.sum_pair (by norm_num)]
    simp [succShiftMatrix_def]
  · rw [compConjC0_succ_apply_succ, tsum_eq_single (i + 2) fun j hj ↦ by
      simp [succShiftMatrix_def, show j ≠ i + 1 + 1 by omega]]
    simp [succShiftMatrix_def]

end SuccShiftExample

end Papers.arxiv_2505_02397
