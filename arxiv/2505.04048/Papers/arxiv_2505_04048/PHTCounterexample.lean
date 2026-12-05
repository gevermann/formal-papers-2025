module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.PHT

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star Complexes and Proposition 4.3 `L∞` Counterexamples

This module constructs genuine geometric star simplicial complexes `starComplex` in `ℝ²` centered
at the origin and formalizes both Case-1 counterexamples to the literal `2π · L∞` bound in
Proposition 4.3 (`main.tex` L783–L789):

- `starComplex`, `starComplex_faces_finite`, `starComplex_vertices`, `starComplex_connected`,
  `starComplexSameAbstract`.
- `prop_pht_stability_full_linf_counterexample`: 4-leaf star showing
  `d_B^{full}(PHT(K₁), PHT(K₂)) = 8 > 2π · 1` while `max_v ‖f₁(v) - f₂(v)‖_∞ = 1`.
- `prop_pht_stability_finite_linf_counterexample`: 8-leaf star showing that even restricting to
  finite persistence points `Dgm_0^fin`, `d_B(PHT(K₁), PHT(K₂)) ≥ 7 > 2π · 1` while
  `max_v ‖f₁(v) - f₂(v)‖_∞ = 1`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-- A geometric star simplicial complex in `ℝ²` centered at `0` with leaves `L`, valid whenever
`0 ∉ L` and distinct leaves lie on distinct open rays from `0`. -/
def starComplex (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) :
    Geometry.SimplicialComplex ℝ Plane where
  faces := {s : Finset Plane | s = {0} ∨ (∃ v ∈ L, s = {v}) ∨ (∃ v ∈ L, s = {0, v})}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rcases hs with rfl | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
      · exact Finset.singleton_nonempty 0
      · exact Finset.singleton_nonempty v
      · exact Finset.insert_nonempty 0 {v}
    · intro t hts htne
      rcases hs with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · left
        exact Finset.Subset.antisymm hts (by
          obtain ⟨x, hx⟩ := htne
          have := Finset.mem_singleton.mp (hts hx)
          subst this
          exact Finset.singleton_subset_iff.mpr hx)
      · right; left
        refine ⟨v, hv, Finset.Subset.antisymm hts ?_⟩
        obtain ⟨x, hx⟩ := htne
        have := Finset.mem_singleton.mp (hts hx)
        subst this
        exact Finset.singleton_subset_iff.mpr hx
      · by_cases h0t : (0 : Plane) ∈ t
        · by_cases hvt : v ∈ t
          · right; right
            refine ⟨v, hv, Finset.Subset.antisymm hts ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxv
            · exact h0t
            · rw [Finset.mem_singleton.mp hxv]; exact hvt
          · left
            refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h0t)
            intro x hx
            rcases Finset.mem_insert.mp (hts hx) with rfl | hxv
            · exact Finset.mem_singleton_self 0
            · exact absurd (Finset.mem_singleton.mp hxv ▸ hx) hvt
        · right; left
          refine ⟨v, hv, Finset.Subset.antisymm ?_ ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp (hts hx) with rfl | hxv
            · exact absurd hx h0t
            · exact hxv
          · obtain ⟨x, hx⟩ := htne
            rcases Finset.mem_insert.mp (hts hx) with rfl | hxv
            · exact absurd hx h0t
            · rw [Finset.mem_singleton.mp hxv] at hx
              exact Finset.singleton_subset_iff.mpr hx
  indep := by
    intro s hs
    rcases hs with rfl | ⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [affineIndependent_iff]
      intro t w hsum _ x hx
      have hx' : x = ⟨0, Finset.mem_singleton_self 0⟩ :=
        Subtype.ext (Finset.mem_singleton.mp x.2)
      have ht : t = {⟨0, Finset.mem_singleton_self 0⟩} := by
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (Finset.mem_singleton.mp y.2), fun hy => by
          rw [hy, ← hx']; exact hx⟩
      rw [ht, Finset.sum_singleton] at hsum
      rwa [hx']
    · rw [affineIndependent_iff]
      intro t w hsum _ x hx
      have hx' : x = ⟨v, Finset.mem_singleton_self v⟩ :=
        Subtype.ext (Finset.mem_singleton.mp x.2)
      have ht : t = {⟨v, Finset.mem_singleton_self v⟩} := by
        ext y
        simp only [Finset.mem_singleton]
        exact ⟨fun _ => Subtype.ext (Finset.mem_singleton.mp y.2), fun hy => by
          rw [hy, ← hx']; exact hx⟩
      rw [ht, Finset.sum_singleton] at hsum
      rwa [hx']
    · have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
      let p0 : ({0, v} : Finset Plane) := ⟨0, by simp⟩
      let pv : ({0, v} : Finset Plane) := ⟨v, by simp⟩
      have hpne : p0 ≠ pv := fun h => hv0 (congrArg Subtype.val h).symm
      rw [affineIndependent_iff]
      intro t w hsum hwsum x hx
      let w' : ({0, v} : Finset Plane) → ℝ := fun y => if y ∈ t then w y else 0
      have hsub : t ⊆ ({p0, pv} : Finset _) := by
        intro y _
        rcases Finset.mem_insert.mp y.2 with hy0 | hyv
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hy0))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (Subtype.ext (Finset.mem_singleton.mp hyv))))
      have hw'sum : w' p0 + w' pv = 0 := by
        have : w' p0 + w' pv = ∑ y ∈ ({p0, pv} : Finset _), w' y := (Finset.sum_pair hpne).symm
        rw [this]
        have htot : ∑ y ∈ ({p0, pv} : Finset _), w' y = ∑ y ∈ t, w y := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun y hy => by simp [w', hy]
          · intro y _ hyt; simp [w', hyt]
        rw [htot, hsum]
      have hw'v : w' pv • v = 0 := by
        have htot : ∑ y ∈ ({p0, pv} : Finset _), w' y • (y : Plane) =
            ∑ y ∈ t, w y • (y : Plane) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun y hy => by simp [w', hy]
          · intro y _ hyt; simp [w', hyt]
        rw [Finset.sum_pair hpne] at htot
        simpa [p0, pv, hwsum] using htot
      have hw'pv : w' pv = 0 := (smul_eq_zero.mp hw'v).resolve_right hv0
      have hw'p0 : w' p0 = 0 := by linarith
      rcases Finset.mem_insert.mp x.2 with hx0 | hxv
      · have : x = p0 := Subtype.ext hx0
        rw [this] at hx ⊢
        simpa [w', hx] using hw'p0
      · have : x = pv := Subtype.ext (Finset.mem_singleton.mp hxv)
        rw [this] at hx ⊢
        simpa [w', hx] using hw'pv
  inter_subset_convexHull := by
    have hmem_pair : ∀ (v x : Plane), x ∈ convexHull ℝ (({0, v} : Finset Plane) : Set Plane) →
        ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ x = a • v := by
      intro v x hx
      rw [Finset.convexHull_eq] at hx
      rcases hx with ⟨w, hw0, hw1, rfl⟩
      rw [({0, v} : Finset Plane).centerMass_eq_of_sum_1 id hw1]
      by_cases hv0 : v = 0
      · subst hv0
        exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · rw [Finset.sum_pair (Ne.symm hv0)]
        refine ⟨w v, hw0 v (by simp), ?_, by simp⟩
        rw [Finset.sum_pair (Ne.symm hv0)] at hw1
        linarith [hw0 0 (by simp)]
    intro s t hs ht x ⟨hxs, hxt⟩
    by_cases hst : s = t
    · subst hst; simpa using hxs
    · rcases hs with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
        subst x
        rcases ht with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact absurd rfl hst
        · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
          exact absurd (hxt ▸ hv) h0
        · exact subset_convexHull ℝ _ (by simp)
      · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxs
        subst x
        rcases ht with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
          exact absurd (hxt ▸ hu) h0
        · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
          subst hxt; exact absurd rfl hst
        · obtain ⟨a, ha0, _, hux⟩ := hmem_pair v u hxt
          have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
          have ha_pos : 0 < a := lt_of_le_of_ne ha0 (fun h => hu0 (by rw [hux, ← h, zero_smul]))
          have huv : u = v := by
            by_contra hne
            exact hray v hv u hu (Ne.symm hne) a ha_pos hux.symm
          subst huv
          exact subset_convexHull ℝ _ (by simp)
      · rcases ht with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
          subst x
          exact subset_convexHull ℝ _ (by simp)
        · simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
          subst x
          obtain ⟨a, ha0, _, hvx⟩ := hmem_pair u v hxs
          have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
          have ha_pos : 0 < a := lt_of_le_of_ne ha0 (fun h => hv0 (by rw [hvx, ← h, zero_smul]))
          have huv : u = v := by
            by_contra hne
            exact hray u hu v hv hne a ha_pos hvx.symm
          subst huv
          exact subset_convexHull ℝ _ (by simp)
        · have huv : u ≠ v := fun h => hst (by rw [h])
          obtain ⟨a, ha0, _, hxu⟩ := hmem_pair u x hxs
          obtain ⟨b, hb0, _, hxv⟩ := hmem_pair v x hxt
          have hx0 : x = 0 := by
            by_contra hne
            have ha_pos : 0 < a := lt_of_le_of_ne ha0 (fun h => hne (by rw [hxu, ← h, zero_smul]))
            have hb_pos : 0 < b := lt_of_le_of_ne hb0 (fun h => hne (by rw [hxv, ← h, zero_smul]))
            have hscaled : (a / b) • u = v := by
              rw [div_eq_mul_inv, mul_comm, mul_smul, ← hxu, hxv, inv_smul_smul₀ (ne_of_gt hb_pos)]
            exact hray u hu v hv huv (a / b) (div_pos ha_pos hb_pos) hscaled
          subst hx0
          exact subset_convexHull ℝ _ (by simp)

/-- The faces of `starComplex L h0 hray` are `{0}`, `{v}`, and `{0, v}` for `v ∈ L`. -/
theorem starComplex_faces_iff (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) (s : Finset Plane) :
    s ∈ (starComplex L h0 hray).faces ↔
      s = {0} ∨ (∃ v ∈ L, s = {v}) ∨ (∃ v ∈ L, s = {0, v}) := by
  exact Iff.rfl

/-- Faces of `starComplex` are finite. -/
theorem starComplex_faces_finite (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) :
    (starComplex L h0 hray).faces.Finite := by
  have hsub : (starComplex L h0 hray).faces ⊆
      ({({0} : Finset Plane)} ∪ L.image (fun v => {v}) ∪ L.image (fun v => {0, v}) :
        Finset (Finset Plane)) := by
    intro s hs
    simp only [Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_image]
    rcases hs with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨v, hv, rfl⟩
  exact (Finset.finite_toSet _).subset hsub

/-- Vertices of `starComplex` are `{0} ∪ L`. -/
theorem starComplex_vertices (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) :
    (starComplex L h0 hray).vertices = insert 0 (L : Set Plane) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_vertices]
  change (({x} : Finset Plane) = {0} ∨ (∃ v ∈ L, ({x} : Finset Plane) = {v}) ∨
      (∃ v ∈ L, ({x} : Finset Plane) = {0, v})) ↔ x = 0 ∨ x ∈ L
  constructor
  · rintro (h | ⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact Or.inl (Finset.singleton_injective h)
    · exact Or.inr ((Finset.singleton_injective h) ▸ hv)
    · have h0x : (0 : Plane) ∈ ({x} : Finset Plane) := h ▸ Finset.mem_insert_self 0 {v}
      have hvx : v ∈ ({x} : Finset Plane) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hx0 : 0 = x := Finset.mem_singleton.mp h0x
      have hxv : v = x := Finset.mem_singleton.mp hvx
      exact absurd (hx0.trans hxv.symm ▸ hv) h0
  · rintro (rfl | hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)

/-- Membership in `(starComplex L h0 hray).vertices`. -/
private theorem mem_starComplex_vertices_iff (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) (x : Plane) :
    x ∈ (starComplex L h0 hray).vertices ↔ x = 0 ∨ x ∈ L := by
  rw [starComplex_vertices]; rfl

/-- The 1-skeleton of `starComplex` is connected. -/
theorem starComplex_connected (L : Finset Plane) (h0 : (0 : Plane) ∉ L)
    (hray : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v) :
    (oneSkeleton (starComplex L h0 hray)).Connected := by
  have h0v : (0 : Plane) ∈ (starComplex L h0 hray).vertices := by
    rw [starComplex_vertices]; exact Set.mem_insert 0 _
  let _ : Nonempty (starComplex L h0 hray).vertices := ⟨⟨0, h0v⟩⟩
  refine ⟨fun u v => ?_⟩
  have hto0 : ∀ w : (starComplex L h0 hray).vertices,
      (oneSkeleton (starComplex L h0 hray)).Reachable w ⟨0, h0v⟩ := fun w => by
    have hw := (mem_starComplex_vertices_iff L h0 hray w.1).mp w.2
    rcases hw with hw0 | hwl
    · have hweq : w = ⟨0, h0v⟩ := Subtype.ext hw0
      rw [hweq]
    · have hne : w ≠ ⟨0, h0v⟩ := fun h =>
        h0 (by have h0w : w.1 = 0 := congrArg Subtype.val h; rwa [← h0w])
      refine SimpleGraph.Adj.reachable ((oneSkeleton_adj_iff _ _ _).mpr ⟨hne, ?_⟩)
      change ({w.1, 0} = {0} ∨ (∃ x ∈ L, ({w.1, 0} : Finset Plane) = {x}) ∨
        (∃ x ∈ L, ({w.1, 0} : Finset Plane) = {0, x}))
      exact Or.inr (Or.inr ⟨w.1, hwl, Finset.pair_comm _ _⟩)
  exact (hto0 u).trans (hto0 v).symm

/-- Two `starComplex` complexes connected by a bijection `eL : L₁ ≃ L₂` on leaves share the same
underlying abstract simplicial complex. -/
noncomputable def starComplexSameAbstract
    {L₁ L₂ : Finset Plane} {h0₁ : (0 : Plane) ∉ L₁} {h0₂ : (0 : Plane) ∉ L₂}
    {hr₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    {hr₂ : ∀ u ∈ L₂, ∀ v ∈ L₂, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    (eL : L₁ ≃ L₂) :
    SameAbstractComplex (starComplex L₁ h0₁ hr₁) (starComplex L₂ h0₂ hr₂) := by
  classical
  let K₁ := starComplex L₁ h0₁ hr₁
  let K₂ := starComplex L₂ h0₂ hr₂
  have h0_1 : (0 : Plane) ∈ K₁.vertices := by rw [starComplex_vertices]; exact Set.mem_insert 0 _
  have h0_2 : (0 : Plane) ∈ K₂.vertices := by rw [starComplex_vertices]; exact Set.mem_insert 0 _
  let toFun : K₁.vertices → K₂.vertices := fun v =>
    if hv : v.1 ∈ L₁ then ⟨(eL ⟨v.1, hv⟩).1, by
      rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 (eL ⟨v.1, hv⟩).2⟩
    else ⟨0, h0_2⟩
  let invFun : K₂.vertices → K₁.vertices := fun v =>
    if hv : v.1 ∈ L₂ then ⟨(eL.symm ⟨v.1, hv⟩).1, by
      rw [starComplex_vertices]; exact Set.mem_insert_of_mem 0 (eL.symm ⟨v.1, hv⟩).2⟩
    else ⟨0, h0_1⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    dsimp only [toFun, invFun]
    by_cases hv : v.1 ∈ L₁
    · simp only [hv, ↓reduceDIte, (eL ⟨v.1, hv⟩).2]
      exact Subtype.ext (by simp)
    · have hv2 : v.1 ∈ insert (0 : Plane) (L₁ : Set Plane) := by
        rw [← starComplex_vertices L₁ h0₁ hr₁]; exact v.2
      have hv0 : v.1 = 0 := hv2.resolve_right hv
      simp only [hv, ↓reduceDIte, h0₂]
      exact Subtype.ext hv0.symm
  have hright : Function.RightInverse invFun toFun := by
    intro v
    dsimp only [toFun, invFun]
    by_cases hv : v.1 ∈ L₂
    · simp only [hv, ↓reduceDIte, (eL.symm ⟨v.1, hv⟩).2]
      exact Subtype.ext (by simp)
    · have hv2 : v.1 ∈ insert (0 : Plane) (L₂ : Set Plane) := by
        rw [← starComplex_vertices L₂ h0₂ hr₂]; exact v.2
      have hv0 : v.1 = 0 := hv2.resolve_right hv
      simp only [hv, ↓reduceDIte, h0₁]
      exact Subtype.ext hv0.symm
  let eqv : K₁.vertices ≃ K₂.vertices := ⟨toFun, invFun, hleft, hright⟩
  have hmap0 : eqv ⟨0, h0_1⟩ = ⟨0, h0_2⟩ := by
    change toFun ⟨0, h0_1⟩ = ⟨0, h0_2⟩
    simp [toFun, h0₁]
  refine ⟨eqv, fun s => ?_⟩
  have hfaces_iff : ∀ (K : Geometry.SimplicialComplex ℝ Plane) (L : Finset Plane)
      (h0 : (0 : Plane) ∉ L) (hr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v)
      (_hK : K = starComplex L h0 hr) (t : Finset K.vertices),
      (t.image Subtype.val) ∈ K.faces ↔
        t.Nonempty ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x.1 = 0 ∨ y.1 = 0 := by
    rintro _ L h0 hr rfl t
    constructor
    · intro ht
      have hne : t.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he
        exact (starComplex L h0 hr).empty_notMem (by simpa using ht)
      refine ⟨hne, fun x hx y hy hxy => ?_⟩
      rcases ht with h | ⟨v, _, h⟩ | ⟨v, _, h⟩
      · exact Or.inl (Finset.mem_singleton.mp (h ▸ Finset.mem_image_of_mem _ hx))
      · have hxv : x.1 = v := Finset.mem_singleton.mp (h ▸ Finset.mem_image_of_mem _ hx)
        have hyv : y.1 = v := Finset.mem_singleton.mp (h ▸ Finset.mem_image_of_mem _ hy)
        exact absurd (Subtype.ext (hxv.trans hyv.symm)) hxy
      · have hxm : x.1 ∈ ({0, v} : Finset Plane) := h ▸ Finset.mem_image_of_mem _ hx
        have hym : y.1 ∈ ({0, v} : Finset Plane) := h ▸ Finset.mem_image_of_mem _ hy
        rcases Finset.mem_insert.mp hxm with hx0 | hxv
        · exact Or.inl hx0
        · rcases Finset.mem_insert.mp hym with hy0 | hyv
          · exact Or.inr hy0
          · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hxv).trans
              (Finset.mem_singleton.mp hyv).symm)) hxy
    · rintro ⟨⟨x₀, hx₀⟩, hpair⟩
      by_cases hnon0 : ∃ v ∈ t, v.1 ≠ 0
      · obtain ⟨v, hvt, hv0⟩ := hnon0
        have hv2 : v.1 ∈ insert (0 : Plane) (L : Set Plane) := by
          rw [← starComplex_vertices L h0 hr]; exact v.2
        have hvL : v.1 ∈ L := hv2.resolve_left hv0
        have hall : ∀ y ∈ t, y.1 = 0 ∨ y = v := fun y hy => by
          by_cases hyv : y = v
          · exact Or.inr hyv
          · exact Or.inl ((hpair y hy v hvt hyv).resolve_right hv0)
        by_cases h0t : ∃ z ∈ t, z.1 = 0
        · obtain ⟨z, hzt, hz0⟩ := h0t
          right; right
          refine ⟨v.1, hvL, ?_⟩
          ext p
          simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, hyt, rfl⟩
            rcases hall y hyt with hy0 | rfl
            · exact Or.inl hy0
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨z, hzt, hz0⟩
            · exact ⟨v, hvt, rfl⟩
        · push Not at h0t
          right; left
          refine ⟨v.1, hvL, ?_⟩
          ext p
          simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨y, hyt, rfl⟩
            rcases hall y hyt with hy0 | rfl
            · exact absurd hy0 (h0t y hyt)
            · rfl
          · rintro rfl
            exact ⟨v, hvt, rfl⟩
      · push Not at hnon0
        left
        ext p
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨y, hyt, rfl⟩; exact hnon0 y hyt
        · rintro rfl; exact ⟨x₀, hx₀, hnon0 x₀ hx₀⟩
  rw [hfaces_iff K₁ L₁ h0₁ hr₁ rfl s]
  have himg_eq : s.image (fun v => (eqv v).1) = (s.image eqv).image Subtype.val := by
    rw [Finset.image_image]; rfl
  rw [himg_eq, hfaces_iff K₂ L₂ h0₂ hr₂ rfl (s.image eqv)]
  have hzero_iff : ∀ v : K₁.vertices, (eqv v).1 = 0 ↔ v.1 = 0 := fun v => by
    constructor
    · intro h
      have : eqv v = eqv ⟨0, h0_1⟩ := Subtype.ext (h.trans (congrArg Subtype.val hmap0).symm)
      exact congrArg Subtype.val (eqv.injective this)
    · intro h
      have : v = ⟨0, h0_1⟩ := Subtype.ext h
      rw [this, hmap0]
  constructor
  · rintro ⟨hne, hp⟩
    refine ⟨hne.image eqv, ?_⟩
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hxy' : x' ≠ y' := fun h => hxy (congrArg eqv h)
    rcases hp x' hx' y' hy' hxy' with hx0 | hy0
    · exact Or.inl ((hzero_iff x').mpr hx0)
    · exact Or.inr ((hzero_iff y').mpr hy0)
  · rintro ⟨hne, hp⟩
    refine ⟨Finset.image_nonempty.mp hne, ?_⟩
    intro x hx y hy hxy
    have hxy' : eqv x ≠ eqv y := fun h => hxy (eqv.injective h)
    rcases hp (eqv x) (Finset.mem_image_of_mem _ hx) (eqv y) (Finset.mem_image_of_mem _ hy) hxy'
      with hx0 | hy0
    · exact Or.inl ((hzero_iff x).mp hx0)
    · exact Or.inr ((hzero_iff y).mp hy0)

private theorem starComplexSameAbstract_zero
    {L₁ L₂ : Finset Plane} {h0₁ : (0 : Plane) ∉ L₁} {h0₂ : (0 : Plane) ∉ L₂}
    {hr₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    {hr₂ : ∀ u ∈ L₂, ∀ v ∈ L₂, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    (eL : L₁ ≃ L₂) (v : (starComplex L₁ h0₁ hr₁).vertices) (hv0 : v.1 = 0) :
    ((starComplexSameAbstract (h0₁ := h0₁) (h0₂ := h0₂) (hr₁ := hr₁) (hr₂ := hr₂) eL).toEquiv v).1 =
      0 := by
  unfold starComplexSameAbstract
  simp only [Equiv.coe_fn_mk, hv0, h0₁, ↓reduceDIte]

private theorem starComplexSameAbstract_leaf
    {L₁ L₂ : Finset Plane} {h0₁ : (0 : Plane) ∉ L₁} {h0₂ : (0 : Plane) ∉ L₂}
    {hr₁ : ∀ u ∈ L₁, ∀ v ∈ L₁, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    {hr₂ : ∀ u ∈ L₂, ∀ v ∈ L₂, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v}
    (eL : L₁ ≃ L₂) (v : (starComplex L₁ h0₁ hr₁).vertices) (hvL : v.1 ∈ L₁) :
    ((starComplexSameAbstract (h0₁ := h0₁) (h0₂ := h0₂) (hr₁ := hr₁) (hr₂ := hr₂) eL).toEquiv v).1 =
      (eL ⟨v.1, hvL⟩).1 := by
  unfold starComplexSameAbstract
  simp only [Equiv.coe_fn_mk, hvL, ↓reduceDIte]

/-- Helper: checking `t • u ≠ v` for all `t > 0` via cross product or negative dot product. -/
private theorem not_pos_smul_of_cross_or_opp {u v : Plane}
    (h : u 0 * v 1 ≠ u 1 * v 0 ∨ u 0 * v 0 + u 1 * v 1 < 0) :
    ∀ t : ℝ, 0 < t → t • u ≠ v := by
  intro t ht huv
  have h0 : t * u 0 = v 0 := by simpa [PiLp.smul_apply] using congrArg (fun p : Plane => p 0) huv
  have h1 : t * u 1 = v 1 := by simpa [PiLp.smul_apply] using congrArg (fun p : Plane => p 1) huv
  rcases h with hcross | hdot
  · exact hcross (by rw [← h0, ← h1]; ring)
  · have hnn : 0 ≤ u 0 * v 0 + u 1 * v 1 := by
      rw [← h0, ← h1]
      have : u 0 * (t * u 0) + u 1 * (t * u 1) = t * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [this]
      exact mul_nonneg (le_of_lt ht) (by positivity)
    linarith

/-- **Proposition 4.3 Counterexample (Full PHT, `main.tex` L783–L789)**: there exist two finite,
connected geometric simplicial complexes `K₁, K₂ ⊂ ℝ²` with the same underlying abstract complex
and `∀ v, ‖f₁(v) - f₂(v)‖_∞ ≤ 1`, yet `d_B^{full}(PHT(K₁), PHT(K₂)) > 2π · 1` (in fact `= 8`). -/
theorem prop_pht_stability_full_linf_counterexample :
    ∃ (K₁ K₂ : Geometry.SimplicialComplex ℝ Plane)
      (h₁ : K₁.faces.Finite) (hne₁ : K₁.vertices.Nonempty)
      (h₂ : K₂.faces.Finite) (hne₂ : K₂.vertices.Nonempty)
      (e : SameAbstractComplex K₁ K₂),
      (oneSkeleton K₁).Connected ∧ (oneSkeleton K₂).Connected ∧
      (∀ v : K₁.vertices, planeLinfNorm (v.1 - (e.toEquiv v).1) ≤ 1) ∧
      2 * Real.pi * 1 < integratedFullBottleneckDist K₁ h₁ hne₁ K₂ h₂ hne₂ := by
  let p₁ : Fin 4 → Plane :=
    ![mkPlane 10 10, mkPlane 10 (-10), mkPlane (-10) 10, mkPlane (-10) (-10)]
  let p₂ : Fin 4 → Plane :=
    ![mkPlane 11 11, mkPlane 11 (-11), mkPlane (-11) 11, mkPlane (-11) (-11)]
  have hp1_inj : Function.Injective p₁ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      solve
        | norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one] at h0
        | norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one] at h1
  have hp2_inj : Function.Injective p₂ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      solve
        | norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one] at h0
        | norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one] at h1
  let L₁ : Finset Plane := Finset.univ.image p₁
  let L₂ : Finset Plane := Finset.univ.image p₂
  have h01 : (0 : Plane) ∉ L₁ := by
    simp only [L₁, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := congrArg (fun p : Plane => p 0) hi
    fin_cases i <;> norm_num [p₁, mkPlane_apply_zero] at h0
  have h02 : (0 : Plane) ∉ L₂ := by
    simp only [L₂, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := congrArg (fun p : Plane => p 0) hi
    fin_cases i <;> norm_num [p₂, mkPlane_apply_zero] at h0
  have hr1 : ∀ u ∈ L₁, ∀ v ∈ L₁, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    refine not_pos_smul_of_cross_or_opp ?_
    fin_cases i <;> fin_cases j
    all_goals solve
      | exact absurd rfl huv
      | (left; norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one])
      | (right; norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one])
  have hr2 : ∀ u ∈ L₂, ∀ v ∈ L₂, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    refine not_pos_smul_of_cross_or_opp ?_
    fin_cases i <;> fin_cases j
    all_goals solve
      | exact absurd rfl huv
      | (left; norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one])
      | (right; norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one])
  let K₁ := starComplex L₁ h01 hr1
  let K₂ := starComplex L₂ h02 hr2
  have hfin₁ := starComplex_faces_finite L₁ h01 hr1
  have hfin₂ := starComplex_faces_finite L₂ h02 hr2
  have hne₁ : K₁.vertices.Nonempty := ⟨0, by rw [starComplex_vertices]; exact Set.mem_insert 0 _⟩
  have hne₂ : K₂.vertices.Nonempty := ⟨0, by rw [starComplex_vertices]; exact Set.mem_insert 0 _⟩
  let f₁ : Fin 4 ≃ L₁ := Equiv.ofBijective
    (fun i : Fin 4 => (⟨p₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : L₁))
    ⟨fun i j h => hp1_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let f₂ : Fin 4 ≃ L₂ := Equiv.ofBijective
    (fun i : Fin 4 => (⟨p₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : L₂))
    ⟨fun i j h => hp2_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let eL : L₁ ≃ L₂ := f₁.symm.trans f₂
  let e := starComplexSameAbstract (h0₁ := h01) (h0₂ := h02) (hr₁ := hr1) (hr₂ := hr2) eL
  refine ⟨K₁, K₂, hfin₁, hne₁, hfin₂, hne₂, e,
    starComplex_connected L₁ h01 hr1, starComplex_connected L₂ h02 hr2, ?_, ?_⟩
  · intro v
    have hv := (mem_starComplex_vertices_iff L₁ h01 hr1 v.1).mp v.2
    rcases hv with hv0 | hvL
    · rw [starComplexSameAbstract_zero eL v hv0, hv0, sub_zero, planeLinfNorm_zero]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvL
      have hev : (e.toEquiv v).1 = p₂ i := by
        rw [starComplexSameAbstract_leaf eL v hvL]
        have hsub : (⟨v.1, hvL⟩ : L₁) = f₁ i := Subtype.ext hi.symm
        rw [hsub]
        simp only [eL, Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      rw [← hi, hev]
      fin_cases i <;> simp [p₁, p₂, planeLinfNorm_sub_mkPlane] <;> norm_num
  · have hmin_eq : ∀ (c : ℝ) (_hc : 0 < c) (p : Fin 4 → Plane)
        (hp : p = ![mkPlane c c, mkPlane c (-c), mkPlane (-c) c, mkPlane (-c) (-c)])
        (L : Finset Plane) (hL : L = Finset.univ.image p)
        (h0 : (0 : Plane) ∉ L) (hr : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v)
        (hfin : (starComplex L h0 hr).faces.Finite)
        (hne : (starComplex L h0 hr).vertices.Nonempty) (θ : ℝ),
        phtMinHeight (starComplex L h0 hr) hfin hne θ = -c * (|Real.cos θ| + |Real.sin θ|) := by
      intro c hc p hp L hL h0 hr hfin hne θ
      refine le_antisymm ?_ ?_
      · have hex : ∃ i : Fin 4,
            heightFn (unitVec θ) (p i) = -c * (|Real.cos θ| + |Real.sin θ|) := by
          by_cases hcos : 0 ≤ Real.cos θ <;> by_cases hsin : 0 ≤ Real.sin θ
          · refine ⟨3, ?_⟩
            rw [hp, heightFn_unitVec, abs_of_nonneg hcos, abs_of_nonneg hsin]
            simp [mkPlane_apply_zero, mkPlane_apply_one]; ring
          · refine ⟨2, ?_⟩
            rw [hp, heightFn_unitVec, abs_of_nonneg hcos, abs_of_neg (lt_of_not_ge hsin)]
            simp [mkPlane_apply_zero, mkPlane_apply_one]; ring
          · refine ⟨1, ?_⟩
            rw [hp, heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos), abs_of_nonneg hsin]
            simp [mkPlane_apply_zero, mkPlane_apply_one]; ring
          · refine ⟨0, ?_⟩
            rw [hp, heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos),
              abs_of_neg (lt_of_not_ge hsin)]
            simp [mkPlane_apply_zero, mkPlane_apply_one]; ring
        obtain ⟨i, hi⟩ := hex
        rw [← hi]
        have hmem : p i ∈ (starComplex L h0 hr).vertices := by
          rw [starComplex_vertices, hL]
          exact Set.mem_insert_of_mem 0 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact phtMinHeight_le (starComplex L h0 hr) hfin hne θ ⟨p i, hmem⟩
      · obtain ⟨v, hv⟩ := exists_phtMinHeight_eq (starComplex L h0 hr) hfin hne θ
        rw [← hv]
        have hv_mem := (mem_starComplex_vertices_iff L h0 hr v.1).mp v.2
        rcases hv_mem with hv0 | hvL
        · rw [hv0, heightFn_zero]
          nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
        · have hvL' : v.1 ∈ Finset.univ.image p := by rw [← hL]; exact hvL
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvL'
          rw [← hi, hp, heightFn_unitVec]
          fin_cases i <;> simp [mkPlane_apply_zero, mkPlane_apply_one]
          all_goals nlinarith [le_abs_self (Real.cos θ), neg_le_abs (Real.cos θ),
            le_abs_self (Real.sin θ), neg_le_abs (Real.sin θ)]
    have hpt_ge : ∀ θ : ℝ,
        |Real.cos θ| + |Real.sin θ| ≤ phtPointwiseFullDist K₁ hfin₁ hne₁ K₂ hfin₂ hne₂ θ := by
      intro θ
      have hm1 := hmin_eq 10 (by norm_num) p₁ rfl L₁ rfl h01 hr1 hfin₁ hne₁ θ
      have hm2 := hmin_eq 11 (by norm_num) p₂ rfl L₂ rfl h02 hr2 hfin₂ hne₂ θ
      have hle := abs_phtMinHeight_sub_le_phtPointwiseFullDist K₁ hfin₁ hne₁ K₂ hfin₂ hne₂ θ
      rw [hm1, hm2] at hle
      have hdiff : -10 * (|Real.cos θ| + |Real.sin θ|) - -11 * (|Real.cos θ| + |Real.sin θ|) =
          |Real.cos θ| + |Real.sin θ| := by ring
      rw [hdiff, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hle
      exact hle
    have hmono := integratedFullBottleneckDist_ge_of_le K₁ hfin₁ hne₁ K₂ hfin₂ hne₂
      (g := fun θ => |Real.cos θ| + |Real.sin θ|)
      ((Real.continuous_cos.abs.add Real.continuous_sin.abs).intervalIntegrable 0 (2 * Real.pi))
      (fun θ _ => hpt_ge θ)
    rw [integral_abs_cos_add_abs_sin] at hmono
    have hpi := Real.pi_lt_d2
    linarith

/-- **Proposition 4.3 Counterexample (Finite Diagrams Only, `main.tex` L783–L789)**: even when
comparing ONLY the finite persistence diagrams `Dgm_0^fin` (excluding the essential feature),
there exist two finite, connected geometric simplicial complexes `K₁, K₂ ⊂ ℝ²` with the same
underlying abstract complex and `∀ v, ‖f₁(v) - f₂(v)‖_∞ ≤ 1`, yet
`d_B(PHT(K₁), PHT(K₂)) > 2π · 1` (in fact `≥ 7 > 2π`). -/
theorem prop_pht_stability_finite_linf_counterexample :
    ∃ (K₁ K₂ : Geometry.SimplicialComplex ℝ Plane)
      (h₁ : K₁.faces.Finite) (h₂ : K₂.faces.Finite)
      (e : SameAbstractComplex K₁ K₂),
      (oneSkeleton K₁).Connected ∧ (oneSkeleton K₂).Connected ∧
      (∀ v : K₁.vertices, planeLinfNorm (v.1 - (e.toEquiv v).1) ≤ 1) ∧
      2 * Real.pi * 1 < integratedBottleneckDist K₁ h₁ K₂ h₂ := by
  let p₁ : Fin 8 → Plane :=
    ![mkPlane 10 10, mkPlane (39 / 4) 10,
      mkPlane 10 (-10), mkPlane (39 / 4) (-10),
      mkPlane (-10) 10, mkPlane (-(39 / 4)) 10,
      mkPlane (-10) (-10), mkPlane (-(39 / 4)) (-10)]
  let p₂ : Fin 8 → Plane :=
    ![mkPlane 11 11, mkPlane (43 / 4) 11,
      mkPlane 11 (-11), mkPlane (43 / 4) (-11),
      mkPlane (-11) 11, mkPlane (-(43 / 4)) 11,
      mkPlane (-11) (-11), mkPlane (-(43 / 4)) (-11)]
  have hp1_inj : Function.Injective p₁ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      solve
        | norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one] at h0
        | norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one] at h1
  have hp2_inj : Function.Injective p₂ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun p : Plane => p 0) h
      have h1 := congrArg (fun p : Plane => p 1) h
      solve
        | norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one] at h0
        | norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one] at h1
  let L₁ : Finset Plane := Finset.univ.image p₁
  let L₂ : Finset Plane := Finset.univ.image p₂
  have h01 : (0 : Plane) ∉ L₁ := by
    simp only [L₁, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := congrArg (fun p : Plane => p 0) hi
    fin_cases i <;> norm_num [p₁, mkPlane_apply_zero] at h0
  have h02 : (0 : Plane) ∉ L₂ := by
    simp only [L₂, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have h0 := congrArg (fun p : Plane => p 0) hi
    fin_cases i <;> norm_num [p₂, mkPlane_apply_zero] at h0
  have hr1 : ∀ u ∈ L₁, ∀ v ∈ L₁, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    refine not_pos_smul_of_cross_or_opp ?_
    fin_cases i <;> fin_cases j
    all_goals solve
      | exact absurd rfl huv
      | (left; norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one])
      | (right; norm_num [p₁, mkPlane_apply_zero, mkPlane_apply_one])
  have hr2 : ∀ u ∈ L₂, ∀ v ∈ L₂, u ≠ v → ∀ t : ℝ, 0 < t → t • u ≠ v := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    refine not_pos_smul_of_cross_or_opp ?_
    fin_cases i <;> fin_cases j
    all_goals solve
      | exact absurd rfl huv
      | (left; norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one])
      | (right; norm_num [p₂, mkPlane_apply_zero, mkPlane_apply_one])
  let K₁ := starComplex L₁ h01 hr1
  let K₂ := starComplex L₂ h02 hr2
  have hfin₁ := starComplex_faces_finite L₁ h01 hr1
  have hfin₂ := starComplex_faces_finite L₂ h02 hr2
  let f₁ : Fin 8 ≃ L₁ := Equiv.ofBijective
    (fun i : Fin 8 => (⟨p₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : L₁))
    ⟨fun i j h => hp1_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let f₂ : Fin 8 ≃ L₂ := Equiv.ofBijective
    (fun i : Fin 8 => (⟨p₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : L₂))
    ⟨fun i j h => hp2_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
  let eL : L₁ ≃ L₂ := f₁.symm.trans f₂
  let e := starComplexSameAbstract (h0₁ := h01) (h0₂ := h02) (hr₁ := hr1) (hr₂ := hr2) eL
  refine ⟨K₁, K₂, hfin₁, hfin₂, e,
    starComplex_connected L₁ h01 hr1, starComplex_connected L₂ h02 hr2, ?_, ?_⟩
  · intro v
    have hv := (mem_starComplex_vertices_iff L₁ h01 hr1 v.1).mp v.2
    rcases hv with hv0 | hvL
    · rw [starComplexSameAbstract_zero eL v hv0, hv0, sub_zero, planeLinfNorm_zero]
      norm_num
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvL
      have hev : (e.toEquiv v).1 = p₂ i := by
        rw [starComplexSameAbstract_leaf eL v hvL]
        have hsub : (⟨v.1, hvL⟩ : L₁) = f₁ i := Subtype.ext hi.symm
        rw [hsub]
        simp only [eL, Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      rw [← hi, hev]
      fin_cases i <;> simp [p₁, p₂, planeLinfNorm_sub_mkPlane] <;> norm_num
  · let _ : Finite K₁.vertices := (finite_vertices_of_finite_faces K₁ hfin₁).to_subtype
    let _ : Finite K₂.vertices := (finite_vertices_of_finite_faces K₂ hfin₂).to_subtype
    have hpt_ge : ∀ θ : ℝ,
        (3 / 4 : ℝ) * |Real.cos θ| + |Real.sin θ| ≤ phtPointwiseDist K₁ hfin₁ K₂ hfin₂ θ := by
      intro θ
      let c : ℝ := -(43 / 4) * |Real.cos θ| - 11 * |Real.sin θ|
      have hc_neg : c < 0 := by
        have hpos : 0 < |Real.cos θ| + |Real.sin θ| := by
          have hsq : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
          by_contra hle
          push Not at hle
          have h1 : Real.cos θ = 0 := abs_eq_zero.mp (by
            linarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)])
          have h2 : Real.sin θ = 0 := abs_eq_zero.mp (by
            linarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)])
          rw [h1, h2] at hsq; norm_num at hsq
        dsimp only [c]
        nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      have hK1_ge : ∀ v : K₁.vertices,
          -10 * (|Real.cos θ| + |Real.sin θ|) ≤ heightFn (unitVec θ) v.1 := by
        intro v
        have hv := (mem_starComplex_vertices_iff L₁ h01 hr1 v.1).mp v.2
        rcases hv with hv0 | hvL
        · rw [hv0, heightFn_zero]
          nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvL
          rw [← hi, heightFn_unitVec]
          fin_cases i <;> simp [p₁, mkPlane_apply_zero, mkPlane_apply_one]
          all_goals nlinarith [le_abs_self (Real.cos θ), neg_le_abs (Real.cos θ),
            le_abs_self (Real.sin θ), neg_le_abs (Real.sin θ)]
      have hK2_gt : ∀ v : K₂.vertices, -100 < heightFn (unitVec θ) v.1 := by
        intro v
        have hcs := abs_heightFn_sub_le_linf θ v.1 0
        rw [heightFn_zero, sub_zero, sub_zero] at hcs
        have hlinf : planeLinfNorm v.1 ≤ 11 := by
          have hv := (mem_starComplex_vertices_iff L₂ h02 hr2 v.1).mp v.2
          rcases hv with hv0 | hvL
          · rw [hv0, planeLinfNorm_zero]; norm_num
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvL
            rw [← hi]
            fin_cases i <;> simp [p₂, planeLinfNorm_mkPlane] <;> norm_num
        have htrig : |Real.cos θ| + |Real.sin θ| ≤ 2 := by
          linarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ]
        have hle := hcs.trans (mul_le_mul htrig hlinf (planeLinfNorm_nonneg _) (by norm_num))
        linarith [(abs_le.mp hle).1]
      have hex_pair : ∃ u v : K₂.vertices, u ≠ v ∧
          heightFn (unitVec θ) u.1 ≤ c ∧ heightFn (unitVec θ) v.1 ≤ c := by
        let mkV : Fin 8 → K₂.vertices := fun i =>
          ⟨p₂ i, (by
            rw [starComplex_vertices]
            exact Set.mem_insert_of_mem 0 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
        by_cases hcos : 0 ≤ Real.cos θ <;> by_cases hsin : 0 ≤ Real.sin θ
        · refine ⟨mkV 6, mkV 7, (fun h => by
              have := hp2_inj (show p₂ 6 = p₂ 7 from congrArg Subtype.val h); cases this), ?_, ?_⟩
          · dsimp only [c]; rw [heightFn_unitVec, abs_of_nonneg hcos, abs_of_nonneg hsin]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]; linarith
          · dsimp only [c]; rw [heightFn_unitVec, abs_of_nonneg hcos, abs_of_nonneg hsin]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]
        · refine ⟨mkV 4, mkV 5, (fun h => by
              have := hp2_inj (show p₂ 4 = p₂ 5 from congrArg Subtype.val h); cases this), ?_, ?_⟩
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_nonneg hcos, abs_of_neg (lt_of_not_ge hsin)]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]; linarith
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_nonneg hcos, abs_of_neg (lt_of_not_ge hsin)]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]
        · refine ⟨mkV 2, mkV 3, (fun h => by
              have := hp2_inj (show p₂ 2 = p₂ 3 from congrArg Subtype.val h); cases this), ?_, ?_⟩
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos), abs_of_nonneg hsin]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]; linarith
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos), abs_of_nonneg hsin]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]
        · refine ⟨mkV 0, mkV 1, (fun h => by
              have := hp2_inj (show p₂ 0 = p₂ 1 from congrArg Subtype.val h); cases this), ?_, ?_⟩
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos), abs_of_neg (lt_of_not_ge hsin)]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]; linarith
          · dsimp only [c]
            rw [heightFn_unitVec, abs_of_neg (lt_of_not_ge hcos), abs_of_neg (lt_of_not_ge hsin)]
            simp [mkV, p₂, mkPlane_apply_zero, mkPlane_apply_one]
      obtain ⟨u, v, huv, hu, hv⟩ := hex_pair
      have hnr : ¬(sublevelGraph (oneSkeleton K₂)
          (fun w : K₂.vertices => heightFn (unitVec θ) w.1) (c / 2)).Reachable
          ⟨u, by linarith⟩ ⟨v, by linarith⟩ := by
        rintro ⟨w⟩
        cases w with
        | nil => exact huv rfl
        | @cons _ m _ hadj _ =>
          have hadj' := (oneSkeleton_adj_iff K₂ u m.1).mp
            ((sublevelGraph_adj_iff _ _ _ _ _).mp hadj)
          have hface : ({u.1, m.1.1} : Finset Plane) ∈ K₂.faces := hadj'.2
          have h0_mem : u.1 = 0 ∨ m.1.1 = 0 := by
            rcases hface with h | ⟨x, _, h⟩ | ⟨x, _, h⟩
            · exact Or.inl (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self _ _))
            · have ha : u.1 = x := Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self _ _)
              have hm : m.1.1 = x :=
                Finset.mem_singleton.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              exact absurd (Subtype.ext (ha.trans hm.symm)) hadj'.1
            · have ha : u.1 ∈ ({0, x} : Finset Plane) := h ▸ Finset.mem_insert_self _ _
              have hm : m.1.1 ∈ ({0, x} : Finset Plane) :=
                h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.mp ha with ha0 | hax
              · exact Or.inl ha0
              · rcases Finset.mem_insert.mp hm with hm0 | hmx
                · exact Or.inr hm0
                · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hax).trans
                    (Finset.mem_singleton.mp hmx).symm)) hadj'.1
          rcases h0_mem with ha0 | hm0
          · rw [ha0, heightFn_zero] at hu; linarith
          · have hm_le : heightFn (unitVec θ) m.1.1 ≤ c / 2 := m.2
            rw [hm0, heightFn_zero] at hm_le; linarith
      have hconn0 : (sublevelGraph (oneSkeleton K₂)
          (fun w : K₂.vertices => heightFn (unitVec θ) w.1) 0).Connected := by
        have h0v : (0 : Plane) ∈ K₂.vertices := by
          rw [starComplex_vertices]; exact Set.mem_insert 0 _
        let v0 : {w : K₂.vertices // heightFn (unitVec θ) w.1 ≤ 0} :=
          ⟨⟨0, h0v⟩, by simp [heightFn_zero]⟩
        let _ : Nonempty {w : K₂.vertices // heightFn (unitVec θ) w.1 ≤ 0} := ⟨v0⟩
        refine ⟨fun a b => ?_⟩
        have hto0 : ∀ x, (sublevelGraph (oneSkeleton K₂)
            (fun w : K₂.vertices => heightFn (unitVec θ) w.1) 0).Reachable x v0 := fun x => by
          have hx := (mem_starComplex_vertices_iff L₂ h02 hr2 x.1.1).mp x.1.2
          rcases hx with hx0 | hxL
          · have hxeq : x = v0 := Subtype.ext (Subtype.ext hx0)
            rw [hxeq]
          · have hne : x.1 ≠ v0.1 := fun h =>
              h02 (by have h0x : x.1.1 = 0 := congrArg Subtype.val h; rwa [← h0x])
            refine SimpleGraph.Adj.reachable ((sublevelGraph_adj_iff _ _ _ _ _).mpr
              ((oneSkeleton_adj_iff _ _ _).mpr ⟨hne, ?_⟩))
            exact Or.inr (Or.inr ⟨x.1.1, hxL, Finset.pair_comm _ _⟩)
        exact (hto0 a).trans (hto0 b).symm
      obtain ⟨q, hq_mem, _, hq1_le, hq2_gt, _⟩ := exists_mem_dgm0Finite_of_merge
        (oneSkeleton K₂) (fun w : K₂.vertices => heightFn (unitVec θ) w.1)
        (a₁ := -100) (a₂ := c) (b₁ := c / 2) (b₂ := 0)
        (by linarith [hK2_gt u]) (by linarith) (by linarith) hK2_gt hu hv hnr hconn0
      refine phtPointwiseDist_ge_of_lower_birth K₁ hfin₁ K₂ hfin₂ θ hK1_ge hq_mem ?_ ?_
      · dsimp only [c] at hq1_le
        linarith
      · dsimp only [c] at hq1_le hq2_gt
        nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
    have hfun_int : IntervalIntegrable
        (fun θ : ℝ => (3 / 4 : ℝ) * |Real.cos θ| + |Real.sin θ|)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuous_const.mul Real.continuous_cos.abs).add
        Real.continuous_sin.abs).intervalIntegrable 0 (2 * Real.pi)
    have hmono := integratedBottleneckDist_ge_of_le K₁ hfin₁ K₂ hfin₂ hfun_int (fun θ _ => hpt_ge θ)
    have hint_val : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((3 / 4 : ℝ) * |Real.cos θ| + |Real.sin θ|)) = 7 := by
      rw [intervalIntegral.integral_add
          (f := fun θ : ℝ => (3 / 4 : ℝ) * |Real.cos θ|) (g := fun θ : ℝ => |Real.sin θ|)
          ((continuous_const.mul Real.continuous_cos.abs).intervalIntegrable _ _)
          (Real.continuous_sin.abs.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_abs_cos_two_pi, integral_abs_sin_two_pi]
      norm_num
    rw [hint_val] at hmono
    have hpi := Real.pi_lt_d2
    linarith

end Papers.arxiv_2505_04048
