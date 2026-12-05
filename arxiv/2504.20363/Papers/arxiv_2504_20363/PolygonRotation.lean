module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Polygons
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop

import Mathlib.Topology.Compactness.Compact
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane

/-!
# Polygon Homeomorphism to the Circle, Torsor Structure, and Rotations

This module constructs the explicit homeomorphism `ℂ(n) ≃ₜ S¹`, derives the topological
`Circle`-torsor structure and `K(ℤ, 1)` Eilenberg–Mac Lane property for every `n`-gon (`n ≥ 2`),
and formalizes the polygon rotation `R`, its canonical path `H_R` to the identity, and winding
numbers of powers of `H_R`, using standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 3.3 (Corollary 3.16): `polygonHomeomorphCircle`, `polygon_edgePath_angleChange`,
  `polygon_isEilenbergMacLaneSpace`, `instTopCircleTorsorPolygon`, `polygon_vertex_sdiv`.
- Section 3.3 (Definition 3.17 & Lemma 3.18): `polygonSimplicialRotation`,
  `polygonSimplicialRotationInv`, `polygonSimplicialRotation_comp_inv`,
  `polygonSimplicialRotationInv_comp`, `polygonSimplicialRotation_bijective`, `polygonRotation`,
  `polygonRotation_pow_eq_one`, `polygonRotationAutPath`, `polygonRotationHomotopy`,
  `polygonRotationAutPath_angleChange`, `polygonRotationAutPath_evalAt_vertex_homotopic`,
  `polygonRotationAutPathPow`, `polygonRotationAutPath_mul_pow_degree`.
-/

namespace Papers.arxiv_2504_20363

public section

open scoped ContinuousMap Real

/-! ### Explicit Homeomorphism to `Circle`, Eilenberg–MacLane Property, and Circle Torsor -/

section CircleHomeomorphismAndTorsor

private noncomputable def polyToCircleMap (n : ℕ) (hn : 2 ≤ n) :
    C(PolygonRealization n hn, Circle) :=
  polyDesc (hn := hn)
    (fun k ↦ Circle.exp (2 * Real.pi * (k : ℝ) / n))
    (fun k ↦ Circle.exp (2 * Real.pi * ((k : ℝ) + 1 / 2) / n))
    (fun k ↦
      { toFun := fun t ↦ Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ) / 2) / n)
        continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp })
    (fun k ↦
      { toFun := fun t ↦ Circle.exp (2 * Real.pi * ((k : ℝ) + 1 - (t : ℝ) / 2) / n)
        continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
        source' := by
          simp only [Set.Icc.coe_zero, zero_div, sub_zero]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          by_cases hk : k.1 + 1 < n
          · rw [show ((finNext k : Fin n) : ℝ) = (k : ℝ) + 1 by
              simp only [finNext_val, Nat.mod_eq_of_lt hk]; push_cast; rfl]
          · have hkEq : k.1 + 1 = n := by have := k.2; omega
            rw [show ((finNext k : Fin n) : ℝ) = 0 by
                simp only [finNext_val, hkEq, Nat.mod_self, Nat.cast_zero],
              show (k : ℝ) + 1 = (n : ℝ) by exact_mod_cast hkEq,
              mul_div_cancel_right₀ _ hn0, Circle.exp_two_pi]; simp
        target' := by simp only [Set.Icc.coe_one]; congr 1; ring })

private theorem polyToCircleMap_bijective (n : ℕ) (hn : 2 ≤ n) :
    Function.Bijective (polyToCircleMap n hn) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : ∀ x : PolygonRealization n hn,
      ∃ (t : unitInterval) (k : Fin n) (b : Fin 2), ¬(b = 1 ∧ t = 0) ∧
        x = HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst (t, (⟨k⟩, ⟨b⟩)) := by
    intro x
    induction x using HomotopyPushout.ind with
    | cyl q =>
      rcases q with ⟨t, ⟨k⟩, ⟨b⟩⟩
      fin_cases b
      · exact ⟨t, k, 0, by simp, rfl⟩
      · by_cases ht : t = 0
        · refine ⟨0, finNext k, 0, by simp, ?_⟩
          rw [ht, HomotopyPushout.mkCyl_zero, HomotopyPushout.mkCyl_zero]
          change HomotopyPushout.inl _ _ (polyAttach0 n hn (⟨k⟩, ⟨1⟩)) =
            HomotopyPushout.inl _ _ (polyAttach0 n hn (⟨finNext k⟩, ⟨0⟩))
          rw [polyAttach0_one, polyAttach0_zero]
        · exact ⟨t, k, 1, fun h ↦ ht h.2, rfl⟩
    | left x =>
      rcases x with ⟨k⟩
      exact ⟨0, k, 0, by simp, by
        rw [HomotopyPushout.mkCyl_zero, polyAttach0_zero]⟩
    | right y =>
      rcases y with ⟨k⟩
      exact ⟨1, k, 0, by simp, (HomotopyPushout.mkCyl_one (f := polyAttach0 n hn)
        (g := ContinuousMap.fst) (⟨k⟩, ⟨0⟩)).symm⟩
  constructor
  · intro x₁ x₂ hx
    obtain ⟨t₁, k₁, b₁, h₁, rfl⟩ := hnorm x₁
    obtain ⟨t₂, k₂, b₂, h₂, rfl⟩ := hnorm x₂
    let s : unitInterval → Fin 2 → ℝ :=
      fun t b ↦ Fin.cases ((t : ℝ) / 2) (fun _ ↦ 1 - (t : ℝ) / 2) b
    have hs_mem : ∀ (t : unitInterval) (b : Fin 2), ¬(b = 1 ∧ t = 0) → 0 ≤ s t b ∧ s t b < 1 := by
      intro t b hnb; have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      fin_cases b
      · change 0 ≤ (t : ℝ) / 2 ∧ (t : ℝ) / 2 < 1; constructor <;> linarith
      · have htpos : (0 : ℝ) < t := lt_of_le_of_ne ht0 (fun h ↦ hnb ⟨rfl, Subtype.ext h.symm⟩)
        change 0 ≤ 1 - (t : ℝ) / 2 ∧ 1 - (t : ℝ) / 2 < 1; constructor <;> linarith
    have heval : ∀ (t : unitInterval) (k : Fin n) (b : Fin 2),
        polyToCircleMap n hn
          (HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst (t, (⟨k⟩, ⟨b⟩))) =
        Circle.exp (2 * Real.pi * ((k : ℝ) + s t b) / n) := by
      intro t k b
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · rw [← PolygonRealization.spoke0_apply k t, polyToCircleMap, polyDesc_spoke0_apply]; rfl
      · rw [← PolygonRealization.spoke1_apply k t, polyToCircleMap, polyDesc_spoke1_apply]
        change Circle.exp (2 * Real.pi * ((k : ℝ) + 1 - (t : ℝ) / 2) / n) =
          Circle.exp (2 * Real.pi * ((k : ℝ) + (1 - (t : ℝ) / 2)) / n)
        congr 1; ring
    rw [heval, heval, Circle.exp_eq_exp] at hx
    obtain ⟨m, hm⟩ := hx
    have hθ : ((k₁ : ℝ) + s t₁ b₁) = ((k₂ : ℝ) + s t₂ b₂) + (m : ℝ) * n := by
      have hm' : 2 * Real.pi * ((k₁ : ℝ) + s t₁ b₁) / n =
          2 * Real.pi * (((k₂ : ℝ) + s t₂ b₂) + (m : ℝ) * n) / n := by
        rw [hm]; field_simp [hn_ne]
      exact mul_left_cancel₀ hpi_pos.ne' ((div_left_inj₀ hn_ne).mp hm')
    obtain ⟨hs1_lo, hs1_hi⟩ := hs_mem t₁ b₁ h₁
    obtain ⟨hs2_lo, hs2_hi⟩ := hs_mem t₂ b₂ h₂
    have hk1_lt : (k₁ : ℝ) + 1 ≤ n := by exact_mod_cast k₁.2
    have hk2_lt : (k₂ : ℝ) + 1 ≤ n := by exact_mod_cast k₂.2
    have hm0 : m = 0 := by
      have hlt1 : (m : ℝ) * n < n := by linarith [Nat.cast_nonneg (α := ℝ) k₁.1]
      have hlt2 : -(n : ℝ) < (m : ℝ) * n := by linarith [Nat.cast_nonneg (α := ℝ) k₂.1]
      have hm_lt_z : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      have hm_gt_z : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hθ
    have hk_eq : k₁ = k₂ := by
      ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [show (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) by exact_mod_cast hlt]
      · linarith [show (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) by exact_mod_cast hgt]
    subst hk_eq
    have hs_eq : s t₁ b₁ = s t₂ b₂ := by linarith
    fin_cases b₁ <;> fin_cases b₂
    · change (t₁ : ℝ) / 2 = (t₂ : ℝ) / 2 at hs_eq
      rw [Subtype.ext (by linarith : (t₁ : ℝ) = t₂)]
    · change (t₁ : ℝ) / 2 = 1 - (t₂ : ℝ) / 2 at hs_eq
      have ht1 : t₁ = 1 := Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.2, t₂.2.2])
      have ht2 : t₂ = 1 := Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.2, t₂.2.2])
      rw [ht1, ht2, HomotopyPushout.mkCyl_one, HomotopyPushout.mkCyl_one]; rfl
    · change 1 - (t₁ : ℝ) / 2 = (t₂ : ℝ) / 2 at hs_eq
      have ht1 : t₁ = 1 := Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.2, t₂.2.2])
      have ht2 : t₂ = 1 := Subtype.ext (by simp only [Set.Icc.coe_one]; linarith [t₁.2.2, t₂.2.2])
      rw [ht1, ht2, HomotopyPushout.mkCyl_one, HomotopyPushout.mkCyl_one]; rfl
    · change 1 - (t₁ : ℝ) / 2 = 1 - (t₂ : ℝ) / 2 at hs_eq
      rw [Subtype.ext (by linarith : (t₁ : ℝ) = t₂)]
  · intro z
    obtain ⟨u, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [TauCeti.unitToCircle_apply]
    by_cases hu : (u : ℝ) = 1
    · refine ⟨PolygonRealization.vertex ⟨0, by omega⟩, ?_⟩
      rw [polyToCircleMap, polyDesc_vertex]
      simp [hu, Circle.exp_two_pi]
    · have hu0 : (0 : ℝ) ≤ u := u.2.1
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu
      let x : ℝ := (u : ℝ) * n
      have hx0 : 0 ≤ x := by positivity
      have hk_lt : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr (by nlinarith)
      let r : ℝ := x - (⌊x⌋₊ : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx0)
      have hr1 : r < 1 := by linarith [Nat.lt_floor_add_one x]
      by_cases hr : r ≤ 1 / 2
      · refine ⟨HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst
          (⟨2 * r, by linarith, by linarith⟩, (⟨⟨⌊x⌋₊, hk_lt⟩⟩, ⟨0⟩)), ?_⟩
        rw [← PolygonRealization.spoke0_apply, polyToCircleMap, polyDesc_spoke0_apply]
        change Circle.exp (2 * Real.pi * ((⌊x⌋₊ : ℝ) + (2 * r) / 2) / n) = _
        congr 1; simp only [r, x]; field_simp [hn_ne]; ring
      · refine ⟨HomotopyPushout.mkCyl (polyAttach0 n hn) ContinuousMap.fst
          (⟨2 * (1 - r), by linarith, by linarith⟩, (⟨⟨⌊x⌋₊, hk_lt⟩⟩, ⟨1⟩)), ?_⟩
        rw [← PolygonRealization.spoke1_apply, polyToCircleMap, polyDesc_spoke1_apply]
        change Circle.exp (2 * Real.pi * ((⌊x⌋₊ : ℝ) + 1 - (2 * (1 - r)) / 2) / n) = _
        congr 1; simp only [r, x]; field_simp [hn_ne]; ring

/-- Explicit homeomorphism `PolygonRealization n hn ≃ₜ Circle` sending vertex `k` to
`Circle.exp (2 * π * k / n)` and hub `k` to `Circle.exp (2 * π * (k + 1 / 2) / n)`. -/
noncomputable def polygonHomeomorphCircle (n : ℕ) (hn : 2 ≤ n) :
    PolygonRealization n hn ≃ₜ Circle :=
  have : CompactSpace (PolygonRealization n hn) := PolygonRealization.compactSpace n hn
  (polyToCircleMap n hn).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (polyToCircleMap n hn) (polyToCircleMap_bijective n hn))

/-- Action of `polygonHomeomorphCircle` on vertices. -/
@[simp] theorem polygonHomeomorphCircle_vertex (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    polygonHomeomorphCircle n hn (PolygonRealization.vertex k) =
      Circle.exp (2 * Real.pi * (k : ℝ) / n) := by
  change polyToCircleMap n hn (PolygonRealization.vertex k) = _
  rw [polyToCircleMap, polyDesc_vertex]

/-- Action of `polygonHomeomorphCircle` on edge hubs. -/
@[simp] theorem polygonHomeomorphCircle_hub (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    polygonHomeomorphCircle n hn (PolygonRealization.hub k) =
      Circle.exp (2 * Real.pi * ((k : ℝ) + 1 / 2) / n) := by
  change polyToCircleMap n hn (PolygonRealization.hub k) = _
  rw [polyToCircleMap, polyDesc_hub]

/-- Action of `polygonHomeomorphCircle` along `spoke0`. -/
theorem polygonHomeomorphCircle_spoke0 (n : ℕ) (hn : 2 ≤ n) (k : Fin n)
    (t : unitInterval) :
    polygonHomeomorphCircle n hn (PolygonRealization.spoke0 k t) =
      Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ) / 2) / n) := by
  change polyToCircleMap n hn (PolygonRealization.spoke0 k t) = _
  rw [polyToCircleMap, polyDesc_spoke0_apply]; rfl

/-- Action of `polygonHomeomorphCircle` along `spoke1`. -/
theorem polygonHomeomorphCircle_spoke1 (n : ℕ) (hn : 2 ≤ n) (k : Fin n)
    (t : unitInterval) :
    polygonHomeomorphCircle n hn (PolygonRealization.spoke1 k t) =
      Circle.exp (2 * Real.pi * ((k : ℝ) + 1 - (t : ℝ) / 2) / n) := by
  change polyToCircleMap n hn (PolygonRealization.spoke1 k t) = _
  rw [polyToCircleMap, polyDesc_spoke1_apply]; rfl

/-- The angle change of each directed edge path under `polygonHomeomorphCircle` is `2 * π / n`. -/
theorem polygon_edgePath_angleChange (n : ℕ) (hn : 2 ≤ n) (k : Fin n) :
    Circle.angleChange
      ((PolygonRealization.edgePath k).map (polygonHomeomorphCircle n hn).continuous) =
      2 * Real.pi / n := by
  rw [PolygonRealization.edgePath_def, Path.map_trans, ← Path.map_symm,
    Circle.angleChange_trans, Circle.angleChange_symm]
  have h0 : Circle.angleChange
      ((PolygonRealization.spoke0 k).map (polygonHomeomorphCircle n hn).continuous) =
      2 * Real.pi * ((k : ℝ) + (1 : ℝ) / 2) / n - 2 * Real.pi * ((k : ℝ) + (0 : ℝ) / 2) / n :=
    Circle.angleChange_eq_sub _
      (θ := fun t : unitInterval ↦ 2 * Real.pi * ((k : ℝ) + (t : ℝ) / 2) / n)
      (by fun_prop) (fun t ↦ (polygonHomeomorphCircle_spoke0 n hn k t).symm)
  have h1 : Circle.angleChange
      ((PolygonRealization.spoke1 k).map (polygonHomeomorphCircle n hn).continuous) =
      2 * Real.pi * ((k : ℝ) + 1 - (1 : ℝ) / 2) / n -
        2 * Real.pi * ((k : ℝ) + 1 - (0 : ℝ) / 2) / n :=
    Circle.angleChange_eq_sub _
      (θ := fun t : unitInterval ↦ 2 * Real.pi * ((k : ℝ) + 1 - (t : ℝ) / 2) / n)
      (by fun_prop) (fun t ↦ (polygonHomeomorphCircle_spoke1 n hn k t).symm)
  rw [h0, h1]; ring

/-- Every polygon realization is an Eilenberg–MacLane space `K(ℤ, 1)`. -/
theorem polygon_isEilenbergMacLaneSpace (n : ℕ) (hn : 2 ≤ n) :
    TauCeti.IsEilenbergMacLaneSpace (Multiplicative ℤ) 1
      (PolygonRealization n hn) (PolygonRealization.vertex ⟨0, by omega⟩) :=
  ((TauCeti.isEilenbergMacLaneSpace_one_iff.mpr
    (AddCircle.isEilenbergMacLaneSpaceOne 1 one_ne_zero 0)).of_homotopyEquiv
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toHomotopyEquiv 1).of_homotopyEquiv
    (polygonHomotopyEquivCircle n hn).symm _

/-- Canonical topological `Circle`-torsor structure on `PolygonRealization n hn`. -/
noncomputable instance instTopCircleTorsorPolygon (n : ℕ) (hn : 2 ≤ n) :
    TopCircleTorsor (PolygonRealization n hn) :=
  TopCircleTorsor.ofHomeomorphCircle (polygonHomeomorphCircle n hn)

/-- Torsor ratio between two vertices of `PolygonRealization n hn`. -/
theorem polygon_vertex_sdiv (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    (PolygonRealization.vertex (hn := hn) j) /ₛ (PolygonRealization.vertex (hn := hn) i) =
      Circle.exp (2 * Real.pi * ((j : ℝ) - (i : ℝ)) / n) := by
  rw [show (PolygonRealization.vertex (hn := hn) j) /ₛ (PolygonRealization.vertex (hn := hn) i) =
      polygonHomeomorphCircle n hn (PolygonRealization.vertex j) /
        polygonHomeomorphCircle n hn (PolygonRealization.vertex i) from
      TopCircleTorsor.ofHomeomorphCircle_sdiv (polygonHomeomorphCircle n hn) _ _,
    polygonHomeomorphCircle_vertex, polygonHomeomorphCircle_vertex, ← Circle.exp_sub]
  congr 1; ring

end CircleHomeomorphismAndTorsor

/-! ### Polygon Rotations and Homotopy to the Identity -/

section Rotations

/-- The simplicial rotation `i ↦ finNext i` of `polygonComplex n hn` as a simplicial map. -/
def polygonSimplicialRotation (n : ℕ) (hn : 3 ≤ n) :
    PreAbstractSimplicialComplex.SimplicialMap
      (polygonComplex n hn).toPreAbstractSimplicialComplex
      (polygonComplex n hn).toPreAbstractSimplicialComplex where
  toFun := finNext
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_polygonComplex] at hσ ⊢
    rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨finNext i, by rw [Finset.image_singleton]⟩
    · exact Or.inr ⟨finNext i, by rw [Finset.image_insert, Finset.image_singleton]⟩

/-- The inverse simplicial rotation `i ↦ finPrev i` of `polygonComplex n hn` as a simplicial
map. -/
def polygonSimplicialRotationInv (n : ℕ) (hn : 3 ≤ n) :
    PreAbstractSimplicialComplex.SimplicialMap
      (polygonComplex n hn).toPreAbstractSimplicialComplex
      (polygonComplex n hn).toPreAbstractSimplicialComplex where
  toFun := finPrev
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_polygonComplex] at hσ ⊢
    rcases hσ with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨finPrev i, by rw [Finset.image_singleton]⟩
    · exact Or.inr ⟨finPrev i, by
        rw [Finset.image_insert, Finset.image_singleton, finPrev_finNext, finNext_finPrev]⟩

/-- Action of `polygonSimplicialRotation` on vertices. -/
@[simp] theorem polygonSimplicialRotation_apply (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    polygonSimplicialRotation n hn i = finNext i := by rfl

/-- Action of `polygonSimplicialRotationInv` on vertices. -/
@[simp] theorem polygonSimplicialRotationInv_apply (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    polygonSimplicialRotationInv n hn i = finPrev i := by rfl

/-- Composing `polygonSimplicialRotation` after `polygonSimplicialRotationInv` gives the
identity simplicial map on `polygonComplex n hn`. -/
theorem polygonSimplicialRotation_comp_inv (n : ℕ) (hn : 3 ≤ n) :
    (polygonSimplicialRotation n hn).comp (polygonSimplicialRotationInv n hn) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (polygonComplex n hn).toPreAbstractSimplicialComplex := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    polygonSimplicialRotationInv_apply, polygonSimplicialRotation_apply, finNext_finPrev]

/-- Composing `polygonSimplicialRotationInv` after `polygonSimplicialRotation` gives the
identity simplicial map on `polygonComplex n hn`. -/
theorem polygonSimplicialRotationInv_comp (n : ℕ) (hn : 3 ≤ n) :
    (polygonSimplicialRotationInv n hn).comp (polygonSimplicialRotation n hn) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (polygonComplex n hn).toPreAbstractSimplicialComplex := by
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    polygonSimplicialRotation_apply, polygonSimplicialRotationInv_apply, finPrev_finNext]

/-- `polygonSimplicialRotation n hn` is bijective on vertices. -/
theorem polygonSimplicialRotation_bijective (n : ℕ) (hn : 3 ≤ n) :
    Function.Bijective (polygonSimplicialRotation n hn) := by
  refine ⟨TauCeti.PreAbstractSimplicialComplex.SimplicialMap.injective_of_comp_eq_id
    (polygonSimplicialRotation n hn) (polygonSimplicialRotationInv n hn)
    (polygonSimplicialRotationInv_comp n hn), fun i ↦ ⟨polygonSimplicialRotationInv n hn i, ?_⟩⟩
  rw [polygonSimplicialRotationInv_apply, polygonSimplicialRotation_apply, finNext_finPrev]

/-- The canonical rotation automorphism `R ∈ Aut_{S¹}(ℂ(n))` advancing each vertex by `1 / n`
of a full turn. -/
noncomputable def polygonRotation (n : ℕ) (hn : 2 ≤ n) :
    CircleTorsorEquiv (PolygonRealization n hn) (PolygonRealization n hn) :=
  autToCircle.symm (Circle.exp (2 * Real.pi / n))

/-- The rotation element of `polygonRotation n hn` in `Circle` is `Circle.exp (2 * π / n)`. -/
@[simp] theorem autToCircle_polygonRotation (n : ℕ) (hn : 2 ≤ n) :
    autToCircle (polygonRotation n hn) = Circle.exp (2 * Real.pi / n) :=
  autToCircle.apply_symm_apply _

private theorem exp_add_one_div_eq_finNext {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (s : ℝ) :
    Circle.exp (2 * Real.pi / n) * Circle.exp (2 * Real.pi * ((i : ℝ) + s) / n) =
      Circle.exp (2 * Real.pi * ((finNext i : Fin n) + s) / n) := by
  rw [← Circle.exp_add]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hi : i.1 + 1 < n
  · rw [show ((finNext i : Fin n) : ℝ) = (i : ℝ) + 1 by
      simp only [finNext_val, Nat.mod_eq_of_lt hi]; push_cast; rfl]
    congr 1; ring
  · have hiEq : i.1 + 1 = n := by have := i.2; omega
    have hnum : (i : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hiEq
    rw [show ((finNext i : Fin n) : ℝ) = 0 by
        simp only [finNext_val, hiEq, Nat.mod_self, Nat.cast_zero],
      show 2 * Real.pi / n + 2 * Real.pi * ((i : ℝ) + s) / n =
        2 * Real.pi * ((0 : ℝ) + s) / n + 2 * Real.pi by
          rw [show (i : ℝ) = (n : ℝ) - 1 by linarith]; field_simp [hn0]; ring,
      Circle.exp_add_two_pi]

/-- `polygonRotation` sends `vertex i` to `vertex (finNext i)`. -/
@[simp] theorem polygonRotation_vertex (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    polygonRotation n hn (PolygonRealization.vertex i) =
      PolygonRealization.vertex (finNext i) := by
  apply (polygonHomeomorphCircle n hn).injective
  rw [polygonRotation, autToCircle_symm_apply,
    TopCircleTorsor.ofHomeomorphCircle_smul (polygonHomeomorphCircle n hn),
    (polygonHomeomorphCircle n hn).apply_symm_apply, polygonHomeomorphCircle_vertex,
    polygonHomeomorphCircle_vertex]
  simpa using exp_add_one_div_eq_finNext hn i 0

/-- `polygonRotation` sends `hub i` to `hub (finNext i)`. -/
@[simp] theorem polygonRotation_hub (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    polygonRotation n hn (PolygonRealization.hub i) = PolygonRealization.hub (finNext i) := by
  apply (polygonHomeomorphCircle n hn).injective
  rw [polygonRotation, autToCircle_symm_apply,
    TopCircleTorsor.ofHomeomorphCircle_smul (polygonHomeomorphCircle n hn),
    (polygonHomeomorphCircle n hn).apply_symm_apply, polygonHomeomorphCircle_hub,
    polygonHomeomorphCircle_hub]
  exact exp_add_one_div_eq_finNext hn i (1 / 2)

/-- Applying `polygonRotation n hn` `n` times returns the identity automorphism. -/
theorem polygonRotation_pow_eq_one (n : ℕ) (hn : 2 ≤ n) : (polygonRotation n hn) ^ n = 1 := by
  apply autToCircle.injective
  rw [map_pow, map_one, autToCircle_polygonRotation, ← Circle.exp_natCast_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi by field_simp [hn0], Circle.exp_two_pi]

/-- The path `H_R` in `Aut_{S¹}(ℂ(n))` connecting `1` to `polygonRotation n hn`. -/
noncomputable def polygonRotationAutPath (n : ℕ) (hn : 2 ≤ n) :
    Path (1 : CircleTorsorEquiv (PolygonRealization n hn) (PolygonRealization n hn))
      (polygonRotation n hn) where
  toFun t := autToCircle.symm (Circle.exp (2 * Real.pi * (t : ℝ) / n))
  continuous_toFun := autToCircle.symm.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  source' := by simp
  target' := by simp [polygonRotation]

/-- Evaluation of `polygonRotationAutPath` at `t : unitInterval`. -/
@[simp] theorem polygonRotationAutPath_apply (n : ℕ) (hn : 2 ≤ n) (t : unitInterval) :
    polygonRotationAutPath n hn t =
      autToCircle.symm (Circle.exp (2 * Real.pi * (t : ℝ) / n)) := by rfl

/-- Evaluation of `autToCircle` along `polygonRotationAutPath`. -/
theorem autToCircle_polygonRotationAutPath (n : ℕ) (hn : 2 ≤ n) (t : unitInterval) :
    autToCircle (polygonRotationAutPath n hn t) =
      Circle.exp (2 * Real.pi * (t : ℝ) / n) :=
  autToCircle.apply_symm_apply _

/-- The homotopy `H_R` from `id` to `polygonRotation n hn` on `PolygonRealization n hn`. -/
noncomputable def polygonRotationHomotopy (n : ℕ) (hn : 2 ≤ n) :
    (ContinuousMap.id (PolygonRealization n hn)).Homotopy
      ⟨polygonRotation n hn, (polygonRotation n hn).continuous⟩ where
  toFun p := polygonRotationAutPath n hn p.1 p.2
  continuous_toFun := by
    have h : (fun p : unitInterval × PolygonRealization n hn ↦
        polygonRotationAutPath n hn p.1 p.2) =
        fun p ↦ Circle.exp (2 * Real.pi * (p.1 : ℝ) / n) • p.2 := by
      funext p; rw [polygonRotationAutPath_apply, autToCircle_symm_apply]
    rw [h]
    exact continuous_smul.comp
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk continuous_snd)
  map_zero_left x := by
    change (polygonRotationAutPath n hn 0) x = x
    rw [polygonRotationAutPath_apply]; simp
  map_one_left x := by
    change (polygonRotationAutPath n hn 1) x = polygonRotation n hn x
    rw [(polygonRotationAutPath n hn).target]

/-- The angle change of `autToCircle ∘ polygonRotationAutPath n hn` is `2 * π / n`. -/
theorem polygonRotationAutPath_angleChange (n : ℕ) (hn : 2 ≤ n) :
    Circle.angleChange ((polygonRotationAutPath n hn).map autToCircle.continuous) =
      2 * Real.pi / n := by
  have h := Circle.angleChange_eq_sub
    ((polygonRotationAutPath n hn).map autToCircle.continuous)
    (θ := fun t : unitInterval ↦ 2 * Real.pi * (t : ℝ) / n)
    (by fun_prop) (fun t ↦ (autToCircle_polygonRotationAutPath n hn t).symm)
  rw [h]; simp

private theorem circle_path_homotopic_of_angleChange_eq {a b : Circle} {γ₁ γ₂ : Path a b}
    (h : Circle.angleChange γ₁ = Circle.angleChange γ₂) : γ₁.Homotopic γ₂ := by
  obtain ⟨θ₁, hθ₁⟩ := Circle.exists_lift γ₁
  obtain ⟨θ₂, hθ₂⟩ := Circle.exists_lift γ₂
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (θ₂ 0) = Circle.exp (θ₁ 0) by
    rw [hθ₂ 0, hθ₁ 0, γ₂.source, γ₁.source])
  let θ₂' : unitInterval → ℝ := fun t ↦ θ₂ t - m * (2 * Real.pi)
  have hθ₂'_cont : Continuous θ₂' := θ₂.continuous.sub continuous_const
  have hθ₂'_exp : ∀ t : unitInterval, Circle.exp (θ₂' t) = γ₂ t := fun t ↦ by
    simp only [θ₂', Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hθ₂ t]
  have h0' : θ₂' 0 = θ₁ 0 := by simp [θ₂', hm]
  have h1' : θ₂' 1 = θ₁ 1 := by
    linarith [Circle.angleChange_eq_sub γ₁ θ₁.continuous hθ₁,
      Circle.angleChange_eq_sub γ₂ hθ₂'_cont hθ₂'_exp]
  refine ⟨{ toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * θ₁ p.2 + (p.1 : ℝ) * θ₂' p.2)
            continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
            map_zero_left := fun t ↦ by simp [hθ₁ t]
            map_one_left := fun t ↦ by simp [hθ₂'_exp t]
            prop' := fun s t ht ↦ ?_ }⟩
  rcases ht with rfl | rfl
  · simp only [ContinuousMap.coe_mk, h0',
      show (1 - (s : ℝ)) * θ₁ 0 + (s : ℝ) * θ₁ 0 = θ₁ 0 by ring, hθ₁ 0]; rfl
  · simp only [ContinuousMap.coe_mk, h1',
      show (1 - (s : ℝ)) * θ₁ 1 + (s : ℝ) * θ₁ 1 = θ₁ 1 by ring, hθ₁ 1]; rfl

/-- Evaluating `polygonRotationAutPath` at `vertex i` yields a path homotopic rel endpoints to
`PolygonRealization.edgePath i`. -/
theorem polygonRotationAutPath_evalAt_vertex_homotopic (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (((polygonRotationAutPath n hn).map
        (evalHomeomorph (PolygonRealization.vertex (hn := hn) i)).continuous).cast
      (evalHomeomorph_one _).symm
      ((polygonRotation_vertex n hn i).symm.trans (evalHomeomorph_apply _ _).symm)).Homotopic
      (PolygonRealization.edgePath i) := by
  let e := polygonHomeomorphCircle n hn
  let γ₁ : Path (PolygonRealization.vertex (hn := hn) i) (PolygonRealization.vertex (finNext i)) :=
    ((polygonRotationAutPath n hn).map
      (evalHomeomorph (PolygonRealization.vertex (hn := hn) i)).continuous).cast
      (evalHomeomorph_one _).symm
      ((polygonRotation_vertex n hn i).symm.trans (evalHomeomorph_apply _ _).symm)
  let γ₂ : Path (PolygonRealization.vertex (hn := hn) i) (PolygonRealization.vertex (finNext i)) :=
    PolygonRealization.edgePath i
  have h1_eval : ∀ t : unitInterval,
      e (γ₁ t) = Circle.exp (2 * Real.pi * ((i : ℝ) + (t : ℝ)) / n) := by
    intro t
    change e (evalHomeomorph (PolygonRealization.vertex i) (polygonRotationAutPath n hn t)) = _
    rw [evalHomeomorph_apply, polygonRotationAutPath_apply, autToCircle_symm_apply,
      TopCircleTorsor.ofHomeomorphCircle_smul e, e.apply_symm_apply,
      polygonHomeomorphCircle_vertex, ← Circle.exp_add]
    congr 1; ring
  have h1_ang : Circle.angleChange (γ₁.map e.continuous) = 2 * Real.pi / n := by
    rw [Circle.angleChange_eq_sub (γ₁.map e.continuous)
      (θ := fun t : unitInterval ↦ 2 * Real.pi * ((i : ℝ) + (t : ℝ)) / n)
      (by fun_prop) (fun t ↦ (h1_eval t).symm)]
    simp; ring
  obtain ⟨H⟩ := circle_path_homotopic_of_angleChange_eq
    (h1_ang.trans (polygon_edgePath_angleChange n hn i).symm)
  exact ⟨{ toFun := fun p ↦ e.symm (H p)
           continuous_toFun := e.symm.continuous.comp H.continuous
           map_zero_left := fun t ↦ by
             change e.symm (H (0, t)) = γ₁ t; rw [H.apply_zero]; exact e.symm_apply_apply _
           map_one_left := fun t ↦ by
             change e.symm (H (1, t)) = γ₂ t; rw [H.apply_one]; exact e.symm_apply_apply _
           prop' := fun s t ht ↦ by
             have hp := H.prop' s t ht
             change H (s, t) = e (γ₁ t) at hp
             change e.symm (H (s, t)) = γ₁ t
             rw [hp]; exact e.symm_apply_apply _ }⟩

/-- The `(k * n)`-fold pointwise product of `autToCircle ∘ polygonRotationAutPath n hn`,
forming a loop at `1 : Circle`. -/
noncomputable def polygonRotationAutPathPow (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    Path (1 : Circle) 1 where
  toFun t := (autToCircle (polygonRotationAutPath n hn t)) ^ (k * n)
  continuous_toFun :=
    (autToCircle.continuous.comp (polygonRotationAutPath n hn).continuous).pow (k * n)
  source' := by simp
  target' := by
    simp only [autToCircle_polygonRotationAutPath, Set.Icc.coe_one, mul_one,
      ← Circle.exp_natCast_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((k * n : ℕ) : ℝ) * (2 * Real.pi / n) = 2 * Real.pi * (k : ℤ) by
      push_cast; field_simp [hn0], Circle.exp_two_pi_mul_int]

/-- Pointwise evaluation of `polygonRotationAutPathPow`. -/
@[simp] theorem polygonRotationAutPathPow_apply (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (t : unitInterval) :
    polygonRotationAutPathPow n hn k t =
      (autToCircle (polygonRotationAutPath n hn t)) ^ (k * n) := by rfl

/-- The `(k * n)`-fold pointwise power of `autToCircle ∘ polygonRotationAutPath n hn` has
winding degree `k`. -/
theorem polygonRotationAutPath_mul_pow_degree (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    Circle.degree (polygonRotationAutPathPow n hn k) = k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Circle.degree_eq_of_sub_eq (polygonRotationAutPathPow n hn k)
    (θ := fun t : unitInterval ↦ (k : ℝ) * (2 * Real.pi * (t : ℝ))) (by fun_prop) (fun t ↦ ?_) ?_
  · rw [polygonRotationAutPathPow_apply, autToCircle_polygonRotationAutPath,
      ← Circle.exp_natCast_mul]
    congr 1; push_cast; field_simp [hn0]
  · simp

end Rotations

end

end Papers.arxiv_2504_20363
