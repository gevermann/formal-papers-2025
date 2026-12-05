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

public import Papers.arxiv_2505_04048.StarShapedSwapBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical-Angle Sublevel Bridge, Above-Center Swaps, and Non-Vertex Center Swaps

This module proves:
- **Critical-angle sublevel bridge**: `prefixSublevelIsoAtCrit`, `exists_crit_threshold_prefix_k`,
  and `prefixCompSlopeLt_iff_compSlopeLt_at_crit` (identifying `prefixGraph ord₁ k` with
  `sublevelGraph` at `θ₀` below `h_{θ₀}(u)`).
- **Case 1 (`h_{θ₀}(center) < h_{θ₀}(u)`)**: `step_above_center`.
- **Case 2 (`h_{θ₀}(u) = h_{θ₀}(center)`, `center ∉ K.vertices`)**: `step_nonvert_center`.
- **Component-vertex and extremal-angle helpers**: `compVertFinset_step_notMem`,
  `compVertFinset_step_singleton`, `finset_max'_insert_of_lt`, and `finset_min'_insert_of_gt`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Regular-Interval Height Sign Transfer and Critical-Angle Sublevel Bridge -/

/-- At any regular angle `θ`, every vertex `x ≠ center` satisfies `h_θ(x) ≠ h_θ(center)`. -/
theorem isRegularAngle_ne_center_of_ne {K : Geometry.SimplicialComplex ℝ Plane} {center : Plane}
    {θ : ℝ} (h : IsRegularAngle K center θ) {x : K.vertices} (hne : x.1 ≠ center) :
    heightFn (unitVec θ) x.1 ≠ heightFn (unitVec θ) center := by
  by_cases hc : center ∈ K.vertices
  · exact isGenericAngle_iff.mp h.isGeneric x ⟨center, hc⟩ fun hEq => hne (congrArg Subtype.val hEq)
  · exact h.ne_center hc x

/-- If `h_{θ₀}(x) < h_{θ₀}(center)` and `[θ₁, θ₀)` is regular, then `h_{θ₁}(x) < h_{θ₁}(center)`. -/
theorem height_lt_center_left_of_crit_lt {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ₁ θ₀ : ℝ} (h10 : θ₁ < θ₀)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    {x : K.vertices} (hlt₀ : heightFn (unitVec θ₀) x.1 < heightFn (unitVec θ₀) center) :
    heightFn (unitVec θ₁) x.1 < heightFn (unitVec θ₁) center := by
  have hxne : x.1 ≠ center := fun h => by rw [h] at hlt₀; exact lt_irrefl _ hlt₀
  by_contra hge; push Not at hge
  let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) x.1 - heightFn (unitVec θ) center
  have hf_cont : ContinuousOn f (Set.Icc θ₁ θ₀) :=
    ((continuous_heightFn_unitVec x.1).sub (continuous_heightFn_unitVec center)).continuousOn
  obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc' (le_of_lt h10) hf_cont
    ⟨show f θ₀ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₁ by simp only [f]; linarith⟩
  have hθlt : θ < θ₀ := lt_of_le_of_ne hθ.2 fun hEq => by subst hEq; simp only [f] at hf0; linarith
  exact isRegularAngle_ne_center_of_ne (hreg₁ θ ⟨hθ.1, hθlt⟩) hxne
    (by simp only [f] at hf0; linarith)

/-- If `h_{θ₀}(x) < h_{θ₀}(center)` and `(θ₀, θ₂]` is regular, then `h_{θ₂}(x) < h_{θ₂}(center)`. -/
theorem height_lt_center_right_of_crit_lt {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ₀ θ₂ : ℝ} (h02 : θ₀ < θ₂)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {x : K.vertices} (hlt₀ : heightFn (unitVec θ₀) x.1 < heightFn (unitVec θ₀) center) :
    heightFn (unitVec θ₂) x.1 < heightFn (unitVec θ₂) center := by
  have hxne : x.1 ≠ center := fun h => by rw [h] at hlt₀; exact lt_irrefl _ hlt₀
  by_contra hge; push Not at hge
  let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) x.1 - heightFn (unitVec θ) center
  have hf_cont : ContinuousOn f (Set.Icc θ₀ θ₂) :=
    ((continuous_heightFn_unitVec x.1).sub (continuous_heightFn_unitVec center)).continuousOn
  obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc (le_of_lt h02) hf_cont
    ⟨show f θ₀ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₂ by simp only [f]; linarith⟩
  have hθgt : θ₀ < θ := lt_of_le_of_ne hθ.1 fun hEq => by subst hEq; simp only [f] at hf0; linarith
  exact isRegularAngle_ne_center_of_ne (hreg₂ θ ⟨hθgt, hθ.2⟩) hxne
    (by simp only [f] at hf0; linarith)

/-- If `h_{θ₀}(center) < h_{θ₀}(x)` and `[θ₁, θ₀)` is regular, then `h_{θ₁}(center) < h_{θ₁}(x)`. -/
theorem height_gt_center_left_of_crit_gt {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ₁ θ₀ : ℝ} (h10 : θ₁ < θ₀)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    {x : K.vertices} (hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) x.1) :
    heightFn (unitVec θ₁) center < heightFn (unitVec θ₁) x.1 := by
  have hxne : x.1 ≠ center := fun h => by rw [h] at hgt₀; exact lt_irrefl _ hgt₀
  by_contra hle; push Not at hle
  let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) x.1 - heightFn (unitVec θ) center
  have hf_cont : ContinuousOn f (Set.Icc θ₁ θ₀) :=
    ((continuous_heightFn_unitVec x.1).sub (continuous_heightFn_unitVec center)).continuousOn
  obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc (le_of_lt h10) hf_cont
    ⟨show f θ₁ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₀ by simp only [f]; linarith⟩
  have hθlt : θ < θ₀ := lt_of_le_of_ne hθ.2 fun hEq => by subst hEq; simp only [f] at hf0; linarith
  exact isRegularAngle_ne_center_of_ne (hreg₁ θ ⟨hθ.1, hθlt⟩) hxne
    (by simp only [f] at hf0; linarith)

/-- If `h_{θ₀}(center) < h_{θ₀}(x)` and `(θ₀, θ₂]` is regular, then `h_{θ₂}(center) < h_{θ₂}(x)`. -/
theorem height_gt_center_right_of_crit_gt {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ₀ θ₂ : ℝ} (h02 : θ₀ < θ₂)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {x : K.vertices} (hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) x.1) :
    heightFn (unitVec θ₂) center < heightFn (unitVec θ₂) x.1 := by
  have hxne : x.1 ≠ center := fun h => by rw [h] at hgt₀; exact lt_irrefl _ hgt₀
  by_contra hle; push Not at hle
  let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) x.1 - heightFn (unitVec θ) center
  have hf_cont : ContinuousOn f (Set.Icc θ₀ θ₂) :=
    ((continuous_heightFn_unitVec x.1).sub (continuous_heightFn_unitVec center)).continuousOn
  obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc' (le_of_lt h02) hf_cont
    ⟨show f θ₂ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₀ by simp only [f]; linarith⟩
  have hθgt : θ₀ < θ := lt_of_le_of_ne hθ.1 fun hEq => by subst hEq; simp only [f] at hf0; linarith
  exact isRegularAngle_ne_center_of_ne (hreg₂ θ ⟨hθgt, hθ.2⟩) hxne
    (by simp only [f] at hf0; linarith)

/-- Every vertex in `prefixVerts ord₁ k` has strictly smaller `h_{θ₀}` than `h.u`. -/
theorem prefixVerts_k_height_lt_crit {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    {x : K.vertices} (hx : x ∈ prefixVerts (genericOrder K hfin θ₁) k) :
    heightFn (unitVec θ₀) x.1 < heightFn (unitVec θ₀) h.u.1 := by
  have h1 := hgen₁ θ₁ ⟨le_rfl, h10⟩
  obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff _ k x).mp hx
  have hlt₁ : heightFn (unitVec θ₁) x.1 < heightFn (unitVec θ₁) h.u.1 := by
    rw [← hjeq, h.u_eq]
    exact (genericOrder_strictMono_iff hfin h1 j ⟨k, by have := h.hk; omega⟩).mp hjk
  have hle₀ := height_le_at_crit_of_lt_left h10 hgen₁ hlt₁
  refine lt_of_le_of_ne hle₀ fun heq₀ => ?_
  have hxu : x ≠ h.u := fun hEq => by rw [hEq] at hlt₁; exact lt_irrefl _ hlt₁
  have hxv : x ≠ h.v := by
    intro hEq
    have hlt_v : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
      rw [h.u_eq, h.v_eq]
      exact (genericOrder_strictMono_iff hfin h1 ⟨k, by have := h.hk; omega⟩ ⟨k + 1, h.hk⟩).mp
        (by dsimp; omega)
    rw [hEq] at hlt₁; linarith
  have hpair := huniq x h.u hxu heq₀
  have hxin : x.1 ∈ ({h.u.1, h.v.1} : Finset Plane) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
  rcases hxin with h1' | h2'
  · exact hxu (Subtype.ext h1')
  · exact hxv (Subtype.ext h2')

/-- Every vertex at index `m ≥ k + 2` in `ord₁` has strictly larger `h_{θ₀}` than `h.u`. -/
theorem ge_k2_height_gt_crit {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    {m : Fin (genericOrder K hfin θ₁).length} (hm : k + 2 ≤ m.1) :
    heightFn (unitVec θ₀) h.u.1 < heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[m]).1 := by
  have h1 := hgen₁ θ₁ ⟨le_rfl, h10⟩
  have hlt₁ : heightFn (unitVec θ₁) h.v.1 < heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[m]).1 :=
    by rw [h.v_eq]; exact (genericOrder_strictMono_iff hfin h1 ⟨k + 1, h.hk⟩ m).mp (by dsimp; omega)
  have hle₀ := height_le_at_crit_of_lt_left h10 hgen₁ hlt₁
  rw [← heq_uv] at hle₀
  refine lt_of_le_of_ne hle₀ fun heq₀ => ?_
  have hmv : (genericOrder K hfin θ₁)[m] ≠ h.v := fun hEq => by
    rw [hEq] at hlt₁; exact lt_irrefl _ hlt₁
  have hmu : (genericOrder K hfin θ₁)[m] ≠ h.u := by
    intro hEq
    have hlt_u : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
      rw [h.u_eq, h.v_eq]
      exact (genericOrder_strictMono_iff hfin h1 ⟨k, by have := h.hk; omega⟩ ⟨k + 1, h.hk⟩).mp
        (by dsimp; omega)
    rw [hEq] at hlt₁; linarith
  have hpair := huniq _ h.u hmu heq₀.symm
  have hmin : ((genericOrder K hfin θ₁)[m]).1 ∈ ({h.u.1, h.v.1} : Finset Plane) := by
    rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmin
  rcases hmin with h1' | h2'
  · exact hmu (Subtype.ext h1')
  · exact hmv (Subtype.ext h2')

/-- Existence of a strict threshold `a₀ < h_{θ₀}(h.u)` such that `prefixVerts ord₁ k` equals
`{z | h_{θ₀}(z) ≤ a₀}` and no vertex lies in `(a₀, h_{θ₀}(h.u))`. -/
theorem exists_crit_threshold_prefix_k {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1}) (hk0 : 0 < k) :
    ∃ a₀ : ℝ, a₀ < heightFn (unitVec θ₀) h.u.1 ∧
      (∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
        heightFn (unitVec θ₀) z.1 ≤ a₀) ∧
      (∀ z : K.vertices, heightFn (unitVec θ₀) z.1 < heightFn (unitVec θ₀) h.u.1 →
        heightFn (unitVec θ₀) z.1 ≤ a₀) := by
  have hk_len : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  let S : Finset ℝ := (Finset.univ : Finset (Fin k)).image fun i =>
    heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[i.1]'(by omega)).1
  have hSne : S.Nonempty := ⟨_, Finset.mem_image.mpr ⟨⟨0, hk0⟩, Finset.mem_univ _, rfl⟩⟩
  let a₀ := S.max' hSne
  have ha₀_lt : a₀ < heightFn (unitVec θ₀) h.u.1 := by
    rw [Finset.max'_lt_iff]
    rintro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq
      ((mem_prefixVerts_iff _ k _).mpr ⟨⟨i.1, by omega⟩, i.2, rfl⟩)
  have hiff : ∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
      heightFn (unitVec θ₀) z.1 ≤ a₀ := by
    intro z
    constructor
    · intro hz
      obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff _ k z).mp hz
      refine Finset.le_max' S _ (Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, ?_⟩)
      exact congrArg (fun v : K.vertices => heightFn (unitVec θ₀) v.1) hjeq
    · intro hzle
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₁).complete z)
      refine (mem_prefixVerts_iff _ k z).mpr ⟨⟨j, hj⟩, ?_, hjeq⟩
      by_contra hge; push Not at hge
      have hge' : k ≤ j := hge
      have hz_ge : heightFn (unitVec θ₀) h.u.1 ≤ heightFn (unitVec θ₀) z.1 := by
        by_cases hjk : j = k
        · rw [← hjeq, h.u_eq]
          change heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[k]'hk_len).1 ≤
            heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[j]'hj).1
          simp only [hjk, le_rfl]
        · by_cases hjk1 : j = k + 1
          · rw [← hjeq, heq_uv, h.v_eq]; simp only [hjk1, le_rfl]
          · have hgt := ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq
              (m := ⟨j, hj⟩) (by dsimp; omega)
            change heightFn (unitVec θ₀) h.u.1 <
              heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[j]'hj).1 at hgt
            rw [hjeq] at hgt; exact le_of_lt hgt
      linarith
  refine ⟨a₀, ha₀_lt, hiff, fun z hzlt => ?_⟩
  refine (hiff z).mp ?_
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₁).complete z)
  refine (mem_prefixVerts_iff _ k z).mpr ⟨⟨j, hj⟩, ?_, hjeq⟩
  by_contra hge; push Not at hge
  have hge' : k ≤ j := hge
  by_cases hjk : j = k
  · have hzu : z = h.u := hjeq.symm.trans (by
      rw [h.u_eq]; change (genericOrder K hfin θ₁)[j]'hj = (genericOrder K hfin θ₁)[k]'hk_len
      simp only [hjk])
    rw [hzu] at hzlt; exact lt_irrefl _ hzlt
  · by_cases hjk1 : j = k + 1
    · have hzv : z = h.v := hjeq.symm.trans (by rw [h.v_eq]; simp only [hjk1])
      rw [hzv, ← heq_uv] at hzlt; exact lt_irrefl _ hzlt
    · have hgt := ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq
        (m := ⟨j, hj⟩) (by dsimp; omega)
      change heightFn (unitVec θ₀) h.u.1 <
        heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[j]'hj).1 at hgt
      rw [hjeq] at hgt; linarith

/-- Canonical graph isomorphism between `prefixGraph (oneSkeleton K) ord₁ k` and `sublevelGraph`
at the critical angle `θ₀` and threshold `a₀`. -/
def prefixSublevelIsoAtCrit {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ : ℝ} {k : ℕ} {a₀ : ℝ}
    (hiff : ∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
      heightFn (unitVec θ₀) z.1 ≤ a₀) :
    prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k ≃g
      sublevelGraph (oneSkeleton K) (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀ where
  toFun := fun x => ⟨x.1, (hiff x.1).mp x.2⟩
  invFun := fun x => ⟨x.1, (hiff x.1).mpr x.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_rel_iff' := by intro x y; simp [prefixGraph_adj_iff, sublevelGraph_adj_iff]

theorem prefixSublevelIsoAtCrit_apply_val {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ : ℝ} {k : ℕ} {a₀ : ℝ}
    (hiff : ∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
      heightFn (unitVec θ₀) z.1 ≤ a₀)
    (x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k}) :
    ((prefixSublevelIsoAtCrit hfin hiff x).1 : K.vertices) = x.1 := by rfl

theorem prefixSublevelIsoAtCrit_symm_apply_val {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {θ₁ θ₀ : ℝ} {k : ℕ} {a₀ : ℝ}
    (hiff : ∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
      heightFn (unitVec θ₀) z.1 ≤ a₀)
    (x : {v : K.vertices // heightFn (unitVec θ₀) v.1 ≤ a₀}) :
    (((prefixSublevelIsoAtCrit hfin hiff).symm x).1 : K.vertices) = x.1 := by rfl

/-- Helper: `PrefixCompSlopeLt` at `θ₁` matches `CompSlopeLt` at `θ₀` across
`prefixSublevelIsoAtCrit` when `a₀ < h_{θ₀}(center)`. -/
theorem prefixCompSlopeLt_iff_compSlopeLt_at_crit {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₀ : ℝ} (h10 : θ₁ < θ₀)
    (hgap : θ₀ - θ₁ < Real.pi)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    {k : ℕ} {a₀ : ℝ} (ha₀_c : a₀ < heightFn (unitVec θ₀) center)
    (hiff : ∀ z : K.vertices, z ∈ prefixVerts (genericOrder K hfin θ₁) k ↔
      heightFn (unitVec θ₀) z.1 ≤ a₀)
    (c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent) :
    PrefixCompSlopeLt center θ₁ c₁ c₂ ↔
      CompSlopeLt K center θ₀ a₀
        (SimpleGraph.ConnectedComponent.map (prefixSublevelIsoAtCrit hfin hiff).toHom c₁)
        (SimpleGraph.ConnectedComponent.map (prefixSublevelIsoAtCrit hfin hiff).toHom c₂) := by
  let e := prefixSublevelIsoAtCrit hfin hiff
  have hsymm : ∀ c, SimpleGraph.ConnectedComponent.map e.symm.toHom
      (SimpleGraph.ConnectedComponent.map e.toHom c) = c := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => simp [SimpleGraph.ConnectedComponent.map_mk]
  have hunwrap : ∀ x : {v : K.vertices // heightFn (unitVec θ₀) v.1 ≤ a₀},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₀ x.1.1 := fun x =>
    unwrappedAngle_eq_of_endpoints h10 hgap
      (height_lt_center_left_of_crit_lt h10 hreg₁ (lt_of_le_of_lt x.2 ha₀_c))
      (lt_of_le_of_lt x.2 ha₀_c)
  rw [prefixCompSlopeLt_iff, compSlopeLt_iff]
  constructor
  · intro h u₁ u₂ hu₁ hu₂
    have h1 : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
        (e.symm u₁) = c₁ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₁
      rwa [hsymm] at this
    have h2 : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
        (e.symm u₂) = c₂ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₂
      rwa [hsymm] at this
    have hlt := h (e.symm u₁) (e.symm u₂) h1 h2
    rw [prefixSublevelIsoAtCrit_symm_apply_val, prefixSublevelIsoAtCrit_symm_apply_val,
      ← unwrappedAngle_lt_iff center θ₁, hunwrap u₁, hunwrap u₂,
      unwrappedAngle_lt_iff center θ₀] at hlt
    exact hlt
  · intro h u₁ u₂ hu₁ hu₂
    have hlt := h (e u₁) (e u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
    rw [← unwrappedAngle_lt_iff center θ₀, ← hunwrap (e u₁), ← hunwrap (e u₂),
      unwrappedAngle_lt_iff center θ₁, prefixSublevelIsoAtCrit_apply_val,
      prefixSublevelIsoAtCrit_apply_val] at hlt
    exact hlt

/-- Helper: any graph isomorphism `e : G₁ ≃g G₂` induces a left-inverse on connected components. -/
theorem map_iso_symm_apply {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (c : G₁.ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map e.symm.toHom
      (SimpleGraph.ConnectedComponent.map e.toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x => simp [SimpleGraph.ConnectedComponent.map_mk]

/-- Helper: any graph isomorphism `e : G₁ ≃g G₂` induces a right-inverse on connected components. -/
theorem map_iso_apply_symm {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (c : G₂.ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map e.toHom
      (SimpleGraph.ConnectedComponent.map e.symm.toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ x => simp [SimpleGraph.ConnectedComponent.map_mk]

/-! ## Case 1: Swap Strictly Above `h_{θ₀}(center)` -/

/-- **Case 1 (`h_{θ₀}(center) < h_{θ₀}(h.u)`)**: Every finite pair at `θ₁` and `θ₂` dies at an
index `< k`, so `D₁ = D₂` with identical `IsRightState` and `pairAngle`. -/
theorem step_above_center {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (habove : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) h.u.1) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  have hlt_k₁ : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
      ∃ m : Fin (genericOrder K hfin θ₁).length, m.1 < k ∧
        p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m := by
    intro p hp
    have hdeath := starShaped_death_le_center hfin hcenter hstar h1 hp
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
    have hpd : (genericOrder K hfin θ₁)[m] = p.2 := (congrArg Prod.snd hpeq).symm
    refine ⟨m, ?_, hm⟩
    by_contra hge; push Not at hge
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) p.2.1 := by
      rw [← hpd]
      by_cases hmk : m.1 = k
      · have hEq : (genericOrder K hfin θ₁)[m] = h.u := by
          rw [h.u_eq]
          change (genericOrder K hfin θ₁)[m.1]'m.2 = (genericOrder K hfin θ₁)[k]'hk_len1
          simp only [hmk]
        rwa [hEq]
      · by_cases hmk1 : m.1 = k + 1
        · have hEq : (genericOrder K hfin θ₁)[m] = h.v := by
            rw [h.v_eq]
            change (genericOrder K hfin θ₁)[m.1]'m.2 = (genericOrder K hfin θ₁)[k + 1]'h.hk
            simp only [hmk1]
          rw [hEq, ← heq_uv]; exact habove
        · exact habove.trans (ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq (by omega))
    have hgt₁ := height_gt_center_left_of_crit_gt h10 hreg₁ hgt₀
    rcases hdeath.1 with hlt | heq
    · linarith
    · rw [heq] at hgt₀; exact lt_irrefl _ hgt₀
  have hlt_k₂ : ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂),
      ∃ m : Fin (genericOrder K hfin θ₂).length, m.1 < k ∧
        q ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m := by
    intro q hq
    have hdeath := starShaped_death_le_center hfin hcenter hstar h2 hq
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mp hq
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m q).mp hm
    have hpd : (genericOrder K hfin θ₂)[m] = q.2 := (congrArg Prod.snd hpeq).symm
    refine ⟨m, ?_, hm⟩
    by_contra hge; push Not at hge
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) q.2.1 := by
      rw [← hpd]
      by_cases hmk : m.1 = k
      · have hEq : (genericOrder K hfin θ₂)[m] = h.v := by
          rw [h.v_eq, ← h.swap_k]
          change (genericOrder K hfin θ₂)[m.1]'m.2 = (genericOrder K hfin θ₂)[k]'hk_len2
          simp only [hmk]
        rw [hEq, ← heq_uv]; exact habove
      · by_cases hmk1 : m.1 = k + 1
        · have hEq : (genericOrder K hfin θ₂)[m] = h.u := by
            rw [h.u_eq, ← h.swap_k1]
            change (genericOrder K hfin θ₂)[m.1]'m.2 = (genericOrder K hfin θ₂)[k + 1]'hk1_len2
            simp only [hmk1]
          rwa [hEq]
        · have hm₁ : m.1 < (genericOrder K hfin θ₁).length := by have := h.len_eq; omega
          have heq_m := h.eq_other m.1 hm₁ hmk hmk1
          have hgt := ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq
            (m := ⟨m.1, hm₁⟩) (by dsimp; omega)
          change heightFn (unitVec θ₀) h.u.1 <
            heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[m.1]'hm₁).1 at hgt
          rw [← heq_m] at hgt
          exact habove.trans hgt
    have hgt₂ := height_gt_center_right_of_crit_gt h02 hreg₂ hgt₀
    rcases hdeath.1 with hlt | heq
    · linarith
    · rw [heq] at hgt₀; exact lt_irrefl _ hgt₀
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  refine ⟨{
    next := some
    prev := some
    next_mem := fun p hp q hq => by
      cases hq
      obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
      exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr
        ⟨⟨m.1, by have := h.len_eq; omega⟩,
          (elderStepPairs_eq_of_lt (oneSkeleton K) h hmk p).mpr hm⟩
    prev_mem := fun q hq p hp => by
      cases hp
      obtain ⟨m, hmk, hm⟩ := hlt_k₂ q hq
      exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mpr
        ⟨⟨m.1, by have := h.len_eq; omega⟩, (elderStepPairs_eq_of_lt (oneSkeleton K) h hmk q).mp hm⟩
    prev_next := fun _ _ _ hq => by cases hq; rfl
    next_prev := fun _ _ _ hp => by cases hp; rfl
    cont_at := fun _ _ _ hq => by cases hq; rfl
    surviving_off_diag := fun p hp _ _ => by
      obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
      obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
      have hne : p ≠ (h.u, h.v) := fun hEq => by
        let ik1 : Fin (genericOrder K hfin θ₁).length := ⟨k + 1, h.hk⟩
        have hv : (genericOrder K hfin θ₁)[m] = (genericOrder K hfin θ₁)[ik1] :=
          (congrArg Prod.snd hpeq).symm.trans ((congrArg Prod.snd hEq).trans h.v_eq)
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) hv)
        dsimp only [ik1] at this; omega
      exact off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hne
    death_on_diag := fun _ _ h => by cases h
    birth_on_diag := fun _ _ h => by cases h
    birth_unique := fun _ _ _ _ h => by cases h
    birth_local_min := fun _ _ h => by cases h
    state_mono := fun p hp q hq hr => by
      cases hq
      obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
      exact (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mp hr
    angle_mono := fun p hp q hq _ => by
      cases hq
      obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
      exact le_of_eq (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hmk hm).2.symm
    switch_bounds := fun p hp q hq hnr hr => by
      cases hq
      obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
      exact absurd ((state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mpr hr) hnr
    no_birth_and_death := Or.inl fun _ _ h => by cases h
  }⟩

/-! ## Case 2: Swap at `h_{θ₀}(center)` with `center ∉ K.vertices` -/

/-- Helper: when `center ∉ K.vertices` and `h_{θ₀}(h.u) = h_{θ₀}(h.v) = h_{θ₀}(center)`, the
prefix graph at index `k` has at most one connected component (`Subsingleton`). -/
private theorem prefixGraph_k_subsingleton_of_nonvert_center
    {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hstar : StarConvex ℝ center K.space) (hnc : center ∉ K.vertices)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (huc : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) center) :
    Subsingleton (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent := by
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun c₁ _ => ?_⟩
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨j, hj, _⟩ := (mem_prefixVerts_iff _ 0 x.1).mp x.2
      omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  obtain ⟨a₀, ha₀_lt, hiff₀, hgap₀⟩ :=
    exists_crit_threshold_prefix_k hfin h10 hgen₁ h heq_uv huniq hkpos
  have ha₀_c : a₀ < heightFn (unitVec θ₀) center := huc ▸ ha₀_lt
  have hno_eq₁ : ∀ z : K.vertices, heightFn (unitVec θ₁) z.1 ≠ heightFn (unitVec θ₁) center :=
    fun z => h1.ne_center hnc z
  have hno_eq₂ : ∀ z : K.vertices, heightFn (unitVec θ₂) z.1 ≠ heightFn (unitVec θ₂) center :=
    fun z => h2.ne_center hnc z
  by_cases hu1 : heightFn (unitVec θ₁) center < heightFn (unitVec θ₁) h.u.1
  · -- All vertices below `center` at `θ₁` lie in `prefixVerts ord₁ k`.
    let e₁ := prefixSublevelIso hfin h1.isGeneric hkpos (le_of_lt hk_len1)
    let a₁ := heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k - 1]'(by omega)).1
    have ha₁_c : a₁ < heightFn (unitVec θ₁) center :=
      height_lt_center_left_of_crit_lt h10 hreg₁
        (huc ▸ prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq
          ((mem_prefixVerts_iff _ k _).mpr ⟨⟨k - 1, by omega⟩, by dsimp; omega, rfl⟩))
    have hgap₁ : ∀ z : K.vertices, heightFn (unitVec θ₁) z.1 < heightFn (unitVec θ₁) center →
        heightFn (unitVec θ₁) z.1 ≤ a₁ := by
      intro z hz
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₁).complete z)
      have hjk : j < k := by
        by_contra hge; push Not at hge
        have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₁)
          (i := ⟨k, hk_len1⟩) (j := ⟨j, hj⟩) hge
        change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 ≤
          heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 at hle
        rw [← h.u_eq, hjeq] at hle; linarith
      have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₁)
        (i := ⟨j, hj⟩) (j := ⟨k - 1, by omega⟩) (by dsimp; omega)
      change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 ≤ a₁ at hle
      rwa [hjeq] at hle
    have hsub := starShaped_sublevelGraph_subsingleton_of_not_mem_vertices hfin hstar ha₁_c
      hno_eq₁ hgap₁
    refine ⟨fun c₁ c₂ => ?_⟩
    have heq := hsub.elim (SimpleGraph.ConnectedComponent.map e₁.toHom c₁)
      (SimpleGraph.ConnectedComponent.map e₁.toHom c₂)
    have := congrArg (SimpleGraph.ConnectedComponent.map e₁.symm.toHom) heq
    rwa [map_iso_symm_apply e₁, map_iso_symm_apply e₁] at this
  · push Not at hu1
    have hu1_lt : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) center :=
      lt_of_le_of_ne hu1 (hno_eq₁ h.u)
    by_cases hv1 : heightFn (unitVec θ₁) h.v.1 < heightFn (unitVec θ₁) center
    · -- Both `u, v` below `center` at `θ₁`, so both are above `center` at `θ₂`.
      have hv2_gt : heightFn (unitVec θ₂) center < heightFn (unitVec θ₂) h.v.1 := by
        have hvc : heightFn (unitVec θ₀) h.v.1 = heightFn (unitVec θ₀) center :=
          heq_uv.symm.trans huc
        have hv_diff₁ := heightFn_unitVec_add θ₀ (θ₁ - θ₀) (h.v.1 - center)
        simp only [add_sub_cancel, heightFn_sub, hvc, sub_self, mul_zero, zero_add] at hv_diff₁
        have hv_diff₂ := heightFn_unitVec_add θ₀ (θ₂ - θ₀) (h.v.1 - center)
        simp only [add_sub_cancel, heightFn_sub, hvc, sub_self, mul_zero, zero_add] at hv_diff₂
        have hsin1 : Real.sin (θ₁ - θ₀) < 0 := by
          have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ₀ - θ₁)
            (by linarith [Real.pi_pos])
          rw [show θ₁ - θ₀ = -(θ₀ - θ₁) by ring, Real.sin_neg]; linarith
        have hsin2 : 0 < Real.sin (θ₂ - θ₀) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        have hpw : 0 < heightFn (perpVec θ₀) h.v.1 - heightFn (perpVec θ₀) center := by nlinarith
        nlinarith
      let e₂ := prefixSublevelIso hfin h2.isGeneric hkpos (le_of_lt hk_len2)
      let a₂ := heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k - 1]'(by omega)).1
      have ha₂_c : a₂ < heightFn (unitVec θ₂) center := by
        have hmem₁ : (genericOrder K hfin θ₂)[k - 1]'(by omega) ∈
            prefixVerts (genericOrder K hfin θ₁) k :=
          (prefixVerts_eq_of_le h le_rfl).symm ▸
            ((mem_prefixVerts_iff _ k _).mpr ⟨⟨k - 1, by omega⟩, by dsimp; omega, rfl⟩)
        exact height_lt_center_right_of_crit_lt h02 hreg₂
          (huc ▸ prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq hmem₁)
      have hgap₂ : ∀ z : K.vertices, heightFn (unitVec θ₂) z.1 < heightFn (unitVec θ₂) center →
          heightFn (unitVec θ₂) z.1 ≤ a₂ := by
        intro z hz
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₂).complete z)
        have hjk : j < k := by
          by_contra hge; push Not at hge
          have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₂)
            (i := ⟨k, hk_len2⟩) (j := ⟨j, hj⟩) hge
          change heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k]'hk_len2).1 ≤
            heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[j]'hj).1 at hle
          rw [h.swap_k, ← h.v_eq, hjeq] at hle; linarith
        have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₂)
          (i := ⟨j, hj⟩) (j := ⟨k - 1, by omega⟩) (by dsimp; omega)
        change heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[j]'hj).1 ≤ a₂ at hle
        rwa [hjeq] at hle
      have hsub₂ := starShaped_sublevelGraph_subsingleton_of_not_mem_vertices hfin hstar ha₂_c
        hno_eq₂ hgap₂
      let ep := prefixIsoLe (oneSkeleton K) h le_rfl
      refine ⟨fun c₁ c₂ => ?_⟩
      have heq := hsub₂.elim
        (SimpleGraph.ConnectedComponent.map e₂.toHom
          (SimpleGraph.ConnectedComponent.map ep.toHom c₁))
        (SimpleGraph.ConnectedComponent.map e₂.toHom
          (SimpleGraph.ConnectedComponent.map ep.toHom c₂))
      have h1' := congrArg (SimpleGraph.ConnectedComponent.map e₂.symm.toHom) heq
      rw [map_iso_symm_apply e₂, map_iso_symm_apply e₂] at h1'
      have h2' := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) h1'
      rwa [map_iso_symm_apply ep, map_iso_symm_apply ep] at h2'
    · -- `h_{θ₁}(u) < h_{θ₁}(center) < h_{θ₁}(v)`: `prefixGraph ord₁ (k + 1)` is `Subsingleton`,
      -- while by Lemma 8 at `θ₀`, `h.u` is adjacent to at most one component of `prefixGraph k`.
      push Not at hv1
      have hv1_gt : heightFn (unitVec θ₁) center < heightFn (unitVec θ₁) h.v.1 :=
        lt_of_le_of_ne hv1 (hno_eq₁ h.v).symm
      let e₁ := prefixSublevelIso hfin h1.isGeneric (Nat.succ_pos k) (le_of_lt h.hk)
      have ha₁_c : heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 <
          heightFn (unitVec θ₁) center := by
        rw [← h.u_eq]; exact hu1_lt
      have hgap₁ : ∀ z : K.vertices, heightFn (unitVec θ₁) z.1 < heightFn (unitVec θ₁) center →
          heightFn (unitVec θ₁) z.1 ≤
            heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 := by
        intro z hz
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₁).complete z)
        have hjk1 : j < k + 1 := by
          by_contra hge; push Not at hge
          have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₁)
            (i := ⟨k + 1, h.hk⟩) (j := ⟨j, hj⟩) hge
          change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k + 1]'h.hk).1 ≤
            heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 at hle
          rw [← h.v_eq, hjeq] at hle; linarith
        have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₁)
          (i := ⟨j, hj⟩) (j := ⟨k, hk_len1⟩) (by dsimp; omega)
        change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 ≤ _ at hle
        rwa [hjeq] at hle
      have hsub_k1_sub := starShaped_sublevelGraph_subsingleton_of_not_mem_vertices hfin hstar
        ha₁_c hno_eq₁ hgap₁
      have hsub_k1 : Subsingleton
          (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).ConnectedComponent :=
        ⟨fun d₁ d₂ => by
          have heq := hsub_k1_sub.elim (SimpleGraph.ConnectedComponent.map e₁.toHom d₁)
            (SimpleGraph.ConnectedComponent.map e₁.toHom d₂)
          have := congrArg (SimpleGraph.ConnectedComponent.map e₁.symm.toHom) heq
          rwa [map_iso_symm_apply e₁, map_iso_symm_apply e₁] at this⟩
      have hSu_sub : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
          ⟨k, hk_len1⟩).Subsingleton := by
        intro c₁ hc₁ c₂ hc₂
        obtain ⟨x₁, hx₁, hadj₁⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ c₁).mp hc₁
        obtain ⟨x₂, hx₂, hadj₂⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ c₂).mp hc₂
        let e₀ := prefixSublevelIsoAtCrit hfin hiff₀
        have heq_sub := starShaped_center_boundary_deg_le_one hfin hstar ha₀_c
          (fun hEq => hnc (hEq ▸ h.u.2)) huc (fun z hz => hgap₀ z (huc.symm ▸ hz))
          (u₁ := e₀ x₁) (u₂ := e₀ x₂)
          (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadj₁)
          (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadj₂)
        have h1' : SimpleGraph.ConnectedComponent.map e₀.toHom c₁ =
            SimpleGraph.ConnectedComponent.map e₀.toHom c₂ := by
          rw [← hx₁, ← hx₂]; exact heq_sub
        have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) h1'
        rwa [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this
      refine ⟨fun c₁ c₂ => ?_⟩
      have hstep_eq : SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c₁ =
          SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c₂ :=
        hsub_k1.elim _ _
      rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₁
          ⟨k, hk_len1⟩ c₁ c₂).mp hstep_eq with heq | ⟨hc₁, hc₂⟩
      · exact heq
      · exact hSu_sub hc₁ hc₂

/-- **Case 2 (`h_{θ₀}(h.u) = h_{θ₀}(center)`, `center ∉ K.vertices`)**: Since `prefixGraph ord₁ k`
is `Subsingleton` and no pair dies at `m ≥ k + 2`, the transition is Case D (`(u, v)` dies), Case D'
(`(v, u)` is born), or the identity bijection, with every surviving pair dying at `m < k`. -/
theorem step_nonvert_center {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    (hnc : center ∉ K.vertices)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (huc : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) center) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hsub_k := prefixGraph_k_subsingleton_of_nonvert_center hfin hstar hnc h10 h02 hgap
    hreg₁ hreg₂ h heq_uv huniq huc
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  have hsub_k2 : Subsingleton
      (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).ConnectedComponent := by
    let ep := prefixIsoLe (oneSkeleton K) h le_rfl
    refine ⟨fun c₁ c₂ => ?_⟩
    have := congrArg (SimpleGraph.ConnectedComponent.map ep.toHom)
      (hsub_k.elim (SimpleGraph.ConnectedComponent.map ep.symm.toHom c₁)
        (SimpleGraph.ConnectedComponent.map ep.symm.toHom c₂))
    rwa [map_iso_apply_symm ep, map_iso_apply_symm ep] at this
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  have hk_empty₁ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    obtain ⟨c, _, ⟨c', _, hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
    rw [hsub_k.elim c c'] at hlt; exact lt_irrefl _ hlt
  have hk_empty₂ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    obtain ⟨c, _, ⟨c', _, hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
    rw [hsub_k2.elim c c'] at hlt; exact lt_irrefl _ hlt
  have hge_empty₁ : ∀ m : Fin (genericOrder K hfin θ₁).length, k + 2 ≤ m.1 →
      elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m = [] := by
    intro m hm
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    have hdeath := starShaped_death_le_center hfin hcenter hstar h1
      ((mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr ⟨m, hp⟩)
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hp
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) p.2.1 := by
      rw [congrArg Prod.snd hpeq, ← huc]
      exact ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq hm
    have hgt₁ := height_gt_center_left_of_crit_gt h10 hreg₁ hgt₀
    linarith [hdeath.2 hnc]
  have hge_empty₂ : ∀ m : Fin (genericOrder K hfin θ₂).length, k + 2 ≤ m.1 →
      elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m = [] := by
    intro m hm
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    have hdeath := starShaped_death_le_center hfin hcenter hstar h2
      ((mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr ⟨m, hp⟩)
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hp
    have hm₁ : m.1 < (genericOrder K hfin θ₁).length := by have := h.len_eq; omega
    have heqm := h.eq_other m.1 hm₁ (by omega) (by omega)
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) p.2.1 := by
      rw [congrArg Prod.snd hpeq, ← huc]
      have hgt := ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq (m := ⟨m.1, hm₁⟩) hm
      change heightFn (unitVec θ₀) h.u.1 <
        heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[m.1]'hm₁).1 at hgt
      rwa [← heqm] at hgt
    have hgt₂ := height_gt_center_right_of_crit_gt h02 hreg₂ hgt₀
    linarith [hdeath.2 hnc]
  -- Helper: any pair `p ∈ D₁` dying at `m = k + 1` forces Case D and `p = (h.u, h.v)`.
  have hk1_only_D : ∀ p, p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩ →
      adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ ∧
      (adjV (oneSkeleton K) h).Nonempty ∧ (oneSkeleton K).Adj h.u h.v ∧ p = (h.u, h.v) := by
    intro p hp
    obtain ⟨d, hd, ⟨d', hd', hlt⟩, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
    have hd_ne : d ≠ d' := fun hEq => by rw [hEq] at hlt; exact lt_irrefl _ hlt
    have hSu_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ := by
      by_contra hne
      obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hto : ∀ a : (prefixGraph (oneSkeleton K)
            (genericOrder K hfin θ₁) (k + 1)).ConnectedComponent,
          a = SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c₀ := by
        intro a
        induction a using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          by_cases hxk : x.1 ∈ prefixVerts (genericOrder K hfin θ₁) k
          · rw [← prefixStepHom_mk (oneSkeleton K) (genericOrder K hfin θ₁) k hxk x.2,
              hsub_k.elim
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
                  ⟨x.1, hxk⟩) c₀]
          · obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff _ (k + 1) x.1).mp x.2
            have hjk : j.1 = k := by
              by_contra hne'
              exact hxk ((mem_prefixVerts_iff _ k x.1).mpr ⟨j, by omega, hjeq⟩)
            have hxu : x = ⟨(genericOrder K hfin θ₁)[k]'hk_len1,
                (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, rfl⟩⟩ := by
              apply Subtype.ext; rw [← hjeq]
              change (genericOrder K hfin θ₁)[j.1]'j.2 = (genericOrder K hfin θ₁)[k]'hk_len1
              simp only [hjk]
            rw [hxu]
            exact (step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ hc₀).symm
      exact hd_ne ((hto d).trans (hto d').symm)
    let du := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
      ⟨h.u, (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨hadj, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d').mp hd' with ⟨_, rfl⟩ | ⟨c', hc', rfl⟩
      · exact absurd rfl hd_ne
      · have hdu_k : compBirthIdx du = k := by
          have hle : compBirthIdx du ≤ k :=
            compBirthIdx_le (j := ⟨k, hk_len1⟩) (Nat.lt_succ_self k)
              (by congr 1; exact Subtype.ext h.u_eq.symm)
          obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec du
          by_contra hne'
          have hlt' : compBirthIdx du < k := by omega
          have hmk' : (prefixGraph (oneSkeleton K)
                (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
                ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                  (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨_, hj⟩, by omega, rfl⟩⟩ =
              SimpleGraph.ConnectedComponent.map
                (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
                  ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                    (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) :=
            (prefixStepHom_mk _ _ _ _ _).symm
          rw [hsub_k.elim
            ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
              ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) c'] at hmk'
          exact hd_ne (hspec.symm.trans hmk')
        have hdu_v : compBirthVert du = h.u := by
          rw [compBirthVert_eq, h.u_eq]
          obtain ⟨hj, _, _⟩ := compBirthIdx_spec du
          change (genericOrder K hfin θ₁)[compBirthIdx du]'hj =
            (genericOrder K hfin θ₁)[k]'hk_len1
          simp only [hdu_k]
        exact ⟨hSu_empty, ⟨c', hc'⟩, hadj, hpeq.trans (Prod.ext hdu_v h.v_eq.symm)⟩
    · rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d').mp hd' with ⟨_, rfl⟩ | ⟨c', _, rfl⟩
      · exfalso
        have hnc' : c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
          rw [hSu_empty]; exact id
        have hb := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hnc'
        obtain ⟨_, hck, _⟩ := compBirthIdx_spec c
        have hdu_ge : k ≤ compBirthIdx du := by
          by_contra hlt'; push Not at hlt'
          obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec du
          have hmk' : (prefixGraph (oneSkeleton K)
                (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
                ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                  (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨_, hj⟩, by omega, rfl⟩⟩ =
              SimpleGraph.ConnectedComponent.map
                (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
                  ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                    (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) :=
            (prefixStepHom_mk _ _ _ _ _).symm
          rw [hsub_k.elim
            ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
              ⟨(genericOrder K hfin θ₁)[compBirthIdx du]'hj,
                (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) c] at hmk'
          exact hd_ne (hmk'.symm.trans hspec)
        change compBirthIdx du < _ at hlt
        rw [hb.1] at hlt; omega
      · exact absurd (congrArg _ (hsub_k.elim c c')) hd_ne
  -- Symmetrically, any pair `q ∈ D₂` dying at `m = k + 1` forces Case D' and `q = (h.v, h.u)`.
  have hk1_only_D' : ∀ q, q ∈ elderStepPairs (oneSkeleton K)
      (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩ →
      (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩).Nonempty ∧
      adjV (oneSkeleton K) h = ∅ ∧ (oneSkeleton K).Adj h.u h.v ∧ q = (h.v, h.u) := by
    intro q hq
    obtain ⟨d, hd, ⟨d', hd', hlt⟩, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ q).mp hq
    have hd_ne : d ≠ d' := fun hEq => by rw [hEq] at hlt; exact lt_irrefl _ hlt
    have hSv_empty : adjV (oneSkeleton K) h = ∅ := by
      by_contra hne
      obtain ⟨c₀, hc₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      let c₀' := SimpleGraph.ConnectedComponent.map (prefixIsoLe (oneSkeleton K) h le_rfl).toHom c₀
      have hc₀' : c₀' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
        (adjPrevComps_ord2_k_iff (oneSkeleton K) h c₀).mpr hc₀
      have hto : ∀ a : (prefixGraph (oneSkeleton K)
            (genericOrder K hfin θ₂) (k + 1)).ConnectedComponent,
          a = SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k) c₀' := by
        intro a
        induction a using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          by_cases hxk : x.1 ∈ prefixVerts (genericOrder K hfin θ₂) k
          · rw [← prefixStepHom_mk (oneSkeleton K) (genericOrder K hfin θ₂) k hxk x.2,
              hsub_k2.elim
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
                  ⟨x.1, hxk⟩) c₀']
          · obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff _ (k + 1) x.1).mp x.2
            have hjk : j.1 = k := by
              by_contra hne'
              exact hxk ((mem_prefixVerts_iff _ k x.1).mpr ⟨j, by omega, hjeq⟩)
            have hxv : x = ⟨(genericOrder K hfin θ₂)[k]'hk_len2,
                (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, rfl⟩⟩ := by
              apply Subtype.ext; rw [← hjeq]
              change (genericOrder K hfin θ₂)[j.1]'j.2 = (genericOrder K hfin θ₂)[k]'hk_len2
              simp only [hjk]
            rw [hxv]
            exact (step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩ hc₀').symm
      exact hd_ne ((hto d).trans (hto d').symm)
    have hSu2_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ = ∅ := by
      ext c'; simp only [Set.mem_empty_iff_false, iff_false]; intro hc'
      have hce := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl c'
      rw [← hce, adjPrevComps_ord2_k_iff, hSv_empty] at hc'; exact hc'
    let dv := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
      ⟨h.symm.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
        ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩⟩
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d).mp hd with
        ⟨hadj, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d').mp hd' with
          ⟨_, rfl⟩ | ⟨c', hc', rfl⟩
      · exact absurd rfl hd_ne
      · have hSu_ne :
            (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩).Nonempty := by
          obtain ⟨x, _, hadjx⟩ := (mem_adjV_iff (oneSkeleton K) h.symm c').mp hc'
          have hx₁ : x.1 ∈ prefixVerts (genericOrder K hfin θ₁) k :=
            (prefixVerts_eq_of_le h le_rfl).symm ▸ x.2
          exact ⟨(prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
              ⟨x.1, hx₁⟩,
            (mem_adjPrevComps_iff (oneSkeleton K) _ _ _).mpr ⟨⟨x.1, hx₁⟩, rfl, by
              rw [h.symm_v, h.u_eq] at hadjx; exact hadjx⟩⟩
        have hdv_k : compBirthIdx dv = k := by
          have hle : compBirthIdx dv ≤ k :=
            compBirthIdx_le (j := ⟨k, hk_len2⟩) (Nat.lt_succ_self k)
              (by congr 1; exact Subtype.ext h.symm.u_eq.symm)
          obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec dv
          by_contra hne'
          have hlt' : compBirthIdx dv < k := by omega
          have hmk' : (prefixGraph (oneSkeleton K)
                (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
                ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                  (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨_, hj⟩, by omega, rfl⟩⟩ =
              SimpleGraph.ConnectedComponent.map
                (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k)
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
                  ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                    (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) :=
            (prefixStepHom_mk _ _ _ _ _).symm
          rw [hsub_k2.elim
            ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
              ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) c'] at hmk'
          exact hd_ne (hspec.symm.trans hmk')
        have hdv_v : compBirthVert dv = h.v := by
          rw [compBirthVert_eq, h.v_eq, ← h.swap_k]
          obtain ⟨hj, _, _⟩ := compBirthIdx_spec dv
          change (genericOrder K hfin θ₂)[compBirthIdx dv]'hj =
            (genericOrder K hfin θ₂)[k]'hk_len2
          simp only [hdv_k]
        have hadj' : (oneSkeleton K).Adj h.u h.v := by
          rw [h.symm_u, h.symm_v] at hadj; exact hadj.symm
        have hv_eq2 : (genericOrder K hfin θ₂)[k + 1]'hk1_len2 = h.u :=
          h.swap_k1.trans h.u_eq.symm
        exact ⟨hSu_ne, hSv_empty, hadj', hpeq.trans (Prod.ext hdv_v hv_eq2)⟩
    · rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d').mp hd' with
          ⟨_, rfl⟩ | ⟨c', _, rfl⟩
      · exfalso
        have hnc' : c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
          rw [hSu2_empty]; exact id
        have hb := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c hnc'
        obtain ⟨_, hck, _⟩ := compBirthIdx_spec c
        have hdv_ge : k ≤ compBirthIdx dv := by
          by_contra hlt'; push Not at hlt'
          obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec dv
          have hmk' : (prefixGraph (oneSkeleton K)
                (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
                ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                  (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨_, hj⟩, by omega, rfl⟩⟩ =
              SimpleGraph.ConnectedComponent.map
                (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k)
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
                  ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                    (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) :=
            (prefixStepHom_mk _ _ _ _ _).symm
          rw [hsub_k2.elim
            ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
              ⟨(genericOrder K hfin θ₂)[compBirthIdx dv]'hj,
                (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, hlt', rfl⟩⟩) c] at hmk'
          exact hd_ne (hmk'.symm.trans hspec)
        change compBirthIdx dv < _ at hlt
        rw [hb.1] at hlt; omega
      · exact absurd (congrArg _ (hsub_k2.elim c c')) hd_ne
  by_cases hD : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ ∧
      (adjV (oneSkeleton K) h).Nonempty ∧ (oneSkeleton K).Adj h.u h.v
  · obtain ⟨hSu, hSv, hadj⟩ := hD
    obtain ⟨_, huv_nin₂, hother⟩ := transposition_case_D (oneSkeleton K) h hSu hSv hadj
    have hlt_k_surv : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
        p ≠ (h.u, h.v) →
        ∃ m : Fin (genericOrder K hfin θ₁).length, m.1 < k ∧
          p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m := by
      intro p hp hne
      obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
      by_cases hlt : m.1 < k
      · exact ⟨m, hlt, hm⟩
      · by_cases hmk : m.1 = k
        · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk
          rw [this, hk_empty₁] at hm; cases hm
        · by_cases hmk1 : m.1 = k + 1
          · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1
            rw [this] at hm; exact absurd (hk1_only_D p hm).2.2.2 hne
          · rw [hge_empty₁ m (by omega)] at hm; cases hm
    refine ⟨{
      next := fun p => if p = (h.u, h.v) then none else some p
      prev := some
      next_mem := fun p hp q hq => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact (hother p hpe).mp hp
      prev_mem := fun q hq p hp => by
        cases hp
        have hne : q ≠ (h.u, h.v) := fun hEq => huv_nin₂ (hEq ▸ hq)
        exact (hother q hne).mpr hq
      prev_next := fun p _ q hq => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
      next_prev := fun q hq p hp => by
        cases hp
        have hne : q ≠ (h.u, h.v) := fun hEq => huv_nin₂ (hEq ▸ hq)
        simp [hne]
      cont_at := fun p _ q hq => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
      surviving_off_diag := fun p hp q hq => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · exact off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hpe
      death_on_diag := fun p _ hnone => by
        by_cases hpe : p = (h.u, h.v)
        · rw [hpe]; exact heq_uv
        · simp [hpe] at hnone
      birth_on_diag := fun _ _ h => by cases h
      birth_unique := fun _ _ _ _ h => by cases h
      birth_local_min := fun _ _ h => by cases h
      state_mono := fun p hp q hq hr => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
          obtain ⟨m, hmk, hm⟩ := hlt_k_surv p hp hpe
          exact (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mp hr
      angle_mono := fun p hp q hq _ => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
          obtain ⟨m, hmk, hm⟩ := hlt_k_surv p hp hpe
          exact le_of_eq (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).2.symm
      switch_bounds := fun p hp q hq hnr hr => by
        by_cases hpe : p = (h.u, h.v)
        · simp [hpe] at hq
        · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
          obtain ⟨m, hmk, hm⟩ := hlt_k_surv p hp hpe
          exact absurd ((state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mpr hr) hnr
      no_birth_and_death := Or.inr fun _ _ h => by cases h
    }⟩
  · by_cases hD' : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩).Nonempty ∧
        adjV (oneSkeleton K) h = ∅ ∧ (oneSkeleton K).Adj h.u h.v
    · obtain ⟨hSu, hSv, hadj⟩ := hD'
      obtain ⟨_, hvu_nin₁, hother⟩ := transposition_case_D' (oneSkeleton K) h hSu hSv hadj
      have hlt_k₁ : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
          ∃ m : Fin (genericOrder K hfin θ₁).length, m.1 < k ∧
            p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m := by
        intro p hp
        obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
        by_cases hlt : m.1 < k
        · exact ⟨m, hlt, hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk
            rw [this, hk_empty₁] at hm; cases hm
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1
              rw [this] at hm
              exact absurd (hk1_only_D p hm).1 (Set.nonempty_iff_ne_empty.mp hSu)
            · rw [hge_empty₁ m (by omega)] at hm; cases hm
      refine ⟨{
        next := some
        prev := fun q => if q = (h.v, h.u) then none else some q
        next_mem := fun p hp q hq => by
          cases hq
          have hne : p ≠ (h.v, h.u) := fun hEq => hvu_nin₁ (hEq ▸ hp)
          exact (hother p hne).mp hp
        prev_mem := fun q hq p hp => by
          by_cases hqe : q = (h.v, h.u)
          · simp [hqe] at hp
          · simp only [hqe, ↓reduceIte, Option.some.injEq] at hp
            subst hp; exact (hother q hqe).mpr hq
        prev_next := fun p hp q hq => by
          cases hq
          have hne : p ≠ (h.v, h.u) := fun hEq => hvu_nin₁ (hEq ▸ hp)
          simp [hne]
        next_prev := fun q _ p hp => by
          by_cases hqe : q = (h.v, h.u)
          · simp [hqe] at hp
          · simp only [hqe, ↓reduceIte, Option.some.injEq] at hp; subst hp; rfl
        cont_at := fun _ _ _ hq => by cases hq; rfl
        surviving_off_diag := fun p hp _ _ => by
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
          have hne : p ≠ (h.u, h.v) := fun hEq => by
            let ik1 : Fin (genericOrder K hfin θ₁).length := ⟨k + 1, h.hk⟩
            have hv : (genericOrder K hfin θ₁)[m] = (genericOrder K hfin θ₁)[ik1] :=
              (congrArg Prod.snd hpeq).symm.trans ((congrArg Prod.snd hEq).trans h.v_eq)
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) hv)
            dsimp only [ik1] at this; omega
          exact off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hne
        death_on_diag := fun _ _ h => by cases h
        birth_on_diag := fun q _ hnone => by
          by_cases hqe : q = (h.v, h.u)
          · rw [hqe]; exact heq_uv.symm
          · simp [hqe] at hnone
        birth_unique := fun q₁ _ q₂ _ h1' h2' => by
          by_cases hq1 : q₁ = (h.v, h.u)
          · by_cases hq2 : q₂ = (h.v, h.u)
            · exact hq1.trans hq2.symm
            · simp [hq2] at h2'
          · simp [hq1] at h1'
        birth_local_min := fun q _ hnone => by
          by_cases hqe : q = (h.v, h.u)
          · rw [hqe]
            exact birth_local_min_of_caseD' hfin h1.isGeneric h2.isGeneric h hSv hadj
          · simp [hqe] at hnone
        state_mono := fun p hp q hq hr => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mp hr
        angle_mono := fun p hp q hq _ => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact le_of_eq (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).2.symm
        switch_bounds := fun p hp q hq hnr hr => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact absurd ((state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mpr hr) hnr
        no_birth_and_death := Or.inl fun _ _ h => by cases h
      }⟩
    · have hlt_k₁ : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
          ∃ m : Fin (genericOrder K hfin θ₁).length, m.1 < k ∧
            p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m := by
        intro p hp
        obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
        by_cases hlt : m.1 < k
        · exact ⟨m, hlt, hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk
            rw [this, hk_empty₁] at hm; cases hm
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1
              rw [this] at hm
              obtain ⟨h1', h2', h3', _⟩ := hk1_only_D p hm
              exact absurd ⟨h1', h2', h3'⟩ hD
            · rw [hge_empty₁ m (by omega)] at hm; cases hm
      have hlt_k₂ : ∀ q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂),
          ∃ m : Fin (genericOrder K hfin θ₂).length, m.1 < k ∧
            q ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m := by
        intro q hq
        obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mp hq
        by_cases hlt : m.1 < k
        · exact ⟨m, hlt, hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len2⟩ := Fin.ext hmk
            rw [this, hk_empty₂] at hm; cases hm
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, hk1_len2⟩ := Fin.ext hmk1
              rw [this] at hm
              obtain ⟨h1', h2', h3', _⟩ := hk1_only_D' q hm
              exact absurd ⟨h1', h2', h3'⟩ hD'
            · rw [hge_empty₂ m (by omega)] at hm; cases hm
      refine ⟨{
        next := some
        prev := some
        next_mem := fun p hp q hq => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr
            ⟨⟨m.1, by have := h.len_eq; omega⟩,
              (elderStepPairs_eq_of_lt (oneSkeleton K) h hmk p).mpr hm⟩
        prev_mem := fun q hq p hp => by
          cases hp
          obtain ⟨m, hmk, hm⟩ := hlt_k₂ q hq
          exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mpr
            ⟨⟨m.1, by have := h.len_eq; omega⟩,
              (elderStepPairs_eq_of_lt (oneSkeleton K) h hmk q).mp hm⟩
        prev_next := fun _ _ _ hq => by cases hq; rfl
        next_prev := fun _ _ _ hp => by cases hp; rfl
        cont_at := fun _ _ _ hq => by cases hq; rfl
        surviving_off_diag := fun p hp _ _ => by
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
          have hne : p ≠ (h.u, h.v) := fun hEq => by
            let ik1 : Fin (genericOrder K hfin θ₁).length := ⟨k + 1, h.hk⟩
            have hv : (genericOrder K hfin θ₁)[m] = (genericOrder K hfin θ₁)[ik1] :=
              (congrArg Prod.snd hpeq).symm.trans ((congrArg Prod.snd hEq).trans h.v_eq)
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) hv)
            dsimp only [ik1] at this; omega
          exact off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hne
        death_on_diag := fun _ _ h => by cases h
        birth_on_diag := fun _ _ h => by cases h
        birth_unique := fun _ _ _ _ h => by cases h
        birth_local_min := fun _ _ h => by cases h
        state_mono := fun p hp q hq hr => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mp hr
        angle_mono := fun p hp q hq _ => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact le_of_eq (state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).2.symm
        switch_bounds := fun p hp q hq hnr hr => by
          cases hq
          obtain ⟨m, hmk, hm⟩ := hlt_k₁ p hp
          exact absurd ((state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hmk hm).1.mpr hr) hnr
        no_birth_and_death := Or.inl fun _ _ h => by cases h
      }⟩

/-! ## Component-Vertex and Extremal-Angle Helpers -/

/-- Helper: `compVertFinset` of `step c` equals `compVertFinset c` whenever `c ∉ adjPrevComps m`. -/
theorem compVertFinset_step_notMem {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {ord : List K.vertices} (hnodup : ord.Nodup)
    (m : Fin ord.length)
    (c : (prefixGraph (oneSkeleton K) ord m.1).ConnectedComponent)
    (hnc : c ∉ adjPrevComps (oneSkeleton K) ord m) :
    compVertFinset hfin
        (SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1) c) =
      compVertFinset hfin c := by
  ext v
  rw [mem_compVertFinset_iff, mem_compVertFinset_iff]
  constructor
  · rintro ⟨hv1, hmk1⟩
    have hvk : v ∈ prefixVerts ord m.1 := by
      obtain ⟨j, hjm1, hjeq⟩ := (mem_prefixVerts_iff ord (m.1 + 1) v).mp hv1
      by_cases hjm : j.1 = m.1
      · exfalso
        have hvm : v = ord[m] := hjeq.symm.trans (by
          change ord[j.1]'j.2 = ord[m.1]'m.2; simp only [hjm])
        obtain ⟨u, hu⟩ := c.exists_rep
        have hreach : (prefixGraph (oneSkeleton K) ord (m.1 + 1)).Reachable
            ⟨v, hv1⟩ (prefixStepHom (oneSkeleton K) ord m.1 u) :=
          SimpleGraph.ConnectedComponent.exact (hmk1.trans (by rw [← hu]; rfl))
        obtain ⟨w⟩ := hreach.symm
        have hhas : ∀ {a b : {x : K.vertices // x ∈ prefixVerts ord (m.1 + 1)}}
            (p : (prefixGraph (oneSkeleton K) ord (m.1 + 1)).Walk a b),
            (∃ ha : a.1 ∈ prefixVerts ord m.1,
              (prefixGraph (oneSkeleton K) ord m.1).connectedComponentMk ⟨a.1, ha⟩ = c) →
            b.1 = ord[m] → c ∈ adjPrevComps (oneSkeleton K) ord m := by
          intro a b p
          induction p with
          | @nil a =>
            rintro ⟨ha, _⟩ hb
            obtain ⟨j', hj'm, hj'eq⟩ := (mem_prefixVerts_iff ord m.1 a.1).mp ha
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
              (hj'eq.trans hb))
            omega
          | @cons a x b hadj' rest ih =>
            rintro ⟨ha, hac⟩ hb
            have hadjG : (oneSkeleton K).Adj a.1 x.1 :=
              (prefixGraph_adj_iff (oneSkeleton K) ord (m.1 + 1) a x).mp hadj'
            by_cases hxm : x.1 = ord[m]
            · exact (mem_adjPrevComps_iff (oneSkeleton K) ord m c).mpr
                ⟨⟨a.1, ha⟩, hac, hxm ▸ hadjG⟩
            · obtain ⟨j', hj'm1, hj'eq⟩ := (mem_prefixVerts_iff ord (m.1 + 1) x.1).mp x.2
              have hj'ne : j'.1 ≠ m.1 := fun hEq => hxm (by
                rw [← hj'eq]; change ord[j'.1]'j'.2 = ord[m.1]'m.2; simp only [hEq])
              have hx_k : x.1 ∈ prefixVerts ord m.1 :=
                (mem_prefixVerts_iff ord m.1 x.1).mpr ⟨j', by omega, hj'eq⟩
              have hadj_k : (prefixGraph (oneSkeleton K) ord m.1).Adj ⟨a.1, ha⟩ ⟨x.1, hx_k⟩ :=
                (prefixGraph_adj_iff (oneSkeleton K) ord m.1 _ _).mpr hadjG
              exact ih
                ⟨hx_k, (SimpleGraph.ConnectedComponent.sound hadj_k.reachable).symm.trans hac⟩ hb
        have hu_pref : (prefixStepHom (oneSkeleton K) ord m.1 u).1 ∈ prefixVerts ord m.1 := by
          rw [prefixStepHom_apply_val]; exact u.2
        have hu_mk : (prefixGraph (oneSkeleton K) ord m.1).connectedComponentMk
            ⟨(prefixStepHom (oneSkeleton K) ord m.1 u).1, hu_pref⟩ = c := by
          have : (⟨(prefixStepHom (oneSkeleton K) ord m.1 u).1, hu_pref⟩ :
              {x : K.vertices // x ∈ prefixVerts ord m.1}) = u :=
            Subtype.ext (prefixStepHom_apply_val _ _ _ u)
          rwa [this]
        exact hnc (hhas w ⟨hu_pref, hu_mk⟩ hvm)
      · exact (mem_prefixVerts_iff ord m.1 v).mpr ⟨j, by omega, hjeq⟩
    refine ⟨hvk, ?_⟩
    have hstep_eq : SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1)
          ((prefixGraph (oneSkeleton K) ord m.1).connectedComponentMk ⟨v, hvk⟩) =
        SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1) c := by
      rw [prefixStepHom_mk]; exact hmk1
    rcases (prefixStep_merge_iff (oneSkeleton K) hnodup m _ c).mp hstep_eq with hEq | ⟨_, hc⟩
    · exact hEq
    · exact absurd hc hnc
  · rintro ⟨hvk, hmk⟩
    have hv1 : v ∈ prefixVerts ord (m.1 + 1) := by
      obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord m.1 v).mp hvk
      exact (mem_prefixVerts_iff ord (m.1 + 1) v).mpr ⟨j, by omega, hjeq⟩
    exact ⟨hv1, by rw [← prefixStepHom_mk (oneSkeleton K) ord m.1 hvk hv1, hmk]⟩

/-- Helper: when `adjPrevComps ord m = {c_w}` (a singleton), `compVertFinset` of `step c_w` is
`insert ord[m] (compVertFinset c_w)`. -/
theorem compVertFinset_step_singleton {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {ord : List K.vertices} (hnodup : ord.Nodup)
    (m : Fin ord.length)
    (c_w : (prefixGraph (oneSkeleton K) ord m.1).ConnectedComponent)
    (hmem : c_w ∈ adjPrevComps (oneSkeleton K) ord m)
    (hsub : (adjPrevComps (oneSkeleton K) ord m).Subsingleton) :
    compVertFinset hfin
        (SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1) c_w) =
      insert (ord[m]) (compVertFinset hfin c_w) := by
  ext v
  rw [Finset.mem_insert, mem_compVertFinset_iff, mem_compVertFinset_iff]
  constructor
  · rintro ⟨hv1, hmk1⟩
    by_cases hvm : v = ord[m]
    · exact Or.inl hvm
    · right
      obtain ⟨j, hjm1, hjeq⟩ := (mem_prefixVerts_iff ord (m.1 + 1) v).mp hv1
      have hjm : j.1 ≠ m.1 := fun hEq => hvm (by
        rw [← hjeq]; change ord[j.1]'j.2 = ord[m.1]'m.2; simp only [hEq])
      have hvk : v ∈ prefixVerts ord m.1 :=
        (mem_prefixVerts_iff ord m.1 v).mpr ⟨j, by omega, hjeq⟩
      refine ⟨hvk, ?_⟩
      have hstep_eq : SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1)
            ((prefixGraph (oneSkeleton K) ord m.1).connectedComponentMk ⟨v, hvk⟩) =
          SimpleGraph.ConnectedComponent.map (prefixStepHom (oneSkeleton K) ord m.1) c_w := by
        rw [prefixStepHom_mk]; exact hmk1
      rcases (prefixStep_merge_iff (oneSkeleton K) hnodup m _ c_w).mp hstep_eq with
          hEq | ⟨hv_adj, _⟩
      · exact hEq
      · exact hsub hv_adj hmem
  · rintro (rfl | ⟨hvk, hmk⟩)
    · refine ⟨(mem_prefixVerts_iff ord (m.1 + 1) _).mpr ⟨m, Nat.lt_succ_self m.1, rfl⟩, ?_⟩
      exact (step_eq_mk_k_of_adj (oneSkeleton K) ord m hmem).symm
    · have hv1 : v ∈ prefixVerts ord (m.1 + 1) := by
        obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord m.1 v).mp hvk
        exact (mem_prefixVerts_iff ord (m.1 + 1) v).mpr ⟨j, by omega, hjeq⟩
      exact ⟨hv1, by rw [← prefixStepHom_mk (oneSkeleton K) ord m.1 hvk hv1, hmk]⟩

/-- Helper: inserting a strictly smaller element into a nonempty `Finset ℝ` leaves `max'`
unchanged. -/
theorem finset_max'_insert_of_lt {s : Finset ℝ} (hs : s.Nonempty) {a : ℝ}
    (hlt : ∀ x ∈ s, a < x) :
    (insert a s).max' (Finset.insert_nonempty a s) = s.max' hs := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact le_of_lt (hlt _ (Finset.max'_mem s hs))
    · exact Finset.le_max' s y hys
  · exact Finset.max'_subset hs (Finset.subset_insert a s)

/-- Helper: inserting a strictly larger element into a nonempty `Finset ℝ` leaves `min'`
unchanged. -/
theorem finset_min'_insert_of_gt {s : Finset ℝ} (hs : s.Nonempty) {a : ℝ}
    (hgt : ∀ x ∈ s, x < a) :
    (insert a s).min' (Finset.insert_nonempty a s) = s.min' hs := by
  apply le_antisymm
  · exact Finset.min'_subset hs (Finset.subset_insert a s)
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact le_of_lt (hgt _ (Finset.min'_mem s hs))
    · exact Finset.min'_le s y hys

end Papers.arxiv_2505_04048

end
