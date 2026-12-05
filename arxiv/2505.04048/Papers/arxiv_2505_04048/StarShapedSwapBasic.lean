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

public import Papers.arxiv_2505_04048.StarShapedOrder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Basic Transition-Step Building Blocks for Star-Shaped PHTs

This module proves the foundational lemmas and non-interior cases for `TransitionStep`:

- **Arc convexity**: `heightFn_lt_on_Icc_of_endpoints` and `unwrappedAngle_eq_of_endpoints`.
- **Adjacent-swap extraction**: `adjacentSwap_of_critical` (at any non-generic angle `θ₀` under
  `InGeneralPosition`, `genericOrder` changes by a single `AdjacentSwap`).
- **Step invariance**: `state_angle_unchanged_lt_k`, `state_angle_unchanged_ge_of_not_AB`, and
  `birth_local_min_of_caseD'`.
- **Non-interior transitions**: `step_const_order` (pure center-crossing).
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Arc Convexity of Height Functions and Endpoint Angle Invariance -/

/-- Exact spherical-sine interpolation identity for `heightFn (unitVec θ) z` on any arc `[θ₁, θ₂]`
of length `< π`. -/
theorem sin_mul_heightFn_unitVec (θ₁ θ₂ θ : ℝ) (z : Plane) :
    Real.sin (θ₂ - θ₁) * heightFn (unitVec θ) z =
      Real.sin (θ₂ - θ) * heightFn (unitVec θ₁) z +
      Real.sin (θ - θ₁) * heightFn (unitVec θ₂) z := by
  rw [heightFn_unitVec, heightFn_unitVec, heightFn_unitVec]
  have hc : Real.sin (θ₂ - θ₁) * Real.cos θ =
      Real.sin (θ₂ - θ) * Real.cos θ₁ + Real.sin (θ - θ₁) * Real.cos θ₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  have hs : Real.sin (θ₂ - θ₁) * Real.sin θ =
      Real.sin (θ₂ - θ) * Real.sin θ₁ + Real.sin (θ - θ₁) * Real.sin θ₂ := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  linear_combination z 0 * hc + z 1 * hs

/-- If `h_{θ₁}(z) < 0` and `h_{θ₂}(z) < 0` with `0 < θ₂ - θ₁ < π`, then `h_θ(z) < 0` on all of
`[θ₁, θ₂]`. -/
theorem heightFn_lt_on_Icc_of_endpoints {θ₁ θ₂ : ℝ} (hlt : θ₁ < θ₂) (hgap : θ₂ - θ₁ < Real.pi)
    {z : Plane} (h1 : heightFn (unitVec θ₁) z < 0) (h2 : heightFn (unitVec θ₂) z < 0) :
    ∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) z < 0 := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | h1θ
  · exact h1
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ2
  · exact h2
  have hsin_d : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hgap
  have hsin_1 : 0 < Real.sin (θ₂ - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_2 : 0 < Real.sin (θ - θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hid := sin_mul_heightFn_unitVec θ₁ θ₂ θ z
  nlinarith

/-- Endpoint-only version of `unwrappedAngle_const_on_Icc` over any arc of length `< π`. -/
theorem unwrappedAngle_eq_of_endpoints {center x : Plane} {θ₁ θ₂ : ℝ} (hlt : θ₁ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi)
    (h1 : heightFn (unitVec θ₁) x < heightFn (unitVec θ₁) center)
    (h2 : heightFn (unitVec θ₂) x < heightFn (unitVec θ₂) center) :
    unwrappedAngle center θ₁ x = unwrappedAngle center θ₂ x := by
  refine unwrappedAngle_const_on_Icc center x (le_of_lt hlt) fun θ hθ => ?_
  have hlt_sub := heightFn_lt_on_Icc_of_endpoints hlt hgap (z := x - center)
    (by rw [heightFn_sub]; linarith) (by rw [heightFn_sub]; linarith) θ hθ
  rw [heightFn_sub] at hlt_sub; linarith

/-- When `h_{θ₁}(x) < h_{θ₁}(center)` and `h_{θ₂}(x) < h_{θ₂}(center)` on an arc of span `< π`,
both `unwrappedAngle center θ₁ x` and `unwrappedAngle center θ₂ x` equal
`unwrappedAngle center θ₀ x ∈ (θ₀ + π/2, θ₀ + 3π/2)` for any interior `θ₀ ∈ (θ₁, θ₂)`. -/
theorem unwrappedAngle_mem_Ioo_of_endpoints {center x : Plane} {θ₁ θ₀ θ₂ : ℝ}
    (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi)
    (h1 : heightFn (unitVec θ₁) x < heightFn (unitVec θ₁) center)
    (h2 : heightFn (unitVec θ₂) x < heightFn (unitVec θ₂) center) :
    (θ₀ + Real.pi / 2 < unwrappedAngle center θ₁ x ∧
      unwrappedAngle center θ₁ x < θ₀ + 3 * Real.pi / 2) ∧
    (θ₀ + Real.pi / 2 < unwrappedAngle center θ₂ x ∧
      unwrappedAngle center θ₂ x < θ₀ + 3 * Real.pi / 2) := by
  have h0 : heightFn (unitVec θ₀) x < heightFn (unitVec θ₀) center := by
    have hlt_sub := heightFn_lt_on_Icc_of_endpoints (h10.trans h02) hgap (z := x - center)
      (by rw [heightFn_sub]; linarith) (by rw [heightFn_sub]; linarith) θ₀
      ⟨le_of_lt h10, le_of_lt h02⟩
    rw [heightFn_sub] at hlt_sub; linarith
  have heq1 := unwrappedAngle_eq_of_endpoints h10 (by linarith) h1 h0
  have heq2 := unwrappedAngle_eq_of_endpoints h02 (by linarith) h0 h2
  rw [heq1, ← heq2]
  exact ⟨unwrappedAngle_mem_Ioo center θ₀ x, unwrappedAngle_mem_Ioo center θ₀ x⟩

/-- Continuity of `θ ↦ heightFn (unitVec θ) z`. -/
theorem continuous_heightFn_unitVec (z : Plane) :
    Continuous (fun θ => heightFn (unitVec θ) z) := by
  have hfun : (fun θ => heightFn (unitVec θ) z) =
      fun θ => z 0 * Real.cos θ + z 1 * Real.sin θ := by
    ext θ; exact heightFn_unitVec θ z
  rw [hfun]
  exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)

/-- Height comparison on `[θ₁, θ₂]` for any two vertices that stay distinct at `θ₀`: if `h_θ` is
generic on `[θ₁, θ₀) ∪ (θ₀, θ₂]` and `h_{θ₀}(x) ≠ h_{θ₀}(y)`, then `x` and `y` keep the same
relative height order at `θ₁` and `θ₂`. -/
theorem same_lt_of_ne_at_crit {K : Geometry.SimplicialComplex ℝ Plane} {θ₁ θ₀ θ₂ : ℝ}
    (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    (hgen₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsGenericAngle K θ)
    {x y : K.vertices} (hne₀ : heightFn (unitVec θ₀) x.1 ≠ heightFn (unitVec θ₀) y.1) :
    heightFn (unitVec θ₁) x.1 < heightFn (unitVec θ₁) y.1 ↔
      heightFn (unitVec θ₂) x.1 < heightFn (unitVec θ₂) y.1 := by
  have hxy : x ≠ y := fun h => hne₀ (by rw [h])
  have hno_zero : ∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) x.1 ≠ heightFn (unitVec θ) y.1 := by
    intro θ hθ
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · exact isGenericAngle_iff.mp (hgen₁ θ ⟨hθ.1, hlt⟩) x y hxy
    · exact hne₀
    · exact isGenericAngle_iff.mp (hgen₂ θ ⟨hgt, hθ.2⟩) x y hxy
  have haux : ∀ a b : K.vertices,
      (∀ θ ∈ Set.Icc θ₁ θ₂, heightFn (unitVec θ) a.1 ≠ heightFn (unitVec θ) b.1) →
      heightFn (unitVec θ₁) a.1 < heightFn (unitVec θ₁) b.1 →
      heightFn (unitVec θ₂) a.1 < heightFn (unitVec θ₂) b.1 := by
    intro a b hnz hab
    by_contra hge; push Not at hge
    let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) b.1 - heightFn (unitVec θ) a.1
    have hf_cont : ContinuousOn f (Set.Icc θ₁ θ₂) :=
      ((continuous_heightFn_unitVec b.1).sub (continuous_heightFn_unitVec a.1)).continuousOn
    obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc' (le_of_lt (h10.trans h02)) hf_cont
      ⟨show f θ₂ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₁ by simp only [f]; linarith⟩
    exact hnz θ hθ (by simp only [f] at hf0; linarith)
  constructor
  · exact haux x y hno_zero
  · intro hlt₂
    rcases lt_or_gt_of_ne (hno_zero θ₁ ⟨le_rfl, le_of_lt (h10.trans h02)⟩) with hlt₁ | hgt₁
    · exact hlt₁
    · linarith [haux y x (fun θ hθ h => hno_zero θ hθ h.symm) hgt₁]

/-- Weak height preservation approaching `θ₀` from `θ₁`: if `h_θ` is generic on `[θ₁, θ₀)`, then
`h_{θ₁}(x) < h_{θ₁}(y) → h_{θ₀}(x) ≤ h_{θ₀}(y)`. -/
theorem height_le_at_crit_of_lt_left {K : Geometry.SimplicialComplex ℝ Plane} {θ₁ θ₀ : ℝ}
    (h10 : θ₁ < θ₀) (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ) {x y : K.vertices}
    (hlt : heightFn (unitVec θ₁) x.1 < heightFn (unitVec θ₁) y.1) :
    heightFn (unitVec θ₀) x.1 ≤ heightFn (unitVec θ₀) y.1 := by
  have hxy : x ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  by_contra hgt; push Not at hgt
  let f : ℝ → ℝ := fun θ => heightFn (unitVec θ) y.1 - heightFn (unitVec θ) x.1
  have hf_cont : ContinuousOn f (Set.Icc θ₁ θ₀) :=
    ((continuous_heightFn_unitVec y.1).sub (continuous_heightFn_unitVec x.1)).continuousOn
  obtain ⟨θ, hθ, hf0⟩ := intermediate_value_Icc' (le_of_lt h10) hf_cont
    ⟨show f θ₀ ≤ 0 by simp only [f]; linarith, show 0 ≤ f θ₁ by simp only [f]; linarith⟩
  have hθlt : θ < θ₀ := lt_of_le_of_ne hθ.2 fun hEq => by subst hEq; simp only [f] at hf0; linarith
  exact isGenericAngle_iff.mp (hgen₁ θ ⟨hθ.1, hθlt⟩) x y hxy (by simp only [f] at hf0; linarith)

/-! ## Adjacent-Swap Extraction at Non-Generic Critical Angles -/

/-- Under `InGeneralPosition`, across a non-generic angle `θ₀` separating two generic intervals
`[θ₁, θ₀)` and `(θ₀, θ₂]` (`θ₂ - θ₁ < π/2`), `genericOrder K hfin θ₁` and `genericOrder K hfin θ₂`
differ by a single `AdjacentSwap` at the unique tying pair `(u, v)`. -/
theorem adjacentSwap_of_critical {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    (hgp : InGeneralPosition K) {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    (hgen₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsGenericAngle K θ)
    (hng : ¬IsGenericAngle K θ₀) :
    ∃ (k : ℕ) (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k),
      heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1 ∧
      0 < heightFn (perpVec θ₀) (h.u.1 - h.v.1) ∧
      ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
        ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1} := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 : IsGenericAngle K θ₁ := hgen₁ θ₁ ⟨le_rfl, h10⟩
  have h2 : IsGenericAngle K θ₂ := hgen₂ θ₂ ⟨h02, le_rfl⟩
  rw [isGenericAngle_iff] at hng; push Not at hng
  obtain ⟨u₀, v₀, huv₀, heq₀⟩ := hng
  -- Order `(u, v)` so that `h_{θ₁}(u) < h_{θ₁}(v)`.
  have hex_uv : ∃ u v : K.vertices, u ≠ v ∧
      heightFn (unitVec θ₀) u.1 = heightFn (unitVec θ₀) v.1 ∧
      heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) v.1 := by
    rcases lt_or_gt_of_ne (isGenericAngle_iff.mp h1 u₀ v₀ huv₀) with hlt | hgt
    · exact ⟨u₀, v₀, huv₀, heq₀, hlt⟩
    · exact ⟨v₀, u₀, huv₀.symm, heq₀.symm, hgt⟩
  obtain ⟨u, v, huv, heq_uv, hlt1_uv⟩ := hex_uv
  have huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {u.1, v.1} := fun x y hxy hxy_eq =>
    hgp.eq_pair_of_height_eq x.2 y.2 u.2 v.2
      (fun h => hxy (Subtype.ext h)) (fun h => huv (Subtype.ext h)) hxy_eq heq_uv
  -- Compute sign of `heightFn (perpVec θ₀) (u - v)` from `h_{θ₁}(u) < h_{θ₁}(v)`.
  have hp_pos : 0 < heightFn (perpVec θ₀) (u.1 - v.1) := by
    have ha := heightFn_unitVec_add θ₀ (θ₁ - θ₀) (u.1 - v.1)
    simp only [add_sub_cancel, heightFn_sub, heq_uv, sub_self, mul_zero, zero_add] at ha
    have hsin_neg : Real.sin (θ₁ - θ₀) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ₀ - θ₁)
        (by linarith [Real.pi_pos])
      rw [show θ₁ - θ₀ = -(θ₀ - θ₁) by ring, Real.sin_neg]; linarith
    rw [heightFn_sub]; nlinarith
  have hlt2_vu : heightFn (unitVec θ₂) v.1 < heightFn (unitVec θ₂) u.1 := by
    have ha := heightFn_unitVec_add θ₀ (θ₂ - θ₀) (u.1 - v.1)
    simp only [add_sub_cancel, heightFn_sub, heq_uv, sub_self, mul_zero, zero_add] at ha
    have hsin_pos : 0 < Real.sin (θ₂ - θ₀) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hp_pos' := hp_pos; rw [heightFn_sub] at hp_pos'
    nlinarith
  let ord₁ := genericOrder K hfin θ₁
  let ord₂ := genericOrder K hfin θ₂
  have hs₁ := genericOrder_sorted K hfin θ₁
  have hs₂ := genericOrder_sorted K hfin θ₂
  obtain ⟨k, hk_lt, hku⟩ := List.mem_iff_getElem.mp (hs₁.complete u)
  obtain ⟨l, hl_lt, hlv⟩ := List.mem_iff_getElem.mp (hs₁.complete v)
  have hkl : k < l := (genericOrder_strictMono_iff hfin h1 ⟨k, hk_lt⟩ ⟨l, hl_lt⟩).mpr
    (by change heightFn (unitVec θ₁) (ord₁[k]'hk_lt).1 < heightFn (unitVec θ₁) (ord₁[l]'hl_lt).1
        rw [hku, hlv]; exact hlt1_uv)
  have hl_eq : l = k + 1 := by
    by_contra hne
    have hmid : k + 1 < l := by omega
    have hk1_mid : k + 1 < (genericOrder K hfin θ₁).length := by omega
    let w := (genericOrder K hfin θ₁)[k + 1]'hk1_mid
    have hlt_uw : heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) w.1 := by
      rw [← hku]; exact (genericOrder_strictMono_iff hfin h1 ⟨k, hk_lt⟩ ⟨k + 1, hk1_mid⟩).mp
        (by dsimp; omega)
    have hlt_wv : heightFn (unitVec θ₁) w.1 < heightFn (unitVec θ₁) v.1 := by
      rw [← hlv]; exact (genericOrder_strictMono_iff hfin h1 ⟨k + 1, hk1_mid⟩ ⟨l, hl_lt⟩).mp
        (by dsimp; omega)
    have hle1 := height_le_at_crit_of_lt_left h10 hgen₁ hlt_uw
    have hle2 := height_le_at_crit_of_lt_left h10 hgen₁ hlt_wv
    have hwu_eq : heightFn (unitVec θ₀) w.1 = heightFn (unitVec θ₀) u.1 := by linarith
    have hwu_ne : w ≠ u := fun h => by rw [h] at hlt_uw; exact lt_irrefl _ hlt_uw
    have hwv_ne : w ≠ v := fun h => by rw [h] at hlt_wv; exact lt_irrefl _ hlt_wv
    have hpair := huniq w u hwu_ne hwu_eq
    have hw_in : w.1 ∈ ({u.1, v.1} : Finset Plane) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with h1' | h2'
    · exact hwu_ne (Subtype.ext h1')
    · exact hwv_ne (Subtype.ext h2')
  have hk1_lt : k + 1 < ord₁.length := by dsimp only [ord₁]; omega
  have hk1_v : ord₁[k + 1]'hk1_lt = v := by
    have hget : ord₁[k + 1]'hk1_lt = ord₁[l]'hl_lt := by
      congr 1; exact hl_eq.symm
    exact hget.trans hlv
  -- Build the exact swapped list `ord'` and show `ord' = ord₂`.
  let ord' : List K.vertices := (List.finRange ord₁.length).map fun i =>
    if i.1 = k then v else if i.1 = k + 1 then u else ord₁[i]
  have hord'_len : ord'.length = ord₁.length := by simp [ord']
  have hord'_get : ∀ (i : ℕ) (hi : i < ord₁.length),
      ord'[i]'(by rw [hord'_len]; exact hi) =
        if i = k then v else if i = k + 1 then u else ord₁[i]'hi := fun i hi => by
    simp [ord']
  have hord'_nodup : ord'.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < ord₁.length := by rw [← hord'_len]; exact i.2
    have hj : j.1 < ord₁.length := by rw [← hord'_len]; exact j.2
    have hEq : (if i.1 = k then v else if i.1 = k + 1 then u else ord₁[i.1]'hi) =
        (if j.1 = k then v else if j.1 = k + 1 then u else ord₁[j.1]'hj) := by
      have h1' := hord'_get i.1 hi; have h2' := hord'_get j.1 hj
      exact h1'.symm.trans (hij.trans h2')
    have hidx : ∀ (m : ℕ) (hm : m < ord₁.length), m ≠ k → m ≠ k + 1 →
        ord₁[m]'hm ≠ u ∧ ord₁[m]'hm ≠ v := fun m hm hmk hmk1 =>
      ⟨fun h => hmk (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hs₁.nodup)
        (show ord₁[(⟨m, hm⟩ : Fin ord₁.length)] = ord₁[(⟨k, hk_lt⟩ : Fin ord₁.length)]
          from h.trans hku.symm))),
       fun h => hmk1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hs₁.nodup)
        (show ord₁[(⟨m, hm⟩ : Fin ord₁.length)] = ord₁[(⟨k + 1, hk1_lt⟩ : Fin ord₁.length)]
          from h.trans hk1_v.symm)))⟩
    apply Fin.ext
    by_cases hi1 : i.1 = k
    · by_cases hj1 : j.1 = k
      · omega
      · by_cases hj2 : j.1 = k + 1
        · simp only [hi1, hj2, Nat.add_eq_left, one_ne_zero, ↓reduceIte] at hEq
          exact absurd hEq.symm huv
        · simp only [hi1, hj1, hj2, ↓reduceIte] at hEq
          exact absurd hEq.symm (hidx j.1 hj hj1 hj2).2
    · by_cases hi2 : i.1 = k + 1
      · by_cases hj1 : j.1 = k
        · simp only [hi2, hj1, Nat.add_eq_left, one_ne_zero, ↓reduceIte] at hEq
          exact absurd hEq huv
        · by_cases hj2 : j.1 = k + 1
          · omega
          · simp only [hi2, hj1, hj2, Nat.add_eq_left, one_ne_zero, ↓reduceIte] at hEq
            exact absurd hEq.symm (hidx j.1 hj hj1 hj2).1
      · by_cases hj1 : j.1 = k
        · simp only [hi1, hi2, hj1, ↓reduceIte] at hEq
          exact absurd hEq (hidx i.1 hi hi1 hi2).2
        · by_cases hj2 : j.1 = k + 1
          · simp only [hi1, hi2, hj2, Nat.add_eq_left, one_ne_zero, ↓reduceIte] at hEq
            exact absurd hEq (hidx i.1 hi hi1 hi2).1
          · simp only [hi1, hi2, hj1, hj2, ↓reduceIte] at hEq
            have hfin' : (⟨i.1, hi⟩ : Fin ord₁.length) = ⟨j.1, hj⟩ :=
              (List.nodup_iff_injective_getElem.mp hs₁.nodup) hEq
            exact congrArg (Fin.val : Fin ord₁.length → ℕ) hfin'
  have hord'_complete : ∀ x : K.vertices, x ∈ ord' := by
    intro x
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hs₁.complete x)
    by_cases hjk : j = k
    · refine List.mem_iff_getElem.mpr ⟨k + 1, by rw [hord'_len]; exact hk1_lt, ?_⟩
      rw [hord'_get (k + 1) hk1_lt]; simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte]
      rw [← hku]; subst hjk; exact hjeq
    · by_cases hjk1 : j = k + 1
      · refine List.mem_iff_getElem.mpr ⟨k, by rw [hord'_len]; exact hk_lt, ?_⟩
        rw [hord'_get k hk_lt]; simp only [↓reduceIte]
        rw [← hk1_v]; subst hjk1; exact hjeq
      · refine List.mem_iff_getElem.mpr ⟨j, by rw [hord'_len]; exact hj, ?_⟩
        rw [hord'_get j hj]; simp only [hjk, hjk1, ↓reduceIte]; exact hjeq
  have hord'_sorted : SortedVertexOrder (fun x : K.vertices => heightFn (unitVec θ₂) x.1) ord' := by
    refine ⟨hord'_nodup, hord'_complete, List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
    have hi₁ : i < ord₁.length := by rw [← hord'_len]; exact hi
    have hj₁ : j < ord₁.length := by rw [← hord'_len]; exact hj
    rw [hord'_get i hi₁, hord'_get j hj₁]
    have hsame_other : ∀ x y : K.vertices, ({x.1, y.1} : Finset Plane) ≠ {u.1, v.1} →
        heightFn (unitVec θ₁) x.1 < heightFn (unitVec θ₁) y.1 →
        heightFn (unitVec θ₂) x.1 ≤ heightFn (unitVec θ₂) y.1 := by
      intro x y hnp hlt₁
      have hne : x ≠ y := fun h => by rw [h] at hlt₁; exact lt_irrefl _ hlt₁
      have hne₀ : heightFn (unitVec θ₀) x.1 ≠ heightFn (unitVec θ₀) y.1 :=
        fun heq => hnp (huniq x y hne heq)
      exact le_of_lt ((same_lt_of_ne_at_crit h10 h02 hgen₁ hgen₂ hne₀).mp hlt₁)
    have hnot_pair : ∀ (a b : K.vertices), a ≠ u → a ≠ v →
        ({a.1, b.1} : Finset Plane) ≠ {u.1, v.1} := fun a b hau hav hEq => by
      have ha_in : a.1 ∈ ({u.1, v.1} : Finset Plane) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with h1' | h2'
      · exact hau (Subtype.ext h1')
      · exact hav (Subtype.ext h2')
    have hnot_pair_r : ∀ (a b : K.vertices), b ≠ u → b ≠ v →
        ({a.1, b.1} : Finset Plane) ≠ {u.1, v.1} := fun a b hbu hbv hEq => by
      have hb_in : b.1 ∈ ({u.1, v.1} : Finset Plane) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h1' | h2'
      · exact hbu (Subtype.ext h1')
      · exact hbv (Subtype.ext h2')
    have hne_uv : ∀ (m : ℕ) (hm : m < ord₁.length), m ≠ k → m ≠ k + 1 →
        ord₁[m]'hm ≠ u ∧ ord₁[m]'hm ≠ v := fun m hm hmk hmk1 =>
      ⟨fun h => hmk (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hs₁.nodup)
        (show ord₁[(⟨m, hm⟩ : Fin ord₁.length)] = ord₁[(⟨k, hk_lt⟩ : Fin ord₁.length)]
          from h.trans hku.symm))),
       fun h => hmk1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hs₁.nodup)
        (show ord₁[(⟨m, hm⟩ : Fin ord₁.length)] = ord₁[(⟨k + 1, hk1_lt⟩ : Fin ord₁.length)]
          from h.trans hk1_v.symm)))⟩
    split_ifs with hik hjk hjk1 hik1 hjk' hjk1'
    · omega
    · exact le_of_lt hlt2_vu
    · have hne := hne_uv j hj₁ hjk hjk1
      refine hsame_other _ _ (hnot_pair_r _ _ hne.1 hne.2) ?_
      rw [← hk1_v]; exact (genericOrder_strictMono_iff hfin h1 ⟨k + 1, hk1_lt⟩ ⟨j, hj₁⟩).mp
        (by dsimp; omega)
    · omega
    · omega
    · have hne := hne_uv j hj₁ hjk' hjk1'
      refine hsame_other _ _ (hnot_pair_r _ _ hne.1 hne.2) ?_
      rw [← hku]; exact (genericOrder_strictMono_iff hfin h1 ⟨k, hk_lt⟩ ⟨j, hj₁⟩).mp
        (by dsimp; omega)
    · have hne := hne_uv i hi₁ hik hik1
      refine hsame_other _ _ (hnot_pair _ _ hne.1 hne.2) ?_
      rw [← hk1_v]; exact (genericOrder_strictMono_iff hfin h1 ⟨i, hi₁⟩ ⟨k + 1, hk1_lt⟩).mp
        (by dsimp; omega)
    · have hne := hne_uv i hi₁ hik hik1
      refine hsame_other _ _ (hnot_pair _ _ hne.1 hne.2) ?_
      rw [← hku]; exact (genericOrder_strictMono_iff hfin h1 ⟨i, hi₁⟩ ⟨k, hk_lt⟩).mp
        (by dsimp; omega)
    · have hne := hne_uv i hi₁ hik hik1
      refine hsame_other _ _ (hnot_pair _ _ hne.1 hne.2) ?_
      exact (genericOrder_strictMono_iff hfin h1 ⟨i, hi₁⟩ ⟨j, hj₁⟩).mp (by dsimp; omega)
  have hinj₂ : Function.Injective (fun x : K.vertices => heightFn (unitVec θ₂) x.1) :=
    fun x y heq => by by_contra hne; exact isGenericAngle_iff.mp h2 x y hne heq
  have hord₂_eq : ord' = ord₂ := sortedVertexOrder_eq_of_injective hinj₂ hord'_sorted hs₂
  have hord'_eq_get : ∀ (j : ℕ) (hj₁ : j < ord'.length) (hj₂ : j < ord₂.length),
      ord'[j]'hj₁ = ord₂[j]'hj₂ := fun j hj₁ hj₂ => by simp only [hord₂_eq]
  let hadj : AdjacentSwap ord₁ ord₂ k :=
    { nodup₁ := hs₁.nodup
      nodup₂ := hs₂.nodup
      len_eq := by rw [← hord₂_eq, hord'_len]
      hk := hk1_lt
      swap_k := by
        have h1' := hord'_get k hk_lt
        simp only [↓reduceIte] at h1'
        exact (hord'_eq_get k _ _).symm.trans (h1'.trans hk1_v.symm)
      swap_k1 := by
        have h1' := hord'_get (k + 1) hk1_lt
        simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte] at h1'
        exact (hord'_eq_get (k + 1) _ _).symm.trans (h1'.trans hku.symm)
      eq_other := fun j hj hjk hjk1 => by
        have h1' := hord'_get j hj
        simp only [hjk, hjk1, ↓reduceIte] at h1'
        exact (hord'_eq_get j _ _).symm.trans h1' }
  have hu_eq : hadj.u = u := hadj.u_eq.trans hku
  have hv_eq : hadj.v = v := hadj.v_eq.trans hk1_v
  refine ⟨k, hadj, ?_, ?_, ?_⟩
  · rw [hu_eq, hv_eq]; exact heq_uv
  · rw [hu_eq, hv_eq]; exact hp_pos
  · rw [hu_eq, hv_eq]; exact huniq

/-! ## Reusable Invariance Lemmas for Unchanged Steps -/

/-- For any pair dying at index `m < k` across an `AdjacentSwap`, both `IsRightState` and
`pairAngle` are unchanged between `θ₁` and `θ₂`. -/
theorem state_angle_unchanged_lt_k {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi)
    (hreg₁ : IsRegularAngle K center θ₁) (hreg₂ : IsRegularAngle K center θ₂)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    {m : Fin (genericOrder K hfin θ₁).length} (hmk : m.1 < k)
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m) :
    (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
    pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let ord₁ := genericOrder K hfin θ₁
  let ord₂ := genericOrder K hfin θ₂
  have hm2_lt : m.1 < ord₂.length := by rw [← h.len_eq]; exact m.2
  let m₂ : Fin ord₂.length := ⟨m.1, hm2_lt⟩
  have hm_eq : ord₂[m₂] = ord₁[m] := h.eq_other m.1 m.2 (by omega) (by omega)
  have hp₁ : p ∈ dgm0AllVertexPairs (oneSkeleton K) ord₁ :=
    (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord₁ p).mpr ⟨m, hp⟩
  have hp₂ : p ∈ dgm0AllVertexPairs (oneSkeleton K) ord₂ :=
    (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord₂ p).mpr
      ⟨m₂, (elderStepPairs_eq_of_lt (oneSkeleton K) h hmk p).mpr hp⟩
  have hdeath₁ := starShaped_death_le_center hfin hcenter hstar hreg₁ hp₁
  have hdeath₂ := starShaped_death_le_center hfin hcenter hstar hreg₂ hp₂
  obtain ⟨c_b, hcb, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord₁ m p).mp hp
  have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
  have hpd : ord₁[m] = p.2 := (congrArg Prod.snd hpeq).symm
  obtain ⟨c_old, hcold, hmin⟩ := exists_min_compBirthIdx (oneSkeleton K) ord₁ m.1 ⟨c_b, hcb⟩
  let e := prefixIsoLe (oneSkeleton K) h (le_of_lt hmk)
  let φ := SimpleGraph.ConnectedComponent.map e.toHom
  let ψ := SimpleGraph.ConnectedComponent.map e.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h (le_of_lt hmk)
  have hψφ : ∀ c, ψ (φ c) = c := map_prefixIsoLe_symm_apply (oneSkeleton K) h (le_of_lt hmk)
  have hadj_iff : ∀ c, φ c ∈ adjPrevComps (oneSkeleton K) ord₂ m₂ ↔
      c ∈ adjPrevComps (oneSkeleton K) ord₁ m := by
    intro c; rw [mem_adjPrevComps_iff, mem_adjPrevComps_iff, hm_eq]
    constructor
    · rintro ⟨x, hx, hadj⟩
      exact ⟨e.symm x, by rw [← hψφ c, ← hx]; rfl,
        by rw [prefixIsoLe_symm_apply_val]; exact hadj⟩
    · rintro ⟨x, hx, hadj⟩
      exact ⟨e x, by rw [← hx]; rfl, by rw [prefixIsoLe_apply_val]; exact hadj⟩
  have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) ord₂ m₂,
      compBirthIdx (φ c_old) ≤ compBirthIdx c' := by
    intro c' hc'
    have h1 : φ (ψ c') ∈ adjPrevComps (oneSkeleton K) ord₂ m₂ := by rw [hφψ]; exact hc'
    rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
    exact hmin (ψ c') ((hadj_iff _).mp h1)
  have hunwrap_eq : ∀ x : {v : K.vertices // v ∈ prefixVerts ord₁ m.1},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
    intro x
    obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord₁ m.1 x.1).mp x.2
    have hlt₁ : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center := by
      have h1 : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) p.2.1 := by
        rw [← hjeq, ← hpd]; exact (genericOrder_strictMono_iff hfin hreg₁.isGeneric j m).mp hjm
      rcases hdeath₁.1 with hlt | heq
      · exact h1.trans hlt
      · rwa [heq] at h1
    have hlt₂ : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) center := by
      have hx₂ : x.1 ∈ prefixVerts ord₂ m.1 := (prefixVerts_eq_of_le h (le_of_lt hmk)) ▸ x.2
      obtain ⟨j₂, hj₂m, hj₂eq⟩ := (mem_prefixVerts_iff ord₂ m.1 x.1).mp hx₂
      have h2 : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) p.2.1 := by
        rw [← hj₂eq, ← hpd, ← hm_eq]
        exact (genericOrder_strictMono_iff hfin hreg₂.isGeneric j₂ m₂).mp hj₂m
      rcases hdeath₂.1 with hlt | heq
      · exact h2.trans hlt
      · rwa [heq] at h2
    exact unwrappedAngle_eq_of_endpoints h12 hgap hlt₁ hlt₂
  have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
    rw [isRightState_iff_of_witness hfin hcb hcold hmin hpb hpd,
      isRightState_iff_of_witness hfin ((hadj_iff c_b).mpr hcb) ((hadj_iff c_old).mpr hcold)
        hmin₂ (by rw [compBirthVert_prefixIsoLe]; exact hpb) (hm_eq.trans hpd),
      prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
    constructor
    · intro hlt u₁ u₂ hu₁ hu₂
      have h1 : (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk (e.symm u₁) = c_b := by
        have := congrArg ψ hu₁; rwa [hψφ] at this
      have h2 :
          (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk (e.symm u₂) = c_old := by
        have := congrArg ψ hu₂; rwa [hψφ] at this
      have hlt₁ := hlt (e.symm u₁) (e.symm u₂) h1 h2
      rw [← unwrappedAngle_lt_iff center θ₁, hunwrap_eq (e.symm u₁), hunwrap_eq (e.symm u₂),
        unwrappedAngle_lt_iff center θ₂, prefixIsoLe_symm_apply_val, prefixIsoLe_symm_apply_val]
        at hlt₁
      exact hlt₁
    · intro hlt u₁ u₂ hu₁ hu₂
      have hlt₂ := hlt (e u₁) (e u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rw [prefixIsoLe_apply_val, prefixIsoLe_apply_val, ← unwrappedAngle_lt_iff center θ₂,
        ← hunwrap_eq u₁, ← hunwrap_eq u₂, unwrappedAngle_lt_iff center θ₁] at hlt₂
      exact hlt₂
  refine ⟨hstate_iff, ?_⟩
  by_cases hne : p.2.1 ≠ center
  · rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne]
    exact unwrappedAngle_eq_of_endpoints h12 hgap
      (hdeath₁.1.resolve_right hne) (hdeath₂.1.resolve_right hne)
  · push Not at hne
    have hset : compVertFinset hfin (φ c_b) = compVertFinset hfin c_b := by
      ext v
      rw [mem_compVertFinset_iff, mem_compVertFinset_iff]
      constructor
      · rintro ⟨hv, hmk'⟩
        have hv₁ : v ∈ prefixVerts ord₁ m.1 := (prefixVerts_eq_of_le h (le_of_lt hmk)).symm ▸ hv
        refine ⟨hv₁, ?_⟩
        have hEq : e.symm ⟨v, hv⟩ = ⟨v, hv₁⟩ := Subtype.ext (prefixIsoLe_symm_apply_val _ _ _ _)
        have := congrArg ψ hmk'
        rw [hψφ] at this
        have hmk₁ : (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk ⟨v, hv₁⟩ = c_b := by
          rw [← hEq]; exact this
        exact hmk₁
      · rintro ⟨hv, hmk'⟩
        have hv₂ : v ∈ prefixVerts ord₂ m.1 := (prefixVerts_eq_of_le h (le_of_lt hmk)) ▸ hv
        have hEq : e ⟨v, hv⟩ = ⟨v, hv₂⟩ := Subtype.ext (prefixIsoLe_apply_val _ _ _ _)
        exact ⟨hv₂, by rw [← hEq, ← hmk']; rfl⟩
    have himg : (compVertFinset hfin c_b).image
          (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
        (compVertFinset hfin (φ c_b)).image
          (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
      rw [hset]
      refine Finset.image_congr fun v hv => ?_
      obtain ⟨hv_pref, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
      exact hunwrap_eq ⟨v, hv_pref⟩
    rw [pairAngle_eq_type2 hfin center θ₁ hne hpb hpd,
      pairAngle_eq_type2 hfin center θ₂ hne
        (by rw [compBirthVert_prefixIsoLe (oneSkeleton K) h (le_of_lt hmk)]; exact hpb)
        (hm_eq.trans hpd)]
    by_cases hr : IsRightState K hfin center θ₁ p
    · have hr₂ := hstate_iff.mp hr
      simp only [hr, hr₂, ↓reduceIte, himg]; rfl
    · have hr₂ := mt hstate_iff.mpr hr
      simp only [hr, hr₂, ↓reduceIte, himg]; rfl

/-- For any pair dying at index `m ≥ k + 2` across an `AdjacentSwap` with `S_u.Nonempty ∨
S_v.Nonempty`, both `IsRightState` and `pairAngle` are unchanged between `θ₁` and `θ₂`. -/
theorem state_angle_unchanged_ge_of_not_AB {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi)
    (hreg₁ : IsRegularAngle K center θ₁) (hreg₂ : IsRegularAngle K center θ₂)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (hne_uv : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨k, by have := h.hk; omega⟩).Nonempty ∨
      (adjV (oneSkeleton K) h).Nonempty)
    {m : Fin (genericOrder K hfin θ₁).length} (hm : k + 2 ≤ m.1)
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m) :
    (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
    pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  let ord₁ := genericOrder K hfin θ₁
  let ord₂ := genericOrder K hfin θ₂
  have hm2_lt : m.1 < ord₂.length := by rw [← h.len_eq]; exact m.2
  let m₂ : Fin ord₂.length := ⟨m.1, hm2_lt⟩
  have hm_eq : ord₂[m₂] = ord₁[m] := h.eq_other m.1 m.2 (by omega) (by omega)
  have hp₁ : p ∈ dgm0AllVertexPairs (oneSkeleton K) ord₁ :=
    (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord₁ p).mpr ⟨m, hp⟩
  have hp₂ : p ∈ dgm0AllVertexPairs (oneSkeleton K) ord₂ :=
    (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord₂ p).mpr
      ⟨m₂, (elderStepPairs_ge_eq_of_not_both_empty (oneSkeleton K) h hne_uv hm m.2 p).mpr hp⟩
  have hdeath₁ := starShaped_death_le_center hfin hcenter hstar hreg₁ hp₁
  have hdeath₂ := starShaped_death_le_center hfin hcenter hstar hreg₂ hp₂
  obtain ⟨c_b, hcb, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord₁ m p).mp hp
  have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
  have hpd : ord₁[m] = p.2 := (congrArg Prod.snd hpeq).symm
  obtain ⟨c_old, hcold, hmin⟩ := exists_min_compBirthIdx (oneSkeleton K) ord₁ m.1 ⟨c_b, hcb⟩
  let e := prefixIsoGe (oneSkeleton K) h hm
  let φ := SimpleGraph.ConnectedComponent.map e.toHom
  let ψ := SimpleGraph.ConnectedComponent.map e.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoGe_apply_symm (oneSkeleton K) h hm
  have hψφ : ∀ c, ψ (φ c) = c := map_prefixIsoGe_symm_apply (oneSkeleton K) h hm
  obtain ⟨hbv_eq, hord_iff⟩ := prefixIsoGe_birth_order_of_not_both_empty (oneSkeleton K) h hne_uv hm
  have hadj_iff := adjPrevComps_prefixIsoGe_iff (oneSkeleton K) h hm m.2
  have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) ord₂ m₂,
      compBirthIdx (φ c_old) ≤ compBirthIdx c' := by
    intro c' hc'
    have h1 : φ (ψ c') ∈ adjPrevComps (oneSkeleton K) ord₂ m₂ := by rw [hφψ]; exact hc'
    have hle := hmin (ψ c') ((hadj_iff (ψ c')).mp h1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← hφψ c', compBirthIdx_injective heq]
    · rw [← hφψ c']; exact le_of_lt ((hord_iff c_old (ψ c')).mpr hlt)
  have hunwrap_eq : ∀ x : {v : K.vertices // v ∈ prefixVerts ord₁ m.1},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
    intro x
    obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord₁ m.1 x.1).mp x.2
    have hlt₁ : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center := by
      have h1 : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) p.2.1 := by
        rw [← hjeq, ← hpd]; exact (genericOrder_strictMono_iff hfin hreg₁.isGeneric j m).mp hjm
      rcases hdeath₁.1 with hlt | heq
      · exact h1.trans hlt
      · rwa [heq] at h1
    have hlt₂ : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) center := by
      have hx₂ : x.1 ∈ prefixVerts ord₂ m.1 := (prefixVerts_eq_of_ge h hm) ▸ x.2
      obtain ⟨j₂, hj₂m, hj₂eq⟩ := (mem_prefixVerts_iff ord₂ m.1 x.1).mp hx₂
      have h2 : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) p.2.1 := by
        rw [← hj₂eq, ← hpd, ← hm_eq]
        exact (genericOrder_strictMono_iff hfin hreg₂.isGeneric j₂ m₂).mp hj₂m
      rcases hdeath₂.1 with hlt | heq
      · exact h2.trans hlt
      · rwa [heq] at h2
    exact unwrappedAngle_eq_of_endpoints h12 hgap hlt₁ hlt₂
  have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
    rw [isRightState_iff_of_witness hfin hcb hcold hmin hpb hpd,
      isRightState_iff_of_witness hfin ((hadj_iff c_b).mpr hcb) ((hadj_iff c_old).mpr hcold)
        hmin₂ (by rw [hbv_eq]; exact hpb) (hm_eq.trans hpd),
      prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
    constructor
    · intro hlt u₁ u₂ hu₁ hu₂
      have h1 : (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk (e.symm u₁) = c_b := by
        have := congrArg ψ hu₁; rwa [hψφ] at this
      have h2 :
          (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk (e.symm u₂) = c_old := by
        have := congrArg ψ hu₂; rwa [hψφ] at this
      have hlt₁ := hlt (e.symm u₁) (e.symm u₂) h1 h2
      rw [← unwrappedAngle_lt_iff center θ₁, hunwrap_eq (e.symm u₁), hunwrap_eq (e.symm u₂),
        unwrappedAngle_lt_iff center θ₂, prefixIsoGe_symm_apply_val, prefixIsoGe_symm_apply_val]
        at hlt₁
      exact hlt₁
    · intro hlt u₁ u₂ hu₁ hu₂
      have hlt₂ := hlt (e u₁) (e u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rw [prefixIsoGe_apply_val, prefixIsoGe_apply_val, ← unwrappedAngle_lt_iff center θ₂,
        ← hunwrap_eq u₁, ← hunwrap_eq u₂, unwrappedAngle_lt_iff center θ₁] at hlt₂
      exact hlt₂
  refine ⟨hstate_iff, ?_⟩
  by_cases hne : p.2.1 ≠ center
  · rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne]
    exact unwrappedAngle_eq_of_endpoints h12 hgap
      (hdeath₁.1.resolve_right hne) (hdeath₂.1.resolve_right hne)
  · push Not at hne
    have hset : compVertFinset hfin (φ c_b) = compVertFinset hfin c_b := by
      ext v
      rw [mem_compVertFinset_iff, mem_compVertFinset_iff]
      constructor
      · rintro ⟨hv, hmk'⟩
        have hv₁ : v ∈ prefixVerts ord₁ m.1 := (prefixVerts_eq_of_ge h hm).symm ▸ hv
        refine ⟨hv₁, ?_⟩
        have hEq : e.symm ⟨v, hv⟩ = ⟨v, hv₁⟩ := Subtype.ext (prefixIsoGe_symm_apply_val _ _ _ _)
        have := congrArg ψ hmk'
        rw [hψφ] at this
        have hmk₁ : (prefixGraph (oneSkeleton K) ord₁ m.1).connectedComponentMk ⟨v, hv₁⟩ = c_b := by
          rw [← hEq]; exact this
        exact hmk₁
      · rintro ⟨hv, hmk'⟩
        have hv₂ : v ∈ prefixVerts ord₂ m.1 := (prefixVerts_eq_of_ge h hm) ▸ hv
        have hEq : e ⟨v, hv⟩ = ⟨v, hv₂⟩ := Subtype.ext (prefixIsoGe_apply_val _ _ _ _)
        exact ⟨hv₂, by rw [← hEq, ← hmk']; rfl⟩
    have himg : (compVertFinset hfin c_b).image
          (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
        (compVertFinset hfin (φ c_b)).image
          (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
      rw [hset]
      refine Finset.image_congr fun v hv => ?_
      obtain ⟨hv_pref, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
      exact hunwrap_eq ⟨v, hv_pref⟩
    rw [pairAngle_eq_type2 hfin center θ₁ hne hpb hpd,
      pairAngle_eq_type2 hfin center θ₂ hne (by rw [hbv_eq]; exact hpb) (hm_eq.trans hpd)]
    by_cases hr : IsRightState K hfin center θ₁ p
    · have hr₂ := hstate_iff.mp hr
      simp only [hr, hr₂, ↓reduceIte, himg]; rfl
    · have hr₂ := mt hstate_iff.mpr hr
      simp only [hr, hr₂, ↓reduceIte, himg]; rfl

/-- Universal local-minimum witness for any Case D' birth `(h.v, h.u)`. -/
theorem birth_local_min_of_caseD' {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {θ₁ θ₂ : ℝ} (hgen₁ : IsGenericAngle K θ₁) (hgen₂ : IsGenericAngle K θ₂)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (hSv : adjV (oneSkeleton K) h = ∅) (hadj : (oneSkeleton K).Adj h.u h.v) :
    (∃ w : K.vertices, (oneSkeleton K).Adj w h.v ∧
      heightFn (unitVec θ₁) w.1 < heightFn (unitVec θ₁) h.v.1) ∧
    (∀ w : K.vertices, (oneSkeleton K).Adj w h.v →
      heightFn (unitVec θ₂) h.v.1 < heightFn (unitVec θ₂) w.1) := by
  let ord₁ := genericOrder K hfin θ₁
  let ord₂ := genericOrder K hfin θ₂
  constructor
  · refine ⟨h.u, hadj, ?_⟩
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin hgen₁ ⟨k, by have := h.hk; omega⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  · intro w hw
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₂).complete w)
    have hjk : k < j := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hwv : w = h.v := hjeq.symm.trans (h.swap_k.trans h.v_eq.symm)
        exact (oneSkeleton K).ne_of_adj hw hwv
      · have hw₁ : w ∈ prefixVerts ord₁ k :=
          (prefixVerts_eq_of_le h le_rfl).symm ▸
            ((mem_prefixVerts_iff ord₂ k w).mpr ⟨⟨j, hj⟩, hlt, hjeq⟩)
        have hmem : (prefixGraph (oneSkeleton K) ord₁ k).connectedComponentMk ⟨w, hw₁⟩ ∈
            adjV (oneSkeleton K) h :=
          (mem_adjV_iff (oneSkeleton K) h _).mpr ⟨⟨w, hw₁⟩, rfl, hw⟩
        rw [hSv] at hmem; exact hmem
    have hk_ord2 : k < ord₂.length := by
      dsimp only [ord₂]; have := h.len_eq; have := h.hk; omega
    have hvk : ord₂[k]'hk_ord2 = h.v := h.swap_k.trans h.v_eq.symm
    have hlt :=
      (genericOrder_strictMono_iff hfin hgen₂ ⟨k, hk_ord2⟩ ⟨j, hj⟩).mp (by dsimp; exact hjk)
    change heightFn (unitVec θ₂) (ord₂[k]'hk_ord2).1 < heightFn (unitVec θ₂) (ord₂[j]'hj).1 at hlt
    rwa [hvk, hjeq] at hlt

/-- Helper: every surviving pair `p ∈ D₁` across a swap `(u, v)` at `θ₀`
(with `h_{θ₁}(u) < h_{θ₁}(v)`) other than `(u, v)` remains strictly off-diagonal at `θ₀`. -/
theorem off_diag_at_crit_of_ne_uv {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {θ₁ θ₀ : ℝ} (h10 : θ₁ < θ₀) (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    {u v : K.vertices} (hlt_uv : heightFn (unitVec θ₁) u.1 < heightFn (unitVec θ₁) v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {u.1, v.1})
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁))
    (hne : p ≠ (u, v)) :
    heightFn (unitVec θ₀) p.1.1 < heightFn (unitVec θ₀) p.2.1 := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 : IsGenericAngle K θ₁ := hgen₁ θ₁ ⟨le_rfl, h10⟩
  obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ hp
  have hlt₁ : heightFn (unitVec θ₁) p.1.1 < heightFn (unitVec θ₁) p.2.1 := by
    rw [← hi, ← hj]; exact (genericOrder_strictMono_iff hfin h1 i j).mp hij
  have hle₀ := height_le_at_crit_of_lt_left h10 hgen₁ hlt₁
  refine lt_of_le_of_ne hle₀ fun heq₀ => ?_
  have hpne : p.1 ≠ p.2 := fun h => by rw [h] at hlt₁; exact lt_irrefl _ hlt₁
  have hpair := huniq p.1 p.2 hpne heq₀
  have h1_in : p.1.1 ∈ ({u.1, v.1} : Finset Plane) := by rw [← hpair]; simp
  have h2_in : p.2.1 ∈ ({u.1, v.1} : Finset Plane) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
  rcases h1_in with h1u | h1v <;> rcases h2_in with h2u | h2v
  · exact hpne (Subtype.ext (h1u.trans h2u.symm))
  · exact hne (Prod.ext (Subtype.ext h1u) (Subtype.ext h2v))
  · rw [h1v, h2u] at hlt₁; linarith
  · exact hpne (Subtype.ext (h1v.trans h2v.symm))

/-! ## Non-Interior Transition Cases -/

/-- **Pure center-crossing (`IsGenericAngle K θ₀`)**: `ord₁ = ord₂`, every pair maps to itself,
and both `IsRightState` and `pairAngle` are unchanged. -/
theorem step_const_order {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    (hgen₀ : IsGenericAngle K θ₀) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 : IsRegularAngle K center θ₁ := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 : IsRegularAngle K center θ₂ := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen_all : ∀ θ ∈ Set.Icc θ₁ θ₂, IsGenericAngle K θ := fun θ hθ => by
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · exact (hreg₁ θ ⟨hθ.1, hlt⟩).isGeneric
    · exact hgen₀
    · exact (hreg₂ θ ⟨hgt, hθ.2⟩).isGeneric
  have hord_eq : genericOrder K hfin θ₁ = genericOrder K hfin θ₂ :=
    genericOrder_eq_of_same_lt hfin h1.isGeneric h2.isGeneric
      (same_lt_on_generic_Icc (le_of_lt (h10.trans h02)) hgen_all)
  have hord₀_eq : genericOrder K hfin θ₁ = genericOrder K hfin θ₀ :=
    genericOrder_eq_of_same_lt hfin h1.isGeneric hgen₀
      (same_lt_on_generic_Icc (le_of_lt h10) fun θ hθ =>
        hgen_all θ ⟨hθ.1, hθ.2.trans (le_of_lt h02)⟩)
  have hstate_angle : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
      (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
      pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
    intro p hp
    have hdeath₁ := starShaped_death_le_center hfin hcenter hstar h1 hp
    have hdeath₂ := starShaped_death_le_center hfin hcenter hstar h2 (hord_eq ▸ hp)
    let ord := genericOrder K hfin θ₁
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord p).mp hp
    obtain ⟨c_b, hcb, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
    have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
    have hpd : ord[m] = p.2 := (congrArg Prod.snd hpeq).symm
    obtain ⟨c_old, hcold, hmin⟩ := exists_min_compBirthIdx (oneSkeleton K) ord m.1 ⟨c_b, hcb⟩
    have hunwrap : ∀ x : {v : K.vertices // v ∈ prefixVerts ord m.1},
        unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
      intro x
      obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff ord m.1 x.1).mp x.2
      have hlt₁ : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center := by
        have hltp : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) p.2.1 := by
          rw [← hjeq, ← hpd]; exact (genericOrder_strictMono_iff hfin h1.isGeneric j m).mp hjm
        rcases hdeath₁.1 with hlt | heq
        · exact hltp.trans hlt
        · rwa [heq] at hltp
      have hlt₂ : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) center := by
        have hltp : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) p.2.1 := by
          exact (same_lt_on_generic_Icc (le_of_lt (h10.trans h02)) hgen_all x.1 p.2).mp
            (by rw [← hjeq, ← hpd]
                exact (genericOrder_strictMono_iff hfin h1.isGeneric j m).mp hjm)
        rcases hdeath₂.1 with hlt | heq
        · exact hltp.trans hlt
        · rwa [heq] at hltp
      exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos]) hlt₁ hlt₂
    have htrans : ∀ (ord₂ : List K.vertices), ord = ord₂ →
        ((∃ (m' : Fin ord₂.length)
          (c_b' c_old' : (prefixGraph (oneSkeleton K) ord₂ m'.1).ConnectedComponent),
          c_b' ∈ adjPrevComps (oneSkeleton K) ord₂ m' ∧
          c_old' ∈ adjPrevComps (oneSkeleton K) ord₂ m' ∧
          (∀ c ∈ adjPrevComps (oneSkeleton K) ord₂ m', compBirthIdx c_old' ≤ compBirthIdx c) ∧
          compBirthVert c_b' = p.1 ∧ ord₂[m'] = p.2 ∧ PrefixCompSlopeLt center θ₂ c_b' c_old') ↔
        PrefixCompSlopeLt center θ₂ c_b c_old) := by
      intro ord₂ heq; subst heq
      have hnodup := (genericOrder_sorted K hfin θ₁).nodup
      constructor
      · rintro ⟨m', c_b', c_old', hcb', hcold', hmin', hpb', hpd', hlt'⟩
        have hm_eq : m' = m := (List.nodup_iff_injective_getElem.mp hnodup) (hpd'.trans hpd.symm)
        subst hm_eq
        have hcb_eq : c_b' = c_b := by
          obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b'
          obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c_b
          let i₁ : Fin ord.length := ⟨compBirthIdx c_b', hj₁⟩
          let i₂ : Fin ord.length := ⟨compBirthIdx c_b, hj₂⟩
          have h12 : ord[i₁] = ord[i₂] :=
            (compBirthVert_eq c_b').symm.trans (hpb'.trans (hpb.symm.trans (compBirthVert_eq c_b)))
          exact compBirthIdx_injective
            (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) h12))
        have hcold_eq : c_old' = c_old :=
          compBirthIdx_injective (le_antisymm (hmin' c_old hcold) (hmin c_old' hcold'))
        rwa [hcb_eq, hcold_eq] at hlt'
      · intro hlt; exact ⟨m, c_b, c_old, hcb, hcold, hmin, hpb, hpd, hlt⟩
    have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
      rw [isRightState_iff_of_witness hfin hcb hcold hmin hpb hpd, isRightState_iff,
        htrans (genericOrder K hfin θ₂) hord_eq, prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
      constructor
      · intro hlt u₁ u₂ hu₁ hu₂
        have h1' := hlt u₁ u₂ hu₁ hu₂
        rwa [← unwrappedAngle_lt_iff center θ₁, hunwrap u₁, hunwrap u₂,
          unwrappedAngle_lt_iff center θ₂] at h1'
      · intro hlt u₁ u₂ hu₁ hu₂
        have h2' := hlt u₁ u₂ hu₁ hu₂
        rwa [← unwrappedAngle_lt_iff center θ₂, ← hunwrap u₁, ← hunwrap u₂,
          unwrappedAngle_lt_iff center θ₁] at h2'
    refine ⟨hstate_iff, ?_⟩
    by_cases hne : p.2.1 ≠ center
    · rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne]
      exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
        (hdeath₁.1.resolve_right hne) (hdeath₂.1.resolve_right hne)
    · push Not at hne
      have h2_aux : ∀ (ord₂ : List K.vertices), ord = ord₂ →
          ∃ (m₂ : Fin ord₂.length)
            (c₂ : (prefixGraph (oneSkeleton K) ord₂ m₂.1).ConnectedComponent),
            compBirthVert c₂ = p.1 ∧ ord₂[m₂] = p.2 ∧
            compVertFinset hfin c₂ = compVertFinset hfin c_b := by
        intro ord₂ heq; subst heq; exact ⟨m, c_b, hpb, hpd, rfl⟩
      obtain ⟨m₂, c₂, hpb₂, hpd₂, hset₂⟩ := h2_aux (genericOrder K hfin θ₂) hord_eq
      have himg : (compVertFinset hfin c_b).image
            (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
          (compVertFinset hfin c₂).image
            (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
        rw [hset₂]
        refine Finset.image_congr fun v hv => ?_
        obtain ⟨hv_pref, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
        exact hunwrap ⟨v, hv_pref⟩
      rw [pairAngle_eq_type2 hfin center θ₁ hne hpb hpd,
        pairAngle_eq_type2 hfin center θ₂ hne hpb₂ hpd₂]
      by_cases hr : IsRightState K hfin center θ₁ p
      · have hr₂ := hstate_iff.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
      · have hr₂ := mt hstate_iff.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
  refine ⟨{
    next := some
    prev := some
    next_mem := fun p hp q hq => by cases hq; rwa [← hord_eq]
    prev_mem := fun q hq p hp => by cases hp; rwa [hord_eq]
    prev_next := fun _ _ _ hq => by cases hq; rfl
    next_prev := fun _ _ _ hp => by cases hp; rfl
    cont_at := fun _ _ _ hq => by cases hq; rfl
    surviving_off_diag := fun p hp _ _ => by
      obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ hp
      rw [← hi, ← hj]
      exact (same_lt_on_generic_Icc (le_of_lt h10)
        (fun θ hθ => hgen_all θ ⟨hθ.1, hθ.2.trans (le_of_lt h02)⟩) _ _).mp
        ((genericOrder_strictMono_iff hfin h1.isGeneric i j).mp hij)
    death_on_diag := fun _ _ h => by cases h
    birth_on_diag := fun _ _ h => by cases h
    birth_unique := fun _ _ _ _ h => by cases h
    birth_local_min := fun _ _ h => by cases h
    state_mono := fun p hp q hq hr => by cases hq; exact (hstate_angle p hp).1.mp hr
    angle_mono := fun p hp q hq _ => by cases hq; exact le_of_eq (hstate_angle p hp).2.symm
    switch_bounds := fun p hp q hq hnr hr => by
      cases hq; exact absurd ((hstate_angle p hp).1.mpr hr) hnr
    no_birth_and_death := Or.inl fun _ _ h => by cases h
  }⟩

end Papers.arxiv_2505_04048

end
