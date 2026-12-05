module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.Algorithms
public import Papers.arxiv_2506_20188.PolynomialSpaces

/-!
# Setup and Affine Symmetries for the Closure-Equivalence Counterexample

This module formalizes the geometric symmetry helpers on segments and `refTriangle` together with
the two quadratic Ciarlet finite elements `closureEquivElemA` and `closureEquivElemB` on
`triangleCell` and `trianglePolySpace 2` under standard Lean axioms, setting up the proof-step and
conclusion counterexamples to  of `arXiv:2506.20188`.

## Main declarations

* `Papers.arxiv_2506_20188.triangleSameEntityType`,
  `Papers.arxiv_2506_20188.closureEquivEntityOf`,
  `Papers.arxiv_2506_20188.closureEquivDofA`,
  `Papers.arxiv_2506_20188.closureEquivDofB`,
  `Papers.arxiv_2506_20188.closureEquivShapeA`,
  `Papers.arxiv_2506_20188.closureEquivShapeB`.
* `Papers.arxiv_2506_20188.isUnisolvent_closureEquivDofA`,
  `Papers.arxiv_2506_20188.isUnisolvent_closureEquivDofB`,
  `Papers.arxiv_2506_20188.closureEquivDualA`,
  `Papers.arxiv_2506_20188.closureEquivDualB`,
  `Papers.arxiv_2506_20188.closureEquivElemA`,
  `Papers.arxiv_2506_20188.closureEquivElemB`.
* `Papers.arxiv_2506_20188.closureEquivElemA_basisFun_val`,
  `Papers.arxiv_2506_20188.closureEquivElemB_basisFun_val`,
  `Papers.arxiv_2506_20188.entityDofs_of_six`,
  `Papers.arxiv_2506_20188.closureDofs_of_six`,
  `Papers.arxiv_2506_20188.f0_pushforward_perm`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 1820–1866), , :
    constructions `closureEquivElemA` and `closureEquivElemB` and incidence helpers.

## Formalization Notes

See `ErrataClosureCounterexample.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Affine Symmetries of Segments and `refTriangle` -/

section AffinePolytopeSymmetry

lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
lemma fin6_eq (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

lemma mem_tri_v0 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .v0 ↔ x 0 = 0 ∧ x 1 = 0 := Iff.rfl
lemma mem_tri_v1 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .v1 ↔ x 0 = 1 ∧ x 1 = 0 := Iff.rfl
lemma mem_tri_v2 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .v2 ↔ x 0 = 0 ∧ x 1 = 1 := Iff.rfl
lemma mem_tri_e0 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .e0 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := Iff.rfl
lemma mem_tri_e1 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .e1 ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := Iff.rfl
lemma mem_tri_e2 {x : Fin 2 → ℝ} :
    x ∈ triangleCell.entitySet .e2 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 := Iff.rfl
lemma tri_entitySet_f0 : triangleCell.entitySet .f0 = refTriangle := rfl
lemma eq_fin2_pair (x : Fin 2 → ℝ) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl

private lemma affineEquiv_apply_eq_linear_add_zero (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) : g x = g.linear x + g 0 := by
  simpa [vadd_eq_add, add_comm] using g.toAffineMap.map_vadd 0 x

private lemma affineEquiv_map_affineComb₂ (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) {a b : ℝ}
    (hab : a + b = 1) (x y : Fin 2 → ℝ) : g (a • x + b • y) = a • g x + b • g y := by
  rw [affineEquiv_apply_eq_linear_add_zero, affineEquiv_apply_eq_linear_add_zero g x,
    affineEquiv_apply_eq_linear_add_zero g y]
  ext i; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (g 0 i) * hab.symm

private lemma affineEquiv_map_affineComb₃ (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) {a b c : ℝ}
    (habc : a + b + c = 1) (x y z : Fin 2 → ℝ) :
    g (a • x + b • y + c • z) = a • g x + b • g y + c • g z := by
  rw [affineEquiv_apply_eq_linear_add_zero, affineEquiv_apply_eq_linear_add_zero g x,
    affineEquiv_apply_eq_linear_add_zero g y, affineEquiv_apply_eq_linear_add_zero g z]
  ext i; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (g 0 i) * habc.symm

private lemma image_symm_of_image_eq {A B : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (h : g '' A = B) : g.symm '' B = A := by rw [← h, ← Set.image_comp]; simp

/-- Closed affine line segment connecting endpoints `u` and `w` in `Fin 2 → ℝ`. -/
@[expose] def closedSeg (u w : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • u + t • w}

lemma domRestrict_idPushforward_closedSeg_eq {u w : Fin 2 → ℝ} (huw : u ≠ w)
    {f : (Fin 2 → ℝ) → ℝ}
    (hsym : ∀ t : ℝ, f ((1 - t) • u + t • w) = f ((1 - t) • w + t • u))
    {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (hg : g '' closedSeg u w = closedSeg u w) :
    (closedSeg u w).domRestrict (FiniteElement.idPushforward (R := ℝ) g.toEquiv f) =
      (closedSeg u w).domRestrict f := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, u i ≠ w i := by by_contra h; push Not at h; exact huw (funext h)
  have hsymm : g.symm '' closedSeg u w = closedSeg u w := image_symm_of_image_eq hg
  rcases (hsymm ▸ ⟨u, ⟨0, le_rfl, zero_le_one, by simp⟩, rfl⟩ : g.symm u ∈ closedSeg u w) with
    ⟨s₁, hs₁0, hs₁1, hgu⟩
  rcases (hsymm ▸ ⟨w, ⟨1, zero_le_one, le_rfl, by simp⟩, rfl⟩ : g.symm w ∈ closedSeg u w) with
    ⟨s₂, hs₂0, hs₂1, hgw⟩
  rcases (hsymm.symm ▸ ⟨0, le_rfl, zero_le_one, by simp⟩ : u ∈ g.symm '' closedSeg u w) with
    ⟨_, ⟨t₁, ht₁0, ht₁1, rfl⟩, htu⟩
  rcases (hsymm.symm ▸ ⟨1, zero_le_one, le_rfl, by simp⟩ : w ∈ g.symm '' closedSeg u w) with
    ⟨_, ⟨t₂, ht₂0, ht₂1, rfl⟩, htw⟩
  rw [affineEquiv_map_affineComb₂ g.symm (by ring), hgu, hgw] at htu htw
  have htu_i := congrFun htu i; have htw_i := congrFun htw i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at htu_i htw_i
  have hc₁ : (1 - t₁) * s₁ + t₁ * s₂ = 0 :=
    (mul_eq_zero.mp (show ((1 - t₁) * s₁ + t₁ * s₂) * (w i - u i) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr hi.symm)
  have hc₂ : (1 - t₂) * (1 - s₁) + t₂ * (1 - s₂) = 0 :=
    (mul_eq_zero.mp (show ((1 - t₂) * (1 - s₁) + t₂ * (1 - s₂)) * (u i - w i) = 0 by
      linarith)).resolve_right (sub_ne_zero.mpr hi)
  have hor₀ : s₁ = 0 ∨ s₂ = 0 := by
    have ha := mul_nonneg (sub_nonneg.mpr ht₁1) hs₁0
    have hb := mul_nonneg ht₁0 hs₂0
    rcases eq_or_lt_of_le ht₁1 with ht1 | ht1
    · exact Or.inr (by rw [ht1] at hc₁; linarith)
    · exact Or.inl ((mul_eq_zero.mp (by linarith : (1 - t₁) * s₁ = 0)).resolve_left
        (sub_ne_zero.mpr ht1.ne'))
  have hor₁ : s₁ = 1 ∨ s₂ = 1 := by
    have ha := mul_nonneg (sub_nonneg.mpr ht₂1) (sub_nonneg.mpr hs₁1)
    have hb := mul_nonneg ht₂0 (sub_nonneg.mpr hs₂1)
    rcases eq_or_lt_of_le ht₂1 with ht2 | ht2
    · exact Or.inr (by rw [ht2] at hc₂; linarith)
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : (1 - t₂) * (1 - s₁) = 0)).resolve_left (sub_ne_zero.mpr ht2.ne'))).symm
  have hs_ne : s₁ ≠ s₂ := fun hs ↦ huw (g.symm.injective (hgu.trans (hs ▸ hgw.symm)))
  ext ⟨_, t, _, _, rfl⟩
  change f (g.symm ((1 - t) • u + t • w)) = f ((1 - t) • u + t • w)
  rw [affineEquiv_map_affineComb₂ g.symm (by ring)]
  rcases hor₀ with hs₁ | hs₂ <;> rcases hor₁ with hs₁' | hs₂'
  · exact False.elim (by linarith)
  · simp [hgu, hgw, hs₁, hs₂']
  · simp only [hgu, hgw, hs₂, hs₁', sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
    exact (hsym t).symm
  · exact False.elim (by linarith)

/-- Vertices `![0, 0], ![1, 0], ![0, 1]` of the reference triangle `refTriangle`. -/
@[expose] def triVert : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![1, 0], ![0, 1]]

/-- Barycentric coordinate functions `1 - x - y`, `x`, `y` on `Fin 2 → ℝ`. -/
@[expose] def triBary : Fin 3 → (Fin 2 → ℝ) → ℝ
  | 0, x => 1 - x 0 - x 1
  | 1, x => x 0
  | 2, x => x 1

theorem triBary_0 (x : Fin 2 → ℝ) : triBary 0 x = 1 - x 0 - x 1 := rfl
theorem triBary_1 (x : Fin 2 → ℝ) : triBary 1 x = x 0 := rfl
theorem triBary_2 (x : Fin 2 → ℝ) : triBary 2 x = x 1 := rfl

private lemma eq_triVert_of_comb {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₀ + w₁ + w₂ = 1) (hw₀_pos : 0 < w₀) {u₀ u₁ u₂ : Fin 2 → ℝ}
    (hu₀ : u₀ ∈ refTriangle) (hu₁ : u₁ ∈ refTriangle) (hu₂ : u₂ ∈ refTriangle)
    {k : Fin 3} (hcomb : w₀ • u₀ + w₁ • u₁ + w₂ • u₂ = triVert k) : u₀ = triVert k := by
  rcases mem_refTriangle_iff.mp hu₀ with ⟨u00, u01, u0s⟩
  rcases mem_refTriangle_iff.mp hu₁ with ⟨u10, u11, u1s⟩
  rcases mem_refTriangle_iff.mp hu₂ with ⟨u20, u21, u2s⟩
  have h0 := congrFun hcomb 0; have h1 := congrFun hcomb 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  have n00 := mul_nonneg hw₀ u00; have n10 := mul_nonneg hw₁ u10; have n20 := mul_nonneg hw₂ u20
  have n01 := mul_nonneg hw₀ u01; have n11 := mul_nonneg hw₁ u11; have n21 := mul_nonneg hw₂ u21
  have n0s := mul_nonneg hw₀ (sub_nonneg.mpr u0s)
  have n1s := mul_nonneg hw₁ (sub_nonneg.mpr u1s)
  have n2s := mul_nonneg hw₂ (sub_nonneg.mpr u2s)
  have nz : w₀ ≠ 0 := hw₀_pos.ne'
  rcases fin3_eq k with rfl | rfl | rfl <;> norm_num [triVert] at h0 h1
  · have z0 : u₀ 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    have z1 : u₀ 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    rw [eq_fin2_pair u₀, z0, z1]; rfl
  · have hss : w₀ * (1 - (u₀ 0 + u₀ 1)) + w₁ * (1 - (u₁ 0 + u₁ 1)) +
        w₂ * (1 - (u₂ 0 + u₂ 1)) = 0 := by linear_combination hsum - h0 - h1
    have zs : 1 - (u₀ 0 + u₀ 1) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    have z1 : u₀ 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    rw [eq_fin2_pair u₀, show u₀ 0 = 1 by linarith, z1]; rfl
  · have hss : w₀ * (1 - (u₀ 0 + u₀ 1)) + w₁ * (1 - (u₁ 0 + u₁ 1)) +
        w₂ * (1 - (u₂ 0 + u₂ 1)) = 0 := by linear_combination hsum - h0 - h1
    have zs : 1 - (u₀ 0 + u₀ 1) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    have z0 : u₀ 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left nz
    rw [eq_fin2_pair u₀, z0, show u₀ 1 = 1 by linarith]; rfl

lemma refTriangle_symm_bary_perm {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ i : Fin 3, ∀ x : Fin 2 → ℝ,
      triBary i (g.symm x) = triBary (τ i) x := by
  have hsymm : g.symm '' refTriangle = refTriangle := image_symm_of_image_eq hg
  let v : Fin 3 → (Fin 2 → ℝ) := fun i ↦ g.symm (triVert i)
  have hv (i : Fin 3) : v i ∈ refTriangle := hsymm ▸ ⟨triVert i,
    by rcases fin3_eq i with rfl | rfl | rfl <;> norm_num [triVert, mem_refTriangle_iff], rfl⟩
  have hgx (x : Fin 2 → ℝ) : g.symm x =
      triBary 0 x • v 0 + triBary 1 x • v 1 + triBary 2 x • v 2 := by
    conv_lhs => rw [show x = triBary 0 x • triVert 0 + triBary 1 x • triVert 1 +
      triBary 2 x • triVert 2 by ext k; fin_cases k <;> simp [triBary, triVert]]
    exact affineEquiv_map_affineComb₃ g.symm (by simp [triBary]; ring) _ _ _
  have hhit (k : Fin 3) : ∃ m : Fin 3, v m = triVert k := by
    rcases (hsymm.symm ▸ (by rcases fin3_eq k with rfl | rfl | rfl <;>
        norm_num [triVert, mem_refTriangle_iff]) : triVert k ∈ g.symm '' refTriangle) with
      ⟨p, hp, hgp⟩
    rcases mem_refTriangle_iff.mp hp with ⟨hp0, hp1, hp01⟩
    rw [hgx p] at hgp
    have hb0 : 0 ≤ triBary 0 p := by dsimp [triBary]; linarith
    have hsum : triBary 0 p + triBary 1 p + triBary 2 p = 1 := by dsimp [triBary]; ring
    by_cases hw0 : 0 < triBary 0 p
    · exact ⟨0, eq_triVert_of_comb hb0 hp0 hp1 hsum hw0 (hv 0) (hv 1) (hv 2) hgp⟩
    · by_cases hw1 : 0 < triBary 1 p
      · exact ⟨1, eq_triVert_of_comb hp0 hb0 hp1 (by dsimp [triBary]; ring) hw1
          (hv 1) (hv 0) (hv 2) (by rw [← hgp]; ext j; simp only [Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, triBary]; ring)⟩
      · have hw2 : 0 < triBary 2 p := by dsimp [triBary] at hw0 hw1 ⊢; linarith
        exact ⟨2, eq_triVert_of_comb hp1 hb0 hp0 (by dsimp [triBary]; ring) hw2
          (hv 2) (hv 0) (hv 1) (by rw [← hgp]; ext j; simp only [Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, triBary]; ring)⟩
  let f : Fin 3 → Fin 3 := fun k ↦ Classical.choose (hhit k)
  have hf (k : Fin 3) : v (f k) = triVert k := Classical.choose_spec (hhit k)
  have hfinj : Function.Injective f := fun k₁ k₂ h ↦ by
    have hk : triVert k₁ = triVert k₂ := (hf k₁).symm.trans (h ▸ hf k₂)
    have hh : triVert k₁ 0 = triVert k₂ 0 ∧ triVert k₁ 1 = triVert k₂ 1 :=
      ⟨congrFun hk 0, congrFun hk 1⟩
    rcases fin3_eq k₁ with rfl | rfl | rfl <;> rcases fin3_eq k₂ with rfl | rfl | rfl <;>
      first | rfl | norm_num [triVert] at hh
  let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨τ, fun i x ↦ ?_⟩
  have hv_eq (j : Fin 3) : v j = triVert (τ.symm j) := by
    have := hf (τ.symm j); exact (congrArg v (τ.apply_symm_apply j)).symm.trans this
  rw [hgx x, hv_eq 0, hv_eq 1, hv_eq 2]
  have htb (a b : Fin 3) : triBary a (triVert b) = if a = b then 1 else 0 := by
    rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
      norm_num [triBary, triVert]
  have hlin (a : Fin 3) (c₀ c₁ c₂ : ℝ) (hc : c₀ + c₁ + c₂ = 1) (u₀ u₁ u₂ : Fin 2 → ℝ) :
      triBary a (c₀ • u₀ + c₁ • u₁ + c₂ • u₂) =
        c₀ * triBary a u₀ + c₁ * triBary a u₁ + c₂ * triBary a u₂ := by
    rcases fin3_eq a with rfl | rfl | rfl <;>
      simp only [triBary, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hc
  rw [hlin i _ _ _ (by simp [triBary]; ring) _ _ _, htb, htb, htb]
  rcases fin3_eq (τ i) with hτ | hτ | hτ
  · have h1 : i = τ.symm 0 := τ.eq_symm_apply.mpr hτ
    have h2 : i ≠ τ.symm 1 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    have h3 : i ≠ τ.symm 2 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    simp only [eq_true h1, eq_false h2, eq_false h3, hτ, ↓reduceIte]; ring
  · have h1 : i ≠ τ.symm 0 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    have h2 : i = τ.symm 1 := τ.eq_symm_apply.mpr hτ
    have h3 : i ≠ τ.symm 2 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    simp only [eq_false h1, eq_true h2, eq_false h3, hτ, ↓reduceIte]; ring
  · have h1 : i ≠ τ.symm 0 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    have h2 : i ≠ τ.symm 1 := fun h ↦
      by have := τ.eq_symm_apply.mp h; rw [hτ] at this; contradiction
    have h3 : i = τ.symm 2 := τ.eq_symm_apply.mpr hτ
    simp only [eq_false h1, eq_false h2, eq_true h3, hτ, ↓reduceIte]; ring

lemma triangleEntitySet_e0_eq_closedSeg :
    triangleCell.entitySet .e0 = closedSeg ![1, 0] ![0, 1] := by
  ext x; rw [mem_tri_e0]; simp only [closedSeg, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hx1, hsum⟩ ↦ ⟨x 1, hx1, by linarith, by
      ext k; fin_cases k <;> simp; linarith⟩,
    fun ⟨t, ht0, ht1, h⟩ ↦ ?_⟩
  rw [h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]; exact ⟨by linarith, by linarith, by linarith⟩

lemma triangleEntitySet_e1_eq_closedSeg :
    triangleCell.entitySet .e1 = closedSeg ![0, 0] ![0, 1] := by
  ext x; rw [mem_tri_e1]; simp only [closedSeg, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx0, hx1, hle⟩ ↦ ⟨x 1, hx1, hle, by ext k; fin_cases k <;> simp [hx0]⟩,
    fun ⟨t, ht0, ht1, h⟩ ↦ by rw [h]; simp [ht0, ht1]⟩

lemma triangleEntitySet_e2_eq_closedSeg :
    triangleCell.entitySet .e2 = closedSeg ![0, 0] ![1, 0] := by
  ext x; rw [mem_tri_e2]; simp only [closedSeg, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx0, hle, hx1⟩ ↦ ⟨x 0, hx0, hle, by ext k; fin_cases k <;> simp [hx1]⟩,
    fun ⟨t, ht0, ht1, h⟩ ↦ by rw [h]; simp [ht0, ht1]⟩

end AffinePolytopeSymmetry

/-! ### 2. Quadratic Counterexample Construction `closureEquivElemA` and `closureEquivElemB` -/

section ClosureEquivalenceSetup

/-- Same-dimension entity-type relation on `triangleCell`. -/
abbrev triangleSameEntityType (e₁ e₂ : TriangleEntity) : Prop :=
  triangleCell.entityDim e₁ = triangleCell.entityDim e₂

/-- Sub-entity association shared by `closureEquivElemA` and `closureEquivElemB`: one DOF on each
edge `.e0, .e1, .e2` and three DOFs on `.f0`. -/
@[expose] def closureEquivEntityOf : Fin 6 → TriangleEntity := ![.e0, .e1, .e2, .f0, .f0, .f0]

/-- Ambient linear degrees of freedom for `closureEquivElemA`: edge-midpoint evaluations on `.e0`,
`.e1`, `.e2`, and vertex evaluations on `.f0`. -/
@[expose] noncomputable def closureEquivDofA : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ) :=
  ![LinearMap.proj ![1 / 2, 1 / 2], LinearMap.proj ![0, 1 / 2], LinearMap.proj ![1 / 2, 0],
    LinearMap.proj ![0, 0], LinearMap.proj ![1, 0], LinearMap.proj ![0, 1]]

/-- Ambient linear degrees of freedom for `closureEquivElemB`: normalized Simpson edge moments on
`.e0, .e1, .e2`, and edge-midpoint evaluations on `.f0`. -/
@[expose] noncomputable def closureEquivDofB : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ) :=
  ![(1 / 4 : ℝ) • LinearMap.proj ![1, 0] + LinearMap.proj ![1 / 2, 1 / 2] +
      (1 / 4 : ℝ) • LinearMap.proj ![0, 1],
    (1 / 4 : ℝ) • LinearMap.proj ![0, 0] + LinearMap.proj ![0, 1 / 2] +
      (1 / 4 : ℝ) • LinearMap.proj ![0, 1],
    (1 / 4 : ℝ) • LinearMap.proj ![0, 0] + LinearMap.proj ![1 / 2, 0] +
      (1 / 4 : ℝ) • LinearMap.proj ![1, 0],
    LinearMap.proj ![1 / 2, 1 / 2], LinearMap.proj ![0, 1 / 2], LinearMap.proj ![1 / 2, 0]]

theorem closureEquivDofB_def : closureEquivDofB =
    ![(1 / 4 : ℝ) • LinearMap.proj ![1, 0] + LinearMap.proj ![1 / 2, 1 / 2] +
        (1 / 4 : ℝ) • LinearMap.proj ![0, 1],
      (1 / 4 : ℝ) • LinearMap.proj ![0, 0] + LinearMap.proj ![0, 1 / 2] +
        (1 / 4 : ℝ) • LinearMap.proj ![0, 1],
      (1 / 4 : ℝ) • LinearMap.proj ![0, 0] + LinearMap.proj ![1 / 2, 0] +
        (1 / 4 : ℝ) • LinearMap.proj ![1, 0],
      LinearMap.proj ![1 / 2, 1 / 2], LinearMap.proj ![0, 1 / 2], LinearMap.proj ![1 / 2, 0]] :=
  rfl

/-- Closed-form nodal shape functions of `closureEquivElemA`. -/
@[expose] def closureEquivShapeA : Fin 6 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ 4 * x 0 * x 1,
    fun x ↦ 4 * (1 - x 0 - x 1) * x 1,
    fun x ↦ 4 * (1 - x 0 - x 1) * x 0,
    fun x ↦ (1 - x 0 - x 1) * (1 - 2 * x 0 - 2 * x 1),
    fun x ↦ x 0 * (2 * x 0 - 1),
    fun x ↦ x 1 * (2 * x 1 - 1)]

theorem closureEquivShapeA_def : closureEquivShapeA =
    ![fun x ↦ 4 * x 0 * x 1,
      fun x ↦ 4 * (1 - x 0 - x 1) * x 1,
      fun x ↦ 4 * (1 - x 0 - x 1) * x 0,
      fun x ↦ (1 - x 0 - x 1) * (1 - 2 * x 0 - 2 * x 1),
      fun x ↦ x 0 * (2 * x 0 - 1),
      fun x ↦ x 1 * (2 * x 1 - 1)] := rfl

/-- Closed-form nodal shape functions of `closureEquivElemB`. -/
@[expose] def closureEquivShapeB : Fin 6 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ -2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x,
    fun x ↦ 2 * closureEquivShapeA 3 x - 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x,
    fun x ↦ 2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x - 2 * closureEquivShapeA 5 x,
    fun x ↦ closureEquivShapeA 0 x -
      (-2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x),
    fun x ↦ closureEquivShapeA 1 x -
      (2 * closureEquivShapeA 3 x - 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x),
    fun x ↦ closureEquivShapeA 2 x -
      (2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x - 2 * closureEquivShapeA 5 x)]

theorem closureEquivShapeB_def : closureEquivShapeB =
    ![fun x ↦ -2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x,
      fun x ↦ 2 * closureEquivShapeA 3 x - 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x,
      fun x ↦ 2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x - 2 * closureEquivShapeA 5 x,
      fun x ↦ closureEquivShapeA 0 x -
        (-2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x),
      fun x ↦ closureEquivShapeA 1 x -
        (2 * closureEquivShapeA 3 x - 2 * closureEquivShapeA 4 x + 2 * closureEquivShapeA 5 x),
      fun x ↦ closureEquivShapeA 2 x -
        (2 * closureEquivShapeA 3 x + 2 * closureEquivShapeA 4 x - 2 * closureEquivShapeA 5 x)] :=
  rfl

private lemma quadratic_mem_trianglePolySpace (c00 c10 c01 c20 c11 c02 : ℝ) :
    (fun x : Fin 2 → ℝ ↦
      c00 + c10 * x 0 + c01 * x 1 + c20 * (x 0) ^ 2 + c11 * (x 0 * x 1) + c02 * (x 1) ^ 2) ∈
      trianglePolySpace 2 := by
  have hm (p₀ p₁ : ℕ) (h : p₀ + p₁ ≤ 2) (c : ℝ) :=
    Submodule.smul_mem _ c (monomial_mem_trianglePolySpace (k := 2) h)
  convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (hm 0 0 (by decide) c00) (hm 1 0 (by decide) c10))
    (hm 0 1 (by decide) c01)) (hm 2 0 (by decide) c20)) (hm 1 1 (by decide) c11))
    (hm 0 2 (by decide) c02) using 1
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Every shape function in `closureEquivShapeA` belongs to `trianglePolySpace 2`. -/
theorem closureEquivShapeA_mem (j : Fin 6) : closureEquivShapeA j ∈ trianglePolySpace 2 := by
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
  · convert quadratic_mem_trianglePolySpace 0 0 0 0 4 0 using 1
    ext x; simp [closureEquivShapeA]; ring
  · convert quadratic_mem_trianglePolySpace 0 0 4 0 (-4) (-4) using 1
    ext x; simp [closureEquivShapeA]; ring
  · convert quadratic_mem_trianglePolySpace 0 4 0 (-4) (-4) 0 using 1
    ext x; simp [closureEquivShapeA]; ring
  · convert quadratic_mem_trianglePolySpace 1 (-3) (-3) 2 4 2 using 1
    ext x; simp [closureEquivShapeA]; ring
  · convert quadratic_mem_trianglePolySpace 0 (-1) 0 2 0 0 using 1
    ext x; simp [closureEquivShapeA]; ring
  · convert quadratic_mem_trianglePolySpace 0 0 (-1) 0 0 2 using 1
    ext x; simp [closureEquivShapeA]; ring

/-- Every shape function in `closureEquivShapeB` belongs to `trianglePolySpace 2`. -/
theorem closureEquivShapeB_mem (j : Fin 6) : closureEquivShapeB j ∈ trianglePolySpace 2 := by
  have hlin (a b c : ℝ) : (fun x ↦ a * closureEquivShapeA 3 x + b * closureEquivShapeA 4 x +
      c * closureEquivShapeA 5 x) ∈ trianglePolySpace 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (closureEquivShapeA_mem 3))
      (Submodule.smul_mem _ b (closureEquivShapeA_mem 4)))
      (Submodule.smul_mem _ c (closureEquivShapeA_mem 5))
  rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hlin (-2) 2 2
  · convert hlin 2 (-2) 2 using 1; ext x; simp [closureEquivShapeB]; ring
  · convert hlin 2 2 (-2) using 1; ext x; simp [closureEquivShapeB]; ring
  · exact Submodule.sub_mem _ (closureEquivShapeA_mem 0) (hlin (-2) 2 2)
  · convert Submodule.sub_mem _ (closureEquivShapeA_mem 1) (hlin 2 (-2) 2) using 1
    ext x; simp [closureEquivShapeB]; ring
  · convert Submodule.sub_mem _ (closureEquivShapeA_mem 2) (hlin 2 2 (-2)) using 1
    ext x; simp [closureEquivShapeB]; ring

lemma isNodalDualPair_closureEquivA :
    IsNodalDualPair closureEquivShapeA closureEquivDofA := fun i j ↦ by
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [closureEquivDofA, closureEquivShapeA]

lemma isNodalDualPair_closureEquivB :
    IsNodalDualPair closureEquivShapeB closureEquivDofB := fun i j ↦ by
  rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [closureEquivDofB, closureEquivShapeB, closureEquivShapeA]

private lemma isUnisolvent_trianglePolySpace_two_of_pair {φ : Fin 6 → (Fin 2 → ℝ) → ℝ}
    {σ : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)} (hmem : ∀ j, φ j ∈ trianglePolySpace 2)
    (hpair : IsNodalDualPair φ σ) : (trianglePolySpace 2).IsUnisolvent σ := by
  have hle : Submodule.span ℝ (Set.range φ) ≤ trianglePolySpace 2 :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hmem j
  have hspan : Submodule.span ℝ (Set.range φ) = trianglePolySpace 2 :=
    Submodule.eq_of_le_of_finrank_eq hle <|
      (finrank_span_eq_card hpair.linearIndependent).trans <|
        (Fintype.card_fin 6).trans ((finrank_completePolySpace .triangle 2).trans (by decide)).symm
  simpa [hspan] using hpair.isUnisolvent_span

/-- Unisolvency of `closureEquivDofA` on `trianglePolySpace 2`. -/
theorem isUnisolvent_closureEquivDofA : (trianglePolySpace 2).IsUnisolvent closureEquivDofA :=
  isUnisolvent_trianglePolySpace_two_of_pair closureEquivShapeA_mem isNodalDualPair_closureEquivA

/-- Unisolvency of `closureEquivDofB` on `trianglePolySpace 2`. -/
theorem isUnisolvent_closureEquivDofB : (trianglePolySpace 2).IsUnisolvent closureEquivDofB :=
  isUnisolvent_trianglePolySpace_two_of_pair closureEquivShapeB_mem isNodalDualPair_closureEquivB

/-- Dual basis of `closureEquivElemA` on `triangleCell` and `trianglePolySpace 2`. -/
@[expose] noncomputable def closureEquivDualA :
    CiarletDualBasis triangleCell (trianglePolySpace 2) :=
  CiarletDualBasis.ofIsUnisolvent isUnisolvent_closureEquivDofA
    (closureEquivEntityOf : Fin 6 → triangleCell.Entity)
    fun i _ _ hpq ↦ by
      rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpq (x := ![1 / 2, 1 / 2]) (mem_tri_e0.mpr (by norm_num))
      · exact hpq (x := ![0, 1 / 2]) (mem_tri_e1.mpr (by norm_num))
      · exact hpq (x := ![1 / 2, 0]) (mem_tri_e2.mpr (by norm_num))
      · exact hpq (x := ![0, 0]) (mem_refTriangle_iff.mpr (by norm_num))
      · exact hpq (x := ![1, 0]) (mem_refTriangle_iff.mpr (by norm_num))
      · exact hpq (x := ![0, 1]) (mem_refTriangle_iff.mpr (by norm_num))

/-- First quadratic Ciarlet finite element on `triangleCell`: midpoint evaluations on edges and
vertex evaluations on the face `.f0`. -/
@[expose] noncomputable def closureEquivElemA : CiarletElement 2 ℝ where
  cell := triangleCell
  space := trianglePolySpace 2
  dual := closureEquivDualA

/-- Dual basis of `closureEquivElemB` on `triangleCell` and `trianglePolySpace 2`. -/
@[expose] noncomputable def closureEquivDualB :
    CiarletDualBasis triangleCell (trianglePolySpace 2) :=
  CiarletDualBasis.ofIsUnisolvent isUnisolvent_closureEquivDofB
    (closureEquivEntityOf : Fin 6 → triangleCell.Entity)
    fun i p q hpq ↦ by
      rcases fin6_eq i with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [closureEquivDofB]
        rw [hpq (x := ![1, 0]) (mem_tri_e0.mpr (by norm_num)),
          hpq (x := ![1 / 2, 1 / 2]) (mem_tri_e0.mpr (by norm_num)),
          hpq (x := ![0, 1]) (mem_tri_e0.mpr (by norm_num))]
      · dsimp [closureEquivDofB]
        rw [hpq (x := ![0, 0]) (mem_tri_e1.mpr (by norm_num)),
          hpq (x := ![0, 1 / 2]) (mem_tri_e1.mpr (by norm_num)),
          hpq (x := ![0, 1]) (mem_tri_e1.mpr (by norm_num))]
      · dsimp [closureEquivDofB]
        rw [hpq (x := ![0, 0]) (mem_tri_e2.mpr (by norm_num)),
          hpq (x := ![1 / 2, 0]) (mem_tri_e2.mpr (by norm_num)),
          hpq (x := ![1, 0]) (mem_tri_e2.mpr (by norm_num))]
      · exact hpq (x := ![1 / 2, 1 / 2]) (mem_refTriangle_iff.mpr (by norm_num))
      · exact hpq (x := ![0, 1 / 2]) (mem_refTriangle_iff.mpr (by norm_num))
      · exact hpq (x := ![1 / 2, 0]) (mem_refTriangle_iff.mpr (by norm_num))

/-- Second quadratic Ciarlet finite element on `triangleCell`: normalized Simpson moments on edges
and edge-midpoint evaluations on the face `.f0`. -/
@[expose] noncomputable def closureEquivElemB : CiarletElement 2 ℝ where
  cell := triangleCell
  space := trianglePolySpace 2
  dual := closureEquivDualB

@[simp] theorem closureEquivElemA_cell : closureEquivElemA.cell = triangleCell := rfl
@[simp] theorem closureEquivElemB_cell : closureEquivElemB.cell = triangleCell := rfl
@[simp] theorem closureEquivElemA_space : closureEquivElemA.space = trianglePolySpace 2 := rfl
@[simp] theorem closureEquivElemB_space : closureEquivElemB.space = trianglePolySpace 2 := rfl
@[simp] theorem closureEquivElemA_dual : closureEquivElemA.dual = closureEquivDualA := rfl
@[simp] theorem closureEquivElemB_dual : closureEquivElemB.dual = closureEquivDualB := rfl
theorem closureEquivElemA_dual_dim : closureEquivElemA.dual.dim = 6 := rfl
theorem closureEquivElemB_dual_dim : closureEquivElemB.dual.dim = 6 := rfl

lemma closureEquivDualA_dim : closureEquivDualA.dim = 6 := rfl
lemma closureEquivDualB_dim : closureEquivDualB.dim = 6 := rfl

lemma basisFun_of_pair {σ : Fin 6 → (((Fin 2 → ℝ) → ℝ) →ₗ[ℝ] ℝ)}
    (huni : (trianglePolySpace 2).IsUnisolvent σ)
    (hloc : ∀ i (p q : trianglePolySpace 2),
      Set.EqOn p.1 q.1 (triangleCell.entitySet (closureEquivEntityOf i)) → σ i p.1 = σ i q.1)
    {φ : Fin 6 → (Fin 2 → ℝ) → ℝ} (hmem : ∀ j, φ j ∈ trianglePolySpace 2)
    (hpair : IsNodalDualPair φ σ) (j : Fin 6) :
    (CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf
      hloc).basisFun j = ⟨φ j, hmem j⟩ := by
  let L : CiarletDualBasis triangleCell (trianglePolySpace 2) :=
    CiarletDualBasis.ofIsUnisolvent (cell := triangleCell) huni closureEquivEntityOf hloc
  have hdim : L.dim = 6 := rfl
  change L.basisFun (Fin.cast hdim.symm j) = ⟨φ j, hmem j⟩
  apply L.evalEquiv.injective; ext i
  rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.evalEquiv_apply]
  change L.dofs i (L.basisFun (Fin.cast hdim.symm j)) = σ (Fin.cast hdim i) (φ j)
  rw [L.dofs_basisFun]
  have hdec : (if i = Fin.cast hdim.symm j then (1 : ℝ) else 0) =
      if Fin.cast hdim i = j then 1 else 0 := by simp [Fin.ext_iff]
  exact hdec.trans (hpair (Fin.cast hdim i) j).symm

/-- The nodal basis functions of `closureEquivElemA` coincide with `closureEquivShapeA`. -/
theorem closureEquivElemA_basisFun_val (j : Fin closureEquivElemA.dual.dim) :
    (closureEquivElemA.dual.basisFun j).1 =
      closureEquivShapeA (Fin.cast closureEquivElemA_dual_dim j) :=
  congrArg Subtype.val
    (basisFun_of_pair _ _ closureEquivShapeA_mem isNodalDualPair_closureEquivA
      (Fin.cast closureEquivElemA_dual_dim j))

/-- The nodal basis functions of `closureEquivElemB` coincide with `closureEquivShapeB`. -/
theorem closureEquivElemB_basisFun_val (j : Fin closureEquivElemB.dual.dim) :
    (closureEquivElemB.dual.basisFun j).1 =
      closureEquivShapeB (Fin.cast closureEquivElemB_dual_dim j) :=
  congrArg Subtype.val
    (basisFun_of_pair _ _ closureEquivShapeB_mem isNodalDualPair_closureEquivB
      (Fin.cast closureEquivElemB_dual_dim j))

lemma closureEquivDualA_basisFun_val (j : Fin closureEquivDualA.dim) :
    (closureEquivDualA.basisFun j).1 = closureEquivShapeA (Fin.cast closureEquivDualA_dim j) :=
  closureEquivElemA_basisFun_val j

lemma entityDofs_of_six (L : CiarletDualBasis triangleCell (trianglePolySpace 2))
    (hdim : L.dim = 6)
    (hent : ∀ i : Fin 6, L.entityOf (Fin.cast hdim.symm i) = closureEquivEntityOf i) :
    (L.entityDofIndices .v0 = ∅ ∧ L.entityDofIndices .v1 = ∅ ∧ L.entityDofIndices .v2 = ∅) ∧
    (L.entityDofIndices .e0 = {Fin.cast hdim.symm 0} ∧
      L.entityDofIndices .e1 = {Fin.cast hdim.symm 1} ∧
      L.entityDofIndices .e2 = {Fin.cast hdim.symm 2}) ∧
    L.entityDofIndices .f0 =
      {Fin.cast hdim.symm 3, Fin.cast hdim.symm 4, Fin.cast hdim.symm 5} := by
  have hi (i : Fin L.dim) :
      (L.entityOf i : TriangleEntity) = closureEquivEntityOf (Fin.cast hdim i) := by
    simpa [Fin.cast_cast] using hent (Fin.cast hdim i)
  have hmem (i : Fin L.dim) (e : TriangleEntity) :
      i ∈ L.entityDofIndices (e : triangleCell.Entity) ↔
        closureEquivEntityOf (Fin.cast hdim i) = e := by
    erw [CiarletDualBasis.mem_entityDofIndices_iff]; rw [hi i]; exact Iff.rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    (ext i; rw [hmem]; obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast hdim i = y := ⟨_, rfl⟩)
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf]
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf]
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf]

lemma closureDofs_of_six (L : CiarletDualBasis triangleCell (trianglePolySpace 2))
    (hdim : L.dim = 6)
    (hent : ∀ i : Fin 6, L.entityOf (Fin.cast hdim.symm i) = closureEquivEntityOf i) :
    (L.closureDofIndices .v0 = ∅ ∧ L.closureDofIndices .v1 = ∅ ∧ L.closureDofIndices .v2 = ∅) ∧
    (L.closureDofIndices .e0 = {Fin.cast hdim.symm 0} ∧
      L.closureDofIndices .e1 = {Fin.cast hdim.symm 1} ∧
      L.closureDofIndices .e2 = {Fin.cast hdim.symm 2}) ∧
    L.closureDofIndices .f0 = Finset.univ := by
  have hi (i : Fin L.dim) :
      (L.entityOf i : TriangleEntity) = closureEquivEntityOf (Fin.cast hdim i) := by
    simpa [Fin.cast_cast] using hent (Fin.cast hdim i)
  have hmem (i : Fin L.dim) (e : TriangleEntity) :
      i ∈ L.closureDofIndices (e : triangleCell.Entity) ↔
        closureEquivEntityOf (Fin.cast hdim i) ∈ triangleClosureSet e := by
    erw [CiarletDualBasis.mem_closureDofIndices_iff, triangleCell_closureSet]
    change (L.entityOf i : TriangleEntity) ∈ triangleClosureSet (e : TriangleEntity) ↔ _
    rw [hi i]; exact Iff.rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    (ext i; rw [hmem]; obtain ⟨y, hy⟩ : ∃ y : Fin 6, Fin.cast hdim i = y := ⟨_, rfl⟩)
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_v0]
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_v1]
  · rw [hy]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_v2]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_e0]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_e1]
  · simp only [Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    have hx : i.1 = y.1 := congrArg Fin.val hy
    rw [hy, hx]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_e2]
  · simp only [Finset.mem_univ, iff_true]
    rw [hy]; fin_cases y <;> simp [closureEquivEntityOf, triangleClosureSet_f0]

private noncomputable def triS2 (x : Fin 2 → ℝ) : ℝ := ∑ k : Fin 3, (triBary k x) ^ 2

private lemma shapeA_face_eq (i : Fin 3) (x : Fin 2 → ℝ) :
    closureEquivShapeA ⟨i.1 + 3, by omega⟩ x = triBary i x * (2 * triBary i x - 1) := by
  fin_cases i <;> first | rfl | (dsimp [closureEquivShapeA, triBary]; ring)

private lemma shapeB_face_eq (i : Fin 3) (x : Fin 2 → ℝ) :
    closureEquivShapeB ⟨i.1 + 3, by omega⟩ x =
      2 * (1 - 2 * triBary i x + 2 * (triBary i x) ^ 2 - triS2 x) -
        (2 * (2 * triS2 x - 1) - 4 * (triBary i x * (2 * triBary i x - 1))) := by
  fin_cases i <;>
    (simp [closureEquivShapeB, closureEquivShapeA, triS2, Fin.sum_univ_three, triBary]; ring)

lemma f0_pushforward_perm {g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)}
    (hg : g '' refTriangle = refTriangle) {k : Fin 6} (hk : k ∈ ({3, 4, 5} : Finset (Fin 6))) :
    ∃ m ∈ ({3, 4, 5} : Finset (Fin 6)),
      FiniteElement.idPushforward (R := ℝ) g.toEquiv (closureEquivShapeA k) =
        closureEquivShapeA m ∧
      FiniteElement.idPushforward (R := ℝ) g.toEquiv (closureEquivShapeB k) =
        closureEquivShapeB m := by
  obtain ⟨τ, hτ⟩ := refTriangle_symm_bary_perm hg
  have hτ' : ∀ i x, triBary i (g.toEquiv.symm x) = triBary (τ i) x := hτ
  have hS₂ (x : Fin 2 → ℝ) : triS2 (g.toEquiv.symm x) = triS2 x := by
    simp only [triS2, hτ']; exact Equiv.sum_comp τ fun r ↦ (triBary r x) ^ 2
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, (⟨i.1 + 3, by omega⟩ : Fin 6) = k := by
    fin_cases k <;> simp at hk
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  refine ⟨⟨(τ i).1 + 3, by omega⟩, by rcases fin3_eq (τ i) with h | h | h <;> simp [h], ?_, ?_⟩
  · ext x; rw [idPushforward_apply, shapeA_face_eq, shapeA_face_eq, hτ']
  · ext x; rw [idPushforward_apply, shapeB_face_eq, shapeB_face_eq, hτ', hS₂]

end ClosureEquivalenceSetup

end Papers.arxiv_2506_20188
