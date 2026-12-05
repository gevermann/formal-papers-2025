module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.SceneGeometry

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Triple Vertex Contacts with a Triangular or Polyhedral Robot

This module formalizes Section 4 of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`):

* Subtriangle splitting of obstacle triangles by a horizontal line through the middle-`z` vertex
  (`main.tex:198–200`).
* Contact covering (`CoversRight`, `CoversLeft`), the pairwise covering dichotomy
  (`main.tex:211–227`), and parametric-plane illegality (`main.tex:229–240`).
* Nivasch's pairwise-nonintersecting segment families `ℒ_{O₁, p₂}` and `ℛ_{O₁, p₂}`
  (`main.tex:242–247`).
* Non-circular triple vertex contacts bounded via Lemma 5 and circular triple vertex contacts
  bounded via breakpoint charging (`main.tex:249–266`).

## Main results

* `Papers.arxiv_2510_22386.card_triangular_triple_vertex_contacts`:
  Lemma 7 (`\label{lem_triangular_vvv}`, `main.tex:187–189`).
* `Papers.arxiv_2510_22386.card_convexPolyhedron_triple_vertex_contacts`:
  Corollary 8 (`\label{cor_poly_vvv}`, `main.tex:273–279`).
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

section Subtriangles

/-- A horizontal-base subtriangle obtained by slicing a triangular obstacle face along the
horizontal line through its middle-`z` vertex (`main.tex:198–200`). Its plane has equation
`y = slopeX * x + slopeZ * z + constY`, and its horizontal slice at height `z` has `x`-range
`[aSlope * z + aInt, bSlope * z + bInt]`. -/
structure Subtriangle where
  /-- Parent obstacle triangle. -/
  parent : ObstacleTriangle
  /-- Minimum `z`-coordinate of the subtriangle. -/
  zMin : ℝ
  /-- Maximum `z`-coordinate of the subtriangle. -/
  zMax : ℝ
  /-- Strictly positive `z`-extent. -/
  hz : zMin < zMax
  /-- `true` if the horizontal base lies at `zMax` (lower subtriangle); `false` if at `zMin`. -/
  baseAtTop : Bool
  /-- `x`-slope of the plane `y = slopeX * x + slopeZ * z + constY`. -/
  slopeX : ℝ
  /-- `z`-slope of the plane. -/
  slopeZ : ℝ
  /-- Constant term of the plane. -/
  constY : ℝ
  /-- Slope of left `x`-endpoint as a function of `z`. -/
  aSlope : ℝ
  /-- Intercept of left `x`-endpoint. -/
  aInt : ℝ
  /-- Slope of right `x`-endpoint as a function of `z`. -/
  bSlope : ℝ
  /-- Intercept of right `x`-endpoint. -/
  bInt : ℝ
  /-- Exact plane equation on `parent.plane`. -/
  hplane : ∀ p ∈ parent.plane, p 1 = slopeX * p 0 + slopeZ * p 2 + constY
  /-- Every point on the affine graph lies in `parent.plane`. -/
  hpt_plane : ∀ x z : ℝ, mkPoint3 x (slopeX * x + slopeZ * z + constY) z ∈ parent.plane
  /-- Non-degeneracy of the horizontal slice on the active `z`-range. -/
  hx_lt : ∀ z : ℝ,
    z ∈ (if baseAtTop then Ioc zMin zMax else Ico zMin zMax) →
    aSlope * z + aInt < bSlope * z + bInt
  /-- Every open horizontal-slice point on the active `z`-range lies in `parent.relint`. -/
  hrelint : ∀ z x : ℝ,
    z ∈ (if baseAtTop then Ioc zMin zMax else Ico zMin zMax) →
    x ∈ Ioo (aSlope * z + aInt) (bSlope * z + bInt) →
    mkPoint3 x (slopeX * x + slopeZ * z + constY) z ∈ parent.relint

namespace Subtriangle

/-- Active `z`-range: `(zMin, zMax]` for a lower subtriangle, `[zMin, zMax)` for an upper one. -/
@[expose] def activeZ (f : Subtriangle) : Set ℝ :=
  if f.baseAtTop then Ioc f.zMin f.zMax else Ico f.zMin f.zMax

/-- Left endpoint `x`-coordinate at height `z`. -/
@[expose] def xL (f : Subtriangle) (z : ℝ) : ℝ := f.aSlope * z + f.aInt

theorem xL_eq (f : Subtriangle) (z : ℝ) : f.xL z = f.aSlope * z + f.aInt := rfl

/-- Right endpoint `x`-coordinate at height `z`. -/
@[expose] def xR (f : Subtriangle) (z : ℝ) : ℝ := f.bSlope * z + f.bInt

theorem xR_eq (f : Subtriangle) (z : ℝ) : f.xR z = f.bSlope * z + f.bInt := rfl

/-- `y`-coordinate on the supporting plane of `f` at `(x, z)`. -/
@[expose] def yOf (f : Subtriangle) (x z : ℝ) : ℝ := f.slopeX * x + f.slopeZ * z + f.constY

theorem yOf_eq (f : Subtriangle) (x z : ℝ) :
    f.yOf x z = f.slopeX * x + f.slopeZ * z + f.constY := rfl

/-- 3D point on the supporting plane of `f` at `(x, z)`. -/
@[expose] noncomputable def ptOf (f : Subtriangle) (x z : ℝ) : Point3 :=
  mkPoint3 x (f.yOf x z) z

@[simp] theorem ptOf_zero (f : Subtriangle) (x z : ℝ) : f.ptOf x z 0 = x := by simp [ptOf]
@[simp] theorem ptOf_one (f : Subtriangle) (x z : ℝ) : f.ptOf x z 1 = f.yOf x z := by simp [ptOf]
@[simp] theorem ptOf_two (f : Subtriangle) (x z : ℝ) : f.ptOf x z 2 = z := by simp [ptOf]

theorem Ioo_subset_activeZ (f : Subtriangle) : Ioo f.zMin f.zMax ⊆ f.activeZ := by
  intro z hz
  simp only [activeZ]
  cases f.baseAtTop
  · exact ⟨hz.1.le, hz.2⟩
  · exact ⟨hz.1, hz.2.le⟩

theorem activeZ_subset_Icc (f : Subtriangle) : f.activeZ ⊆ Icc f.zMin f.zMax := by
  intro z hz
  cases hbt : f.baseAtTop <;> simp only [activeZ, hbt, ↓reduceIte, Bool.false_eq_true] at hz
  · exact ⟨hz.1, hz.2.le⟩
  · exact ⟨hz.1.le, hz.2⟩

theorem xL_le_xR_of_mem_Icc (f : Subtriangle) {z : ℝ} (hz : z ∈ Icc f.zMin f.zMax) :
    f.xL z ≤ f.xR z := by
  have hmid : (f.zMin + f.zMax) / 2 ∈ Ioo f.zMin f.zMax :=
    ⟨by linarith [f.hz], by linarith [f.hz]⟩
  have hlt_open : ∀ w ∈ Ioo f.zMin f.zMax, f.xL w < f.xR w :=
    fun w hw => f.hx_lt w (f.Ioo_subset_activeZ hw)
  by_contra hgt; push Not at hgt
  -- Since `xR - xL` is affine, `< 0` at `z ∈ [zMin, zMax]` and `> 0` at `mid` gives a point in
  -- `(zMin, zMax)` where `xR - xL < 0`.
  let d : ℝ → ℝ := fun w => f.xR w - f.xL w
  have hd_aff : ∀ t w₁ w₂, d ((1 - t) * w₁ + t * w₂) = (1 - t) * d w₁ + t * d w₂ := by
    intro t w₁ w₂; simp only [d, xL, xR]; ring
  have hdz : d z < 0 := sub_neg.mpr hgt
  have hdm : 0 < d ((f.zMin + f.zMax) / 2) := sub_pos.mpr (hlt_open _ hmid)
  let t : ℝ := -d z / (2 * (d ((f.zMin + f.zMax) / 2) - d z))
  have hden : 0 < d ((f.zMin + f.zMax) / 2) - d z := by linarith
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  let w : ℝ := (1 - t) * z + t * ((f.zMin + f.zMax) / 2)
  have hw : w ∈ Ioo f.zMin f.zMax := by
    dsimp only [w]
    exact ⟨by nlinarith [hz.1, hmid.1, ht0, ht1], by nlinarith [hz.2, hmid.2, ht0, ht1]⟩
  have hdw : d w < 0 := by
    rw [hd_aff]
    have hcalc : (1 - t) * d z + t * d ((f.zMin + f.zMax) / 2) =
        d z + t * (d ((f.zMin + f.zMax) / 2) - d z) := by ring
    rw [hcalc]
    have hmul : t * (d ((f.zMin + f.zMax) / 2) - d z) = -d z / 2 := by
      dsimp only [t]; field_simp [hden.ne']
    linarith
  linarith [hlt_open w hw]

/-- A point `p` belongs to the open active region of subtriangle `f`. -/
@[expose] def MemOpenActive (f : Subtriangle) (p : Point3) : Prop :=
  p 2 ∈ f.activeZ ∧ p 0 ∈ Ioo (f.xL (p 2)) (f.xR (p 2)) ∧ p 1 = f.yOf (p 0) (p 2)

theorem mem_parent_relint_of_memOpenActive (f : Subtriangle) {p : Point3}
    (hp : f.MemOpenActive p) : p ∈ f.parent.relint := by
  have hpt : p = f.ptOf (p 0) (p 2) :=
    point3_ext (by simp [ptOf]) (by simpa [ptOf] using hp.2.2) (by simp [ptOf])
  rw [hpt]
  exact f.hrelint (p 2) (p 0) hp.1 hp.2.1

end Subtriangle

/-- Sort three vertices of a triangle with pairwise-distinct `z`-coordinates into
`(vLo, vMid, vHi)` with `vLo 2 < vMid 2 < vHi 2`. -/
private noncomputable def sortVertsZ (a b c : Point3) : Point3 × Point3 × Point3 :=
  if a 2 < b 2 then
    if b 2 < c 2 then (a, b, c)
    else if a 2 < c 2 then (a, c, b)
    else (c, a, b)
  else
    if a 2 < c 2 then (b, a, c)
    else if b 2 < c 2 then (b, c, a)
    else (c, b, a)

private lemma sortVertsZ_spec {a b c : Point3}
    (hz : a 2 ≠ b 2 ∧ a 2 ≠ c 2 ∧ b 2 ≠ c 2) :
    let (vLo, vMid, vHi) := sortVertsZ a b c
    vLo 2 < vMid 2 ∧ vMid 2 < vHi 2 ∧
    (∀ p : Point3,
      (∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧ p = u • a + v • b + w • c) ↔
      (∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
        p = u • vLo + v • vMid + w • vHi)) ∧
    ({vLo, vMid, vHi} : Set Point3) = {a, b, c} := by
  rcases hz with ⟨hab, hac, hbc⟩
  unfold sortVertsZ
  split_ifs with h1 h2 h3 h4 h5
  · refine ⟨h1, h2, fun _ => Iff.rfl, rfl⟩
  · refine ⟨h3, lt_of_le_of_ne (not_lt.mp h2) hbc.symm, fun p => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨u, w, v, hu, hw, hv, by linarith, by module⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨u, w, v, hu, hw, hv, by linarith, by module⟩
    · ext x; simp [or_comm]
  · refine ⟨lt_of_le_of_ne (not_lt.mp h3) hac.symm, h1, fun p => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨w, u, v, hw, hu, hv, by linarith, by module⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨v, w, u, hv, hw, hu, by linarith, by module⟩
    · ext x; simp [or_left_comm, or_comm]
  · refine ⟨lt_of_le_of_ne (not_lt.mp h1) hab.symm, h4, fun p => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨v, u, w, hv, hu, hw, by linarith, by module⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨v, u, w, hv, hu, hw, by linarith, by module⟩
    · ext x; simp [or_left_comm]
  · refine ⟨h5, lt_of_le_of_ne (not_lt.mp h4) hac.symm, fun p => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨v, w, u, hv, hw, hu, by linarith, by module⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨w, u, v, hw, hu, hv, by linarith, by module⟩
    · ext x; simp [or_left_comm, or_comm]
  · refine ⟨lt_of_le_of_ne (not_lt.mp h5) hbc.symm,
      lt_of_le_of_ne (not_lt.mp h1) hab.symm, fun p => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨w, v, u, hw, hv, hu, by linarith, by module⟩
    · rintro ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      exact ⟨w, v, u, hw, hv, hu, by linarith, by module⟩
    · ext x; simp [or_left_comm, or_comm]

/-- Split a non-vertical obstacle triangle `T` with distinct vertex `z`-coordinates into its lower
and upper horizontal-base subtriangles (`main.tex:198`). -/
noncomputable def splitTriangle (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    Subtriangle × Subtriangle := by
  let vLo := (sortVertsZ T.a T.b T.c).1
  let vMid := (sortVertsZ T.a T.b T.c).2.1
  let vHi := (sortVertsZ T.a T.b T.c).2.2
  have hspec := sortVertsZ_spec hz
  have hLoMid : vLo 2 < vMid 2 := hspec.1
  have hMidHi : vMid 2 < vHi 2 := hspec.2.1
  have hLoHi : vLo 2 < vHi 2 := hLoMid.trans hMidHi
  have hverts_plane : vLo ∈ T.plane ∧ vMid ∈ T.plane ∧ vHi ∈ T.plane := by
    have hset : ({vLo, vMid, vHi} : Set Point3) = {T.a, T.b, T.c} := hspec.2.2.2
    have hmem : ∀ x ∈ ({vLo, vMid, vHi} : Set Point3), x ∈ T.plane := fun x hx => by
      rw [hset] at hx
      exact T.toSet_subset_plane (subset_convexHull ℝ _ hx)
    exact ⟨hmem vLo (by simp), hmem vMid (by simp), hmem vHi (by simp)⟩
  let slopeX : ℝ := -(T.normal 0 / T.normal 1)
  let slopeZ : ℝ := -(T.normal 2 / T.normal 1)
  let constY : ℝ := inner ℝ T.normal T.a / T.normal 1
  have hplane : ∀ p ∈ T.plane, p 1 = slopeX * p 0 + slopeZ * p 2 + constY := by
    intro p hp
    have h1 : inner ℝ T.normal (p - T.a) = 0 := hp
    rw [inner_sub_right] at h1
    have h2 : inner ℝ T.normal p = inner ℝ T.normal T.a := sub_eq_zero.mp h1
    rw [inner_point3] at h2
    dsimp only [slopeX, slopeZ, constY]
    field_simp [hn1]
    linarith
  have hpt_plane : ∀ x z : ℝ, mkPoint3 x (slopeX * x + slopeZ * z + constY) z ∈ T.plane := by
    intro x z
    rw [ObstacleTriangle.mem_plane_iff, inner_sub_right, inner_point3]
    simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two, slopeX, slopeZ, constY]
    field_simp [hn1]
    ring
  let θ : ℝ := (vMid 2 - vLo 2) / (vHi 2 - vLo 2)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hLoMid) (sub_pos.mpr hLoHi)
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hLoHi)).mpr (by linarith)
  let vSplit : Point3 := (1 - θ) • vLo + θ • vHi
  have hvSplit_z : vSplit 2 = vMid 2 := by
    change (1 - θ) * vLo 2 + θ * vHi 2 = vMid 2
    dsimp only [θ]
    field_simp [(sub_pos.mpr hLoHi).ne']
    ring
  have hvSplit_plane : vSplit ∈ T.plane := by
    have h1 : inner ℝ T.normal (vLo - T.a) = 0 := hverts_plane.1
    have h2 : inner ℝ T.normal (vHi - T.a) = 0 := hverts_plane.2.2
    have hsub : vSplit - T.a = (1 - θ) • (vLo - T.a) + θ • (vHi - T.a) := by
      simp only [vSplit]; module
    rw [ObstacleTriangle.mem_plane_iff, hsub, inner_add_right, inner_smul_right,
      inner_smul_right, h1, h2, mul_zero, mul_zero, add_zero]
  have hvMS_xne : vMid 0 ≠ vSplit 0 := by
    intro hxeq
    have hyeq : vMid 1 = vSplit 1 := by
      rw [hplane vMid hverts_plane.2.1, hplane vSplit hvSplit_plane, hxeq, hvSplit_z]
    have hpeq : vMid = vSplit := point3_ext hxeq hyeq hvSplit_z.symm
    -- Then `vMid = (1 - θ) • vLo + θ • vHi`, making `{T.a, T.b, T.c}` collinear!
    have hrel_zero : cross3 (vMid - vLo) (vHi - vLo) = 0 := by
      have hsub : vMid - vLo = θ • (vHi - vLo) := by rw [hpeq]; simp only [vSplit]; module
      rw [hsub]
      apply point3_ext <;>
        simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] <;> ring
    -- Contradict `T.hnoncol`: `vLo, vMid, vHi` is a permutation of `T.a, T.b, T.c`, so their
    -- cross product equals `± T.normal ≠ 0`.
    have hne_cross : cross3 (vMid - vLo) (vHi - vLo) ≠ 0 := by
      have hset := hspec.2.2.2
      have h1 : T.a ∈ ({vLo, vMid, vHi} : Set Point3) := hset ▸ by simp
      have h2 : T.b ∈ ({vLo, vMid, vHi} : Set Point3) := hset ▸ by simp
      have h3 : T.c ∈ ({vLo, vMid, vHi} : Set Point3) := hset ▸ by simp
      -- Use a direct barycentric check: `(1/3)(vLo + vMid + vHi) = ...` would lie on `[vLo, vHi]`
      -- Wait: if `vMid - vLo = θ • (vHi - vLo)` then every point in `{vLo, vMid, vHi}` lies on
      -- `vLo + ℝ • (vHi - vLo)`, hence `T.a, T.b, T.c` all lie on that line, so
      -- `cross3 (T.b - T.a) (T.c - T.a) = 0`!
      intro h0
      have hline : ∀ x ∈ ({vLo, vMid, vHi} : Set Point3), ∃ s : ℝ, x - vLo = s • (vHi - vLo) := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨θ, by rw [hpeq]; simp only [vSplit]; module⟩
        · exact ⟨1, by simp⟩
      rcases hline T.a h1 with ⟨sa, hsa⟩
      rcases hline T.b h2 with ⟨sb, hsb⟩
      rcases hline T.c h3 with ⟨sc, hsc⟩
      have hba : T.b - T.a = (sb - sa) • (vHi - vLo) := by
        have : T.b - T.a = (T.b - vLo) - (T.a - vLo) := by abel
        rw [this, hsb, hsa]; module
      have hca : T.c - T.a = (sc - sa) • (vHi - vLo) := by
        have : T.c - T.a = (T.c - vLo) - (T.a - vLo) := by abel
        rw [this, hsc, hsa]; module
      apply T.hnoncol
      rw [hba, hca]
      apply point3_ext <;>
        simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply] <;> ring
    exact hne_cross hrel_zero
  let vLeft : Point3 := if vMid 0 < vSplit 0 then vMid else vSplit
  let vRight : Point3 := if vMid 0 < vSplit 0 then vSplit else vMid
  have hvLR : vLeft 0 < vRight 0 := by
    dsimp only [vLeft, vRight]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hvMS_xne.symm
  have hvL_plane : vLeft ∈ T.plane := by
    dsimp only [vLeft]; split_ifs <;> [exact hverts_plane.2.1; exact hvSplit_plane]
  have hvR_plane : vRight ∈ T.plane := by
    dsimp only [vRight]; split_ifs <;> [exact hvSplit_plane; exact hverts_plane.2.1]
  have hvL_z : vLeft 2 = vMid 2 := by
    dsimp only [vLeft]; split_ifs <;> [rfl; exact hvSplit_z]
  have hvR_z : vRight 2 = vMid 2 := by
    dsimp only [vRight]; split_ifs <;> [exact hvSplit_z; rfl]
  -- Lower subtriangle `subLo` on `(vLo 2, vMid 2]`.
  let dLo : ℝ := vMid 2 - vLo 2
  have hdLo : 0 < dLo := sub_pos.mpr hLoMid
  let aSlopeLo : ℝ := (vLeft 0 - vLo 0) / dLo
  let aIntLo : ℝ := vLo 0 - aSlopeLo * vLo 2
  let bSlopeLo : ℝ := (vRight 0 - vLo 0) / dLo
  let bIntLo : ℝ := vLo 0 - bSlopeLo * vLo 2
  let subLo : Subtriangle :=
    { parent := T
      zMin := vLo 2
      zMax := vMid 2
      hz := hLoMid
      baseAtTop := true
      slopeX := slopeX
      slopeZ := slopeZ
      constY := constY
      aSlope := aSlopeLo
      aInt := aIntLo
      bSlope := bSlopeLo
      bInt := bIntLo
      hplane := hplane
      hpt_plane := hpt_plane
      hx_lt := fun z hz => by
        simp only [↓reduceIte, Set.mem_Ioc] at hz
        have hpos : 0 < z - vLo 2 := sub_pos.mpr hz.1
        have hdiff : (bSlopeLo * z + bIntLo) - (aSlopeLo * z + aIntLo) =
            ((z - vLo 2) / dLo) * (vRight 0 - vLeft 0) := by
          dsimp only [aSlopeLo, aIntLo, bSlopeLo, bIntLo]
          field_simp [hdLo.ne']
          ring
        have hmul : 0 < ((z - vLo 2) / dLo) * (vRight 0 - vLeft 0) :=
          mul_pos (div_pos hpos hdLo) (sub_pos.mpr hvLR)
        linarith
      hrelint := fun z x hz hx => by
        simp only [↓reduceIte, Set.mem_Ioc] at hz
        let t : ℝ := (z - vLo 2) / dLo
        have ht0 : 0 < t := div_pos (sub_pos.mpr hz.1) hdLo
        have ht1 : t ≤ 1 := (div_le_one hdLo).mpr (by linarith [hz.2])
        have hxL_eq : aSlopeLo * z + aIntLo = (1 - t) * vLo 0 + t * vLeft 0 := by
          dsimp only [t, aSlopeLo, aIntLo]; field_simp [hdLo.ne']; ring
        have hxR_eq : bSlopeLo * z + bIntLo = (1 - t) * vLo 0 + t * vRight 0 := by
          dsimp only [t, bSlopeLo, bIntLo]; field_simp [hdLo.ne']; ring
        rw [hxL_eq, hxR_eq] at hx
        have hspan : 0 < t * (vRight 0 - vLeft 0) := mul_pos ht0 (sub_pos.mpr hvLR)
        let s : ℝ := (x - ((1 - t) * vLo 0 + t * vLeft 0)) / (t * (vRight 0 - vLeft 0))
        have hs0 : 0 < s := div_pos (sub_pos.mpr hx.1) hspan
        have hs1 : s < 1 := (div_lt_one hspan).mpr (by linarith [hx.2])
        let q : Point3 := (1 - t) • vLo + (t * (1 - s)) • vLeft + (t * s) • vRight
        have hqx : q 0 = x := by
          change (1 - t) * vLo 0 + (t * (1 - s)) * vLeft 0 + (t * s) * vRight 0 = x
          dsimp only [s]; field_simp [hspan.ne']; ring
        have hqz : q 2 = z := by
          change (1 - t) * vLo 2 + (t * (1 - s)) * vLeft 2 + (t * s) * vRight 2 = z
          rw [hvL_z, hvR_z]; dsimp only [t]; field_simp [hdLo.ne']; ring
        have hq_plane : q ∈ T.plane := by
          have hsub : q - T.a = (1 - t) • (vLo - T.a) + (t * (1 - s)) • (vLeft - T.a) +
              (t * s) • (vRight - T.a) := by simp only [q]; module
          rw [ObstacleTriangle.mem_plane_iff, hsub, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hverts_plane.1, hvL_plane, hvR_plane]
          ring
        have hqy : q 1 = slopeX * x + slopeZ * z + constY := by
          rw [hplane q hq_plane, hqx, hqz]
        have hpt_eq : mkPoint3 x (slopeX * x + slopeZ * z + constY) z = q :=
          point3_ext (by simpa using hqx.symm) (by simpa using hqy.symm) (by simpa using hqz.symm)
        rw [hpt_eq, ObstacleTriangle.mem_relint_iff, hspec.2.2.1]
        have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have h1ms : 0 < 1 - s := sub_pos.mpr hs1
        have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
        by_cases hcmp : vMid 0 < vSplit 0
        · have hq' : q = ((1 - t) + (t * s) * (1 - θ)) • vLo + (t * (1 - s)) • vMid +
              (t * s * θ) • vHi := by
            simp only [q, vLeft, vRight, hcmp, ↓reduceIte, vSplit]; module
          exact ⟨(1 - t) + (t * s) * (1 - θ), t * (1 - s), t * s * θ,
            by positivity, by positivity, by positivity, by ring, hq'⟩
        · have hq' : q = ((1 - t) + (t * (1 - s)) * (1 - θ)) • vLo + (t * s) • vMid +
              (t * (1 - s) * θ) • vHi := by
            simp only [q, vLeft, vRight, hcmp, ↓reduceIte, vSplit]; module
          exact ⟨(1 - t) + (t * (1 - s)) * (1 - θ), t * s, t * (1 - s) * θ,
            by positivity, by positivity, by positivity, by ring, hq'⟩ }
  -- Upper subtriangle `subHi` on `[vMid 2, vHi 2)`.
  let dHi : ℝ := vHi 2 - vMid 2
  have hdHi : 0 < dHi := sub_pos.mpr hMidHi
  let aSlopeHi : ℝ := (vHi 0 - vLeft 0) / dHi
  let aIntHi : ℝ := vHi 0 - aSlopeHi * vHi 2
  let bSlopeHi : ℝ := (vHi 0 - vRight 0) / dHi
  let bIntHi : ℝ := vHi 0 - bSlopeHi * vHi 2
  let subHi : Subtriangle :=
    { parent := T
      zMin := vMid 2
      zMax := vHi 2
      hz := hMidHi
      baseAtTop := false
      slopeX := slopeX
      slopeZ := slopeZ
      constY := constY
      aSlope := aSlopeHi
      aInt := aIntHi
      bSlope := bSlopeHi
      bInt := bIntHi
      hplane := hplane
      hpt_plane := hpt_plane
      hx_lt := fun z hz => by
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hz
        have hpos : 0 < vHi 2 - z := sub_pos.mpr hz.2
        have hdiff : (bSlopeHi * z + bIntHi) - (aSlopeHi * z + aIntHi) =
            ((vHi 2 - z) / dHi) * (vRight 0 - vLeft 0) := by
          dsimp only [aSlopeHi, aIntHi, bSlopeHi, bIntHi]
          field_simp [hdHi.ne']
          ring
        have hmul : 0 < ((vHi 2 - z) / dHi) * (vRight 0 - vLeft 0) :=
          mul_pos (div_pos hpos hdHi) (sub_pos.mpr hvLR)
        linarith
      hrelint := fun z x hz hx => by
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hz
        let t : ℝ := (vHi 2 - z) / dHi
        have ht0 : 0 < t := div_pos (sub_pos.mpr hz.2) hdHi
        have ht1 : t ≤ 1 := (div_le_one hdHi).mpr (by linarith [hz.1])
        have hxL_eq : aSlopeHi * z + aIntHi = (1 - t) * vHi 0 + t * vLeft 0 := by
          dsimp only [t, aSlopeHi, aIntHi]; field_simp [hdHi.ne']; ring
        have hxR_eq : bSlopeHi * z + bIntHi = (1 - t) * vHi 0 + t * vRight 0 := by
          dsimp only [t, bSlopeHi, bIntHi]; field_simp [hdHi.ne']; ring
        rw [hxL_eq, hxR_eq] at hx
        have hspan : 0 < t * (vRight 0 - vLeft 0) := mul_pos ht0 (sub_pos.mpr hvLR)
        let s : ℝ := (x - ((1 - t) * vHi 0 + t * vLeft 0)) / (t * (vRight 0 - vLeft 0))
        have hs0 : 0 < s := div_pos (sub_pos.mpr hx.1) hspan
        have hs1 : s < 1 := (div_lt_one hspan).mpr (by linarith [hx.2])
        let q : Point3 := (1 - t) • vHi + (t * (1 - s)) • vLeft + (t * s) • vRight
        have hqx : q 0 = x := by
          change (1 - t) * vHi 0 + (t * (1 - s)) * vLeft 0 + (t * s) * vRight 0 = x
          dsimp only [s]; field_simp [hspan.ne']; ring
        have hqz : q 2 = z := by
          change (1 - t) * vHi 2 + (t * (1 - s)) * vLeft 2 + (t * s) * vRight 2 = z
          rw [hvL_z, hvR_z]; dsimp only [t]; field_simp [hdHi.ne']; ring
        have hq_plane : q ∈ T.plane := by
          have hsub : q - T.a = (1 - t) • (vHi - T.a) + (t * (1 - s)) • (vLeft - T.a) +
              (t * s) • (vRight - T.a) := by simp only [q]; module
          rw [ObstacleTriangle.mem_plane_iff, hsub, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right,
            hverts_plane.2.2, hvL_plane, hvR_plane]
          ring
        have hqy : q 1 = slopeX * x + slopeZ * z + constY := by
          rw [hplane q hq_plane, hqx, hqz]
        have hpt_eq : mkPoint3 x (slopeX * x + slopeZ * z + constY) z = q :=
          point3_ext (by simpa using hqx.symm) (by simpa using hqy.symm) (by simpa using hqz.symm)
        rw [hpt_eq, ObstacleTriangle.mem_relint_iff, hspec.2.2.1]
        have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have h1ms : 0 < 1 - s := sub_pos.mpr hs1
        have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
        by_cases hcmp : vMid 0 < vSplit 0
        · have hq' : q = (t * s * (1 - θ)) • vLo + (t * (1 - s)) • vMid +
              ((1 - t) + t * s * θ) • vHi := by
            simp only [q, vLeft, vRight, hcmp, ↓reduceIte, vSplit]; module
          exact ⟨t * s * (1 - θ), t * (1 - s), (1 - t) + t * s * θ,
            by positivity, by positivity, by positivity, by ring, hq'⟩
        · have hq' : q = (t * (1 - s) * (1 - θ)) • vLo + (t * s) • vMid +
              ((1 - t) + t * (1 - s) * θ) • vHi := by
            simp only [q, vLeft, vRight, hcmp, ↓reduceIte, vSplit]; module
          exact ⟨t * (1 - s) * (1 - θ), t * s, (1 - t) + t * (1 - s) * θ,
            by positivity, by positivity, by positivity, by ring, hq'⟩ }
  exact (subLo, subHi)

@[simp]
theorem splitTriangle_fst_parent (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    (splitTriangle T hz hn1).1.parent = T := by
  simp [splitTriangle]

@[simp]
theorem splitTriangle_snd_parent (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    (splitTriangle T hz hn1).2.parent = T := by
  simp [splitTriangle]

@[simp]
theorem splitTriangle_fst_slopeX (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    (splitTriangle T hz hn1).1.slopeX = -(T.normal 0 / T.normal 1) := by
  simp [splitTriangle]

@[simp]
theorem splitTriangle_snd_slopeX (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    (splitTriangle T hz hn1).2.slopeX = -(T.normal 0 / T.normal 1) := by
  simp [splitTriangle]

theorem splitTriangle_fst_zMax_eq_snd_zMin (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0) :
    (splitTriangle T hz hn1).1.zMax = (splitTriangle T hz hn1).2.zMin := by
  simp [splitTriangle]

/-- Every interior point of `T` belongs to the open active region of one of its two subtriangles. -/
theorem splitTriangle_covers_relint (T : ObstacleTriangle)
    (hz : T.a 2 ≠ T.b 2 ∧ T.a 2 ≠ T.c 2 ∧ T.b 2 ≠ T.c 2) (hn1 : T.normal 1 ≠ 0)
    {p : Point3} (hp : p ∈ T.relint) :
    (splitTriangle T hz hn1).1.MemOpenActive p ∨
    (splitTriangle T hz hn1).2.MemOpenActive p := by
  have hspec := sortVertsZ_spec hz
  let vLo := (sortVertsZ T.a T.b T.c).1
  let vMid := (sortVertsZ T.a T.b T.c).2.1
  let vHi := (sortVertsZ T.a T.b T.c).2.2
  have hLoMid : vLo 2 < vMid 2 := hspec.1
  have hMidHi : vMid 2 < vHi 2 := hspec.2.1
  have hLoHi : vLo 2 < vHi 2 := hLoMid.trans hMidHi
  have hhp : ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      p = u • vLo + v • vMid + w • vHi := hspec.2.2.1 p |>.mp hp
  rcases hhp with ⟨u, v, w, hu, hv, hw, hsum, hp_eq⟩
  let θ : ℝ := (vMid 2 - vLo 2) / (vHi 2 - vLo 2)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hLoMid) (sub_pos.mpr hLoHi)
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr hLoHi)).mpr (by linarith)
  let vSplit : Point3 := (1 - θ) • vLo + θ • vHi
  have hpz : p 2 = u * vLo 2 + v * vMid 2 + w * vHi 2 := by
    rw [hp_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hpx : p 0 = u * vLo 0 + v * vMid 0 + w * vHi 0 := by
    rw [hp_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hp_plane : p ∈ T.plane :=
    T.toSet_subset_plane (T.relint_subset_toSet hp)
  have hy_eq : ∀ f : Subtriangle, f.parent = T →
      f.hplane = f.hplane → p 1 = f.yOf (p 0) (p 2) :=
    fun f hf _ => f.hplane _ (hf.symm ▸ hp_plane)
  by_cases hle : u * vLo 2 + v * vMid 2 + w * vHi 2 ≤ vMid 2
  · left
    let subLo := (splitTriangle T hz hn1).1
    have hu' : u = 1 - v - w := by linarith
    have hgtLo : vLo 2 < u * vLo 2 + v * vMid 2 + w * vHi 2 := by
      rw [hu']; nlinarith
    refine ⟨?_, ?_, hy_eq subLo rfl rfl⟩
    · change p 2 ∈ Ioc (vLo 2) (vMid 2)
      rw [hpz]; exact ⟨hgtLo, hle⟩
    · let dLo : ℝ := vMid 2 - vLo 2
      have hdLo : 0 < dLo := sub_pos.mpr hLoMid
      have hxL_gen : ∀ z : ℝ, subLo.xL z =
          (1 - (z - vLo 2) / dLo) * vLo 0 +
            ((z - vLo 2) / dLo) * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0) := by
        intro z
        dsimp only [subLo, Subtriangle.xL, splitTriangle, dLo]
        change ((if vMid 0 < vSplit 0 then vMid else vSplit) 0 - vLo 0) / (vMid 2 - vLo 2) * z +
          (vLo 0 - ((if vMid 0 < vSplit 0 then vMid else vSplit) 0 - vLo 0) /
            (vMid 2 - vLo 2) * vLo 2) =
          (1 - (z - vLo 2) / (vMid 2 - vLo 2)) * vLo 0 +
            ((z - vLo 2) / (vMid 2 - vLo 2)) * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0)
        split_ifs <;> (field_simp [hdLo.ne']; ring)
      have hxR_gen : ∀ z : ℝ, subLo.xR z =
          (1 - (z - vLo 2) / dLo) * vLo 0 +
            ((z - vLo 2) / dLo) * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0) := by
        intro z
        dsimp only [subLo, Subtriangle.xR, splitTriangle, dLo]
        change ((if vMid 0 < vSplit 0 then vSplit else vMid) 0 - vLo 0) / (vMid 2 - vLo 2) * z +
          (vLo 0 - ((if vMid 0 < vSplit 0 then vSplit else vMid) 0 - vLo 0) /
            (vMid 2 - vLo 2) * vLo 2) =
          (1 - (z - vLo 2) / (vMid 2 - vLo 2)) * vLo 0 +
            ((z - vLo 2) / (vMid 2 - vLo 2)) * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0)
        split_ifs <;> (field_simp [hdLo.ne']; ring)
      have hvMS_ne : vMid 0 ≠ vSplit 0 := by
        intro heq
        have hltMid : subLo.xL (vMid 2) < subLo.xR (vMid 2) :=
          subLo.hx_lt (vMid 2) (by
            change vMid 2 ∈ Ioc (vLo 2) (vMid 2)
            exact ⟨hLoMid, le_rfl⟩)
        rw [hxL_gen, hxR_gen, heq] at hltMid
        exact lt_irrefl _ hltMid
      let t : ℝ := (u * vLo 2 + v * vMid 2 + w * vHi 2 - vLo 2) / dLo
      have ht_eq : t = v + w / θ := by
        dsimp only [t, dLo, θ]
        rw [hu']; field_simp [(sub_pos.mpr hLoHi).ne', hdLo.ne']; ring
      have hdecomp_x : u * vLo 0 + v * vMid 0 + w * vHi 0 =
          (1 - t) * vLo 0 + v * vMid 0 + (w / θ) * vSplit 0 := by
        have hvS0 : vSplit 0 = (1 - θ) * vLo 0 + θ * vHi 0 := rfl
        rw [hvS0, ht_eq, hu']; field_simp [hθ0.ne']; ring
      have hposw : 0 < w / θ := div_pos hw hθ0
      have hmemIoo : u * vLo 0 + v * vMid 0 + w * vHi 0 ∈
          Ioo (subLo.xL (u * vLo 2 + v * vMid 2 + w * vHi 2))
              (subLo.xR (u * vLo 2 + v * vMid 2 + w * vHi 2)) := by
        rw [hxL_gen, hxR_gen]
        change u * vLo 0 + v * vMid 0 + w * vHi 0 ∈
          Ioo ((1 - t) * vLo 0 + t * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0))
              ((1 - t) * vLo 0 + t * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0))
        rw [hdecomp_x, ht_eq]
        split_ifs with hcmp
        · exact ⟨by nlinarith only [hv, hposw, hcmp], by nlinarith only [hv, hposw, hcmp]⟩
        · have hgt : vSplit 0 < vMid 0 := lt_of_le_of_ne (not_lt.mp hcmp) hvMS_ne.symm
          exact ⟨by nlinarith only [hv, hposw, hgt], by nlinarith only [hv, hposw, hgt]⟩
      change p 0 ∈ Ioo (subLo.xL (p 2)) (subLo.xR (p 2))
      rw [hpx, hpz]
      exact hmemIoo
  · right
    push Not at hle
    let subHi := (splitTriangle T hz hn1).2
    have hw' : w = 1 - u - v := by linarith
    refine ⟨?_, ?_, hy_eq subHi rfl rfl⟩
    · change p 2 ∈ Ico (vMid 2) (vHi 2)
      rw [hpz]; exact ⟨hle.le, by rw [hw']; nlinarith⟩
    · let dHi : ℝ := vHi 2 - vMid 2
      have hdHi : 0 < dHi := sub_pos.mpr hMidHi
      have hxL_gen : ∀ z : ℝ, subHi.xL z =
          (1 - (vHi 2 - z) / dHi) * vHi 0 +
            ((vHi 2 - z) / dHi) * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0) := by
        intro z
        dsimp only [subHi, Subtriangle.xL, splitTriangle, dHi]
        change (vHi 0 - (if vMid 0 < vSplit 0 then vMid else vSplit) 0) / (vHi 2 - vMid 2) * z +
          (vHi 0 - (vHi 0 - (if vMid 0 < vSplit 0 then vMid else vSplit) 0) /
            (vHi 2 - vMid 2) * vHi 2) =
          (1 - (vHi 2 - z) / (vHi 2 - vMid 2)) * vHi 0 +
            ((vHi 2 - z) / (vHi 2 - vMid 2)) * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0)
        split_ifs <;> (field_simp [hdHi.ne']; ring)
      have hxR_gen : ∀ z : ℝ, subHi.xR z =
          (1 - (vHi 2 - z) / dHi) * vHi 0 +
            ((vHi 2 - z) / dHi) * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0) := by
        intro z
        dsimp only [subHi, Subtriangle.xR, splitTriangle, dHi]
        change (vHi 0 - (if vMid 0 < vSplit 0 then vSplit else vMid) 0) / (vHi 2 - vMid 2) * z +
          (vHi 0 - (vHi 0 - (if vMid 0 < vSplit 0 then vSplit else vMid) 0) /
            (vHi 2 - vMid 2) * vHi 2) =
          (1 - (vHi 2 - z) / (vHi 2 - vMid 2)) * vHi 0 +
            ((vHi 2 - z) / (vHi 2 - vMid 2)) * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0)
        split_ifs <;> (field_simp [hdHi.ne']; ring)
      have hvMS_ne : vMid 0 ≠ vSplit 0 := by
        intro heq
        have hltMid : subHi.xL (vMid 2) < subHi.xR (vMid 2) :=
          subHi.hx_lt (vMid 2) (by
            change vMid 2 ∈ Ico (vMid 2) (vHi 2)
            exact ⟨le_rfl, hMidHi⟩)
        rw [hxL_gen, hxR_gen, heq] at hltMid
        exact lt_irrefl _ hltMid
      let t : ℝ := (vHi 2 - (u * vLo 2 + v * vMid 2 + w * vHi 2)) / dHi
      have h1mθ : 1 - θ = dHi / (vHi 2 - vLo 2) := by
        dsimp only [θ, dHi]; field_simp [(sub_pos.mpr hLoHi).ne']; ring
      have h1mθ_pos : 0 < 1 - θ := by linarith
      have ht_eq : t = v + u / (1 - θ) := by
        dsimp only [t, dHi]
        rw [hw', h1mθ]; field_simp [(sub_pos.mpr hLoHi).ne', hdHi.ne']; ring
      have hdecomp_x : u * vLo 0 + v * vMid 0 + w * vHi 0 =
          (1 - t) * vHi 0 + v * vMid 0 + (u / (1 - θ)) * vSplit 0 := by
        have hvS0 : vSplit 0 = (1 - θ) * vLo 0 + θ * vHi 0 := rfl
        rw [hvS0, ht_eq, hw']; field_simp [h1mθ_pos.ne']; ring
      have hposu : 0 < u / (1 - θ) := div_pos hu h1mθ_pos
      have hmemIoo : u * vLo 0 + v * vMid 0 + w * vHi 0 ∈
          Ioo (subHi.xL (u * vLo 2 + v * vMid 2 + w * vHi 2))
              (subHi.xR (u * vLo 2 + v * vMid 2 + w * vHi 2)) := by
        rw [hxL_gen, hxR_gen]
        change u * vLo 0 + v * vMid 0 + w * vHi 0 ∈
          Ioo ((1 - t) * vHi 0 + t * (if vMid 0 < vSplit 0 then vMid 0 else vSplit 0))
              ((1 - t) * vHi 0 + t * (if vMid 0 < vSplit 0 then vSplit 0 else vMid 0))
        rw [hdecomp_x, ht_eq]
        split_ifs with hcmp
        · exact ⟨by nlinarith only [hv, hposu, hcmp], by nlinarith only [hv, hposu, hcmp]⟩
        · have hgt : vSplit 0 < vMid 0 := lt_of_le_of_ne (not_lt.mp hcmp) hvMS_ne.symm
          exact ⟨by nlinarith only [hv, hposu, hgt], by nlinarith only [hv, hposu, hgt]⟩
      change p 0 ∈ Ioo (subHi.xL (p 2)) (subHi.xR (p 2))
      rw [hpx, hpz]
      exact hmemIoo

end Subtriangles

section CoveringAndSegments

/-- `x`-coordinate of the intersection `q(z) = ℓ₁(z) ∩ ℓ₂(z)` of the supporting horizontal slice
lines of two subtriangles `f₁, f₂` with `f₁.slopeX ≠ f₂.slopeX`. -/
@[expose] noncomputable def sliceInterX (f₁ f₂ : Subtriangle) (z : ℝ) : ℝ :=
  ((f₂.slopeZ - f₁.slopeZ) * z + (f₂.constY - f₁.constY)) / (f₁.slopeX - f₂.slopeX)

theorem sliceInterX_eq (f₁ f₂ : Subtriangle) (z : ℝ) :
    sliceInterX f₁ f₂ z =
      ((f₂.slopeZ - f₁.slopeZ) * z + (f₂.constY - f₁.constY)) / (f₁.slopeX - f₂.slopeX) := rfl

/-- Constant offset `d₁ = q_x(z) - X₁(z)` for edge direction `w = p₂ - p₁`
(horizontal, `w 2 = 0`). -/
@[expose] noncomputable def coverOffset (f₁ f₂ : Subtriangle) (w : Point3) : ℝ :=
  (w 1 - f₂.slopeX * w 0) / (f₁.slopeX - f₂.slopeX)

theorem coverOffset_eq (f₁ f₂ : Subtriangle) (w : Point3) :
    coverOffset f₁ f₂ w = (w 1 - f₂.slopeX * w 0) / (f₁.slopeX - f₂.slopeX) := rfl

/-- `x`-coordinate `X₁(z)` of `p₁ + v(z)` realizing `(p₁, ℓ₁(z))` and `(p₂, ℓ₂(z))`. -/
@[expose] noncomputable def doubleContactX (f₁ f₂ : Subtriangle) (w : Point3) (z : ℝ) : ℝ :=
  sliceInterX f₁ f₂ z - coverOffset f₁ f₂ w

theorem doubleContactX_eq (f₁ f₂ : Subtriangle) (w : Point3) (z : ℝ) :
    doubleContactX f₁ f₂ w z = sliceInterX f₁ f₂ z - coverOffset f₁ f₂ w := rfl

/-- Slope of `z ↦ doubleContactX f₁ f₂ w z`. -/
@[expose] noncomputable def doubleContactSlope (f₁ f₂ : Subtriangle) : ℝ :=
  (f₂.slopeZ - f₁.slopeZ) / (f₁.slopeX - f₂.slopeX)

/-- Intercept of `z ↦ doubleContactX f₁ f₂ w z`. -/
@[expose] noncomputable def doubleContactIntercept (f₁ f₂ : Subtriangle) (w : Point3) : ℝ :=
  (f₂.constY - f₁.constY) / (f₁.slopeX - f₂.slopeX) - coverOffset f₁ f₂ w

theorem doubleContactX_eq_affine (f₁ f₂ : Subtriangle) (w : Point3) (z : ℝ) :
    doubleContactX f₁ f₂ w z = doubleContactSlope f₁ f₂ * z + doubleContactIntercept f₁ f₂ w := by
  simp only [doubleContactX, sliceInterX, doubleContactSlope, doubleContactIntercept]
  ring

theorem doubleContactX_y_eq {f₁ f₂ : Subtriangle} (hm : f₁.slopeX ≠ f₂.slopeX)
    (w : Point3) (z : ℝ) :
    f₁.yOf (doubleContactX f₁ f₂ w z) z + w 1 =
      f₂.yOf (doubleContactX f₁ f₂ w z + w 0) z := by
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr hm
  simp only [Subtriangle.yOf, doubleContactX, sliceInterX, coverOffset]
  field_simp [hne]
  ring

/-- `x`-coordinate where the ray from `(e, y₁(e, z))` in direction `w` intersects `ℓ₂(z)`. -/
@[expose] noncomputable def rayHitX (f₁ f₂ : Subtriangle) (w : Point3) (e z : ℝ) : ℝ :=
  sliceInterX f₁ f₂ z -
    (coverOffset f₁ f₂ w - w 0) / coverOffset f₁ f₂ w * (sliceInterX f₁ f₂ z - e)

/-- Ray parameter `t` where the ray from `(e, y₁(e, z))` in direction `w` hits `ℓ₂(z)`. -/
@[expose] noncomputable def rayParam (f₁ f₂ : Subtriangle) (w : Point3) (e z : ℝ) : ℝ :=
  (sliceInterX f₁ f₂ z - e) / coverOffset f₁ f₂ w

theorem rayHit_eq {f₁ f₂ : Subtriangle} (hm : f₁.slopeX ≠ f₂.slopeX) {w : Point3}
    (hw₂ : w 1 - f₂.slopeX * w 0 ≠ 0) (e z : ℝ) :
    rayHitX f₁ f₂ w e z = e + rayParam f₁ f₂ w e z * w 0 ∧
    f₂.yOf (rayHitX f₁ f₂ w e z) z = f₁.yOf e z + rayParam f₁ f₂ w e z * w 1 := by
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr hm
  have hd₁ : coverOffset f₁ f₂ w ≠ 0 := div_ne_zero hw₂ hne
  constructor
  · simp only [rayHitX, rayParam]
    field_simp [hd₁]
    ring
  · simp only [Subtriangle.yOf, rayHitX, rayParam, sliceInterX, coverOffset]
    field_simp [hne, hw₂]
    ring

/-- Contact `(p₂, f₂)` **covers** `(p₁, f₁)` **at the right** at height `z` (`main.tex:211`):
`q_x(z) ≥ xR₁(z)`, the ray from `xR₁(z)` in direction `w = p₂ - p₁` has nonnegative parameter
and intersects `[xL₂(z), xR₂(z)]`. -/
@[expose] def CoversRight (f₁ f₂ : Subtriangle) (w : Point3) (z : ℝ) : Prop :=
  z ∈ Icc f₁.zMin f₁.zMax ∧ z ∈ Icc f₂.zMin f₂.zMax ∧
  f₁.xR z ≤ sliceInterX f₁ f₂ z ∧
  0 ≤ rayParam f₁ f₂ w (f₁.xR z) z ∧
  rayHitX f₁ f₂ w (f₁.xR z) z ∈ Icc (f₂.xL z) (f₂.xR z)

/-- Contact `(p₂, f₂)` **covers** `(p₁, f₁)` **at the left** at height `z` (`main.tex:211`). -/
@[expose] def CoversLeft (f₁ f₂ : Subtriangle) (w : Point3) (z : ℝ) : Prop :=
  z ∈ Icc f₁.zMin f₁.zMax ∧ z ∈ Icc f₂.zMin f₂.zMax ∧
  sliceInterX f₁ f₂ z ≤ f₁.xL z ∧
  0 ≤ rayParam f₁ f₂ w (f₁.xL z) z ∧
  rayHitX f₁ f₂ w (f₁.xL z) z ∈ Icc (f₂.xL z) (f₂.xR z)

/-- **Pairwise covering dichotomy** (`main.tex:222`): at any placement realizing two vertex
contacts `(p₁, f₁)` and `(p₂, f₂)` strictly (with `f₁, f₂` having disjoint relative interiors),
either `(p₂, f₂)` covers `(p₁, f₁)` (left or right) or `(p₁, f₁)` covers `(p₂, f₂)` (left or
right). -/
theorem covers_dichotomy {f₁ f₂ : Subtriangle} (hm : f₁.slopeX ≠ f₂.slopeX)
    (hdisj : Disjoint f₁.parent.relint f₂.parent.relint)
    {w : Point3} (hw₁ : w 1 - f₁.slopeX * w 0 ≠ 0) (hw₂ : w 1 - f₂.slopeX * w 0 ≠ 0)
    {z : ℝ} (hz₁ : z ∈ f₁.activeZ) (hz₂ : z ∈ f₂.activeZ)
    (hX₁ : doubleContactX f₁ f₂ w z ∈ Ioo (f₁.xL z) (f₁.xR z))
    (hX₂ : doubleContactX f₁ f₂ w z + w 0 ∈ Ioo (f₂.xL z) (f₂.xR z)) :
    (CoversRight f₁ f₂ w z ∨ CoversLeft f₁ f₂ w z) ∨
    (CoversRight f₂ f₁ (-w) z ∨ CoversLeft f₂ f₁ (-w) z) := by
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr hm
  have hq_symm : sliceInterX f₂ f₁ z = sliceInterX f₁ f₂ z := by
    simp only [sliceInterX]; field_simp [hne, neg_ne_zero.mpr hne]; ring
  set q := sliceInterX f₁ f₂ z
  set d₁ := coverOffset f₁ f₂ w
  set d₂ := d₁ - w 0
  have hd₁_ne : d₁ ≠ 0 := div_ne_zero hw₂ hne
  have hd₂_eq : d₂ = (w 1 - f₁.slopeX * w 0) / (f₁.slopeX - f₂.slopeX) := by
    dsimp only [d₂, d₁, coverOffset]; field_simp [hne]; ring
  have hd₂_ne : d₂ ≠ 0 := hd₂_eq ▸ div_ne_zero hw₁ hne
  have hd₁_symm : coverOffset f₂ f₁ (-w) = d₂ := by
    rw [hd₂_eq]; simp only [coverOffset, PiLp.neg_apply]; field_simp [hne, sub_ne_zero.mpr hm.symm]
    ring
  have hd₂_symm : coverOffset f₂ f₁ (-w) - (-w) 0 = d₁ := by
    rw [hd₁_symm]; simp only [PiLp.neg_apply, d₂]; ring
  have hqX₁ : q - doubleContactX f₁ f₂ w z = d₁ := by simp only [q, d₁, doubleContactX]; ring
  have hqX₂ : q - (doubleContactX f₁ f₂ w z + w 0) = d₂ := by
    simp only [q, d₂, d₁, doubleContactX]; ring
  -- `q` cannot lie simultaneously in `Ioo (f₁.xL z) (f₁.xR z)` and `Ioo (f₂.xL z) (f₂.xR z)`
  -- because `f₁.ptOf q z = f₂.ptOf q z` would lie in `f₁.parent.relint ∩ f₂.parent.relint`.
  have hq_not_both : ¬ (q ∈ Ioo (f₁.xL z) (f₁.xR z) ∧ q ∈ Ioo (f₂.xL z) (f₂.xR z)) := by
    rintro ⟨hq1, hq2⟩
    have hy : f₁.yOf q z = f₂.yOf q z := by
      simp only [Subtriangle.yOf, q, sliceInterX]; field_simp [hne]; ring
    have hpt1 : f₁.ptOf q z ∈ f₁.parent.relint := f₁.hrelint z q hz₁ hq1
    have hpt2 : f₁.ptOf q z ∈ f₂.parent.relint := by
      have hpeq : f₁.ptOf q z = f₂.ptOf q z :=
        point3_ext (by simp [Subtriangle.ptOf]) (by simpa [Subtriangle.ptOf] using hy)
          (by simp [Subtriangle.ptOf])
      rw [hpeq]
      exact f₂.hrelint z q hz₂ hq2
    exact Set.disjoint_left.mp hdisj hpt1 hpt2
  -- Choose the `q`-side endpoint `e₁` of `f₁` and `e₂` of `f₂`, and compare ratios `λ₁, λ₂`.
  let e₁ : ℝ := if 0 < d₁ then f₁.xR z else f₁.xL z
  let e₂ : ℝ := if 0 < d₂ then f₂.xR z else f₂.xL z
  let lam₁ : ℝ := (q - e₁) / d₁
  let lam₂ : ℝ := (q - e₂) / d₂
  have hlam₁_lt : lam₁ < 1 := by
    dsimp only [lam₁, e₁]
    split_ifs with hd
    · rw [div_lt_one hd]; linarith [hX₁.2, hqX₁]
    · have hdn : d₁ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₁_ne
      rw [div_lt_one_of_neg hdn]; linarith [hX₁.1, hqX₁]
  have hlam₂_lt : lam₂ < 1 := by
    dsimp only [lam₂, e₂]
    split_ifs with hd
    · rw [div_lt_one hd]; linarith [hX₂.2, hqX₂]
    · have hdn : d₂ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₂_ne
      rw [div_lt_one_of_neg hdn]; linarith [hX₂.1, hqX₂]
  have hnot_both_neg : ¬ (lam₁ < 0 ∧ lam₂ < 0) := by
    rintro ⟨h1, h2⟩
    apply hq_not_both
    refine ⟨?_, ?_⟩
    · dsimp only [lam₁, e₁] at h1
      split_ifs at h1 with hd
      · have : q - f₁.xR z < 0 := (div_neg_iff.mp h1).elim (fun h => by linarith) (fun h => h.1)
        exact ⟨by linarith [hX₁.1, hqX₁], by linarith⟩
      · have hdn : d₁ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₁_ne
        have : 0 < q - f₁.xL z := (div_neg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith)
        exact ⟨by linarith, by linarith [hX₁.2, hqX₁]⟩
    · dsimp only [lam₂, e₂] at h2
      split_ifs at h2 with hd
      · have : q - f₂.xR z < 0 := (div_neg_iff.mp h2).elim (fun h => by linarith) (fun h => h.1)
        exact ⟨by linarith [hX₂.1, hqX₂], by linarith⟩
      · have hdn : d₂ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₂_ne
        have : 0 < q - f₂.xL z := (div_neg_iff.mp h2).elim (fun h => h.1) (fun h => by linarith)
        exact ⟨by linarith, by linarith [hX₂.2, hqX₂]⟩
  have hz₁c : z ∈ Icc f₁.zMin f₁.zMax := f₁.activeZ_subset_Icc hz₁
  have hz₂c : z ∈ Icc f₂.zMin f₂.zMax := f₂.activeZ_subset_Icc hz₂
  rcases le_total lam₂ lam₁ with h21 | h12
  · left
    have hlam₁_nn : 0 ≤ lam₁ := by
      by_contra hlt; push Not at hlt; exact hnot_both_neg ⟨hlt, by linarith⟩
    have hhit : q - d₂ * lam₁ ∈ Icc (f₂.xL z) (f₂.xR z) := by
      dsimp only [lam₂, e₂] at h21
      by_cases hd : 0 < d₂
      · simp only [hd, ↓reduceIte] at h21
        have h1 : q - f₂.xR z ≤ d₂ * lam₁ := mul_comm lam₁ d₂ ▸ (div_le_iff₀ hd).mp h21
        have h2 : d₂ * lam₁ < d₂ := by nlinarith
        exact ⟨by linarith [hX₂.1, hqX₂], by linarith⟩
      · have hdn : d₂ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₂_ne
        simp only [hd, ↓reduceIte] at h21
        have h1 : d₂ * lam₁ ≤ q - f₂.xL z := by
          have := mul_le_mul_of_nonpos_left h21 hdn.le
          rwa [mul_div_cancel₀ _ hdn.ne] at this
        have h2 : d₂ < d₂ * lam₁ := by nlinarith
        exact ⟨by linarith, by linarith [hX₂.2, hqX₂]⟩
    have hhit_eq : rayHitX f₁ f₂ w e₁ z = q - d₂ * lam₁ := by
      simp only [rayHitX, q, d₁, d₂, lam₁]; field_simp [hd₁_ne]
    by_cases hd : 0 < d₁
    · left
      have he₁ : e₁ = f₁.xR z := by simp [e₁, hd]
      rw [he₁] at hhit_eq
      refine ⟨hz₁c, hz₂c, ?_, ?_, hhit_eq.symm ▸ hhit⟩
      · have : 0 ≤ (q - f₁.xR z) / d₁ := by simpa [lam₁, he₁] using hlam₁_nn
        have := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
        linarith
      · simpa [rayParam, q, d₁, lam₁, he₁] using hlam₁_nn
    · right
      have hdn : d₁ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₁_ne
      have he₁ : e₁ = f₁.xL z := by simp [e₁, hd]
      rw [he₁] at hhit_eq
      refine ⟨hz₁c, hz₂c, ?_, ?_, hhit_eq.symm ▸ hhit⟩
      · have : 0 ≤ (q - f₁.xL z) / d₁ := by simpa [lam₁, he₁] using hlam₁_nn
        have := (div_nonneg_iff.mp this).elim (fun h => by linarith) (fun h => h.1)
        linarith
      · simpa [rayParam, q, d₁, lam₁, he₁] using hlam₁_nn
  · right
    have hlam₂_nn : 0 ≤ lam₂ := by
      by_contra hlt; push Not at hlt; exact hnot_both_neg ⟨by linarith, hlt⟩
    have hhit : q - d₁ * lam₂ ∈ Icc (f₁.xL z) (f₁.xR z) := by
      dsimp only [lam₁, e₁] at h12
      by_cases hd : 0 < d₁
      · simp only [hd, ↓reduceIte] at h12
        have h1 : q - f₁.xR z ≤ d₁ * lam₂ := mul_comm lam₂ d₁ ▸ (div_le_iff₀ hd).mp h12
        have h2 : d₁ * lam₂ < d₁ := by nlinarith
        exact ⟨by linarith [hX₁.1, hqX₁], by linarith⟩
      · have hdn : d₁ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₁_ne
        simp only [hd, ↓reduceIte] at h12
        have h1 : d₁ * lam₂ ≤ q - f₁.xL z := by
          have := mul_le_mul_of_nonpos_left h12 hdn.le
          rwa [mul_div_cancel₀ _ hdn.ne] at this
        have h2 : d₁ < d₁ * lam₂ := by nlinarith
        exact ⟨by linarith, by linarith [hX₁.2, hqX₁]⟩
    have hhit_eq : rayHitX f₂ f₁ (-w) e₂ z = q - d₁ * lam₂ := by
      rw [rayHitX, hq_symm, hd₁_symm]
      dsimp only [q, d₂, lam₂]
      simp only [PiLp.neg_apply]
      field_simp [hd₂_ne]
      ring
    by_cases hd : 0 < d₂
    · left
      have he₂ : e₂ = f₂.xR z := by simp [e₂, hd]
      rw [he₂] at hhit_eq
      refine ⟨hz₂c, hz₁c, ?_, ?_, hhit_eq.symm ▸ hhit⟩
      · rw [hq_symm]
        have : 0 ≤ (q - f₂.xR z) / d₂ := by simpa [lam₂, he₂] using hlam₂_nn
        have := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
        linarith
      · simpa [rayParam, hq_symm, hd₁_symm, q, d₂, lam₂, he₂] using hlam₂_nn
    · right
      have hdn : d₂ < 0 := lt_of_le_of_ne (not_lt.mp hd) hd₂_ne
      have he₂ : e₂ = f₂.xL z := by simp [e₂, hd]
      rw [he₂] at hhit_eq
      refine ⟨hz₂c, hz₁c, ?_, ?_, hhit_eq.symm ▸ hhit⟩
      · rw [hq_symm]
        have : 0 ≤ (q - f₂.xL z) / d₂ := by simpa [lam₂, he₂] using hlam₂_nn
        have := (div_nonneg_iff.mp this).elim (fun h => by linarith) (fun h => h.1)
        linarith
      · simpa [rayParam, hq_symm, hd₁_symm, q, d₂, lam₂, he₂] using hlam₂_nn

/-- **Parametric-plane illegality (right covering)** (`main.tex:235`): if `(p₂, f₂)` covers
`(p₁, f₁)` at the right at height `z ∈ f₂.activeZ` and `(O₁, O₂)` is realizable at `z`, then
every placement `v` realizing `(p₁, f₁)` at height `z` with `(p₁ + v) 0 > doubleContactX f₁ f₂ w z`
is illegal (the robot edge `[p₁ + v, p₂ + v]` crosses `f₂.parent.relint` transversely). -/
theorem illegal_of_coversRight {B : Set Point3} {scene : ObstacleScene}
    {p₁ p₂ : Point3} (hsegB : segment ℝ p₁ p₂ ⊆ B) (hpz : p₁ 2 = 0 ∧ p₂ 2 = 0)
    {f₁ f₂ : Subtriangle} (hf₂ : f₂.parent ∈ scene.allFaces)
    (hm : f₁.slopeX ≠ f₂.slopeX)
    (hw₁ : (p₂ - p₁) 1 - f₁.slopeX * (p₂ - p₁) 0 ≠ 0)
    (hw₂ : (p₂ - p₁) 1 - f₂.slopeX * (p₂ - p₁) 0 ≠ 0)
    (hcross : inner ℝ f₂.parent.normal (p₂ - p₁) ≠ 0)
    {z : ℝ} (hz₂ : z ∈ f₂.activeZ)
    (hcov : CoversRight f₁ f₂ (p₂ - p₁) z)
    (hX₂c : doubleContactX f₁ f₂ (p₂ - p₁) z + (p₂ - p₁) 0 ∈ Icc (f₂.xL z) (f₂.xR z))
    {v : Point3} (hvz : v 2 = z) (hv1 : p₁ + v = f₁.ptOf ((p₁ + v) 0) z)
    (hgt : doubleContactX f₁ f₂ (p₂ - p₁) z < (p₁ + v) 0)
    (hltR : (p₁ + v) 0 < f₁.xR z) :
    ¬ IsFreePlacement B scene v := by
  set w := p₂ - p₁
  set X := (p₁ + v) 0
  set X₁ := doubleContactX f₁ f₂ w z
  set q := sliceInterX f₁ f₂ z
  set d₁ := coverOffset f₁ f₂ w
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr hm
  have hqX₁ : q - X₁ = d₁ := by simp only [q, X₁, d₁, doubleContactX]; ring
  have hq_ge : f₁.xR z ≤ q := hcov.2.2.1
  have hd₁_pos : 0 < d₁ := by linarith
  let t : ℝ := rayParam f₁ f₂ w X z
  have ht0 : 0 < t := div_pos (by linarith) hd₁_pos
  have ht1 : t < 1 := (div_lt_one hd₁_pos).mpr (by linarith)
  let lam : ℝ := (X - X₁) / (f₁.xR z - X₁)
  have hspan : 0 < f₁.xR z - X₁ := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hspan
  have hlam1 : lam < 1 := (div_lt_one hspan).mpr (by linarith)
  let xH : ℝ := rayHitX f₁ f₂ w X z
  have hxH_comb : xH = (1 - lam) * (X₁ + w 0) + lam * rayHitX f₁ f₂ w (f₁.xR z) z := by
    have hd₁_ne' : coverOffset f₁ f₂ w ≠ 0 := hd₁_pos.ne'
    have hspan' : f₁.xR z - (sliceInterX f₁ f₂ z - coverOffset f₁ f₂ w) ≠ 0 := hspan.ne'
    dsimp only [xH, rayHitX, lam, X₁, doubleContactX]
    field_simp [hd₁_ne', hspan']
    ring
  have hxH_ne : rayHitX f₁ f₂ w (f₁.xR z) z ≠ X₁ + w 0 := by
    intro heq
    have hdiff : rayHitX f₁ f₂ w (f₁.xR z) z - (X₁ + w 0) =
        ((w 1 - f₁.slopeX * w 0) / (w 1 - f₂.slopeX * w 0)) * (f₁.xR z - X₁) := by
      simp only [rayHitX, X₁, doubleContactX, coverOffset]
      field_simp [hne, hw₂]
      ring
    rw [heq, sub_self] at hdiff
    have hfrac : (w 1 - f₁.slopeX * w 0) / (w 1 - f₂.slopeX * w 0) ≠ 0 := div_ne_zero hw₁ hw₂
    exact (mul_ne_zero hfrac hspan.ne') hdiff.symm
  have hxH_Ioo : xH ∈ Ioo (f₂.xL z) (f₂.xR z) := by
    rw [hxH_comb]
    rcases lt_or_gt_of_ne hxH_ne with hlt | hgt'
    · exact ⟨by nlinarith [hcov.2.2.2.2.1, hX₂c.1], by nlinarith [hcov.2.2.2.2.2, hX₂c.2]⟩
    · exact ⟨by nlinarith [hcov.2.2.2.2.1, hX₂c.1], by nlinarith [hcov.2.2.2.2.2, hX₂c.2]⟩
  let Q : Point3 := f₂.ptOf xH z
  have hQ_relint : Q ∈ f₂.parent.relint := f₂.hrelint z xH hz₂ hxH_Ioo
  have hhit := rayHit_eq hm hw₂ X z
  have hQ_seg : Q ∈ openSegment ℝ (p₁ + v) (p₂ + v) := by
    rw [openSegment_eq_image']
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    apply point3_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_zero]
      have hw0 : (p₂ + v) 0 - (p₁ + v) 0 = w 0 := by simp [w]
      have hX0 : (p₁ + v) 0 = X := rfl
      rw [show p₂ 0 + v 0 - (p₁ 0 + v 0) = w 0 from hw0,
          show p₁ 0 + v 0 = X from hX0]
      exact hhit.1.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_one]
      have hw1' : p₂ 1 + v 1 - (p₁ 1 + v 1) = w 1 := by simp [w]
      have hy1 : p₁ 1 + v 1 = f₁.yOf X z := by simpa [Subtriangle.ptOf] using congrArg (· 1) hv1
      rw [hw1', hy1]; exact hhit.2.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_two, hpz.1, hpz.2, hvz]
      ring
  rcases ObstacleScene.mem_obstacle_body_of_face hf₂ with ⟨idx, _, hf₂_mem⟩
  have hseg_sub : segment ℝ (p₁ + v) (p₂ + v) ⊆ (· + v) '' B := by
    rw [show segment ℝ (p₁ + v) (p₂ + v) = (· + v) '' segment ℝ p₁ p₂ by
      have := segment_translate_image (𝕜 := ℝ) v p₁ p₂
      simpa [add_comm] using this.symm]
    exact Set.image_mono hsegB
  have hdiff_v : (p₂ + v) - (p₁ + v) = p₂ - p₁ := by abel
  exact not_isFreePlacement_of_segment_crosses_face hf₂_mem hseg_sub hQ_relint hQ_seg
    (hdiff_v ▸ hcross)

/-- **Parametric-plane illegality (left covering)** (`main.tex:235`): symmetric to
`illegal_of_coversRight`, forbidding placements with `(p₁ + v) 0 < doubleContactX f₁ f₂ w z`. -/
theorem illegal_of_coversLeft {B : Set Point3} {scene : ObstacleScene}
    {p₁ p₂ : Point3} (hsegB : segment ℝ p₁ p₂ ⊆ B) (hpz : p₁ 2 = 0 ∧ p₂ 2 = 0)
    {f₁ f₂ : Subtriangle} (hf₂ : f₂.parent ∈ scene.allFaces)
    (hm : f₁.slopeX ≠ f₂.slopeX)
    (hw₁ : (p₂ - p₁) 1 - f₁.slopeX * (p₂ - p₁) 0 ≠ 0)
    (hw₂ : (p₂ - p₁) 1 - f₂.slopeX * (p₂ - p₁) 0 ≠ 0)
    (hcross : inner ℝ f₂.parent.normal (p₂ - p₁) ≠ 0)
    {z : ℝ} (hz₂ : z ∈ f₂.activeZ)
    (hcov : CoversLeft f₁ f₂ (p₂ - p₁) z)
    (hX₂c : doubleContactX f₁ f₂ (p₂ - p₁) z + (p₂ - p₁) 0 ∈ Icc (f₂.xL z) (f₂.xR z))
    {v : Point3} (hvz : v 2 = z) (hv1 : p₁ + v = f₁.ptOf ((p₁ + v) 0) z)
    (hlt : (p₁ + v) 0 < doubleContactX f₁ f₂ (p₂ - p₁) z)
    (hgtL : f₁.xL z < (p₁ + v) 0) :
    ¬ IsFreePlacement B scene v := by
  set w := p₂ - p₁
  set X := (p₁ + v) 0
  set X₁ := doubleContactX f₁ f₂ w z
  set q := sliceInterX f₁ f₂ z
  set d₁ := coverOffset f₁ f₂ w
  have hne : f₁.slopeX - f₂.slopeX ≠ 0 := sub_ne_zero.mpr hm
  have hqX₁ : q - X₁ = d₁ := by simp only [q, X₁, d₁, doubleContactX]; ring
  have hq_le : q ≤ f₁.xL z := hcov.2.2.1
  have hd₁_neg : d₁ < 0 := by linarith
  let t : ℝ := rayParam f₁ f₂ w X z
  have ht0 : 0 < t := div_pos_of_neg_of_neg (by linarith) hd₁_neg
  have ht1 : t < 1 := (div_lt_one_of_neg hd₁_neg).mpr (by linarith)
  let lam : ℝ := (X₁ - X) / (X₁ - f₁.xL z)
  have hspan : 0 < X₁ - f₁.xL z := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) hspan
  have hlam1 : lam < 1 := (div_lt_one hspan).mpr (by linarith)
  let xH : ℝ := rayHitX f₁ f₂ w X z
  have hxH_comb : xH = (1 - lam) * (X₁ + w 0) + lam * rayHitX f₁ f₂ w (f₁.xL z) z := by
    have hd₁_ne' : coverOffset f₁ f₂ w ≠ 0 := hd₁_neg.ne
    have hspan' : sliceInterX f₁ f₂ z - coverOffset f₁ f₂ w - f₁.xL z ≠ 0 := hspan.ne'
    dsimp only [xH, rayHitX, lam, X₁, doubleContactX]
    field_simp [hd₁_ne', hspan']
    ring
  have hxH_ne : rayHitX f₁ f₂ w (f₁.xL z) z ≠ X₁ + w 0 := by
    intro heq
    have hdiff : rayHitX f₁ f₂ w (f₁.xL z) z - (X₁ + w 0) =
        ((w 1 - f₁.slopeX * w 0) / (w 1 - f₂.slopeX * w 0)) * (f₁.xL z - X₁) := by
      simp only [rayHitX, X₁, doubleContactX, coverOffset]
      field_simp [hne, hw₂]
      ring
    rw [heq, sub_self] at hdiff
    have hfrac : (w 1 - f₁.slopeX * w 0) / (w 1 - f₂.slopeX * w 0) ≠ 0 := div_ne_zero hw₁ hw₂
    exact (mul_ne_zero hfrac (by linarith : f₁.xL z - X₁ ≠ 0)) hdiff.symm
  have hxH_Ioo : xH ∈ Ioo (f₂.xL z) (f₂.xR z) := by
    rw [hxH_comb]
    rcases lt_or_gt_of_ne hxH_ne with hlt' | hgt'
    · exact ⟨by nlinarith [hcov.2.2.2.2.1, hX₂c.1], by nlinarith [hcov.2.2.2.2.2, hX₂c.2]⟩
    · exact ⟨by nlinarith [hcov.2.2.2.2.1, hX₂c.1], by nlinarith [hcov.2.2.2.2.2, hX₂c.2]⟩
  let Q : Point3 := f₂.ptOf xH z
  have hQ_relint : Q ∈ f₂.parent.relint := f₂.hrelint z xH hz₂ hxH_Ioo
  have hhit := rayHit_eq hm hw₂ X z
  have hQ_seg : Q ∈ openSegment ℝ (p₁ + v) (p₂ + v) := by
    rw [openSegment_eq_image']
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    apply point3_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_zero]
      have hw0 : p₂ 0 + v 0 - (p₁ 0 + v 0) = w 0 := by simp [w]
      have hX0 : p₁ 0 + v 0 = X := rfl
      rw [hw0, hX0]; exact hhit.1.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_one]
      have hw1' : p₂ 1 + v 1 - (p₁ 1 + v 1) = w 1 := by simp [w]
      have hy1 : p₁ 1 + v 1 = f₁.yOf X z := by simpa [Subtriangle.ptOf] using congrArg (· 1) hv1
      rw [hw1', hy1]; exact hhit.2.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Q,
        Subtriangle.ptOf, mkPoint3_two, hpz.1, hpz.2, hvz]
      ring
  rcases ObstacleScene.mem_obstacle_body_of_face hf₂ with ⟨idx, _, hf₂_mem⟩
  have hseg_sub : segment ℝ (p₁ + v) (p₂ + v) ⊆ (· + v) '' B := by
    rw [show segment ℝ (p₁ + v) (p₂ + v) = (· + v) '' segment ℝ p₁ p₂ by
      have := segment_translate_image (𝕜 := ℝ) v p₁ p₂
      simpa [add_comm] using this.symm]
    exact Set.image_mono hsegB
  have hdiff_v : (p₂ + v) - (p₁ + v) = p₂ - p₁ := by abel
  exact not_isFreePlacement_of_segment_crosses_face hf₂_mem hseg_sub hQ_relint hQ_seg
    (hdiff_v ▸ hcross)

/-- Any nonempty closed convex subset of a compact real interval `Icc a b` equals
`Icc (sInf S) (sSup S)`. -/
theorem closed_convex_subset_Icc_eq_Icc {a b : ℝ} {S : Set ℝ}
    (hne : S.Nonempty) (hsub : S ⊆ Icc a b) (hcl : IsClosed S) (hcvx : Convex ℝ S) :
    S = Icc (sInf S) (sSup S) := by
  have hbddB : BddBelow S := ⟨a, fun _ hx => (hsub hx).1⟩
  have hbddA : BddAbove S := ⟨b, fun _ hx => (hsub hx).2⟩
  have hinf_mem : sInf S ∈ S := hcl.csInf_mem hne hbddB
  have hsup_mem : sSup S ∈ S := hcl.csSup_mem hne hbddA
  refine Subset.antisymm (fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩) fun x hx => ?_
  exact hcvx.ordConnected.out hinf_mem hsup_mem hx

/-- Any affine half-line `{z : ℝ | α * z + β ≤ 0}` is closed and convex. -/
theorem isClosed_convex_affine_le (α β : ℝ) :
    IsClosed {z : ℝ | α * z + β ≤ 0} ∧ Convex ℝ {z : ℝ | α * z + β ≤ 0} := by
  refine ⟨isClosed_le ((continuous_const.mul continuous_id).add continuous_const) continuous_const,
    fun x hx y hy a b ha hb hab => ?_⟩
  simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
  have hlin : α * (a * x + b * y) + β = a * (α * x + β) + b * (α * y + β) := by
    have : β = a * β + b * β := by linear_combination -β * hab
    linarith
  rw [hlin]
  nlinarith

/-- The `z`-domain on which `(p₂, f₂)` covers `(p₁, f₁)` on side `isRight` and the double contact
is realizable. -/
@[expose] def coveringDom (isRight : Bool) (f₁ f₂ : Subtriangle) (w : Point3) : Set ℝ :=
  {z | (if isRight then CoversRight f₁ f₂ w z else CoversLeft f₁ f₂ w z) ∧
    doubleContactX f₁ f₂ w z ∈ Icc (f₁.xL z) (f₁.xR z) ∧
    doubleContactX f₁ f₂ w z + w 0 ∈ Icc (f₂.xL z) (f₂.xR z)}

theorem coveringDom_isClosed_convex (isRight : Bool) (f₁ f₂ : Subtriangle) (w : Point3) :
    IsClosed (coveringDom isRight f₁ f₂ w) ∧ Convex ℝ (coveringDom isRight f₁ f₂ w) := by
  -- Every inequality in `coveringDom` is affine in `z`!
  have haff : ∀ (α β : ℝ), IsClosed {z : ℝ | α * z + β ≤ 0} ∧ Convex ℝ {z : ℝ | α * z + β ≤ 0} :=
    isClosed_convex_affine_le
  have hlin_le : ∀ (a₁ b₁ a₂ b₂ : ℝ),
      IsClosed {z : ℝ | a₁ * z + b₁ ≤ a₂ * z + b₂} ∧
      Convex ℝ {z : ℝ | a₁ * z + b₁ ≤ a₂ * z + b₂} := by
    intro a₁ b₁ a₂ b₂
    have heq : {z : ℝ | a₁ * z + b₁ ≤ a₂ * z + b₂} = {z : ℝ | (a₁ - a₂) * z + (b₁ - b₂) ≤ 0} := by
      ext z; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq]; exact haff (a₁ - a₂) (b₁ - b₂)
  have hInter : ∀ {A B : Set ℝ}, (IsClosed A ∧ Convex ℝ A) → (IsClosed B ∧ Convex ℝ B) →
      IsClosed (A ∩ B) ∧ Convex ℝ (A ∩ B) :=
    fun hA hB => ⟨hA.1.inter hB.1, hA.2.inter hB.2⟩
  -- Rewrite every linear term explicitly as `c * z + d`.
  have hIcc_aff : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
      IsClosed {z : ℝ | a₂ * z + b₂ ∈ Icc (a₁ * z + b₁) (a₃ * z + b₃)} ∧
      Convex ℝ {z : ℝ | a₂ * z + b₂ ∈ Icc (a₁ * z + b₁) (a₃ * z + b₃)} := by
    intro a₁ b₁ a₂ b₂ a₃ b₃
    exact hInter (hlin_le a₁ b₁ a₂ b₂) (hlin_le a₂ b₂ a₃ b₃)
  -- Express `sliceInterX`, `rayParam`, `rayHitX`, `doubleContactX` as affine functions of `z`.
  let sQ := (f₂.slopeZ - f₁.slopeZ) / (f₁.slopeX - f₂.slopeX)
  let cQ := (f₂.constY - f₁.constY) / (f₁.slopeX - f₂.slopeX)
  have hQ : ∀ z, sliceInterX f₁ f₂ z = sQ * z + cQ := fun z => by
    simp only [sliceInterX, sQ, cQ]; ring
  let d₁ := coverOffset f₁ f₂ w
  let r := (d₁ - w 0) / d₁
  have hX1 : ∀ z, doubleContactX f₁ f₂ w z = sQ * z + (cQ - d₁) := fun z => by
    rw [doubleContactX, hQ]; ring
  have hX2 : ∀ z, doubleContactX f₁ f₂ w z + w 0 = sQ * z + (cQ - d₁ + w 0) := fun z => by
    rw [hX1]; ring
  have hI1 : IsClosed (Icc f₁.zMin f₁.zMax) ∧ Convex ℝ (Icc f₁.zMin f₁.zMax) :=
    ⟨isClosed_Icc, convex_Icc _ _⟩
  have hI2 : IsClosed (Icc f₂.zMin f₂.zMax) ∧ Convex ℝ (Icc f₂.zMin f₂.zMax) :=
    ⟨isClosed_Icc, convex_Icc _ _⟩
  have hC1 : IsClosed {z | doubleContactX f₁ f₂ w z ∈ Icc (f₁.xL z) (f₁.xR z)} ∧
      Convex ℝ {z | doubleContactX f₁ f₂ w z ∈ Icc (f₁.xL z) (f₁.xR z)} := by
    have hEq : {z | doubleContactX f₁ f₂ w z ∈ Icc (f₁.xL z) (f₁.xR z)} =
        {z | sQ * z + (cQ - d₁) ∈ Icc (f₁.aSlope * z + f₁.aInt) (f₁.bSlope * z + f₁.bInt)} := by
      ext z; simp only [mem_ofPred_eq, Subtriangle.xL, Subtriangle.xR, hX1]
    rw [hEq]
    exact hIcc_aff f₁.aSlope f₁.aInt sQ (cQ - d₁) f₁.bSlope f₁.bInt
  have hC2 : IsClosed {z | doubleContactX f₁ f₂ w z + w 0 ∈ Icc (f₂.xL z) (f₂.xR z)} ∧
      Convex ℝ {z | doubleContactX f₁ f₂ w z + w 0 ∈ Icc (f₂.xL z) (f₂.xR z)} := by
    have hEq : {z | doubleContactX f₁ f₂ w z + w 0 ∈ Icc (f₂.xL z) (f₂.xR z)} =
        {z | sQ * z + (cQ - d₁ + w 0) ∈
          Icc (f₂.aSlope * z + f₂.aInt) (f₂.bSlope * z + f₂.bInt)} := by
      ext z; simp only [mem_ofPred_eq, Subtriangle.xL, Subtriangle.xR, hX2]
    rw [hEq]
    exact hIcc_aff f₂.aSlope f₂.aInt sQ (cQ - d₁ + w 0) f₂.bSlope f₂.bInt
  cases isRight
  · -- Left covering
    have hqL : IsClosed {z | sliceInterX f₁ f₂ z ≤ f₁.xL z} ∧
        Convex ℝ {z | sliceInterX f₁ f₂ z ≤ f₁.xL z} := by
      have hEq : {z | sliceInterX f₁ f₂ z ≤ f₁.xL z} =
          {z | sQ * z + cQ ≤ f₁.aSlope * z + f₁.aInt} := by
        ext z; simp only [mem_ofPred_eq, Subtriangle.xL, hQ]
      rw [hEq]
      exact hlin_le sQ cQ f₁.aSlope f₁.aInt
    have htL : IsClosed {z | 0 ≤ rayParam f₁ f₂ w (f₁.xL z) z} ∧
        Convex ℝ {z | 0 ≤ rayParam f₁ f₂ w (f₁.xL z) z} := by
      have hEq : {z | 0 ≤ rayParam f₁ f₂ w (f₁.xL z) z} =
          {z | 0 * z + 0 ≤ (sQ - f₁.aSlope) / d₁ * z + (cQ - f₁.aInt) / d₁} := by
        ext z; simp only [mem_ofPred_eq, rayParam, Subtriangle.xL, hQ, d₁]
        ring_nf
      rw [hEq]
      exact hlin_le 0 0 ((sQ - f₁.aSlope) / d₁) ((cQ - f₁.aInt) / d₁)
    have hhL : IsClosed {z | rayHitX f₁ f₂ w (f₁.xL z) z ∈ Icc (f₂.xL z) (f₂.xR z)} ∧
        Convex ℝ {z | rayHitX f₁ f₂ w (f₁.xL z) z ∈ Icc (f₂.xL z) (f₂.xR z)} := by
      have hEq : {z | rayHitX f₁ f₂ w (f₁.xL z) z ∈ Icc (f₂.xL z) (f₂.xR z)} =
          {z | (sQ - r * (sQ - f₁.aSlope)) * z + (cQ - r * (cQ - f₁.aInt)) ∈
            Icc (f₂.aSlope * z + f₂.aInt) (f₂.bSlope * z + f₂.bInt)} := by
        ext z; simp only [mem_ofPred_eq, rayHitX, Subtriangle.xL, Subtriangle.xR, hQ, r, d₁]
        ring_nf
      rw [hEq]
      exact hIcc_aff f₂.aSlope f₂.aInt (sQ - r * (sQ - f₁.aSlope)) (cQ - r * (cQ - f₁.aInt))
        f₂.bSlope f₂.bInt
    have hcov : IsClosed {z | CoversLeft f₁ f₂ w z} ∧ Convex ℝ {z | CoversLeft f₁ f₂ w z} :=
      hInter hI1 (hInter hI2 (hInter hqL (hInter htL hhL)))
    exact hInter hcov (hInter hC1 hC2)
  · -- Right covering
    have hqR : IsClosed {z | f₁.xR z ≤ sliceInterX f₁ f₂ z} ∧
        Convex ℝ {z | f₁.xR z ≤ sliceInterX f₁ f₂ z} := by
      have hEq : {z | f₁.xR z ≤ sliceInterX f₁ f₂ z} =
          {z | f₁.bSlope * z + f₁.bInt ≤ sQ * z + cQ} := by
        ext z; simp only [mem_ofPred_eq, Subtriangle.xR, hQ]
      rw [hEq]
      exact hlin_le f₁.bSlope f₁.bInt sQ cQ
    have htR : IsClosed {z | 0 ≤ rayParam f₁ f₂ w (f₁.xR z) z} ∧
        Convex ℝ {z | 0 ≤ rayParam f₁ f₂ w (f₁.xR z) z} := by
      have hEq : {z | 0 ≤ rayParam f₁ f₂ w (f₁.xR z) z} =
          {z | 0 * z + 0 ≤ (sQ - f₁.bSlope) / d₁ * z + (cQ - f₁.bInt) / d₁} := by
        ext z; simp only [mem_ofPred_eq, rayParam, Subtriangle.xR, hQ, d₁]
        ring_nf
      rw [hEq]
      exact hlin_le 0 0 ((sQ - f₁.bSlope) / d₁) ((cQ - f₁.bInt) / d₁)
    have hhR : IsClosed {z | rayHitX f₁ f₂ w (f₁.xR z) z ∈ Icc (f₂.xL z) (f₂.xR z)} ∧
        Convex ℝ {z | rayHitX f₁ f₂ w (f₁.xR z) z ∈ Icc (f₂.xL z) (f₂.xR z)} := by
      have hEq : {z | rayHitX f₁ f₂ w (f₁.xR z) z ∈ Icc (f₂.xL z) (f₂.xR z)} =
          {z | (sQ - r * (sQ - f₁.bSlope)) * z + (cQ - r * (cQ - f₁.bInt)) ∈
            Icc (f₂.aSlope * z + f₂.aInt) (f₂.bSlope * z + f₂.bInt)} := by
        ext z; simp only [mem_ofPred_eq, rayHitX, Subtriangle.xL, Subtriangle.xR, hQ, r, d₁]
        ring_nf
      rw [hEq]
      exact hIcc_aff f₂.aSlope f₂.aInt (sQ - r * (sQ - f₁.bSlope)) (cQ - r * (cQ - f₁.bInt))
        f₂.bSlope f₂.bInt
    have hcov : IsClosed {z | CoversRight f₁ f₂ w z} ∧ Convex ℝ {z | CoversRight f₁ f₂ w z} :=
      hInter hI1 (hInter hI2 (hInter hqR (hInter htR hhR)))
    exact hInter hcov (hInter hC1 hC2)

/-- Extract the parametric-plane `NonverticalSegment` for `(f₁, f₂, w, isRight)` whenever its
covering domain is non-degenerate (`sInf < sSup`). -/
noncomputable def coveringSeg (isRight : Bool) (f₁ f₂ : Subtriangle) (w : Point3) :
    Option NonverticalSegment := by
  classical
  let D := coveringDom isRight f₁ f₂ w
  exact if h : D.Nonempty ∧ sInf D < sSup D then
    some
      { xLeft := sInf D
        xRight := sSup D
        slope := doubleContactSlope f₁ f₂
        intercept := doubleContactIntercept f₁ f₂ w
        hx := h.2 }
  else none

theorem coveringSeg_some_of_not_subsingleton {isRight : Bool} {f₁ f₂ : Subtriangle} {w : Point3}
    (hne : (coveringDom isRight f₁ f₂ w).Nonempty)
    (hnsub : ¬ (coveringDom isRight f₁ f₂ w).Subsingleton) :
    ∃ seg : NonverticalSegment, coveringSeg isRight f₁ f₂ w = some seg ∧
      Icc seg.xLeft seg.xRight = coveringDom isRight f₁ f₂ w ∧
      ∀ z, seg.eval z = doubleContactX f₁ f₂ w z := by
  classical
  let D := coveringDom isRight f₁ f₂ w
  have hsub : D ⊆ Icc f₁.zMin f₁.zMax := fun z hz => by
    cases isRight <;> exact hz.1.1
  have hcl_cvx := coveringDom_isClosed_convex isRight f₁ f₂ w
  have hDeq : D = Icc (sInf D) (sSup D) :=
    closed_convex_subset_Icc_eq_Icc hne hsub hcl_cvx.1 hcl_cvx.2
  have hlt : sInf D < sSup D := by
    by_contra hle; push Not at hle
    apply hnsub
    intro x hx y hy
    have hx' : x ∈ Icc (sInf D) (sSup D) := hDeq ▸ hx
    have hy' : y ∈ Icc (sInf D) (sSup D) := hDeq ▸ hy
    linarith [hx'.1, hx'.2, hy'.1, hy'.2]
  refine ⟨⟨sInf D, sSup D, doubleContactSlope f₁ f₂, doubleContactIntercept f₁ f₂ w, hlt⟩, ?_,
    hDeq.symm, fun z => (doubleContactX_eq_affine f₁ f₂ w z).symm⟩
  simp only [coveringSeg, D, hne, hlt, and_self, ↓reduceDIte]

/-- If `coveringSeg` produces `some seg`, then `coveringDom` is not a subsingleton. -/
theorem not_subsingleton_of_coveringSeg_eq_some {isRight : Bool} {f₁ f₂ : Subtriangle}
    {w : Point3} {seg : NonverticalSegment} (hcs : coveringSeg isRight f₁ f₂ w = some seg) :
    ¬ (coveringDom isRight f₁ f₂ w).Subsingleton := by
  classical
  simp only [coveringSeg] at hcs
  split_ifs at hcs with hlt
  intro hss
  have hsub : coveringDom isRight f₁ f₂ w ⊆ Icc f₁.zMin f₁.zMax := fun z hz => by
    cases isRight <;> exact hz.1.1
  have hcl := coveringDom_isClosed_convex isRight f₁ f₂ w
  set D := coveringDom isRight f₁ f₂ w
  have hDeq : D = Icc (sInf D) (sSup D) := closed_convex_subset_Icc_eq_Icc hlt.1 hsub hcl.1 hcl.2
  have h1 : sInf D ∈ D := (Set.ext_iff.mp hDeq (sInf D)).mpr ⟨le_rfl, hlt.2.le⟩
  have h2 : sSup D ∈ D := (Set.ext_iff.mp hDeq (sSup D)).mpr ⟨hlt.2.le, le_rfl⟩
  have heq := hss h1 h2
  linarith [hlt.2]

end CoveringAndSegments

section GeneralPositionAndHelpers

/-- General-position assumptions between a triangular robot `B` and an obstacle scene `scene`
needed for Section 4 (`main.tex:119, 198`). Every field is implied by `InGeneralPosition` when
`B` is viewed as a `ConvexPolyhedralRobot`. -/
structure TriangularGeneralPosition (B : TriangularRobot) (scene : ObstacleScene) : Prop where
  /-- No obstacle face is parallel to an edge of `B`. -/
  face_not_parallel_edge : ∀ T ∈ scene.allFaces,
    inner ℝ T.normal (B.p₁ - B.p₀) ≠ 0 ∧
    inner ℝ T.normal (B.p₂ - B.p₀) ≠ 0 ∧
    inner ℝ T.normal (B.p₂ - B.p₁) ≠ 0
  /-- No obstacle face is parallel to the plane of `B`. -/
  face_not_parallel_plane : ∀ T ∈ scene.allFaces, cross3 T.normal B.normal ≠ 0
  /-- Distinct obstacle faces have non-parallel slices in planes parallel to `B`. -/
  distinct_face_slices_nonparallel : ∀ T₁ ∈ scene.allFaces, ∀ T₂ ∈ scene.allFaces,
    T₁ ≠ T₂ → det3 T₁.normal T₂.normal B.normal ≠ 0
  /-- Vertices of each obstacle face have distinct heights perpendicular to `B`. -/
  face_verts_distinct_height : ∀ T ∈ scene.allFaces,
    inner ℝ B.normal T.a ≠ inner ℝ B.normal T.b ∧
    inner ℝ B.normal T.a ≠ inner ℝ B.normal T.c ∧
    inner ℝ B.normal T.b ≠ inner ℝ B.normal T.c
  /-- Three distinct obstacle faces touching the three vertices of `B` determine at most one
  placement `v`. -/
  three_vertex_unique : ∀ T₀ ∈ scene.allFaces, ∀ T₁ ∈ scene.allFaces, ∀ T₂ ∈ scene.allFaces,
    T₀ ≠ T₁ → T₀ ≠ T₂ → T₁ ≠ T₂ →
    {v : Point3 | B.p₀ + v ∈ T₀.toSet ∧ B.p₁ + v ∈ T₁.toSet ∧ B.p₂ + v ∈ T₂.toSet}.Subsingleton

/-- The set of free placements of a triangular robot `B` making three simultaneous vertex
contacts with three distinct obstacle faces (`main.tex:187–189`). -/
@[expose] def TriangularTripleVertexPlacements (B : TriangularRobot) (scene : ObstacleScene) :
    Set Point3 :=
  {v | IsFreePlacement B.body scene v ∧
    ∃ T₀ ∈ scene.allFaces, ∃ T₁ ∈ scene.allFaces, ∃ T₂ ∈ scene.allFaces,
      T₀ ≠ T₁ ∧ T₀ ≠ T₂ ∧ T₁ ≠ T₂ ∧
      B.p₀ + v ∈ T₀.relint ∧ B.p₁ + v ∈ T₁.relint ∧ B.p₂ + v ∈ T₂.relint}

/-- An affine function nonnegative at both endpoints of `[a, b]` and strictly positive at some
point `t₀ : ℝ` is strictly positive on the entire open interval `(a, b)`. -/
theorem affine_pos_on_Ioo {α β a b t₀ : ℝ} (ha : 0 ≤ α * a + β) (hb : 0 ≤ α * b + β)
    (hpos : 0 < α * t₀ + β) {t : ℝ} (ht : t ∈ Ioo a b) :
    0 < α * t + β := by
  have hab : a < b := ht.1.trans ht.2
  have hspan : 0 < b - a := sub_pos.mpr hab
  let lam : ℝ := (t - a) / (b - a)
  have hlam0 : 0 < lam := div_pos (sub_pos.mpr ht.1) hspan
  have hlam1 : lam < 1 := (div_lt_one hspan).mpr (by linarith [ht.2])
  have heq : α * t + β = (1 - lam) * (α * a + β) + lam * (α * b + β) := by
    dsimp only [lam]; field_simp [hspan.ne']; ring
  rw [heq]
  by_cases ha0 : α * a + β = 0
  · by_cases hb0 : α * b + β = 0
    · let lam₀ : ℝ := (t₀ - a) / (b - a)
      have heq₀ : α * t₀ + β = (1 - lam₀) * (α * a + β) + lam₀ * (α * b + β) := by
        dsimp only [lam₀]; field_simp [hspan.ne']; ring
      rw [ha0, hb0, mul_zero, mul_zero, add_zero] at heq₀
      linarith
    · have hbpos : 0 < α * b + β := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith
  · have hapos : 0 < α * a + β := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

/-- Finite-union cardinality bound for a family of sets indexed by `I : Finset ι` with uniform
bound `M`. -/
theorem ncard_biUnion_finset_le {α ι : Type*} (I : Finset ι) (F : ι → Set α) (M : ℕ)
    (hfin : ∀ i ∈ I, (F i).Finite) (hcard : ∀ i ∈ I, (F i).ncard ≤ M) :
    (⋃ i ∈ (I : Set ι), F i).Finite ∧ (⋃ i ∈ (I : Set ι), F i).ncard ≤ I.card * M := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfin_a : (F a).Finite := hfin a (Finset.mem_insert_self a s)
    have hcard_a : (F a).ncard ≤ M := hcard a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      (fun i hi => hcard i (Finset.mem_insert_of_mem hi))
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
        F a ∪ ⋃ i ∈ (s : Set ι), F i := by
      ext x; simp
    rw [hEq, Finset.card_insert_of_notMem ha]
    refine ⟨hfin_a.union hih.1, ?_⟩
    have hu := Set.ncard_union_le (F a) (⋃ i ∈ (s : Set ι), F i)
    calc (F a ∪ ⋃ i ∈ (s : Set ι), F i).ncard
        ≤ (F a).ncard + (⋃ i ∈ (s : Set ι), F i).ncard := hu
      _ ≤ M + s.card * M := Nat.add_le_add hcard_a hih.2
      _ = (s.card + 1) * M := by ring

end GeneralPositionAndHelpers

end Papers.arxiv_2510_22386
