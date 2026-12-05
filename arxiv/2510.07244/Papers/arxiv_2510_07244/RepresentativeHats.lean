module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07244.HatReductions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representative Hats, Pointed Encoding Triples, and Necessary Conditions

This module formalizes Sections 3.2, 3.3, and 4 (Proposition `P:necconds` and non-sufficiency) for
`arXiv:2510.07244` under standard Lean axioms:

1. **Representative hats (`T:reprhats` / `[MR25]` Thm. 4.13 and 6-permutation remark)**:
   `exists_repHat_of_dyadicTriangle_perm`, `exists_repHat_of_dyadicTriangle`, and
   `six_perm_repHats`.
2. **Pointed representative hats and encoding triples (`C:nonisomhats` / `[MR25]` Cor. 5.3 and
   `T:charactdyadtrs`)**: `IsPointedOrientedIso`, `pointedRepHat_iso_iff`,
   `existsUnique_encodingTriple_of_repParams`, `card_encodingTriples`, `encodingTriple`, and
   `pointedOrientedIso_iff_encodingTriple_eq`.
3. **Necessary conditions (`P:necconds`) and non-sufficiency counterexamples**:
   `prop_necconds`, `not_iso_of_eq_boundaryType`, `not_iso_of_eq_triangleArea`, and
   `not_iso_of_eq_boundaryType_and_area`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 3.2 (`\label{T:reprhats}`, L247–254: `[MR25]` Thm. 4.13 and 6 vertex permutations).
- Section 3.3 (`\label{C:nonisomhats}`, L263–266: `[MR25]` Cor. 5.3; `\label{T:charactdyadtrs}`,
  L271–273).
- Section 4 (`\label{P:necconds}`, L299–313: `[MR25]` §§3–5 necessary conditions and
  non-sufficiency).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Representative Hats (`T:reprhats`) and Six Vertex Permutations -/

/-- Vertex-order-preserving representative hat reduction for a dyadic triangle `t` and vertex
permutation `σ`: `φ` maps `t.points (σ v)` to `hatVertices i j m v` for each `v : Fin 3`. -/
theorem exists_repHat_of_dyadicTriangle_perm (t : DyadicTriangle) (σ : Equiv.Perm (Fin 3)) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsRepParams i j m ∧
      ∃ φ : CBModeIso (convex_dyadicTriangleSet t)
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm)),
        ∀ v : Fin 3, (φ ⟨t.points (σ v), point_mem_dyadicTriangleSet t (σ v)⟩).1 =
          hatVertices i j m v := by
  obtain ⟨i', j', m', hj', hm', Φ₁, hΦ₁_pts, hΦ₁_im⟩ :=
    exists_hatTriangle_of_dyadicTriangle t σ
  obtain ⟨i, j, m, hj, hm, hrep, Φ₂, hΦ₂_pts, hΦ₂_im⟩ :=
    exists_repHat_of_hatTriangle i' hj' hm'
  let Φ := Φ₁.trans Φ₂
  have hΦ_im : Φ '' dyadicTriangleSet t = dyadicTriangleSet (hatTriangle i j m hj hm) := by
    rw [AffineEquiv.coe_trans, Set.image_comp, hΦ₁_im, hΦ₂_im]
  refine ⟨i, j, m, hj, hm, hrep,
    cbModeIsoOfAffine (convex_dyadicTriangleSet t)
      (convex_dyadicTriangleSet (hatTriangle i j m hj hm)) Φ hΦ_im, fun v ↦ ?_⟩
  rw [cbModeIsoOfAffine_coe]
  change Φ₂ (Φ₁ (t.points (σ v))) = hatVertices i j m v
  rw [hΦ₁_pts v, hΦ₂_pts v]

/-- Theorem `T:reprhats` (`[MR25]` Thm. 4.13): every dyadic triangle is isomorphic as a
$\mathcal{CB}$-mode to a representative hat `hatTriangle i j m hj hm` (`IsRepParams i j m`). -/
theorem exists_repHat_of_dyadicTriangle (t : DyadicTriangle) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsRepParams i j m ∧
      Nonempty (CBModeIso (convex_dyadicTriangleSet t)
        (convex_dyadicTriangleSet (hatTriangle i j m hj hm))) := by
  obtain ⟨i, j, m, hj, hm, hrep, φ, _⟩ := exists_repHat_of_dyadicTriangle_perm t 1
  exact ⟨i, j, m, hj, hm, hrep, ⟨φ⟩⟩

private lemma det_sign_of_clockwise (t₁ t₂ : DyadicTriangle) (σ : Equiv.Perm (Fin 3))
    (Φ : DyadicAffineGroup) (hpts : ∀ v : Fin 3, Φ (t₁.points (σ v)) = t₂.points v) :
    let d := (rowMatrixOfAffineEquiv Φ).det
    let s1 := (t₁.points (σ 1) 0 - t₁.points (σ 0) 0) *
      (t₁.points (σ 2) 1 - t₁.points (σ 0) 1) -
      (t₁.points (σ 1) 1 - t₁.points (σ 0) 1) *
      (t₁.points (σ 2) 0 - t₁.points (σ 0) 0)
    let s2 := (t₂.points 1 0 - t₂.points 0 0) * (t₂.points 2 1 - t₂.points 0 1) -
      (t₂.points 1 1 - t₂.points 0 1) * (t₂.points 2 0 - t₂.points 0 0)
    s2 = s1 * d := by
  intro d s1 s2
  let M := rowMatrixOfAffineEquiv Φ
  let u1 := t₁.points (σ 1) - t₁.points (σ 0)
  let u2 := t₁.points (σ 2) - t₁.points (σ 0)
  have hu1 : t₂.points 1 - t₂.points 0 = Matrix.vecMul u1 M := by
    rw [← hpts 1, ← hpts 0, affineEquiv_apply_eq_vecMul Φ (t₁.points (σ 1)),
      affineEquiv_apply_eq_vecMul Φ (t₁.points (σ 0))]
    ext c
    fin_cases c <;> simp [u1, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hu2 : t₂.points 2 - t₂.points 0 = Matrix.vecMul u2 M := by
    rw [← hpts 2, ← hpts 0, affineEquiv_apply_eq_vecMul Φ (t₁.points (σ 2)),
      affineEquiv_apply_eq_vecMul Φ (t₁.points (σ 0))]
    ext c
    fin_cases c <;> simp [u2, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have h10 : t₂.points 1 0 - t₂.points 0 0 = (Matrix.vecMul u1 M) 0 := congr_fun hu1 0
  have h11 : t₂.points 1 1 - t₂.points 0 1 = (Matrix.vecMul u1 M) 1 := congr_fun hu1 1
  have h20 : t₂.points 2 0 - t₂.points 0 0 = (Matrix.vecMul u2 M) 0 := congr_fun hu2 0
  have h21 : t₂.points 2 1 - t₂.points 0 1 = (Matrix.vecMul u2 M) 1 := congr_fun hu2 1
  dsimp [s2, s1, d]
  rw [h10, h11, h20, h21, Matrix.det_fin_two]
  simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two, u1, u2, Pi.sub_apply]
  ring

/-- Section 3.2 (L252–254): the six vertex permutations `σ : Equiv.Perm (Fin 3)` split into
three even permutations (`σ.sign = 1`, preserving vertex orientation) and three odd permutations
(`σ.sign = -1`, reversing vertex orientation), each realized by a representative hat. -/
theorem six_perm_repHats (t : DyadicTriangle) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = 1)).card = 3 ∧
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = -1)).card = 3 ∧
    ∀ σ : Equiv.Perm (Fin 3),
      ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsRepParams i j m ∧
        ∃ φ : CBModeIso (convex_dyadicTriangleSet t)
          (convex_dyadicTriangleSet (hatTriangle i j m hj hm)),
          (∀ v : Fin 3, (φ ⟨t.points (σ v), point_mem_dyadicTriangleSet t (σ v)⟩).1 =
            hatVertices i j m v) ∧
          (0 < (rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det ↔
            IsClockwise (t.points (σ 0)) (t.points (σ 1)) (t.points (σ 2))) := by
  refine ⟨by decide, by decide, fun σ ↦ ?_⟩
  obtain ⟨i, j, m, hj, hm, hrep, φ, hφ⟩ := exists_repHat_of_dyadicTriangle_perm t σ
  refine ⟨i, j, m, hj, hm, hrep, φ, hφ, ?_⟩
  let Φ := affineEquivOfCBModeIso φ
  have hpts : ∀ v : Fin 3, Φ (t.points (σ v)) = (hatTriangle i j m hj hm).points v := fun v ↦ by
    rw [affineEquivOfCBModeIso_apply φ ⟨t.points (σ v), point_mem_dyadicTriangleSet t (σ v)⟩,
      hφ v, hatTriangle_points]
  have hdet := det_sign_of_clockwise t (hatTriangle i j m hj hm) σ Φ hpts
  dsimp only at hdet
  have hhat_neg : ((hatTriangle i j m hj hm).points 1 0 - (hatTriangle i j m hj hm).points 0 0) *
      ((hatTriangle i j m hj hm).points 2 1 - (hatTriangle i j m hj hm).points 0 1) -
      ((hatTriangle i j m hj hm).points 1 1 - (hatTriangle i j m hj hm).points 0 1) *
      ((hatTriangle i j m hj hm).points 2 0 - (hatTriangle i j m hj hm).points 0 0) < 0 := by
    simpa [hatTriangle_points, isClockwise_iff] using isClockwise_hatTriangle i j m hj hm
  rw [isClockwise_iff]
  constructor
  · intro hd
    nlinarith [hdet, hhat_neg]
  · intro hcw
    by_contra hd
    have hle : (rowMatrixOfAffineEquiv Φ).det ≤ 0 := not_lt.mp hd
    nlinarith [hdet, hhat_neg]

/-! ### 2. Pointed Representative Hats, Encoding Triples (`C:nonisomhats`, `T:charactdyadtrs`) -/

/-- A `CBModeIso` between dyadic triangles is a *pointed oriented isomorphism* (Section 3.3,
L258–261) when it maps the pointed vertex `0` to `0` and preserves vertex orientation (`1 ↦ 1`
and `2 ↦ 2`). -/
def IsPointedOrientedIso {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) : Prop :=
  ∀ v : Fin 3, (φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points v

theorem isPointedOrientedIso_iff {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    IsPointedOrientedIso φ ↔
      ∀ v : Fin 3, (φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩).1 = t₂.points v := by
  rfl

/-- For two hats `T_{i₁,j₁,m₁,0}` and `T_{i₂,j₂,m₂,0}`, a `CBModeIso` is a pointed oriented
isomorphism iff it fixes the origin `(0,0)` and has positive affine determinant. -/
theorem isPointedOrientedIso_hat_iff {i₁ i₂ : ℤ} {j₁ m₁ j₂ m₂ : ℕ}
    (hj₁ : 0 < j₁) (hm₁ : 0 < m₁) (hj₂ : 0 < j₂) (hm₂ : 0 < m₂)
    (φ : CBModeIso
      (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁))
      (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂ hj₂ hm₂))) :
    IsPointedOrientedIso φ ↔
      (φ ⟨hatVertices i₁ j₁ m₁ 0, hatTriangle_points i₁ j₁ m₁ hj₁ hm₁ ▸
        point_mem_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁) 0⟩).1 =
        hatVertices i₂ j₂ m₂ 0 ∧
      0 < (rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det := by
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  let t₁ := hatTriangle i₁ j₁ m₁ hj₁ hm₁
  let t₂ := hatTriangle i₂ j₂ m₂ hj₂ hm₂
  let Φ := affineEquivOfCBModeIso φ
  have hΦ_pts : ∀ v : Fin 3, Φ (t₁.points v) = t₂.points (σ v) := fun v ↦ by
    rw [affineEquivOfCBModeIso_apply φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩, hσ v]
  constructor
  · intro h
    have hσ1 : σ = 1 := Equiv.ext fun v ↦ t₂.independent.injective ((hσ v).symm.trans (h v))
    have hpts1 : ∀ v : Fin 3, Φ (t₁.points ((1 : Equiv.Perm (Fin 3)) v)) = t₂.points v :=
      fun v ↦ by rw [Equiv.Perm.one_apply, hΦ_pts, hσ1, Equiv.Perm.one_apply]
    have hdet := det_sign_of_clockwise t₁ t₂ 1 Φ hpts1
    dsimp only at hdet
    have hs1 : ((t₁.points 1 0 - t₁.points 0 0) * (t₁.points 2 1 - t₁.points 0 1) -
        (t₁.points 1 1 - t₁.points 0 1) * (t₁.points 2 0 - t₁.points 0 0)) =
        -((j₁ : Dyadic) * (m₁ : Dyadic)) := by
      simp [t₁, hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
    have hs2 : ((t₂.points 1 0 - t₂.points 0 0) * (t₂.points 2 1 - t₂.points 0 1) -
        (t₂.points 1 1 - t₂.points 0 1) * (t₂.points 2 0 - t₂.points 0 0)) =
        -((j₂ : Dyadic) * (m₂ : Dyadic)) := by
      simp [t₂, hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
    simp only [Equiv.Perm.one_apply] at hdet
    rw [hs1, hs2] at hdet
    have hj1m1 : (0 : Dyadic) < (j₁ : Dyadic) * (m₁ : Dyadic) :=
      mul_pos (Nat.cast_pos.mpr hj₁) (Nat.cast_pos.mpr hm₁)
    have hj2m2 : (0 : Dyadic) < (j₂ : Dyadic) * (m₂ : Dyadic) :=
      mul_pos (Nat.cast_pos.mpr hj₂) (Nat.cast_pos.mpr hm₂)
    refine ⟨by simpa [hatTriangle_points] using h 0, ?_⟩
    by_contra hle
    have hdet_le : (rowMatrixOfAffineEquiv Φ).det ≤ 0 := not_lt.mp hle
    nlinarith [hdet, hj1m1, hj2m2]
  · rintro ⟨h0, hdet_pos⟩
    have hpt0 : (φ ⟨t₁.points 0, point_mem_dyadicTriangleSet t₁ 0⟩).1 = t₂.points 0 := by
      have harg : (⟨t₁.points 0, point_mem_dyadicTriangleSet t₁ 0⟩ : dyadicTriangleSet t₁) =
          ⟨hatVertices i₁ j₁ m₁ 0, hatTriangle_points i₁ j₁ m₁ hj₁ hm₁ ▸
            point_mem_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁) 0⟩ :=
        Subtype.ext (congrFun (hatTriangle_points i₁ j₁ m₁ hj₁ hm₁) 0)
      rw [harg]
      simpa [t₂, hatTriangle_points] using h0
    have hσ0 : σ 0 = 0 := t₂.independent.injective ((hσ 0).symm.trans hpt0)
    have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> tauto
    have h12 : σ = 1 ∨ σ = Equiv.swap 1 2 := by
      rcases hcases (σ 1) with h1 | h1 | h1
      · exact absurd (σ.injective (h1.trans hσ0.symm)) (by decide)
      · left
        ext v
        fin_cases v
        · exact congrArg Fin.val hσ0
        · exact congrArg Fin.val h1
        · rcases hcases (σ 2) with h2 | h2 | h2
          · exact absurd (σ.injective (h2.trans hσ0.symm)) (by decide)
          · exact absurd (σ.injective (h2.trans h1.symm)) (by decide)
          · exact congrArg Fin.val h2
      · right
        ext v
        fin_cases v
        · exact congrArg Fin.val hσ0
        · exact congrArg Fin.val h1
        · rcases hcases (σ 2) with h2 | h2 | h2
          · exact absurd (σ.injective (h2.trans hσ0.symm)) (by decide)
          · exact congrArg Fin.val h2
          · exact absurd (σ.injective (h2.trans h1.symm)) (by decide)
    rcases h12 with rfl | hswap
    · intro v
      simpa using hσ v
    · exfalso
      have hpts2 : ∀ v : Fin 3, Φ (t₁.points (Equiv.swap 1 2 v)) = t₂.points v := fun v ↦ by
        rw [hΦ_pts (Equiv.swap 1 2 v), hswap, Equiv.swap_apply_self]
      have hdet := det_sign_of_clockwise t₁ t₂ (Equiv.swap 1 2) Φ hpts2
      dsimp only at hdet
      have hs0' : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      have hs1' : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
      have hs2' : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
      have hs1 : ((t₁.points (Equiv.swap 1 2 1) 0 - t₁.points (Equiv.swap 1 2 0) 0) *
          (t₁.points (Equiv.swap 1 2 2) 1 - t₁.points (Equiv.swap 1 2 0) 1) -
          (t₁.points (Equiv.swap 1 2 1) 1 - t₁.points (Equiv.swap 1 2 0) 1) *
          (t₁.points (Equiv.swap 1 2 2) 0 - t₁.points (Equiv.swap 1 2 0) 0)) =
          (j₁ : Dyadic) * (m₁ : Dyadic) := by
        simp [t₁, hatTriangle_points, hs0', hs1', hs2', hatVertices_zero, hatVertices_one,
          hatVertices_two]
        ring
      have hs2 : ((t₂.points 1 0 - t₂.points 0 0) * (t₂.points 2 1 - t₂.points 0 1) -
          (t₂.points 1 1 - t₂.points 0 1) * (t₂.points 2 0 - t₂.points 0 0)) =
          -((j₂ : Dyadic) * (m₂ : Dyadic)) := by
        simp [t₂, hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
      rw [hs1, hs2] at hdet
      have hj1m1 : (0 : Dyadic) < (j₁ : Dyadic) * (m₁ : Dyadic) :=
        mul_pos (Nat.cast_pos.mpr hj₁) (Nat.cast_pos.mpr hm₁)
      have hj2m2 : (0 : Dyadic) < (j₂ : Dyadic) * (m₂ : Dyadic) :=
        mul_pos (Nat.cast_pos.mpr hj₂) (Nat.cast_pos.mpr hm₂)
      nlinarith [hdet, hdet_pos, hj1m1, hj2m2]

/-- Two representative hats `hatTriangle i₁ j₁ m₁` and `hatTriangle i₂ j₂ m₂` admit a pointed
oriented isomorphism if and only if `j₁ = j₂`, `m₁ = m₂`, and `i₁ ≡ i₂ [ZMOD (2 * j₁)]`. -/
theorem pointedRepHat_iso_iff {i₁ i₂ : ℤ} {j₁ m₁ j₂ m₂ : ℕ}
    (hrep₁ : IsRepParams i₁ j₁ m₁) (hrep₂ : IsRepParams i₂ j₂ m₂) :
    let hj₁ := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2 |>.1
    let hm₁ := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2 |>.2.1
    let hj₂ := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2 |>.1
    let hm₂ := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2 |>.2.1
    (∃ φ : CBModeIso
        (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁))
        (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂ hj₂ hm₂)),
      IsPointedOrientedIso φ) ↔
      j₁ = j₂ ∧ m₁ = m₂ ∧ i₁ ≡ i₂ [ZMOD (2 * (j₁ : ℤ))] := by
  intro hj₁ hm₁ hj₂ hm₂
  rw [isRepParams_iff, isAlmostRepParams_iff] at hrep₁ hrep₂
  rcases hrep₁ with ⟨hi₁_odd, _, _, hj₁_odd, hm₁_odd⟩
  rcases hrep₂ with ⟨hi₂_odd, _, _, hj₂_odd, hm₂_odd⟩
  constructor
  · rintro ⟨φ, hφ⟩
    let Φ := affineEquivOfCBModeIso φ
    let M := rowMatrixOfAffineEquiv Φ
    have hz : ![(0 : Dyadic), 0] = (0 : DyadicPlane) := by ext c; fin_cases c <;> rfl
    have hΦ0 : Φ 0 = 0 := by
      have h0 : Φ ((hatTriangle i₁ j₁ m₁ hj₁ hm₁).points 0) =
          (hatTriangle i₂ j₂ m₂ hj₂ hm₂).points 0 := by
        rw [affineEquivOfCBModeIso_apply φ ⟨_, point_mem_dyadicTriangleSet _ 0⟩]
        exact hφ 0
      rw [hatTriangle_points, hatTriangle_points, hatVertices_zero, hatVertices_zero, hz] at h0
      exact h0
    have hΦ1 : Φ ![(i₁ : Dyadic), (j₁ : Dyadic)] = ![(i₂ : Dyadic), (j₂ : Dyadic)] := by
      have h1 : Φ ((hatTriangle i₁ j₁ m₁ hj₁ hm₁).points 1) =
          (hatTriangle i₂ j₂ m₂ hj₂ hm₂).points 1 := by
        rw [affineEquivOfCBModeIso_apply φ ⟨_, point_mem_dyadicTriangleSet _ 1⟩]
        exact hφ 1
      rw [hatTriangle_points, hatTriangle_points, hatVertices_one, hatVertices_one] at h1
      exact h1
    have hΦ2 : Φ ![(m₁ : Dyadic), 0] = ![(m₂ : Dyadic), 0] := by
      have h2 : Φ ((hatTriangle i₁ j₁ m₁ hj₁ hm₁).points 2) =
          (hatTriangle i₂ j₂ m₂ hj₂ hm₂).points 2 := by
        rw [affineEquivOfCBModeIso_apply φ ⟨_, point_mem_dyadicTriangleSet _ 2⟩]
        exact hφ 2
      rw [hatTriangle_points, hatTriangle_points, hatVertices_two, hatVertices_two] at h2
      exact h2
    have hΦ_vec : ∀ x : DyadicPlane, Φ x = Matrix.vecMul x M := fun x ↦ by
      rw [affineEquiv_apply_eq_vecMul, hΦ0, zero_add]
    rw [hΦ_vec] at hΦ1 hΦ2
    have hvec2 : ![((m₁ : Dyadic) * M 0 0 + 0 * M 1 0),
        ((m₁ : Dyadic) * M 0 1 + 0 * M 1 1)] = ![(m₂ : Dyadic), 0] := by
      have hm2 := hΦ2
      have hM : M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp
      rw [hM, vecMul_mat2] at hm2
      exact hm2
    have hm1_ne : (m₁ : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    have hm00 : (m₁ : Dyadic) * M 0 0 = (m₂ : Dyadic) := by
      simpa using congr_fun hvec2 0
    have hm01 : M 0 1 = 0 := by
      have h0 := congr_fun hvec2 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hm1_ne
    have hdetU : IsUnit (M 0 0 * M 1 1) := by
      have hu := isUnit_det_rowMatrixOfAffineEquiv Φ
      change IsUnit M.det at hu
      rw [Matrix.det_fin_two, hm01, zero_mul, sub_zero] at hu
      exact hu
    have h00U : IsUnit (M 0 0) := isUnit_of_mul_isUnit_left hdetU
    have h11U : IsUnit (M 1 1) := isUnit_of_mul_isUnit_right hdetU
    obtain ⟨pm, hpm⟩ := Dyadic.isUnit_iff_exists_toRat_abs_eq_two_zpow.mp h00U
    have hm_rat : ((m₂ : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ) = ((m₁ : ℤ) : ℚ) * (2 : ℚ) ^ pm := by
      have hq := congrArg Dyadic.toRat hm00
      rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_natCast] at hq
      have h00_pos : 0 < (M 0 0).toRat := by
        have hm1R : (0 : ℚ) < m₁ := Nat.cast_pos.mpr hm₁
        have hm2R : (0 : ℚ) < m₂ := Nat.cast_pos.mpr hm₂
        nlinarith
      rw [abs_of_pos h00_pos] at hpm
      rw [zpow_zero, mul_one, hpm] at *
      exact_mod_cast hq.symm
    have hm₁Z : Odd (m₁ : ℤ) := by rcases hm₁_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
    have hm₂Z : Odd (m₂ : ℤ) := by rcases hm₂_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
    have hm_eq_pair := Dyadic.eq_and_eq_of_odd_mul_two_zpow hm₂Z hm₁Z hm_rat
    have hm_eq : m₁ = m₂ := by exact_mod_cast hm_eq_pair.1.symm
    have h00_one : M 0 0 = 1 := by
      have hm12 : (m₁ : Dyadic) * M 0 0 = (m₁ : Dyadic) * 1 := by rw [hm00, hm_eq, mul_one]
      exact mul_left_cancel₀ hm1_ne hm12
    have hvec1 : ![((i₁ : Dyadic) * M 0 0 + (j₁ : Dyadic) * M 1 0),
        ((i₁ : Dyadic) * M 0 1 + (j₁ : Dyadic) * M 1 1)] = ![(i₂ : Dyadic), (j₂ : Dyadic)] := by
      have hm1 := hΦ1
      have hM : M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
        ext r c; fin_cases r <;> fin_cases c <;> simp
      rw [hM, vecMul_mat2] at hm1
      exact hm1
    have hj11 : (j₁ : Dyadic) * M 1 1 = (j₂ : Dyadic) := by
      have h1 := congr_fun hvec1 1
      simpa [hm01] using h1
    have hj1_ne : (j₁ : Dyadic) ≠ 0 := Nat.cast_ne_zero.mpr hj₁.ne'
    obtain ⟨pj, hpj⟩ := Dyadic.isUnit_iff_exists_toRat_abs_eq_two_zpow.mp h11U
    have hj_rat : ((j₂ : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ) = ((j₁ : ℤ) : ℚ) * (2 : ℚ) ^ pj := by
      have hq := congrArg Dyadic.toRat hj11
      rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_natCast] at hq
      have h11_pos : 0 < (M 1 1).toRat := by
        have hj1R : (0 : ℚ) < j₁ := Nat.cast_pos.mpr hj₁
        have hj2R : (0 : ℚ) < j₂ := Nat.cast_pos.mpr hj₂
        nlinarith
      rw [abs_of_pos h11_pos] at hpj
      rw [zpow_zero, mul_one, hpj] at *
      exact_mod_cast hq.symm
    have hj₁Z : Odd (j₁ : ℤ) := by rcases hj₁_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
    have hj₂Z : Odd (j₂ : ℤ) := by rcases hj₂_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
    have hj_eq_pair := Dyadic.eq_and_eq_of_odd_mul_two_zpow hj₂Z hj₁Z hj_rat
    have hj_eq : j₁ = j₂ := by exact_mod_cast hj_eq_pair.1.symm
    have hi10 : (j₁ : Dyadic) * M 1 0 = ((i₂ - i₁ : ℤ) : Dyadic) := by
      have h0 := congr_fun hvec1 0
      simp only [Matrix.cons_val_zero, h00_one, mul_one] at h0
      rw [Int.cast_sub]
      linarith
    have hdvd_j : (j₁ : ℤ) ∣ (i₂ - i₁) := by
      refine (Dyadic.dvd_intCast_iff_of_odd hj₁Z).mp ⟨M 1 0, ?_⟩
      rw [Int.cast_natCast]
      exact hi10.symm
    have heven_diff : Even (i₂ - i₁) := hi₂_odd.sub_odd hi₁_odd
    have hdvd_2 : (2 : ℤ) ∣ (i₂ - i₁) := even_iff_two_dvd.mp heven_diff
    have hcop : IsCoprime (2 : ℤ) (j₁ : ℤ) := by
      rcases hj₁Z with ⟨r, hr⟩
      exact ⟨-r, 1, by linarith⟩
    have hdvd_2j : (2 * (j₁ : ℤ)) ∣ (i₂ - i₁) := hcop.mul_dvd hdvd_2 hdvd_j
    refine ⟨hj_eq, hm_eq, Int.modEq_iff_dvd.mpr hdvd_2j⟩
  · rintro ⟨rfl, rfl, hmod⟩
    have hdvd : (2 * (j₁ : ℤ)) ∣ (i₂ - i₁) := Int.modEq_iff_dvd.mp hmod
    rcases hdvd with ⟨p, hp⟩
    let c : ℤ := 2 * p
    have hc : i₂ = i₁ + c * (j₁ : ℤ) := by dsimp [c]; linarith
    let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 (c : Dyadic) 1
    have hM : IsUnit M.det := by rw [det_mat2]; simp
    let Φ : DyadicAffineGroup := rowAffineEquiv M hM 0
    have hΦ_pts : ∀ v : Fin 3,
        Φ ((hatTriangle i₁ j₁ m₁ hj₁ hm₁).points v) =
          (hatTriangle i₂ j₁ m₁ hj₂ hm₂).points v := by
      intro v
      rw [hatTriangle_points, hatTriangle_points]
      fin_cases v
      · simp [Φ, M, hatVertices_zero]
      · change rowAffineEquiv M hM 0 (hatVertices i₁ j₁ m₁ 1) = hatVertices i₂ j₁ m₁ 1
        rw [rowAffineEquiv_apply, vadd_eq_add, zero_add]
        simp only [M, hatVertices_one, vecMul_mat2]
        ext k; fin_cases k
        · dsimp
          rw [← Int.cast_natCast j₁]
          exact_mod_cast (by linarith [hc] : i₁ * 1 + (j₁ : ℤ) * c = i₂)
        · dsimp; ring
      · simp [Φ, M, hatVertices_two]
    have hΦ_im := dyadicTriangleSet_image_eq_of_map_points Φ
      (hatTriangle i₁ j₁ m₁ hj₁ hm₁) (hatTriangle i₂ j₁ m₁ hj₂ hm₂) 1 hΦ_pts
    refine ⟨cbModeIsoOfAffine _ _ Φ hΦ_im, fun v ↦ ?_⟩
    rw [cbModeIsoOfAffine_coe]
    simpa [hatTriangle_points] using hΦ_pts v

/-- Corollary `C:nonisomhats` (`[MR25]` Cor. 5.3, existential/uniqueness part): every
representative hat `T_{i,j,m}` is pointed-isomorphic to a unique encoding-triple hat `T_{i₀,j,m}`
with `i₀ ∈ {1, 3, ..., 2j - 1}`. -/
theorem existsUnique_encodingTriple_of_repParams {i : ℤ} {j m : ℕ} (hrep : IsRepParams i j m) :
    ∃! i₀ : ℤ, IsEncodingTriple i₀ j m ∧
      ∃ (hj : 0 < j) (hm : 0 < m)
        (φ : CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
          (convex_dyadicTriangleSet (hatTriangle i₀ j m hj hm))),
        IsPointedOrientedIso φ := by
  have hrep' := (isRepParams_iff _ _ _).mp hrep
  have halm := (isAlmostRepParams_iff _ _).mp hrep'.2
  have hi_odd := hrep'.1
  rcases halm with ⟨hj_pos, hm_pos, hj_odd, hm_odd⟩
  let q : ℤ := 2 * (j : ℤ)
  have hq_pos : 0 < q := by omega
  let i₀ : ℤ := i % q
  have hi₀_lo : 0 ≤ i₀ := Int.emod_nonneg i hq_pos.ne'
  have hi₀_hi : i₀ < q := Int.emod_lt_of_pos i hq_pos
  have hi₀_odd : Odd i₀ := by
    have heq : i₀ = i - q * (i / q) := by
      dsimp [i₀]; linarith [Int.mul_ediv_add_emod i q]
    have hq_even : Even q := ⟨(j : ℤ), by dsimp [q]; ring⟩
    rw [heq]
    exact hi_odd.sub_even (hq_even.mul_right _)
  have hi₀_ge1 : 1 ≤ i₀ := by
    by_contra hlt
    have : i₀ = 0 := by omega
    rw [this] at hi₀_odd
    exact Int.not_odd_zero hi₀_odd
  have hrep₀ : IsRepParams i₀ j m := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨hi₀_odd, hj_pos, hm_pos, hj_odd, hm_odd⟩
  have henc₀ : IsEncodingTriple i₀ j m := by
    rw [isEncodingTriple_iff]
    exact ⟨hrep₀, hi₀_ge1, hi₀_hi⟩
  have hmod : i ≡ i₀ [ZMOD (2 * (j : ℤ))] := by
    rw [Int.ModEq, Int.emod_emod_of_dvd i (dvd_refl _)]
  obtain ⟨φ, hφ⟩ := (pointedRepHat_iso_iff hrep hrep₀).mpr ⟨rfl, rfl, hmod⟩
  refine ⟨i₀, ⟨henc₀, hj_pos, hm_pos, φ, hφ⟩, ?_⟩
  rintro i₁ ⟨henc₁, _, _, ψ, hψ⟩
  rw [isEncodingTriple_iff] at henc₁
  have h10 := (pointedRepHat_iso_iff hrep henc₁.1).mp ⟨ψ, hψ⟩
  have hdvd : (2 * (j : ℤ)) ∣ (i₁ - i₀) := by
    have hmod₁ : i ≡ i₁ [ZMOD (2 * (j : ℤ))] := h10.2.2
    exact Int.modEq_iff_dvd.mp (hmod.symm.trans hmod₁)
  rcases hdvd with ⟨k, hk⟩
  have hlt1 : -(2 * (j : ℤ)) < i₁ - i₀ := by omega
  have hlt2 : i₁ - i₀ < 2 * (j : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  linarith

/-- Corollary `C:nonisomhats` (`[MR25]` Cor. 5.3, count): for any positive odd `j, m`, there are
exactly `j` encoding triples `{1, 3, ..., 2j - 1}`, realized as
`Finset.image (fun t : ℕ ↦ 2 * (t : ℤ) + 1) (Finset.range j)`. -/
theorem card_encodingTriples {j m : ℕ} (hj : 0 < j) (hm : 0 < m) (hj_odd : Odd j) (hm_odd : Odd m) :
    let S : Finset ℤ := (Finset.range j).image (fun t : ℕ ↦ 2 * (t : ℤ) + 1)
    S.card = j ∧ ∀ i : ℤ, IsEncodingTriple i j m ↔ i ∈ S := by
  intro S
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  · rw [isEncodingTriple_iff, isRepParams_iff, isAlmostRepParams_iff]
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨r, rfl⟩, _⟩, h1, h2⟩
      have hr0 : 0 ≤ r := by omega
      lift r to ℕ using hr0 with t
      refine ⟨t, by omega, by ring⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨⟨t, by ring⟩, hj, hm, hj_odd, hm_odd⟩, by omega, by omega⟩

/-- Every dyadic triangle `t` (with pointed vertex `t.points 0` and ordered vertices) determines a
unique encoding triple `(i₀, j, m)`. -/
theorem existsUnique_encodingTriple_of_dyadicTriangle (t : DyadicTriangle) :
    ∃! e : ℤ × ℕ × ℕ, IsEncodingTriple e.1 e.2.1 e.2.2 ∧
      ∃ (hj : 0 < e.2.1) (hm : 0 < e.2.2)
        (φ : CBModeIso (convex_dyadicTriangleSet t)
          (convex_dyadicTriangleSet (hatTriangle e.1 e.2.1 e.2.2 hj hm))),
        IsPointedOrientedIso φ := by
  obtain ⟨i', j, m, hj, hm, hrep, φ₁, hφ₁⟩ := exists_repHat_of_dyadicTriangle_perm t 1
  obtain ⟨i₀, ⟨henc₀, _, _, φ₂, hφ₂⟩, _⟩ := existsUnique_encodingTriple_of_repParams hrep
  refine ⟨(i₀, j, m), ⟨henc₀, hj, hm, φ₁.trans φ₂, fun v ↦ ?_⟩, ?_⟩
  · change (φ₂ (φ₁ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩)).1 =
      (hatTriangle i₀ j m hj hm).points v
    have h1 : φ₁ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩ =
        ⟨(hatTriangle i' j m hj hm).points v, point_mem_dyadicTriangleSet _ v⟩ := by
      apply Subtype.ext
      simpa [hatTriangle_points] using hφ₁ v
    rw [h1]
    exact hφ₂ v
  · rintro ⟨i₁, j₁, m₁⟩ ⟨henc₁, hj₁, hm₁, ψ₁, hψ₁⟩
    have hcomp : IsPointedOrientedIso ((φ₁.trans φ₂).symm.trans ψ₁) := fun v ↦ by
      change (ψ₁ ((φ₁.trans φ₂).symm ⟨(hatTriangle i₀ j m hj hm).points v,
        point_mem_dyadicTriangleSet _ v⟩)).1 = (hatTriangle i₁ j₁ m₁ hj₁ hm₁).points v
      have hback : (φ₁.trans φ₂).symm ⟨(hatTriangle i₀ j m hj hm).points v,
          point_mem_dyadicTriangleSet _ v⟩ =
          ⟨t.points v, point_mem_dyadicTriangleSet t v⟩ := by
        apply EquivLike.injective (φ₁.trans φ₂)
        rw [(φ₁.trans φ₂).apply_symm_apply]
        apply Subtype.ext
        change (hatTriangle i₀ j m hj hm).points v =
          (φ₂ (φ₁ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩)).1
        have h1 : φ₁ ⟨t.points v, point_mem_dyadicTriangleSet t v⟩ =
            ⟨(hatTriangle i' j m hj hm).points v, point_mem_dyadicTriangleSet _ v⟩ := by
          apply Subtype.ext
          simpa [hatTriangle_points] using hφ₁ v
        rw [h1]
        exact (hφ₂ v).symm
      rw [hback]
      exact hψ₁ v
    rw [isEncodingTriple_iff] at henc₀ henc₁
    dsimp only at henc₀ henc₁
    obtain ⟨hj_eq, hm_eq, hmod⟩ := (pointedRepHat_iso_iff henc₀.1 henc₁.1).mp ⟨_, hcomp⟩
    subst hj_eq hm_eq
    have hdvd : (2 * (j : ℤ)) ∣ (i₁ - i₀) := Int.modEq_iff_dvd.mp hmod
    rcases hdvd with ⟨k, hk⟩
    have hlt1 : -(2 * (j : ℤ)) < i₁ - i₀ := by omega
    have hlt2 : i₁ - i₀ < 2 * (j : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    have hi_eq : i₁ = i₀ := by rw [hk0, mul_zero] at hk; linarith
    subst hi_eq
    rfl

/-- Canonical encoding triple `(i₀, j, m)` of a pointed oriented dyadic triangle `t`. -/
noncomputable def encodingTriple (t : DyadicTriangle) : ℤ × ℕ × ℕ :=
  (existsUnique_encodingTriple_of_dyadicTriangle t).choose

theorem encodingTriple_spec (t : DyadicTriangle) :
    IsEncodingTriple (encodingTriple t).1 (encodingTriple t).2.1 (encodingTriple t).2.2 ∧
      ∃ (hj : 0 < (encodingTriple t).2.1) (hm : 0 < (encodingTriple t).2.2)
        (φ : CBModeIso (convex_dyadicTriangleSet t)
          (convex_dyadicTriangleSet
            (hatTriangle (encodingTriple t).1 (encodingTriple t).2.1
              (encodingTriple t).2.2 hj hm))),
        IsPointedOrientedIso φ :=
  (existsUnique_encodingTriple_of_dyadicTriangle t).choose_spec.1

private lemma hatTriangle_congr_iso {i₁ i₂ : ℤ} {j₁ j₂ m₁ m₂ : ℕ}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (hm : m₁ = m₂)
    (hj₁ : 0 < j₁) (hm₁ : 0 < m₁) (hj₂ : 0 < j₂) (hm₂ : 0 < m₂) :
    ∃ e : CBModeIso (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁))
      (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂ hj₂ hm₂)),
      IsPointedOrientedIso e := by
  subst hi hj hm
  exact ⟨Convex.CommBinaryModeEquiv.refl _, fun _ ↦ rfl⟩

/-- Theorem `T:charactdyadtrs` (L271–273): two pointed oriented dyadic triangles are isomorphic if
and only if they have the same encoding triples. -/
theorem pointedOrientedIso_iff_encodingTriple_eq (t₁ t₂ : DyadicTriangle) :
    (∃ φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂),
      IsPointedOrientedIso φ) ↔ encodingTriple t₁ = encodingTriple t₂ := by
  obtain ⟨henc₁, hj₁, hm₁, φ₁, hφ₁⟩ := encodingTriple_spec t₁
  obtain ⟨henc₂, hj₂, hm₂, φ₂, hφ₂⟩ := encodingTriple_spec t₂
  constructor
  · rintro ⟨ψ, hψ⟩
    symm
    apply (existsUnique_encodingTriple_of_dyadicTriangle t₂).unique (encodingTriple_spec t₂)
    refine ⟨henc₁, hj₁, hm₁, ψ.symm.trans φ₁, fun v ↦ ?_⟩
    change (φ₁ (ψ.symm ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩)).1 =
      (hatTriangle (encodingTriple t₁).1 (encodingTriple t₁).2.1
        (encodingTriple t₁).2.2 hj₁ hm₁).points v
    have hback : ψ.symm ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩ =
        ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩ := by
      apply EquivLike.injective ψ
      rw [ψ.apply_symm_apply]
      exact (Subtype.ext (hψ v)).symm
    rw [hback]
    exact hφ₁ v
  · intro heq
    obtain ⟨e, he⟩ := hatTriangle_congr_iso
      (congrArg Prod.fst heq).symm
      (congrArg (Prod.fst ∘ Prod.snd) heq).symm
      (congrArg (Prod.snd ∘ Prod.snd) heq).symm hj₂ hm₂ hj₁ hm₁
    let φ₂' := φ₂.trans e
    have hφ₂' : IsPointedOrientedIso φ₂' := fun v ↦ by
      change (e (φ₂ ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩)).1 =
        (hatTriangle (encodingTriple t₁).1 (encodingTriple t₁).2.1
          (encodingTriple t₁).2.2 hj₁ hm₁).points v
      have h2 : φ₂ ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩ =
          ⟨(hatTriangle (encodingTriple t₂).1 (encodingTriple t₂).2.1
              (encodingTriple t₂).2.2 hj₂ hm₂).points v,
            point_mem_dyadicTriangleSet _ v⟩ := Subtype.ext (hφ₂ v)
      rw [h2]
      exact he v
    refine ⟨φ₁.trans φ₂'.symm, fun v ↦ ?_⟩
    change (φ₂'.symm (φ₁ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩)).1 = t₂.points v
    have h1 : φ₁ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩ =
        ⟨(hatTriangle (encodingTriple t₁).1 (encodingTriple t₁).2.1
            (encodingTriple t₁).2.2 hj₁ hm₁).points v,
          point_mem_dyadicTriangleSet _ v⟩ := Subtype.ext (hφ₁ v)
    have h2 : φ₂' ⟨t₂.points v, point_mem_dyadicTriangleSet t₂ v⟩ =
        ⟨(hatTriangle (encodingTriple t₁).1 (encodingTriple t₁).2.1
            (encodingTriple t₁).2.2 hj₁ hm₁).points v,
          point_mem_dyadicTriangleSet _ v⟩ := Subtype.ext (hφ₂' v)
    rw [h1, ← h2, φ₂'.symm_apply_apply]

/-! ### 3. Proposition `P:necconds` and Non-Sufficiency Counterexamples (L299–313) -/

/-- Proposition `P:necconds` (`[MR25]` §§3, 5): if two representative hats are isomorphic via `φ`,
then (a) they have equal or oppositely oriented boundary types, (b) their convex $\mathbb{R}$-hull
areas are equal, and `φ` restricts to a bijection between their vertex sets. -/
theorem prop_necconds {i₁ i₂ : ℤ} {j₁ m₁ j₂ m₂ : ℕ}
    (hrep₁ : IsRepParams i₁ j₁ m₁) (hrep₂ : IsRepParams i₂ j₂ m₂)
    (φ : CBModeIso
      (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).1
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).2.1))
      (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).1
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).2.1))) :
    EqualOrOppTriple
        (boundaryType (hatTriangle i₁ j₁ m₁
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).1
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).2.1))
        (boundaryType (hatTriangle i₂ j₂ m₂
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).1
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).2.1)) ∧
      triangleArea (hatTriangle i₁ j₁ m₁
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).1
        ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).2.1) =
        triangleArea (hatTriangle i₂ j₂ m₂
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).1
          ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2).2.1) ∧
      ∃ σ : Equiv.Perm (Fin 3), ∀ v : Fin 3,
        (φ ⟨hatVertices i₁ j₁ m₁ v,
          hatTriangle_points i₁ j₁ m₁
            ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).1
            ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2).2.1 ▸
            point_mem_dyadicTriangleSet _ v⟩).1 =
          hatVertices i₂ j₂ m₂ (σ v) := by
  have ha1 := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₁).2
  have ha2 := (isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep₂).2
  have harea := (triangleArea_cbModeIso_eq_of_almostRep ha1.1 ha1.2.1 ha2.1 ha2.2.1
    ha1.2.2.1 ha1.2.2.2 ha2.2.2.1 ha2.2.2.2 φ).2.1
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  refine ⟨boundaryType_cbModeIso_equalOrOpp φ, harea, σ, fun v ↦ ?_⟩
  have hv := hσ v
  simp only [hatTriangle_points] at hv
  exact hv

/-- Non-sufficiency of condition `(a)` in `P:necconds`: `T_{1,1,1}` and `T_{3,7,1}` share
boundary type `(1, 1, 1)` yet are non-isomorphic. -/
theorem not_iso_of_eq_boundaryType :
    boundaryType (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos) =
      boundaryType (hatTriangle 3 7 1 (by decide) Nat.one_pos) ∧
    IsEmpty (CBModeIso
      (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))
      (convex_dyadicTriangleSet (hatTriangle 3 7 1 (by decide) Nat.one_pos))) := by
  constructor
  · rw [boundaryType_hatTriangle 1 Nat.one_pos Nat.one_pos (by decide) (by decide),
      boundaryType_hatTriangle 3 (by decide) Nat.one_pos (by decide) (by decide)]
    decide
  · refine ⟨fun φ ↦ ?_⟩
    have hjm := (triangleArea_cbModeIso_eq_of_almostRep Nat.one_pos Nat.one_pos (by decide)
      Nat.one_pos (by decide) (by decide) (by decide) (by decide) φ).1
    omega

/-- Non-sufficiency of condition `(b)` in `P:necconds`: `T_{1,3,5}` and `T_{3,3,5}` have equal
area `15/2` yet are non-isomorphic. -/
theorem not_iso_of_eq_triangleArea :
    triangleArea (hatTriangle 1 3 5 (by decide) (by decide)) =
      triangleArea (hatTriangle 3 3 5 (by decide) (by decide)) ∧
    IsEmpty (CBModeIso
      (convex_dyadicTriangleSet (hatTriangle 1 3 5 (by decide) (by decide)))
      (convex_dyadicTriangleSet (hatTriangle 3 3 5 (by decide) (by decide)))) := by
  constructor
  · rw [triangleArea_hatTriangle, triangleArea_hatTriangle]
  · refine ⟨fun φ ↦ ?_⟩
    have heq := boundaryType_cbModeIso_equalOrOpp φ
    rw [boundaryType_hatTriangle 1 (by decide) (by decide) (by decide) (by decide),
      boundaryType_hatTriangle 3 (by decide) (by decide) (by decide) (by decide),
      equalOrOppTriple_iff, cyclicTripleEq_iff, cyclicTripleEq_iff] at heq
    norm_num [Int.gcd] at heq

/-- Non-sufficiency of `(a) ∧ (b)` together in `P:necconds`: `T_{1,9,3}` and `T_{7,9,3}` have
equal boundary type `(1, 1, 3)` and equal area `27/2`, yet are non-isomorphic. -/
theorem not_iso_of_eq_boundaryType_and_area :
    boundaryType (hatTriangle 1 9 3 (by decide) (by decide)) =
      boundaryType (hatTriangle 7 9 3 (by decide) (by decide)) ∧
    triangleArea (hatTriangle 1 9 3 (by decide) (by decide)) =
      triangleArea (hatTriangle 7 9 3 (by decide) (by decide)) ∧
    IsEmpty (CBModeIso
      (convex_dyadicTriangleSet (hatTriangle 1 9 3 (by decide) (by decide)))
      (convex_dyadicTriangleSet (hatTriangle 7 9 3 (by decide) (by decide)))) := by
  refine ⟨?_, ?_, ⟨fun φ ↦ ?_⟩⟩
  · rw [boundaryType_hatTriangle 1 (by decide) (by decide) (by decide) (by decide),
      boundaryType_hatTriangle 7 (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [triangleArea_hatTriangle, triangleArea_hatTriangle]
  · obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
    have h20 := sideType_cbModeIso_eq φ hσ (by decide : (2 : Fin 3) ≠ 0)
    have hbt1 := @boundaryType_hatTriangle 1 9 3 (by decide) (by decide) (by decide) (by decide)
    have hbt2 := @boundaryType_hatTriangle 7 9 3 (by decide) (by decide) (by decide) (by decide)
    simp only [boundaryType_def, hatTriangle_points] at hbt1 hbt2
    have hst1_01 : sideType (hatVertices 1 9 3 0) (hatVertices 1 9 3 1) = 1 :=
      (congrArg Prod.fst hbt1).trans (by decide)
    have hst1_12 : sideType (hatVertices 1 9 3 1) (hatVertices 1 9 3 2) = 1 :=
      (congrArg (Prod.fst ∘ Prod.snd) hbt1).trans (by decide)
    have hst1_20 : sideType (hatVertices 1 9 3 2) (hatVertices 1 9 3 0) = 3 :=
      (congrArg (Prod.snd ∘ Prod.snd) hbt1).trans (by decide)
    have hst2_01 : sideType (hatVertices 7 9 3 0) (hatVertices 7 9 3 1) = 1 :=
      (congrArg Prod.fst hbt2).trans (by decide)
    have hst2_12 : sideType (hatVertices 7 9 3 1) (hatVertices 7 9 3 2) = 1 :=
      (congrArg (Prod.fst ∘ Prod.snd) hbt2).trans (by decide)
    have hst2_20 : sideType (hatVertices 7 9 3 2) (hatVertices 7 9 3 0) = 3 :=
      (congrArg (Prod.snd ∘ Prod.snd) hbt2).trans (by decide)
    rw [hatTriangle_points, hatTriangle_points, hst1_20] at h20
    have hc : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> tauto
    have hσ20 : (σ 2 = 2 ∧ σ 0 = 0) ∨ (σ 2 = 0 ∧ σ 0 = 2) := by
      have hne : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
      rcases hc (σ 2) with h2 | h2 | h2 <;> rcases hc (σ 0) with h0 | h0 | h0
      all_goals rw [h2, h0] at h20
      all_goals try exact absurd (h2.trans h0.symm) hne
      · rw [hst2_01] at h20; norm_num at h20
      · exact Or.inr ⟨h2, h0⟩
      · rw [sideType_symm, hst2_01] at h20; norm_num at h20
      · rw [hst2_12] at h20; norm_num at h20
      · exact Or.inl ⟨h2, h0⟩
      · rw [sideType_symm, hst2_12] at h20; norm_num at h20
    have hσ1 : σ 1 = 1 := by
      rcases hσ20 with ⟨h2, h0⟩ | ⟨h2, h0⟩ <;> rcases hc (σ 1) with h1 | h1 | h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      · exact h1
      · exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
      · exact absurd (σ.injective (h1.trans h2.symm)) (by decide)
      · exact h1
      · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
    let Φ := affineEquivOfCBModeIso φ
    let M := rowMatrixOfAffineEquiv Φ
    have hΦ_vec : ∀ x : DyadicPlane, Φ x = Φ 0 + Matrix.vecMul x M :=
      affineEquiv_apply_eq_vecMul Φ
    have hΦ_pt : ∀ v : Fin 3, Φ (hatVertices 1 9 3 v) = hatVertices 7 9 3 (σ v) := fun v ↦ by
      rw [← hatTriangle_points 1 9 3 (by decide) (by decide),
        affineEquivOfCBModeIso_apply φ ⟨_, point_mem_dyadicTriangleSet _ v⟩, hσ v,
        hatTriangle_points]
    have hz : (0 : DyadicPlane) = ![0, 0] := by ext c; fin_cases c <;> rfl
    rcases hσ20 with ⟨h2, h0⟩ | ⟨h2, h0⟩
    · have hΦ0 : Φ 0 = 0 := by
        rw [hz]
        simpa [h0, hatVertices_zero] using hΦ_pt 0
      have hΦ2 : Φ ![3, 0] = ![3, 0] := by
        simpa [h2, hatVertices_two] using hΦ_pt 2
      have hΦ1 : Φ ![1, 9] = ![7, 9] := by
        simpa [hσ1, hatVertices_one] using hΦ_pt 1
      have hM00 : (3 : Dyadic) * M 0 0 = 3 := by
        have h := congr_fun hΦ2 0
        rw [hΦ_vec, hΦ0, zero_add] at h
        simpa [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
      have hM00_1 : M 0 0 = 1 := by
        have h3 : (3 : Dyadic) ≠ 0 := by norm_num
        exact mul_left_cancel₀ h3 (by simpa using hM00)
      have hM10 : (9 : Dyadic) * M 1 0 = 6 := by
        have h := congr_fun hΦ1 0
        rw [hΦ_vec, hΦ0, zero_add] at h
        simp only [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hM00_1] at h
        linarith
      have hdvd : (9 : ℤ) ∣ 6 := by
        refine (Dyadic.dvd_intCast_iff_of_odd (by decide : Odd (9 : ℤ))).mp ⟨M 1 0, ?_⟩
        exact_mod_cast hM10.symm
      omega
    · have hΦ0 : Φ 0 = ![3, 0] := by
        rw [hz]
        simpa [h0, hatVertices_zero, hatVertices_two] using hΦ_pt 0
      have hΦ2 : Φ ![3, 0] = ![0, 0] := by
        simpa [h2, hatVertices_two, hatVertices_zero] using hΦ_pt 2
      have hΦ1 : Φ ![1, 9] = ![7, 9] := by
        simpa [hσ1, hatVertices_one] using hΦ_pt 1
      have hM00 : (3 : Dyadic) + (3 : Dyadic) * M 0 0 = 0 := by
        have h := congr_fun hΦ2 0
        rw [hΦ_vec, hΦ0] at h
        simpa [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
      have hM00_1 : M 0 0 = -1 := by
        have h3 : (3 : Dyadic) ≠ 0 := by norm_num
        exact mul_left_cancel₀ h3 (by linear_combination hM00)
      have hM10 : (9 : Dyadic) * M 1 0 = 5 := by
        have h := congr_fun hΦ1 0
        rw [hΦ_vec, hΦ0] at h
        simp only [M, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hM00_1] at h
        linarith
      have hdvd : (9 : ℤ) ∣ 5 := by
        refine (Dyadic.dvd_intCast_iff_of_odd (by decide : Odd (9 : ℤ))).mp ⟨M 1 0, ?_⟩
        exact_mod_cast hM10.symm
      omega

end Papers.arxiv_2510_07244
