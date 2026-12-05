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

public import Papers.arxiv_2510_22386.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tetrahedral Polyhedral Obstacles

This module constructs genuine, compact, regular-closed tetrahedral `PolyhedralObstacle`s in `ℝ³`
from any four non-coplanar vertices `(v₀, v₁, v₂, v₃)` via explicit affine barycentric coordinates,
providing exact vertex (`4`), edge (`6`), and face (`4`) counts along with all local inward-wedge
and shift-invariance properties.

## Main definitions

* `Papers.arxiv_2510_22386.PolyhedralObstacle.ofTetrahedron`:
  Constructs a `PolyhedralObstacle` from four non-coplanar points in `Point3`.
-/

namespace Papers.arxiv_2510_22386

open Set Finset

private noncomputable def tetBary (v₀ v₁ v₂ v₃ x : Point3) : Fin 4 → ℝ :=
  let D := det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀)
  ![1 - det3 (x - v₀) (v₂ - v₀) (v₃ - v₀) / D -
      det3 (v₁ - v₀) (x - v₀) (v₃ - v₀) / D -
      det3 (v₁ - v₀) (v₂ - v₀) (x - v₀) / D,
    det3 (x - v₀) (v₂ - v₀) (v₃ - v₀) / D,
    det3 (v₁ - v₀) (x - v₀) (v₃ - v₀) / D,
    det3 (v₁ - v₀) (v₂ - v₀) (x - v₀) / D]

private lemma tetBary_props {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (∀ x, tetBary v₀ v₁ v₂ v₃ x 0 + tetBary v₀ v₁ v₂ v₃ x 1 +
      tetBary v₀ v₁ v₂ v₃ x 2 + tetBary v₀ v₁ v₂ v₃ x 3 = 1) ∧
    (∀ x, tetBary v₀ v₁ v₂ v₃ x 0 • v₀ + tetBary v₀ v₁ v₂ v₃ x 1 • v₁ +
      tetBary v₀ v₁ v₂ v₃ x 2 • v₂ + tetBary v₀ v₁ v₂ v₃ x 3 • v₃ = x) ∧
    (∀ (c₀ c₁ c₂ c₃ : ℝ), c₀ + c₁ + c₂ + c₃ = 1 →
      tetBary v₀ v₁ v₂ v₃ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃) = ![c₀, c₁, c₂, c₃]) ∧
    (∀ i : Fin 4, Continuous (fun x => tetBary v₀ v₁ v₂ v₃ x i)) := by
  have hsum : ∀ x, tetBary v₀ v₁ v₂ v₃ x 0 + tetBary v₀ v₁ v₂ v₃ x 1 +
      tetBary v₀ v₁ v₂ v₃ x 2 + tetBary v₀ v₁ v₂ v₃ x 3 = 1 := fun x => by
    simp only [tetBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hrec : ∀ x, tetBary v₀ v₁ v₂ v₃ x 0 • v₀ + tetBary v₀ v₁ v₂ v₃ x 1 • v₁ +
      tetBary v₀ v₁ v₂ v₃ x 2 • v₂ + tetBary v₀ v₁ v₂ v₃ x 3 • v₃ = x := fun x => by
    have hcr := cramer3_eq (r := x - v₀) hdet
    have h0 : tetBary v₀ v₁ v₂ v₃ x 0 =
        1 - tetBary v₀ v₁ v₂ v₃ x 1 - tetBary v₀ v₁ v₂ v₃ x 2 - tetBary v₀ v₁ v₂ v₃ x 3 := by
      linarith [hsum x]
    have heq : tetBary v₀ v₁ v₂ v₃ x 0 • v₀ + tetBary v₀ v₁ v₂ v₃ x 1 • v₁ +
        tetBary v₀ v₁ v₂ v₃ x 2 • v₂ + tetBary v₀ v₁ v₂ v₃ x 3 • v₃ - v₀ =
        tetBary v₀ v₁ v₂ v₃ x 1 • (v₁ - v₀) + tetBary v₀ v₁ v₂ v₃ x 2 • (v₂ - v₀) +
        tetBary v₀ v₁ v₂ v₃ x 3 • (v₃ - v₀) := by rw [h0]; module
    exact sub_left_inj.mp (heq.trans hcr)
  have huniq : ∀ (c₀ c₁ c₂ c₃ : ℝ), c₀ + c₁ + c₂ + c₃ = 1 →
      tetBary v₀ v₁ v₂ v₃ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃) = ![c₀, c₁, c₂, c₃] := by
    intro c₀ c₁ c₂ c₃ hc
    set x := c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃
    have hx_sub : x - v₀ = c₁ • (v₁ - v₀) + c₂ • (v₂ - v₀) + c₃ • (v₃ - v₀) := by
      have hc0 : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
      simp only [x, hc0]; module
    have h1 : tetBary v₀ v₁ v₂ v₃ x 1 = c₁ := by
      simp only [tetBary, Matrix.cons_val_one, Matrix.cons_val_zero, hx_sub]
      apply (div_eq_iff hdet).mpr
      simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : tetBary v₀ v₁ v₂ v₃ x 2 = c₂ := by
      simp only [tetBary, Matrix.cons_val, hx_sub]
      apply (div_eq_iff hdet).mpr
      simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h3 : tetBary v₀ v₁ v₂ v₃ x 3 = c₃ := by
      simp only [tetBary, Matrix.cons_val, hx_sub]
      apply (div_eq_iff hdet).mpr
      simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h0 : tetBary v₀ v₁ v₂ v₃ x 0 = c₀ := by linarith [hsum x]
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  have hcont_coord : ∀ k : Fin 3, Continuous (fun x : Point3 => x k) := fun k =>
    (EuclideanSpace.proj k).continuous
  have hcont_sub : ∀ k : Fin 3, Continuous (fun x : Point3 => x k - v₀ k) := fun k =>
    (hcont_coord k).sub continuous_const
  have hcont_det1 : Continuous (fun x : Point3 =>
      det3 (x - v₀) (v₂ - v₀) (v₃ - v₀) / det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀)) := by
    simp only [det3_eq_coords, PiLp.sub_apply]; fun_prop
  have hcont_det2 : Continuous (fun x : Point3 =>
      det3 (v₁ - v₀) (x - v₀) (v₃ - v₀) / det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀)) := by
    simp only [det3_eq_coords, PiLp.sub_apply]; fun_prop
  have hcont_det3 : Continuous (fun x : Point3 =>
      det3 (v₁ - v₀) (v₂ - v₀) (x - v₀) / det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀)) := by
    simp only [det3_eq_coords, PiLp.sub_apply]; fun_prop
  refine ⟨hsum, hrec, huniq, fun i => ?_⟩
  fin_cases i
  · exact ((continuous_const.sub hcont_det1).sub hcont_det2).sub hcont_det3
  · exact hcont_det1
  · exact hcont_det2
  · exact hcont_det3

private lemma tet_tri_noncol {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    cross3 (v₂ - v₁) (v₃ - v₁) ≠ 0 ∧
    cross3 (v₂ - v₀) (v₃ - v₀) ≠ 0 ∧
    cross3 (v₁ - v₀) (v₃ - v₀) ≠ 0 ∧
    cross3 (v₁ - v₀) (v₂ - v₀) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; apply hdet
    have h1 : inner ℝ (cross3 (v₂ - v₁) (v₃ - v₁)) (v₀ - v₁) = 0 := by rw [h0, inner_zero_left]
    have h2 : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) =
        -inner ℝ (cross3 (v₂ - v₁) (v₃ - v₁)) (v₀ - v₁) := by
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]; ring
    linarith
  · intro h0; apply hdet
    have h1 : inner ℝ (cross3 (v₂ - v₀) (v₃ - v₀)) (v₁ - v₀) = 0 := by rw [h0, inner_zero_left]
    have h2 : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) =
        inner ℝ (cross3 (v₂ - v₀) (v₃ - v₀)) (v₁ - v₀) := by
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]; ring
    linarith
  · intro h0; apply hdet
    have h1 : inner ℝ (cross3 (v₁ - v₀) (v₃ - v₀)) (v₂ - v₀) = 0 := by rw [h0, inner_zero_left]
    have h2 : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) =
        -inner ℝ (cross3 (v₁ - v₀) (v₃ - v₀)) (v₂ - v₀) := by
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]; ring
    linarith
  · intro h0; apply hdet
    rw [det3_eq_inner, h0, inner_zero_left]

private lemma tet_verts_ne {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  have hnc := tet_tri_noncol hdet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst h; apply hnc.2.2.2; apply point3_ext <;> simp
  · intro h; subst h; apply hnc.2.2.2; apply point3_ext <;> simp
  · intro h; subst h; apply hnc.2.2.1; apply point3_ext <;> simp
  · intro h; subst h; apply hnc.1; apply point3_ext <;> simp
  · intro h; subst h; apply hnc.1; apply point3_ext <;> simp
  · intro h; subst h; apply hnc.2.1; apply point3_ext <;> simp  <;> ring

private lemma fin4_perm_sum {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    f a + f b + f c + f d = f 0 + f 1 + f 2 + f 3 := by
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]; rfl
  have h1 : ∑ i : Fin 4, f i = f a + f b + f c + f d := by
    rw [← huniv, Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton, add_assoc, add_assoc]
  have h2 : ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
    rw [Fin.sum_univ_four]
  rw [← h1, h2]

private lemma fin4_perm_mem {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (i : Fin 4) : i = a ∨ i = b ∨ i = c ∨ i = d := by
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]; rfl
  have hi : i ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ i
  simpa using hi

private lemma tet_face_char {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0)
    (haff : ∀ (x y : Point3) (a b : ℝ), a + b = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (a • x + b • y) i =
        a * tetBary v₀ v₁ v₂ v₃ x i + b * tetBary v₀ v₁ v₂ v₃ y i)
    (T : ObstacleTriangle) (k a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c)
    (hTa : T.a = ![v₀, v₁, v₂, v₃] a) (hTb : T.b = ![v₀, v₁, v₂, v₃] b)
    (hTc : T.c = ![v₀, v₁, v₂, v₃] c) :
    (∀ x, x ∈ T.toSet ↔ (∀ i, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) ∧ tetBary v₀ v₁ v₂ v₃ x k = 0) ∧
    (∀ x, x ∈ T.relint ↔
      tetBary v₀ v₁ v₂ v₃ x k = 0 ∧ ∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ x i) := by
  obtain ⟨hsum, hrec, huniq, _⟩ := tetBary_props hdet
  let V : Fin 4 → Point3 := ![v₀, v₁, v₂, v₃]
  have hβ_sum4 : ∀ (f : Fin 4 → ℝ), f 0 + f 1 + f 2 + f 3 = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (f 0 • v₀ + f 1 • v₁ + f 2 • v₂ + f 3 • v₃) i = f i := by
    intro f hf i
    have h := congrFun (huniq (f 0) (f 1) (f 2) (f 3) hf) i
    rw [h]; fin_cases i <;> rfl
  have hV : ∀ r i : Fin 4, tetBary v₀ v₁ v₂ v₃ (V r) i = if i = r then 1 else 0 := fun r i => by
    have h := hβ_sum4 (fun j => if j = r then 1 else 0) (by fin_cases r <;> norm_num) i
    convert h using 2
    fin_cases r <;> simp [V]
  have hperm : ∀ x : Point3,
      x = tetBary v₀ v₁ v₂ v₃ x k • V k + tetBary v₀ v₁ v₂ v₃ x a • V a +
        tetBary v₀ v₁ v₂ v₃ x b • V b + tetBary v₀ v₁ v₂ v₃ x c • V c := by
    intro x
    have h := fin4_perm_sum (fun i => tetBary v₀ v₁ v₂ v₃ x i • V i) hka hkb hkc hab hac hbc
    rw [h]; exact (hrec x).symm
  have hsum_p : ∀ x : Point3,
      tetBary v₀ v₁ v₂ v₃ x k + tetBary v₀ v₁ v₂ v₃ x a +
        tetBary v₀ v₁ v₂ v₃ x b + tetBary v₀ v₁ v₂ v₃ x c = 1 := by
    intro x
    rw [fin4_perm_sum (fun i => tetBary v₀ v₁ v₂ v₃ x i) hka hkb hkc hab hac hbc]
    exact hsum x
  have hβ_comb : ∀ (u v w : ℝ), u + v + w = 1 → ∀ i : Fin 4,
      tetBary v₀ v₁ v₂ v₃ (u • T.a + v • T.b + w • T.c) i =
        (if i = a then u else 0) + (if i = b then v else 0) + (if i = c then w else 0) := by
    intro u v w h1 i
    let f : Fin 4 → ℝ := fun r =>
      (if r = a then u else 0) + (if r = b then v else 0) + (if r = c then w else 0)
    have hfk : f k = 0 := by simp [f, hka, hkb, hkc]
    have hfa : f a = u := by simp [f, hab, hac]
    have hfb : f b = v := by simp [f, hab.symm, hbc]
    have hfc : f c = w := by simp [f, hac.symm, hbc.symm]
    have hfsum : f 0 + f 1 + f 2 + f 3 = 1 := by
      rw [← fin4_perm_sum f hka hkb hkc hab hac hbc, hfk, hfa, hfb, hfc]; linarith
    have hpt : f 0 • v₀ + f 1 • v₁ + f 2 • v₂ + f 3 • v₃ = u • T.a + v • T.b + w • T.c := by
      have h := fin4_perm_sum (fun r => f r • V r) hka hkb hkc hab hac hbc
      rw [hfk, hfa, hfb, hfc, zero_smul, zero_add] at h
      dsimp only [V] at h
      rw [← hTa, ← hTb, ← hTc] at h
      exact h.symm
    rw [← hpt]; exact hβ_sum4 f hfsum i
  constructor
  · intro x
    constructor
    · intro hx
      have hcvx : Convex ℝ {y : Point3 |
          (∀ i, 0 ≤ tetBary v₀ v₁ v₂ v₃ y i) ∧ tetBary v₀ v₁ v₂ v₃ y k = 0} := by
        intro y hy z hz p q hp hq hpq
        refine ⟨fun i => ?_, ?_⟩
        · rw [haff y z p q hpq i]; nlinarith [hy.1 i, hz.1 i]
        · rw [haff y z p q hpq k, hy.2, hz.2]; ring
      have hsub : ({T.a, T.b, T.c} : Set Point3) ⊆
          {y | (∀ i, 0 ≤ tetBary v₀ v₁ v₂ v₃ y i) ∧ tetBary v₀ v₁ v₂ v₃ y k = 0} := by
        rintro y (rfl | rfl | rfl)
        · rw [hTa]; refine ⟨fun i => ?_, ?_⟩
          · change 0 ≤ tetBary v₀ v₁ v₂ v₃ (V a) i; rw [hV]; split_ifs <;> norm_num
          · change tetBary v₀ v₁ v₂ v₃ (V a) k = 0; rw [hV]; simp [hka]
        · rw [hTb]; refine ⟨fun i => ?_, ?_⟩
          · change 0 ≤ tetBary v₀ v₁ v₂ v₃ (V b) i; rw [hV]; split_ifs <;> norm_num
          · change tetBary v₀ v₁ v₂ v₃ (V b) k = 0; rw [hV]; simp [hkb]
        · rw [hTc]; refine ⟨fun i => ?_, ?_⟩
          · change 0 ≤ tetBary v₀ v₁ v₂ v₃ (V c) i; rw [hV]; split_ifs <;> norm_num
          · change tetBary v₀ v₁ v₂ v₃ (V c) k = 0; rw [hV]; simp [hkc]
      exact convexHull_min hsub hcvx hx
    · rintro ⟨hge, hk0⟩
      have hxp : x = tetBary v₀ v₁ v₂ v₃ x a • T.a + tetBary v₀ v₁ v₂ v₃ x b • T.b +
          tetBary v₀ v₁ v₂ v₃ x c • T.c := by
        rw [hTa, hTb, hTc]
        have := hperm x; rw [hk0, zero_smul, zero_add] at this; exact this
      have hsum3 : tetBary v₀ v₁ v₂ v₃ x a + tetBary v₀ v₁ v₂ v₃ x b +
          tetBary v₀ v₁ v₂ v₃ x c = 1 := by linarith [hsum_p x, hk0]
      have hc : Convex ℝ T.toSet := convex_convexHull ℝ _
      have ha : T.a ∈ T.toSet := subset_convexHull ℝ _ (by simp)
      have hb : T.b ∈ T.toSet := subset_convexHull ℝ _ (by simp)
      have hc' : T.c ∈ T.toSet := subset_convexHull ℝ _ (by simp)
      rw [hxp]
      set s := tetBary v₀ v₁ v₂ v₃ x a + tetBary v₀ v₁ v₂ v₃ x b
      by_cases hab0 : s = 0
      · have ha0 : tetBary v₀ v₁ v₂ v₃ x a = 0 := by linarith [hge a, hge b]
        have hb0 : tetBary v₀ v₁ v₂ v₃ x b = 0 := by linarith [hge a, hge b]
        have hc1 : tetBary v₀ v₁ v₂ v₃ x c = 1 := by linarith
        simpa [ha0, hb0, hc1] using hc'
      · have hp : 0 < s := lt_of_le_of_ne (add_nonneg (hge a) (hge b)) (Ne.symm hab0)
        have hm : (tetBary v₀ v₁ v₂ v₃ x a / s) • T.a + (tetBary v₀ v₁ v₂ v₃ x b / s) • T.b ∈
            T.toSet :=
          hc ha hb (div_nonneg (hge a) hp.le) (div_nonneg (hge b) hp.le)
            (by rw [← add_div, div_self hp.ne'])
        have hcomb : tetBary v₀ v₁ v₂ v₃ x a • T.a + tetBary v₀ v₁ v₂ v₃ x b • T.b +
            tetBary v₀ v₁ v₂ v₃ x c • T.c =
            s • ((tetBary v₀ v₁ v₂ v₃ x a / s) • T.a + (tetBary v₀ v₁ v₂ v₃ x b / s) • T.b) +
            tetBary v₀ v₁ v₂ v₃ x c • T.c := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
        rw [hcomb]; exact hc hm hc' hp.le (hge c) (by linarith)
  · intro x
    constructor
    · rintro ⟨u, v, w, hu, hv, hw, h1, rfl⟩
      refine ⟨?_, fun i hi => ?_⟩
      · simp [hβ_comb u v w h1 k, hka, hkb, hkc]
      · rw [hβ_comb u v w h1 i]
        have hall : i = a ∨ i = b ∨ i = c := by
          rcases fin4_perm_mem hka hkb hkc hab hac hbc i with rfl | h
          · exact absurd rfl hi
          · exact h
        rcases hall with rfl | rfl | rfl
        · simp [hab, hac, hu]
        · simp [hab.symm, hbc, hv]
        · simp [hac.symm, hbc.symm, hw]
    · rintro ⟨hk0, hpos⟩
      refine ⟨tetBary v₀ v₁ v₂ v₃ x a, tetBary v₀ v₁ v₂ v₃ x b, tetBary v₀ v₁ v₂ v₃ x c,
        hpos a hka.symm, hpos b hkb.symm, hpos c hkc.symm, by linarith [hsum_p x, hk0], ?_⟩
      rw [hTa, hTb, hTc]
      have := hperm x; rw [hk0, zero_smul, zero_add] at this; exact this

private lemma tet_edge_char {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0)
    (haff : ∀ (x y : Point3) (a b : ℝ), a + b = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (a • x + b • y) i =
        a * tetBary v₀ v₁ v₂ v₃ x i + b * tetBary v₀ v₁ v₂ v₃ y i)
    (e : ObstacleEdge) (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hea : e.a = ![v₀, v₁, v₂, v₃] a) (heb : e.b = ![v₀, v₁, v₂, v₃] b) :
    (∀ x, x ∈ e.toSet ↔
      (∀ i, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) ∧
        tetBary v₀ v₁ v₂ v₃ x c = 0 ∧ tetBary v₀ v₁ v₂ v₃ x d = 0) ∧
    (∀ x, x ∈ e.openSet ↔
      0 < tetBary v₀ v₁ v₂ v₃ x a ∧ 0 < tetBary v₀ v₁ v₂ v₃ x b ∧
        tetBary v₀ v₁ v₂ v₃ x c = 0 ∧ tetBary v₀ v₁ v₂ v₃ x d = 0) := by
  obtain ⟨hsum, hrec, huniq, _⟩ := tetBary_props hdet
  let V : Fin 4 → Point3 := ![v₀, v₁, v₂, v₃]
  have hβ_sum4 : ∀ (f : Fin 4 → ℝ), f 0 + f 1 + f 2 + f 3 = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (f 0 • v₀ + f 1 • v₁ + f 2 • v₂ + f 3 • v₃) i = f i := by
    intro f hf i
    have h := congrFun (huniq (f 0) (f 1) (f 2) (f 3) hf) i
    rw [h]; fin_cases i <;> rfl
  have hV : ∀ r i : Fin 4, tetBary v₀ v₁ v₂ v₃ (V r) i = if i = r then 1 else 0 := fun r i => by
    have h := hβ_sum4 (fun j => if j = r then 1 else 0) (by fin_cases r <;> norm_num) i
    convert h using 2
    fin_cases r <;> simp [V]
  have hperm : ∀ x : Point3,
      x = tetBary v₀ v₁ v₂ v₃ x a • V a + tetBary v₀ v₁ v₂ v₃ x b • V b +
        tetBary v₀ v₁ v₂ v₃ x c • V c + tetBary v₀ v₁ v₂ v₃ x d • V d := by
    intro x
    have h := fin4_perm_sum (fun i => tetBary v₀ v₁ v₂ v₃ x i • V i) hab hac had hbc hbd hcd
    rw [h]; exact (hrec x).symm
  have hsum_p : ∀ x : Point3,
      tetBary v₀ v₁ v₂ v₃ x a + tetBary v₀ v₁ v₂ v₃ x b +
        tetBary v₀ v₁ v₂ v₃ x c + tetBary v₀ v₁ v₂ v₃ x d = 1 := by
    intro x
    rw [fin4_perm_sum (fun i => tetBary v₀ v₁ v₂ v₃ x i) hab hac had hbc hbd hcd]
    exact hsum x
  have hβ_seg : ∀ (t : ℝ) (i : Fin 4),
      tetBary v₀ v₁ v₂ v₃ ((1 - t) • e.a + t • e.b) i =
        (if i = a then 1 - t else 0) + (if i = b then t else 0) := by
    intro t i
    rw [haff e.a e.b (1 - t) t (by ring) i, hea, heb, hV a i, hV b i]
    split_ifs <;> ring
  constructor
  · intro x
    rw [ObstacleEdge.toSet_eq_segment, segment_eq_image]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [hβ_seg t i]; split_ifs <;> linarith
      · simp [hβ_seg t c, hac.symm, hbc.symm]
      · simp [hβ_seg t d, had.symm, hbd.symm]
    · rintro ⟨hge, hc0, hd0⟩
      have hab1 : tetBary v₀ v₁ v₂ v₃ x a + tetBary v₀ v₁ v₂ v₃ x b = 1 := by
        linarith [hsum_p x, hc0, hd0]
      refine ⟨tetBary v₀ v₁ v₂ v₃ x b, ⟨hge b, by linarith [hge a]⟩, ?_⟩
      have h1 : 1 - tetBary v₀ v₁ v₂ v₃ x b = tetBary v₀ v₁ v₂ v₃ x a := by linarith
      dsimp only
      rw [h1, hea, heb]
      have := hperm x; simp only [hc0, hd0, zero_smul, add_zero] at this; exact this.symm
  · intro x
    rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hβ_seg t a, hab, ht1]
      · simp [hβ_seg t b, hab.symm, ht0]
      · simp [hβ_seg t c, hac.symm, hbc.symm]
      · simp [hβ_seg t d, had.symm, hbd.symm]
    · rintro ⟨ha0, hb0, hc0, hd0⟩
      have hab1 : tetBary v₀ v₁ v₂ v₃ x a + tetBary v₀ v₁ v₂ v₃ x b = 1 := by
        linarith [hsum_p x, hc0, hd0]
      refine ⟨tetBary v₀ v₁ v₂ v₃ x b, ⟨hb0, by linarith⟩, ?_⟩
      have h1 : 1 - tetBary v₀ v₁ v₂ v₃ x b = tetBary v₀ v₁ v₂ v₃ x a := by linarith
      dsimp only
      rw [h1, hea, heb]
      have := hperm x; simp only [hc0, hd0, zero_smul, add_zero] at this; exact this.symm

private lemma tet_body_props {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    let bodySet : Set Point3 := convexHull ℝ ({v₀, v₁, v₂, v₃} : Set Point3)
    (∀ (x y : Point3) (a b : ℝ), a + b = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (a • x + b • y) i =
        a * tetBary v₀ v₁ v₂ v₃ x i + b * tetBary v₀ v₁ v₂ v₃ y i) ∧
    (∀ x, x ∈ bodySet ↔ ∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) ∧
    (∀ x, x ∈ interior bodySet ↔ ∀ i : Fin 4, 0 < tetBary v₀ v₁ v₂ v₃ x i) ∧
    IsCompact bodySet ∧
    closure (interior bodySet) = bodySet ∧
    (∀ x, x ∈ frontier bodySet ↔
      (∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) ∧ ∃ i : Fin 4, tetBary v₀ v₁ v₂ v₃ x i = 0) := by
  intro bodySet
  obtain ⟨hsum, hrec, huniq, hcont⟩ := tetBary_props hdet
  have hβ_add_lin : ∀ (x y : Point3) (a b : ℝ), a + b = 1 →
      ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ (a • x + b • y) i =
        a * tetBary v₀ v₁ v₂ v₃ x i + b * tetBary v₀ v₁ v₂ v₃ y i := by
    intro x y a b hab i
    have h1 : (a * tetBary v₀ v₁ v₂ v₃ x 0 + b * tetBary v₀ v₁ v₂ v₃ y 0) +
        (a * tetBary v₀ v₁ v₂ v₃ x 1 + b * tetBary v₀ v₁ v₂ v₃ y 1) +
        (a * tetBary v₀ v₁ v₂ v₃ x 2 + b * tetBary v₀ v₁ v₂ v₃ y 2) +
        (a * tetBary v₀ v₁ v₂ v₃ x 3 + b * tetBary v₀ v₁ v₂ v₃ y 3) = 1 := by
      linear_combination a * hsum x + b * hsum y + hab
    have hlin : a • x + b • y =
        (a * tetBary v₀ v₁ v₂ v₃ x 0 + b * tetBary v₀ v₁ v₂ v₃ y 0) • v₀ +
        (a * tetBary v₀ v₁ v₂ v₃ x 1 + b * tetBary v₀ v₁ v₂ v₃ y 1) • v₁ +
        (a * tetBary v₀ v₁ v₂ v₃ x 2 + b * tetBary v₀ v₁ v₂ v₃ y 2) • v₂ +
        (a * tetBary v₀ v₁ v₂ v₃ x 3 + b * tetBary v₀ v₁ v₂ v₃ y 3) • v₃ := by
      conv_lhs => rw [← hrec x, ← hrec y]
      module
    have h := congrFun (huniq _ _ _ _ h1) i
    rw [← hlin] at h; rw [h]
    fin_cases i <;> rfl
  have hbody_iff : ∀ x, x ∈ bodySet ↔ ∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i := by
    intro x
    constructor
    · intro hx
      have hcvx : Convex ℝ {y : Point3 | ∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ y i} :=
        fun y hy z hz a b ha hb hab i => by rw [hβ_add_lin y z a b hab i]; nlinarith [hy i, hz i]
      have hsub : ({v₀, v₁, v₂, v₃} : Set Point3) ⊆
          {y : Point3 | ∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ y i} := by
        rintro y (rfl | rfl | rfl | rfl) i
        · have h := congrFun (huniq 1 0 0 0 (by norm_num)) i
          simp only [one_smul, zero_smul, add_zero] at h
          rw [h]; fin_cases i <;> norm_num
        · have h := congrFun (huniq 0 1 0 0 (by norm_num)) i
          simp only [one_smul, zero_smul, zero_add, add_zero] at h
          rw [h]; fin_cases i <;> norm_num
        · have h := congrFun (huniq 0 0 1 0 (by norm_num)) i
          simp only [one_smul, zero_smul, zero_add, add_zero] at h
          rw [h]; fin_cases i <;> norm_num
        · have h := congrFun (huniq 0 0 0 1 (by norm_num)) i
          simp only [one_smul, zero_smul, zero_add] at h
          rw [h]; fin_cases i <;> norm_num
      exact convexHull_min hsub hcvx hx
    · intro hβ
      have hc : Convex ℝ bodySet := convex_convexHull ℝ _
      have hv0 : v₀ ∈ bodySet := subset_convexHull ℝ _ (by simp)
      have hv1 : v₁ ∈ bodySet := subset_convexHull ℝ _ (by simp)
      have hv2 : v₂ ∈ bodySet := subset_convexHull ℝ _ (by simp)
      have hv3 : v₃ ∈ bodySet := subset_convexHull ℝ _ (by simp)
      rw [← hrec x]
      set s01 := tetBary v₀ v₁ v₂ v₃ x 0 + tetBary v₀ v₁ v₂ v₃ x 1
      set s23 := tetBary v₀ v₁ v₂ v₃ x 2 + tetBary v₀ v₁ v₂ v₃ x 3
      have hs01 : 0 ≤ s01 := add_nonneg (hβ 0) (hβ 1)
      have hs23 : 0 ≤ s23 := add_nonneg (hβ 2) (hβ 3)
      have htot : s01 + s23 = 1 := by linarith [hsum x]
      have h01 : ∃ p01 ∈ bodySet,
          s01 • p01 = tetBary v₀ v₁ v₂ v₃ x 0 • v₀ + tetBary v₀ v₁ v₂ v₃ x 1 • v₁ := by
        by_cases h0 : s01 = 0
        · refine ⟨v₀, hv0, ?_⟩
          have hb0 : tetBary v₀ v₁ v₂ v₃ x 0 = 0 := by linarith [hβ 0, hβ 1]
          have hb1 : tetBary v₀ v₁ v₂ v₃ x 1 = 0 := by linarith [hβ 0, hβ 1]
          simp [h0, hb0, hb1]
        · have hp : 0 < s01 := lt_of_le_of_ne hs01 (Ne.symm h0)
          refine ⟨(tetBary v₀ v₁ v₂ v₃ x 0 / s01) • v₀ + (tetBary v₀ v₁ v₂ v₃ x 1 / s01) • v₁,
            hc hv0 hv1 (div_nonneg (hβ 0) hp.le) (div_nonneg (hβ 1) hp.le)
              (by rw [← add_div, div_self hp.ne']), ?_⟩
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
      have h23 : ∃ p23 ∈ bodySet,
          s23 • p23 = tetBary v₀ v₁ v₂ v₃ x 2 • v₂ + tetBary v₀ v₁ v₂ v₃ x 3 • v₃ := by
        by_cases h0 : s23 = 0
        · refine ⟨v₂, hv2, ?_⟩
          have hb2 : tetBary v₀ v₁ v₂ v₃ x 2 = 0 := by linarith [hβ 2, hβ 3]
          have hb3 : tetBary v₀ v₁ v₂ v₃ x 3 = 0 := by linarith [hβ 2, hβ 3]
          simp [h0, hb2, hb3]
        · have hp : 0 < s23 := lt_of_le_of_ne hs23 (Ne.symm h0)
          refine ⟨(tetBary v₀ v₁ v₂ v₃ x 2 / s23) • v₂ + (tetBary v₀ v₁ v₂ v₃ x 3 / s23) • v₃,
            hc hv2 hv3 (div_nonneg (hβ 2) hp.le) (div_nonneg (hβ 3) hp.le)
              (by rw [← add_div, div_self hp.ne']), ?_⟩
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
      rcases h01 with ⟨p01, hp01, hp01_eq⟩
      rcases h23 with ⟨p23, hp23, hp23_eq⟩
      have hcomb : tetBary v₀ v₁ v₂ v₃ x 0 • v₀ + tetBary v₀ v₁ v₂ v₃ x 1 • v₁ +
          tetBary v₀ v₁ v₂ v₃ x 2 • v₂ + tetBary v₀ v₁ v₂ v₃ x 3 • v₃ =
          s01 • p01 + s23 • p23 := by rw [hp01_eq, hp23_eq]; abel
      rw [hcomb]; exact hc hp01 hp23 hs01 hs23 htot
  let ctr : Point3 := (1 / 4 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ + (1 / 4 : ℝ) • v₃
  have hβ_ctr : ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ ctr i = 1 / 4 := fun i => by
    have h := congrFun (huniq (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)) i
    change tetBary v₀ v₁ v₂ v₃ ((1 / 4 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ +
      (1 / 4 : ℝ) • v₃) i = 1 / 4
    rw [h]; fin_cases i <;> rfl
  have hint_iff : ∀ x, x ∈ interior bodySet ↔ ∀ i : Fin 4, 0 < tetBary v₀ v₁ v₂ v₃ x i := by
    intro x
    let U : Set Point3 := {y | ∀ i : Fin 4, 0 < tetBary v₀ v₁ v₂ v₃ y i}
    have hUopen : IsOpen U := by
      have hEq : U = ⋂ i : Fin 4, (fun y => tetBary v₀ v₁ v₂ v₃ y i) ⁻¹' Ioi (0 : ℝ) := by
        ext y; simp [U]
      rw [hEq]; exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (hcont i)
    have hUsub : U ⊆ bodySet := fun y hy => (hbody_iff y).mpr fun i => (hy i).le
    constructor
    · intro hx i
      have hle : 0 ≤ tetBary v₀ v₁ v₂ v₃ x i := (hbody_iff x).mp (interior_subset hx) i
      by_contra hnpos; push Not at hnpos
      have hzero : tetBary v₀ v₁ v₂ v₃ x i = 0 := le_antisymm hnpos hle
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
      have hne_ctr : x ≠ ctr := fun h => by
        have := hβ_ctr i; rw [← h, hzero] at this; norm_num at this
      have hnorm_pos : 0 < ‖x - ctr‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ctr)
      let t : ℝ := ε / (2 * ‖x - ctr‖)
      have ht : 0 < t := by positivity
      let y : Point3 := (1 + t) • x + (-t) • ctr
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = t • (x - ctr) := by simp only [y]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hcalc : t * ‖x - ctr‖ = ε / 2 := by dsimp only [t]; field_simp [hnorm_pos.ne']
        linarith
      have hy_ge := (hbody_iff y).mp (interior_subset (hball hy_ball)) i
      have hy_β := hβ_add_lin x ctr (1 + t) (-t) (by ring) i
      rw [hzero, hβ_ctr i] at hy_β; linarith
    · intro hx; exact interior_maximal hUsub hUopen hx
  have hcomp : IsCompact bodySet :=
    (Set.Finite.isCompact_convexHull ℝ (by simp : ({v₀, v₁, v₂, v₃} : Set Point3).Finite))
  have hreg : closure (interior bodySet) = bodySet := by
    apply Subset.antisymm (closure_minimal interior_subset hcomp.isClosed)
    intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖ctr - x‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : Point3 := (1 - t) • x + t • ctr
    refine ⟨y, (hint_iff y).mpr fun i => ?_, ?_⟩
    · rw [hβ_add_lin x ctr (1 - t) t (by ring) i, hβ_ctr i]
      have := (hbody_iff x).mp hx i; nlinarith
    · rw [dist_comm, dist_eq_norm]
      have hsub : y - x = t • (ctr - x) := by simp only [y]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have ht2 : t ≤ ε / (2 * (‖ctr - x‖ + 1)) := min_le_right _ _
      have hden : 0 < ‖ctr - x‖ + 1 := by positivity
      have h1 : t * ‖ctr - x‖ ≤ t * (‖ctr - x‖ + 1) := by nlinarith [norm_nonneg (ctr - x)]
      have h2 : t * (‖ctr - x‖ + 1) ≤ ε / 2 := by
        calc t * (‖ctr - x‖ + 1) ≤ (ε / (2 * (‖ctr - x‖ + 1))) * (‖ctr - x‖ + 1) :=
              mul_le_mul_of_nonneg_right ht2 hden.le
          _ = ε / 2 := by field_simp [hden.ne']
      linarith
  have hfr_iff : ∀ x, x ∈ frontier bodySet ↔
      (∀ i : Fin 4, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) ∧ ∃ i : Fin 4, tetBary v₀ v₁ v₂ v₃ x i = 0 := by
    intro x; rw [frontier, hcomp.isClosed.closure_eq, mem_sdiff, hbody_iff, hint_iff]
    constructor
    · rintro ⟨hge, hnot⟩; push Not at hnot; rcases hnot with ⟨i, hi⟩
      exact ⟨hge, i, le_antisymm hi (hge i)⟩
    · rintro ⟨hge, i, hi⟩; exact ⟨hge, fun hpos => lt_irrefl 0 (hi ▸ hpos i)⟩
  exact ⟨hβ_add_lin, hbody_iff, hint_iff, hcomp, hreg, hfr_iff⟩

private lemma tet_face_local_of_lin {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0)
    (k : Fin 4) (T : ObstacleTriangle) (c : ℝ)
    (hlin : ∀ x q : Point3, inner ℝ T.normal (x - q) =
      c * (tetBary v₀ v₁ v₂ v₃ x k - tetBary v₀ v₁ v₂ v₃ q k))
    (hcne : c ≠ 0) :
    let bodySet : Set Point3 := convexHull ℝ ({v₀, v₁, v₂, v₃} : Set Point3)
    (∀ q, tetBary v₀ v₁ v₂ v₃ q k = 0 → (∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ q i) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ ε > 0,
        ∀ x : Point3, ‖x - q‖ < ε → 0 < s * inner ℝ T.normal (x - q) → x ∈ interior bodySet) ∧
    (∀ q, tetBary v₀ v₁ v₂ v₃ q k = 0 → (∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ q i) →
      ∃ r > 0, ∀ x u : Point3, ‖x - q‖ < r → inner ℝ T.normal u = 0 → ‖u‖ < r →
        x ∈ interior bodySet → x + u ∈ interior bodySet) := by
  intro bodySet
  obtain ⟨_, _, _, hcont⟩ := tetBary_props hdet
  obtain ⟨_, _, hint_iff, _, _, _⟩ := tet_body_props hdet
  have hball_pos : ∀ q : Point3, (∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ q i) →
      ∃ δ > 0, ∀ y : Point3, ‖y - q‖ < δ → ∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ y i := by
    intro q hq
    let U : Set Point3 := ⋂ i ∈ (Finset.univ.filter (· ≠ k) : Set (Fin 4)),
      (fun y => tetBary v₀ v₁ v₂ v₃ y i) ⁻¹' Ioi (0 : ℝ)
    have hUopen : IsOpen U :=
      (Finset.finite_toSet _).isOpen_biInter fun i _ => isOpen_Ioi.preimage (hcont i)
    have hqU : q ∈ U := Set.mem_iInter₂.mpr fun i hi => hq i (Finset.mem_filter.mp hi).2
    rcases Metric.isOpen_iff.mp hUopen q hqU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun y hy i hi => ?_⟩
    have hyU := hball (by rwa [Metric.mem_ball, dist_eq_norm])
    exact Set.mem_iInter₂.mp hyU i (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hi⟩))
  constructor
  · intro q hqk hqpos
    rcases hball_pos q hqpos with ⟨δ, hδ, hδ_pos⟩
    let s : ℝ := if 0 < c then 1 else -1
    have hsc : 0 < s * c := by
      dsimp only [s]; split_ifs with h
      · linarith
      · have : c < 0 := lt_of_le_of_ne (not_lt.mp h) hcne; linarith
    refine ⟨s, by dsimp only [s]; split_ifs <;> simp, δ, hδ, fun x hx hside => ?_⟩
    rw [hint_iff]
    intro i
    by_cases hik : i = k
    · rw [hik]
      rw [hlin x q, hqk, sub_zero] at hside
      have hmul : 0 < (s * c) * tetBary v₀ v₁ v₂ v₃ x k := by linarith
      exact (pos_iff_pos_of_mul_pos hmul).mp hsc
    · exact hδ_pos x hx i hik
  · intro q _ hqpos
    rcases hball_pos q hqpos with ⟨δ, hδ, hδ_pos⟩
    refine ⟨δ / 2, half_pos hδ, fun x u hxq hu_orth hu_norm hxint => ?_⟩
    rw [hint_iff] at hxint ⊢
    intro i
    by_cases hik : i = k
    · rw [hik]
      have hdiff := hlin (x + u) x
      rw [add_sub_cancel_left, hu_orth] at hdiff
      have hβeq : tetBary v₀ v₁ v₂ v₃ (x + u) k = tetBary v₀ v₁ v₂ v₃ x k := by
        have := (mul_eq_zero.mp hdiff.symm).resolve_left hcne
        linarith
      rw [hβeq]; exact hxint k
    · refine hδ_pos (x + u) ?_ i hik
      calc ‖x + u - q‖ = ‖(x - q) + u‖ := by congr 1; abel
        _ ≤ ‖x - q‖ + ‖u‖ := norm_add_le _ _
        _ < δ := by linarith

private lemma tet_edge_local {v₀ v₁ v₂ v₃ : Point3}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0)
    (e : ObstacleEdge) (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hea : e.a = ![v₀, v₁, v₂, v₃] a) (heb : e.b = ![v₀, v₁, v₂, v₃] b) :
    let bodySet : Set Point3 := convexHull ℝ ({v₀, v₁, v₂, v₃} : Set Point3)
    (∀ q, 0 < tetBary v₀ v₁ v₂ v₃ q a → 0 < tetBary v₀ v₁ v₂ v₃ q b →
      tetBary v₀ v₁ v₂ v₃ q c = 0 → tetBary v₀ v₁ v₂ v₃ q d = 0 →
      ∃ (w : Point3) (ε : ℝ), 0 < ε ∧
        ∀ s t : ℝ, |s| < ε → 0 < t → t < ε → q + s • e.dir + t • w ∈ interior bodySet) ∧
    (∀ q, 0 < tetBary v₀ v₁ v₂ v₃ q a → 0 < tetBary v₀ v₁ v₂ v₃ q b →
      tetBary v₀ v₁ v₂ v₃ q c = 0 → tetBary v₀ v₁ v₂ v₃ q d = 0 →
      ∃ r > 0, ∀ x : Point3, ∀ s : ℝ, ‖x - q‖ < r → |s| < r →
        x ∈ interior bodySet → x + s • e.dir ∈ interior bodySet) := by
  intro bodySet
  obtain ⟨hsum, hrec, huniq, hcont⟩ := tetBary_props hdet
  obtain ⟨hβ_add_lin, _, hint_iff, _, _, _⟩ := tet_body_props hdet
  let ctr : Point3 := (1 / 4 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ + (1 / 4 : ℝ) • v₃
  have hβ_ctr : ∀ i : Fin 4, tetBary v₀ v₁ v₂ v₃ ctr i = 1 / 4 := fun i => by
    have h := congrFun (huniq (1 / 4) (1 / 4) (1 / 4) (1 / 4) (by norm_num)) i
    change tetBary v₀ v₁ v₂ v₃ ((1 / 4 : ℝ) • v₀ + (1 / 4 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ +
      (1 / 4 : ℝ) • v₃) i = 1 / 4
    rw [h]; fin_cases i <;> rfl
  have hβ_dir : ∀ (x : Point3) (s : ℝ) (i : Fin 4),
      tetBary v₀ v₁ v₂ v₃ (x + s • e.dir) i =
        tetBary v₀ v₁ v₂ v₃ x i + (if i = b then s else 0) - (if i = a then s else 0) := by
    intro x s i
    let V : Fin 4 → Point3 := ![v₀, v₁, v₂, v₃]
    let f : Fin 4 → ℝ := fun r =>
      tetBary v₀ v₁ v₂ v₃ x r + (if r = b then s else 0) - (if r = a then s else 0)
    have hfa : f a = tetBary v₀ v₁ v₂ v₃ x a - s := by simp [f, hab]
    have hfb : f b = tetBary v₀ v₁ v₂ v₃ x b + s := by simp [f, hab.symm]
    have hfc : f c = tetBary v₀ v₁ v₂ v₃ x c := by simp [f, hbc.symm, hac.symm]
    have hfd : f d = tetBary v₀ v₁ v₂ v₃ x d := by simp [f, hbd.symm, had.symm]
    have hfsum : f 0 + f 1 + f 2 + f 3 = 1 := by
      rw [← fin4_perm_sum f hab hac had hbc hbd hcd, hfa, hfb, hfc, hfd]
      have hx := fin4_perm_sum (fun r => tetBary v₀ v₁ v₂ v₃ x r) hab hac had hbc hbd hcd
      linarith [hsum x]
    have hpt : f 0 • v₀ + f 1 • v₁ + f 2 • v₂ + f 3 • v₃ = x + s • e.dir := by
      have h1 := fin4_perm_sum (fun r => f r • V r) hab hac had hbc hbd hcd
      have h2 := fin4_perm_sum (fun r => tetBary v₀ v₁ v₂ v₃ x r • V r) hab hac had hbc hbd hcd
      have h1' : f 0 • v₀ + f 1 • v₁ + f 2 • v₂ + f 3 • v₃ =
          f a • V a + f b • V b + f c • V c + f d • V d := h1.symm
      have h2' : x = tetBary v₀ v₁ v₂ v₃ x a • V a + tetBary v₀ v₁ v₂ v₃ x b • V b +
          tetBary v₀ v₁ v₂ v₃ x c • V c + tetBary v₀ v₁ v₂ v₃ x d • V d := by
        rw [h2]; exact (hrec x).symm
      rw [h1', hfa, hfb, hfc, hfd, ObstacleEdge.dir_eq_sub, hea, heb]
      conv_rhs => rw [h2']
      change (tetBary v₀ v₁ v₂ v₃ x a - s) • V a + (tetBary v₀ v₁ v₂ v₃ x b + s) • V b +
          tetBary v₀ v₁ v₂ v₃ x c • V c + tetBary v₀ v₁ v₂ v₃ x d • V d =
        tetBary v₀ v₁ v₂ v₃ x a • V a + tetBary v₀ v₁ v₂ v₃ x b • V b +
          tetBary v₀ v₁ v₂ v₃ x c • V c + tetBary v₀ v₁ v₂ v₃ x d • V d + s • (V b - V a)
      module
    have h := congrFun (huniq (f 0) (f 1) (f 2) (f 3) hfsum) i
    rw [hpt] at h; rw [h]; fin_cases i <;> rfl
  have hall4 : ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d :=
    fin4_perm_mem hab hac had hbc hbd hcd
  constructor
  · intro q hqa hqb hqc hqd
    let ε : ℝ := min (1 / 2) (min (tetBary v₀ v₁ v₂ v₃ q a) (tetBary v₀ v₁ v₂ v₃ q b) / 4)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    refine ⟨ctr - q, ε, hε, fun s t hs ht0 ht1 => ?_⟩
    rw [hint_iff]
    intro i
    have hpt : q + s • e.dir + t • (ctr - q) = ((1 - t) • q + t • ctr) + s • e.dir := by module
    rw [hpt, hβ_dir, hβ_add_lin q ctr (1 - t) t (by ring) i, hβ_ctr i]
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ min (tetBary v₀ v₁ v₂ v₃ q a) (tetBary v₀ v₁ v₂ v₃ q b) / 4 :=
      min_le_right _ _
    have hml := min_le_left (tetBary v₀ v₁ v₂ v₃ q a) (tetBary v₀ v₁ v₂ v₃ q b)
    have hmr := min_le_right (tetBary v₀ v₁ v₂ v₃ q a) (tetBary v₀ v₁ v₂ v₃ q b)
    have hεa : ε ≤ tetBary v₀ v₁ v₂ v₃ q a / 4 := by linarith
    have hεb : ε ≤ tetBary v₀ v₁ v₂ v₃ q b / 4 := by linarith
    have hs' := abs_lt.mp hs
    rcases hall4 i with rfl | rfl | rfl | rfl
    · simp only [hab, ↓reduceIte]; nlinarith
    · simp only [hab.symm, ↓reduceIte]; nlinarith
    · simp only [hbc.symm, hac.symm, ↓reduceIte, hqc]; linarith
    · simp only [hbd.symm, had.symm, ↓reduceIte, hqd]; linarith
  · intro q hqa hqb _ _
    let U : Set Point3 := (fun y => tetBary v₀ v₁ v₂ v₃ y a) ⁻¹' Ioi (0 : ℝ) ∩
      (fun y => tetBary v₀ v₁ v₂ v₃ y b) ⁻¹' Ioi (0 : ℝ)
    have hUopen : IsOpen U := (isOpen_Ioi.preimage (hcont a)).inter (isOpen_Ioi.preimage (hcont b))
    rcases Metric.isOpen_iff.mp hUopen q ⟨hqa, hqb⟩ with ⟨δ, hδ, hball⟩
    let r : ℝ := δ / (2 * (‖e.dir‖ + 1))
    have hr : 0 < r := by positivity
    refine ⟨r, hr, fun x s hxq hs hxint => ?_⟩
    rw [hint_iff] at hxint ⊢
    intro i
    rcases hall4 i with rfl | rfl | rfl | rfl
    · have hmem : x + s • e.dir ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x + s • e.dir - q‖ ≤ ‖x - q‖ + |s| * ‖e.dir‖ := by
          calc ‖x + s • e.dir - q‖ = ‖(x - q) + s • e.dir‖ := by congr 1; abel
            _ ≤ ‖x - q‖ + ‖s • e.dir‖ := norm_add_le _ _
            _ = ‖x - q‖ + |s| * ‖e.dir‖ := by rw [norm_smul, Real.norm_eq_abs]
        have h2 : r * (‖e.dir‖ + 1) = δ / 2 := by
          dsimp only [r]; field_simp [(show 0 < ‖e.dir‖ + 1 by positivity).ne']
        nlinarith [norm_nonneg e.dir]
      exact (hball hmem).1
    · have hmem : x + s • e.dir ∈ Metric.ball q δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖x + s • e.dir - q‖ ≤ ‖x - q‖ + |s| * ‖e.dir‖ := by
          calc ‖x + s • e.dir - q‖ = ‖(x - q) + s • e.dir‖ := by congr 1; abel
            _ ≤ ‖x - q‖ + ‖s • e.dir‖ := norm_add_le _ _
            _ = ‖x - q‖ + |s| * ‖e.dir‖ := by rw [norm_smul, Real.norm_eq_abs]
        have h2 : r * (‖e.dir‖ + 1) = δ / 2 := by
          dsimp only [r]; field_simp [(show 0 < ‖e.dir‖ + 1 by positivity).ne']
        nlinarith [norm_nonneg e.dir]
      exact (hball hmem).2
    · rw [hβ_dir]; simp [hbc.symm, hac.symm, hxint i]
    · rw [hβ_dir]; simp [hbd.symm, had.symm, hxint i]

public section

/-- Construct a genuine compact regular-closed tetrahedral `PolyhedralObstacle` from any four
non-coplanar points `(v₀, v₁, v₂, v₃)` (`det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0`). -/
noncomputable def PolyhedralObstacle.ofTetrahedron (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) : PolyhedralObstacle := by
  classical
  let D := det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀)
  obtain ⟨hsum, hrec, huniq, _⟩ := tetBary_props hdet
  have hnc := tet_tri_noncol hdet
  have hne := tet_verts_ne hdet
  let bodySet : Set Point3 := convexHull ℝ ({v₀, v₁, v₂, v₃} : Set Point3)
  obtain ⟨hβ_add_lin, _, _, hcomp, hreg, hfr_iff⟩ := tet_body_props hdet
  let T₀ : ObstacleTriangle := ⟨v₁, v₂, v₃, hnc.1⟩
  let T₁ : ObstacleTriangle := ⟨v₀, v₂, v₃, hnc.2.1⟩
  let T₂ : ObstacleTriangle := ⟨v₀, v₁, v₃, hnc.2.2.1⟩
  let T₃ : ObstacleTriangle := ⟨v₀, v₁, v₂, hnc.2.2.2⟩
  let e01 : ObstacleEdge := ⟨v₀, v₁, hne.1⟩
  let e02 : ObstacleEdge := ⟨v₀, v₂, hne.2.1⟩
  let e03 : ObstacleEdge := ⟨v₀, v₃, hne.2.2.1⟩
  let e12 : ObstacleEdge := ⟨v₁, v₂, hne.2.2.2.1⟩
  let e13 : ObstacleEdge := ⟨v₁, v₃, hne.2.2.2.2.1⟩
  let e23 : ObstacleEdge := ⟨v₂, v₃, hne.2.2.2.2.2⟩
  have hT₀ := tet_face_char hdet hβ_add_lin T₀ 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hT₁ := tet_face_char hdet hβ_add_lin T₁ 1 0 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hT₂ := tet_face_char hdet hβ_add_lin T₂ 2 0 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have hT₃ := tet_face_char hdet hβ_add_lin T₃ 3 0 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have he01 := tet_edge_char hdet hβ_add_lin e01 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he02 := tet_edge_char hdet hβ_add_lin e02 0 2 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he03 := tet_edge_char hdet hβ_add_lin e03 0 3 1 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he12 := tet_edge_char hdet hβ_add_lin e12 1 2 0 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he13 := tet_edge_char hdet hβ_add_lin e13 1 3 0 2 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have he23 := tet_edge_char hdet hβ_add_lin e23 2 3 0 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hlin_T0 : ∀ x q : Point3,
      inner ℝ T₀.normal (x - q) = (-D) * (tetBary v₀ v₁ v₂ v₃ x 0 - tetBary v₀ v₁ v₂ v₃ q 0) := by
    intro x q
    have hcalc : ∀ y : Point3, inner ℝ T₀.normal (y - v₁) = (-D) * tetBary v₀ v₁ v₂ v₃ y 0 := by
      intro y
      have hy : y - v₁ = tetBary v₀ v₁ v₂ v₃ y 0 • (v₀ - v₁) +
          tetBary v₀ v₁ v₂ v₃ y 2 • (v₂ - v₁) + tetBary v₀ v₁ v₂ v₃ y 3 • (v₃ - v₁) := by
        have h1 : tetBary v₀ v₁ v₂ v₃ y 1 = 1 - tetBary v₀ v₁ v₂ v₃ y 0 -
            tetBary v₀ v₁ v₂ v₃ y 2 - tetBary v₀ v₁ v₂ v₃ y 3 := by linarith [hsum y]
        conv_lhs => rw [← hrec y, h1]
        module
      rw [hy, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right]
      have h2 : inner ℝ T₀.normal (v₂ - v₁) = 0 := inner_cross3_left _ _
      have h3 : inner ℝ T₀.normal (v₃ - v₁) = 0 := inner_cross3_right _ _
      have h0 : inner ℝ T₀.normal (v₀ - v₁) = -D := by
        simp only [T₀, ObstacleTriangle.normal_eq_cross3, D, det3_eq_coords, inner_point3,
          cross3_zero, cross3_one, cross3_two, PiLp.sub_apply]; ring
      rw [h0, h2, h3]; ring
    rw [show x - q = (x - v₁) - (q - v₁) by abel, inner_sub_right, hcalc x, hcalc q]; ring
  have hlin_T1 : ∀ x q : Point3,
      inner ℝ T₁.normal (x - q) = D * (tetBary v₀ v₁ v₂ v₃ x 1 - tetBary v₀ v₁ v₂ v₃ q 1) := by
    intro x q
    have hcalc : ∀ y : Point3, inner ℝ T₁.normal (y - v₀) = D * tetBary v₀ v₁ v₂ v₃ y 1 := by
      intro y
      simp only [T₁, ObstacleTriangle.normal_eq_cross3, tetBary, D, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [mul_div_cancel₀ _ hdet]
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]; ring
    rw [show x - q = (x - v₀) - (q - v₀) by abel, inner_sub_right, hcalc x, hcalc q]; ring
  have hlin_T2 : ∀ x q : Point3,
      inner ℝ T₂.normal (x - q) = (-D) * (tetBary v₀ v₁ v₂ v₃ x 2 - tetBary v₀ v₁ v₂ v₃ q 2) := by
    intro x q
    have hcalc : ∀ y : Point3, inner ℝ T₂.normal (y - v₀) = (-D) * tetBary v₀ v₁ v₂ v₃ y 2 := by
      intro y
      simp only [T₂, ObstacleTriangle.normal_eq_cross3, tetBary, D, Matrix.cons_val]
      rw [neg_mul, mul_div_cancel₀ _ hdet]
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]; ring
    rw [show x - q = (x - v₀) - (q - v₀) by abel, inner_sub_right, hcalc x, hcalc q]; ring
  have hlin_T3 : ∀ x q : Point3,
      inner ℝ T₃.normal (x - q) = D * (tetBary v₀ v₁ v₂ v₃ x 3 - tetBary v₀ v₁ v₂ v₃ q 3) := by
    intro x q
    have hcalc : ∀ y : Point3, inner ℝ T₃.normal (y - v₀) = D * tetBary v₀ v₁ v₂ v₃ y 3 := by
      intro y
      simp only [T₃, ObstacleTriangle.normal_eq_cross3, tetBary, D, Matrix.cons_val]
      rw [mul_div_cancel₀ _ hdet]
      simp only [det3_eq_coords, inner_point3, cross3_zero, cross3_one, cross3_two,
        PiLp.sub_apply]
    rw [show x - q = (x - v₀) - (q - v₀) by abel, inner_sub_right, hcalc x, hcalc q]; ring
  have hT0_loc := tet_face_local_of_lin hdet 0 T₀ (-D) hlin_T0 (neg_ne_zero.mpr hdet)
  have hT1_loc := tet_face_local_of_lin hdet 1 T₁ D hlin_T1 hdet
  have hT2_loc := tet_face_local_of_lin hdet 2 T₂ (-D) hlin_T2 (neg_ne_zero.mpr hdet)
  have hT3_loc := tet_face_local_of_lin hdet 3 T₃ D hlin_T3 hdet
  have he01_loc := tet_edge_local hdet e01 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have he02_loc := tet_edge_local hdet e02 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have he03_loc := tet_edge_local hdet e03 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have he12_loc := tet_edge_local hdet e12 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have he13_loc := tet_edge_local hdet e13 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have he23_loc := tet_edge_local hdet e23 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have hvert_fr : ∀ p ∈ ({v₀, v₁, v₂, v₃} : Finset Point3), p ∈ frontier bodySet := by
    intro p hp; rw [hfr_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hv := congrFun (huniq 1 0 0 0 (by norm_num))
      simp only [one_smul, zero_smul, add_zero] at hv
      exact ⟨fun i => by rw [hv i]; fin_cases i <;> norm_num, 1, by rw [hv 1]; rfl⟩
    · have hv := congrFun (huniq 0 1 0 0 (by norm_num))
      simp only [one_smul, zero_smul, zero_add, add_zero] at hv
      exact ⟨fun i => by rw [hv i]; fin_cases i <;> norm_num, 0, by rw [hv 0]; rfl⟩
    · have hv := congrFun (huniq 0 0 1 0 (by norm_num))
      simp only [one_smul, zero_smul, zero_add, add_zero] at hv
      exact ⟨fun i => by rw [hv i]; fin_cases i <;> norm_num, 0, by rw [hv 0]; rfl⟩
    · have hv := congrFun (huniq 0 0 0 1 (by norm_num))
      simp only [one_smul, zero_smul, zero_add] at hv
      exact ⟨fun i => by rw [hv i]; fin_cases i <;> norm_num, 0, by rw [hv 0]; rfl⟩
  refine
    { body := bodySet
      isCompact := hcomp
      isRegularClosed := hreg
      vertices := {v₀, v₁, v₂, v₃}
      edges := {e01, e02, e03, e12, e13, e23}
      faces := {T₀, T₁, T₂, T₃}
      vertices_subset := hvert_fr
      edges_subset := ?_
      faces_subset := ?_
      frontier_eq_biUnion_faces := ?_
      faces_relint_disjoint := ?_
      edges_openSet_disjoint := ?_
      edge_verts_mem := ?_
      face_verts_mem := ?_
      face_inward_halfBall := ?_
      edge_inward_wedge := ?_
      face_edges_mem := ?_
      face_local_shift := ?_
      edge_local_shift := ?_ }
  · intro e he x hx
    rw [hfr_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (he01.1 x).mp hx with ⟨hge, h2, _⟩; exact ⟨hge, 2, h2⟩
    · rcases (he02.1 x).mp hx with ⟨hge, h1, _⟩; exact ⟨hge, 1, h1⟩
    · rcases (he03.1 x).mp hx with ⟨hge, h1, _⟩; exact ⟨hge, 1, h1⟩
    · rcases (he12.1 x).mp hx with ⟨hge, h0, _⟩; exact ⟨hge, 0, h0⟩
    · rcases (he13.1 x).mp hx with ⟨hge, h0, _⟩; exact ⟨hge, 0, h0⟩
    · rcases (he23.1 x).mp hx with ⟨hge, h0, _⟩; exact ⟨hge, 0, h0⟩
  · intro T hT x hx
    rw [hfr_iff]; simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · rcases (hT₀.1 x).mp hx with ⟨hge, h0⟩; exact ⟨hge, 0, h0⟩
    · rcases (hT₁.1 x).mp hx with ⟨hge, h1⟩; exact ⟨hge, 1, h1⟩
    · rcases (hT₂.1 x).mp hx with ⟨hge, h2⟩; exact ⟨hge, 2, h2⟩
    · rcases (hT₃.1 x).mp hx with ⟨hge, h3⟩; exact ⟨hge, 3, h3⟩
  · ext x
    rw [hfr_iff, Set.mem_iUnion₂]
    constructor
    · rintro ⟨hge, i, hi⟩
      fin_cases i
      · exact ⟨T₀, by simp, (hT₀.1 x).mpr ⟨hge, hi⟩⟩
      · exact ⟨T₁, by simp, (hT₁.1 x).mpr ⟨hge, hi⟩⟩
      · exact ⟨T₂, by simp, (hT₂.1 x).mpr ⟨hge, hi⟩⟩
      · exact ⟨T₃, by simp, (hT₃.1 x).mpr ⟨hge, hi⟩⟩
    · rintro ⟨T, hT, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · rcases (hT₀.1 x).mp hx with ⟨hge, h0⟩; exact ⟨hge, 0, h0⟩
      · rcases (hT₁.1 x).mp hx with ⟨hge, h1⟩; exact ⟨hge, 1, h1⟩
      · rcases (hT₂.1 x).mp hx with ⟨hge, h2⟩; exact ⟨hge, 2, h2⟩
      · rcases (hT₃.1 x).mp hx with ⟨hge, h3⟩; exact ⟨hge, 3, h3⟩
  · intro T hT T' hT' hne'
    rw [Set.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT hT'
    rcases hT with rfl | rfl | rfl | rfl <;> rcases hT' with rfl | rfl | rfl | rfl
    all_goals try exact hne' rfl
    · exact (((hT₁.2 x).mp hx').2 0 (by decide)).ne' ((hT₀.2 x).mp hx).1
    · exact (((hT₂.2 x).mp hx').2 0 (by decide)).ne' ((hT₀.2 x).mp hx).1
    · exact (((hT₃.2 x).mp hx').2 0 (by decide)).ne' ((hT₀.2 x).mp hx).1
    · exact (((hT₀.2 x).mp hx').2 1 (by decide)).ne' ((hT₁.2 x).mp hx).1
    · exact (((hT₂.2 x).mp hx').2 1 (by decide)).ne' ((hT₁.2 x).mp hx).1
    · exact (((hT₃.2 x).mp hx').2 1 (by decide)).ne' ((hT₁.2 x).mp hx).1
    · exact (((hT₀.2 x).mp hx').2 2 (by decide)).ne' ((hT₂.2 x).mp hx).1
    · exact (((hT₁.2 x).mp hx').2 2 (by decide)).ne' ((hT₂.2 x).mp hx).1
    · exact (((hT₃.2 x).mp hx').2 2 (by decide)).ne' ((hT₂.2 x).mp hx).1
    · exact (((hT₀.2 x).mp hx').2 3 (by decide)).ne' ((hT₃.2 x).mp hx).1
    · exact (((hT₁.2 x).mp hx').2 3 (by decide)).ne' ((hT₃.2 x).mp hx).1
    · exact (((hT₂.2 x).mp hx').2 3 (by decide)).ne' ((hT₃.2 x).mp hx).1
  · intro e he e' he' hne'
    have he_supp : ∀ ed ∈ ({e01, e02, e03, e12, e13, e23} : Finset ObstacleEdge),
        ∃ a b : Fin 4, a < b ∧ ed.a = ![v₀, v₁, v₂, v₃] a ∧ ed.b = ![v₀, v₁, v₂, v₃] b ∧
        ∀ x ∈ ed.openSet, ∀ i : Fin 4, 0 < tetBary v₀ v₁ v₂ v₃ x i ↔ i = a ∨ i = b := by
      intro ed hed
      simp only [Finset.mem_insert, Finset.mem_singleton] at hed
      rcases hed with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨0, 1, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he01.2 x).mp hx with ⟨h0, h1, h2, h3⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
      · refine ⟨0, 2, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he02.2 x).mp hx with ⟨h0, h2, h1, h3⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
      · refine ⟨0, 3, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he03.2 x).mp hx with ⟨h0, h3, h1, h2⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
      · refine ⟨1, 2, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he12.2 x).mp hx with ⟨h1, h2, h0, h3⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
      · refine ⟨1, 3, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he13.2 x).mp hx with ⟨h1, h3, h0, h2⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
      · refine ⟨2, 3, by decide, rfl, rfl, fun x hx i => ?_⟩
        rcases (he23.2 x).mp hx with ⟨h2, h3, h0, h1⟩
        fin_cases i <;> simp [h0, h1, h2, h3]
    rw [Set.disjoint_left]; intro x hx hx'
    rcases he_supp e he with ⟨a, b, hab, hea, heb, hiff⟩
    rcases he_supp e' he' with ⟨a', b', hab', hea', heb', hiff'⟩
    have hpair : ∀ i : Fin 4, (i = a ∨ i = b) ↔ (i = a' ∨ i = b') := fun i =>
      (hiff x hx i).symm.trans (hiff' x hx' i)
    have h1 := (hpair a).mp (Or.inl rfl)
    have h2 := (hpair b).mp (Or.inr rfl)
    have h3 := (hpair a').mpr (Or.inl rfl)
    have haeq : a = a' := by
      rcases h1 with rfl | rfl
      · rfl
      · rcases h3 with h | h <;> (subst h; omega)
    have hbeq : b = b' := by
      subst haeq
      rcases h2 with h | rfl
      · exact absurd h hab.ne'
      · rfl
    apply hne'
    exact ObstacleEdge.ext (hea.trans (haeq ▸ hea'.symm)) (heb.trans (hbeq ▸ heb'.symm))
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e01, e02, e03, e12, e13, e23]
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> simp [T₀, T₁, T₂, T₃]
  · intro T hT q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact hT0_loc.1 q ((hT₀.2 q).mp hq).1 ((hT₀.2 q).mp hq).2
    · exact hT1_loc.1 q ((hT₁.2 q).mp hq).1 ((hT₁.2 q).mp hq).2
    · exact hT2_loc.1 q ((hT₂.2 q).mp hq).1 ((hT₂.2 q).mp hq).2
    · exact hT3_loc.1 q ((hT₃.2 q).mp hq).1 ((hT₃.2 q).mp hq).2
  · intro e he q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (he01.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he01_loc.1 q h1 h2 h3 h4
    · rcases (he02.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he02_loc.1 q h1 h2 h3 h4
    · rcases (he03.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he03_loc.1 q h1 h2 h3 h4
    · rcases (he12.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he12_loc.1 q h1 h2 h3 h4
    · rcases (he13.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he13_loc.1 q h1 h2 h3 h4
    · rcases (he23.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he23_loc.1 q h1 h2 h3 h4
  · intro T hT x ⟨hxto, hxnrel⟩
    have two_zero : ∀ (k : Fin 4), (∀ i, 0 ≤ tetBary v₀ v₁ v₂ v₃ x i) →
        tetBary v₀ v₁ v₂ v₃ x k = 0 →
        ¬ (∀ i, i ≠ k → 0 < tetBary v₀ v₁ v₂ v₃ x i) →
        ∃ j : Fin 4, j ≠ k ∧ tetBary v₀ v₁ v₂ v₃ x j = 0 := by
      intro k hge _ hnot; push Not at hnot
      rcases hnot with ⟨j, hjk, hjle⟩
      exact ⟨j, hjk, le_antisymm hjle (hge j)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · rcases (hT₀.1 x).mp hxto with ⟨hge, h0⟩
      rcases two_zero 0 hge h0 (fun h => hxnrel ((hT₀.2 x).mpr ⟨h0, h⟩)) with ⟨j, hj0, hj⟩
      fin_cases j
      · exact absurd rfl hj0
      · exact Set.mem_iUnion₂.mpr ⟨e23, by simp, (he23.1 x).mpr ⟨hge, h0, hj⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e13, by simp, (he13.1 x).mpr ⟨hge, h0, hj⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e12, by simp, (he12.1 x).mpr ⟨hge, h0, hj⟩⟩
    · rcases (hT₁.1 x).mp hxto with ⟨hge, h1⟩
      rcases two_zero 1 hge h1 (fun h => hxnrel ((hT₁.2 x).mpr ⟨h1, h⟩)) with ⟨j, hj1, hj⟩
      fin_cases j
      · exact Set.mem_iUnion₂.mpr ⟨e23, by simp, (he23.1 x).mpr ⟨hge, hj, h1⟩⟩
      · exact absurd rfl hj1
      · exact Set.mem_iUnion₂.mpr ⟨e03, by simp, (he03.1 x).mpr ⟨hge, h1, hj⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e02, by simp, (he02.1 x).mpr ⟨hge, h1, hj⟩⟩
    · rcases (hT₂.1 x).mp hxto with ⟨hge, h2⟩
      rcases two_zero 2 hge h2 (fun h => hxnrel ((hT₂.2 x).mpr ⟨h2, h⟩)) with ⟨j, hj2, hj⟩
      fin_cases j
      · exact Set.mem_iUnion₂.mpr ⟨e13, by simp, (he13.1 x).mpr ⟨hge, hj, h2⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e03, by simp, (he03.1 x).mpr ⟨hge, hj, h2⟩⟩
      · exact absurd rfl hj2
      · exact Set.mem_iUnion₂.mpr ⟨e01, by simp, (he01.1 x).mpr ⟨hge, h2, hj⟩⟩
    · rcases (hT₃.1 x).mp hxto with ⟨hge, h3⟩
      rcases two_zero 3 hge h3 (fun h => hxnrel ((hT₃.2 x).mpr ⟨h3, h⟩)) with ⟨j, hj3, hj⟩
      fin_cases j
      · exact Set.mem_iUnion₂.mpr ⟨e12, by simp, (he12.1 x).mpr ⟨hge, hj, h3⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e02, by simp, (he02.1 x).mpr ⟨hge, hj, h3⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨e01, by simp, (he01.1 x).mpr ⟨hge, hj, h3⟩⟩
      · exact absurd rfl hj3
  · intro T hT q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact hT0_loc.2 q ((hT₀.2 q).mp hq).1 ((hT₀.2 q).mp hq).2
    · exact hT1_loc.2 q ((hT₁.2 q).mp hq).1 ((hT₁.2 q).mp hq).2
    · exact hT2_loc.2 q ((hT₂.2 q).mp hq).1 ((hT₂.2 q).mp hq).2
    · exact hT3_loc.2 q ((hT₃.2 q).mp hq).1 ((hT₃.2 q).mp hq).2
  · intro e he q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (he01.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he01_loc.2 q h1 h2 h3 h4
    · rcases (he02.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he02_loc.2 q h1 h2 h3 h4
    · rcases (he03.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he03_loc.2 q h1 h2 h3 h4
    · rcases (he12.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he12_loc.2 q h1 h2 h3 h4
    · rcases (he13.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he13_loc.2 q h1 h2 h3 h4
    · rcases (he23.2 q).mp hq with ⟨h1, h2, h3, h4⟩; exact he23_loc.2 q h1 h2 h3 h4

theorem PolyhedralObstacle.ofTetrahedron_body (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).body =
      convexHull ℝ ({v₀, v₁, v₂, v₃} : Set Point3) := by
  simp [PolyhedralObstacle.ofTetrahedron]

theorem PolyhedralObstacle.ofTetrahedron_vertices (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).vertices = {v₀, v₁, v₂, v₃} := by
  simp [PolyhedralObstacle.ofTetrahedron]

theorem PolyhedralObstacle.ofTetrahedron_edges_card (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).edges.card ≤ 6 := by
  classical
  simp only [PolyhedralObstacle.ofTetrahedron]
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1) 1).trans ?_
  simp

theorem PolyhedralObstacle.ofTetrahedron_faces_card (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).faces.card ≤ 4 := by
  classical
  simp only [PolyhedralObstacle.ofTetrahedron]
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1).trans ?_
  simp

theorem PolyhedralObstacle.ofTetrahedron_vertices_card (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).vertices.card = 4 := by
  have hne := tet_verts_ne hdet
  simp only [PolyhedralObstacle.ofTetrahedron]
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.2]), Finset.card_singleton]

theorem PolyhedralObstacle.ofTetrahedron_mem_edges (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) (e : ObstacleEdge) :
    e ∈ (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).edges ↔
      (e.a = v₀ ∧ e.b = v₁) ∨ (e.a = v₀ ∧ e.b = v₂) ∨ (e.a = v₀ ∧ e.b = v₃) ∨
      (e.a = v₁ ∧ e.b = v₂) ∨ (e.a = v₁ ∧ e.b = v₃) ∨ (e.a = v₂ ∧ e.b = v₃) := by
  simp only [PolyhedralObstacle.ofTetrahedron, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inl (ObstacleEdge.ext ha hb)
    · exact Or.inr (Or.inl (ObstacleEdge.ext ha hb))
    · exact Or.inr (Or.inr (Or.inl (ObstacleEdge.ext ha hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ObstacleEdge.ext ha hb))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ObstacleEdge.ext ha hb)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ObstacleEdge.ext ha hb)))))

theorem PolyhedralObstacle.ofTetrahedron_mem_faces (v₀ v₁ v₂ v₃ : Point3)
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) (T : ObstacleTriangle) :
    T ∈ (PolyhedralObstacle.ofTetrahedron v₀ v₁ v₂ v₃ hdet).faces ↔
      (T.a = v₁ ∧ T.b = v₂ ∧ T.c = v₃) ∨ (T.a = v₀ ∧ T.b = v₂ ∧ T.c = v₃) ∨
      (T.a = v₀ ∧ T.b = v₁ ∧ T.c = v₃) ∨ (T.a = v₀ ∧ T.b = v₁ ∧ T.c = v₂) := by
  simp only [PolyhedralObstacle.ofTetrahedron, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · rintro (⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inl (ObstacleTriangle.ext ha hb hc)
    · exact Or.inr (Or.inl (ObstacleTriangle.ext ha hb hc))
    · exact Or.inr (Or.inr (Or.inl (ObstacleTriangle.ext ha hb hc)))
    · exact Or.inr (Or.inr (Or.inr (ObstacleTriangle.ext ha hb hc)))

end

end Papers.arxiv_2510_22386
