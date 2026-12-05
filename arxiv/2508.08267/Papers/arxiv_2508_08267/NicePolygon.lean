module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Jeneva Clark, "Grationality, With a
   Spoon", arXiv:2508.08267 (v1), https://arxiv.org/abs/2508.08267. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Inradius
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Nice Regular Polygons, Grationality, and Elementary Examples

Formalization of Definition 1 (`\label{def: nicegon}`, nice `n`-gons), Definition 2
(`\label{def: grational}`, grational integers), the non-grationality of `n < 3` (including `n = 2`),
Example 1 (`\label{ex: 4}`, `4` is grational), and Example 4 (`\label{ex: 9}`, `9` is grational)
from L. Jeneva Clark, *Grationality, With a Spoon* (`arXiv:2508.08267v1`).

## Main declarations

* `Papers.«arxiv-2508.08267».IsNicePolygon`, `nicePolygon`, `nicePolygon_eq_regularOfInradius`:
  regular planar `n`-gon (`3 ≤ n`) with positive natural-number side length and its inradius form.
* `Papers.«arxiv-2508.08267».IsGrational`, `IsGrationalInt`: grationality for natural numbers and
  integers, together with the `n`-congruent-copies formulation
  `isGrational_iff_exists_congruent_family` and the side-ratio characterization
  `isGrational_iff_exists_side_ratio`.
* `Papers.«arxiv-2508.08267».not_isGrational_of_lt_three`, `not_isGrational_two`,
  `not_isGrationalInt_of_le_two`: impossibility of grationality for `n < 3` and integers `≤ 2`.
* `Papers.«arxiv-2508.08267».isGrational_four`, `measureReal_hull_nicePolygon_four_two`,
  `measureReal_hull_nicePolygon_four_one`, `isGrational_nine`: constructive proofs and area
  witnesses showing that `4` and `9` are grational.

## Source correspondence

* Subsection 2.5 (`\label{def: nicegon}`, `\label{def: grational}`): `IsNicePolygon`, `nicePolygon`,
  `nicePolygon_eq_regularOfInradius`, `IsGrational`, `IsGrationalInt`,
  `isGrational_iff_exists_congruent_family`.
* Subsection 2.5 (`\label{ex: 4}`, Note after `\label{ex: 4}`, `\label{ex: 9}`):
  `isGrational_four`, `measureReal_hull_nicePolygon_four_two`,
  `measureReal_hull_nicePolygon_four_one`, `not_isGrational_two`, `not_isGrational_of_lt_three`,
  `not_isGrationalInt_of_le_two`, `isGrational_nine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set
open scoped Real EuclideanGeometry

private lemma pi_div_mem_Ioo_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Real.pi / n ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos Real.pi_pos hn_pos,
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma sin_pi_div_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hmem := pi_div_mem_Ioo_of_three_le hn
  exact Real.sin_pos_of_pos_of_lt_pi hmem.1 (hmem.2.trans (by linarith [Real.pi_pos]))

private lemma cos_pi_div_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Real.pi / n) := by
  have hmem := pi_div_mem_Ioo_of_three_le hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩

private lemma tan_pi_div_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.tan (Real.pi / n) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pi_div_pos_of_three_le hn) (cos_pi_div_pos_of_three_le hn)

/-- A **nice `n`-gon** (Definition 1, `\label{def: nicegon}`) in Euclidean plane geometry:
a regular `n`-gon (`3 ≤ n`) in `EuclideanSpace ℝ (Fin 2)` whose edge lengths equal a positive
natural number `s ≥ 1`. -/
def IsNicePolygon {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Prop :=
  3 ≤ n ∧ poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
    ∃ s : ℕ, 1 ≤ s ∧ ∀ i : Fin n, poly.edgeLength i = (s : ℝ)

/-- Definitional unfolding of `IsNicePolygon`. -/
theorem isNicePolygon_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsNicePolygon poly =
      (3 ≤ n ∧ poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
        ∃ s : ℕ, 1 ≤ s ∧ ∀ i : Fin n, poly.edgeLength i = (s : ℝ)) := by
  rw [IsNicePolygon]

/-- Characterization of `IsNicePolygon`. -/
@[simp]
theorem isNicePolygon_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} :
    IsNicePolygon poly ↔
      3 ≤ n ∧ poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
        ∃ s : ℕ, 1 ≤ s ∧ ∀ i : Fin n, poly.edgeLength i = (s : ℝ) := by
  rw [IsNicePolygon]

/-- Canonical regular `n`-gon of integer side length `s`, center `c`, and initial angle `θ₀`. -/
noncomputable def nicePolygon (n s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  Polygon.regular n c ((s : ℝ) / (2 * Real.sin (Real.pi / n))) θ₀

/-- Definitional unfolding of `nicePolygon`. -/
theorem nicePolygon_def (n s : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    nicePolygon n s c θ₀ =
      Polygon.regular n c ((s : ℝ) / (2 * Real.sin (Real.pi / n))) θ₀ := by
  rw [nicePolygon]

/-- Inradius parameterization of `nicePolygon n s c θ₀` (`3 ≤ n`), expressing it as
`Polygon.regularOfInradius` with inradius `s / (2 * tan (π / n))`. -/
theorem nicePolygon_eq_regularOfInradius {n : ℕ} (hn : 3 ≤ n) (s : ℕ)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    nicePolygon n s c θ₀ =
      Polygon.regularOfInradius n c ((s : ℝ) / (2 * Real.tan (Real.pi / n))) θ₀ := by
  have hsin := sin_pi_div_pos_of_three_le hn
  have hcos := cos_pi_div_pos_of_three_le hn
  rw [nicePolygon_def, Polygon.regularOfInradius_def, Real.tan_eq_sin_div_cos]
  congr 1
  field_simp [hsin.ne', hcos.ne']

/-- Every edge of `nicePolygon n s c θ₀` (`3 ≤ n`) has length `s`. -/
theorem edgeLength_nicePolygon {n : ℕ} (hn : 3 ≤ n) (s : ℕ)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : Fin n) :
    (nicePolygon n s c θ₀).edgeLength k = (s : ℝ) := by
  have hsin := sin_pi_div_pos_of_three_le hn
  have hr : 0 ≤ (s : ℝ) / (2 * Real.sin (Real.pi / n)) := by positivity
  rw [nicePolygon_def, Polygon.edgeLength_regular (by omega) c hr θ₀ k]
  field_simp [hsin.ne']

/-- For `3 ≤ n` and `1 ≤ s`, `nicePolygon n s c θ₀` is a nice `n`-gon. -/
theorem isNicePolygon_nicePolygon {n s : ℕ} (hn : 3 ≤ n) (hs : 1 ≤ s)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    IsNicePolygon (nicePolygon n s c θ₀) := by
  have hsin := sin_pi_div_pos_of_three_le hn
  refine ⟨hn, ?_, s, hs, edgeLength_nicePolygon hn s c θ₀⟩
  rw [nicePolygon_def]
  exact Polygon.isRegular_regular n c (by positivity) θ₀

/-- Exact Lebesgue planar area `n * s² / (4 * tan (π / n))` of `nicePolygon n s c θ₀`
(`3 ≤ n`, `1 ≤ s`). -/
theorem measureReal_hull_nicePolygon {n s : ℕ} (hn : 3 ≤ n) (hs : 1 ≤ s)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    volume.real ((nicePolygon n s c θ₀).hull ℝ) =
      (n : ℝ) * (s : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n)) := by
  have hsin := sin_pi_div_pos_of_three_le hn
  have hcos := cos_pi_div_pos_of_three_le hn
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (s : ℝ) / (2 * Real.sin (Real.pi / n)) := by positivity
  rw [nicePolygon_def, Polygon.measureReal_hull_regular hn c hr_pos θ₀,
    Polygon.signedArea_regular,
    show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / n) by ring,
    Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp [hsin.ne', hcos.ne']
  ring

/-- Every nice `n`-gon has a unique positive integer side length `s` and planar area
`n * s² / (4 * tan (π / n))`. -/
theorem IsNicePolygon.exists_sideLength_and_area {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : IsNicePolygon poly) :
    ∃ s : ℕ, 1 ≤ s ∧ (∀ i : Fin n, poly.edgeLength i = (s : ℝ)) ∧
      volume.real (poly.hull ℝ) = (n : ℝ) * (s : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n)) := by
  obtain ⟨hn, hreg, s, hs, hlen⟩ := h
  have hsin := sin_pi_div_pos_of_three_le hn
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hcalc : ∀ {q : Polygon (EuclideanSpace ℝ (Fin 2)) n},
      (∃ c r θ₀, 0 ≤ r ∧ q = Polygon.regular n c r θ₀) →
      (∀ i : Fin n, q.edgeLength i = (s : ℝ)) →
      volume.real (q.hull ℝ) = (n : ℝ) * (s : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n)) := by
    rintro q ⟨c, r, θ₀, hr, rfl⟩ hqlen
    have h0 : (Polygon.regular n c r θ₀).edgeLength ⟨0, by omega⟩ = (s : ℝ) := hqlen ⟨0, by omega⟩
    rw [Polygon.edgeLength_regular (by omega) c hr θ₀ ⟨0, by omega⟩] at h0
    have hr_eq : r = (s : ℝ) / (2 * Real.sin (Real.pi / n)) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [hr_eq]
    simpa [nicePolygon_def] using measureReal_hull_nicePolygon hn hs c θ₀
  refine ⟨s, hs, hlen, ?_⟩
  rw [Polygon.isRegular_iff_exists_regular] at hreg
  rcases hreg with hpos | hrev
  · exact hcalc hpos hlen
  · rw [← Polygon.hull_reverse]
    refine hcalc hrev fun i ↦ ?_
    rw [Polygon.edgeLength_reverse]
    exact hlen _

/-- Planar area of a nice `n`-gon with given side length `s : ℕ`. -/
theorem IsNicePolygon.measureReal_hull_of_edgeLength {n s : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (h : IsNicePolygon poly)
    (hs_len : ∀ i : Fin n, poly.edgeLength i = (s : ℝ)) :
    volume.real (poly.hull ℝ) = (n : ℝ) * (s : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n)) := by
  obtain ⟨s', _, hs'_len, harea⟩ := IsNicePolygon.exists_sideLength_and_area h
  have hn : 3 ≤ n := h.1
  have h0 : (s' : ℝ) = (s : ℝ) := by
    rw [← hs'_len ⟨0, by omega⟩, hs_len ⟨0, by omega⟩]
  rw [harea, h0]

/-- **Grationality** for natural numbers (Definition 2, `\label{def: grational}`):
`n` is grational if there exist nice `n`-gons `P` and `Q` such that `Area(P) = n * Area(Q)`. -/
def IsGrational (n : ℕ) : Prop :=
  ∃ P Q : Polygon (EuclideanSpace ℝ (Fin 2)) n,
    IsNicePolygon P ∧ IsNicePolygon Q ∧
      volume.real (P.hull ℝ) = (n : ℝ) * volume.real (Q.hull ℝ)

/-- Definitional unfolding of `IsGrational`. -/
theorem isGrational_def (n : ℕ) :
    IsGrational n =
      (∃ P Q : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        IsNicePolygon P ∧ IsNicePolygon Q ∧
          volume.real (P.hull ℝ) = (n : ℝ) * volume.real (Q.hull ℝ)) := by
  rw [IsGrational]

/-- **Grationality** for integers: an integer `n : ℤ` is grational if it is a natural number
that is grational. -/
def IsGrationalInt (n : ℤ) : Prop :=
  ∃ m : ℕ, n = (m : ℤ) ∧ IsGrational m

/-- Definitional unfolding of `IsGrationalInt`. -/
theorem isGrationalInt_def (n : ℤ) :
    IsGrationalInt n = (∃ m : ℕ, n = (m : ℤ) ∧ IsGrational m) := by
  rw [IsGrationalInt]

/-- Equivalence between `IsGrational n` and the existence of a nice `n`-gon `P` together with
`n` mutually congruent nice `n`-gons `Q_0, ..., Q_{n-1}` whose areas sum to `Area(P)`
(Definition 2, `\label{def: grational}`). -/
theorem isGrational_iff_exists_congruent_family (n : ℕ) :
    IsGrational n ↔
      ∃ (P : Polygon (EuclideanSpace ℝ (Fin 2)) n)
        (Q : Fin n → Polygon (EuclideanSpace ℝ (Fin 2)) n),
        IsNicePolygon P ∧ (∀ i, IsNicePolygon (Q i)) ∧
        (∀ i j, ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
          Q j = (Q i).map e) ∧
        volume.real (P.hull ℝ) = ∑ i : Fin n, volume.real ((Q i).hull ℝ) := by
  constructor
  · rintro ⟨P, Q₀, hP, hQ₀, harea⟩
    refine ⟨P, fun _ ↦ Q₀, hP, fun _ ↦ hQ₀,
      fun _ _ ↦ ⟨AffineIsometryEquiv.refl ℝ _, by ext k; simp⟩, ?_⟩
    simp [harea]
  · rintro ⟨P, Q, hP, hQ, hcong, hsum⟩
    have hn : 3 ≤ n := hP.1
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨P, Q i₀, hP, hQ i₀, ?_⟩
    obtain ⟨s₀, _, hs₀_len, harea₀⟩ := IsNicePolygon.exists_sideLength_and_area (hQ i₀)
    have hsame : ∀ i : Fin n, volume.real ((Q i).hull ℝ) = volume.real ((Q i₀).hull ℝ) := by
      intro i
      obtain ⟨e, hi⟩ := hcong i₀ i
      have hlen_i : ∀ k : Fin n, (Q i).edgeLength k = (s₀ : ℝ) := by
        intro k
        rw [hi, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply, e.isometry.dist_eq,
          ← Polygon.edgeLength_def, hs₀_len k]
      rw [(hQ i).measureReal_hull_of_edgeLength hlen_i, harea₀]
    rw [hsum, Finset.sum_congr rfl fun i _ ↦ hsame i, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]

/-- Algebraic side-length characterization of grationality: `n` is grational if and only if
`3 ≤ n` and there exist positive integers `a, b ≥ 1` with `n * b² = a²`. -/
theorem isGrational_iff_exists_side_ratio (n : ℕ) :
    IsGrational n ↔ 3 ≤ n ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n * b ^ 2 = a ^ 2 := by
  constructor
  · rintro ⟨P, Q, hP, hQ, harea⟩
    have hn : 3 ≤ n := hP.1
    obtain ⟨a, ha, _, hAP⟩ := IsNicePolygon.exists_sideLength_and_area hP
    obtain ⟨b, hb, _, hAQ⟩ := IsNicePolygon.exists_sideLength_and_area hQ
    refine ⟨hn, a, b, ha, hb, ?_⟩
    rw [hAP, hAQ] at harea
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have htan_pos : 0 < Real.tan (Real.pi / n) := tan_pi_div_pos_of_three_le hn
    have hreal : (n : ℝ) * (b : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
      have hmul : (n : ℝ) * (a : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) * (b : ℝ) ^ 2) := by
        calc
          (n : ℝ) * (a : ℝ) ^ 2
            = ((n : ℝ) * (a : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n))) *
                (4 * Real.tan (Real.pi / n)) := by field_simp [htan_pos.ne']
          _ = ((n : ℝ) * ((n : ℝ) * (b : ℝ) ^ 2 / (4 * Real.tan (Real.pi / n)))) *
                (4 * Real.tan (Real.pi / n)) := by rw [harea]
          _ = (n : ℝ) * ((n : ℝ) * (b : ℝ) ^ 2) := by field_simp [htan_pos.ne']
      exact mul_left_cancel₀ hn_pos.ne' hmul.symm
    exact_mod_cast hreal
  · rintro ⟨hn, a, b, ha, hb, hquad⟩
    refine ⟨nicePolygon n a 0 0, nicePolygon n b 0 0,
      isNicePolygon_nicePolygon hn ha 0 0, isNicePolygon_nicePolygon hn hb 0 0, ?_⟩
    rw [measureReal_hull_nicePolygon hn ha 0 0, measureReal_hull_nicePolygon hn hb 0 0]
    have hquad_r : (n : ℝ) * (b : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hquad
    rw [← hquad_r]
    ring

/-- No integer `n < 3` is grational, since Euclidean polygons require at least `3` sides. -/
theorem not_isGrational_of_lt_three {n : ℕ} (hn : n < 3) : ¬ IsGrational n := by
  intro h
  have h3 := (isGrational_iff_exists_side_ratio n).mp h |>.1
  omega

/-- `0` is not grational. -/
theorem not_isGrational_zero : ¬ IsGrational 0 :=
  not_isGrational_of_lt_three (by decide)

/-- `1` is not grational. -/
theorem not_isGrational_one : ¬ IsGrational 1 :=
  not_isGrational_of_lt_three (by decide)

/-- Note (Subsection 2.5): `2` is not grational, because a `2`-gon is impossible in Euclidean
geometry. -/
theorem not_isGrational_two : ¬ IsGrational 2 :=
  not_isGrational_of_lt_three (by decide)

/-- No integer `n ≤ 2` is grational (covering negative integers as well as `0`, `1`, and `2`). -/
theorem not_isGrationalInt_of_le_two {n : ℤ} (hn : n ≤ 2) : ¬ IsGrationalInt n := by
  rintro ⟨m, rfl, hm⟩
  exact not_isGrational_of_lt_three (by omega) hm

/-- **Example 1** (`\label{ex: 4}`): a `2 × 2` nice `4`-gon has planar area `4`. -/
theorem measureReal_hull_nicePolygon_four_two (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    volume.real ((nicePolygon 4 2 c θ₀).hull ℝ) = 4 := by
  rw [measureReal_hull_nicePolygon (by decide) (by decide) c θ₀]
  norm_num [Real.tan_pi_div_four]

/-- **Example 1** (`\label{ex: 4}`): a `1 × 1` nice `4`-gon has planar area `1`. -/
theorem measureReal_hull_nicePolygon_four_one (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    volume.real ((nicePolygon 4 1 c θ₀).hull ℝ) = 1 := by
  rw [measureReal_hull_nicePolygon (by decide) (by decide) c θ₀]
  norm_num [Real.tan_pi_div_four]

/-- **Example 1** (`\label{ex: 4}`): `4` is grational, witnessed by a `2 × 2` nice `4`-gon
(area `4`) and four `1 × 1` nice `4`-gons (each of area `1`). -/
theorem isGrational_four : IsGrational 4 :=
  (isGrational_iff_exists_side_ratio 4).mpr ⟨by decide, 2, 1, by decide, by decide, by decide⟩

/-- **Example 4** (`\label{ex: 9}`): `9` is grational, witnessed by a regular nonagon of side
length `3` (area `81` unit triangles) and `9` regular nonagons of side length `1`
(each of area `9` unit triangles). -/
theorem isGrational_nine : IsGrational 9 :=
  (isGrational_iff_exists_side_ratio 9).mpr ⟨by decide, 3, 1, by decide, by decide, by decide⟩

end Papers.arxiv_2508_08267
