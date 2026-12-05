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
public import Papers.arxiv_2508_08267.NicePolygon
public import Papers.arxiv_2508_08267.TriangularTiling

/-!
# General Characterization of Grational Numbers

Formalization of Subsection 2.6 (`\label{sub:3.7}`): Theorem 2.3 (`\label{thm:squaresgrat}`, every
square `n²` for `n ≥ 2` is grational), Theorem 2.4 (`\label{thm:quadratic}`, `n b² = a²`),
Theorem 2.5 (`\label{thm:hard}`, every grational number is a perfect square via row-tiling
remainder elimination and doubled-triangle parallelogram reflection), and the full equivalence
characterizing grational integers from L. Jeneva Clark, *Grationality, With a Spoon*
(`arXiv:2508.08267v1`), building on Lemma 2.2 (`\label{lem:J1}`) in
`Papers.«arxiv-2508.08267».TriangularTiling`.

## Main declarations

* `Papers.«arxiv-2508.08267».isGrational_sq`, `isGrationalInt_sq`: Theorem 2.3
  (`\label{thm:squaresgrat}`).
* `Papers.«arxiv-2508.08267».regularPolygonApothem`, `regularPolygonApothem_def`,
  `dist_center_midpoint_nicePolygon`, `nicePolygon_area_eq_half_base_mul_apothem`,
  `apothem_ratio_eq_side_ratio`, `quadratic_of_nicePolygon_area_eq`,
  `exists_sq_eq_mul_sq_of_isGrational`: Theorem 2.4 (`\label{thm:quadratic}`).
* `Papers.«arxiv-2508.08267».row_tiling_remainder_eq_zero`,
  `Papers.«arxiv-2508.08267».doubled_triangle_parallelogram_count`,
  `Papers.«arxiv-2508.08267».exists_eq_sq_of_isGrational`,
  `Papers.«arxiv-2508.08267».exists_eq_sq_of_isGrationalInt`: Theorem 2.5 (`\label{thm:hard}`).
* `Papers.«arxiv-2508.08267».isGrational_iff`, `isGrational_iff_exists_two_le_sq`,
  `isGrationalInt_iff`: complete equivalence characterizing grational numbers.

## Source correspondence

* Subsection 2.6 (`\label{thm:squaresgrat}`, Figures 33–34): `isGrational_sq`, `isGrationalInt_sq`.
* Subsection 2.6 (`\label{thm:quadratic}`): `regularPolygonApothem`,
  `dist_center_midpoint_nicePolygon`, `quadratic_of_nicePolygon_area_eq`,
  `exists_sq_eq_mul_sq_of_isGrational`.
* Subsection 2.6 (`\label{thm:hard}`, Figures 35–40): `row_tiling_remainder_eq_zero`,
  `doubled_triangle_parallelogram_count`, `exists_eq_sq_of_isGrational`,
  `exists_eq_sq_of_isGrationalInt`, `isGrational_iff`, `isGrationalInt_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set
open scoped Real EuclideanGeometry

section SquaresGrational

/-- **Theorem 2.3** (`\label{thm:squaresgrat}`): if `n ≥ 2` is a natural number, then `n²` is
grational. Concretely, a nice `n²`-gon of side length `n` (composed of `n²` isosceles triangles of
central angle `2π / n²` and base `n`, each tiled by `n²` unit isosceles triangles by Lemma 2.2)
has planar area equal to `n²` times the planar area of a nice `n²`-gon of side length `1`. -/
theorem isGrational_sq {n : ℕ} (hn : 2 ≤ n) : IsGrational (n ^ 2) := by
  have hn2 : 3 ≤ n ^ 2 := by nlinarith
  have hn1 : 1 ≤ n := by omega
  rw [isGrational_def]
  refine ⟨nicePolygon (n ^ 2) n 0 0, nicePolygon (n ^ 2) 1 0 0,
    isNicePolygon_nicePolygon hn2 hn1 0 0,
    isNicePolygon_nicePolygon hn2 le_rfl 0 0, ?_⟩
  rw [measureReal_hull_nicePolygon hn2 hn1 0 0,
    measureReal_hull_nicePolygon hn2 le_rfl 0 0]
  push_cast
  ring

/-- **Theorem 2.3** (`\label{thm:squaresgrat}`, integer form): if `n ≥ 2` is an integer, then
`n²` is grational. -/
theorem isGrationalInt_sq {n : ℤ} (hn : 2 ≤ n) : IsGrationalInt (n ^ 2) := by
  have hn0 : 0 ≤ n := by omega
  lift n to ℕ using hn0
  rw [isGrationalInt_def]
  refine ⟨n ^ 2, by push_cast; rfl, ?_⟩
  exact isGrational_sq (by exact_mod_cast hn)

end SquaresGrational

section QuadraticRelation

/-- Apothem (inradius / central sub-triangle height) `s / (2 * tan (π / n))` of a regular `n`-gon
of side length `s`. -/
noncomputable def regularPolygonApothem (n : ℕ) (s : ℝ) : ℝ :=
  s / (2 * Real.tan (Real.pi / n))

/-- Definitional unfolding of `regularPolygonApothem`. -/
theorem regularPolygonApothem_def (n : ℕ) (s : ℝ) :
    regularPolygonApothem n s = s / (2 * Real.tan (Real.pi / n)) := by
  rw [regularPolygonApothem]

private lemma tan_pi_div_pos_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.tan (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : Real.pi / n ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨div_pos Real.pi_pos hn_pos, (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])⟩
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 (hmem.2.trans (by linarith [Real.pi_pos])))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩)

/-- Geometric identification of `regularPolygonApothem n s` as the distance from the center `c` to
the midpoint of any edge of `nicePolygon n s c θ₀` (`3 ≤ n`). -/
theorem dist_center_midpoint_nicePolygon {n : ℕ} (hn : 3 ≤ n) (s : ℕ)
    (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : Fin n) :
    dist c (midpoint ℝ (nicePolygon n s c θ₀ k)
      (nicePolygon n s c θ₀ (finRotate n k))) = regularPolygonApothem n s := by
  have htan := tan_pi_div_pos_three_le hn
  have hr : 0 ≤ (s : ℝ) / (2 * Real.tan (Real.pi / n)) := by positivity
  rw [nicePolygon_eq_regularOfInradius hn,
    Polygon.dist_center_midpoint_regularOfInradius hn c hr θ₀ k, regularPolygonApothem_def]

/-- Central-triangle dissection area formula `A = n * (1/2 * s * h_s)` for any nice `n`-gon `P`
of side length `s`. -/
theorem nicePolygon_area_eq_half_base_mul_apothem {n s : ℕ}
    {P : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hP : IsNicePolygon P)
    (hs_len : ∀ i : Fin n, P.edgeLength i = (s : ℝ)) :
    volume.real (P.hull ℝ) = (n : ℝ) * ((1 / 2 : ℝ) * (s : ℝ) * regularPolygonApothem n s) := by
  rw [hP.measureReal_hull_of_edgeLength hs_len, regularPolygonApothem_def]
  ring

/-- Similarity ratio `h_a / h_b = a / b` for the central isosceles sub-triangles of regular
`n`-gons of side lengths `a` and `b` (`3 ≤ n`, `0 < b`). -/
theorem apothem_ratio_eq_side_ratio {n : ℕ} (hn : 3 ≤ n) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    regularPolygonApothem n a / regularPolygonApothem n b = a / b := by
  have htan := tan_pi_div_pos_three_le hn
  rw [regularPolygonApothem_def, regularPolygonApothem_def]
  field_simp [htan.ne', hb.ne']

/-- **Theorem 2.4** (`\label{thm:quadratic}`, explicit polygons): if `P` and `Q` are nice
`n`-gons with side lengths `a` and `b` such that `Area(P) = n * Area(Q)`, then `n * b² = a²`. -/
theorem quadratic_of_nicePolygon_area_eq {n a b : ℕ}
    {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hP : IsNicePolygon P) (hQ : IsNicePolygon Q)
    (ha_len : ∀ i : Fin n, P.edgeLength i = (a : ℝ))
    (hb_len : ∀ i : Fin n, Q.edgeLength i = (b : ℝ))
    (harea : volume.real (P.hull ℝ) = (n : ℝ) * volume.real (Q.hull ℝ)) :
    n * b ^ 2 = a ^ 2 := by
  have hn : 3 ≤ n := ((isNicePolygon_def P).mp hP).1
  obtain ⟨a', ha', ha'_len, _⟩ := IsNicePolygon.exists_sideLength_and_area hP
  obtain ⟨b', hb', hb'_len, _⟩ := IsNicePolygon.exists_sideLength_and_area hQ
  have ha_eq : (a' : ℝ) = (a : ℝ) := by rw [← ha'_len ⟨0, by omega⟩, ha_len ⟨0, by omega⟩]
  have hb_eq : (b' : ℝ) = (b : ℝ) := by rw [← hb'_len ⟨0, by omega⟩, hb_len ⟨0, by omega⟩]
  have ha_pos : (0 : ℝ) < a := by rw [← ha_eq]; exact Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := by rw [← hb_eq]; exact Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htan_pos := tan_pi_div_pos_three_le hn
  have hha_pos : 0 < regularPolygonApothem n a := by
    rw [regularPolygonApothem_def]; positivity
  have hhb_pos : 0 < regularPolygonApothem n b := by
    rw [regularPolygonApothem_def]; positivity
  rw [nicePolygon_area_eq_half_base_mul_apothem hP ha_len,
    nicePolygon_area_eq_half_base_mul_apothem hQ hb_len] at harea
  have harea' : (a : ℝ) * regularPolygonApothem n a =
      (n : ℝ) * (b : ℝ) * regularPolygonApothem n b := by
    have hmul : (n : ℝ) * ((a : ℝ) * regularPolygonApothem n a) =
        (n : ℝ) * ((n : ℝ) * (b : ℝ) * regularPolygonApothem n b) := by linarith
    exact mul_left_cancel₀ hn_pos.ne' hmul
  have hratio1 : regularPolygonApothem n a / regularPolygonApothem n b =
      (n : ℝ) * (b : ℝ) / (a : ℝ) := by
    rw [div_eq_div_iff hhb_pos.ne' ha_pos.ne']
    linarith
  have hratio2 := apothem_ratio_eq_side_ratio hn a hb_pos
  have heq_ratios : (n : ℝ) * (b : ℝ) / (a : ℝ) = (a : ℝ) / (b : ℝ) := hratio1.symm.trans hratio2
  rw [div_eq_div_iff ha_pos.ne' hb_pos.ne'] at heq_ratios
  have hreal : (n : ℝ) * (b : ℝ) ^ 2 = (a : ℝ) ^ 2 := by linarith
  exact_mod_cast hreal

/-- **Theorem 2.4** (`\label{thm:quadratic}`, existential form): if `n` is grational, then there
exist positive integers `a, b ≥ 1` with `n * b² = a²`. -/
theorem exists_sq_eq_mul_sq_of_isGrational {n : ℕ} (hn : IsGrational n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n * b ^ 2 = a ^ 2 :=
  ((isGrational_iff_exists_side_ratio n).mp hn).2

end QuadraticRelation

section TheoremHard

/-- **Row-Tiling Remainder Elimination** (Theorem 2.5, `\label{thm:hard}`, Figures 36–38):
in a triangular room of `a` rows tiled by carpets of `b` rows (`n * b² = a²`), writing
`a = k * b + r` with remainder `0 ≤ r < b` and rational fraction `λ = r / b ∈ [0, 1)` gives
`a = (k + λ) * b` and `n = (k + λ)²`; since the square of a non-integer rational cannot be an
integer, `λ = 0` (`r = 0`), leaving zero uncovered strip (`a = k * b`). -/
theorem row_tiling_remainder_eq_zero {n a b : ℕ} (hb : 1 ≤ b) (hquad : n * b ^ 2 = a ^ 2) :
    a % b = 0 ∧ ∃ k : ℕ, a = k * b := by
  let k := a / b
  let r := a % b
  have hr_lt : r < b := Nat.mod_lt a (by omega)
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have ha_decomp : a = k * b + r := by
    have hdiv := Nat.div_add_mod a b
    dsimp only [k, r]
    linarith [Nat.mul_comm b (a / b)]
  let lam : ℚ := (r : ℚ) / (b : ℚ)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (Nat.cast_nonneg r) hb_pos.le
  have hlam_lt_one : lam < 1 := (div_lt_one hb_pos).mpr (by exact_mod_cast hr_lt)
  have ha_rat : (a : ℚ) = ((k : ℚ) + lam) * (b : ℚ) := by
    have ha_q : (a : ℚ) = (k : ℚ) * (b : ℚ) + (r : ℚ) := by exact_mod_cast ha_decomp
    dsimp only [lam]
    field_simp [hb_pos.ne']
    linarith
  let q : ℚ := (k : ℚ) + lam
  have hq_sq : (n : ℚ) = q ^ 2 := by
    have hquad_q : (n : ℚ) * (b : ℚ) ^ 2 = (a : ℚ) ^ 2 := by exact_mod_cast hquad
    have hb2_ne : (b : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
    have hmul : (n : ℚ) * (b : ℚ) ^ 2 = q ^ 2 * (b : ℚ) ^ 2 := by
      calc
        (n : ℚ) * (b : ℚ) ^ 2 = (a : ℚ) ^ 2 := hquad_q
        _ = (q * (b : ℚ)) ^ 2 := by rw [ha_rat]
        _ = q ^ 2 * (b : ℚ) ^ 2 := by ring
    exact mul_right_cancel₀ hb2_ne hmul
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_num : (q.num : ℚ) = q * (q.den : ℚ) := by
    conv_rhs => arg 1; rw [← Rat.num_div_den q]
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  have hnat_sq : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    have hz : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
      have hq_real : ((q.num ^ 2 : ℤ) : ℚ) = (((n : ℤ) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hq_num, hq_sq]
        ring
      exact_mod_cast hq_real
    zify
    rw [sq_abs]
    exact hz
  have hden_dvd : q.den ∣ q.num.natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨n, by linarith⟩
  have hden_eq_one : q.den = 1 := Nat.Coprime.eq_one_of_dvd q.reduced.symm hden_dvd
  have hlam_int : lam = ((q.num - (k : ℤ) : ℤ) : ℚ) := by
    have hq_eq : q = (q.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hden_eq_one]
      simp
    have hk_lam : lam = q - (k : ℚ) := by dsimp only [q]; ring
    rw [Int.cast_sub, Int.cast_natCast, hk_lam]
    exact congrArg (· - (k : ℚ)) hq_eq
  have hdiff_zero : q.num - (k : ℤ) = 0 := by
    have h0 : (0 : ℤ) ≤ q.num - (k : ℤ) := by
      have : (((0 : ℤ) : ℚ)) ≤ ((q.num - (k : ℤ) : ℤ) : ℚ) := by
        simpa [hlam_int] using hlam_nonneg
      exact_mod_cast this
    have h1 : q.num - (k : ℤ) < 1 := by
      have : ((q.num - (k : ℤ) : ℤ) : ℚ) < ((1 : ℤ) : ℚ) := by
        simpa [hlam_int] using hlam_lt_one
      exact_mod_cast this
    omega
  have hlam_zero : lam = 0 := by rw [hlam_int, hdiff_zero]; simp
  have hr_zero : r = 0 := by
    have hr_q : (r : ℚ) = 0 := by
      have := congrArg (fun t : ℚ ↦ t * (b : ℚ)) hlam_zero
      dsimp only [lam] at this
      rw [div_mul_cancel₀ _ hb_pos.ne', zero_mul] at this
      exact this
    exact_mod_cast hr_q
  refine ⟨hr_zero, k, ?_⟩
  omega

/-- **Doubled-Triangle Parallelogram Carpet Count** (Theorem 2.5, `\label{thm:hard}`,
Figures 39–40): doubling a `k`-row triangular tiling (with `2m + 1` carpets in row `m`) and
reflecting one copy produces a `k`-row parallelogram with `(2m + 1) + (2(k - 1 - m) + 1) = 2k`
carpets in every row, so `2 * ∑ m ∈ range k, (2m + 1) = 2 * k²`. -/
theorem doubled_triangle_parallelogram_count (k : ℕ) :
    (∑ m ∈ Finset.range k, ((2 * m + 1) + (2 * (k - 1 - m) + 1))) = 2 * k ^ 2 := by
  have hrow : ∀ m ∈ Finset.range k, (2 * m + 1) + (2 * (k - 1 - m) + 1) = 2 * k := by
    intro m hm
    rw [Finset.mem_range] at hm
    omega
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **Theorem 2.5** (`\label{thm:hard}`): every grational number is a perfect square (`n = k²`
for some integer `k ≥ 2`), proved by tiling the `a`-row triangular room with `k = a / b` rows of
`b`-row carpets (`n = ∑_{m < k} (2m + 1)`) and doubling/reflecting into a `k`-row parallelogram
with `2k` carpets per row (`2n = 2k²`). -/
theorem exists_eq_sq_of_isGrational {n : ℕ} (hn : IsGrational n) :
    ∃ k : ℕ, 2 ≤ k ∧ n = k ^ 2 := by
  obtain ⟨hn3, a, b, _, hb, hquad⟩ := (isGrational_iff_exists_side_ratio n).mp hn
  obtain ⟨_, k, ha_eq⟩ := row_tiling_remainder_eq_zero hb hquad
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hn_eq_sum : n = ∑ m ∈ Finset.range k, (2 * m + 1) := by
    have hmul : n * b ^ 2 = (∑ m ∈ Finset.range k, (2 * m + 1)) * b ^ 2 := by
      calc
        n * b ^ 2 = a ^ 2 := hquad
        _ = (k * b) ^ 2 := by rw [ha_eq]
        _ = k ^ 2 * b ^ 2 := by ring
        _ = (∑ m ∈ Finset.range k, (2 * m + 1)) * b ^ 2 := by
          rw [isosceles_tiling_card_eq_sq k]
    exact Nat.eq_of_mul_eq_mul_right hb2_pos hmul
  have hdouble : 2 * n = 2 * k ^ 2 := by
    calc
      2 * n = ∑ m ∈ Finset.range k, (2 * m + 1) + ∑ m ∈ Finset.range k, (2 * m + 1) := by
        rw [hn_eq_sum]; ring
      _ = ∑ m ∈ Finset.range k, (2 * m + 1) +
            ∑ m ∈ Finset.range k, (2 * (k - 1 - m) + 1) := by
        congr 1
        exact (Finset.sum_range_reflect (fun m ↦ 2 * m + 1) k).symm
      _ = ∑ m ∈ Finset.range k, ((2 * m + 1) + (2 * (k - 1 - m) + 1)) :=
        (Finset.sum_add_distrib).symm
      _ = 2 * k ^ 2 := doubled_triangle_parallelogram_count k
  have h_n_eq : n = k ^ 2 := by omega
  refine ⟨k, ?_, h_n_eq⟩
  by_contra hlt2
  have hk_le1 : k ≤ 1 := by omega
  have hsq_le1 : k ^ 2 ≤ 1 := by nlinarith
  omega

/-- **Theorem 2.5** (`\label{thm:hard}`, integer form): if an integer `n : ℤ` is grational, then
`n = k²` for some integer `k ≥ 2`. -/
theorem exists_eq_sq_of_isGrationalInt {n : ℤ} (hn : IsGrationalInt n) :
    ∃ k : ℤ, 2 ≤ k ∧ n = k ^ 2 := by
  rw [isGrationalInt_def] at hn
  obtain ⟨m, rfl, hm⟩ := hn
  obtain ⟨k, hk2, rfl⟩ := exists_eq_sq_of_isGrational hm
  exact ⟨(k : ℤ), by exact_mod_cast hk2, by push_cast; rfl⟩

/-- **Main Characterization Theorem** (Subsection 2.6, `\label{sub:3.7}`): a natural number `n`
is grational if and only if `n ≥ 3` and `n` is a perfect square. -/
theorem isGrational_iff (n : ℕ) :
    IsGrational n ↔ 3 ≤ n ∧ ∃ k : ℕ, n = k ^ 2 := by
  constructor
  · intro hn
    obtain ⟨k, hk2, rfl⟩ := exists_eq_sq_of_isGrational hn
    exact ⟨by nlinarith, k, rfl⟩
  · rintro ⟨hn3, k, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_le1 : k ≤ 1 := by omega
      nlinarith
    exact isGrational_sq hk2

/-- **Main Characterization Theorem (Two-or-Larger Square Form)**: a natural number `n` is
grational if and only if `n = k²` for some `k ≥ 2`. -/
theorem isGrational_iff_exists_two_le_sq (n : ℕ) :
    IsGrational n ↔ ∃ k : ℕ, 2 ≤ k ∧ n = k ^ 2 := by
  rw [isGrational_iff]
  constructor
  · rintro ⟨hn3, k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hlt
    have hk_le1 : k ≤ 1 := by omega
    nlinarith
  · rintro ⟨k, hk2, rfl⟩
    exact ⟨by nlinarith, k, rfl⟩

/-- **Main Characterization Theorem (Integer Form)**: an integer `n : ℤ` is grational if and only
if `n = k²` for some integer `k ≥ 2`. -/
theorem isGrationalInt_iff (n : ℤ) :
    IsGrationalInt n ↔ ∃ k : ℤ, 2 ≤ k ∧ n = k ^ 2 := by
  constructor
  · exact exists_eq_sq_of_isGrationalInt
  · rintro ⟨k, hk2, rfl⟩
    exact isGrationalInt_sq hk2

end TheoremHard

end Papers.arxiv_2508_08267
