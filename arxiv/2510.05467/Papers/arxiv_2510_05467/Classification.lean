module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons I: the structure of dyadic triangles", arXiv:2510.05467v1,
   https://arxiv.org/abs/2510.05467v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05467.Triangles

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Dyadic Triangles and Representative Hats

This module formalizes Section 4 (`S:ClassifTriangles`) of *Geometry of dyadic polygons I: the
structure of dyadic triangles* (`arXiv:2510.05467v1`) under standard Lean axioms.

## Main declarations

- `proposition_area`, `remark_orient`: area ratio $2^k$ invariance under $\circ$-isomorphism and
  orientation preservation or reversal by determinant sign.
- `ex_mmm0_triangle`, `ex_mmm0_boundaryType`, `ex_mmm0_area`, `ex_mmm0_noniso`: pairwise
  non-isomorphic hats of constant boundary type $(m, m, m)$.
- `onaxisMatrix`, `onaxisMatrixSwapped`, `lemma_onaxis`: integral unimodular maps sending
  nonzero integral vectors onto the coordinate axes.
- `exists_affine_upper_hat_of_clockwise`, `proposition_newclassif1_a`,
  `exists_affine_first_quad_hat_of_clockwise`, `proposition_newclassif1_b`, `remark_b2c2`:
  reduction of arbitrary dyadic triangles to upper-halfplane and first-quadrant integral hats.
- `remark_rightshats_right`, `remark_rightshats_hat`, `ex_i1m`, `shearMat2`, `lemma_infisoms`,
  `remark_infisoms`: oddness reductions, infinite shear families, and vertex-reversing symmetry.
- `nMat2`, `proposition_oddcoords`, `remark_oddcoords`: odd-coordinate reduction for hats.
- `IsRightHat`, `IsProperHat`, `IsCrookedHat`, `IsRepHatParams`, `repRightTriangle`,
  `theorem_reprhats_pointed_clockwise`, `theorem_reprhats`, `remark_6reprhats`, `remark_rightrepr`:
  hats taxonomy, main representative-hat classification theorem, six-permutation correspondence,
  and right-triangle equivalences.

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:ClassifTriangles`, `P:area`,
  `R:orient`, `Ex:mmm0`, `L:onaxis`, `P:newclassif1`, `R:b2c2`, `R:rightshats`, `Ex:i1m`,
  `L:infisoms`, `R:infisoms`, `P:oddcoords`, `R:oddcoords`, `T:reprhats`, `R:6reprhats`,
  `R:rightrepr`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

open scoped Papers.arxiv_2510_05467

/-! ## Area Ratio and Orientation (`P:area`, `R:orient`) -/

/-- Proposition `P:area`: if $\iota : T \to T'$ is a $\circ$-isomorphism between two dyadic
triangles, then the ratio of their areas (and Euclidean $\mathbb{R}$-hull areas) is $2^k$ for
some $k \in \mathbb{Z}$. -/
theorem proposition_area {T T' : DyadicTriangle} (ι : T.carrier ≃∘ T'.carrier) :
    ∃ k : ℤ,
      T.area / T'.area = (2 : ℝ) ^ k ∧
      T.toEuclidTriangle.volume / T'.toEuclidTriangle.volume = (2 : ℝ) ^ k := by
  obtain ⟨l, hl⟩ := dyadicTriangle_area_ratio_of_equiv ⟨ι⟩
  refine ⟨-l, ?_, ?_⟩
  · have hTpos : 0 < T.area := T.area_pos
    have h2l : (2 : ℝ) ^ l ≠ 0 := (zpow_pos (by norm_num) l).ne'
    rw [hl, zpow_neg]
    field_simp [hTpos.ne', h2l]
  · rw [T.euclidVolume_eq_area, T'.euclidVolume_eq_area]
    have hTpos : 0 < T.area := T.area_pos
    have h2l : (2 : ℝ) ^ l ≠ 0 := (zpow_pos (by norm_num) l).ne'
    rw [hl, zpow_neg]
    field_simp [hTpos.ne', h2l]

/-- Remark `R:orient`: if $\varphi(x) = x M + b$ maps $(T.A, T.B, T.C)$ to $(T'.A, T'.B, T'.C)$,
then $T'.\mathrm{signedArea} = T.\mathrm{signedArea} \cdot \det M$; positive determinant
preserves orientation, and negative determinant reverses orientation. -/
theorem remark_orient {T T' : DyadicTriangle} (M : GL (Fin 2) DyadicRat) (b : DyadicPlane)
    (hA : dyadicAffineOfMatrix M b T.A = T'.A)
    (hB : dyadicAffineOfMatrix M b T.B = T'.B)
    (hC : dyadicAffineOfMatrix M b T.C = T'.C) :
    T'.signedArea =
      T.signedArea * toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) ∧
    (0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det → (T.IsClockwise ↔ T'.IsClockwise)) ∧
    ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0 → (T.IsClockwise ↔ ¬ T'.IsClockwise)) := by
  have hmap : T.map (dyadicAffineOfMatrix M b) = T' := DyadicTriangle.ext hA hB hC
  have hs : T'.signedArea =
      T.signedArea * toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) := by
    rw [← hmap]; exact T.signedArea_map_of_matrix M b
  refine ⟨hs, ?_, ?_⟩
  · intro hdet
    have hdet_r : 0 < toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) := by
      rw [← map_zero toRealHom]; exact toRealHom_strictMono hdet
    rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def, hs]
    exact ⟨fun h ↦ mul_neg_of_neg_of_pos h hdet_r, fun h ↦ by
      rcases lt_trichotomy T.signedArea 0 with hlt | heq | hgt
      · exact hlt
      · exact absurd heq T.signedArea_ne_zero
      · linarith [mul_pos hgt hdet_r]⟩
  · intro hdet
    have hdet_r : toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) < 0 := by
      rw [← map_zero toRealHom]; exact toRealHom_strictMono hdet
    rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def, hs]
    exact ⟨fun h ↦ not_lt.mpr (mul_pos_of_neg_of_neg h hdet_r).le, fun h ↦ by
      rcases lt_trichotomy T.signedArea 0 with hlt | heq | hgt
      · exact hlt
      · exact absurd heq T.signedArea_ne_zero
      · exact absurd (mul_neg_of_pos_of_neg hgt hdet_r) h⟩

/-! ## Example `Ex:mmm0`: Non-Isomorphic Triangles of Boundary Type `(m, m, m)` -/

/-- The hat triangle $T_k$ with vertices $(0,0)$, $(m, km)$, and $(2m, 0)$ from Example
`Ex:mmm0`. -/
def ex_mmm0_triangle (m k : ℕ) (hm : 0 < m) (hk : 0 < k) : DyadicTriangle :=
  genHat (m : ℤ) (k * m) (2 * m) (mul_pos hk hm) (mul_pos (by decide) hm)

/-- Definitional formula for `ex_mmm0_triangle`. -/
theorem ex_mmm0_triangle_def (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ex_mmm0_triangle m k hm hk =
      genHat (m : ℤ) (k * m) (2 * m) (mul_pos hk hm) (mul_pos (by decide) hm) := rfl

/-- For odd positive $m$ and positive $k$, `ex_mmm0_triangle m k` has boundary type
`(m, m, m)`. -/
theorem ex_mmm0_boundaryType (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hm_odd : Odd m) :
    (ex_mmm0_triangle m k hm hk).boundaryType = ![m, m, m] := by
  rw [ex_mmm0_triangle_def, genHat_boundaryType]
  have hgcd : Int.gcd (m : ℤ) ((k * m : ℕ) : ℤ) = m := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (dvd_mul_left m k)]
  have hsub : ((2 * m : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) := by push_cast; ring
  have h0f : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have h2f : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  funext idx; fin_cases idx <;> [rw [h0f]; rw [h1f]; rw [h2f]]
  · change oddPartNat (Int.gcd (m : ℤ) ((k * m : ℕ) : ℤ)) = m
    rw [hgcd, oddPartNat_eq_self_of_odd hm_odd]
  · change oddPartNat (Int.gcd (((2 * m : ℕ) : ℤ) - (m : ℤ)) ((k * m : ℕ) : ℤ)) = m
    rw [hsub, hgcd, oddPartNat_eq_self_of_odd hm_odd]
  · change oddPartNat (2 * m) = m; rw [oddPartNat_two_mul, oddPartNat_eq_self_of_odd hm_odd]

/-- The area of `ex_mmm0_triangle m k` equals $k m^2$. -/
theorem ex_mmm0_area (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (ex_mmm0_triangle m k hm hk).area = (k : ℝ) * (m : ℝ) ^ 2 := by
  rw [ex_mmm0_triangle_def, genHat_area]; push_cast; ring

/-- For odd positive $k \neq l$ and positive $m$, `ex_mmm0_triangle m k` and
`ex_mmm0_triangle m l` are not $\circ$-isomorphic. -/
theorem ex_mmm0_noniso (m k l : ℕ) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hk_odd : Odd k) (hl_odd : Odd l) (hkl : k ≠ l) :
    ¬ Nonempty ((ex_mmm0_triangle m k hm hk).carrier ≃∘
      (ex_mmm0_triangle m l hm hl).carrier) := by
  rintro ⟨ι⟩
  obtain ⟨r, hr, -⟩ := proposition_area ι
  rw [ex_mmm0_area, ex_mmm0_area] at hr
  have hm2_ne : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hkl_r : (k : ℝ) = (2 : ℝ) ^ r * (l : ℝ) := by
    have h1 : (k : ℝ) / (l : ℝ) = (2 : ℝ) ^ r := by
      calc (k : ℝ) / (l : ℝ) = ((k : ℝ) * (m : ℝ) ^ 2) / ((l : ℝ) * (m : ℝ) ^ 2) := by field_simp
        _ = (2 : ℝ) ^ r := hr
    calc (k : ℝ) = ((k : ℝ) / (l : ℝ)) * (l : ℝ) := by field_simp
      _ = (2 : ℝ) ^ r * (l : ℝ) := by rw [h1]
  cases r with
  | ofNat n =>
    have hnat : k = 2 ^ n * l := Nat.cast_injective (R := ℝ) (by
      push_cast; simpa [zpow_natCast] using hkl_r)
    cases n with
    | zero => exact hkl (by simpa using hnat)
    | succ s =>
      exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr
        (by rw [hnat, pow_succ', mul_assoc]; exact dvd_mul_right 2 _))
  | negSucc n =>
    have h2pos : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    have hmul : (2 : ℝ) ^ (n + 1) * (k : ℝ) = (l : ℝ) := by
      rw [hkl_r, zpow_negSucc, ← mul_assoc, mul_inv_cancel₀ h2pos, one_mul]
    have hnat : 2 ^ (n + 1) * k = l := Nat.cast_injective (R := ℝ) (by push_cast; exact hmul)
    exact (Nat.not_even_iff_odd.mpr hl_odd) (even_iff_two_dvd.mpr
      (by rw [← hnat, pow_succ', mul_assoc]; exact dvd_mul_right 2 _))

/-! ## Integral Automorphisms Onto Coordinate Axes (`L:onaxis`) -/

/-- A $2 \times 2$ matrix over $\mathbb{D}$ is integral if all of its entries lie in
$\mathbb{Z}$. -/
def IsIntegralMat (M : Matrix (Fin 2) (Fin 2) DyadicRat) : Prop :=
  ∀ i j, ∃ z : ℤ, M i j = (z : DyadicRat)

/-- Definitional formula for `IsIntegralMat`. -/
theorem isIntegralMat_def (M : Matrix (Fin 2) (Fin 2) DyadicRat) :
    IsIntegralMat M ↔ ∀ i j, ∃ z : ℤ, M i j = (z : DyadicRat) := Iff.rfl

/-- Right multiplication by an integral matrix preserves `IsIntegralVec`. -/
theorem isIntegralVec_vecMul_of_isIntegralMat {M : Matrix (Fin 2) (Fin 2) DyadicRat}
    (hM : IsIntegralMat M) {P : DyadicPlane} (hP : IsIntegralVec P) :
    IsIntegralVec (Matrix.vecMul P M) := by
  rw [isIntegralVec_def] at hP ⊢
  rw [isIntegralMat_def] at hM
  obtain ⟨x₀, hx₀⟩ := hP 0
  obtain ⟨x₁, hx₁⟩ := hP 1
  intro j
  obtain ⟨a₀, ha₀⟩ := hM 0 j
  obtain ⟨a₁, ha₁⟩ := hM 1 j
  refine ⟨x₀ * a₀ + x₁ * a₁, ?_⟩
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx₀, hx₁, ha₀, ha₁]
  push_cast; rfl

theorem int_gcd_div_coprime {p₀ p₁ : ℤ} (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    let m : ℤ := (Int.gcd p₀ p₁ : ℤ)
    0 < Int.gcd p₀ p₁ ∧ Int.gcd (p₀ / m) (p₁ / m) = 1 ∧
      p₀ = (p₀ / m) * m ∧ p₁ = (p₁ / m) * m := by
  have hm_pos : 0 < Int.gcd p₀ p₁ := by
    by_contra hle
    have h0 := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hle)
    rcases hp with h | h <;> [exact h h0.1; exact h h0.2]
  obtain ⟨u, v, hcop, hp₀, hp₁⟩ := Int.exists_gcd_one hm_pos
  have hm_ne : ((Int.gcd p₀ p₁ : ℤ)) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
  have hu : p₀ / (Int.gcd p₀ p₁ : ℤ) = u := by
    nth_rw 1 [hp₀]
    exact Int.mul_ediv_cancel _ hm_ne
  have hv : p₁ / (Int.gcd p₀ p₁ : ℤ) = v := by
    nth_rw 1 [hp₁]
    exact Int.mul_ediv_cancel _ hm_ne
  exact ⟨hm_pos, by rwa [hu, hv], by rwa [hu], by rwa [hv]⟩

theorem onaxisIntMatrix_isUnit {p₀ p₁ : ℤ} (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    let m : ℤ := (Int.gcd p₀ p₁ : ℤ)
    let a : ℤ := p₀ / m
    let b : ℤ := p₁ / m
    let y : ℤ := Int.gcdA a b
    let nx : ℤ := Int.gcdB a b
    IsUnit ((y : DyadicRat) * (a : DyadicRat) - ((-b : ℤ) : DyadicRat) * (nx : DyadicRat)) := by
  dsimp only
  set m : ℤ := (Int.gcd p₀ p₁ : ℤ)
  set a : ℤ := p₀ / m
  set b : ℤ := p₁ / m
  have hcop : Int.gcd a b = 1 := (int_gcd_div_coprime hp).2.1
  have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    have h := Int.gcd_eq_gcd_ab a b; rw [hcop] at h; exact h.symm
  have hdet : (Int.gcdA a b : DyadicRat) * (a : DyadicRat) -
      ((-b : ℤ) : DyadicRat) * (Int.gcdB a b : DyadicRat) = 1 := by
    have h1 : (Int.gcdA a b : DyadicRat) * (a : DyadicRat) -
        ((-b : ℤ) : DyadicRat) * (Int.gcdB a b : DyadicRat) =
        ((a * Int.gcdA a b + b * Int.gcdB a b : ℤ) : DyadicRat) := by push_cast; ring
    rw [h1, hbez]; norm_cast
  rw [hdet]; exact isUnit_one

/-- The unimodular integer matrix $M_{ax}$ of Lemma `L:onaxis` with $\det M_{ax} = 1$, mapping
an integral nonzero vector $P = (p_0, p_1) = (ma, mb)$ to $(m, 0)$ where $m = \gcd(p_0, p_1)$. -/
noncomputable def onaxisIntMatrix (p₀ p₁ : ℤ) (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) : GL (Fin 2) DyadicRat :=
  let m : ℤ := (Int.gcd p₀ p₁ : ℤ)
  let a : ℤ := p₀ / m
  let b : ℤ := p₁ / m
  mkGL2 (Int.gcdA a b : DyadicRat) ((-b : ℤ) : DyadicRat)
    (Int.gcdB a b : DyadicRat) (a : DyadicRat) (onaxisIntMatrix_isUnit hp)

/-- Definitional formula for `onaxisIntMatrix`. -/
theorem onaxisIntMatrix_def (p₀ p₁ : ℤ) (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    onaxisIntMatrix p₀ p₁ hp =
      let m : ℤ := (Int.gcd p₀ p₁ : ℤ)
      let a : ℤ := p₀ / m
      let b : ℤ := p₁ / m
      mkGL2 (Int.gcdA a b : DyadicRat) ((-b : ℤ) : DyadicRat)
        (Int.gcdB a b : DyadicRat) (a : DyadicRat) (onaxisIntMatrix_isUnit hp) := rfl

/-- Column-swapped unimodular integer matrix $M'_{ax}$ of Lemma `L:onaxis` with
$\det M'_{ax} = -1$, mapping $(ma, mb)$ to $(0, m)$. -/
noncomputable def onaxisIntMatrixSwapped (p₀ p₁ : ℤ) (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    GL (Fin 2) DyadicRat :=
  onaxisIntMatrix p₀ p₁ hp * mkGL2 0 1 1 0 (by norm_num)

/-- Definitional formula for `onaxisIntMatrixSwapped`. -/
theorem onaxisIntMatrixSwapped_def (p₀ p₁ : ℤ) (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    onaxisIntMatrixSwapped p₀ p₁ hp =
      onaxisIntMatrix p₀ p₁ hp * mkGL2 0 1 1 0 (by norm_num) := rfl

private theorem onaxisIntMatrix_props (p₀ p₁ : ℤ) (hp : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    let M := onaxisIntMatrix p₀ p₁ hp
    let M' := onaxisIntMatrixSwapped p₀ p₁ hp
    let m := Int.gcd p₀ p₁
    0 < m ∧
    IsIntegralMat (M : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    IsIntegralMat (M' : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    (M : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 ∧
    (M' : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 ∧
    glToLinearEquiv M (intVec ![p₀, p₁]) = mkVec2 (m : DyadicRat) 0 ∧
    glToLinearEquiv M' (intVec ![p₀, p₁]) = mkVec2 0 (m : DyadicRat) := by
  dsimp only
  obtain ⟨hm_pos, hcop, hp₀, hp₁⟩ := int_gcd_div_coprime hp
  let m : ℤ := (Int.gcd p₀ p₁ : ℤ)
  let a : ℤ := p₀ / m; let b : ℤ := p₁ / m
  let y : ℤ := Int.gcdA a b; let nx : ℤ := Int.gcdB a b
  have hbez : a * y + b * nx = 1 := by
    have h := Int.gcd_eq_gcd_ab a b; rw [hcop] at h; exact h.symm
  have hM_val : (onaxisIntMatrix p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 (y : DyadicRat) ((-b : ℤ) : DyadicRat) (nx : DyadicRat) (a : DyadicRat) := by
    rw [onaxisIntMatrix_def, mkGL2_val]
  have hM'_val : (onaxisIntMatrixSwapped p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 ((-b : ℤ) : DyadicRat) (y : DyadicRat) (a : DyadicRat) (nx : DyadicRat) := by
    rw [onaxisIntMatrixSwapped_def, Matrix.GeneralLinearGroup.coe_mul, hM_val, mkGL2_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mkMat2_zero_zero, mkMat2_zero_one,
        mkMat2_one_zero, mkMat2_one_one]
  have hM_int : IsIntegralMat
      (onaxisIntMatrix p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat) := by
    rw [isIntegralMat_def, hM_val]; intro i j
    (fin_cases i <;> fin_cases j) <;>
      [exact ⟨y, rfl⟩; exact ⟨-b, rfl⟩; exact ⟨nx, rfl⟩; exact ⟨a, rfl⟩]
  have hM'_int : IsIntegralMat
      (onaxisIntMatrixSwapped p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat) := by
    rw [isIntegralMat_def, hM'_val]; intro i j
    (fin_cases i <;> fin_cases j) <;>
      [exact ⟨-b, rfl⟩; exact ⟨y, rfl⟩; exact ⟨a, rfl⟩; exact ⟨nx, rfl⟩]
  have hM_det : (onaxisIntMatrix p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 := by
    rw [hM_val, det_mkMat2]
    have h1 : (y : DyadicRat) * (a : DyadicRat) - ((-b : ℤ) : DyadicRat) * (nx : DyadicRat) =
        ((a * y + b * nx : ℤ) : DyadicRat) := by push_cast; ring
    rw [h1, hbez]; norm_cast
  have hM'_det :
      (onaxisIntMatrixSwapped p₀ p₁ hp : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 := by
    rw [onaxisIntMatrixSwapped_def, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
      hM_det, mkGL2_val, det_mkMat2]; norm_num
  have hM_vec : glToLinearEquiv (onaxisIntMatrix p₀ p₁ hp) (intVec ![p₀, p₁]) =
      mkVec2 ((Int.gcd p₀ p₁ : ℕ) : DyadicRat) 0 := by
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    funext i; fin_cases i <;> [rw [h0f]; rw [h1f]] <;>
      simp only [glToLinearEquiv_apply, hM_val, vecMul_mkMat2_zero, vecMul_mkMat2_one,
        mkVec2_zero, mkVec2_one, intVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · have hid : p₀ * y + p₁ * nx = m := by
        calc p₀ * y + p₁ * nx = (a * m) * y + (b * m) * nx := by rw [← hp₀, ← hp₁]
          _ = m * (a * y + b * nx) := by ring
          _ = m := by rw [hbez, mul_one]
      exact_mod_cast hid
    · have hid : p₀ * (-b) + p₁ * a = 0 := by
        calc p₀ * (-b) + p₁ * a = (a * m) * (-b) + (b * m) * a := by rw [← hp₀, ← hp₁]
          _ = 0 := by ring
      exact_mod_cast hid
  have hM'_vec : glToLinearEquiv (onaxisIntMatrixSwapped p₀ p₁ hp) (intVec ![p₀, p₁]) =
      mkVec2 0 ((Int.gcd p₀ p₁ : ℕ) : DyadicRat) := by
    rw [onaxisIntMatrixSwapped_def, glToLinearEquiv_mul, LinearEquiv.trans_apply, hM_vec]
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    funext i; fin_cases i <;> [rw [h0f]; rw [h1f]] <;>
      simp [glToLinearEquiv_apply, mkGL2_val, vecMul_mkMat2_zero, vecMul_mkMat2_one,
        mkVec2_zero, mkVec2_one]
  exact ⟨hm_pos, hM_int, hM'_int, hM_det, hM'_det, hM_vec, hM'_vec⟩

theorem intVec_ne_zero_iff (p : Fin 2 → ℤ) :
    intVec p ≠ 0 ↔ p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  constructor
  · intro hne; by_contra h0; push Not at h0
    apply hne; ext i; fin_cases i <;> simp [intVec_apply, h0.1, h0.2]
  · intro hp heq; rcases hp with h0 | h1
    · exact h0 (by exact_mod_cast (by simpa [intVec_apply] using congrFun heq 0 :
        (p 0 : DyadicRat) = 0))
    · exact h1 (by exact_mod_cast (by simpa [intVec_apply] using congrFun heq 1 :
        (p 1 : DyadicRat) = 0))

/-- The unimodular integer matrix $M_{ax} \in \mathrm{GL}(2, \mathbb{D})$ mapping an arbitrary
nonzero integral vector $P \in \mathbb{D}^2$ onto $(m, 0)$ with $m > 0$. -/
noncomputable def onaxisMatrix (P : DyadicPlane) (hP_int : IsIntegralVec P)
    (hP_ne : P ≠ 0) : GL (Fin 2) DyadicRat :=
  let p := Classical.choose ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  let hp : P = intVec p := Classical.choose_spec ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  onaxisIntMatrix (p 0) (p 1) ((intVec_ne_zero_iff p).mp (hp ▸ hP_ne))

/-- Definitional formula for `onaxisMatrix`. -/
theorem onaxisMatrix_def (P : DyadicPlane) (hP_int : IsIntegralVec P) (hP_ne : P ≠ 0) :
    onaxisMatrix P hP_int hP_ne =
      let p := Classical.choose ((isIntegralVec_iff_exists_intVec P).mp hP_int)
      let hp : P = intVec p :=
        Classical.choose_spec ((isIntegralVec_iff_exists_intVec P).mp hP_int)
      onaxisIntMatrix (p 0) (p 1) ((intVec_ne_zero_iff p).mp (hp ▸ hP_ne)) := rfl

/-- Column-swapped unimodular integer matrix $M'_{ax} \in \mathrm{GL}(2, \mathbb{D})$ mapping a
nonzero integral vector $P \in \mathbb{D}^2$ onto $(0, m)$ with $m > 0$. -/
noncomputable def onaxisMatrixSwapped (P : DyadicPlane) (hP_int : IsIntegralVec P)
    (hP_ne : P ≠ 0) : GL (Fin 2) DyadicRat :=
  let p := Classical.choose ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  let hp : P = intVec p := Classical.choose_spec ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  onaxisIntMatrixSwapped (p 0) (p 1) ((intVec_ne_zero_iff p).mp (hp ▸ hP_ne))

/-- Definitional formula for `onaxisMatrixSwapped`. -/
theorem onaxisMatrixSwapped_def (P : DyadicPlane) (hP_int : IsIntegralVec P) (hP_ne : P ≠ 0) :
    onaxisMatrixSwapped P hP_int hP_ne =
      let p := Classical.choose ((isIntegralVec_iff_exists_intVec P).mp hP_int)
      let hp : P = intVec p :=
        Classical.choose_spec ((isIntegralVec_iff_exists_intVec P).mp hP_int)
      onaxisIntMatrixSwapped (p 0) (p 1) ((intVec_ne_zero_iff p).mp (hp ▸ hP_ne)) := rfl

/-- Generalized Lemma `L:onaxis` for any nonzero integral vector $P = \mathrm{intVec}(p) \in
\mathbb{D}^2$: $M_{ax}$ (`det = 1`) maps $P$ to $(m, 0)$ and $M'_{ax}$ (`det = -1`) maps $P$ to
$(0, m)$ with $m = \gcd(p_0, p_1) > 0$. -/
theorem lemma_onaxis_of_ne_zero (P : DyadicPlane) (p : Fin 2 → ℤ) (hp : P = intVec p)
    (hP_ne : P ≠ 0) :
    let hP_int : IsIntegralVec P := hp ▸ isIntegralVec_intVec p
    let M := onaxisMatrix P hP_int hP_ne
    let M' := onaxisMatrixSwapped P hP_int hP_ne
    let m := Int.gcd (p 0) (p 1)
    0 < m ∧
    IsIntegralMat (M : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    IsIntegralMat (M' : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    (M : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 ∧
    (M' : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 ∧
    glToLinearEquiv M P = mkVec2 (m : DyadicRat) 0 ∧
    glToLinearEquiv M' P = mkVec2 0 (m : DyadicRat) := by
  intro hP_int M M' m
  let q := Classical.choose ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  have hq : P = intVec q := Classical.choose_spec ((isIntegralVec_iff_exists_intVec P).mp hP_int)
  have hqp : q = p := intVec_injective (hq.symm.trans hp)
  have hq_vec : intVec ![q 0, q 1] = P := by
    rw [hq]; ext i; fin_cases i <;> simp [intVec_apply]
  have hprops := onaxisIntMatrix_props (q 0) (q 1) ((intVec_ne_zero_iff q).mp (hq ▸ hP_ne))
  dsimp only at hprops
  rw [← onaxisMatrix_def P hP_int hP_ne, ← onaxisMatrixSwapped_def P hP_int hP_ne, hq_vec,
    hqp] at hprops
  exact hprops

/-- Lemma `L:onaxis`: for an integral point $P \in \mathbb{D}^2$ not belonging to the coordinate
axes ($P_0 \neq 0 \land P_1 \neq 0$), `onaxisMatrix` ($\det = 1$) maps $P$ onto $(m, 0)$ and
`onaxisMatrixSwapped` ($\det = -1$) maps $P$ onto $(0, m)$ with $m = \gcd(p_0, p_1) > 0$. -/
theorem lemma_onaxis (P : DyadicPlane) (p : Fin 2 → ℤ) (hp : P = intVec p)
    (hP_axes : P 0 ≠ 0 ∧ P 1 ≠ 0) :
    let hP_ne : P ≠ 0 := fun h0 ↦ hP_axes.1 (by simp [h0])
    let hP_int : IsIntegralVec P := hp ▸ isIntegralVec_intVec p
    let M := onaxisMatrix P hP_int hP_ne
    let M' := onaxisMatrixSwapped P hP_int hP_ne
    let m := Int.gcd (p 0) (p 1)
    0 < m ∧
    IsIntegralMat (M : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    IsIntegralMat (M' : Matrix (Fin 2) (Fin 2) DyadicRat) ∧
    (M : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 ∧
    (M' : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 ∧
    glToLinearEquiv M P = mkVec2 (m : DyadicRat) 0 ∧
    glToLinearEquiv M' P = mkVec2 0 (m : DyadicRat) :=
  lemma_onaxis_of_ne_zero P p hp (fun h0 ↦ hP_axes.1 (by simp [h0]))

/-! ## Reduction to Upper-Halfplane and First-Quadrant Hats (`P:newclassif1`, `R:b2c2`) -/

private theorem vecMul_mkMat2_eq (a b c d : DyadicRat) (v : DyadicPlane) :
    Matrix.vecMul v (mkMat2 a b c d) =
      mkVec2 (v 0 * a + v 1 * c) (v 0 * b + v 1 * d) := by
  ext idx
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  fin_cases idx <;> [rw [h0f]; rw [h1f]]
  · rw [vecMul_mkMat2_zero, mkVec2_zero]
  · rw [vecMul_mkMat2_one, mkVec2_one]

private theorem twoZpow_neg_ratCast (k : ℕ) :
    ((twoZpow (-(k : ℤ)) : DyadicRat) : ℚ) = ((2 : ℚ) ^ k)⁻¹ := by
  have h1 : (twoZpow (-(k : ℤ)) * twoZpow (k : ℤ) : DyadicRat) = 1 :=
    twoZpow_neg_mul_self (k : ℤ)
  have h2 : ((twoZpow (-(k : ℤ)) : DyadicRat) : ℚ) *
      ((twoZpow (k : ℤ) : DyadicRat) : ℚ) = 1 := by
    have hq := congrArg (fun x : DyadicRat ↦ (x : ℚ)) h1
    simpa [twoZpow_natCast] using hq
  rw [twoZpow_natCast] at h2
  have hpow : (((2 : DyadicRat) ^ k : DyadicRat) : ℚ) = (2 : ℚ) ^ k := by norm_cast
  rw [hpow] at h2
  exact eq_inv_of_mul_eq_one_left h2

/-- Density of dyadic rationals: between any two distinct rationals $u < v$ there exists a
dyadic rational $d \in \mathbb{D}$ with $u \le d \le v$. -/
theorem exists_dyadic_in_Icc_of_lt {u v : ℚ} (huv : u < v) :
    ∃ d : DyadicRat, u ≤ (d : ℚ) ∧ (d : ℚ) ≤ v := by
  have hvu : 0 < v - u := sub_pos.mpr huv
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (v - u))
  have h2N : (1 / (v - u) : ℚ) < (2 : ℚ) ^ N := by
    have hlt : (N : ℚ) < (2 : ℚ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact lt_trans hN hlt
  have hmul : 1 < (v - u) * (2 : ℚ) ^ N := by
    have h1 := (div_lt_iff₀ hvu).mp h2N
    linarith
  let n : ℤ := ⌈u * (2 : ℚ) ^ N⌉
  have hn_ge : u * (2 : ℚ) ^ N ≤ (n : ℚ) := Int.le_ceil _
  have hn_lt : (n : ℚ) < u * (2 : ℚ) ^ N + 1 := Int.ceil_lt_add_one _
  have hn_le : (n : ℚ) ≤ v * (2 : ℚ) ^ N := by linarith
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ N := pow_pos (by norm_num) N
  refine ⟨(n : DyadicRat) * twoZpow (-(N : ℤ)), ?_, ?_⟩
  · have hd : (((n : DyadicRat) * twoZpow (-(N : ℤ)) : DyadicRat) : ℚ) =
        (n : ℚ) / (2 : ℚ) ^ N := by
      push_cast [twoZpow_neg_ratCast, div_eq_mul_inv]; rfl
    rw [hd, le_div_iff₀ h2pos]
    exact hn_ge
  · have hd : (((n : DyadicRat) * twoZpow (-(N : ℤ)) : DyadicRat) : ℚ) =
        (n : ℚ) / (2 : ℚ) ^ N := by
      push_cast [twoZpow_neg_ratCast, div_eq_mul_inv]; rfl
    rw [hd, div_le_iff₀ h2pos]
    exact hn_le

private theorem reflX_signedArea (T : DyadicTriangle) :
    (T.map reflX_affineEquiv).signedArea = -T.signedArea := by
  rw [reflX_affineEquiv_def, T.signedArea_map_of_matrix _ 0, mkGL2_val, det_mkMat2]
  simp [toRealHom_apply]

private theorem isClockwise_reflX {T : DyadicTriangle} (hcw : ¬ T.IsClockwise) :
    (T.map reflX_affineEquiv).IsClockwise := by
  have hpos : 0 < T.signedArea := by
    rw [DyadicTriangle.isClockwise_def] at hcw
    exact lt_of_le_of_ne (not_lt.mp hcw) T.signedArea_ne_zero.symm
  rw [DyadicTriangle.isClockwise_def, reflX_signedArea]; exact neg_lt_zero.mpr hpos

private theorem exists_isClockwise_equiv (T : DyadicTriangle) :
    ∃ T' : DyadicTriangle, T'.IsClockwise ∧ Nonempty (T.carrier ≃∘ T'.carrier) := by
  by_cases hcw : T.IsClockwise
  · exact ⟨T, hcw, ⟨DyadicMidEquiv.equivOfAffineEquiv (AffineEquiv.refl DyadicRat DyadicPlane)
      (Set.image_id _)⟩⟩
  · exact ⟨T.map reflX_affineEquiv, isClockwise_reflX hcw, ⟨T.carrierEquivMap reflX_affineEquiv⟩⟩

/-- Orientation-preserving part (a) of Proposition `P:newclassif1`: every clockwise dyadic triangle
is mapped by an affine equivalence $x \mapsto x M + b$ with $\det M > 0$ onto an upper-halfplane
integral hat `genHat i' j' m hj' hm`. -/
theorem exists_affine_upper_hat_of_clockwise {T : DyadicTriangle} (hT : T.IsClockwise) :
    ∃ (i' : ℤ) (j' m : ℕ) (hj' : 0 < j') (hm : 0 < m)
      (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
      T.map (dyadicAffineOfMatrix M b) = genHat i' j' m hj' hm := by
  let φ₁ := trans_affineEquiv (-T.A); let T₁ := T.map φ₁
  have hT₁A : T₁.A = 0 := by change φ₁ T.A = 0; rw [trans_affineEquiv_apply, add_neg_cancel]
  obtain ⟨k₀, -, hint, -⟩ := corollary_fracint ({T₁.B, T₁.C} : Finset DyadicPlane)
  let φ₂ := scaleAffine2 (k₀ : ℤ) (k₀ : ℤ); let T₂ := T₁.map φ₂
  have hT₂A : T₂.A = 0 := by
    change φ₂ T₁.A = 0; rw [hT₁A, scaleAffine2_apply]
    ext idx; fin_cases idx <;> simp [mkVec2_zero, mkVec2_one]
  have hB₂_int : IsIntegralVec T₂.B := hint _ (Finset.mem_image_of_mem _ (by simp))
  have hC₂_int : IsIntegralVec T₂.C := hint _ (Finset.mem_image_of_mem _ (by simp))
  obtain ⟨cZ, hcZ⟩ := (isIntegralVec_iff_exists_intVec T₂.C).mp hC₂_int
  have hC₂_ne : T₂.C ≠ 0 := fun h0 ↦ T₂.A_ne_C (hT₂A.trans h0.symm)
  obtain ⟨hm_pos, hMax_int, -, hMax_det, -, hMax_vec, -⟩ :=
    lemma_onaxis_of_ne_zero T₂.C cZ hcZ hC₂_ne
  let M_ax := onaxisMatrix T₂.C (hcZ ▸ isIntegralVec_intVec cZ) hC₂_ne
  let m := Int.gcd (cZ 0) (cZ 1); let φ₃ := dyadicAffineOfMatrix M_ax 0; let T₃ := T₂.map φ₃
  have hB₃_int : IsIntegralVec T₃.B := by
    change IsIntegralVec (φ₃ T₂.B); rw [dyadicAffineOfMatrix_apply, add_zero]
    exact isIntegralVec_vecMul_of_isIntegralMat hMax_int hB₂_int
  obtain ⟨bZ, hbZ⟩ := (isIntegralVec_iff_exists_intVec T₃.B).mp hB₃_int
  let M : GL (Fin 2) DyadicRat := (1 * scaleMat2 (k₀ : ℤ) (k₀ : ℤ)) * M_ax
  let b : DyadicPlane :=
    Matrix.vecMul (Matrix.vecMul (-T.A) (scaleMat2 (k₀ : ℤ) (k₀ : ℤ) :
      Matrix (Fin 2) (Fin 2) DyadicRat)) (M_ax : Matrix (Fin 2) (Fin 2) DyadicRat)
  have hcomp : (φ₁.trans φ₂).trans φ₃ = dyadicAffineOfMatrix M b := by
    rw [show φ₁ = dyadicAffineOfMatrix 1 (-T.A) from trans_affineEquiv_def (-T.A),
      show φ₂ = dyadicAffineOfMatrix (scaleMat2 (k₀ : ℤ) (k₀ : ℤ)) 0 from
        scaleAffine2_def (k₀ : ℤ) (k₀ : ℤ),
      dyadicAffineOfMatrix_trans, dyadicAffineOfMatrix_trans, add_zero, add_zero]
  have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
    dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one, one_mul, hMax_det, mul_one]
    exact scaleMat2_det_pos (k₀ : ℤ) (k₀ : ℤ)
  have hT₃_eq : T.map (dyadicAffineOfMatrix M b) = T₃ := by
    rw [← hcomp]; apply DyadicTriangle.ext <;> rfl
  have hT₃A : T₃.A = mkVec2 0 0 := by
    change φ₃ T₂.A = mkVec2 0 0; rw [hT₂A, dyadicAffineOfMatrix_apply, add_zero, Matrix.zero_vecMul]
    ext idx; fin_cases idx <;> simp [mkVec2_zero, mkVec2_one]
  have hT₃B : T₃.B = mkVec2 (bZ 0 : DyadicRat) (bZ 1 : DyadicRat) := by
    rw [hbZ]; ext idx; fin_cases idx <;> simp [intVec_apply, mkVec2_zero, mkVec2_one]
  have hT₃C : T₃.C = mkVec2 (m : DyadicRat) 0 := by
    change φ₃ T₂.C = mkVec2 (m : DyadicRat) 0
    rw [dyadicAffineOfMatrix_apply, add_zero, ← glToLinearEquiv_apply]; exact hMax_vec
  have hT₃_cw : T₃.IsClockwise :=
    ((remark_orient M b (congrArg DyadicTriangle.A hT₃_eq)
      (congrArg DyadicTriangle.B hT₃_eq) (congrArg DyadicTriangle.C hT₃_eq)).2.1 hM_det).mp hT
  have hj_pos_z : 0 < bZ 1 := by
    rw [DyadicTriangle.isClockwise_def, DyadicTriangle.signedArea_def,
      hT₃A, hT₃B, hT₃C, det2_def] at hT₃_cw
    simp only [Pi.sub_apply, embedReal_apply, mkVec2_zero, mkVec2_one, map_zero,
      map_intCast, map_natCast, sub_zero, mul_zero, zero_sub] at hT₃_cw
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    exact_mod_cast (by nlinarith : (0 : ℝ) < (bZ 1 : ℝ))
  let j' : ℕ := (bZ 1).toNat
  refine ⟨bZ 0, j', m, by omega, hm_pos, M, b, hM_det, ?_⟩
  rw [hT₃_eq]; apply DyadicTriangle.ext
  · rw [hT₃A, genHat_A]
  · rw [hT₃B, genHat_B]; congr 1
    rw [← Int.cast_natCast (R := DyadicRat), Int.toNat_of_nonneg hj_pos_z.le]
  · rw [hT₃C, genHat_C]

/-- Proposition `P:newclassif1` (a): every dyadic triangle $T$ is $\circ$-isomorphic to an
integral hat triangle `genHat i' j' m hj' hm` in the upper halfplane. -/
theorem proposition_newclassif1_a (T : DyadicTriangle) :
    ∃ (i' : ℤ) (j' m : ℕ) (hj' : 0 < j') (hm : 0 < m),
      Nonempty (T.carrier ≃∘ (genHat i' j' m hj' hm).carrier) := by
  obtain ⟨T', hT'cw, ⟨ι₁⟩⟩ := exists_isClockwise_equiv T
  obtain ⟨i', j', m, hj', hm, M, b, -, hmap⟩ := exists_affine_upper_hat_of_clockwise hT'cw
  exact ⟨i', j', m, hj', hm, ⟨ι₁.trans (hmap ▸ T'.carrierEquivMap (dyadicAffineOfMatrix M b))⟩⟩

private theorem dyadic_nonneg_reduced_pow2 (d : DyadicRat) (hd : 0 ≤ (d : ℚ)) :
    (∃ n : ℕ, d = (n : DyadicRat)) ∨
    (∃ (n k : ℕ), 0 < k ∧ Odd n ∧ d * (2 : DyadicRat) ^ k = (n : DyadicRat)) := by
  obtain ⟨k₀, n₀, -, hdn₀, -⟩ := exists_clear_denom_vec2 (mkVec2 d 0)
  rw [mkVec2_zero] at hdn₀
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k₀ := pow_pos (by norm_num) k₀
  have hdn₀_q : (d : ℚ) * (2 : ℚ) ^ k₀ = (n₀ : ℚ) := by
    have h1 : ((d * (2 : DyadicRat) ^ k₀ : DyadicRat) : ℚ) = (d : ℚ) * (2 : ℚ) ^ k₀ := by
      push_cast; rfl
    have h2 : ((n₀ : DyadicRat) : ℚ) = (n₀ : ℚ) := by push_cast; rfl
    rw [← h1, hdn₀, h2]
  have hn₀_nn : (0 : ℤ) ≤ n₀ := by
    exact_mod_cast (by rw [← hdn₀_q]; exact mul_nonneg hd h2k_pos.le : (0 : ℚ) ≤ (n₀ : ℚ))
  let n_raw : ℕ := n₀.toNat
  have hn_raw_z : (n_raw : ℤ) = n₀ := Int.toNat_of_nonneg hn₀_nn
  by_cases h0 : n_raw = 0
  · left; refine ⟨0, ?_⟩
    rw [show n₀ = 0 by omega, Int.cast_zero] at hdn₀
    exact (mul_eq_zero.mp hdn₀).resolve_right (pow_ne_zero k₀ (by norm_num))
  · obtain ⟨r, hr⟩ := exists_two_pow_mul_oddPartNat n_raw
    let no := oddPartNat n_raw; have hno_odd : Odd no := oddPartNat_odd (Nat.pos_of_ne_zero h0)
    by_cases hle : k₀ ≤ r
    · left; refine ⟨2 ^ (r - k₀) * no, ?_⟩
      have hnat : n_raw = 2 ^ (r - k₀) * no * 2 ^ k₀ := by
        calc n_raw = 2 ^ r * no := hr
          _ = 2 ^ (r - k₀ + k₀) * no := by rw [Nat.sub_add_cancel hle]
          _ = 2 ^ (r - k₀) * no * 2 ^ k₀ := by rw [pow_add]; ring
      have hn_mul : (n₀ : DyadicRat) = ((2 ^ (r - k₀) * no : ℕ) : DyadicRat) *
          (2 : DyadicRat) ^ k₀ := by
        rw [← hn_raw_z]; exact_mod_cast (by rw [hnat]; push_cast; rfl :
          (n_raw : ℤ) = ((2 ^ (r - k₀) * no : ℕ) : ℤ) * (2 : ℤ) ^ k₀)
      exact mul_right_cancel₀ (pow_ne_zero k₀ (by norm_num : (2 : DyadicRat) ≠ 0))
        (hdn₀.trans hn_mul)
    · right; have hlt : r < k₀ := not_le.mp hle
      refine ⟨no, k₀ - r, Nat.sub_pos_of_lt hlt, hno_odd, ?_⟩
      have hsplit : (2 : DyadicRat) ^ k₀ = (2 : DyadicRat) ^ (k₀ - r) * (2 : DyadicRat) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have hn_mul : (n₀ : DyadicRat) = (no : DyadicRat) * (2 : DyadicRat) ^ r := by
        rw [← hn_raw_z]; exact_mod_cast (by rw [hr, mul_comm]; push_cast; rfl :
          (n_raw : ℤ) = (no : ℤ) * (2 : ℤ) ^ r)
      apply mul_right_cancel₀ (pow_ne_zero r (by norm_num : (2 : DyadicRat) ≠ 0))
      calc d * (2 : DyadicRat) ^ (k₀ - r) * (2 : DyadicRat) ^ r
          = d * (2 : DyadicRat) ^ k₀ := by rw [mul_assoc, ← hsplit]
        _ = (n₀ : DyadicRat) := hdn₀
        _ = (no : DyadicRat) * (2 : DyadicRat) ^ r := hn_mul

private theorem exists_dyadic_shear_reduced (i' : ℤ) (j m₀ : ℕ) (hj : 0 < j) (hm₀ : 0 < m₀) :
    ∃ (c : DyadicRat) (n k : ℕ), n ≤ m₀ * 2 ^ k ∧
      ((i' : DyadicRat) + (j : DyadicRat) * c) * (2 : DyadicRat) ^ k = (n : DyadicRat) ∧
      (k = 0 ∨ Odd n) := by
  have hj_q : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj
  have huv : -(i' : ℚ) / (j : ℚ) < ((m₀ : ℚ) - (i' : ℚ)) / (j : ℚ) := by
    rw [div_lt_div_iff_of_pos_right hj_q]
    have hm₀_q : (0 : ℚ) < (m₀ : ℚ) := by exact_mod_cast hm₀
    linarith
  obtain ⟨c, huc, hcv⟩ := exists_dyadic_in_Icc_of_lt huv
  have hc_range : 0 ≤ (i' : ℚ) + (j : ℚ) * (c : ℚ) ∧
      (i' : ℚ) + (j : ℚ) * (c : ℚ) ≤ (m₀ : ℚ) := by
    have h1 := (div_le_iff₀ hj_q).mp huc; have h2 := (le_div_iff₀ hj_q).mp hcv
    constructor <;> linarith
  let d : DyadicRat := (i' : DyadicRat) + (j : DyadicRat) * c
  have hd_q : (d : ℚ) = (i' : ℚ) + (j : ℚ) * (c : ℚ) := by dsimp [d]
  rcases dyadic_nonneg_reduced_pow2 d (hd_q ▸ hc_range.1) with
    ⟨n, hdn⟩ | ⟨n, k, -, hn_odd, hdn⟩
  · refine ⟨c, n, 0, ?_, by simpa using hdn, Or.inl rfl⟩
    rw [pow_zero, mul_one]
    have hnc : ((n : DyadicRat) : ℚ) = (n : ℚ) := by push_cast; rfl
    exact_mod_cast (by rw [← hnc, ← hdn, hd_q]; exact hc_range.2 : (n : ℚ) ≤ (m₀ : ℚ))
  · refine ⟨c, n, k, ?_, hdn, Or.inr hn_odd⟩
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (by norm_num) k
    have h1 : ((d * (2 : DyadicRat) ^ k : DyadicRat) : ℚ) = (d : ℚ) * (2 : ℚ) ^ k := by
      push_cast; rfl
    have h2 : ((n : DyadicRat) : ℚ) = (n : ℚ) := by push_cast; rfl
    have h3 : (d : ℚ) * (2 : ℚ) ^ k = (n : ℚ) := by rw [← h1, hdn, h2]
    exact_mod_cast (by rw [← h3, hd_q]; push_cast; nlinarith [hc_range.2] :
      (n : ℚ) ≤ ((m₀ * 2 ^ k : ℕ) : ℚ))

private theorem genHat_map_shear_scale (i' : ℤ) (j m₀ : ℕ) (hj : 0 < j) (hm₀ : 0 < m₀)
    (c : DyadicRat) (n k : ℕ)
    (hdn : ((i' : DyadicRat) + (j : DyadicRat) * c) * (2 : DyadicRat) ^ k = (n : DyadicRat)) :
    (genHat i' j m₀ hj hm₀).map
        ((dyadicAffineOfMatrix (mkGL2 1 0 c 1 (by norm_num)) 0).trans
          (scaleAffine2 (k : ℤ) 0)) =
      genHat (n : ℤ) j (m₀ * 2 ^ k) hj (mul_pos hm₀ (pow_pos (by decide) k)) := by
  let φ_sh := dyadicAffineOfMatrix (mkGL2 1 0 c 1 (by norm_num)) 0
  have htr : (genHat i' j m₀ hj hm₀).map (φ_sh.trans (scaleAffine2 (k : ℤ) 0)) =
      ((genHat i' j m₀ hj hm₀).map φ_sh).map (scaleAffine2 (k : ℤ) 0) := by
    apply DyadicTriangle.ext <;> rfl
  rw [htr]; dsimp only [φ_sh]
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  apply DyadicTriangle.ext <;> (funext idx; fin_cases idx <;> [rw [h0f]; rw [h1f]]) <;>
    simp only [DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
      genHat_A, genHat_B, genHat_C, dyadicAffineOfMatrix_apply, add_zero, mkGL2_val,
      vecMul_mkMat2_eq, scaleAffine2_apply, mkVec2_zero, mkVec2_one, twoZpow_natCast,
      twoZpow_zero]
  · ring
  · ring
  · calc ((i' : DyadicRat) * 1 + (j : DyadicRat) * c) * (2 : DyadicRat) ^ k
        = ((i' : DyadicRat) + (j : DyadicRat) * c) * (2 : DyadicRat) ^ k := by ring
      _ = (n : DyadicRat) := hdn
      _ = ((n : ℤ) : DyadicRat) := by norm_cast
  · ring
  · push_cast; ring
  · ring

/-- Orientation-preserving part (b) of Proposition `P:newclassif1`: every clockwise dyadic triangle
is mapped by an affine equivalence $x \mapsto x M + b$ with $\det M > 0$ onto a first-quadrant
integral hat `genHat (i : ℤ) j m hj hm` with $0 \le i \le m$. -/
theorem exists_affine_first_quad_hat_of_clockwise {T : DyadicTriangle} (hT : T.IsClockwise) :
    ∃ (i j m : ℕ) (hj : 0 < j) (hm : 0 < m)
      (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      i ≤ m ∧ 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
      T.map (dyadicAffineOfMatrix M b) = genHat (i : ℤ) j m hj hm := by
  obtain ⟨i', j, m₀, hj, hm₀, M₁, b₁, hM₁_det, hmap₁⟩ :=
    exists_affine_upper_hat_of_clockwise hT
  obtain ⟨c, i, k, him, hdn, -⟩ := exists_dyadic_shear_reduced i' j m₀ hj hm₀
  let m : ℕ := m₀ * 2 ^ k; have hm : 0 < m := mul_pos hm₀ (pow_pos (by decide) k)
  let M_sh : GL (Fin 2) DyadicRat := mkGL2 1 0 c 1 (by norm_num)
  let M_sc : GL (Fin 2) DyadicRat := scaleMat2 (k : ℤ) 0
  let M : GL (Fin 2) DyadicRat := M₁ * (M_sh * M_sc)
  let b : DyadicPlane :=
    Matrix.vecMul b₁ ((M_sh * M_sc : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)
  have hφ : dyadicAffineOfMatrix M b =
      (dyadicAffineOfMatrix M₁ b₁).trans
        ((dyadicAffineOfMatrix M_sh 0).trans (scaleAffine2 (k : ℤ) 0)) := by
    rw [scaleAffine2_def, dyadicAffineOfMatrix_trans, dyadicAffineOfMatrix_trans,
      Matrix.zero_vecMul, add_zero, add_zero]
  have hM_sh_det : (M_sh : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 := by
    rw [mkGL2_val, det_mkMat2]; ring
  have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
    dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul, hM_sh_det, one_mul]
    exact mul_pos hM₁_det (scaleMat2_det_pos (k : ℤ) 0)
  refine ⟨i, j, m, hj, hm, M, b, him, hM_det, ?_⟩
  rw [hφ]
  have htr : T.map ((dyadicAffineOfMatrix M₁ b₁).trans
      ((dyadicAffineOfMatrix M_sh 0).trans (scaleAffine2 (k : ℤ) 0))) =
      (T.map (dyadicAffineOfMatrix M₁ b₁)).map
        ((dyadicAffineOfMatrix M_sh 0).trans (scaleAffine2 (k : ℤ) 0)) := by
    apply DyadicTriangle.ext <;> rfl
  rw [htr, hmap₁]; exact genHat_map_shear_scale i' j m₀ hj hm₀ c i k hdn

/-- Proposition `P:newclassif1` (b): every dyadic triangle $T$ is $\circ$-isomorphic to a
first-quadrant integral hat `genHat (i : ℤ) j m hj hm` with $0 \le i \le m$. -/
theorem proposition_newclassif1_b (T : DyadicTriangle) :
    ∃ (i j m : ℕ) (hj : 0 < j) (hm : 0 < m),
      i ≤ m ∧ Nonempty (T.carrier ≃∘ (genHat (i : ℤ) j m hj hm).carrier) := by
  obtain ⟨T', hT'cw, ⟨ι₁⟩⟩ := exists_isClockwise_equiv T
  obtain ⟨i, j, m, hj, hm, M, b, him, -, hmap⟩ :=
    exists_affine_first_quad_hat_of_clockwise hT'cw
  exact ⟨i, j, m, hj, hm, him, ⟨ι₁.trans (hmap ▸ T'.carrierEquivMap (dyadicAffineOfMatrix M b))⟩⟩

/-- Remark `R:b2c2`: when $T$ is clockwise, mapping $T.B$ to $(m, 0)$ instead of $T.C$ (together
with `reflX_affineEquiv`) yields an orientation-reversing affine automorphism ($\det M < 0$)
sending $(T.A, T.C, T.B)$ to $((0,0), (i, j), (m, 0))$ with $0 \le i \le m$. -/
theorem remark_b2c2 {T : DyadicTriangle} (hT : T.IsClockwise) :
    ∃ (i j m : ℕ) (hj : 0 < j) (hm : 0 < m)
      (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      i ≤ m ∧ (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0 ∧
      dyadicAffineOfMatrix M b T.A = mkVec2 0 0 ∧
      dyadicAffineOfMatrix M b T.C = mkVec2 (i : DyadicRat) (j : DyadicRat) ∧
      dyadicAffineOfMatrix M b T.B = mkVec2 (m : DyadicRat) 0 ∧
      Nonempty (T.carrier ≃∘ (genHat (i : ℤ) j m hj hm).carrier) := by
  let T_swap : DyadicTriangle :=
    { A := T.A, B := T.C, C := T.B, noncollinear := by
        have hs : det2 (embedReal 2 T.C - embedReal 2 T.A)
            (embedReal 2 T.B - embedReal 2 T.A) =
            -det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A) := by
          simp only [det2_def, Pi.sub_apply]; ring
        rw [hs]; exact neg_ne_zero.mpr T.noncollinear }
  let M_rx : GL (Fin 2) DyadicRat := mkGL2 1 0 0 (-1) (by norm_num)
  have hM_rx_det : (M_rx : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 := by
    rw [mkGL2_val, det_mkMat2]; norm_num
  have hT_refl_cw : (T_swap.map reflX_affineEquiv).IsClockwise := by
    have hswap_sa : T_swap.signedArea = -T.signedArea := by
      rw [DyadicTriangle.signedArea_def, DyadicTriangle.signedArea_def]
      change (1 / 2 : ℝ) * det2 (embedReal 2 T.C - embedReal 2 T.A)
          (embedReal 2 T.B - embedReal 2 T.A) =
        -((1 / 2 : ℝ) * det2 (embedReal 2 T.B - embedReal 2 T.A)
          (embedReal 2 T.C - embedReal 2 T.A))
      simp only [det2_def, Pi.sub_apply]; ring
    rw [DyadicTriangle.isClockwise_def, reflX_signedArea, hswap_sa, neg_neg]
    exact (DyadicTriangle.isClockwise_def T).mp hT
  obtain ⟨i, j, m, hj, hm, M₁, b₁, him, hM₁_det, hmap₁⟩ :=
    exists_affine_first_quad_hat_of_clockwise hT_refl_cw
  let M : GL (Fin 2) DyadicRat := M_rx * M₁
  have hφ : reflX_affineEquiv.trans (dyadicAffineOfMatrix M₁ b₁) = dyadicAffineOfMatrix M b₁ := by
    rw [reflX_affineEquiv_def, dyadicAffineOfMatrix_trans, Matrix.zero_vecMul, zero_add]
  have hM_det : (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0 := by
    dsimp [M]; rw [Matrix.det_mul, hM_rx_det, neg_one_mul, neg_lt_zero]; exact hM₁_det
  have hA : dyadicAffineOfMatrix M b₁ T.A = mkVec2 0 0 := by
    rw [← hφ, AffineEquiv.trans_apply]
    exact (congrArg DyadicTriangle.A hmap₁).trans (genHat_A _ _ _ _ _)
  have hC : dyadicAffineOfMatrix M b₁ T.C = mkVec2 (i : DyadicRat) (j : DyadicRat) := by
    rw [← hφ, AffineEquiv.trans_apply]
    exact (congrArg DyadicTriangle.B hmap₁).trans (genHat_B _ _ _ _ _)
  have hB : dyadicAffineOfMatrix M b₁ T.B = mkVec2 (m : DyadicRat) 0 := by
    rw [← hφ, AffineEquiv.trans_apply]
    exact (congrArg DyadicTriangle.C hmap₁).trans (genHat_C _ _ _ _ _)
  have hverts : (T.map (dyadicAffineOfMatrix M b₁)).verts = (genHat (i : ℤ) j m hj hm).verts := by
    rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
      DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
      hA, hB, hC, genHat_A, genHat_B, genHat_C]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcar : (T.map (dyadicAffineOfMatrix M b₁)).carrier =
      (genHat (i : ℤ) j m hj hm).carrier := by
    rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hverts]
  exact ⟨i, j, m, hj, hm, M, b₁, him, hM_det, hA, hC, hB, ⟨hcar ▸ T.carrierEquivMap _⟩⟩

/-! ## Shears, Vertex-Reversal, Oddness (`R:rightshats`, `Ex:i1m`, `L:infisoms`, `R:infisoms`) -/

/-- The integral shear matrix $\begin{bmatrix} 1 & 0 \\ k & 1 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{D})$ used in Lemma `L:infisoms`. -/
noncomputable def shearMat2 (k : ℤ) : GL (Fin 2) DyadicRat :=
  mkGL2 1 0 (k : DyadicRat) 1 (by norm_num)

/-- Definitional formula for `shearMat2`. -/
theorem shearMat2_def (k : ℤ) : shearMat2 k = mkGL2 1 0 (k : DyadicRat) 1 (by norm_num) := rfl

theorem shearMat2_val (k : ℤ) :
    ((shearMat2 k : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 1 0 (k : DyadicRat) 1 := by rw [shearMat2_def, mkGL2_val]

theorem shearMat2_det (k : ℤ) :
    ((shearMat2 k : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 := by
  rw [shearMat2_val, det_mkMat2]; ring

/-- Every shear matrix `shearMat2 k` has determinant $1 > 0$. -/
theorem shearMat2_det_pos (k : ℤ) :
    (0 : DyadicRat) <
      ((shearMat2 k : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
  rw [shearMat2_det]; exact zero_lt_one

/-- Lemma `L:infisoms`: applying `shearMat2 k` maps `genHat i j m hj hm` onto
`genHat (i + (j : ℤ) * k) j m hj hm`, giving a $\circ$-isomorphism for every $k \in \mathbb{Z}$. -/
theorem lemma_infisoms (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) (k : ℤ) :
    (genHat i j m hj hm).map (dyadicAffineOfMatrix (shearMat2 k) 0) =
      genHat (i + (j : ℤ) * k) j m hj hm ∧
    Nonempty ((genHat i j m hj hm).carrier ≃∘
      (genHat (i + (j : ℤ) * k) j m hj hm).carrier) := by
  let φ := dyadicAffineOfMatrix (shearMat2 k) 0
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  have hmap : (genHat i j m hj hm).map φ = genHat (i + (j : ℤ) * k) j m hj hm := by
    dsimp only [φ]
    apply DyadicTriangle.ext <;> (funext idx; fin_cases idx <;> [rw [h0f]; rw [h1f]]) <;>
      simp only [DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
        genHat_A, genHat_B, genHat_C, dyadicAffineOfMatrix_apply, add_zero, shearMat2_val,
        vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one] <;>
      [ring; ring; (push_cast; ring); ring; ring; ring]
  exact ⟨hmap, ⟨hmap ▸ (genHat i j m hj hm).carrierEquivMap φ⟩⟩

/-- Example `Ex:i1m`: every hat `genHat i 1 m` is isomorphic to `rightTriangle 1 m`, which is
in turn isomorphic to `rightTriangle 1 (oddPartNat m)`. -/
theorem ex_i1m (i : ℤ) (m : ℕ) (hm : 0 < m) :
    Nonempty ((genHat i 1 m one_pos hm).carrier ≃∘ (rightTriangle 1 m one_pos hm).carrier) ∧
    Nonempty ((rightTriangle 1 m one_pos hm).carrier ≃∘
      (rightTriangle 1 (oddPartNat m) one_pos (oddPartNat_pos hm)).carrier) ∧
    Nonempty ((genHat i 1 m one_pos hm).carrier ≃∘
      (rightTriangle 1 (oddPartNat m) one_pos (oddPartNat_pos hm)).carrier) := by
  have h1 : Nonempty ((genHat i 1 m one_pos hm).carrier ≃∘
      (rightTriangle 1 m one_pos hm).carrier) := by
    have hsh := (lemma_infisoms i 1 m one_pos hm (-i)).2
    rwa [show i + ((1 : ℕ) : ℤ) * (-i) = 0 by norm_num, ← rightTriangle_def] at hsh
  have hodd1 : oddPartNat 1 = 1 := oddPartNat_eq_self_of_odd (by decide : Odd 1)
  have hrt_eq : rightTriangle (oddPartNat 1) (oddPartNat m)
      (oddPartNat_pos one_pos) (oddPartNat_pos hm) =
      rightTriangle 1 (oddPartNat m) one_pos (oddPartNat_pos hm) := by
    apply DyadicTriangle.ext <;> simp [rightTriangle_A, rightTriangle_B, rightTriangle_C, hodd1]
  have h2 : Nonempty ((rightTriangle 1 m one_pos hm).carrier ≃∘
      (rightTriangle 1 (oddPartNat m) one_pos (oddPartNat_pos hm)).carrier) :=
    hrt_eq ▸ rightTriangle_equiv_oddPart 1 m one_pos hm
  obtain ⟨ι₁⟩ := h1; obtain ⟨ι₂⟩ := h2
  exact ⟨⟨ι₁⟩, ⟨ι₂⟩, ⟨ι₁.trans ι₂⟩⟩

/-- Remark `R:infisoms`: reflecting in the $y$-axis and translating by $(m, 0)$ maps the vertices
$((0,0), (i, j), (m, 0))$ of $T = \mathrm{genHat}(i, j, m)$ to $((m, 0), (m - i, j), (0, 0))$ of
$T' = \mathrm{genHat}(m - i, j, m)$, reversing vertex orientation and boundary type order. -/
theorem remark_infisoms (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    let T := genHat i j m hj hm
    let T' := genHat ((m : ℤ) - i) j m hj hm
    let φ := reflY_affineEquiv.trans (trans_affineEquiv (mkVec2 (m : DyadicRat) 0))
    φ T.A = T'.C ∧ φ T.B = T'.B ∧ φ T.C = T'.A ∧
    ¬ (T.map φ).IsClockwise ∧ Nonempty (T.carrier ≃∘ T'.carrier) ∧
    T'.boundaryType = ![T.boundaryType 1, T.boundaryType 0, T.boundaryType 2] ∧
    CyclicBoundaryEq (![T.boundaryType 2, T.boundaryType 1, T.boundaryType 0]) T'.boundaryType := by
  intro T T' φ
  have hA : φ T.A = T'.C := by
    dsimp [φ]; rw [genHat_A, genHat_C, reflY_affineEquiv_apply, trans_affineEquiv_apply]
    ext idx; fin_cases idx <;> simp [mkVec2_zero, mkVec2_one]
  have hB : φ T.B = T'.B := by
    dsimp [φ]; rw [genHat_B, genHat_B, reflY_affineEquiv_apply, trans_affineEquiv_apply]
    ext idx; fin_cases idx <;> simp [mkVec2_zero, mkVec2_one, sub_eq_add_neg, add_comm]
  have hC : φ T.C = T'.A := by
    dsimp [φ]; rw [genHat_C, genHat_A, reflY_affineEquiv_apply, trans_affineEquiv_apply]
    ext idx; fin_cases idx <;> simp [mkVec2_zero, mkVec2_one]
  have hnot_cw : ¬ (T.map φ).IsClockwise := by
    have hMφ : φ = dyadicAffineOfMatrix (mkGL2 (-1) 0 0 1 (by norm_num))
        (mkVec2 (m : DyadicRat) 0) := by
      dsimp [φ]; rw [reflY_affineEquiv_def, trans_affineEquiv_def, dyadicAffineOfMatrix_trans,
        Matrix.zero_vecMul, zero_add, mul_one]
    have hdet : ((mkGL2 (-1) 0 0 1 (by norm_num) : GL (Fin 2) DyadicRat) :
        Matrix (Fin 2) (Fin 2) DyadicRat).det < 0 := by rw [mkGL2_val, det_mkMat2]; norm_num
    have hro := remark_orient (mkGL2 (-1) 0 0 1 (by norm_num)) (mkVec2 (m : DyadicRat) 0)
      (by rw [← hMφ]; rfl : dyadicAffineOfMatrix _ _ T.A = (T.map φ).A)
      (by rw [← hMφ]; rfl : dyadicAffineOfMatrix _ _ T.B = (T.map φ).B)
      (by rw [← hMφ]; rfl : dyadicAffineOfMatrix _ _ T.C = (T.map φ).C)
    exact (hro.2.2 hdet).mp (genHat_isClockwise i j m hj hm)
  have hverts : (T.map φ).verts = T'.verts := by
    rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
      DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C, hA, hB, hC]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcar : (T.map φ).carrier = T'.carrier := by
    rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hverts]
  have hbt : T'.boundaryType = ![T.boundaryType 1, T.boundaryType 0, T.boundaryType 2] := by
    have hmap_bt := DyadicTriangle.boundaryType_map φ T
    funext idx; fin_cases idx
    · have h1 := congrFun hmap_bt 1
      rw [DyadicTriangle.boundaryType_one, DyadicTriangle.map_B, DyadicTriangle.map_C, hB, hC] at h1
      change T'.boundaryType 0 = T.boundaryType 1
      rw [DyadicTriangle.boundaryType_zero, segmentType_symm]; exact h1
    · have h0 := congrFun hmap_bt 0
      rw [DyadicTriangle.boundaryType_zero, DyadicTriangle.map_A, DyadicTriangle.map_B,
        hA, hB] at h0
      change T'.boundaryType 1 = T.boundaryType 0
      rw [DyadicTriangle.boundaryType_one, segmentType_symm]; exact h0
    · have h2 := congrFun hmap_bt 2
      rw [DyadicTriangle.boundaryType_two, DyadicTriangle.map_C, DyadicTriangle.map_A, hC, hA] at h2
      change T'.boundaryType 2 = T.boundaryType 2
      rw [DyadicTriangle.boundaryType_two, segmentType_symm]; exact h2
  refine ⟨hA, hB, hC, hnot_cw, ⟨hcar ▸ T.carrierEquivMap φ⟩, hbt, ?_⟩
  rw [hbt]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

private theorem swap_reflDiag_equiv {T T' : DyadicTriangle}
    (hA : reflDiag_affineEquiv T.A = T'.A)
    (hB : reflDiag_affineEquiv T.B = T'.C)
    (hC : reflDiag_affineEquiv T.C = T'.B) :
    Nonempty (T.carrier ≃∘ T'.carrier) := by
  have hverts : (T.map reflDiag_affineEquiv).verts = T'.verts := by
    rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def,
      DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C, hA, hB, hC]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcar : (T.map reflDiag_affineEquiv).carrier = T'.carrier := by
    rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, hverts]
  exact ⟨hcar ▸ T.carrierEquivMap reflDiag_affineEquiv⟩

private theorem rightTriangle_swap_equiv (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    Nonempty ((rightTriangle j m hj hm).carrier ≃∘ (rightTriangle m j hm hj).carrier) := by
  refine swap_reflDiag_equiv ?_ ?_ ?_ <;>
    simp [rightTriangle_A, rightTriangle_B, rightTriangle_C, reflDiag_affineEquiv_apply,
      mkVec2_zero, mkVec2_one]

/-- Remark `R:rightshats` (right-hat case $i = m$): `genHat (m : ℤ) j m hj hm` is isomorphic to
`rightTriangle (oddPartNat j) (oddPartNat m)`, and to a standard odd-side right triangle
`rightTriangle j' m' hj' hm'` with $j' \le m'$. -/
theorem remark_rightshats_right (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    Nonempty ((genHat (m : ℤ) j m hj hm).carrier ≃∘
      (rightTriangle (oddPartNat j) (oddPartNat m)
        (oddPartNat_pos hj) (oddPartNat_pos hm)).carrier) ∧
    ∃ (j' m' : ℕ) (hj' : 0 < j') (hm' : 0 < m'),
      Odd j' ∧ Odd m' ∧ j' ≤ m' ∧
      Nonempty ((genHat (m : ℤ) j m hj hm).carrier ≃∘
        (rightTriangle j' m' hj' hm').carrier) := by
  have h1 := (remark_infisoms (m : ℤ) j m hj hm).2.2.2.2.1
  rw [sub_self (m : ℤ), ← rightTriangle_def] at h1
  obtain ⟨ι₁⟩ := h1; obtain ⟨ι₂⟩ := rightTriangle_equiv_oddPart j m hj hm
  have hodd : Nonempty ((genHat (m : ℤ) j m hj hm).carrier ≃∘
      (rightTriangle (oddPartNat j) (oddPartNat m)
        (oddPartNat_pos hj) (oddPartNat_pos hm)).carrier) := ⟨ι₁.trans ι₂⟩
  refine ⟨hodd, ?_⟩
  let jo := oddPartNat j; let mo := oddPartNat m
  by_cases hle : jo ≤ mo
  · exact ⟨jo, mo, oddPartNat_pos hj, oddPartNat_pos hm, oddPartNat_odd hj,
      oddPartNat_odd hm, hle, hodd⟩
  · obtain ⟨ι₃⟩ := rightTriangle_swap_equiv jo mo (oddPartNat_pos hj) (oddPartNat_pos hm)
    exact ⟨mo, jo, oddPartNat_pos hm, oddPartNat_pos hj, oddPartNat_odd hm,
      oddPartNat_odd hj, (not_le.mp hle).le, ⟨(ι₁.trans ι₂).trans ι₃⟩⟩

private theorem genHat_map_scale_neg (i : ℤ) (j m r s : ℕ) (hj : 0 < j) (hm : 0 < m)
    (i' : ℤ) (j' m' : ℕ) (hj' : 0 < j') (hm' : 0 < m')
    (hi : i = (2 : ℤ) ^ r * i') (hj_eq : j = 2 ^ s * j') (hm_eq : m = 2 ^ r * m') :
    (genHat i j m hj hm).map (scaleAffine2 (-(r : ℤ)) (-(s : ℤ))) =
      genHat i' j' m' hj' hm' := by
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  apply DyadicTriangle.ext <;> (funext idx; fin_cases idx <;> [rw [h0f]; rw [h1f]]) <;>
    simp only [DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
      genHat_A, genHat_B, genHat_C, scaleAffine2_apply, mkVec2_zero, mkVec2_one, zero_mul]
  · have hi_d : (i : DyadicRat) = (i' : DyadicRat) * twoZpow (r : ℤ) := by
      rw [twoZpow_natCast]; exact_mod_cast (by rw [hi, mul_comm] : i = i' * (2 : ℤ) ^ r)
    rw [hi_d, mul_assoc, twoZpow_self_mul_neg, mul_one]
  · have hj_d : (j : DyadicRat) = (j' : DyadicRat) * twoZpow (s : ℤ) := by
      rw [twoZpow_natCast]; exact_mod_cast (by rw [hj_eq, mul_comm]; push_cast; rfl :
        (j : ℤ) = (j' : ℤ) * (2 : ℤ) ^ s)
    rw [hj_d, mul_assoc, twoZpow_self_mul_neg, mul_one]
  · have hm_d : (m : DyadicRat) = (m' : DyadicRat) * twoZpow (r : ℤ) := by
      rw [twoZpow_natCast]; exact_mod_cast (by rw [hm_eq, mul_comm]; push_cast; rfl :
        (m : ℤ) = (m' : ℤ) * (2 : ℤ) ^ r)
    rw [hm_d, mul_assoc, twoZpow_self_mul_neg, mul_one]

private theorem scale_hat_odd_gcd_fixed_j (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    ∃ (i' : ℤ) (m' r : ℕ) (hm' : 0 < m'),
      Odd (Int.gcd i' (m' : ℤ)) ∧ m' ≤ m ∧
      (0 ≤ i ∧ i ≤ (m : ℤ) → 0 ≤ i' ∧ i' ≤ (m' : ℤ)) ∧
      (genHat i j m hj hm).map (scaleAffine2 (-(r : ℤ)) 0) = genHat i' j m' hj hm' := by
  obtain ⟨r₁, hr₁⟩ := exists_two_pow_mul_oddPartNat m
  let mo := oddPartNat m
  have hmo_pos : 0 < mo := oddPartNat_pos hm
  have hmo_odd : Odd mo := oddPartNat_odd hm
  by_cases hi0 : i = 0
  · refine ⟨0, mo, r₁, hmo_pos, ?_, ?_, fun _ ↦ ⟨le_rfl, Int.natCast_nonneg mo⟩, ?_⟩
    · rw [Int.gcd_zero_left, Int.natAbs_natCast]; exact hmo_odd
    · calc mo ≤ 2 ^ r₁ * mo := Nat.le_mul_of_pos_left mo (pow_pos (by decide) r₁)
        _ = m := hr₁.symm
    · have hsc := genHat_map_scale_neg 0 j m r₁ 0 hj hm 0 j mo hj hmo_pos
        (by simp) (by simp) hr₁
      simpa [hi0] using hsc
  · obtain ⟨r₂, hr₂⟩ := exists_pm_two_pow_mul_oddPartInt i
    let r : ℕ := min r₁ r₂
    let m' : ℕ := 2 ^ (r₁ - r) * mo
    have hm'_pos : 0 < m' := mul_pos (pow_pos (by decide) (r₁ - r)) hmo_pos
    have hm_eq_nat : m = 2 ^ r * m' := by
      calc m = 2 ^ r₁ * mo := hr₁
        _ = 2 ^ (r + (r₁ - r)) * mo := by rw [Nat.add_sub_of_le (min_le_left r₁ r₂)]
        _ = 2 ^ r * m' := by rw [pow_add]; dsimp [m']; ring
    have hm'_le : m' ≤ m := by
      rw [hm_eq_nat]; exact Nat.le_mul_of_pos_left m' (pow_pos (by decide) r)
    have hpow_r2 : (2 : ℤ) ^ r₂ = (2 : ℤ) ^ r * (2 : ℤ) ^ (r₂ - r) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right r₁ r₂)]
    let io := oddPartInt i; have hio_odd : Odd io := oddPartInt_odd hi0
    let i' : ℤ := if i = (2 : ℤ) ^ r₂ * (io : ℤ) then (2 : ℤ) ^ (r₂ - r) * (io : ℤ)
      else -((2 : ℤ) ^ (r₂ - r) * (io : ℤ))
    have hi_eq : i = (2 : ℤ) ^ r * i' := by
      rcases hr₂ with hpos | hneg
      · dsimp [i']; split_ifs with hc
        · rw [hpos, hpow_r2]; ring
        · exact absurd hpos hc
      · have hne : i ≠ (2 : ℤ) ^ r₂ * (io : ℤ) := fun hpos ↦ by
          have hz : (2 : ℤ) ^ r₂ * (io : ℤ) = 0 := by linarith
          have hio0 : (io : ℤ) = 0 :=
            (mul_eq_zero.mp hz).resolve_left (pow_ne_zero r₂ (by norm_num))
          exact (oddPartInt_pos hi0).ne' (Int.natCast_eq_zero.mp hio0)
        dsimp [i']; split_ifs with hc
        · exact absurd hc hne
        · rw [hneg, hpow_r2]; ring
    have hgcd_odd : Odd (Int.gcd i' (m' : ℤ)) := by
      by_cases hle : r₁ ≤ r₂
      · have hr_eq : r = r₁ := min_eq_left hle
        have hm'_odd : Odd m' := by
          dsimp [m']; rw [hr_eq, Nat.sub_self, pow_zero, one_mul]; exact hmo_odd
        exact hm'_odd.of_dvd_nat (Int.ofNat_dvd.mp (Int.gcd_dvd_right i' (m' : ℤ)))
      · have hr_eq : r = r₂ := min_eq_right (not_le.mp hle).le
        have hi'_abs : i'.natAbs = io := by
          dsimp [i']; split_ifs <;>
            simp [hr_eq, pow_zero, one_mul, Int.natAbs_neg, Int.natAbs_natCast]
        have hdvd : Int.gcd i' (m' : ℤ) ∣ i'.natAbs :=
          Int.ofNat_dvd.mp (by simpa [Int.natAbs_dvd] using Int.gcd_dvd_left i' (m' : ℤ))
        exact hio_odd.of_dvd_nat (hi'_abs ▸ hdvd)
    refine ⟨i', m', r, hm'_pos, hgcd_odd, hm'_le, ?_, ?_⟩
    · rintro ⟨hi_nn, hi_le⟩
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ r := pow_pos (by norm_num) r
      have hm_eq_z : (m : ℤ) = (2 : ℤ) ^ r * (m' : ℤ) := by exact_mod_cast hm_eq_nat
      constructor <;> nlinarith
    · exact genHat_map_scale_neg i j m r 0 hj hm i' j m' hj hm'_pos hi_eq (by simp) hm_eq_nat

/-- Remark `R:rightshats` (general hat case): every `genHat i j m hj hm` is mapped by an
orientation-preserving scaling matrix $M_{{-r}, {-s}} \in \mathrm{GL}(2, \mathbb{D})$
($\det M > 0$, fixing $(0, 0)$) onto `genHat i' j' m' hj' hm'` with odd $j'$ and odd
$\gcd(i', m')$, preserving $0 \le i \le m$. -/
theorem remark_rightshats_hat (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    ∃ (i' : ℤ) (j' m' : ℕ) (hj' : 0 < j') (hm' : 0 < m') (M : GL (Fin 2) DyadicRat),
      0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧ Odd j' ∧
      Odd (Int.gcd i' (m' : ℤ)) ∧ m' ≤ m ∧
      (0 ≤ i ∧ i ≤ (m : ℤ) → 0 ≤ i' ∧ i' ≤ (m' : ℤ)) ∧
      (genHat i j m hj hm).map (dyadicAffineOfMatrix M 0) = genHat i' j' m' hj' hm' ∧
      Nonempty ((genHat i j m hj hm).carrier ≃∘ (genHat i' j' m' hj' hm').carrier) := by
  obtain ⟨i', m', r, hm', hgcd_odd, hm'_le, hrange, hmap_r⟩ :=
    scale_hat_odd_gcd_fixed_j i j m hj hm
  obtain ⟨s, hs⟩ := exists_two_pow_mul_oddPartNat j
  let j' := oddPartNat j; have hj' : 0 < j' := oddPartNat_pos hj
  let M : GL (Fin 2) DyadicRat := scaleMat2 (-(r : ℤ)) (-(s : ℤ))
  have hcomp : dyadicAffineOfMatrix M 0 =
      (scaleAffine2 (-(r : ℤ)) 0).trans (scaleAffine2 0 (-(s : ℤ))) := by
    rw [scaleAffine2_def, scaleAffine2_def, dyadicAffineOfMatrix_trans, Matrix.zero_vecMul,
      add_zero]
    congr 1; apply glToLinearEquiv_injective; ext v idx
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [glToLinearEquiv_mul, LinearEquiv.trans_apply, glToLinearEquiv_apply,
      glToLinearEquiv_apply, glToLinearEquiv_apply, vecMul_scaleMat2, vecMul_scaleMat2,
      vecMul_scaleMat2]
    fin_cases idx <;> [rw [h0f]; rw [h1f]] <;>
      simp [mkVec2_zero, mkVec2_one, twoZpow_zero, mul_one]
  have hmap_s : (genHat i' j m' hj hm').map (scaleAffine2 0 (-(s : ℤ))) =
      genHat i' j' m' hj' hm' :=
    genHat_map_scale_neg i' j m' 0 s hj hm' i' j' m' hj' hm' (by simp) hs (by simp)
  have hmap : (genHat i j m hj hm).map (dyadicAffineOfMatrix M 0) =
      genHat i' j' m' hj' hm' := by
    rw [hcomp]
    have htr : (genHat i j m hj hm).map
        ((scaleAffine2 (-(r : ℤ)) 0).trans (scaleAffine2 0 (-(s : ℤ)))) =
        ((genHat i j m hj hm).map (scaleAffine2 (-(r : ℤ)) 0)).map
          (scaleAffine2 0 (-(s : ℤ))) := by apply DyadicTriangle.ext <;> rfl
    rw [htr, hmap_r, hmap_s]
  exact ⟨i', j', m', hj', hm', M, scaleMat2_det_pos _ _, oddPartNat_odd hj, hgcd_odd,
    hm'_le, hrange, hmap, ⟨hmap ▸ (genHat i j m hj hm).carrierEquivMap _⟩⟩

/-! ## Odd-Coordinate Reduction (`P:oddcoords`, `R:oddcoords`) -/

/-- The dyadic matrix $N = \begin{bmatrix} 1/2 & 0 \\ 1/2 & 1 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{D})$ with $\det N = 1/2 > 0$ used in Proposition `P:oddcoords`. -/
noncomputable def nMat2 : GL (Fin 2) DyadicRat :=
  mkGL2 (twoZpow (-1)) 0 (twoZpow (-1)) 1
    (by rw [mul_one, zero_mul, sub_zero]; exact isUnit_twoZpow (-1))

/-- Definitional formula for `nMat2`. -/
theorem nMat2_def :
    nMat2 = mkGL2 (twoZpow (-1)) 0 (twoZpow (-1)) 1
      (by rw [mul_one, zero_mul, sub_zero]; exact isUnit_twoZpow (-1)) := rfl

theorem nMat2_val :
    ((nMat2 : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) =
      mkMat2 (twoZpow (-1)) 0 (twoZpow (-1)) 1 := by rw [nMat2_def, mkGL2_val]

theorem nMat2_det :
    ((nMat2 : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det = twoZpow (-1) := by
  rw [nMat2_val, det_mkMat2]; ring

/-- The matrix `nMat2` has strictly positive determinant $1/2 > 0$. -/
theorem nMat2_det_pos :
    (0 : DyadicRat) <
      ((nMat2 : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
  rw [nMat2_det]; exact twoZpow_pos (-1)

private theorem genHat_map_nMat2 (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
    (i₁ : ℤ) (m₀ : ℕ) (hm₀ : 0 < m₀) (hi_eq : i + (j : ℤ) = 2 * i₁) (hm_eq : m = 2 * m₀) :
    (genHat i j m hj hm).map (dyadicAffineOfMatrix nMat2 0) = genHat i₁ j m₀ hj hm₀ := by
  have h21 : (2 : DyadicRat) = twoZpow (1 : ℤ) := by
    change (2 : DyadicRat) = twoZpow ((1 : ℕ) : ℤ); rw [twoZpow_natCast]; norm_num
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  apply DyadicTriangle.ext <;> (funext idx; fin_cases idx <;> [rw [h0f]; rw [h1f]]) <;>
    simp only [DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C,
      genHat_A, genHat_B, genHat_C, dyadicAffineOfMatrix_apply, add_zero, nMat2_val,
      vecMul_mkMat2_eq, mkVec2_zero, mkVec2_one] <;>
    [ring; ring;
      (calc (i : DyadicRat) * twoZpow (-1) + (j : DyadicRat) * twoZpow (-1)
          = ((2 * i₁ : ℤ) : DyadicRat) * twoZpow (-1) := by rw [← hi_eq]; push_cast; ring
        _ = (i₁ : DyadicRat) * (twoZpow (1 : ℤ) * twoZpow (-1)) := by
            push_cast; rw [← h21]; ring
        _ = (i₁ : DyadicRat) := by rw [twoZpow_self_mul_neg, mul_one]);
      ring;
      (calc (m : DyadicRat) * twoZpow (-1) + 0 * twoZpow (-1)
          = ((2 * m₀ : ℕ) : DyadicRat) * twoZpow (-1) := by rw [hm_eq, zero_mul, add_zero]
        _ = (m₀ : DyadicRat) * (twoZpow (1 : ℤ) * twoZpow (-1)) := by
            push_cast; rw [← h21]; ring
        _ = (m₀ : DyadicRat) := by rw [twoZpow_self_mul_neg, mul_one]);
      ring]

private theorem odd_nat_cast_z {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, rfl⟩ := hn; exact ⟨(k : ℤ), by push_cast; ring⟩

/-- Proposition `P:oddcoords`: every hat `genHat i j m hj hm` with odd $j$ and odd
$\gcd(i, m)$ is mapped by a $\mathrm{GL}(2, \mathbb{D})$ transformation with $\det M > 0$
(fixing $(0, 0)$) onto a representative hat `genHat i' j m' hj hm'` with all three parameters
$i', j, m'$ odd. -/
theorem proposition_oddcoords (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hgcd_odd : Odd (Int.gcd i (m : ℤ))) :
    ∃ (i' : ℤ) (m' : ℕ) (hm' : 0 < m') (M : GL (Fin 2) DyadicRat),
      Odd i' ∧ Odd m' ∧ 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
      (genHat i j m hj hm).map (dyadicAffineOfMatrix M 0) = genHat i' j m' hj hm' ∧
      Nonempty ((genHat i j m hj hm).carrier ≃∘ (genHat i' j m' hj hm').carrier) := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    by_cases hm_odd : Odd m
    · by_cases hi_odd : Odd i
      · refine ⟨i, m, hm, 1, hi_odd, hm_odd, ?_, ?_, ?_⟩
        · rw [Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]; exact zero_lt_one
        · apply DyadicTriangle.ext <;>
            simp [DyadicTriangle.map_A, DyadicTriangle.map_B, DyadicTriangle.map_C]
        · exact ⟨DyadicMidEquiv.equivOfAffineEquiv (AffineEquiv.refl DyadicRat DyadicPlane)
            (Set.image_id _)⟩
      · have hi'_odd : Odd (i + (j : ℤ) * 1) := by
          rw [mul_one]; exact (Int.not_odd_iff_even.mp hi_odd).add_odd (odd_nat_cast_z hj_odd)
        obtain ⟨hmap, heqv⟩ := lemma_infisoms i j m hj hm 1
        exact ⟨i + (j : ℤ) * 1, m, hm, shearMat2 1, hi'_odd, hm_odd,
          shearMat2_det_pos 1, hmap, heqv⟩
    · have hm_even : Even m := Nat.not_odd_iff_even.mp hm_odd
      have hi_odd : Odd i := by
        by_contra hnot
        have hi_dvd : (2 : ℤ) ∣ i := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hnot)
        have hm_zdvd : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast even_iff_two_dvd.mp hm_even
        exact (Nat.not_even_iff_odd.mpr hgcd_odd)
          (even_iff_two_dvd.mpr (Int.dvd_gcd hi_dvd hm_zdvd))
      obtain ⟨i₁, hi₁_raw⟩ := hi_odd.add_odd (odd_nat_cast_z hj_odd)
      obtain ⟨m₀, hm₀_raw⟩ := hm_even
      have hmap₁ := genHat_map_nMat2 i j m hj hm i₁ m₀ (by omega) (by linarith) (by omega)
      obtain ⟨i₂, m₂, r, hm₂_pos, hgcd₂_odd, hm₂_le, -, hmap₂⟩ :=
        scale_hat_odd_gcd_fixed_j i₁ j m₀ hj (by omega)
      obtain ⟨i', m', hm', M₂, hi'_odd, hm'_odd, hM₂_det, hmap₃, -⟩ :=
        ih m₂ (lt_of_le_of_lt hm₂_le (by omega)) i₂ hm₂_pos hgcd₂_odd
      let M : GL (Fin 2) DyadicRat := nMat2 * (scaleMat2 (-(r : ℤ)) 0 * M₂)
      have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
        dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul]
        exact mul_pos nMat2_det_pos (mul_pos (scaleMat2_det_pos (-(r : ℤ)) 0) hM₂_det)
      have hcomp : dyadicAffineOfMatrix M 0 =
          (dyadicAffineOfMatrix nMat2 0).trans
            ((scaleAffine2 (-(r : ℤ)) 0).trans (dyadicAffineOfMatrix M₂ 0)) := by
        rw [scaleAffine2_def, dyadicAffineOfMatrix_trans, dyadicAffineOfMatrix_trans,
          Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero, add_zero]
      have hmap : (genHat i j m hj hm).map (dyadicAffineOfMatrix M 0) = genHat i' j m' hj hm' := by
        rw [hcomp]
        have htr : (genHat i j m hj hm).map
            ((dyadicAffineOfMatrix nMat2 0).trans
              ((scaleAffine2 (-(r : ℤ)) 0).trans (dyadicAffineOfMatrix M₂ 0))) =
            (((genHat i j m hj hm).map (dyadicAffineOfMatrix nMat2 0)).map
              (scaleAffine2 (-(r : ℤ)) 0)).map (dyadicAffineOfMatrix M₂ 0) := by
          apply DyadicTriangle.ext <;> rfl
        rw [htr, hmap₁, hmap₂, hmap₃]
      exact ⟨i', m', hm', M, hi'_odd, hm'_odd, hM_det, hmap,
        ⟨hmap ▸ (genHat i j m hj hm).carrierEquivMap _⟩⟩

/-- Remark `R:oddcoords`: (1) odd $(i, j, m)$ implies odd $j$ and odd $\gcd(i, m)$; (2) for odd
$k, i, j$, $i - kj$ is even and `genHat (i - k * j) j m` is $\circ$-isomorphic to `genHat i j m`;
(3) every representative hat `genHat i j m` with odd $i, j, m$ is $\circ$-isomorphic to a
first-quadrant hat `genHat (n : ℤ) j (2^k * m)` with $n \le 2^k m$ and odd gcd. -/
theorem remark_oddcoords (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
    (hi_odd : Odd i) (hj_odd : Odd j) (hm_odd : Odd m) :
    (Odd j ∧ Odd (Int.gcd i (m : ℤ))) ∧
    (∀ k : ℤ, Odd k → Even (i - k * (j : ℤ)) ∧
      Nonempty ((genHat (i - k * (j : ℤ)) j m hj hm).carrier ≃∘
        (genHat i j m hj hm).carrier)) ∧
    (∃ (n k : ℕ), n ≤ 2 ^ k * m ∧ Odd (Nat.gcd n (2 ^ k * m)) ∧
      Nonempty ((genHat i j m hj hm).carrier ≃∘
        (genHat (n : ℤ) j (2 ^ k * m) hj (mul_pos (pow_pos (by decide) k) hm)).carrier)) := by
  refine ⟨⟨hj_odd, hm_odd.of_dvd_nat (Int.ofNat_dvd.mp (Int.gcd_dvd_right i (m : ℤ)))⟩, ?_, ?_⟩
  · intro k hk
    have hev : Even (i - k * (j : ℤ)) := by
      obtain ⟨a, rfl⟩ := hi_odd; obtain ⟨b, hb⟩ := hk.mul (odd_nat_cast_z hj_odd)
      rw [hb]; exact ⟨a - b, by ring⟩
    have hsh := (lemma_infisoms i j m hj hm (-k)).2
    rw [show i + (j : ℤ) * (-k) = i - k * (j : ℤ) by ring] at hsh
    obtain ⟨ι⟩ := hsh; exact ⟨hev, ⟨ι.symm⟩⟩
  · obtain ⟨c, n, k, hn_le, hdn, hk0_or_odd⟩ := exists_dyadic_shear_reduced i j m hj hm
    have hgcd_odd : Odd (Nat.gcd n (2 ^ k * m)) := by
      rcases hk0_or_odd with rfl | hn_odd
      · rw [pow_zero, one_mul]; exact hm_odd.of_dvd_nat (Nat.gcd_dvd_right n m)
      · exact hn_odd.of_dvd_nat (Nat.gcd_dvd_left n (2 ^ k * m))
    let ψ := (dyadicAffineOfMatrix (mkGL2 1 0 c 1 (by norm_num)) 0).trans (scaleAffine2 (k : ℤ) 0)
    have hmap := genHat_map_shear_scale i j m hj hm c n k hdn
    have hhat_eq : genHat (n : ℤ) j (m * 2 ^ k) hj (mul_pos hm (pow_pos (by decide) k)) =
        genHat (n : ℤ) j (2 ^ k * m) hj (mul_pos (pow_pos (by decide) k) hm) := by
      apply DyadicTriangle.ext <;> simp [genHat_A, genHat_B, genHat_C, mul_comm]
    rw [hhat_eq] at hmap
    exact ⟨n, k, by rwa [mul_comm], hgcd_odd, ⟨hmap ▸ (genHat i j m hj hm).carrierEquivMap ψ⟩⟩

/-! ## Hats Taxonomy and Representative Hats (`T:reprhats`, `R:6reprhats`, `R:rightrepr`) -/

/-- A generalized hat `genHat i j m hj hm` is a right hat when $i = 0$ or $i = m$. -/
def IsRightHat (i : ℤ) (m : ℕ) : Prop := i = 0 ∨ i = (m : ℤ)

/-- Definitional characterization of `IsRightHat`. -/
theorem isRightHat_def (i : ℤ) (m : ℕ) : IsRightHat i m ↔ i = 0 ∨ i = (m : ℤ) := Iff.rfl

/-- A generalized hat `genHat i j m hj hm` is a proper hat when $0 < i < m$. -/
def IsProperHat (i : ℤ) (m : ℕ) : Prop := 0 < i ∧ i < (m : ℤ)

/-- Definitional characterization of `IsProperHat`. -/
theorem isProperHat_def (i : ℤ) (m : ℕ) : IsProperHat i m ↔ 0 < i ∧ i < (m : ℤ) := Iff.rfl

/-- A generalized hat `genHat i j m hj hm` is a crooked hat when $i < 0$ or $m < i$. -/
def IsCrookedHat (i : ℤ) (m : ℕ) : Prop := i < 0 ∨ (m : ℤ) < i

/-- Definitional characterization of `IsCrookedHat`. -/
theorem isCrookedHat_def (i : ℤ) (m : ℕ) : IsCrookedHat i m ↔ i < 0 ∨ (m : ℤ) < i := Iff.rfl

/-- Trichotomy for generalized hats: every $i$ gives a right, proper, or crooked hat. -/
theorem hat_trichotomy (i : ℤ) (m : ℕ) : IsRightHat i m ∨ IsProperHat i m ∨ IsCrookedHat i m := by
  rw [isRightHat_def, isProperHat_def, isCrookedHat_def]; omega

/-- Representative-hat parameter condition: $i, j, m$ are odd with $j > 0$ and $m > 0$. -/
def IsRepHatParams (i : ℤ) (j m : ℕ) : Prop := Odd i ∧ 0 < j ∧ Odd j ∧ 0 < m ∧ Odd m

/-- Definitional characterization of `IsRepHatParams`. -/
theorem isRepHatParams_def (i : ℤ) (j m : ℕ) :
    IsRepHatParams i j m ↔ Odd i ∧ 0 < j ∧ Odd j ∧ 0 < m ∧ Odd m := Iff.rfl

/-- Representative right dyadic triangle $T_{j,m} = T_{0,j,m,0}$. -/
def repRightTriangle (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : DyadicTriangle :=
  rightTriangle j m hj hm

/-- Definitional formula for `repRightTriangle`. -/
theorem repRightTriangle_def (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    repRightTriangle j m hj hm = rightTriangle j m hj hm := rfl

/-- Pointed orientation-preserving form of Theorem `T:reprhats`: every clockwise dyadic triangle
$T$ is mapped by an affine automorphism $x \mapsto x M + b$ with $\det M > 0$ (and $T.A \mapsto
(0, 0)$) onto a representative hat `genHat i j m hj hm` with odd $i, j, m$. -/
theorem theorem_reprhats_pointed_clockwise {T : DyadicTriangle} (hT : T.IsClockwise) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
      (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      IsRepHatParams i j m ∧ 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
      T.map (dyadicAffineOfMatrix M b) = genHat i j m hj hm ∧
      dyadicAffineOfMatrix M b T.A = mkVec2 0 0 ∧
      Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier) := by
  obtain ⟨i₁, j₁, m₁, hj₁, hm₁, M₁, b₁, hM₁_det, hmap₁⟩ := exists_affine_upper_hat_of_clockwise hT
  obtain ⟨i₂, j, m₂, hj, hm₂, M₂, hM₂_det, hj_odd, hgcd_odd, -, -, hmap₂, -⟩ :=
    remark_rightshats_hat i₁ j₁ m₁ hj₁ hm₁
  obtain ⟨i, m, hm, M₃, hi_odd, hm_odd, hM₃_det, hmap₃, -⟩ :=
    proposition_oddcoords i₂ j m₂ hj hm₂ hj_odd hgcd_odd
  let M : GL (Fin 2) DyadicRat := M₁ * (M₂ * M₃)
  let b : DyadicPlane :=
    Matrix.vecMul b₁ ((M₂ * M₃ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)
  have hM_det : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
    dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul]; exact mul_pos hM₁_det (mul_pos hM₂_det hM₃_det)
  have hφ : dyadicAffineOfMatrix M b =
      (dyadicAffineOfMatrix M₁ b₁).trans
        ((dyadicAffineOfMatrix M₂ 0).trans (dyadicAffineOfMatrix M₃ 0)) := by
    rw [dyadicAffineOfMatrix_trans, dyadicAffineOfMatrix_trans, Matrix.zero_vecMul,
      add_zero, add_zero]
  have hmap : T.map (dyadicAffineOfMatrix M b) = genHat i j m hj hm := by
    rw [hφ]
    have htr : T.map ((dyadicAffineOfMatrix M₁ b₁).trans
        ((dyadicAffineOfMatrix M₂ 0).trans (dyadicAffineOfMatrix M₃ 0))) =
        ((T.map (dyadicAffineOfMatrix M₁ b₁)).map
          (dyadicAffineOfMatrix M₂ 0)).map (dyadicAffineOfMatrix M₃ 0) := by
      apply DyadicTriangle.ext <;> rfl
    rw [htr, hmap₁, hmap₂, hmap₃]
  exact ⟨i, j, m, hj, hm, M, b, ⟨hi_odd, hj, hj_odd, hm, hm_odd⟩, hM_det, hmap,
    (congrArg DyadicTriangle.A hmap).trans (genHat_A i j m hj hm), ⟨hmap ▸ T.carrierEquivMap _⟩⟩

/-- Theorem `T:reprhats`: every dyadic triangle in $\mathbb{D}^2$ is $\circ$-isomorphic to a
representative hat `genHat i j m hj hm` with odd $i, j, m$. -/
theorem theorem_reprhats (T : DyadicTriangle) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
      IsRepHatParams i j m ∧ Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier) := by
  obtain ⟨T', hT'cw, ⟨ι₁⟩⟩ := exists_isClockwise_equiv T
  obtain ⟨i, j, m, hj, hm, -, -, hrep, -, -, -, ⟨ι₂⟩⟩ := theorem_reprhats_pointed_clockwise hT'cw
  exact ⟨i, j, m, hj, hm, hrep, ⟨ι₁.trans ι₂⟩⟩

private theorem perm_det2_cyc {u v w : Fin 2 → ℝ} :
    det2 (w - v) (u - v) = det2 (v - u) (w - u) ∧ det2 (u - w) (v - w) = det2 (v - u) (w - u) ∧
    det2 (w - u) (v - u) = -det2 (v - u) (w - u) ∧ det2 (u - v) (w - v) = -det2 (v - u) (w - u) ∧
    det2 (v - w) (u - w) = -det2 (v - u) (w - u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [det2_def, Pi.sub_apply]; ring)

private theorem repHat_for_perm (T : DyadicTriangle) (V₀ V₁ V₂ : DyadicPlane) (rev : Bool)
    (hsa : det2 (embedReal 2 V₁ - embedReal 2 V₀) (embedReal 2 V₂ - embedReal 2 V₀) =
      if rev then -det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A)
      else det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A))
    (hv : ({V₀, V₁, V₂} : Finset DyadicPlane) = T.verts) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      IsRepHatParams i j m ∧
      (T.IsClockwise → if rev then (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0
        else 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det) ∧
      (¬ T.IsClockwise → if rev then 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det
        else (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0) ∧
      dyadicAffineOfMatrix M b V₀ = mkVec2 0 0 ∧
      dyadicAffineOfMatrix M b V₁ = mkVec2 (i : DyadicRat) (j : DyadicRat) ∧
      dyadicAffineOfMatrix M b V₂ = mkVec2 (m : DyadicRat) 0 ∧
      Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier) := by
  let Tp : DyadicTriangle :=
    { A := V₀, B := V₁, C := V₂, noncollinear := by
        rw [hsa]; cases rev <;> [exact T.noncollinear; exact neg_ne_zero.mpr T.noncollinear] }
  have hcar : Tp.carrier = T.carrier := by
    rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, DyadicTriangle.verts_def, hv]
  have hcw : Tp.IsClockwise ↔ (if rev then ¬ T.IsClockwise else T.IsClockwise) := by
    rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def,
      DyadicTriangle.signedArea_def, DyadicTriangle.signedArea_def]
    change (1 / 2 : ℝ) * det2 (embedReal 2 V₁ - embedReal 2 V₀)
        (embedReal 2 V₂ - embedReal 2 V₀) < 0 ↔ _
    rw [hsa]; cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      have hnz : (1 / 2 : ℝ) * det2 (embedReal 2 T.B - embedReal 2 T.A)
          (embedReal 2 T.C - embedReal 2 T.A) ≠ 0 := mul_ne_zero (by norm_num) T.noncollinear
      refine ⟨fun h h' ↦ by linarith, fun h ↦ ?_⟩
      rcases lt_trichotomy ((1 / 2 : ℝ) * det2 (embedReal 2 T.B - embedReal 2 T.A)
          (embedReal 2 T.C - embedReal 2 T.A)) 0 with hlt | heq | hgt
      · exact absurd hlt h
      · exact absurd heq hnz
      · linarith
  by_cases hcwT : Tp.IsClockwise
  · obtain ⟨i, j, m, hj, hm, M, b, hrep, hdet, hmap, hA, heqv⟩ :=
      theorem_reprhats_pointed_clockwise hcwT
    have hB := (congrArg DyadicTriangle.B hmap).trans (genHat_B i j m hj hm)
    have hC := (congrArg DyadicTriangle.C hmap).trans (genHat_C i j m hj hm)
    cases rev <;> [exact ⟨i, j, m, hj, hm, M, b, hrep, fun _ ↦ hdet,
        fun h ↦ absurd (hcw.mp hcwT) h, hA, hB, hC, hcar ▸ heqv⟩;
      exact ⟨i, j, m, hj, hm, M, b, hrep, fun h ↦ absurd h (hcw.mp hcwT),
        fun _ ↦ hdet, hA, hB, hC, hcar ▸ heqv⟩]
  · let M_rx : GL (Fin 2) DyadicRat := mkGL2 1 0 0 (-1) (by norm_num)
    have hM_rx_det : (M_rx : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 := by
      rw [mkGL2_val, det_mkMat2]; norm_num
    obtain ⟨i, j, m, hj, hm, M₁, b, hrep, hM₁_det, hmap₁, -, ⟨ι₂⟩⟩ :=
      theorem_reprhats_pointed_clockwise (isClockwise_reflX hcwT)
    let M : GL (Fin 2) DyadicRat := M_rx * M₁
    have hφ : reflX_affineEquiv.trans (dyadicAffineOfMatrix M₁ b) = dyadicAffineOfMatrix M b := by
      rw [reflX_affineEquiv_def, dyadicAffineOfMatrix_trans, Matrix.zero_vecMul, zero_add]
    have hdet : (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0 := by
      dsimp [M]; rw [Matrix.det_mul, hM_rx_det, neg_one_mul, neg_lt_zero]; exact hM₁_det
    have hA : dyadicAffineOfMatrix M b V₀ = mkVec2 0 0 := by
      rw [← hφ, AffineEquiv.trans_apply]
      exact (congrArg DyadicTriangle.A hmap₁).trans (genHat_A _ _ _ _ _)
    have hB : dyadicAffineOfMatrix M b V₁ = mkVec2 (i : DyadicRat) (j : DyadicRat) := by
      rw [← hφ, AffineEquiv.trans_apply]
      exact (congrArg DyadicTriangle.B hmap₁).trans (genHat_B _ _ _ _ _)
    have hC : dyadicAffineOfMatrix M b V₂ = mkVec2 (m : DyadicRat) 0 := by
      rw [← hφ, AffineEquiv.trans_apply]
      exact (congrArg DyadicTriangle.C hmap₁).trans (genHat_C _ _ _ _ _)
    have heqv : Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier) :=
      hcar ▸ ⟨(Tp.carrierEquivMap reflX_affineEquiv).trans ι₂⟩
    cases rev <;> [exact ⟨i, j, m, hj, hm, M, b, hrep, fun h ↦ absurd (hcw.mpr h) hcwT,
        fun _ ↦ hdet, hA, hB, hC, heqv⟩;
      exact ⟨i, j, m, hj, hm, M, b, hrep, fun _ ↦ hdet,
        fun h ↦ absurd (hcw.mpr h) hcwT, hA, hB, hC, heqv⟩]

/-- Remark `R:6reprhats`: every dyadic triangle $T = ABC$ is isomorphic to six representative
hats corresponding to the six vertex permutations: three cyclic permutations `(A,B,C)`,
`(B,C,A)`, `(C,A,B)` preserving orientation (with $\det M > 0$ when $T$ is clockwise and
$\det M < 0$ otherwise) and three reversed permutations `(A,C,B)`, `(B,A,C)`, `(C,B,A)` reversing
orientation (with $\det M < 0$ when $T$ is clockwise and $\det M > 0$ otherwise). -/
theorem remark_6reprhats (T : DyadicTriangle) :
    (∀ (V₀ V₁ V₂ : DyadicPlane),
      ((V₀ = T.A ∧ V₁ = T.B ∧ V₂ = T.C) ∨ (V₀ = T.B ∧ V₁ = T.C ∧ V₂ = T.A) ∨
       (V₀ = T.C ∧ V₁ = T.A ∧ V₂ = T.B)) →
      ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
        (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
        IsRepHatParams i j m ∧
        (T.IsClockwise → 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det) ∧
        (¬ T.IsClockwise → (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0) ∧
        dyadicAffineOfMatrix M b V₀ = mkVec2 0 0 ∧
        dyadicAffineOfMatrix M b V₁ = mkVec2 (i : DyadicRat) (j : DyadicRat) ∧
        dyadicAffineOfMatrix M b V₂ = mkVec2 (m : DyadicRat) 0 ∧
        Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier)) ∧
    (∀ (V₀ V₁ V₂ : DyadicPlane),
      ((V₀ = T.A ∧ V₁ = T.C ∧ V₂ = T.B) ∨ (V₀ = T.B ∧ V₁ = T.A ∧ V₂ = T.C) ∨
       (V₀ = T.C ∧ V₁ = T.B ∧ V₂ = T.A)) →
      ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
        (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
        IsRepHatParams i j m ∧
        (T.IsClockwise → (M : Matrix (Fin 2) (Fin 2) DyadicRat).det < 0) ∧
        (¬ T.IsClockwise → 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det) ∧
        dyadicAffineOfMatrix M b V₀ = mkVec2 0 0 ∧
        dyadicAffineOfMatrix M b V₁ = mkVec2 (i : DyadicRat) (j : DyadicRat) ∧
        dyadicAffineOfMatrix M b V₂ = mkVec2 (m : DyadicRat) 0 ∧
        Nonempty (T.carrier ≃∘ (genHat i j m hj hm).carrier)) := by
  have hperm := perm_det2_cyc (u := embedReal 2 T.A) (v := embedReal 2 T.B) (w := embedReal 2 T.C)
  have hv_perm : ∀ {x y z : DyadicPlane},
      (∀ p, p = x ∨ p = y ∨ p = z ↔ p = T.A ∨ p = T.B ∨ p = T.C) →
      ({x, y, z} : Finset DyadicPlane) = T.verts := fun h ↦ by
    rw [DyadicTriangle.verts_def]; ext p
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h p
  exact ⟨fun V₀ V₁ V₂ hc ↦ by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact repHat_for_perm T _ _ _ false rfl rfl
    · exact repHat_for_perm T _ _ _ false hperm.1 (hv_perm fun _ ↦ by tauto)
    · exact repHat_for_perm T _ _ _ false hperm.2.1 (hv_perm fun _ ↦ by tauto),
   fun V₀ V₁ V₂ hc ↦ by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact repHat_for_perm T _ _ _ true hperm.2.2.1 (hv_perm fun _ ↦ by tauto)
    · exact repHat_for_perm T _ _ _ true hperm.2.2.2.1 (hv_perm fun _ ↦ by tauto)
    · exact repHat_for_perm T _ _ _ true hperm.2.2.2.2 (hv_perm fun _ ↦ by tauto)⟩

/-- Isomorphism between $T_{i,j,m,0}$ and $T_{0,m,j,i}$ via reflection in $y = x$. -/
theorem T_ijmn_swap_equiv (i j m : ℕ) (him : i < m) (hj : 0 < j) :
    Nonempty ((T_ijmn i j m 0 him hj).carrier ≃∘ (T_ijmn 0 m j i hj him).carrier) := by
  refine swap_reflDiag_equiv ?_ ?_ ?_ <;>
    simp [T_ijmn_A, T_ijmn_B, T_ijmn_C, reflDiag_affineEquiv_apply, mkVec2_zero, mkVec2_one]

/-- Remark `R:rightrepr`: explicit isomorphisms $T_{i,j,m,0} \simeq_\circ T_{0,m,j,i}$,
$T_{0,j,m,0} \simeq_\circ T_{0,m,j,0}$, $T_{m,j,m} \simeq_\circ T_{0,j,m,0}$,
$T_{j,j,m} \simeq_\circ T_{0,j,m,0}$, and canonical representative right triangles $T_{j,m}$
with odd $j \le m$. -/
theorem remark_rightrepr :
    (∀ (i j m : ℕ) (him : i < m) (hj : 0 < j),
      Nonempty ((T_ijmn i j m 0 him hj).carrier ≃∘ (T_ijmn 0 m j i hj him).carrier)) ∧
    (∀ (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
      Nonempty ((rightTriangle j m hj hm).carrier ≃∘ (rightTriangle m j hm hj).carrier)) ∧
    (∀ (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
      Nonempty ((genHat (m : ℤ) j m hj hm).carrier ≃∘ (rightTriangle j m hj hm).carrier)) ∧
    (∀ (j m : ℕ) (hj : 0 < j) (hm : 0 < m),
      Nonempty ((genHat (j : ℤ) j m hj hm).carrier ≃∘ (rightTriangle j m hj hm).carrier)) ∧
    (∀ T : DyadicTriangle, IsRightTriangle T →
      ∃ (j m : ℕ) (hj : 0 < j) (hm : 0 < m), Odd j ∧ Odd m ∧ j ≤ m ∧
        Nonempty (T.carrier ≃∘ (repRightTriangle j m hj hm).carrier)) := by
  refine ⟨T_ijmn_swap_equiv, rightTriangle_swap_equiv, fun j m hj hm ↦ ?_, ex_jjm, fun T hT ↦ ?_⟩
  · have h1 := (remark_infisoms (m : ℤ) j m hj hm).2.2.2.2.1
    rwa [sub_self (m : ℤ), ← rightTriangle_def] at h1
  · rw [isRightTriangle_def] at hT; obtain ⟨j, m, hj, hm, hj_odd, hm_odd, ⟨ι⟩⟩ := hT
    by_cases hle : j ≤ m
    · exact ⟨j, m, hj, hm, hj_odd, hm_odd, hle, ⟨ι⟩⟩
    · obtain ⟨ι'⟩ := rightTriangle_swap_equiv j m hj hm
      exact ⟨m, j, hm, hj, hm_odd, hj_odd, (not_le.mp hle).le, ⟨ι.trans ι'⟩⟩

end Papers.arxiv_2510_05467
