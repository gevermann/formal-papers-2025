module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16638.KoLiuModel

/-!
# Ko–Liu Characterization of Commuting Maps on Strictly Upper Triangular Matrices

Complete formalization in Lean with standard axioms of the Ko–Liu necessity proof for additive
commuting maps on the non-unital ring `Matrix.strictlyUpperSubring n R` of $n \times n$ strictly
upper triangular matrices over an arbitrary unital ring $R$ ($n \ge 3$), together with the full
if-and-only-if characterization and its degenerate $n \le 2$ companion.

## Main declarations

- **Ko–Liu theorem over arbitrary unital rings ($n \ge 3$)**:
  `exists_koLiu_decomposition_of_isAdditiveCommutingMap`,
  `isAdditiveCommutingMap_strictUpper_iff_hasKoLiuForm`
- **Degenerate $n \le 2$ companion**: `strictUpperSubring_mul_eq_zero_of_le_two`,
  `center_strictUpperSubring_eq_top_of_le_two`, `isAdditiveCommutingMap_strictUpper_of_le_two`

## Source correspondence

- `heisenberg3.tex`:
  - Section 1, Theorem 1.1 (`\label{koliu}`, lines 74–80) —
    `exists_koLiu_decomposition_of_isAdditiveCommutingMap`,
    `isAdditiveCommutingMap_strictUpper_iff_hasKoLiuForm`

## Formalization notes

- The Ko–Liu model definitions (`koLiuOmegaSubring`, `koLiuNu`, `strictUpperCentralMul`,
  `HasKoLiuForm`), Heisenberg specialization, and literal printed-subscript counterexample live in
  `Papers.arxiv_2511_16638.KoLiuModel`; this module supplies the necessity proofs for $n = 3$ and
  $n \ge 4$ together with the degenerate $n \le 2$ companion.
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

section KoLiuNecessityAndMainTheorem

private theorem commute_unit_apply {n : ℕ} {R : Type*} [Ring R]
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {p q : Fin n} (hpq : p < q) (r : R) (a b : Fin n) :
    (if b = q then (f (Matrix.strictlyUpperUnit hpq r)).1 a p * r else 0) =
      if a = p then r * (f (Matrix.strictlyUpperUnit hpq r)).1 q b else 0 := by
  have h := congrFun (congrFun (congrArg Subtype.val
    (AddMonoidHom.isCommutingMap_iff_mul_eq.mp hf (Matrix.strictlyUpperUnit hpq r))) a) b
  change ((f (Matrix.strictlyUpperUnit hpq r)).1 * (Matrix.strictlyUpperUnit hpq r).1) a b =
    ((Matrix.strictlyUpperUnit hpq r).1 * (f (Matrix.strictlyUpperUnit hpq r)).1) a b at h
  rwa [Matrix.coe_strictlyUpperUnit, mul_single_apply, single_mul_apply] at h

private theorem linearize_units_apply {n : ℕ} {R : Type*} [Ring R]
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {p q k l : Fin n} (hpq : p < q) (hkl : k < l) (r s : R)
    (a b : Fin n) :
    (if b = l then (f (Matrix.strictlyUpperUnit hpq r)).1 a k * s else 0) +
        (if b = q then (f (Matrix.strictlyUpperUnit hkl s)).1 a p * r else 0) =
      (if a = p then r * (f (Matrix.strictlyUpperUnit hkl s)).1 q b else 0) +
        (if a = k then s * (f (Matrix.strictlyUpperUnit hpq r)).1 l b else 0) := by
  have h := congrFun (congrFun (congrArg Subtype.val
    (hf.map_mul_add_map_mul (Matrix.strictlyUpperUnit hpq r)
      (Matrix.strictlyUpperUnit hkl s))) a) b
  change ((f (Matrix.strictlyUpperUnit hpq r)).1 * (Matrix.strictlyUpperUnit hkl s).1 +
      (f (Matrix.strictlyUpperUnit hkl s)).1 * (Matrix.strictlyUpperUnit hpq r).1) a b =
    ((Matrix.strictlyUpperUnit hpq r).1 * (f (Matrix.strictlyUpperUnit hkl s)).1 +
      (Matrix.strictlyUpperUnit hkl s).1 * (f (Matrix.strictlyUpperUnit hpq r)).1) a b at h
  rwa [Matrix.add_apply, Matrix.add_apply, Matrix.coe_strictlyUpperUnit,
    Matrix.coe_strictlyUpperUnit, mul_single_apply, mul_single_apply, single_mul_apply,
    single_mul_apply] at h

private theorem strictUpper_apply_row_last {n : ℕ} {R : Type*} [NonUnitalRing R]
    {X : Matrix.strictlyUpperSubring n R} (i j : Fin n) (hi : i.1 + 1 = n) : X.1 i j = 0 :=
  Matrix.isStrictlyUpperTriangular_iff_le.mp (Matrix.mem_strictlyUpperSubring_iff.mp X.2)
    (Fin.le_def.mpr (by have := j.isLt; omega))

private theorem strictUpper_apply_col_zero {n : ℕ} {R : Type*} [NonUnitalRing R]
    {X : Matrix.strictlyUpperSubring n R} (i j : Fin n) (hj : j.1 = 0) : X.1 i j = 0 :=
  Matrix.isStrictlyUpperTriangular_iff_le.mp (Matrix.mem_strictlyUpperSubring_iff.mp X.2)
    (Fin.le_def.mpr (by omega))

private theorem map_corner_mem_center {n : ℕ} {R : Type*} [Ring R] (hn : 2 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) (r : R) :
    f (Matrix.strictlyUpperUnit
        (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega)) r) ∈
      NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
  rw [NonUnitalSubring.mem_center_iff]
  intro X
  have hlin := hf.map_mul_add_map_mul X
    (Matrix.strictlyUpperUnit
      (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega)) r)
  have hfX := Matrix.strictlyUpper_corner_mul_eq_zero hn r (f X)
  rw [hfX.2, zero_add, hfX.1, add_zero] at hlin
  exact hlin.symm

private theorem map_firstRow_unit_apply_eq_zero {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {k : Fin n} (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) (r : R)
    {i j : Fin n} (hi : 0 < i.1) :
    (f (Matrix.strictlyUpperUnit
      (show (⟨0, by omega⟩ : Fin n) < k from Fin.lt_def.mpr hk0) r)).1 i j = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hhigh : ∀ {k' : Fin n} (hk0' : 0 < k'.1) (r' : R) {i' j' : Fin n},
      1 < i'.1 → i' < j' →
      (f (Matrix.strictlyUpperUnit (Fin.lt_def.mpr hk0' : z0 < k') r')).1 i' j' = 0 := by
    intro k' hk0' r' i' j' hi1 hij'
    have hl := linearize_units_apply hf (Fin.lt_def.mpr hk0' : z0 < k')
      (Fin.lt_def.mpr hi1 : z1 < i') r' 1 z1 j'
    have hne_ji : j' ≠ i' := ne_of_gt hij'
    have hz10 : z1 ≠ z0 := fun h ↦ by simpa [z1, z0] using congrArg Fin.val h
    have hcol0 :
        (f (Matrix.strictlyUpperUnit (Fin.lt_def.mpr hi1 : z1 < i') 1)).1 z1 z0 = 0 :=
      strictUpper_apply_col_zero z1 z0 rfl
    simp only [hne_ji, hz10, ↓reduceIte, hcol0, zero_mul, one_mul, zero_add, ite_id] at hl
    exact hl.symm
  rcases le_or_gt j i with hji | hij
  · exact Matrix.isStrictlyUpperTriangular_iff_le.mp
      (Matrix.mem_strictlyUpperSubring_iff.mp (f _).2) hji
  · by_cases hi1 : 1 < i.1
    · exact hhigh hk0 r hi1 hij
    · have hi_eq : i = z1 := Fin.ext (by simp [z1]; omega)
      rw [hi_eq] at hij ⊢
      by_cases hjn : j.1 + 1 < n
      · have hl := linearize_units_apply hf (Fin.lt_def.mpr hk0 : z0 < k)
          (Fin.lt_def.mpr (by simp [zn1]; omega) : j < zn1) r 1 z1 zn1
        have hzn1k : zn1 ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [zn1] at this; omega
        have hz10 : z1 ≠ z0 := fun h ↦ by simpa [z1, z0] using congrArg Fin.val h
        have hz1j : z1 ≠ j := ne_of_lt hij
        simp only [hzn1k, hz10, hz1j, ↓reduceIte, mul_one, add_zero] at hl
        exact hl
      · have hj_eq : j = zn1 := Fin.ext (by have := j.isLt; simp [zn1]; omega)
        rw [hj_eq]
        have hz1_1 :
            (f (Matrix.strictlyUpperUnit
              (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) 1)).1 z1 zn1 = 0 := by
          have hc := commute_unit_apply hf (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) 1 z0 zn1
          have hzn11 : zn1 ≠ z1 := fun h ↦ by
            have := congrArg Fin.val h; simp [zn1, z1] at this; omega
          simp only [hzn11, ↓reduceIte, one_mul] at hc
          exact hc.symm
        by_cases hk1 : k = z1
        · have hunit : Matrix.strictlyUpperUnit
              (show (⟨0, by omega⟩ : Fin n) < k from Fin.lt_def.mpr hk0) r =
            Matrix.strictlyUpperUnit
              (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) r := by
            apply Subtype.ext
            rw [Matrix.coe_strictlyUpperUnit, Matrix.coe_strictlyUpperUnit, hk1]
          rw [hunit]
          have hl := linearize_units_apply hf (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1)
            (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) r 1 z0 zn1
          have hzn11 : zn1 ≠ z1 := fun h ↦ by
            have := congrArg Fin.val h; simp [zn1, z1] at this; omega
          simp only [hzn11, ↓reduceIte, hz1_1, mul_zero, one_mul, add_zero, zero_add] at hl
          exact hl.symm
        · have hk_gt1 : 1 < k.1 := by
            have : k.1 ≠ 1 := fun hc ↦ hk1 (Fin.ext hc)
            omega
          have hl := linearize_units_apply hf (Fin.lt_def.mpr hk0 : z0 < k)
            (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) r 1 z0 zn1
          have hzn11 : zn1 ≠ z1 := fun h ↦ by
            have := congrArg Fin.val h; simp [zn1, z1] at this; omega
          have hzn1k : zn1 ≠ k := fun h ↦ by
            have := congrArg Fin.val h; simp [zn1] at this; omega
          have hkzn1 :
              (f (Matrix.strictlyUpperUnit
                (Fin.lt_def.mpr (by simp [z0, z1]) : z0 < z1) 1)).1 k zn1 = 0 :=
            hhigh (by simp [z1]) 1 hk_gt1 (Fin.lt_def.mpr (by simp [zn1]; omega))
          simp only [hzn11, hzn1k, ↓reduceIte, hkzn1, mul_zero, one_mul, add_zero, zero_add] at hl
          exact hl.symm

private theorem map_lastCol_unit_apply_eq_zero {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {k : Fin n} (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) (s : R)
    {i j : Fin n} (hjn : j.1 + 1 < n) :
    (f (Matrix.strictlyUpperUnit
      (show k < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega)) s)).1 i j = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn2 : Fin n := ⟨n - 2, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hlow : ∀ {k' : Fin n} (hkn' : k'.1 + 1 < n) (s' : R) {i' j' : Fin n},
      i' < j' → j'.1 + 2 < n →
      (f (Matrix.strictlyUpperUnit
        (Fin.lt_def.mpr (by simp [zn1]; omega) : k' < zn1) s')).1 i' j' = 0 := by
    intro k' hkn' s' i' j' hij' hj2
    have hl := linearize_units_apply hf (Fin.lt_def.mpr (by simp [zn1]; omega) : k' < zn1)
      (Fin.lt_def.mpr (by simp [zn2]; omega) : j' < zn2) s' 1 i' zn2
    have hzn21 : zn2 ≠ zn1 := fun h ↦ by
      have := congrArg Fin.val h; simp [zn2, zn1] at this; omega
    have hij_ne : i' ≠ j' := ne_of_lt hij'
    have hrowlast :
        (f (Matrix.strictlyUpperUnit
          (Fin.lt_def.mpr (by simp [zn2]; omega) : j' < zn2) 1)).1 zn1 zn2 = 0 :=
      strictUpper_apply_row_last zn1 zn2 (by simp [zn1]; omega)
    simp only [hzn21, hij_ne, ↓reduceIte, hrowlast, mul_zero, mul_one, add_zero] at hl
    simp only [ite_id] at hl
    exact hl
  rcases le_or_gt j i with hji | hij
  · exact Matrix.isStrictlyUpperTriangular_iff_le.mp
      (Matrix.mem_strictlyUpperSubring_iff.mp (f _).2) hji
  · by_cases hj2 : j.1 + 2 < n
    · exact hlow hkn s hij hj2
    · have hj_eq : j = zn2 := Fin.ext (by simp [zn2]; omega)
      rw [hj_eq] at hij ⊢
      by_cases hi0 : 0 < i.1
      · have hl := linearize_units_apply hf (Fin.lt_def.mpr (by simp [zn1]; omega) : k < zn1)
          (Fin.lt_def.mpr hi0 : z0 < i) s 1 z0 zn2
        have hzn2i : zn2 ≠ i := ne_of_gt hij
        have hzn21 : zn2 ≠ zn1 := fun h ↦ by
          have := congrArg Fin.val h; simp [zn2, zn1] at this; omega
        have hz0k : z0 ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [z0] at this; omega
        simp only [hzn2i, hzn21, hz0k, ↓reduceIte, one_mul, add_zero, zero_add] at hl
        exact hl.symm
      · have hi_eq : i = z0 := Fin.ext (by simp [z0]; omega)
        subst hi_eq
        have hzn2_1 :
            (f (Matrix.strictlyUpperUnit
              (Fin.lt_def.mpr (by simp [zn2, zn1]; omega) : zn2 < zn1) 1)).1 z0 zn2 = 0 := by
          have hc := commute_unit_apply hf
            (Fin.lt_def.mpr (by simp [zn2, zn1]; omega) : zn2 < zn1) 1 z0 zn1
          have hz0n2 : z0 ≠ zn2 := fun h ↦ by
            have := congrArg Fin.val h; simp [z0, zn2] at this; omega
          simp only [hz0n2, ↓reduceIte, mul_one] at hc
          exact hc
        by_cases hkn2 : k = zn2
        · have hunit : Matrix.strictlyUpperUnit
              (show k < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega)) s =
            Matrix.strictlyUpperUnit
              (Fin.lt_def.mpr (by simp [zn1]; omega) : zn2 < zn1) s := by
            apply Subtype.ext
            rw [Matrix.coe_strictlyUpperUnit, Matrix.coe_strictlyUpperUnit, hkn2]
          rw [hunit]
          have hl := linearize_units_apply hf
            (Fin.lt_def.mpr (by simp [zn1]; omega) : zn2 < zn1)
            (Fin.lt_def.mpr (by simp [zn1]; omega) : zn2 < zn1) s 1 z0 zn1
          have hz0n2 : z0 ≠ zn2 := fun h ↦ by
            have := congrArg Fin.val h; simp [z0, zn2] at this; omega
          simp only [hz0n2, ↓reduceIte, hzn2_1, zero_mul, mul_one, add_zero] at hl
          exact hl
        · have hk2 : k.1 + 2 < n := by
            have : k.1 ≠ n - 2 := fun hc ↦ hkn2 (Fin.ext (by simp [zn2]; omega))
            omega
          have hl := linearize_units_apply hf
            (Fin.lt_def.mpr (by simp [zn1]; omega) : k < zn1)
            (Fin.lt_def.mpr (by simp [zn2, zn1]; omega) : zn2 < zn1) s 1 z0 zn1
          have hz0k : z0 ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [z0] at this; omega
          have hz0n2 : z0 ≠ zn2 := fun h ↦ by
            have := congrArg Fin.val h; simp [z0, zn2] at this; omega
          have h0k :
              (f (Matrix.strictlyUpperUnit
                (Fin.lt_def.mpr (by simp [zn2, zn1]; omega) : zn2 < zn1) 1)).1 z0 k = 0 :=
            hlow (by simp [zn2]; omega) 1 (Fin.lt_def.mpr hk0) hk2
          simp only [hz0k, hz0n2, ↓reduceIte, h0k, zero_mul, mul_one, add_zero] at hl
          exact hl

private def koLiuCoeff {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    (f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R) (k m : Fin n) : R :=
  if hk : 0 < k.1 then
    (f (Matrix.strictlyUpperUnit (show (⟨0, by omega⟩ : Fin n) < k from Fin.lt_def.mpr hk) 1)).1
      ⟨0, by omega⟩ m
  else 0

private theorem map_firstRow_lastCol_polarize {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {k m : Fin n} (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) (hm0 : 0 < m.1)
    (hmn : m.1 + 1 < n) (r s : R) :
    (f (Matrix.strictlyUpperUnit
        (show (⟨0, by omega⟩ : Fin n) < k from Fin.lt_def.mpr hk0) r)).1 ⟨0, by omega⟩ m =
        r * koLiuCoeff hn f k m ∧
      (f (Matrix.strictlyUpperUnit
          (show m < ⟨n - 1, by omega⟩ from Fin.lt_def.mpr (by simp; omega)) s)).1
          k ⟨n - 1, by omega⟩ =
        koLiuCoeff hn f k m * s := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hpol : ∀ r' s' : R,
      (f (Matrix.strictlyUpperUnit (Fin.lt_def.mpr hk0 : z0 < k) r')).1 z0 m * s' =
        r' * (f (Matrix.strictlyUpperUnit
          (Fin.lt_def.mpr (by simp [zn1]; omega) : m < zn1) s')).1 k zn1 := by
    intro r' s'
    have hl := linearize_units_apply hf (Fin.lt_def.mpr hk0 : z0 < k)
      (Fin.lt_def.mpr (by simp [zn1]; omega) : m < zn1) r' s' z0 zn1
    have hzn1k : zn1 ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [zn1] at this; omega
    have hz0m : z0 ≠ m := fun h ↦ by have := congrArg Fin.val h; simp [z0] at this; omega
    simpa only [hzn1k, hz0m, ↓reduceIte, add_zero] using hl
  have hc_def : koLiuCoeff hn f k m =
      (f (Matrix.strictlyUpperUnit (Fin.lt_def.mpr hk0 : z0 < k) 1)).1 z0 m := by
    simp [koLiuCoeff, hk0, z0]
  have h11 :
      (f (Matrix.strictlyUpperUnit
        (Fin.lt_def.mpr (by simp [zn1]; omega) : m < zn1) 1)).1 k zn1 =
      koLiuCoeff hn f k m := by
    have h := hpol 1 1
    rw [mul_one, one_mul, ← hc_def] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · have h := hpol r 1
    rwa [mul_one, h11] at h
  · have h := hpol 1 s
    rw [one_mul, ← hc_def] at h
    exact h.symm

private theorem hasKoLiuForm_of_eq_three {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (hn3 : n = 3)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) : HasKoLiuForm hn f := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  let a : R := koLiuCoeff hn f z1 z1
  let d : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R :=
    f - strictUpperCentralMul (0 : Subring.center R) -
      ({ toFun := fun Y : koLiuOmegaSubring n R hn ↦ (Y : Matrix.strictlyUpperSubring n R)
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl :
         koLiuOmegaSubring n R hn →+ Matrix.strictlyUpperSubring n R }.comp (koLiuNu hn a))
  have hd_unit : ∀ (i j : Fin n) (hij : i < j) (r : R),
      d (Matrix.strictlyUpperUnit hij r) ∈
        NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
    intro i j hij r
    refine mem_center_strictUpperSubring_of_apply_eq_zero (by omega) fun α β hαβ hnc ↦ ?_
    have hcent0 :
        (strictUpperCentralMul (0 : Subring.center R) (Matrix.strictlyUpperUnit hij r)).1 α β =
          0 := by
      rw [strictUpperCentralMul_apply_entry]; exact zero_mul _
    change (f (Matrix.strictlyUpperUnit hij r)).1 α β -
        (strictUpperCentralMul (0 : Subring.center R) (Matrix.strictlyUpperUnit hij r)).1 α β -
        (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
          Matrix.strictlyUpperSubring n R).1 α β = 0
    rw [hcent0, sub_zero]
    have hij_cases : (i = z0 ∧ j = z1) ∨ (i = z1 ∧ j = zn1) ∨ (i = z0 ∧ j = zn1) := by
      have hi := i.isLt; have hj := j.isLt; have hlt := Fin.lt_def.mp hij
      rcases (by omega : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 2)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext (by simp [zn1]; omega)⟩)
      · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext (by simp [zn1]; omega)⟩)
    have hαβ_cases : (α = z0 ∧ β = z1) ∨ (α = z1 ∧ β = zn1) := by
      have hα := α.isLt; have hβ := β.isLt; have hlt := Fin.lt_def.mp hαβ
      rcases (by omega : (α.1 = 0 ∧ β.1 = 1) ∨ (α.1 = 1 ∧ β.1 = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext (by simp [zn1]; omega)⟩
    have hzn2_eq : (⟨n - 2, by omega⟩ : Fin n) = z1 := Fin.ext (by simp [z1]; omega)
    rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hαβ_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hf01 := (map_firstRow_lastCol_polarize hn hf (k := z1) (m := z1)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega) r 1).1
        rw [koLiuNu_apply_entry, hzn2_eq, hf01]
        dsimp only [z0, z1, zn1, a]
        simp
      · have hf12 := map_firstRow_unit_apply_eq_zero hn hf (k := z1)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega) r (i := z1) (j := zn1)
          (by dsimp [z1]; omega)
        rw [koLiuNu_apply_entry, hzn2_eq, hf12, Matrix.coe_strictlyUpperUnit,
          Matrix.single_apply_same, Matrix.single_apply_of_ne]
        · dsimp only [z0, z1, zn1]
          simp
        · intro ⟨_, h2⟩
          dsimp only [z0, z1, zn1] at h2
          have hv : (1 : ℕ) = n - 1 := congrArg Fin.val h2
          omega
    · rcases hαβ_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hf01 := map_lastCol_unit_apply_eq_zero hn hf (k := z1)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega) r (i := z0) (j := z1)
          (by dsimp [z1]; omega)
        rw [koLiuNu_apply_entry, hzn2_eq, hf01, Matrix.coe_strictlyUpperUnit,
          Matrix.single_apply_of_ne]
        · dsimp only [z0, z1, zn1]
          simp
        · intro ⟨h1, _⟩; dsimp only [z0, z1] at h1; exact absurd (congrArg Fin.val h1) (by simp)
      · have hf12 := (map_firstRow_lastCol_polarize hn hf (k := z1) (m := z1)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega)
          (by dsimp [z1]; omega) (by dsimp [z1]; omega) 1 r).2
        rw [koLiuNu_apply_entry, hzn2_eq, hf12]
        dsimp only [z0, z1, zn1, a]
        simp
    · have hfc := strictUpper_apply_eq_zero_of_mem_center (by omega)
        (map_corner_mem_center (by omega) hf r) hnc
      rw [hfc, koLiuNu_apply_entry, hzn2_eq, Matrix.coe_strictlyUpperUnit,
        Matrix.single_apply_of_ne, Matrix.single_apply_of_ne]
      · simp
      · intro ⟨h1, _⟩; exact absurd (congrArg Fin.val h1) (by simp [z0, z1])
      · intro ⟨_, h2⟩; have := congrArg Fin.val h2; simp [zn1] at this; omega
  have hd_mem : ∀ X : Matrix.strictlyUpperSubring n R,
      d X ∈ NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
    intro X
    rw [Matrix.eq_sum_strictlyUpperUnit X, map_sum]
    exact sum_mem fun p _ ↦
      hd_unit p.1.1 p.1.2 (Matrix.mem_strictlyUpperPairs_iff.mp p.2) (X.1 p.1.1 p.1.2)
  refine hasKoLiuForm_iff.mpr ⟨0, a, {
    toFun := fun X ↦ ⟨d X, hd_mem X⟩
    map_zero' := Subtype.ext (map_zero d)
    map_add' := fun X Y ↦ Subtype.ext (map_add d X Y) }, fun X ↦ ?_⟩
  change f X = strictUpperCentralMul 0 X + d X + (koLiuNu hn a X : Matrix.strictlyUpperSubring n R)
  simp only [d, _root_.AddMonoidHom.sub_apply, _root_.AddMonoidHom.comp_apply,
    _root_.AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  abel

private theorem map_interior_unit_row_gt_zero {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {p q : Fin n} (hp0 : 0 < p.1) (hpq : p < q) (hqn : q.1 + 1 < n)
    (r : R) {k j : Fin n} (hk0 : 0 < k.1) (hkj : k < j) :
    (f (Matrix.strictlyUpperUnit hpq r)).1 k j =
      if j = q then koLiuCoeff hn f k p * r else 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  have hkn : k.1 + 1 < n := by have := j.isLt; have := Fin.lt_def.mp hkj; omega
  have hl := linearize_units_apply hf hpq (Fin.lt_def.mpr hk0 : z0 < k) r 1 z0 j
  have hjk : j ≠ k := ne_of_gt hkj
  have hz0p : z0 ≠ p := fun h ↦ by have := congrArg Fin.val h; simp [z0] at this; omega
  have hpol := (map_firstRow_lastCol_polarize hn hf hk0 hkn hp0
    (by have := Fin.lt_def.mp hpq; omega) 1 1).1
  rw [one_mul] at hpol
  dsimp only [z0] at hl hpol hz0p
  simp only [hjk, hz0p, ↓reduceIte, hpol, one_mul, zero_add] at hl
  simpa only [koLiuCoeff, hk0, ↓reduceDIte] using hl.symm

private theorem map_interior_unit_col_lt_last {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {p q : Fin n} (hp0 : 0 < p.1) (hpq : p < q) (hqn : q.1 + 1 < n)
    (r : R) {i m : Fin n} (him : i < m) (hmn : m.1 + 1 < n) :
    (f (Matrix.strictlyUpperUnit hpq r)).1 i m =
      if i = p then r * koLiuCoeff hn f q m else 0 := by
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  have hm0 : 0 < m.1 := by have := Fin.lt_def.mp him; omega
  have hq0 : 0 < q.1 := by have := Fin.lt_def.mp hpq; omega
  have hl := linearize_units_apply hf hpq (Fin.lt_def.mpr (by simp [zn1]; omega) : m < zn1)
    r 1 i zn1
  have hzn1q : zn1 ≠ q := fun h ↦ by have := congrArg Fin.val h; simp [zn1] at this; omega
  have him_ne : i ≠ m := ne_of_lt him
  have hpol := (map_firstRow_lastCol_polarize hn hf hq0 hqn hm0 hmn 1 1).2
  rw [mul_one] at hpol
  dsimp only [zn1] at hl hpol hzn1q
  simp only [hzn1q, him_ne, ↓reduceIte, hpol, mul_one, add_zero] at hl
  simpa only [koLiuCoeff, hq0, ↓reduceDIte] using hl

private theorem koLiuCoeff_master_eq {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {p q k m : Fin n} (hp0 : 0 < p.1) (hpq : p < q) (hqn : q.1 + 1 < n)
    (hk0 : 0 < k.1) (hkm : k < m) (hmn : m.1 + 1 < n) (r : R) :
    (if m = q then koLiuCoeff hn f k p * r else 0) =
      if k = p then r * koLiuCoeff hn f q m else 0 :=
  (map_interior_unit_row_gt_zero hn hf hp0 hpq hqn r hk0 hkm).symm.trans
    (map_interior_unit_col_lt_last hn hf hp0 hpq hqn r hkm hmn)

private theorem koLiuCoeff_diag_eq {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (hn4 : 4 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {k : Fin n} (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) :
    koLiuCoeff hn f k k = koLiuCoeff hn f ⟨1, by omega⟩ ⟨1, by omega⟩ := by
  let z1 : Fin n := ⟨1, by omega⟩
  by_cases hk1 : k = z1
  · rw [hk1]
  · have hk_gt1 : 1 < k.1 := by
      have : k.1 ≠ 1 := fun hc ↦ hk1 (Fin.ext hc)
      omega
    have hm := koLiuCoeff_master_eq hn hf (p := z1) (q := k) (k := z1) (m := k)
      (by simp [z1]) (Fin.lt_def.mpr hk_gt1) hkn (by simp [z1]) (Fin.lt_def.mpr hk_gt1) hkn 1
    simpa only [↓reduceIte, mul_one, one_mul] using hm.symm

private theorem koLiuCoeff_one_one_mem_center {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n)
    (hn4 : 4 ≤ n) {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) :
    koLiuCoeff hn f ⟨1, by omega⟩ ⟨1, by omega⟩ ∈ Subring.center R := by
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  rw [Subring.mem_center_iff]
  intro r
  have hm := koLiuCoeff_master_eq hn hf (p := z1) (q := z2) (k := z1) (m := z2)
    (by simp [z1]) (Fin.lt_def.mpr (by simp [z1, z2])) (by simp [z2]; omega)
    (by simp [z1]) (Fin.lt_def.mpr (by simp [z1, z2])) (by simp [z2]; omega) r
  simp only [↓reduceIte] at hm
  rw [koLiuCoeff_diag_eq hn hn4 hf (k := z2) (by simp [z2]) (by simp [z2]; omega)] at hm
  exact hm.symm

private theorem koLiuCoeff_offDiag_eq_zero {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (hn4 : 4 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) {k m : Fin n} (hk0 : 0 < k.1) (hkn : k.1 + 1 < n) (hm0 : 0 < m.1)
    (hmn : m.1 + 1 < n) (hkm_ne : k ≠ m)
    (hnot : ¬(k = ⟨1, by omega⟩ ∧ m = ⟨n - 2, by omega⟩)) :
    koLiuCoeff hn f k m = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  let zn2 : Fin n := ⟨n - 2, by omega⟩
  by_cases hboth_lt : k.1 + 2 < n ∧ m.1 + 2 < n
  · let q : Fin n := ⟨max k.1 m.1 + 1, by omega⟩
    have hm := koLiuCoeff_master_eq hn hf (p := m) (q := q) (k := k) (m := q)
      hm0 (Fin.lt_def.mpr (by simp [q])) (by simp [q]; omega)
      hk0 (Fin.lt_def.mpr (by simp [q])) (by simp [q]; omega) 1
    simpa only [hkm_ne, ↓reduceIte, mul_one] using hm
  · by_cases hboth_gt : 1 < k.1 ∧ 1 < m.1
    · have hm := koLiuCoeff_master_eq hn hf (p := z1) (q := k) (k := z1) (m := m)
        (by simp [z1]) (Fin.lt_def.mpr hboth_gt.1) hkn
        (by simp [z1]) (Fin.lt_def.mpr hboth_gt.2) hmn 1
      have hmk : m ≠ k := hkm_ne.symm
      simpa only [hmk, ↓reduceIte, one_mul] using hm.symm
    · have hk_eq : k = zn2 ∧ m = z1 := by
        have hk_ne_m : k.1 ≠ m.1 := fun hc ↦ hkm_ne (Fin.ext hc)
        have hnot' : ¬(k.1 = 1 ∧ m.1 = n - 2) := fun ⟨h1, h2⟩ ↦
          hnot ⟨Fin.ext h1, Fin.ext (by simp; omega)⟩
        exact ⟨Fin.ext (by simp [zn2]; omega), Fin.ext (by simp [z1]; omega)⟩
      rcases hk_eq with ⟨hk_eq, hm_eq⟩
      rw [hk_eq, hm_eq]
      have hl := linearize_units_apply hf (Fin.lt_def.mpr (by simp [z1, z2]) : z1 < z2)
        (Fin.lt_def.mpr (by simp [z0, zn2]; omega) : z0 < zn2) 1 1 z0 z2
      have hdiag0 :
          (f (Matrix.strictlyUpperUnit
            (Fin.lt_def.mpr (by simp [z1, z2]) : z1 < z2) 1)).1 z0 z0 = 0 :=
        (Matrix.mem_strictlyUpperSubring_iff.mp (f _).2).diag_eq_zero z0
      have hupper0 :
          (f (Matrix.strictlyUpperUnit
            (Fin.lt_def.mpr (by simp [z1, z2]) : z1 < z2) 1)).1 zn2 z2 = 0 :=
        Matrix.isStrictlyUpperTriangular_iff_le.mp
          (Matrix.mem_strictlyUpperSubring_iff.mp (f _).2)
          (Fin.le_def.mpr (by simp [z2, zn2]; omega))
      have hz01 : z0 ≠ z1 := fun h ↦ by simpa [z0, z1] using congrArg Fin.val h
      have hpol := (map_firstRow_lastCol_polarize hn hf (k := zn2) (m := z1)
        (by omega) (by omega) (by omega) (by omega) 1 1).1
      rw [one_mul] at hpol
      dsimp only [z0, z1, z2, zn2] at hl hdiag0 hupper0 hpol hz01
      rw [hdiag0, hupper0, hpol] at hl
      simp only [hz01, ↓reduceIte, ite_id, mul_one, mul_zero, zero_add, add_zero] at hl
      exact hl

private theorem hasKoLiuForm_of_four_le {n : ℕ} {R : Type*} [Ring R] (hn : 3 ≤ n) (hn4 : 4 ≤ n)
    {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) : HasKoLiuForm hn f := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let zn2 : Fin n := ⟨n - 2, by omega⟩
  let zn1 : Fin n := ⟨n - 1, by omega⟩
  let c : Subring.center R := ⟨koLiuCoeff hn f z1 z1, koLiuCoeff_one_one_mem_center hn hn4 hf⟩
  let a : R := koLiuCoeff hn f z1 zn2
  let d : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R :=
    f - strictUpperCentralMul c -
      ({ toFun := fun Y : koLiuOmegaSubring n R hn ↦ (Y : Matrix.strictlyUpperSubring n R)
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl :
         koLiuOmegaSubring n R hn →+ Matrix.strictlyUpperSubring n R }.comp (koLiuNu hn a))
  have hz1_ne_zn2 : z1 ≠ zn2 := fun h ↦ by
    have := congrArg Fin.val h; simp [z1, zn2] at this; omega
  have hd_unit : ∀ (i j : Fin n) (hij : i < j) (r : R),
      d (Matrix.strictlyUpperUnit hij r) ∈
        NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
    intro i j hij r
    refine mem_center_strictUpperSubring_of_apply_eq_zero (by omega) fun α β hαβ hnc ↦ ?_
    change (f (Matrix.strictlyUpperUnit hij r)).1 α β -
        (strictUpperCentralMul c (Matrix.strictlyUpperUnit hij r)).1 α β -
        (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
          Matrix.strictlyUpperSubring n R).1 α β = 0
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = z0 := Fin.ext hi0
      subst hi_eq
      have hj0 : 0 < j.1 := Fin.lt_def.mp hij
      by_cases hjn : j.1 + 1 < n
      · -- Type 2: first-row interior unit `u z0 j _ r`
        have hnu_12 : (Matrix.strictlyUpperUnit hij r).1 zn2 zn1 = 0 := by
          rw [Matrix.coe_strictlyUpperUnit, Matrix.single_apply_of_ne]
          intro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [z0, zn2] at this; omega
        by_cases hα0 : 0 < α.1
        · have hfα := map_firstRow_unit_apply_eq_zero hn hf hj0 hjn r (j := β) hα0
          have hcα :
              (strictUpperCentralMul c (Matrix.strictlyUpperUnit hij r)).1 α β = 0 := by
            rw [strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
              Matrix.single_apply_of_ne, mul_zero]
            intro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [z0] at this; omega
          have hnuα : (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
              Matrix.strictlyUpperSubring n R).1 α β = 0 := by
            rw [koLiuNu_apply_entry, hnu_12, mul_zero]
            have hαz0 : α ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hαz0]
          rw [hfα, hcα, hnuα, sub_zero, sub_zero]
        · have hα_eq : α = z0 := Fin.ext (by simp [z0]; omega)
          subst hα_eq
          have hβ0 : 0 < β.1 := Fin.lt_def.mp hαβ
          have hβn : β.1 + 1 < n := by
            by_contra hcon; have := β.isLt; exact hnc ⟨rfl, by omega⟩
          have hf0 := (map_firstRow_lastCol_polarize hn hf hj0 hjn hβ0 hβn r 1).1
          rw [hf0, strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
            Matrix.single_apply, koLiuNu_apply_entry, hnu_12, mul_zero, ite_id, add_zero,
            Matrix.coe_strictlyUpperUnit, Matrix.single_apply]
          dsimp only [z0, z1, zn2, zn1, c, a]
          by_cases hβj : β = j
          · subst hβj
            rw [koLiuCoeff_diag_eq hn hn4 hf hj0 hjn]
            have hccomm : r * koLiuCoeff hn f ⟨1, by omega⟩ ⟨1, by omega⟩ =
                koLiuCoeff hn f ⟨1, by omega⟩ ⟨1, by omega⟩ * r :=
              Subring.mem_center_iff.mp c.2 r
            simp only [and_self, ↓reduceIte, hccomm]
            rw [sub_self, zero_sub, neg_eq_zero]
            by_cases hβn2 : β = ⟨n - 2, by omega⟩
            · simp [hβn2]
              omega
            · simp [hβn2]
          · by_cases hspec : j = ⟨1, by omega⟩ ∧ β = ⟨n - 2, by omega⟩
            · rcases hspec with ⟨hj1, hβn2⟩
              rw [hj1, hβn2]
              simp
              omega
            · rw [koLiuCoeff_offDiag_eq_zero hn hn4 hf hj0 hjn hβ0 hβn (Ne.symm hβj) hspec]
              by_cases hβn2 : β = ⟨n - 2, by omega⟩
              · have hjz1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hspec ⟨h, hβn2⟩
                have hjn2 : j ≠ ⟨n - 2, by omega⟩ := fun h ↦ hβj (hβn2.trans h.symm)
                simp [hβn2, hjz1, hjn2]
              · simp [Ne.symm hβj, hβn2]
      · -- Type 1: corner unit `u z0 zn1 _ r`
        have hj_eq : j = zn1 := Fin.ext (by have := j.isLt; simp [zn1]; omega)
        subst hj_eq
        have hfc := strictUpper_apply_eq_zero_of_mem_center (by omega)
          (map_corner_mem_center (by omega) hf r) hnc
        have hc0 :
            (strictUpperCentralMul c (Matrix.strictlyUpperUnit hij r)).1 α β = 0 := by
          rw [strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
            Matrix.single_apply_of_ne, mul_zero]
          rintro ⟨rfl, rfl⟩; exact hnc ⟨rfl, by simp [zn1]; omega⟩
        have hnu0 : (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
            Matrix.strictlyUpperSubring n R).1 α β = 0 := by
          rw [koLiuNu_apply_entry, Matrix.coe_strictlyUpperUnit, Matrix.single_apply_of_ne,
            Matrix.single_apply_of_ne, zero_mul, mul_zero]
          · simp
          · intro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [z0] at this; omega
          · intro ⟨_, h2⟩; have := congrArg Fin.val h2; simp [zn1] at this; omega
        rw [hfc, hc0, hnu0, sub_zero, sub_zero]
    · have hi_pos : 0 < i.1 := by omega
      by_cases hjn : j.1 + 1 < n
      · -- Type 4: interior unit `u i j hij r` (`0 < i < j < n - 1`)
        have hnu0 : (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
            Matrix.strictlyUpperSubring n R).1 α β = 0 := by
          rw [koLiuNu_apply_entry, Matrix.coe_strictlyUpperUnit, Matrix.single_apply_of_ne,
            Matrix.single_apply_of_ne, zero_mul, mul_zero]
          · simp
          · intro ⟨_, h2⟩; have := congrArg Fin.val h2; simp at this; omega
          · intro ⟨h1, _⟩; have := congrArg Fin.val h1; simp at this; omega
        rw [hnu0, sub_zero, strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
          Matrix.single_apply]
        by_cases hα0 : 0 < α.1
        · rw [map_interior_unit_row_gt_zero hn hf hi_pos hij hjn r hα0 hαβ]
          by_cases hβj : β = j
          · subst hβj
            by_cases hαi : α = i
            · subst hαi
              have hci : koLiuCoeff hn f α α = (c : R) :=
                koLiuCoeff_diag_eq hn hn4 hf hα0 (by have := Fin.lt_def.mp hαβ; omega)
              simp [hci]
            · have hf_col := map_interior_unit_col_lt_last hn hf hi_pos hij hjn r hαβ hjn
              have hrow_eq := map_interior_unit_row_gt_zero hn hf hi_pos hij hjn r hα0 hαβ
              simp only [hαi, ↓reduceIte] at hf_col hrow_eq
              rw [hrow_eq.symm.trans hf_col]
              simp [Ne.symm hαi]
          · have hne : ¬(i = α ∧ j = β) := fun ⟨_, h⟩ ↦ hβj h.symm
            simp [hβj, hne]
        · have hα_eq : α = z0 := Fin.ext (by simp [z0]; omega)
          subst hα_eq
          have hβn : β.1 + 1 < n := by
            by_contra hcon; have := β.isLt; exact hnc ⟨rfl, by omega⟩
          have hf0 := map_interior_unit_col_lt_last hn hf hi_pos hij hjn r hαβ hβn
          have hz0i : z0 ≠ i := fun h ↦ by
            have := congrArg Fin.val h; dsimp [z0] at this; omega
          rw [hf0]
          simp [hz0i, Ne.symm hz0i]
      · -- Type 3: last-column interior unit `u i zn1 _ r`
        have hj_eq : j = zn1 := Fin.ext (by have := j.isLt; simp [zn1]; omega)
        subst hj_eq
        have hin : i.1 + 1 < n := by
          have := Fin.lt_def.mp hij; simp [zn1] at this; omega
        have hnu_01 : (Matrix.strictlyUpperUnit hij r).1 z0 z1 = 0 := by
          rw [Matrix.coe_strictlyUpperUnit, Matrix.single_apply_of_ne]
          intro ⟨h1, _⟩; have := congrArg Fin.val h1; simp [z0] at this; omega
        by_cases hβn : β.1 + 1 < n
        · have hfβ := map_lastCol_unit_apply_eq_zero hn hf hi_pos hin r (i := α) hβn
          have hcβ :
              (strictUpperCentralMul c (Matrix.strictlyUpperUnit hij r)).1 α β = 0 := by
            rw [strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
              Matrix.single_apply_of_ne, mul_zero]
            intro ⟨_, h2⟩; have := congrArg Fin.val h2; simp [zn1] at this; omega
          have hnuβ : (koLiuNu hn a (Matrix.strictlyUpperUnit hij r) :
              Matrix.strictlyUpperSubring n R).1 α β = 0 := by
            rw [koLiuNu_apply_entry, hnu_01, zero_mul, ite_id, zero_add]
            have hβzn1 : β ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp [hβzn1]
          rw [hfβ, hcβ, hnuβ, sub_zero, sub_zero]
        · have hβ_eq : β = zn1 := Fin.ext (by have := β.isLt; simp [zn1]; omega)
          subst hβ_eq
          have hα0 : 0 < α.1 := by
            by_contra hcon; exact hnc ⟨by omega, by simp [zn1]; omega⟩
          have hαn : α.1 + 1 < n := by
            have := Fin.lt_def.mp hαβ; simp [zn1] at this; omega
          have hf1 := (map_firstRow_lastCol_polarize hn hf hα0 hαn hi_pos hin 1 r).2
          rw [hf1, strictUpperCentralMul_apply_entry, Matrix.coe_strictlyUpperUnit,
            Matrix.single_apply, koLiuNu_apply_entry, hnu_01, zero_mul, ite_id, zero_add,
            Matrix.coe_strictlyUpperUnit, Matrix.single_apply]
          dsimp only [z0, z1, zn2, zn1, c, a]
          by_cases hαi : α = i
          · subst hαi
            rw [koLiuCoeff_diag_eq hn hn4 hf hα0 hαn]
            simp only [and_self, ↓reduceIte]
            rw [sub_self, zero_sub, neg_eq_zero]
            by_cases hα1 : α = ⟨1, by omega⟩
            · simp [hα1]
              omega
            · simp [hα1]
          · by_cases hspec : α = ⟨1, by omega⟩ ∧ i = ⟨n - 2, by omega⟩
            · rcases hspec with ⟨hα1, hin2⟩
              rw [hα1, hin2]
              simp
              omega
            · rw [koLiuCoeff_offDiag_eq_zero hn hn4 hf hα0 hαn hi_pos hin hαi hspec]
              by_cases hα1 : α = ⟨1, by omega⟩
              · have hizn2 : i ≠ ⟨n - 2, by omega⟩ := fun h ↦ hspec ⟨hα1, h⟩
                have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hαi (hα1.trans h.symm)
                simp [hα1, hizn2, hi1]
              · simp [Ne.symm hαi, hα1]
  have hd_mem : ∀ X : Matrix.strictlyUpperSubring n R,
      d X ∈ NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
    intro X
    rw [Matrix.eq_sum_strictlyUpperUnit X, map_sum]
    exact sum_mem fun p _ ↦
      hd_unit p.1.1 p.1.2 (Matrix.mem_strictlyUpperPairs_iff.mp p.2) (X.1 p.1.1 p.1.2)
  refine hasKoLiuForm_iff.mpr ⟨c, a, {
    toFun := fun X ↦ ⟨d X, hd_mem X⟩
    map_zero' := Subtype.ext (map_zero d)
    map_add' := fun X Y ↦ Subtype.ext (map_add d X Y) }, fun X ↦ ?_⟩
  change f X = strictUpperCentralMul c X + d X + (koLiuNu hn a X : Matrix.strictlyUpperSubring n R)
  simp only [d, _root_.AddMonoidHom.sub_apply, _root_.AddMonoidHom.comp_apply,
    _root_.AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  abel

/-- Ko–Liu necessity over an arbitrary unital ring `R` (`3 ≤ n`): every additive commuting map on
`Matrix.strictlyUpperSubring n R` decomposes as `strictUpperCentralMul c + μ + koLiuNu hn a`. -/
theorem exists_koLiu_decomposition_of_isAdditiveCommutingMap {n : ℕ} {R : Type*} [Ring R]
    (hn : 3 ≤ n) {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R}
    (hf : f.IsCommutingMap) :
    ∃ (c : Subring.center R) (a : R)
      (μ : Matrix.strictlyUpperSubring n R →+
        NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)),
      ∀ X : Matrix.strictlyUpperSubring n R,
        f X = strictUpperCentralMul c X + (μ X : Matrix.strictlyUpperSubring n R) +
          (koLiuNu hn a X : Matrix.strictlyUpperSubring n R) := by
  by_cases hn4 : 4 ≤ n
  · exact hasKoLiuForm_iff.mp (hasKoLiuForm_of_four_le hn hn4 hf)
  · exact hasKoLiuForm_iff.mp (hasKoLiuForm_of_eq_three hn (by omega) hf)

/-- Full Ko–Liu characterization (`3 ≤ n`, arbitrary unital `Ring R`): an additive map
`f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R` is commuting if and only
if it has Ko–Liu form. -/
theorem isAdditiveCommutingMap_strictUpper_iff_hasKoLiuForm {n : ℕ} {R : Type*} [Ring R]
    (hn : 3 ≤ n) {f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R} :
    f.IsCommutingMap ↔ HasKoLiuForm hn f :=
  ⟨fun hf ↦ hasKoLiuForm_iff.mpr (exists_koLiu_decomposition_of_isAdditiveCommutingMap hn hf),
    HasKoLiuForm.isCommutingMap⟩

/-- For `n ≤ 2`, multiplication on `Matrix.strictlyUpperSubring n R` is identically zero. -/
theorem strictUpperSubring_mul_eq_zero_of_le_two {n : ℕ} {R : Type*} [NonUnitalRing R]
    (hn : n ≤ 2) (X Y : Matrix.strictlyUpperSubring n R) : X * Y = 0 := by
  apply Subtype.ext; ext i j
  change (X.1 * Y.1) i j = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases le_or_gt k i with hki | hik
  · rw [Matrix.isStrictlyUpperTriangular_iff_le.mp
      (Matrix.mem_strictlyUpperSubring_iff.mp X.2) hki, zero_mul]
  · have hjk : j ≤ k := Fin.le_def.mpr (by
      have := j.isLt; have := k.isLt; have := Fin.lt_def.mp hik; omega)
    rw [Matrix.isStrictlyUpperTriangular_iff_le.mp
      (Matrix.mem_strictlyUpperSubring_iff.mp Y.2) hjk, mul_zero]

/-- For `n ≤ 2`, the center of `Matrix.strictlyUpperSubring n R` is the entire subring `⊤`. -/
theorem center_strictUpperSubring_eq_top_of_le_two {n : ℕ} {R : Type*} [NonUnitalRing R]
    (hn : n ≤ 2) :
    NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [NonUnitalSubring.mem_center_iff]
  intro Y
  rw [strictUpperSubring_mul_eq_zero_of_le_two hn, strictUpperSubring_mul_eq_zero_of_le_two hn]

/-- Degenerate `n ≤ 2` companion: every additive map on `Matrix.strictlyUpperSubring n R` is
commuting and takes values in `NonUnitalSubring.center (Matrix.strictlyUpperSubring n R)`. -/
theorem isAdditiveCommutingMap_strictUpper_of_le_two {n : ℕ} {R : Type*} [Ring R] (hn : n ≤ 2)
    (f : Matrix.strictlyUpperSubring n R →+ Matrix.strictlyUpperSubring n R) :
    f.IsCommutingMap ∧
      ∃ μ : Matrix.strictlyUpperSubring n R →+
          NonUnitalSubring.center (Matrix.strictlyUpperSubring n R),
        ∀ X : Matrix.strictlyUpperSubring n R,
          f X = strictUpperCentralMul (0 : Subring.center R) X +
            (μ X : Matrix.strictlyUpperSubring n R) := by
  have hmem : ∀ X : Matrix.strictlyUpperSubring n R,
      f X ∈ NonUnitalSubring.center (Matrix.strictlyUpperSubring n R) := by
    intro X; rw [center_strictUpperSubring_eq_top_of_le_two hn]; trivial
  refine ⟨AddMonoidHom.isCommutingMap_iff_mul_eq.mpr fun X ↦ by
      rw [strictUpperSubring_mul_eq_zero_of_le_two hn,
        strictUpperSubring_mul_eq_zero_of_le_two hn],
    ⟨{ toFun := fun X ↦ ⟨f X, hmem X⟩
       map_zero' := Subtype.ext (map_zero f)
       map_add' := fun X Y ↦ Subtype.ext (map_add f X Y) }, fun X ↦ ?_⟩⟩
  have h0 : strictUpperCentralMul (0 : Subring.center R) X = 0 := by
    apply Subtype.ext
    rw [coe_strictUpperCentralMul_apply, Subring.coe_zero, zero_smul]
    rfl
  rw [h0, zero_add]
  rfl

end KoLiuNecessityAndMainTheorem

end Papers.arxiv_2511_16638
