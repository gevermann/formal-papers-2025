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

public import Papers.arxiv_2510_07244.AffineExtension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Side Types and Boundary Types of Dyadic Triangles (Sections 3.2 and 4)

This module proves the classification and invariance of side types and boundary types under
standard Lean axioms:

1. **Affine matrix recovery**: `rowMatrixOfAffineEquiv_rowAffineEquiv`.
2. **Side types and Pythagoras' theorem (`[MRS11]` Thm. 4.3)**: `existsUnique_isSideType`,
   `sideType`, invariance under `DyadicAffineGroup` (`sideType_affineEquiv_image`) and `CBModeIso`
   (`sideType_cbModeIso_eq`), and `sideType_int_vec_of_odd_gcd` / `sideType_rightHat_mul_two_pow`.
3. **Boundary types**: `boundaryType`, `HasBoundaryType`, `boundaryType_pos_odd`,
   `boundaryType_hatTriangle`, and `boundaryType_cbModeIso_equalOrOpp`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 3.2 (L238–241: boundary types of dyadic triangles).
- Section 4 (`\label{S:isomreprhats}`, L303–319: Pythagoras' theorem `[MRS11]` Thm. 4.3, boundary
  type invariance).
- Section 5.3 (L553–556: `sideType` invariance under powers of $2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Dyadic Segments, Side Types, and Pythagoras' Theorem -/

/-- Extracting the row matrix of `rowAffineEquiv M hM v` recovers `M`. -/
@[simp, grind =]
theorem rowMatrixOfAffineEquiv_rowAffineEquiv (M : Matrix (Fin 2) (Fin 2) Dyadic)
    (hM : IsUnit M.det) (v : DyadicPlane) :
    rowMatrixOfAffineEquiv (rowAffineEquiv M hM v) = M := by
  ext i j
  have h := affineEquiv_apply_eq_vecMul (rowAffineEquiv M hM v) (Pi.single i 1)
  have h0 : rowAffineEquiv M hM v 0 = v := by simp [rowAffineEquiv_apply]
  have hi : rowAffineEquiv M hM v (Pi.single i 1) = v + Matrix.vecMul (Pi.single i 1) M := by
    simp [rowAffineEquiv_apply, vadd_eq_add]
  rw [hi, h0] at h
  have hvec := congr_fun (add_left_cancel h).symm j
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hvec

/-- Dyadic segments are symmetric in their endpoints. -/
theorem dyadicSegment_symm (p q : DyadicPlane) : dyadicSegment p q = dyadicSegment q p := by
  ext x
  simp only [mem_dyadicSegment_iff, segment_symm]

/-- Any `Φ : DyadicAffineGroup` carries `dyadicSegment p q` onto `dyadicSegment (Φ p) (Φ q)`. -/
theorem dyadicSegment_affineEquiv_image (Φ : DyadicAffineGroup) (p q : DyadicPlane) :
    Φ '' dyadicSegment p q = dyadicSegment (Φ p) (Φ q) := by
  have him : (toRealAffine Φ) '' segment ℝ (toRealVec p) (toRealVec q) =
      segment ℝ (toRealVec (Φ p)) (toRealVec (Φ q)) := by
    rw [← toRealAffine_toRealVec Φ p, ← toRealAffine_toRealVec Φ q,
      segment_eq_image ℝ, segment_eq_image ℝ]
    ext y
    constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨θ, hθ, ?_⟩
      have hline := (toRealAffine Φ).toAffineMap.apply_lineMap (toRealVec p) (toRealVec q) θ
      simp only [AffineMap.lineMap_apply_module, AffineEquiv.coe_toAffineMap] at hline
      exact hline.symm
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(1 - θ) • toRealVec p + θ • toRealVec q, ⟨θ, hθ, rfl⟩, ?_⟩
      have hline := (toRealAffine Φ).toAffineMap.apply_lineMap (toRealVec p) (toRealVec q) θ
      simp only [AffineMap.lineMap_apply_module, AffineEquiv.coe_toAffineMap] at hline
      exact hline
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_dyadicSegment_iff, show toRealVec (Φ x) = (toRealAffine Φ) (toRealVec x) from
      (toRealAffine_toRealVec Φ x).symm, ← him]
    exact ⟨toRealVec x, (mem_dyadicSegment_iff.mp hx), rfl⟩
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [mem_dyadicSegment_iff] at hy ⊢
    rw [← him] at hy
    rcases hy with ⟨u, hu, huy⟩
    have hu' : toRealVec (Φ.symm y) = u := by
      apply (toRealAffine Φ).injective
      rw [toRealAffine_toRealVec Φ (Φ.symm y), Φ.apply_symm_apply, huy]
    rwa [hu']

/-- Every `Φ : DyadicAffineGroup` induces a `CBModeIso` between `dyadicSegment p q` and
`dyadicSegment (Φ p) (Φ q)`. -/
theorem cbModeIso_dyadicSegment_of_affine (Φ : DyadicAffineGroup) (p q : DyadicPlane) :
    Nonempty (CBModeIso (convex_dyadicSegment p q) (convex_dyadicSegment (Φ p) (Φ q))) :=
  ⟨cbModeIsoOfAffine (convex_dyadicSegment p q) (convex_dyadicSegment (Φ p) (Φ q)) Φ
    (dyadicSegment_affineEquiv_image Φ p q)⟩

private lemma dyadicSegment_zero_axis_eq (k : ℕ) :
    dyadicSegment 0 ![(k : Dyadic), 0] = {x : DyadicPlane | x 0 ∈ dyadicInterval k ∧ x 1 = 0} := by
  ext x
  rw [mem_dyadicSegment_iff, segment_eq_image ℝ]
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, mem_dyadicInterval_iff]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, hθ⟩
    have h0' : θ * (k : ℝ) = (x 0).toReal := by
      have hc := congr_fun hθ 0
      simpa [Dyadic.toReal_zero, Dyadic.toReal_natCast] using hc
    have h1' : (0 : ℝ) = (x 1).toReal := by
      have hc := congr_fun hθ 1
      simpa [Dyadic.toReal_zero] using hc
    have hx1 : x 1 = 0 := Dyadic.toReal_eq_zero_iff.mp h1'.symm
    have hx0_lo : (0 : Dyadic) ≤ x 0 := by
      rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero, ← h0']
      exact mul_nonneg h0 (Nat.cast_nonneg k)
    have hx0_hi : x 0 ≤ (k : Dyadic) := by
      rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_natCast, ← h0']
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨⟨hx0_lo, hx0_hi⟩, hx1⟩
  · rintro ⟨⟨hx0, hxk⟩, hx1⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hx00 : x 0 = 0 := le_antisymm (by simpa using hxk) hx0
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hx00, hx1, Dyadic.toReal_zero]
    · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hx0R : 0 ≤ (x 0).toReal := by
        rw [← Dyadic.toReal_zero, Dyadic.toReal_le_toReal]; exact hx0
      have hxkR : (x 0).toReal ≤ (k : ℝ) := by
        rw [← Dyadic.toReal_natCast k, Dyadic.toReal_le_toReal]; exact hxk
      refine ⟨(x 0).toReal / (k : ℝ), ⟨div_nonneg hx0R hkpos.le,
        (div_le_one hkpos).mpr hxkR⟩, ?_⟩
      ext i
      fin_cases i
      · simp [Dyadic.toReal_natCast, div_mul_cancel₀ _ hkpos.ne']
      · simp [Dyadic.toReal_zero, hx1]

private lemma cbModeIso_dyadicSegment_axis_interval (k : ℕ) :
    Nonempty (CBModeIso (convex_dyadicSegment 0 ![(k : Dyadic), 0]) (convex_dyadicInterval k)) := by
  have heq := dyadicSegment_zero_axis_eq k
  refine ⟨⟨{
    toFun := fun x ↦ ⟨x.1 0, (by
      have hx : x.1 ∈ {x : DyadicPlane | x 0 ∈ dyadicInterval k ∧ x 1 = 0} := heq ▸ x.2
      exact hx.1)⟩
    invFun := fun t ↦ ⟨![t.1, 0], by
      rw [heq]
      exact ⟨t.2, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext (by
      have hx : x.1 ∈ {x : DyadicPlane | x 0 ∈ dyadicInterval k ∧ x 1 = 0} := heq ▸ x.2
      ext i
      fin_cases i
      · rfl
      · exact hx.2.symm)
    right_inv := fun t ↦ Subtype.ext rfl }, fun x y ↦ Subtype.ext (by
      simp only [subtypeMidpoint_coe, midpoint_eq_smul_add]; rfl)⟩⟩

/-- Factor a positive natural number into `2^e * k` with `k > 0` odd. -/
theorem exists_odd_part_pos (n : ℕ) (hn : 0 < n) :
    ∃ e k : ℕ, 0 < k ∧ Odd k ∧ n = 2 ^ e * k := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hodd : Odd m
    · exact ⟨0, m, hn, hodd, by simp⟩
    · have heven : Even m := Nat.not_odd_iff_even.mp hodd
      rcases heven with ⟨r, rfl⟩
      have hr0 : 0 < r := by omega
      obtain ⟨e, k, hk, hko, hre⟩ := ih r (by omega) hr0
      refine ⟨e + 1, k, hk, hko, ?_⟩
      rw [pow_succ', mul_assoc, ← hre]
      ring

private lemma isSideType_int_vec_of_odd_part (p : DyadicPlane) {a b : ℤ}
    {e k : ℕ} (hk : 0 < k) (hk_odd : Odd k) (hgcd : Int.gcd a b = 2 ^ e * k) :
    IsSideType p (p + ![(a : Dyadic), (b : Dyadic)]) k := by
  rw [isSideType_iff]
  refine ⟨hk, hk_odd, ?_⟩
  have h2e_dvd_g : (2 ^ e : ℤ) ∣ (Int.gcd a b : ℤ) := by
    rw [hgcd]; push_cast; exact dvd_mul_right _ _
  have h2e_a : (2 ^ e : ℤ) ∣ a := h2e_dvd_g.trans (Int.gcd_dvd_left a b)
  have h2e_b : (2 ^ e : ℤ) ∣ b := h2e_dvd_g.trans (Int.gcd_dvd_right a b)
  rcases h2e_a with ⟨a₁, ha₁⟩
  rcases h2e_b with ⟨b₁, hb₁⟩
  have h2e_pos : (0 : ℤ) < 2 ^ e := by positivity
  have hgcd1 : Int.gcd a₁ b₁ = k := by
    have hmul : 2 ^ e * Int.gcd a₁ b₁ = 2 ^ e * k := by
      have hg' : Int.gcd ((2 ^ e : ℤ) * a₁) ((2 ^ e : ℤ) * b₁) = 2 ^ e * Int.gcd a₁ b₁ := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.gcd_mul_left (2 ^ e : ℤ) a₁ b₁
      rw [← ha₁, ← hb₁, hgcd] at hg'
      exact hg'.symm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hk_a1 : (k : ℤ) ∣ a₁ := by
    rw [← hgcd1]; exact Int.gcd_dvd_left a₁ b₁
  have hk_b1 : (k : ℤ) ∣ b₁ := by
    rw [← hgcd1]; exact Int.gcd_dvd_right a₁ b₁
  rcases hk_a1 with ⟨u, hu⟩
  rcases hk_b1 with ⟨v, hv⟩
  have hgcd_uv : Int.gcd u v = 1 := by
    have hmul : k * Int.gcd u v = k * 1 := by
      have hg' : Int.gcd ((k : ℤ) * u) ((k : ℤ) * v) = k * Int.gcd u v := by
        simpa [Int.natAbs_mul] using Int.gcd_mul_left (k : ℤ) u v
      rw [← hu, ← hv, hgcd1] at hg'
      simpa using hg'.symm
    exact Nat.eq_of_mul_eq_mul_left hk hmul
  have hbez : u * Int.gcdA u v + v * Int.gcdB u v = 1 := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [hgcd_uv] at h
    simpa using h.symm
  let M : Matrix (Fin 2) (Fin 2) Dyadic :=
    mat2 (Int.gcdA u v : Dyadic) (-(v : Dyadic)) (Int.gcdB u v : Dyadic) (u : Dyadic)
  have hM : IsUnit M.det := by
    rw [det_mat2]
    have h1 : (Int.gcdA u v : Dyadic) * (u : Dyadic) - (-(v : Dyadic)) * (Int.gcdB u v : Dyadic) =
        1 := by
      exact_mod_cast (by linarith : Int.gcdA u v * u - (-v) * Int.gcdB u v = 1)
    rw [h1]
    exact isUnit_one
  let sc : Dyadic := (Dyadic.twoPow (-(e : ℤ)) : Dyadic)
  let S : Matrix (Fin 2) (Fin 2) Dyadic := mat2 sc 0 0 sc
  have hS : IsUnit S.det := by
    rw [det_mat2, mul_zero, sub_zero]
    exact ((Dyadic.twoPow (-(e : ℤ))).isUnit).mul (Dyadic.twoPow (-(e : ℤ))).isUnit
  let Φ : DyadicAffineGroup :=
    ((AffineEquiv.constVAdd Dyadic DyadicPlane (-p)).trans (rowAffineEquiv S hS 0)).trans
      (rowAffineEquiv M hM 0)
  have hΦ_p : Φ p = 0 := by
    simp [Φ, vadd_eq_add]
  have hsc2 : (2 : Dyadic) ^ e * sc = 1 := by
    apply Dyadic.toRat_injective
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, Dyadic.toRat_one]
    dsimp [sc]
    rw [Dyadic.toRat_twoPow, ← zpow_natCast (2 : ℚ) e, ← zpow_add₀ (by norm_num),
      add_neg_cancel, zpow_zero]
  have hΦ_q : Φ (p + ![(a : Dyadic), (b : Dyadic)]) = ![(k : Dyadic), 0] := by
    have hstep1 : rowAffineEquiv S hS 0 ![(a : Dyadic), (b : Dyadic)] =
        ![(a₁ : Dyadic), (b₁ : Dyadic)] := by
      simp only [rowAffineEquiv_apply, vadd_eq_add, zero_add, S, vecMul_mat2, mul_zero, add_zero,
        zero_add]
      ext i
      fin_cases i
      · dsimp
        simp only [ha₁, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [mul_right_comm, hsc2, one_mul]
      · dsimp
        simp only [hb₁, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [mul_right_comm, hsc2, one_mul]
    have hstep2 : rowAffineEquiv M hM 0 ![(a₁ : Dyadic), (b₁ : Dyadic)] = ![(k : Dyadic), 0] := by
      simp only [rowAffineEquiv_apply, vadd_eq_add, zero_add, M, vecMul_mat2]
      ext i
      fin_cases i
      · dsimp
        simp only [hu, hv, Int.cast_mul]
        calc
          ((k : Dyadic) * (u : Dyadic)) * (Int.gcdA u v : Dyadic) +
              ((k : Dyadic) * (v : Dyadic)) * (Int.gcdB u v : Dyadic)
              = (k : Dyadic) * ((u : Dyadic) * (Int.gcdA u v : Dyadic) +
                  (v : Dyadic) * (Int.gcdB u v : Dyadic)) := by ring
          _ = (k : Dyadic) * 1 := by congr 1; exact_mod_cast hbez
          _ = (k : Dyadic) := mul_one _
      · dsimp
        simp only [hu, hv, Int.cast_mul]
        ring
    change rowAffineEquiv M hM 0
        (rowAffineEquiv S hS 0 (-p + (p + ![(a : Dyadic), (b : Dyadic)]))) =
      ![(k : Dyadic), 0]
    rw [neg_add_cancel_left, hstep1, hstep2]
  obtain ⟨ψ₁⟩ := cbModeIso_dyadicSegment_of_affine Φ p (p + ![(a : Dyadic), (b : Dyadic)])
  rw [hΦ_p, hΦ_q] at ψ₁
  obtain ⟨ψ₂⟩ := cbModeIso_dyadicSegment_axis_interval k
  exact ⟨ψ₁.trans ψ₂⟩

/-- Every pair of distinct points `p ≠ q` in `DyadicPlane` has a unique odd side type `k > 0`. -/
theorem existsUnique_isSideType {p q : DyadicPlane} (hpq : p ≠ q) :
    ∃! k : ℕ, IsSideType p q k := by
  have hdiff : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hcoord : (q - p) 0 ≠ 0 ∨ (q - p) 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hdiff (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  let extract : Dyadic → ℤ × ℤ := fun d ↦
    if hd : d = 0 then (0, 0)
    else ((Dyadic.exists_odd_mul_two_zpow hd).choose,
          (Dyadic.exists_odd_mul_two_zpow hd).choose_spec.choose)
  have hextract : ∀ d : Dyadic, d.toRat = ((extract d).1 : ℚ) * (2 : ℚ) ^ (extract d).2 := by
    intro d
    dsimp [extract]
    split_ifs with hd
    · simp [hd]
    · exact (Dyadic.exists_odd_mul_two_zpow hd).choose_spec.choose_spec.2
  have hextract_ne : ∀ d : Dyadic, d ≠ 0 → (extract d).1 ≠ 0 := by
    intro d hd h0
    have hq := hextract d
    rw [h0, Int.cast_zero, zero_mul, ← Dyadic.toRat_zero] at hq
    exact hd (Dyadic.toRat_injective hq)
  let p0 := (extract ((q - p) 0)).2
  let p1 := (extract ((q - p) 1)).2
  let r : ℤ := min p0 p1
  have hr0 : 0 ≤ p0 - r := sub_nonneg.mpr (min_le_left _ _)
  have hr1 : 0 ≤ p1 - r := sub_nonneg.mpr (min_le_right _ _)
  lift p0 - r to ℕ using hr0 with e0 he0
  lift p1 - r to ℕ using hr1 with e1 he1
  let a : ℤ := (extract ((q - p) 0)).1 * 2 ^ e0
  let b : ℤ := (extract ((q - p) 1)).1 * 2 ^ e1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    rcases hcoord with hc | hc
    · exact Or.inl (mul_ne_zero (hextract_ne _ hc) (pow_ne_zero _ (by norm_num)))
    · exact Or.inr (mul_ne_zero (hextract_ne _ hc) (pow_ne_zero _ (by norm_num)))
  have hgcd_pos : 0 < Int.gcd a b := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
    rintro ⟨ha, hb⟩
    exact hab.elim (· ha) (· hb)
  obtain ⟨e, k, hk, hk_odd, hgcd⟩ := exists_odd_part_pos (Int.gcd a b) hgcd_pos
  let sc : Dyadic := (Dyadic.twoPow (-r) : Dyadic)
  let S : Matrix (Fin 2) (Fin 2) Dyadic := mat2 sc 0 0 sc
  have hS : IsUnit S.det := by
    rw [det_mat2, mul_zero, sub_zero]
    exact (Dyadic.twoPow (-r)).isUnit.mul (Dyadic.twoPow (-r)).isUnit
  let Φ : DyadicAffineGroup :=
    (AffineEquiv.constVAdd Dyadic DyadicPlane (-p)).trans (rowAffineEquiv S hS 0)
  have hΦ_p : Φ p = 0 := by simp [Φ, vadd_eq_add]
  have hΦ_q : Φ q = ![(a : Dyadic), (b : Dyadic)] := by
    change rowAffineEquiv S hS 0 (-p + q) = ![(a : Dyadic), (b : Dyadic)]
    rw [neg_add_eq_sub, rowAffineEquiv_apply, vadd_eq_add, zero_add]
    have hv : q - p = ![(q - p) 0, (q - p) 1] := by ext j; fin_cases j <;> rfl
    conv_lhs => rw [hv]
    rw [show S = mat2 sc 0 0 sc from rfl, vecMul_mat2]
    ext i
    apply Dyadic.toRat_injective
    have hr2 : (2 : ℚ) ^ r * (2 : ℚ) ^ (-r) = 1 := by
      rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
    fin_cases i
    · dsimp
      have hd0 : (q 0 - p 0).toRat = ((extract ((q - p) 0)).1 : ℚ) * (2 : ℚ) ^ p0 := hextract _
      dsimp [sc, a]
      rw [mul_zero, add_zero, Dyadic.toRat_mul, Dyadic.toRat_twoPow, hd0,
        Dyadic.toRat_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      have hp0 : p0 = r + (e0 : ℤ) := by omega
      rw [hp0, zpow_add₀ (by norm_num), zpow_natCast,
        show (q 0 - p 0) = (q - p) 0 from rfl]
      linear_combination (((extract ((q - p) 0)).1 : ℚ) * (2 : ℚ) ^ e0) * hr2
    · dsimp
      have hd1 : (q 1 - p 1).toRat = ((extract ((q - p) 1)).1 : ℚ) * (2 : ℚ) ^ p1 := hextract _
      dsimp [sc, b]
      rw [mul_zero, zero_add, Dyadic.toRat_mul, Dyadic.toRat_twoPow, hd1,
        Dyadic.toRat_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      have hp1 : p1 = r + (e1 : ℤ) := by omega
      rw [hp1, zpow_add₀ (by norm_num), zpow_natCast,
        show (q 1 - p 1) = (q - p) 1 from rfl]
      linear_combination (((extract ((q - p) 1)).1 : ℚ) * (2 : ℚ) ^ e1) * hr2
  have hst := isSideType_int_vec_of_odd_part 0 hk hk_odd hgcd
  rw [isSideType_iff] at hst
  obtain ⟨hk', hk'_odd, ⟨ψ⟩⟩ := hst
  rw [zero_add] at ψ
  obtain ⟨ψ0⟩ := cbModeIso_dyadicSegment_of_affine Φ p q
  rw [hΦ_p, hΦ_q] at ψ0
  refine ⟨k, ?_, ?_⟩
  · dsimp only
    rw [isSideType_iff]
    exact ⟨hk', hk'_odd, ⟨ψ0.trans ψ⟩⟩
  · rintro k' hk''
    rw [isSideType_iff] at hk''
    obtain ⟨hk'pos, hk'odd, ⟨φ'⟩⟩ := hk''
    exact (cbModeIso_dyadicInterval_iff hk'pos hk' hk'odd hk'_odd).mp ⟨φ'.symm.trans (ψ0.trans ψ)⟩

/-- The unique odd side type of the dyadic segment `[p, q]` (`0` if `p = q`). -/
noncomputable def sideType (p q : DyadicPlane) : ℕ :=
  if hpq : p ≠ q then (existsUnique_isSideType hpq).choose else 0

theorem sideType_def (p q : DyadicPlane) :
    sideType p q = if hpq : p ≠ q then (existsUnique_isSideType hpq).choose else 0 := by
  rfl

theorem isSideType_sideType {p q : DyadicPlane} (hpq : p ≠ q) :
    IsSideType p q (sideType p q) := by
  rw [sideType_def]
  split_ifs
  exact (existsUnique_isSideType hpq).choose_spec.1

theorem sideType_pos {p q : DyadicPlane} (hpq : p ≠ q) : 0 < sideType p q :=
  ((isSideType_iff _ _ _).mp (isSideType_sideType hpq)).1

theorem odd_sideType {p q : DyadicPlane} (hpq : p ≠ q) : Odd (sideType p q) :=
  ((isSideType_iff _ _ _).mp (isSideType_sideType hpq)).2.1

theorem sideType_eq_iff {p q : DyadicPlane} (hpq : p ≠ q) {k : ℕ} :
    sideType p q = k ↔ IsSideType p q k := by
  constructor
  · rintro rfl; exact isSideType_sideType hpq
  · intro hk
    exact (existsUnique_isSideType hpq).unique (isSideType_sideType hpq) hk

theorem sideType_symm (p q : DyadicPlane) : sideType p q = sideType q p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · rw [sideType_eq_iff hpq, isSideType_iff]
    have hst := isSideType_sideType (Ne.symm hpq)
    rw [isSideType_iff] at hst
    obtain ⟨hk, ho, ⟨ψ⟩⟩ := hst
    refine ⟨hk, ho, ?_⟩
    have hsym : dyadicSegment q p = dyadicSegment p q := dyadicSegment_symm q p
    exact ⟨(cbModeIsoOfAffine (convex_dyadicSegment p q) (convex_dyadicSegment q p)
      (AffineEquiv.refl Dyadic DyadicPlane) (by simpa using hsym.symm)).trans ψ⟩

/-- Side types are invariant under `DyadicAffineGroup`. -/
theorem sideType_affineEquiv_image (Φ : DyadicAffineGroup) {p q : DyadicPlane} (hpq : p ≠ q) :
    sideType (Φ p) (Φ q) = sideType p q := by
  have hpq' : Φ p ≠ Φ q := fun h ↦ hpq (Φ.injective h)
  rw [sideType_eq_iff hpq', isSideType_iff]
  have hst := isSideType_sideType hpq
  rw [isSideType_iff] at hst
  obtain ⟨hk, ho, ⟨ψ⟩⟩ := hst
  obtain ⟨ψ0⟩ := cbModeIso_dyadicSegment_of_affine Φ p q
  exact ⟨hk, ho, ⟨ψ0.symm.trans ψ⟩⟩

/-- Any `CBModeIso` between two dyadic triangles preserves the side types of corresponding
edges. -/
theorem sideType_cbModeIso_eq {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i : Fin 3, (φ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points (σ i))
    {i j : Fin 3} (hij : i ≠ j) :
    sideType (t₂.points (σ i)) (t₂.points (σ j)) = sideType (t₁.points i) (t₁.points j) := by
  let Φ := affineEquivOfCBModeIso φ
  have hi : Φ (t₁.points i) = t₂.points (σ i) := by
    rw [affineEquivOfCBModeIso_apply φ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩, hσ i]
  have hj : Φ (t₁.points j) = t₂.points (σ j) := by
    rw [affineEquivOfCBModeIso_apply φ ⟨t₁.points j, point_mem_dyadicTriangleSet t₁ j⟩, hσ j]
  rw [← hi, ← hj]
  exact sideType_affineEquiv_image Φ (t₁.independent.injective.ne hij)

/-- Pythagoras' theorem (`[MRS11]` Thm. 4.3, paper L319): for integer displacement `(a, b)` with
`Int.gcd a b` odd, the side type of `[p, p + (a, b)]` equals `Int.gcd a b`. -/
theorem sideType_int_vec_of_odd_gcd (p : DyadicPlane) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hodd : Odd (Int.gcd a b)) :
    sideType p (p + ![(a : Dyadic), (b : Dyadic)]) = Int.gcd a b := by
  have hgcd_pos : 0 < Int.gcd a b := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
    rintro ⟨ha, hb⟩
    exact hab.elim (· ha) (· hb)
  have hne : p ≠ p + ![(a : Dyadic), (b : Dyadic)] := by
    intro h
    have h0 : ![(a : Dyadic), (b : Dyadic)] = 0 := by
      calc
        ![(a : Dyadic), (b : Dyadic)] = (p + ![(a : Dyadic), (b : Dyadic)]) - p := by abel
        _ = p - p := by rw [← h]
        _ = 0 := sub_self p
    rcases hab with ha | hb
    · have ha0 := congrArg Dyadic.toRat (congr_fun h0 0)
      simp only [Matrix.cons_val_zero, Dyadic.toRat_intCast, Pi.zero_apply, Dyadic.toRat_zero]
        at ha0
      exact ha (by exact_mod_cast ha0)
    · have hb0 := congrArg Dyadic.toRat (congr_fun h0 1)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Dyadic.toRat_intCast, Pi.zero_apply,
        Dyadic.toRat_zero] at hb0
      exact hb (by exact_mod_cast hb0)
  rw [sideType_eq_iff hne]
  exact isSideType_int_vec_of_odd_part p (e := 0) hgcd_pos hodd (by simp)

/-- Pythagoras' theorem when the second integer coordinate `b` is odd. -/
theorem sideType_int_vec_of_odd_right (p : DyadicPlane) (a : ℤ) {b : ℤ} (hb : Odd b) :
    sideType p (p + ![(a : Dyadic), (b : Dyadic)]) = Int.gcd a b := by
  have hoddZ : Odd (Int.gcd a b : ℤ) := Dyadic.odd_int_gcd_right hb
  have hoddN : Odd (Int.gcd a b) := by
    rcases hoddZ with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by omega
    lift r to ℕ using hr0 with rn
    exact ⟨rn, by omega⟩
  have hbne : b ≠ 0 := by rintro rfl; simp at hb
  exact sideType_int_vec_of_odd_gcd p (Or.inr hbne) hoddN

/-- Pythagoras' theorem when the first integer coordinate `a` is odd. -/
theorem sideType_int_vec_of_odd_left (p : DyadicPlane) {a : ℤ} (b : ℤ) (ha : Odd a) :
    sideType p (p + ![(a : Dyadic), (b : Dyadic)]) = Int.gcd a b := by
  have hoddZ : Odd (Int.gcd b a : ℤ) := Dyadic.odd_int_gcd_right ha
  have hoddN : Odd (Int.gcd a b) := by
    rw [Int.gcd_comm]
    rcases hoddZ with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by omega
    lift r to ℕ using hr0 with rn
    exact ⟨rn, by omega⟩
  have hane : a ≠ 0 := by rintro rfl; simp at ha
  exact sideType_int_vec_of_odd_gcd p (Or.inl hane) hoddN

/-- Section 5.3 (L553–556): for odd `j > 0`, integer `n`, sign `s ∈ {1, -1}`, and `p : ℕ`,
the side type of the hypotenuse from `(0, j)` to `(s * n * 2^p, 0)` equals `Int.gcd n j`. -/
theorem sideType_rightHat_mul_two_pow {j : ℕ} (hj : Odd j) {n : ℤ} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (p : ℕ) :
    sideType ![(0 : Dyadic), (j : Dyadic)]
      ![((s * n * (2 : ℤ) ^ p : ℤ) : Dyadic), 0] = Int.gcd n j := by
  have hjZ : Odd (j : ℤ) := by rcases hj with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  have hvec : ![((s * n * (2 : ℤ) ^ p : ℤ) : Dyadic), (0 : Dyadic)] =
      ![0, (j : Dyadic)] + ![((s * n * (2 : ℤ) ^ p : ℤ) : Dyadic), ((-(j : ℤ) : ℤ) : Dyadic)] := by
    ext i; fin_cases i <;> simp
  rw [hvec, sideType_int_vec_of_odd_right _ _ hjZ.neg]
  rw [Int.gcd_neg, Dyadic.int_gcd_mul_two_pow_of_odd hjZ p]
  rcases hs with rfl | rfl
  · simp
  · simp [Int.gcd]

/-! ### 2. Boundary Types, Eq. `(4.1)`, and Constructive Hat Reductions -/

/-- Ordered boundary type `(t(AB), t(BC), t(CA))` of a dyadic triangle `t`. -/
noncomputable def boundaryType (t : DyadicTriangle) : ℕ × ℕ × ℕ :=
  (sideType (t.points 0) (t.points 1),
   sideType (t.points 1) (t.points 2),
   sideType (t.points 2) (t.points 0))

theorem boundaryType_def (t : DyadicTriangle) :
    boundaryType t =
      (sideType (t.points 0) (t.points 1),
       sideType (t.points 1) (t.points 2),
       sideType (t.points 2) (t.points 0)) := by
  rfl

/-- `HasBoundaryType t b` holds when `boundaryType t` equals `b` up to cyclic order (L238–241). -/
def HasBoundaryType (t : DyadicTriangle) (b : ℕ × ℕ × ℕ) : Prop :=
  CyclicTripleEq (boundaryType t) b

theorem hasBoundaryType_iff (t : DyadicTriangle) (b : ℕ × ℕ × ℕ) :
    HasBoundaryType t b ↔ CyclicTripleEq (boundaryType t) b := by
  rfl

/-- All three entries of `boundaryType t` are strictly positive odd integers. -/
theorem boundaryType_pos_odd (t : DyadicTriangle) :
    let (r, s, u) := boundaryType t
    0 < r ∧ 0 < s ∧ 0 < u ∧ Odd r ∧ Odd s ∧ Odd u := by
  have h01 := t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h12 := t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have h20 := t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  exact ⟨sideType_pos h01, sideType_pos h12, sideType_pos h20,
    odd_sideType h01, odd_sideType h12, odd_sideType h20⟩

/-- Boundary type of an almost representative hat `hatTriangle i j m` (`j, m > 0` odd). -/
theorem boundaryType_hatTriangle (i : ℤ) {j m : ℕ} (hj_pos : 0 < j) (hm_pos : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) :
    boundaryType (hatTriangle i j m hj_pos hm_pos) =
      (Int.gcd i j, Int.gcd ((m : ℤ) - i) j, m) := by
  have hjZ : Odd (j : ℤ) := by rcases hj_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  have hmZ : Odd (m : ℤ) := by rcases hm_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  rw [boundaryType_def]
  simp only [hatTriangle_points, hatVertices_zero, hatVertices_one, hatVertices_two]
  have h01 : sideType ![0, 0] ![(i : Dyadic), (j : Dyadic)] = Int.gcd i j := by
    have h := sideType_int_vec_of_odd_right ![0, 0] i hjZ
    simpa using h
  have h12 : sideType ![(i : Dyadic), (j : Dyadic)] ![(m : Dyadic), 0] =
      Int.gcd ((m : ℤ) - i) j := by
    have hv : ![(m : Dyadic), 0] = ![(i : Dyadic), (j : Dyadic)] +
        ![(((m : ℤ) - i : ℤ) : Dyadic), ((-(j : ℤ) : ℤ) : Dyadic)] := by
      ext c; fin_cases c <;> simp [Int.cast_sub]
    rw [hv, sideType_int_vec_of_odd_right _ _ hjZ.neg, Int.gcd_neg]
  have h20 : sideType ![(m : Dyadic), 0] ![0, 0] = m := by
    rw [sideType_symm]
    have h := sideType_int_vec_of_odd_left ![0, 0] (0 : ℤ) hmZ
    simpa [Int.gcd_zero_right, Int.natAbs_natCast] using h
  rw [h01, h12, h20]

/-- Isomorphic dyadic triangles have equal or oppositely oriented boundary types (L240, L303). -/
theorem boundaryType_cbModeIso_equalOrOpp {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    EqualOrOppTriple (boundaryType t₁) (boundaryType t₂) := by
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  have h01 := sideType_cbModeIso_eq φ hσ (by decide : (0 : Fin 3) ≠ 1)
  have h12 := sideType_cbModeIso_eq φ hσ (by decide : (1 : Fin 3) ≠ 2)
  have h20 := sideType_cbModeIso_eq φ hσ (by decide : (2 : Fin 3) ≠ 0)
  rw [equalOrOppTriple_iff, cyclicTripleEq_iff, cyclicTripleEq_iff,
    boundaryType_def t₁, boundaryType_def t₂, ← h01, ← h12, ← h20]
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hne20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have ha : ∀ a b : Fin 3, sideType (t₂.points a) (t₂.points b) =
      sideType (t₂.points b) (t₂.points a) := fun a b ↦ sideType_symm _ _
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> tauto
  rcases hcases (σ 0) with h0 | h0 | h0 <;>
    rcases hcases (σ 1) with h1 | h1 | h1 <;>
    rcases hcases (σ 2) with h2 | h2 | h2
  all_goals
    try (exfalso; exact hne01 (h0.trans h1.symm))
    try (exfalso; exact hne12 (h1.trans h2.symm))
    try (exfalso; exact hne20 (h2.trans h0.symm))
  · left; left; rw [h0, h1, h2]
  · right; right; left; rw [h0, h1, h2, ha 0 2, ha 2 1, ha 1 0]
  · right; left; rw [h0, h1, h2, ha 1 0, ha 0 2, ha 2 1]
  · left; right; left; rw [h0, h1, h2]
  · left; right; right; rw [h0, h1, h2]
  · right; right; right; rw [h0, h1, h2, ha 2 1, ha 1 0, ha 0 2]

end Papers.arxiv_2510_07244
