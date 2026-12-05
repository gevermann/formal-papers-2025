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

public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2510_07244.SideTypesAndBoundary

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive Hat Reductions, Eq. `(4.1)`, `κ`, and Area Invariance

This module establishes constructive hat reductions (`[MR25]` Props. 4.5 and 4.11), the boundary
type characterization Eq. `(4.1)` (`[MMR19a]` Prop. 1.8), the flip isomorphism $\kappa$, and area
invariance for almost representative hats under standard Lean axioms:

1. **Constructive hat and pointed reductions (`[MR25]` Prop. 4.5)**:
   `exists_hatTriangle_of_dyadicTriangle` and `exists_pointedTriangle_of_dyadicTriangle`.
2. **Parity reduction to representative and even representative hats (`[MR25]` Prop. 4.11)**:
   `exists_repHat_of_hatTriangle`, `kappaAffine`, `kappaIso`, and
   `exists_evenRepHat_of_hatTriangle`.
3. **Boundary type characterization Eq. `(4.1)` (`[MMR19a]` Prop. 1.8) and factorization**:
   `boundaryType_gcd_eq`, `exists_repHat_with_boundaryType`, and
   `repHat_boundaryType_factorization`.
4. **Area invariance for almost representative hats**: `triangleArea_affine_eq` and
   `triangleArea_cbModeIso_eq_of_almostRep`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 3.2 (L189: pointed triangles; L242: `[MR25]` Props. 4.5 and 4.11).
- Section 4 (L319–327: Eq. `(4.1)` / `\label{E:rst}` from `[MMR19a]` Prop. 1.8 and boundary type
  factorization $i = ar$, $j = br = cs$).
- Section 6 (L915–917: isomorphism $\kappa : \overline{T}_{i,j,m} \to \overline{T}_{m-i,j,m}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Constructive Hat and Pointed Triangle Reductions (`[MR25]` Prop. 4.5) -/

private lemma exists_common_twoPow_int (x : DyadicPlane) :
    ∃ (p : ℤ) (a b : ℤ),
      (Dyadic.twoPow p : Dyadic) * x 0 = (a : Dyadic) ∧
      (Dyadic.twoPow p : Dyadic) * x 1 = (b : Dyadic) := by
  have hx : ∀ d : Dyadic, ∃ (e : ℕ) (z : ℤ), (2 : Dyadic) ^ e * d = (z : Dyadic) := by
    intro d
    have hd : d.toRat ∈ Set.range Dyadic.toRat := ⟨d, rfl⟩
    rw [Dyadic.range_toRat_eq_div_two_pow] at hd
    rcases hd with ⟨m, k, hmk⟩
    refine ⟨k, m, Dyadic.ext ?_⟩
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, hmk, Dyadic.toRat_intCast]
    have hpow : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hpow]
  obtain ⟨e0, z0, hz0⟩ := hx (x 0)
  obtain ⟨e1, z1, hz1⟩ := hx (x 1)
  refine ⟨(max e0 e1 : ℤ), z0 * 2 ^ (max e0 e1 - e0), z1 * 2 ^ (max e0 e1 - e1), ?_, ?_⟩
  · apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_twoPow, Dyadic.toRat_intCast]
    have h0 := congrArg Dyadic.toRat hz0
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, Dyadic.toRat_intCast] at h0
    have hpow : (2 : ℚ) ^ max (e0 : ℤ) (e1 : ℤ) =
        (2 : ℚ) ^ (max e0 e1 - e0) * (2 : ℚ) ^ e0 := by
      rw [← zpow_natCast (2 : ℚ) (max e0 e1 - e0), ← zpow_natCast (2 : ℚ) e0,
        ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hpow, mul_assoc, h0]
    push_cast; ring
  · apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_twoPow, Dyadic.toRat_intCast]
    have h1 := congrArg Dyadic.toRat hz1
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, Dyadic.toRat_intCast] at h1
    have hpow : (2 : ℚ) ^ max (e0 : ℤ) (e1 : ℤ) =
        (2 : ℚ) ^ (max e0 e1 - e1) * (2 : ℚ) ^ e1 := by
      rw [← zpow_natCast (2 : ℚ) (max e0 e1 - e1), ← zpow_natCast (2 : ℚ) e1,
        ← zpow_add₀ (by norm_num)]
      congr 1; omega
    rw [hpow, mul_assoc, h1]
    push_cast; ring

/-- `[MR25]` Prop. 4.5 (vertex-preserving): for any dyadic triangle `t` and permutation `σ`, there
exists a hat `hatTriangle i j m hj hm` (`j, m > 0`) and `Φ : DyadicAffineGroup` carrying
`t.points (σ v)` to `hatVertices i j m v` for each `v : Fin 3`. -/
theorem exists_hatTriangle_of_dyadicTriangle (t : DyadicTriangle) (σ : Equiv.Perm (Fin 3)) :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) (Φ : DyadicAffineGroup),
      (∀ v : Fin 3, Φ (t.points (σ v)) = hatVertices i j m v) ∧
      Φ '' dyadicTriangleSet t = dyadicTriangleSet (hatTriangle i j m hj hm) := by
  let p0 := t.points (σ 0)
  let p1 := t.points (σ 1)
  let p2 := t.points (σ 2)
  let d1 := p1 - p0
  let d2 := p2 - p0
  obtain ⟨e1, x1, y1, hx1, hy1⟩ := exists_common_twoPow_int d1
  obtain ⟨e2, x2, y2, hx2, hy2⟩ := exists_common_twoPow_int d2
  let e : ℤ := max e1 e2
  have hpow1 : ∃ s1 : ℕ, (e : ℤ) = e1 + s1 := by
    refine ⟨(e - e1).toNat, ?_⟩
    have : 0 ≤ e - e1 := sub_nonneg.mpr (le_max_left e1 e2)
    omega
  have hpow2 : ∃ s2 : ℕ, (e : ℤ) = e2 + s2 := by
    refine ⟨(e - e2).toNat, ?_⟩
    have : 0 ≤ e - e2 := sub_nonneg.mpr (le_max_right e1 e2)
    omega
  rcases hpow1 with ⟨s1, hs1⟩
  rcases hpow2 with ⟨s2, hs2⟩
  let a1 : ℤ := x1 * 2 ^ s1
  let b1 : ℤ := y1 * 2 ^ s1
  let a2 : ℤ := x2 * 2 ^ s2
  let b2 : ℤ := y2 * 2 ^ s2
  have ha1 : (Dyadic.twoPow e : Dyadic) * d1 0 = (a1 : Dyadic) := by
    rw [hs1, Dyadic.twoPow_add, Units.val_mul, mul_assoc, mul_left_comm, hx1, mul_comm,
      Dyadic.twoPow_natCast]
    push_cast [a1]; rfl
  have hb1 : (Dyadic.twoPow e : Dyadic) * d1 1 = (b1 : Dyadic) := by
    rw [hs1, Dyadic.twoPow_add, Units.val_mul, mul_assoc, mul_left_comm, hy1, mul_comm,
      Dyadic.twoPow_natCast]
    push_cast [b1]; rfl
  have ha2 : (Dyadic.twoPow e : Dyadic) * d2 0 = (a2 : Dyadic) := by
    rw [hs2, Dyadic.twoPow_add, Units.val_mul, mul_assoc, mul_left_comm, hx2, mul_comm,
      Dyadic.twoPow_natCast]
    push_cast [a2]; rfl
  have hb2 : (Dyadic.twoPow e : Dyadic) * d2 1 = (b2 : Dyadic) := by
    rw [hs2, Dyadic.twoPow_add, Units.val_mul, mul_assoc, mul_left_comm, hy2, mul_comm,
      Dyadic.twoPow_natCast]
    push_cast [b2]; rfl
  have hind : AffineIndependent Dyadic t.points := t.independent
  have hd2_ne : d2 ≠ 0 := sub_ne_zero.mpr (hind.injective.ne (σ.injective.ne (by decide)))
  have ha2b2_ne : a2 ≠ 0 ∨ b2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hd2_ne
    ext c
    fin_cases c
    · have hc : (Dyadic.twoPow e : Dyadic) * d2 0 = 0 := by rw [ha2, h.1, Int.cast_zero]
      exact (mul_eq_zero.mp hc).resolve_left (Dyadic.twoPow_pos e).ne'
    · have hc : (Dyadic.twoPow e : Dyadic) * d2 1 = 0 := by rw [hb2, h.2, Int.cast_zero]
      exact (mul_eq_zero.mp hc).resolve_left (Dyadic.twoPow_pos e).ne'
  let m : ℕ := Int.gcd a2 b2
  have hm_pos : 0 < m := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
    rintro ⟨h1, h2⟩
    exact ha2b2_ne.elim (· h1) (· h2)
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left a2 b2
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right a2 b2
  change a2 = (m : ℤ) * u at hu
  change b2 = (m : ℤ) * v at hv
  have hgcd_uv : Int.gcd u v = 1 := by
    have hmul' : m * Int.gcd u v = m * 1 := by
      have hg' : Int.gcd ((m : ℤ) * u) ((m : ℤ) * v) = m * Int.gcd u v := by
        simpa [Int.natAbs_mul] using Int.gcd_mul_left (m : ℤ) u v
      rw [← hu, ← hv] at hg'
      exact hg'.symm.trans (by simp [m])
    exact Nat.eq_of_mul_eq_mul_left hm_pos hmul'
  have hbez : u * Int.gcdA u v + v * Int.gcdB u v = 1 := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [hgcd_uv] at h
    simpa using h.symm
  let M0 : Matrix (Fin 2) (Fin 2) Dyadic :=
    mat2 (Int.gcdA u v : Dyadic) (-(v : Dyadic)) (Int.gcdB u v : Dyadic) (u : Dyadic)
  have hM0 : IsUnit M0.det := by
    rw [det_mat2]
    have h1 : (Int.gcdA u v : Dyadic) * (u : Dyadic) -
        (-(v : Dyadic)) * (Int.gcdB u v : Dyadic) = 1 := by
      exact_mod_cast (by linarith : Int.gcdA u v * u - (-v) * Int.gcdB u v = 1)
    rw [h1]
    exact isUnit_one
  let y1' : ℤ := -a1 * v + b1 * u
  have hy1'_ne : y1' ≠ 0 := by
    intro h0
    have hdet : a1 * b2 - b1 * a2 = 0 := by
      rw [hu, hv]
      calc
        a1 * ((m : ℤ) * v) - b1 * ((m : ℤ) * u) = -(m : ℤ) * (-a1 * v + b1 * u) := by ring
        _ = 0 := by
          have h0' : -a1 * v + b1 * u = 0 := h0
          rw [h0', mul_zero]
    have hdetD : d1 0 * d2 1 - d1 1 * d2 0 = 0 := by
      have hscale : ((Dyadic.twoPow e : Dyadic) * (Dyadic.twoPow e : Dyadic)) *
          (d1 0 * d2 1 - d1 1 * d2 0) = 0 := by
        calc
          ((Dyadic.twoPow e : Dyadic) * (Dyadic.twoPow e : Dyadic)) *
              (d1 0 * d2 1 - d1 1 * d2 0)
              = ((Dyadic.twoPow e : Dyadic) * d1 0) * ((Dyadic.twoPow e : Dyadic) * d2 1) -
                  ((Dyadic.twoPow e : Dyadic) * d1 1) * ((Dyadic.twoPow e : Dyadic) * d2 0) := by
                ring
          _ = ((a1 * b2 - b1 * a2 : ℤ) : Dyadic) := by rw [ha1, hb2, hb1, ha2]; push_cast; ring
          _ = 0 := by rw [hdet, Int.cast_zero]
      exact (mul_eq_zero.mp hscale).resolve_left
        (mul_ne_zero (Dyadic.twoPow_pos e).ne' (Dyadic.twoPow_pos e).ne')
    have hind0 := (affineIndependent_iff_linearIndependent_vsub Dyadic t.points (σ 0)).mp hind
    rw [Fintype.linearIndependent_iff] at hind0
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ σ 0}) =
        {⟨σ 1, h01.symm⟩, ⟨σ 2, h02.symm⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      have h3 : σ.symm x = 0 ∨ σ.symm x = 1 ∨ σ.symm x = 2 := by omega
      rcases h3 with h | h | h
      · exact absurd ((σ.apply_symm_apply x).symm.trans (congrArg σ h)) hx
      · exact Or.inl ((σ.apply_symm_apply x).symm.trans (congrArg σ h))
      · exact Or.inr ((σ.apply_symm_apply x).symm.trans (congrArg σ h))
    have hzero : ∀ (c1 c2 : Dyadic), c1 • d1 + c2 • d2 = 0 → c1 = 0 ∧ c2 = 0 := by
      intro c1 c2 hc
      let g : {x : Fin 3 // x ≠ σ 0} → Dyadic := fun x ↦
        if x.1 = σ 1 then c1 else if x.1 = σ 2 then c2 else 0
      have hsum : ∑ x : {x : Fin 3 // x ≠ σ 0}, g x • (t.points x.1 -ᵥ t.points (σ 0)) = 0 := by
        rw [hfin, Finset.sum_pair (fun h ↦ h12 (congrArg Subtype.val h))]
        simpa [g, h12.symm, d1, d2, p0, p1, p2, vsub_eq_sub] using hc
      have hcg := hind0 g hsum
      exact ⟨by simpa [g] using hcg ⟨σ 1, h01.symm⟩,
        by simpa [g, h12.symm] using hcg ⟨σ 2, h02.symm⟩⟩
    have hdep1 : d2 0 • d1 + (-d1 0) • d2 = 0 := by
      ext c; fin_cases c <;> simp <;> [ring; linear_combination -hdetD]
    obtain ⟨hd20, hd10⟩ := hzero (d2 0) (-d1 0) hdep1
    have hd10' : d1 0 = 0 := neg_eq_zero.mp hd10
    have hdep2 : d2 1 • d1 + (-d1 1) • d2 = 0 := by
      ext c; fin_cases c <;> simp [hd10', hd20]; ring
    obtain ⟨hd21, hd11⟩ := hzero (d2 1) (-d1 1) hdep2
    have hd2_zero : d2 = 0 := by ext c; fin_cases c <;> [exact hd20; exact hd21]
    exact hd2_ne hd2_zero
  let sgn : ℤ := if 0 < y1' then 1 else -1
  let j : ℕ := Int.natAbs y1'
  have hj_pos : 0 < j := Int.natAbs_pos.mpr hy1'_ne
  have hy1'_eq : y1' * sgn = (j : ℤ) := by
    dsimp [sgn, j]
    split_ifs with hp
    · rw [mul_one, Int.natAbs_of_nonneg hp.le]
    · have hn : y1' ≤ 0 := not_lt.mp hp
      rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos hn]
  let i : ℤ := a1 * Int.gcdA u v + b1 * Int.gcdB u v
  let sc : Dyadic := (Dyadic.twoPow e : Dyadic)
  let S : Matrix (Fin 2) (Fin 2) Dyadic := mat2 sc 0 0 sc
  have hS : IsUnit S.det := by
    rw [det_mat2, mul_zero, sub_zero]
    exact (Dyadic.twoPow e).isUnit.mul (Dyadic.twoPow e).isUnit
  let R : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 0 (sgn : Dyadic)
  have hR : IsUnit R.det := by
    rw [det_mat2]
    have hsgn : (sgn : Dyadic) = 1 ∨ (sgn : Dyadic) = -1 := by
      dsimp [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hsgn with hs | hs <;> simp [hs]
  let Φ : DyadicAffineGroup :=
    (((AffineEquiv.constVAdd Dyadic DyadicPlane (-p0)).trans (rowAffineEquiv S hS 0)).trans
      (rowAffineEquiv M0 hM0 0)).trans (rowAffineEquiv R hR 0)
  have hΦ_pts : ∀ v : Fin 3, Φ (t.points (σ v)) = hatVertices i j m v := by
    intro w
    fin_cases w
    · ext c
      fin_cases c <;> simp [Φ, p0, vadd_eq_add, hatVertices_zero]
    · dsimp
      change rowAffineEquiv R hR 0
          (rowAffineEquiv M0 hM0 0 (rowAffineEquiv S hS 0 (-p0 + p1))) =
        hatVertices i j m 1
      have hS1 : rowAffineEquiv S hS 0 (-p0 + p1) = ![(a1 : Dyadic), (b1 : Dyadic)] := by
        rw [neg_add_eq_sub, rowAffineEquiv_apply, vadd_eq_add, zero_add]
        have hd : d1 = ![d1 0, d1 1] := by ext c; fin_cases c <;> rfl
        change Matrix.vecMul d1 (mat2 sc 0 0 sc) = ![(a1 : Dyadic), (b1 : Dyadic)]
        rw [hd, vecMul_mat2]
        ext c; fin_cases c <;> [simpa [mul_comm, sc] using ha1; simpa [mul_comm, sc] using hb1]
      rw [hS1]
      simp only [rowAffineEquiv_apply, vadd_eq_add, zero_add, M0, R, vecMul_mat2, hatVertices_one]
      ext c
      fin_cases c
      · dsimp; simp [i]
      · dsimp; simp only [mul_zero, zero_add]
        have hy_cast : (a1 * -v + b1 * u) * sgn = (j : ℤ) := by
          dsimp [y1'] at hy1'_eq
          linarith [hy1'_eq]
        exact_mod_cast hy_cast
    · dsimp
      change rowAffineEquiv R hR 0
          (rowAffineEquiv M0 hM0 0 (rowAffineEquiv S hS 0 (-p0 + p2))) =
        hatVertices i j m 2
      have hS2 : rowAffineEquiv S hS 0 (-p0 + p2) = ![(a2 : Dyadic), (b2 : Dyadic)] := by
        rw [neg_add_eq_sub, rowAffineEquiv_apply, vadd_eq_add, zero_add]
        have hd : d2 = ![d2 0, d2 1] := by ext c; fin_cases c <;> rfl
        change Matrix.vecMul d2 (mat2 sc 0 0 sc) = ![(a2 : Dyadic), (b2 : Dyadic)]
        rw [hd, vecMul_mat2]
        ext c; fin_cases c <;> [simpa [mul_comm, sc] using ha2; simpa [mul_comm, sc] using hb2]
      rw [hS2]
      simp only [rowAffineEquiv_apply, vadd_eq_add, zero_add, M0, R, vecMul_mat2, hatVertices_two]
      ext c
      fin_cases c
      · dsimp
        simp only [hu, hv, Int.cast_mul, mul_zero, add_zero, mul_one]
        calc
          ((m : Dyadic) * (u : Dyadic)) * (Int.gcdA u v : Dyadic) +
              ((m : Dyadic) * (v : Dyadic)) * (Int.gcdB u v : Dyadic)
              = (m : Dyadic) * ((u : Dyadic) * (Int.gcdA u v : Dyadic) +
                  (v : Dyadic) * (Int.gcdB u v : Dyadic)) := by ring
          _ = (m : Dyadic) * 1 := by congr 1; exact_mod_cast hbez
          _ = (m : Dyadic) := mul_one _
      · dsimp
        simp only [hu, hv, Int.cast_mul, mul_zero, zero_add]
        ring
  have hΦ_pts' : ∀ w : Fin 3,
      Φ (t.points w) = (hatTriangle i j m hj_pos hm_pos).points (σ.symm w) := by
    intro w
    simpa [hatTriangle_points] using hΦ_pts (σ.symm w)
  exact ⟨i, j, m, hj_pos, hm_pos, Φ, hΦ_pts,
    dyadicTriangleSet_image_eq_of_map_points Φ t (hatTriangle i j m hj_pos hm_pos) σ.symm hΦ_pts'⟩

/-- `[MR25]` / Figure 1: every dyadic triangle is isomorphic via `DyadicAffineGroup` to a pointed
triangle `pointedTriangle i j m n hdet` with non-negative integer coordinates `i, j, m, n : ℕ`. -/
theorem exists_pointedTriangle_of_dyadicTriangle (t : DyadicTriangle) (σ : Equiv.Perm (Fin 3)) :
    ∃ (i j m n : ℕ) (hdet : (i : ℤ) * n ≠ (j : ℤ) * m) (Φ : DyadicAffineGroup),
      (∀ v : Fin 3, Φ (t.points (σ v)) = pointedVertices i j m n v) ∧
      Φ '' dyadicTriangleSet t = dyadicTriangleSet (pointedTriangle i j m n hdet) := by
  obtain ⟨i', j, m, hj, hm, Φ₁, hΦ₁_pts, _⟩ := exists_hatTriangle_of_dyadicTriangle t σ
  let s : ℕ := (-i').toNat
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 0 (s : Dyadic) 1
  have hM : IsUnit M.det := by rw [det_mat2]; simp
  let Φ₂ : DyadicAffineGroup := rowAffineEquiv M hM 0
  let Φ : DyadicAffineGroup := Φ₁.trans Φ₂
  let i : ℕ := (i' + (s : ℤ) * (j : ℤ)).toNat
  have hi_nonneg : 0 ≤ i' + (s : ℤ) * (j : ℤ) := by
    have hj1 : (1 : ℤ) ≤ j := by omega
    dsimp [s]
    nlinarith [Int.self_le_toNat (-i')]
  have hi_cast : (i : ℤ) = i' + (s : ℤ) * (j : ℤ) := Int.toNat_of_nonneg hi_nonneg
  have hdet : (i : ℤ) * (0 : ℕ) ≠ (j : ℤ) * m := by
    have hj0 : (j : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hj.ne'
    have hm0 : (m : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hm.ne'
    simpa [mul_zero] using (mul_ne_zero hj0 hm0).symm
  have hΦ_pts : ∀ v : Fin 3, Φ (t.points (σ v)) = pointedVertices i j m 0 v := by
    intro v
    change Φ₂ (Φ₁ (t.points (σ v))) = pointedVertices i j m 0 v
    rw [hΦ₁_pts v]
    fin_cases v
    · change Φ₂ (hatVertices i' j m 0) = pointedVertices i j m 0 0
      simp [Φ₂, M, hatVertices_zero, pointedVertices_zero]
    · change Φ₂ (hatVertices i' j m 1) = pointedVertices i j m 0 1
      simp only [Φ₂, rowAffineEquiv_apply, vadd_eq_add, zero_add, M, hatVertices_one, vecMul_mat2,
        pointedVertices_one]
      ext c; fin_cases c
      · dsimp; exact_mod_cast (by linarith [hi_cast] : i' * 1 + (j : ℤ) * (s : ℤ) = (i : ℤ))
      · dsimp; ring
    · change Φ₂ (hatVertices i' j m 2) = pointedVertices i j m 0 2
      simp [Φ₂, M, hatVertices_two, pointedVertices_two]
  have hΦ_pts' : ∀ w : Fin 3, Φ (t.points w) =
      (pointedTriangle i j m 0 hdet).points (σ.symm w) := by
    intro w
    simpa [pointedTriangle_points] using hΦ_pts (σ.symm w)
  exact ⟨i, j, m, 0, hdet, Φ, hΦ_pts,
    dyadicTriangleSet_image_eq_of_map_points Φ t (pointedTriangle i j m 0 hdet) σ.symm hΦ_pts'⟩

/-! ### 2. Parity Reduction (`[MR25]` Prop. 4.11) and Flip `κ` -/

/-- `[MR25]` Prop. 4.11: every hat `hatTriangle i' j' m' hj' hm'` is isomorphic via
`DyadicAffineGroup` (fixing `(0,0)` and preserving vertex order `A, B, C`) to a representative hat
`hatTriangle i j m hj hm` with `IsRepParams i j m`. -/
theorem exists_repHat_of_hatTriangle (i' : ℤ) {j' m' : ℕ} (hj' : 0 < j') (hm' : 0 < m') :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsRepParams i j m ∧
      ∃ Φ : DyadicAffineGroup,
        (∀ v : Fin 3, Φ (hatVertices i' j' m' v) = hatVertices i j m v) ∧
        Φ '' dyadicTriangleSet (hatTriangle i' j' m' hj' hm') =
          dyadicTriangleSet (hatTriangle i j m hj hm) := by
  obtain ⟨b, j, hj_pos, hj_odd, hj'_eq⟩ := exists_odd_part_pos j' hj'
  obtain ⟨a, m, hm_pos, hm_odd, hm'_eq⟩ := exists_odd_part_pos m' hm'
  have hjZ : Odd (j : ℤ) := by rcases hj_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  have hcop : Int.gcd (j : ℤ) ((2 : ℤ) ^ (a + 1)) = 1 := by
    have hodd' : IsCoprime (j : ℤ) 2 := by
      rcases hjZ with ⟨r, hr⟩
      exact ⟨1, -r, by linarith⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp (hodd'.pow_right)
  have hbez := Int.gcd_eq_gcd_ab (j : ℤ) ((2 : ℤ) ^ (a + 1))
  rw [hcop, Int.ofNat_one] at hbez
  let u : ℤ := Int.gcdA (j : ℤ) ((2 : ℤ) ^ (a + 1))
  let w : ℤ := Int.gcdB (j : ℤ) ((2 : ℤ) ^ (a + 1))
  let c₀ : ℤ := (2 ^ a - i') * u
  let i : ℤ := 1 - 2 * (2 ^ a - i') * w
  have hi_odd : Odd i := ⟨-(2 ^ a - i') * w, by dsimp [i]; ring⟩
  have hij_eq : i' + (j : ℤ) * c₀ = (2 : ℤ) ^ a * i := by
    have huw : (j : ℤ) * u = 1 - (2 : ℤ) ^ (a + 1) * w := by linarith [hbez]
    calc
      i' + (j : ℤ) * c₀ = i' + (2 ^ a - i') * ((j : ℤ) * u) := by dsimp [c₀]; ring
      _ = i' + (2 ^ a - i') * (1 - (2 : ℤ) ^ (a + 1) * w) := by rw [huw]
      _ = (2 : ℤ) ^ a * (1 - 2 * (2 ^ a - i') * w) := by
          rw [pow_succ]; ring
      _ = (2 : ℤ) ^ a * i := rfl
  let M : Matrix (Fin 2) (Fin 2) Dyadic :=
    mat2 (Dyadic.twoPow (-(a : ℤ)) : Dyadic) 0
      ((c₀ : Dyadic) * (Dyadic.twoPow (-((a + b : ℕ) : ℤ)) : Dyadic))
      (Dyadic.twoPow (-(b : ℤ)) : Dyadic)
  have hM : IsUnit M.det := by
    rw [det_mat2, zero_mul, sub_zero]
    exact (Dyadic.twoPow (-(a : ℤ))).isUnit.mul (Dyadic.twoPow (-(b : ℤ))).isUnit
  let Φ : DyadicAffineGroup := rowAffineEquiv M hM 0
  have ha_mul : ((2 : Dyadic) ^ a) * (Dyadic.twoPow (-(a : ℤ)) : Dyadic) = 1 := by
    apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, Dyadic.toRat_twoPow,
      ← zpow_natCast (2 : ℚ) a, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero,
      Dyadic.toRat_one]
  have hb_mul : ((2 : Dyadic) ^ b) * (Dyadic.twoPow (-(b : ℤ)) : Dyadic) = 1 := by
    apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat, Dyadic.toRat_twoPow,
      ← zpow_natCast (2 : ℚ) b, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero,
      Dyadic.toRat_one]
  have hΦ_pts : ∀ v : Fin 3, Φ (hatVertices i' j' m' v) = hatVertices i j m v := by
    intro v
    fin_cases v
    · change Φ (hatVertices i' j' m' 0) = hatVertices i j m 0
      simp [Φ, rowAffineEquiv_apply, hatVertices_zero, M, vecMul_mat2]
    · change Φ (hatVertices i' j' m' 1) = hatVertices i j m 1
      simp only [Φ, rowAffineEquiv_apply, vadd_eq_add, zero_add, M, hatVertices_one, vecMul_mat2]
      ext c
      fin_cases c
      · dsimp
        rw [hj'_eq]
        push_cast
        apply Dyadic.ext
        simp only [Dyadic.toRat_add, Dyadic.toRat_mul, Dyadic.toRat_pow, Dyadic.toRat_ofNat,
          Dyadic.toRat_intCast, Dyadic.toRat_natCast, Dyadic.toRat_twoPow]
        have hpow : (2 : ℚ) ^ (-((a : ℤ) + (b : ℤ))) =
            (2 : ℚ) ^ (-(a : ℤ)) * (2 : ℚ) ^ (-(b : ℤ)) := by
          rw [neg_add, zpow_add₀ (by norm_num)]
        rw [hpow]
        have h2b : (2 : ℚ) ^ b * (2 : ℚ) ^ (-(b : ℤ)) = 1 := by
          rw [← zpow_natCast (2 : ℚ) b, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
        have h2a : (2 : ℚ) ^ a * (2 : ℚ) ^ (-(a : ℤ)) = 1 := by
          rw [← zpow_natCast (2 : ℚ) a, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
        have hrat : (i' : ℚ) + (j : ℚ) * (c₀ : ℚ) = (2 : ℚ) ^ a * (i : ℚ) := by
          exact_mod_cast hij_eq
        calc
          (i' : ℚ) * (2 : ℚ) ^ (-(a : ℤ)) +
              (2 : ℚ) ^ b * (j : ℚ) * ((c₀ : ℚ) * ((2 : ℚ) ^ (-(a : ℤ)) * (2 : ℚ) ^ (-(b : ℤ))))
              = (i' : ℚ) * (2 : ℚ) ^ (-(a : ℤ)) +
                  ((2 : ℚ) ^ b * (2 : ℚ) ^ (-(b : ℤ))) *
                    (((j : ℚ) * (c₀ : ℚ)) * (2 : ℚ) ^ (-(a : ℤ))) := by ring
          _ = ((i' : ℚ) + (j : ℚ) * (c₀ : ℚ)) * (2 : ℚ) ^ (-(a : ℤ)) := by rw [h2b, one_mul]; ring
          _ = ((2 : ℚ) ^ a * (2 : ℚ) ^ (-(a : ℤ))) * (i : ℚ) := by rw [hrat]; ring
          _ = (i : ℚ) := by rw [h2a, one_mul]
      · dsimp
        rw [mul_zero, zero_add, hj'_eq]
        push_cast
        rw [mul_right_comm, hb_mul, one_mul]
    · change Φ (hatVertices i' j' m' 2) = hatVertices i j m 2
      simp only [Φ, rowAffineEquiv_apply, vadd_eq_add, zero_add, M, hatVertices_two, vecMul_mat2]
      ext c
      fin_cases c
      · dsimp
        rw [zero_mul, add_zero, hm'_eq]
        push_cast
        rw [mul_right_comm, ha_mul, one_mul]
      · dsimp; ring
  have hrep : IsRepParams i j m := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨hi_odd, hj_pos, hm_pos, hj_odd, hm_odd⟩
  exact ⟨i, j, m, hj_pos, hm_pos, hrep, Φ, hΦ_pts,
    dyadicTriangleSet_image_eq_of_map_points Φ (hatTriangle i' j' m' hj' hm')
      (hatTriangle i j m hj_pos hm_pos) 1 (fun v ↦ by simpa [hatTriangle_points] using hΦ_pts v)⟩

/-- The orientation-reversing isomorphism $\kappa : \overline{T}_{i,j,m} \to \overline{T}_{m-i,j,m}$
given by $(x, y) \mapsto (m - x, y)$ (Section 6, L915–917). -/
noncomputable def kappaAffine (m : ℕ) : DyadicAffineGroup :=
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (-1) 0 0 1
  have hM : IsUnit M.det := by
    rw [det_mat2]
    norm_num
  rowAffineEquiv M hM ![(m : Dyadic), 0]

@[simp, grind =]
theorem kappaAffine_apply (m : ℕ) (x : DyadicPlane) :
    kappaAffine m x = ![(m : Dyadic) - x 0, x 1] := by
  dsimp [kappaAffine]
  rw [rowAffineEquiv_apply, vadd_eq_add]
  have hx : x = ![x 0, x 1] := by ext c; fin_cases c <;> rfl
  conv_lhs => rw [hx, vecMul_mat2]
  ext c; fin_cases c <;> dsimp <;> ring

/-- Isomorphism $\kappa : \overline{T}_{i,j,m} \simeq \overline{T}_{m-i,j,m}$ mapping
`A ↦ C'`, `B ↦ B'`, `C ↦ A'` (L915–917). -/
noncomputable def kappaIso (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m) :
    CBModeIso (convex_dyadicTriangleSet (hatTriangle i j m hj hm))
      (convex_dyadicTriangleSet (hatTriangle ((m : ℤ) - i) j m hj hm)) :=
  cbModeIsoOfAffine _ _ (kappaAffine m)
    (dyadicTriangleSet_image_eq_of_map_points (kappaAffine m)
      (hatTriangle i j m hj hm) (hatTriangle ((m : ℤ) - i) j m hj hm) (Equiv.swap 0 2) (fun v ↦ by
        rw [hatTriangle_points, hatTriangle_points]
        fin_cases v
        · change kappaAffine m (hatVertices i j m 0) = hatVertices ((m : ℤ) - i) j m 2
          simp [hatVertices_zero, hatVertices_two]
        · change kappaAffine m (hatVertices i j m 1) = hatVertices ((m : ℤ) - i) j m 1
          simp [hatVertices_one]
        · change kappaAffine m (hatVertices i j m 2) = hatVertices ((m : ℤ) - i) j m 0
          simp [hatVertices_two, hatVertices_zero]))

@[simp, grind =]
theorem kappaIso_coe (i : ℤ) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (x : dyadicTriangleSet (hatTriangle i j m hj hm)) :
    (kappaIso i hj hm x).1 = kappaAffine m x.1 := by
  dsimp [kappaIso]
  rw [cbModeIsoOfAffine_coe]

/-- `[MR25]` Prop. 4.11 / Proposition 6.2 `(c)`: every hat `hatTriangle i' j' m'` is isomorphic via
`DyadicAffineGroup` to an even representative hat `hatTriangle i j m` (`IsEvenRepParams i j m`). -/
theorem exists_evenRepHat_of_hatTriangle (i' : ℤ) {j' m' : ℕ} (hj' : 0 < j') (hm' : 0 < m') :
    ∃ (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m), IsEvenRepParams i j m ∧
      ∃ Φ : DyadicAffineGroup,
        Φ '' dyadicTriangleSet (hatTriangle i' j' m' hj' hm') =
          dyadicTriangleSet (hatTriangle i j m hj hm) := by
  obtain ⟨i₁, j, m, hj_pos, hm_pos, hrep, Φ, _, hΦ_im⟩ :=
    exists_repHat_of_hatTriangle i' hj' hm'
  rw [isRepParams_iff, isAlmostRepParams_iff] at hrep
  rcases hrep with ⟨hi₁_odd, _, _, hj_odd, hm_odd⟩
  have hmZ : Odd (m : ℤ) := by rcases hm_odd with ⟨r, rfl⟩; exact ⟨r, by push_cast; ring⟩
  have heven : Even ((m : ℤ) - i₁) := hmZ.sub_odd hi₁_odd
  refine ⟨(m : ℤ) - i₁, j, m, hj_pos, hm_pos, ?_, Φ.trans (kappaAffine m), ?_⟩
  · rw [isEvenRepParams_iff, isAlmostRepParams_iff]
    exact ⟨heven, hj_pos, hm_pos, hj_odd, hm_odd⟩
  · rw [AffineEquiv.coe_trans, Set.image_comp, hΦ_im]
    exact dyadicTriangleSet_image_eq_of_map_points (kappaAffine m)
      (hatTriangle i₁ j m hj_pos hm_pos) (hatTriangle ((m : ℤ) - i₁) j m hj_pos hm_pos)
      (Equiv.swap 0 2) (fun v ↦ by
        rw [hatTriangle_points, hatTriangle_points]
        fin_cases v
        · change kappaAffine m (hatVertices i₁ j m 0) = hatVertices ((m : ℤ) - i₁) j m 2
          simp [hatVertices_zero, hatVertices_two]
        · change kappaAffine m (hatVertices i₁ j m 1) = hatVertices ((m : ℤ) - i₁) j m 1
          simp [hatVertices_one]
        · change kappaAffine m (hatVertices i₁ j m 2) = hatVertices ((m : ℤ) - i₁) j m 0
          simp [hatVertices_two, hatVertices_zero])

/-! ### 3. Eq. `(4.1)` (`[MMR19a]` Prop. 1.8) and Boundary Type Factorization -/

/-- Forward direction of Eq. `(4.1)` (`[MMR19a]` Prop. 1.8): the boundary type `(r, s, u)` of any
dyadic triangle satisfies `gcd(r, s) = gcd(s, u) = gcd(r, u)`. -/
theorem boundaryType_gcd_eq (t : DyadicTriangle) :
    let (r, s, u) := boundaryType t
    r.gcd s = s.gcd u ∧ s.gcd u = r.gcd u := by
  obtain ⟨i', j', m', hj', hm', Φ₁, _, hΦ₁_im⟩ := exists_hatTriangle_of_dyadicTriangle t 1
  obtain ⟨i, j, m, hj, hm, hrep, Φ₂, _, hΦ₂_im⟩ := exists_repHat_of_hatTriangle i' hj' hm'
  let Φ := Φ₁.trans Φ₂
  have hΦ_im : Φ '' dyadicTriangleSet t = dyadicTriangleSet (hatTriangle i j m hj hm) := by
    rw [AffineEquiv.coe_trans, Set.image_comp, hΦ₁_im, hΦ₂_im]
  let φ := cbModeIsoOfAffine (convex_dyadicTriangleSet t)
    (convex_dyadicTriangleSet (hatTriangle i j m hj hm)) Φ hΦ_im
  have heq := boundaryType_cbModeIso_equalOrOpp φ
  rw [isRepParams_iff, isAlmostRepParams_iff] at hrep
  rw [boundaryType_hatTriangle i hj hm hrep.2.2.2.1 hrep.2.2.2.2] at heq
  have hhat_eq1 : (Int.gcd i j).gcd (Int.gcd ((m : ℤ) - i) j) = (Int.gcd i j).gcd m := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd1 : ((Int.gcd i j).gcd (Int.gcd ((m : ℤ) - i) j) : ℤ) ∣ i :=
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left i j)
      have hd2 : ((Int.gcd i j).gcd (Int.gcd ((m : ℤ) - i) j) : ℤ) ∣ (m : ℤ) - i :=
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_left ((m : ℤ) - i) j)
      exact Int.ofNat_dvd.mp (by simpa using dvd_add hd2 hd1)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hdi : ((Int.gcd i j).gcd m : ℤ) ∣ i :=
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left i j)
      have hdj : (Int.gcd i j).gcd m ∣ j := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have hdm : ((Int.gcd i j).gcd m : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_gcd (dvd_sub hdm hdi) (Int.ofNat_dvd.mpr hdj)
  have hhat_eq2 : (Int.gcd ((m : ℤ) - i) j).gcd m = (Int.gcd i j).gcd m := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hd_mi : ((Int.gcd ((m : ℤ) - i) j).gcd m : ℤ) ∣ (m : ℤ) - i :=
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left ((m : ℤ) - i) j)
      have hdj : (Int.gcd ((m : ℤ) - i) j).gcd m ∣ j :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have hdm : ((Int.gcd ((m : ℤ) - i) j).gcd m : ℤ) ∣ (m : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_gcd (by simpa using dvd_sub hdm hd_mi) (Int.ofNat_dvd.mpr hdj)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hdi : ((Int.gcd i j).gcd m : ℤ) ∣ i :=
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left i j)
      have hdj : (Int.gcd i j).gcd m ∣ j := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
      have hdm : ((Int.gcd i j).gcd m : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Int.dvd_gcd (dvd_sub hdm hdi) (Int.ofNat_dvd.mpr hdj)
  have hhat : Nat.gcd (Int.gcd i j) (Int.gcd ((m : ℤ) - i) j) =
        Nat.gcd (Int.gcd ((m : ℤ) - i) j) m ∧
      Nat.gcd (Int.gcd ((m : ℤ) - i) j) m = Nat.gcd (Int.gcd i j) m :=
    ⟨hhat_eq1.trans hhat_eq2.symm, hhat_eq2⟩
  have hsymm : ∀ x y z : ℕ, Nat.gcd x y = Nat.gcd y z ∧ Nat.gcd y z = Nat.gcd x z →
      ∀ p : ℕ × ℕ × ℕ, EqualOrOppTriple p (x, y, z) →
        Nat.gcd p.1 p.2.1 = Nat.gcd p.2.1 p.2.2 ∧ Nat.gcd p.2.1 p.2.2 = Nat.gcd p.1 p.2.2 := by
    intro x y z ⟨h1, h2⟩ p hp
    have h13 : Nat.gcd x y = Nat.gcd x z := h1.trans h2
    rw [equalOrOppTriple_iff, cyclicTripleEq_iff, cyclicTripleEq_iff] at hp
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only
    · exact ⟨h1, h2⟩
    · exact ⟨h2.trans (Nat.gcd_comm x z),
        (Nat.gcd_comm z x).trans (h13.symm.trans (Nat.gcd_comm x y))⟩
    · exact ⟨(Nat.gcd_comm z x).trans h13.symm, h1.trans (Nat.gcd_comm y z)⟩
    · exact ⟨h2.symm.trans (Nat.gcd_comm y z), (Nat.gcd_comm z y).trans h1.symm⟩
    · exact ⟨(Nat.gcd_comm z y).trans (h1.symm.trans (Nat.gcd_comm x y)),
        (Nat.gcd_comm y x).trans (h13.trans (Nat.gcd_comm x z))⟩
    · exact ⟨(Nat.gcd_comm y x).trans h13, h2.symm⟩
  have hres := hsymm _ _ _ hhat (boundaryType t) heq
  simpa using hres

/-- Converse of Eq. `(4.1)` (`[MMR19a]` Prop. 1.8): every triple `(r, s, u)` of positive odd
integers satisfying `gcd(r, s) = gcd(s, u) = gcd(r, u)` is realized as
`boundaryType (hatTriangle i j u)` for some representative hat `IsRepParams i j u`. -/
theorem exists_repHat_with_boundaryType {r s u : ℕ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u)
    (hr_odd : Odd r) (hs_odd : Odd s) (hu_odd : Odd u)
    (hgcd : r.gcd s = s.gcd u ∧ s.gcd u = r.gcd u) :
    ∃ (i : ℤ) (j : ℕ) (hj : 0 < j), IsRepParams i j u ∧
      boundaryType (hatTriangle i j u hj hu) = (r, s, u) := by
  let g : ℕ := r.gcd s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hg_odd : Odd g := hr_odd.of_dvd_nat (Nat.gcd_dvd_left r s)
  have hgr : g ∣ r := Nat.gcd_dvd_left r s
  have hgs : g ∣ s := Nat.gcd_dvd_right r s
  have hgu : g ∣ u := by rw [show g = s.gcd u from hgcd.1]; exact Nat.gcd_dvd_right s u
  rcases hgr with ⟨r', hr'⟩
  rcases hgs with ⟨s', hs'⟩
  rcases hgu with ⟨u', hu'⟩
  have hr'_pos : 0 < r' := Nat.pos_of_mul_pos_left (hr' ▸ hr)
  have hs'_pos : 0 < s' := Nat.pos_of_mul_pos_left (hs' ▸ hs)
  have hu'_pos : 0 < u' := Nat.pos_of_mul_pos_left (hu' ▸ hu)
  have hr'_odd : Odd r' := by
    rw [hr'] at hr_odd; exact (Nat.odd_mul.mp hr_odd).2
  have hs'_odd : Odd s' := by
    rw [hs'] at hs_odd; exact (Nat.odd_mul.mp hs_odd).2
  have hcop_rs : Nat.gcd r' s' = 1 := by
    have hmul : g * Nat.gcd r' s' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hr', ← hs', mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop_su : Nat.gcd s' u' = 1 := by
    have hmul : g * Nat.gcd s' u' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hs', ← hu', ← hgcd.1, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop_ru : Nat.gcd r' u' = 1 := by
    have hmul : g * Nat.gcd r' u' = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hr', ← hu', ← hgcd.1.trans hgcd.2, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hbez := Int.gcd_eq_gcd_ab (r' : ℤ) (s' : ℤ)
  have hgcdZ : Int.gcd (r' : ℤ) (s' : ℤ) = 1 := by simpa using hcop_rs
  rw [hgcdZ, Int.ofNat_one] at hbez
  let p : ℤ := Int.gcdA (r' : ℤ) (s' : ℤ)
  let q : ℤ := Int.gcdB (r' : ℤ) (s' : ℤ)
  let a₀ : ℤ := (r' : ℤ) * p * (u' : ℤ)
  have ha₀_cop : IsCoprime ((p * (u' : ℤ)) : ℤ) (s' : ℤ) := by
    have hp : IsCoprime p (s' : ℤ) := ⟨(r' : ℤ), q, by linarith [hbez]⟩
    have hu'Z : IsCoprime (u' : ℤ) (s' : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; simpa using hcop_su)
    exact hp.mul_left hu'Z
  have ha₀_gcd : Int.gcd a₀ ((r' : ℤ) * (s' : ℤ)) = r' := by
    have h1 : a₀ = (r' : ℤ) * (p * (u' : ℤ)) := by dsimp [a₀]; ring
    rw [h1, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp ha₀_cop, Int.natAbs_natCast,
      mul_one]
  have hsub_eq : (u' : ℤ) - a₀ = (s' : ℤ) * ((u' : ℤ) * q) := by
    have h1 : 1 - (r' : ℤ) * p = (s' : ℤ) * q := by linarith [hbez]
    calc
      (u' : ℤ) - a₀ = (u' : ℤ) * (1 - (r' : ℤ) * p) := by dsimp [a₀]; ring
      _ = (u' : ℤ) * ((s' : ℤ) * q) := by rw [h1]
      _ = (s' : ℤ) * ((u' : ℤ) * q) := by ring
  have hsub_cop : IsCoprime ((u' : ℤ) * q) (r' : ℤ) := by
    have hq : IsCoprime q (r' : ℤ) := ⟨(s' : ℤ), p, by linarith [hbez]⟩
    have hu'Z : IsCoprime (u' : ℤ) (r' : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; simpa using hcop_ru)
    exact hu'Z.mul_left hq
  have hsub_gcd : Int.gcd ((u' : ℤ) - a₀) ((r' : ℤ) * (s' : ℤ)) = s' := by
    rw [hsub_eq, mul_comm (r' : ℤ) (s' : ℤ), Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.mp hsub_cop, Int.natAbs_natCast, mul_one]
  let j : ℕ := g * r' * s'
  have hj_pos : 0 < j := mul_pos (mul_pos hg_pos hr'_pos) hs'_pos
  have hj_odd : Odd j := (hg_odd.mul hr'_odd).mul hs'_odd
  let i₀ : ℤ := (g : ℤ) * a₀
  let i : ℤ := if Odd i₀ then i₀ else i₀ + (j : ℤ)
  have hjZ : Odd (j : ℤ) := by
    rcases hj_odd with ⟨t, ht⟩
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  have hi_odd : Odd i := by
    dsimp [i]
    split_ifs with ho
    · exact ho
    · exact (Int.not_odd_iff_even.mp ho).add_odd hjZ
  have hj_cast : (j : ℤ) = (g : ℤ) * ((r' : ℤ) * (s' : ℤ)) := by
    exact_mod_cast mul_assoc g r' s'
  have hgi : Int.gcd i (j : ℤ) = r := by
    have hi₀_gcd : Int.gcd i₀ (j : ℤ) = r := by
      dsimp [i₀]
      rw [hj_cast, Int.gcd_mul_left, ha₀_gcd, Int.natAbs_natCast, ← hr']
    dsimp [i]
    split_ifs
    · exact hi₀_gcd
    · rw [Int.gcd_add_self_left]; exact hi₀_gcd
  have hgmi : Int.gcd ((u : ℤ) - i) (j : ℤ) = s := by
    have hmi₀ : (u : ℤ) - i₀ = (g : ℤ) * ((u' : ℤ) - a₀) := by
      rw [hu']; dsimp [i₀]; ring
    have hmi₀_gcd : Int.gcd ((u : ℤ) - i₀) (j : ℤ) = s := by
      rw [hmi₀, hj_cast, Int.gcd_mul_left, hsub_gcd, Int.natAbs_natCast, ← hs']
    dsimp [i]
    split_ifs
    · exact hmi₀_gcd
    · rw [show (u : ℤ) - (i₀ + (j : ℤ)) = (u : ℤ) - i₀ - (j : ℤ) by ring,
        Int.gcd_comm, Int.gcd_sub_self_right, Int.gcd_comm]
      exact hmi₀_gcd
  have hrep : IsRepParams i j u := by
    rw [isRepParams_iff, isAlmostRepParams_iff]
    exact ⟨hi_odd, hj_pos, hu, hj_odd, hu_odd⟩
  refine ⟨i, j, hj_pos, hrep, ?_⟩
  rw [boundaryType_hatTriangle i hj_pos hu hj_odd hu_odd, hgi, hgmi]

/-- Boundary-type factorization for representative hats (Section 4, L324–327): if
`boundaryType (hatTriangle i j m) = (r, s, m)` with `i, j, m` odd, then `i = a * r`,
`j = b * r = c * s`, and `s ∣ m - i` for odd integers `a, b, c` with `IsCoprime a b`. -/
theorem repHat_boundaryType_factorization {i : ℤ} {j m : ℕ} (hrep : IsRepParams i j m) :
    let (r, s, _) := boundaryType (hatTriangle i j m
      ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep).2).1
      ((isAlmostRepParams_iff _ _).mp ((isRepParams_iff _ _ _).mp hrep).2).2.1)
    (r : ℤ) ∣ i ∧ r ∣ j ∧ s ∣ j ∧ (s : ℤ) ∣ (m : ℤ) - i ∧
      ∃ a b c : ℤ, Odd a ∧ Odd b ∧ Odd c ∧ IsCoprime a b ∧
        i = a * r ∧ (j : ℤ) = b * r ∧ (j : ℤ) = c * s := by
  rw [isRepParams_iff, isAlmostRepParams_iff] at hrep
  rcases hrep with ⟨hi_odd, hj_pos, hm_pos, hj_odd, hm_odd⟩
  rw [boundaryType_hatTriangle i hj_pos hm_pos hj_odd hm_odd]
  dsimp only
  let r := Int.gcd i j
  let s := Int.gcd ((m : ℤ) - i) j
  have hr_i : (r : ℤ) ∣ i := Int.gcd_dvd_left i j
  have hr_jℤ : (r : ℤ) ∣ (j : ℤ) := Int.gcd_dvd_right i j
  have hr_j : r ∣ j := Int.ofNat_dvd.mp hr_jℤ
  have hs_mi : (s : ℤ) ∣ (m : ℤ) - i := Int.gcd_dvd_left ((m : ℤ) - i) j
  have hs_jℤ : (s : ℤ) ∣ (j : ℤ) := Int.gcd_dvd_right ((m : ℤ) - i) j
  have hs_j : s ∣ j := Int.ofNat_dvd.mp hs_jℤ
  rcases hr_i with ⟨a, ha⟩
  rcases hr_jℤ with ⟨b, hb⟩
  rcases hs_jℤ with ⟨c, hc⟩
  have hjZ : Odd (j : ℤ) := by rcases hj_odd with ⟨t, rfl⟩; exact ⟨t, by push_cast; ring⟩
  have ha_odd : Odd a := by
    rw [ha] at hi_odd; exact (Int.odd_mul.mp hi_odd).2
  have hb_odd : Odd b := by
    rw [hb] at hjZ; exact (Int.odd_mul.mp hjZ).2
  have hc_odd : Odd c := by
    rw [hc] at hjZ; exact (Int.odd_mul.mp hjZ).2
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦
    hj_pos.ne' (Nat.zero_dvd.mp (hr0 ▸ hr_j))
  have hcop : IsCoprime a b := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have hmul : r * Int.gcd a b = r * 1 := by
      have hg' : Int.gcd ((r : ℤ) * a) ((r : ℤ) * b) = r * Int.gcd a b := by
        simpa [Int.natAbs_mul] using Int.gcd_mul_left (r : ℤ) a b
      rw [← ha, ← hb] at hg'
      exact hg'.symm.trans (by simp [r])
    exact Nat.eq_of_mul_eq_mul_left hr_pos hmul
  refine ⟨Int.gcd_dvd_left i j, hr_j, hs_j, hs_mi, a, b, c, ha_odd, hb_odd, hc_odd, hcop,
    by linarith [ha], by linarith [hb], by linarith [hc]⟩

/-! ### 4. Area Scaling and Invariance for Almost Representative Hats -/

private lemma abs_det_perm (p : Fin 3 → DyadicPlane) (σ : Equiv.Perm (Fin 3)) :
    |((p (σ 1) 0 - p (σ 0) 0) * (p (σ 2) 1 - p (σ 0) 1) -
      (p (σ 1) 1 - p (σ 0) 1) * (p (σ 2) 0 - p (σ 0) 0)).toReal| =
      |((p 1 0 - p 0 0) * (p 2 1 - p 0 1) -
        (p 1 1 - p 0 1) * (p 2 0 - p 0 0)).toReal| := by
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hne20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  have hcases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> tauto
  rcases hcases (σ 0) with h0 | h0 | h0 <;>
    rcases hcases (σ 1) with h1 | h1 | h1 <;>
    rcases hcases (σ 2) with h2 | h2 | h2
  all_goals
    try (exfalso; exact hne01 (h0.trans h1.symm))
    try (exfalso; exact hne12 (h1.trans h2.symm))
    try (exfalso; exact hne20 (h2.trans h0.symm))
  · rw [h0, h1, h2]
  · rw [h0, h1, h2, show ((p 2 0 - p 0 0) * (p 1 1 - p 0 1) -
        (p 2 1 - p 0 1) * (p 1 0 - p 0 0)) =
        -((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) by ring,
      Dyadic.toReal_neg, abs_neg]
  · rw [h0, h1, h2, show ((p 0 0 - p 1 0) * (p 2 1 - p 1 1) -
        (p 0 1 - p 1 1) * (p 2 0 - p 1 0)) =
        -((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) by ring,
      Dyadic.toReal_neg, abs_neg]
  · rw [h0, h1, h2, show ((p 2 0 - p 1 0) * (p 0 1 - p 1 1) -
        (p 2 1 - p 1 1) * (p 0 0 - p 1 0)) =
        ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) by ring]
  · rw [h0, h1, h2, show ((p 0 0 - p 2 0) * (p 1 1 - p 2 1) -
        (p 0 1 - p 2 1) * (p 1 0 - p 2 0)) =
        ((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) by ring]
  · rw [h0, h1, h2, show ((p 1 0 - p 2 0) * (p 0 1 - p 2 1) -
        (p 1 1 - p 2 1) * (p 0 0 - p 2 0)) =
        -((p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)) by ring,
      Dyadic.toReal_neg, abs_neg]

/-- Area scaling under any `CBModeIso` between dyadic triangles: `triangleArea t₂ =
|(rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det.toReal| * triangleArea t₁`. -/
theorem triangleArea_cbModeIso_eq_mul_det {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    triangleArea t₂ =
      |(rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det.toReal| * triangleArea t₁ := by
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  let Φ := affineEquivOfCBModeIso φ
  let M := rowMatrixOfAffineEquiv Φ
  have hpts : ∀ v : Fin 3, t₂.points (σ v) = Φ (t₁.points v) := fun v ↦ by
    rw [affineEquivOfCBModeIso_apply φ ⟨t₁.points v, point_mem_dyadicTriangleSet t₁ v⟩, hσ v]
  let d1 := t₁.points 1 - t₁.points 0
  let d2 := t₁.points 2 - t₁.points 0
  have hdiff1 : t₂.points (σ 1) - t₂.points (σ 0) = Matrix.vecMul d1 M := by
    rw [hpts 1, hpts 0, affineEquiv_apply_eq_vecMul Φ (t₁.points 1),
      affineEquiv_apply_eq_vecMul Φ (t₁.points 0)]
    ext c; simp [d1, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  have hdiff2 : t₂.points (σ 2) - t₂.points (σ 0) = Matrix.vecMul d2 M := by
    rw [hpts 2, hpts 0, affineEquiv_apply_eq_vecMul Φ (t₁.points 2),
      affineEquiv_apply_eq_vecMul Φ (t₁.points 0)]
    ext c; simp [d2, M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  have hdetD : ((t₂.points (σ 1) 0 - t₂.points (σ 0) 0) *
        (t₂.points (σ 2) 1 - t₂.points (σ 0) 1) -
      (t₂.points (σ 1) 1 - t₂.points (σ 0) 1) *
        (t₂.points (σ 2) 0 - t₂.points (σ 0) 0)) =
      (d1 0 * d2 1 - d1 1 * d2 0) * M.det := by
    have h10 : t₂.points (σ 1) 0 - t₂.points (σ 0) 0 = (Matrix.vecMul d1 M) 0 :=
      congr_fun hdiff1 0
    have h11 : t₂.points (σ 1) 1 - t₂.points (σ 0) 1 = (Matrix.vecMul d1 M) 1 :=
      congr_fun hdiff1 1
    have h20 : t₂.points (σ 2) 0 - t₂.points (σ 0) 0 = (Matrix.vecMul d2 M) 0 :=
      congr_fun hdiff2 0
    have h21 : t₂.points (σ 2) 1 - t₂.points (σ 0) 1 = (Matrix.vecMul d2 M) 1 :=
      congr_fun hdiff2 1
    rw [h10, h11, h20, h21, Matrix.det_fin_two]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  rw [triangleArea_def, triangleArea_def, ← abs_det_perm t₂.points σ, hdetD, Dyadic.toReal_mul,
    abs_mul]
  dsimp [d1, d2, M, Φ]
  ring

/-- Proposition `P:necconds` `(b)` / Eq. `(6.1)`: isomorphic almost representative hats have equal
Euclidean convex hull areas (`triangleArea t₁ = triangleArea t₂` and `j₁ * m₁ = j₂ * m₂`). -/
theorem triangleArea_cbModeIso_eq_of_almostRep {i₁ i₂ : ℤ} {j₁ m₁ j₂ m₂ : ℕ}
    (hj₁ : 0 < j₁) (hm₁ : 0 < m₁) (hj₂ : 0 < j₂) (hm₂ : 0 < m₂)
    (hj₁_odd : Odd j₁) (hm₁_odd : Odd m₁) (hj₂_odd : Odd j₂) (hm₂_odd : Odd m₂)
    (φ : CBModeIso
      (convex_dyadicTriangleSet (hatTriangle i₁ j₁ m₁ hj₁ hm₁))
      (convex_dyadicTriangleSet (hatTriangle i₂ j₂ m₂ hj₂ hm₂))) :
    j₁ * m₁ = j₂ * m₂ ∧
      triangleArea (hatTriangle i₁ j₁ m₁ hj₁ hm₁) =
        triangleArea (hatTriangle i₂ j₂ m₂ hj₂ hm₂) ∧
      |(rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det.toReal| = 1 := by
  have harea := triangleArea_cbModeIso_eq_mul_det φ
  rw [triangleArea_hatTriangle i₁ j₁ m₁ hj₁ hm₁, triangleArea_hatTriangle i₂ j₂ m₂ hj₂ hm₂] at harea
  obtain ⟨p, hp⟩ := Dyadic.isUnit_iff_exists_toRat_abs_eq_two_zpow.mp
    (isUnit_det_rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ))
  have hpR : |(rowMatrixOfAffineEquiv (affineEquivOfCBModeIso φ)).det.toReal| = (2 : ℝ) ^ p := by
    rw [Dyadic.toReal_def, ← Rat.cast_abs, hp]
    push_cast; rfl
  rw [hpR] at harea
  have hrat : ((j₂ * m₂ : ℕ) : ℚ) * (2 : ℚ) ^ (0 : ℤ) = ((j₁ * m₁ : ℕ) : ℚ) * (2 : ℚ) ^ p := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith
  have hodd1 : Odd ((j₁ * m₁ : ℕ) : ℤ) := by
    rcases hj₁_odd.mul hm₁_odd with ⟨r, hr⟩
    exact ⟨r, by exact_mod_cast hr⟩
  have hodd2 : Odd ((j₂ * m₂ : ℕ) : ℤ) := by
    rcases hj₂_odd.mul hm₂_odd with ⟨r, hr⟩
    exact ⟨r, by exact_mod_cast hr⟩
  have heq := Dyadic.eq_and_eq_of_odd_mul_two_zpow hodd2 hodd1 hrat
  have hjm : j₁ * m₁ = j₂ * m₂ := by exact_mod_cast heq.1.symm
  have hp0 : 0 = p := heq.2
  refine ⟨hjm, ?_, ?_⟩
  · rw [triangleArea_hatTriangle, triangleArea_hatTriangle]
    exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) / 2) hjm
  · rw [hpR, ← hp0, zpow_zero]

end Papers.arxiv_2510_07244
