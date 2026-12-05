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

public import Papers.arxiv_2510_05467.Classification

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Pointed Dyadic Triangles

This module formalizes Section 5 (`S:5`) of *Geometry of dyadic polygons I: the structure of dyadic
triangles* (`arXiv:2510.05467v1`) under standard Lean axioms.

## Main declarations

- `IsPointedOrientedMap`, `PointedOrientedIso`, `proposition_hathat`: pointed orientation-preserving
  isomorphisms of representative hats $T_{i,j,m}$ and $T_{i',j',m'}$ characterized by $j' = j$,
  $m' = m$, and $i' = i + j k$ for an even integer $k$.
- `remark_hathat`: vertex-reversing isomorphism between $T_{i,j,m}$ and $T_{m-i+jk,j,m}$ ($k$ odd)
  and pointed-oriented comparison with $T_{l,j',m'}$.
- `corollary_nonisomhats`: for positive odd $j, m$, there are $j$ pointed-oriented isomorphism
  classes of representative hats $T_{i,j,m}$, uniquely represented by
  $i \in \{1, 3, \dots, 2j - 1\}$.
- `corollary_hatright`: a representative hat $T_{i,j,m}$ is pointed-oriented isomorphic to the
  right hat $T_{0,j,m,0}$ precisely when $j \mid i$.
- `example_isohats`, `example_nisohats`: worked examples $T_{1,3,19} \simeq T_{7,3,19}$ versus
  $T_{1,5,29} \not\simeq T_{7,5,29}$ of identical boundary types.
- `IsEncodingTriple`, `PointedDyadicTriangle`, `PointedDyadicTriangle.encodingTriple`,
  `theorem_charactdyadtrs`, `theorem_charactdyadtrs_triangle`: encoding triples
  $(i, j, m)$ with $i \in \{1, 3, \dots, 2j - 1\}$ and the main characterization theorem that two
  pointed dyadic triangles with the same orientation of vertices are pointed-oriented isomorphic if
  and only if they have the same encoding triples.

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:5`, `P:hathat`, `R:hathat`,
  `C:nonisomhats`, `R:hatright`, `Ex:isohats`, `Ex:nisohats`, `T:charactdyadtrs`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

open scoped Papers.arxiv_2510_05467

/-! ## Pointed Oriented Isomorphisms and Proposition `P:hathat` -/

/-- A $\circ$-isomorphism $\iota : T.\mathrm{carrier} \simeq_\circ T'.\mathrm{carrier}$ is a pointed
oriented isomorphism if it extends to an affine automorphism $x \mapsto x M + b$ in
$\mathrm{GA}(2, \mathbb{D})$ with $\det M > 0$ sending $(T.A, T.B, T.C)$ to $(T'.A, T'.B, T'.C)$. -/
def IsPointedOrientedMap (T T' : DyadicTriangle) (ι : T.carrier ≃∘ T'.carrier) : Prop :=
  ∃ (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
    0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
    dyadicAffineOfMatrix M b '' T.carrier = T'.carrier ∧
    (∀ x : T.carrier, (ι x : DyadicPlane) = dyadicAffineOfMatrix M b x.1) ∧
    dyadicAffineOfMatrix M b T.A = T'.A ∧
    dyadicAffineOfMatrix M b T.B = T'.B ∧
    dyadicAffineOfMatrix M b T.C = T'.C

/-- Definitional formula for `IsPointedOrientedMap`. -/
theorem isPointedOrientedMap_def (T T' : DyadicTriangle) (ι : T.carrier ≃∘ T'.carrier) :
    IsPointedOrientedMap T T' ι ↔
      ∃ (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
        0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
        dyadicAffineOfMatrix M b '' T.carrier = T'.carrier ∧
        (∀ x : T.carrier, (ι x : DyadicPlane) = dyadicAffineOfMatrix M b x.1) ∧
        dyadicAffineOfMatrix M b T.A = T'.A ∧
        dyadicAffineOfMatrix M b T.B = T'.B ∧
        dyadicAffineOfMatrix M b T.C = T'.C := Iff.rfl

/-- Existence of a pointed oriented isomorphism between $T$ and $T'$. -/
def PointedOrientedIso (T T' : DyadicTriangle) : Prop :=
  ∃ ι : T.carrier ≃∘ T'.carrier, IsPointedOrientedMap T T' ι

/-- Definitional formula for `PointedOrientedIso`. -/
theorem pointedOrientedIso_def (T T' : DyadicTriangle) :
    PointedOrientedIso T T' ↔
      ∃ ι : T.carrier ≃∘ T'.carrier, IsPointedOrientedMap T T' ι := Iff.rfl

/-- Reflexivity of `PointedOrientedIso`. -/
theorem pointedOrientedIso_refl (T : DyadicTriangle) : PointedOrientedIso T T := by
  refine ⟨DyadicMidEquiv.refl _, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · ext p; simp [dyadicAffineOfMatrix_apply]
  · intro x; simp [dyadicAffineOfMatrix_apply]
  · simp [dyadicAffineOfMatrix_apply]
  · simp [dyadicAffineOfMatrix_apply]
  · simp [dyadicAffineOfMatrix_apply]

/-- Symmetry of `PointedOrientedIso`. -/
theorem pointedOrientedIso_symm {T T' : DyadicTriangle} (h : PointedOrientedIso T T') :
    PointedOrientedIso T' T := by
  obtain ⟨ι, M, b, hdet, himg, hι, hA, hB, hC⟩ := h
  let φ := dyadicAffineOfMatrix M b
  have hφ_eq : φ.symm = dyadicAffineOfMatrix M⁻¹ (-Matrix.vecMul b
      ((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)) := by
    apply AffineEquiv.ext; intro y
    have h1 : dyadicAffineOfMatrix M b (dyadicAffineOfMatrix M⁻¹ (-Matrix.vecMul b
        ((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)) y) = y := by
      rw [dyadicAffineOfMatrix_apply, dyadicAffineOfMatrix_apply, Matrix.add_vecMul,
        Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      have hmul : (((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)) *
          ((M : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hmul, Matrix.vecMul_one, Matrix.vecMul_one]; abel
    exact φ.injective (by rw [φ.apply_symm_apply]; exact h1.symm)
  have hdet_inv : (0 : DyadicRat) <
      ((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
    have hmul : (((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det) *
        ((M : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det = 1 := by
      rw [← Matrix.det_mul]
      have hm : (((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat)) *
          ((M : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hm, Matrix.det_one]
    by_contra hle; push Not at hle
    have hnonpos : (((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det) *
        ((M : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hdet.le
    linarith [zero_lt_one (α := DyadicRat)]
  have hA' : φ.symm T'.A = T.A := by rw [← hA]; exact φ.symm_apply_apply T.A
  have hB' : φ.symm T'.B = T.B := by rw [← hB]; exact φ.symm_apply_apply T.B
  have hC' : φ.symm T'.C = T.C := by rw [← hC]; exact φ.symm_apply_apply T.C
  have himg' : φ.symm '' T'.carrier = T.carrier := by
    rw [← himg]; ext p
    simp only [Set.mem_image]
    refine ⟨?_, fun hp ↦ ⟨φ p, ⟨p, hp, rfl⟩, φ.symm_apply_apply p⟩⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, hxp⟩
    rw [← hxp, φ.symm_apply_apply]
    exact hx
  have hι' : ∀ y : T'.carrier, (ι.symm y : DyadicPlane) = φ.symm y.1 := fun y ↦ by
    apply φ.injective
    have hy := hι (ι.symm y)
    rw [ι.apply_symm_apply] at hy
    rw [φ.apply_symm_apply, ← hy]
  refine ⟨ι.symm, M⁻¹, -Matrix.vecMul b
    ((M⁻¹ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat),
    hdet_inv, hφ_eq ▸ himg', fun y ↦ (hι' y).trans (congrArg (fun f ↦ f y.1) hφ_eq),
    (congrArg (fun f ↦ f T'.A) hφ_eq).symm.trans hA',
    (congrArg (fun f ↦ f T'.B) hφ_eq).symm.trans hB',
    (congrArg (fun f ↦ f T'.C) hφ_eq).symm.trans hC'⟩

/-- Transitivity of `PointedOrientedIso`. -/
theorem pointedOrientedIso_trans {T₁ T₂ T₃ : DyadicTriangle}
    (h₁ : PointedOrientedIso T₁ T₂) (h₂ : PointedOrientedIso T₂ T₃) :
    PointedOrientedIso T₁ T₃ := by
  obtain ⟨ι₁, M₁, b₁, hdet₁, himg₁, hι₁, hA₁, hB₁, hC₁⟩ := h₁
  obtain ⟨ι₂, M₂, b₂, hdet₂, himg₂, hι₂, hA₂, hB₂, hC₂⟩ := h₂
  let M := M₁ * M₂
  let b := Matrix.vecMul b₁ ((M₂ : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat) + b₂
  have hφ : (dyadicAffineOfMatrix M₁ b₁).trans (dyadicAffineOfMatrix M₂ b₂) =
      dyadicAffineOfMatrix M b := dyadicAffineOfMatrix_trans M₁ M₂ b₁ b₂
  have hdet : (0 : DyadicRat) <
      ((M : GL (Fin 2) DyadicRat) : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
    dsimp [M]; rw [Matrix.det_mul]; exact mul_pos hdet₁ hdet₂
  refine ⟨ι₁.trans ι₂, M, b, hdet, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hφ]; ext p; simp only [AffineEquiv.coe_trans, Set.image_comp]; rw [himg₁, himg₂]
  · intro x; rw [← hφ, AffineEquiv.trans_apply, ← hι₁ x]; exact hι₂ (ι₁ x)
  · rw [← hφ, AffineEquiv.trans_apply, hA₁, hA₂]
  · rw [← hφ, AffineEquiv.trans_apply, hB₁, hB₂]
  · rw [← hφ, AffineEquiv.trans_apply, hC₁, hC₂]

/-- When two dyadic triangles have the same orientation (`T.IsClockwise ↔ T'.IsClockwise`), a
$\circ$-isomorphism $\iota : T.\mathrm{carrier} \simeq_\circ T'.\mathrm{carrier}$ is pointed
oriented if and only if it maps $T.A \mapsto T'.A$, $T.B \mapsto T'.B$, and $T.C \mapsto T'.C$. -/
theorem isPointedOrientedMap_iff_verts {T T' : DyadicTriangle}
    (horient : T.IsClockwise ↔ T'.IsClockwise) (ι : T.carrier ≃∘ T'.carrier) :
    IsPointedOrientedMap T T' ι ↔
      (ι ⟨T.A, T.A_mem_carrier⟩).1 = T'.A ∧
      (ι ⟨T.B, T.B_mem_carrier⟩).1 = T'.B ∧
      (ι ⟨T.C, T.C_mem_carrier⟩).1 = T'.C := by
  constructor
  · rintro ⟨M, b, -, -, hι, hA, hB, hC⟩
    exact ⟨(hι ⟨T.A, T.A_mem_carrier⟩).trans hA,
      (hι ⟨T.B, T.B_mem_carrier⟩).trans hB,
      (hι ⟨T.C, T.C_mem_carrier⟩).trans hC⟩
  · rintro ⟨hA, hB, hC⟩
    rcases (dyadicTriangle_rigidity T T' ι).exists with ⟨φ, himg, hφ_ι, -⟩
    obtain ⟨M, b, rfl⟩ := exists_gl_add_of_affineEquiv φ
    have hMA : dyadicAffineOfMatrix M b T.A = T'.A := (hφ_ι ⟨T.A, T.A_mem_carrier⟩).symm.trans hA
    have hMB : dyadicAffineOfMatrix M b T.B = T'.B := (hφ_ι ⟨T.B, T.B_mem_carrier⟩).symm.trans hB
    have hMC : dyadicAffineOfMatrix M b T.C = T'.C := (hφ_ι ⟨T.C, T.C_mem_carrier⟩).symm.trans hC
    have hro := remark_orient M b hMA hMB hMC
    have hdet : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
      rcases lt_trichotomy ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) 0 with hlt | heq | hgt
      · exfalso
        have hopp := hro.2.2 hlt
        rcases lt_trichotomy T.signedArea 0 with hs | hs0 | hs
        · exact (hopp.mp hs) (horient.mp hs)
        · exact T.signedArea_ne_zero hs0
        · have hnotcw : ¬ T.IsClockwise := not_lt.mpr hs.le
          have hnotcw' : ¬ T'.IsClockwise := fun h' ↦ hnotcw (horient.mpr h')
          exact hnotcw (hopp.mpr hnotcw')
      · exfalso
        have h1 : (1 : DyadicRat) = 0 := by simpa [heq] using M.det.mul_inv
        exact one_ne_zero h1
      · exact hgt
    exact ⟨M, b, hdet, himg, hφ_ι, hMA, hMB, hMC⟩

private theorem odd_natCast {n : ℕ} (hn : Odd n) : Odd (n : ℤ) := by
  obtain ⟨k, rfl⟩ := hn
  exact ⟨(k : ℤ), by push_cast; ring⟩

private theorem odd_nat_eq_of_two_zpow_mul {a b : ℕ} (ha : Odd a) (hb : Odd b) {r : ℤ}
    (hr : (b : ℝ) = (2 : ℝ) ^ r * (a : ℝ)) : b = a := by
  cases r with
  | ofNat n =>
    have hnat : b = 2 ^ n * a := Nat.cast_injective (R := ℝ) (by
      push_cast; simpa [zpow_natCast] using hr)
    cases n with
    | zero => simpa using hnat
    | succ s =>
      exfalso
      exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr
        (by rw [hnat, pow_succ', mul_assoc]; exact dvd_mul_right 2 _))
  | negSucc n =>
    have h2pos : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    have hmul : (2 : ℝ) ^ (n + 1) * (b : ℝ) = (a : ℝ) := by
      rw [hr, zpow_negSucc, ← mul_assoc, mul_inv_cancel₀ h2pos, one_mul]
    have hnat : 2 ^ (n + 1) * b = a := Nat.cast_injective (R := ℝ) (by push_cast; exact hmul)
    exfalso
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr
      (by rw [← hnat, pow_succ', mul_assoc]; exact dvd_mul_right 2 _))

private theorem dyadicRat_int_of_odd_mul_eq_int {d : DyadicRat} {j : ℕ} (hj_odd : Odd j)
    {z : ℤ} (h : (j : DyadicRat) * d = (z : DyadicRat)) : ∃ k : ℤ, d = (k : DyadicRat) := by
  obtain ⟨num, n, hd⟩ := exists_int_div_two_pow d
  have hq : ((j : ℤ) : ℚ) * (d : ℚ) = (z : ℚ) := congrArg (fun x : DyadicRat ↦ (x : ℚ)) h
  rw [hd] at hq
  have h2pow : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hmul_q : ((j : ℤ) : ℚ) * (num : ℚ) = (z : ℚ) * (2 : ℚ) ^ n := by
    field_simp [h2pow] at hq; linarith
  have hmul_z : (j : ℤ) * num = z * (2 : ℤ) ^ n := by exact_mod_cast hmul_q
  have hdvd_num : (2 : ℤ) ^ n ∣ num := by
    have hcop_nat : Nat.Coprime (2 ^ n) j := (Nat.coprime_two_left.mpr hj_odd).pow_left n
    have hcop_z : IsCoprime ((2 : ℤ) ^ n) (j : ℤ) := by exact_mod_cast hcop_nat.isCoprime
    exact hcop_z.dvd_of_dvd_mul_left ⟨z, by linarith⟩
  obtain ⟨k, rfl⟩ := hdvd_num
  refine ⟨k, Subtype.ext ?_⟩
  rw [hd]; push_cast; field_simp [h2pow]

private theorem hat_vert_eq_of_pointedOriented {i : ℤ} {j m : ℕ} {hj : 0 < j} {hm : 0 < m}
    {i' : ℤ} {j' m' : ℕ} {hj' : 0 < j'} {hm' : 0 < m'}
    (hj_odd : Odd j) (hm_odd : Odd m) (hj'_odd : Odd j') (hm'_odd : Odd m')
    (h : PointedOrientedIso (genHat i j m hj hm) (genHat i' j' m' hj' hm')) :
    j' = j ∧ m' = m ∧ ∃ k : ℤ, i' = i + (j : ℤ) * k := by
  let T := genHat i j m hj hm
  let T' := genHat i' j' m' hj' hm'
  obtain ⟨ι, M, b, hdet, himg, hι, hA, hB, hC⟩ := h
  have hb : b = 0 := by
    ext idx; fin_cases idx
    · have h0 := congrFun hA 0
      simpa [genHat_A, dyadicAffineOfMatrix_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        using h0
    · have h1 := congrFun hA 1
      simpa [genHat_A, dyadicAffineOfMatrix_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        using h1
  have hm_ne : (m : DyadicRat) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hC0 : (m : DyadicRat) * (M : Matrix (Fin 2) (Fin 2) DyadicRat) 0 0 = (m' : DyadicRat) := by
    have hc := congrFun hC 0
    rw [genHat_C, genHat_C, hb, dyadicAffineOfMatrix_apply, add_zero, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, mkVec2_zero, mkVec2_one] at hc
    simpa using hc
  have hC1 : (M : Matrix (Fin 2) (Fin 2) DyadicRat) 0 1 = 0 := by
    have hc := congrFun hC 1
    rw [genHat_C, genHat_C, hb, dyadicAffineOfMatrix_apply, add_zero, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, mkVec2_zero, mkVec2_one] at hc
    simp only [zero_mul, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left hm_ne
  have hm_eq : m' = m := by
    obtain ⟨a, ha⟩ := dyadicRat_int_of_odd_mul_eq_int hm_odd
      (by simpa using hC0 : (m : DyadicRat) * (M : Matrix (Fin 2) (Fin 2) DyadicRat) 0 0 =
        ((m' : ℤ) : DyadicRat))
    have ha_z : (m' : ℤ) = (m : ℤ) * a := by
      have hq : ((m : ℤ) : ℚ) * (a : ℚ) = ((m' : ℤ) : ℚ) := by
        have h' := congrArg (fun d : DyadicRat ↦ (d : ℚ)) hC0
        rw [ha] at h'; exact_mod_cast h'
      exact_mod_cast hq.symm
    obtain ⟨_, M', b', -, -, -, hA', -, hC'⟩ :=
      pointedOrientedIso_symm ⟨ι, M, b, hdet, himg, hι, hA, hB, hC⟩
    have hb' : b' = 0 := by
      ext idx; fin_cases idx
      · have h0 := congrFun hA' 0
        simpa [genHat_A, dyadicAffineOfMatrix_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          using h0
      · have h1 := congrFun hA' 1
        simpa [genHat_A, dyadicAffineOfMatrix_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          using h1
    have hC0' : (m' : DyadicRat) * (M' : Matrix (Fin 2) (Fin 2) DyadicRat) 0 0 =
        (m : DyadicRat) := by
      have hc := congrFun hC' 0
      rw [genHat_C, genHat_C, hb', dyadicAffineOfMatrix_apply, add_zero, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, mkVec2_zero, mkVec2_one] at hc
      simpa using hc
    obtain ⟨a', ha'⟩ := dyadicRat_int_of_odd_mul_eq_int hm'_odd
      (by simpa using hC0' : (m' : DyadicRat) * (M' : Matrix (Fin 2) (Fin 2) DyadicRat) 0 0 =
        ((m : ℤ) : DyadicRat))
    have ha'_z : (m : ℤ) = (m' : ℤ) * a' := by
      have hq : ((m' : ℤ) : ℚ) * (a' : ℚ) = ((m : ℤ) : ℚ) := by
        have h' := congrArg (fun d : DyadicRat ↦ (d : ℚ)) hC0'
        rw [ha'] at h'; exact_mod_cast h'
      exact_mod_cast hq.symm
    have hprod : (m : ℤ) * (a * a') = (m : ℤ) * 1 := by
      calc (m : ℤ) * (a * a') = ((m : ℤ) * a) * a' := by ring
        _ = (m' : ℤ) * a' := by rw [← ha_z]
        _ = (m : ℤ) * 1 := by rw [← ha'_z, mul_one]
    have haa' : a * a' = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') hprod
    have ha_pos : 0 < a := by
      by_contra hle; push Not at hle
      have hmp : (m : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hle
      linarith [show (0 : ℤ) < (m' : ℤ) by exact_mod_cast hm']
    have ha1 : a = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one haa' with rfl | rfl
      · rfl
      · omega
    exact_mod_cast (show (m' : ℤ) = (m : ℤ) by rw [ha_z, ha1, mul_one])
  have hM00 : (M : Matrix (Fin 2) (Fin 2) DyadicRat) 0 0 = 1 := by
    apply mul_left_cancel₀ hm_ne
    rw [hC0, hm_eq, mul_one]
  obtain ⟨r, hr⟩ := dyadicTriangle_area_ratio_of_equiv ⟨ι⟩
  rw [genHat_area, genHat_area] at hr
  have hjm_eq : j' * m' = j * m := by
    refine odd_nat_eq_of_two_zpow_mul (r := r) (hj_odd.mul hm_odd) (hj'_odd.mul hm'_odd) ?_
    push_cast; linarith
  have hj_eq : j' = j := Nat.eq_of_mul_eq_mul_right hm (by rwa [hm_eq] at hjm_eq)
  have hB0 : (i : DyadicRat) + (j : DyadicRat) * (M : Matrix (Fin 2) (Fin 2) DyadicRat) 1 0 =
      (i' : DyadicRat) := by
    have hb0 := congrFun hB 0
    rw [genHat_B, genHat_B, hb, dyadicAffineOfMatrix_apply, add_zero, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, mkVec2_zero, mkVec2_one, hM00, mul_one] at hb0
    exact hb0
  have hdiff_d : (j : DyadicRat) * (M : Matrix (Fin 2) (Fin 2) DyadicRat) 1 0 =
      ((i' - i : ℤ) : DyadicRat) := by
    push_cast; linarith
  obtain ⟨k, hk⟩ := dyadicRat_int_of_odd_mul_eq_int hj_odd hdiff_d
  have hk_z : i' = i + (j : ℤ) * k := by
    have hq := congrArg (fun d : DyadicRat ↦ (d : ℚ)) hdiff_d
    rw [hk] at hq
    have hz : (j : ℤ) * k = i' - i := by exact_mod_cast hq
    linarith
  exact ⟨hj_eq, hm_eq, k, hk_z⟩

/-- Proposition `P:hathat`: two representative hats $T = T_{i,j,m}$ and $T' = T_{i',j',m'}$ are
pointed-oriented isomorphic (via a $\circ$-isomorphism sending $A \mapsto A'$, $B \mapsto B'$,
$C \mapsto C'$) if and only if $j' = j$, $m' = m$, and $i' = i + j k$ for some even integer $k$. -/
theorem proposition_hathat {i : ℤ} {j m : ℕ} {hj : 0 < j} {hm : 0 < m}
    (hrep : IsRepHatParams i j m)
    {i' : ℤ} {j' m' : ℕ} {hj' : 0 < j'} {hm' : 0 < m'}
    (hrep' : IsRepHatParams i' j' m') :
    let T := genHat i j m hj hm
    let T' := genHat i' j' m' hj' hm'
    ((∃ ι : T.carrier ≃∘ T'.carrier,
        (ι ⟨T.A, T.A_mem_carrier⟩).1 = T'.A ∧
        (ι ⟨T.B, T.B_mem_carrier⟩).1 = T'.B ∧
        (ι ⟨T.C, T.C_mem_carrier⟩).1 = T'.C) ↔
      PointedOrientedIso T T') ∧
    (PointedOrientedIso T T' ↔
      j' = j ∧ m' = m ∧ ∃ k : ℤ, Even k ∧ i' = i + (j : ℤ) * k) := by
  intro T T'
  have horient : T.IsClockwise ↔ T'.IsClockwise :=
    ⟨fun _ ↦ genHat_isClockwise i' j' m' hj' hm', fun _ ↦ genHat_isClockwise i j m hj hm⟩
  have h1 : (∃ ι : T.carrier ≃∘ T'.carrier,
      (ι ⟨T.A, T.A_mem_carrier⟩).1 = T'.A ∧
      (ι ⟨T.B, T.B_mem_carrier⟩).1 = T'.B ∧
      (ι ⟨T.C, T.C_mem_carrier⟩).1 = T'.C) ↔ PointedOrientedIso T T' := by
    constructor
    · rintro ⟨ι, hverts⟩; exact ⟨ι, (isPointedOrientedMap_iff_verts horient ι).mpr hverts⟩
    · rintro ⟨ι, hmap⟩; exact ⟨ι, (isPointedOrientedMap_iff_verts horient ι).mp hmap⟩
  refine ⟨h1, ?_⟩
  constructor
  · intro h
    obtain ⟨hi_odd, -, hj_odd, -, hm_odd⟩ := hrep
    obtain ⟨hi'_odd, -, hj'_odd, -, hm'_odd⟩ := hrep'
    obtain ⟨hj_eq, hm_eq, k, hk_z⟩ := hat_vert_eq_of_pointedOriented hj_odd hm_odd hj'_odd hm'_odd h
    have hev_jk : Even ((j : ℤ) * k) := by
      have hdiff : (j : ℤ) * k = i' - i := by linarith
      rw [hdiff]
      obtain ⟨a, rfl⟩ := hi_odd; obtain ⟨b, rfl⟩ := hi'_odd
      exact ⟨b - a, by ring⟩
    have hk_even : Even k := by
      rcases Int.even_or_odd k with hev | hodd
      · exact hev
      · exfalso
        have hodd_jk : Odd ((j : ℤ) * k) := (odd_natCast hj_odd).mul hodd
        exact (Int.not_even_iff_odd.mpr hodd_jk) hev_jk
    exact ⟨hj_eq, hm_eq, k, hk_even, hk_z⟩
  · rintro ⟨hj_eq, hm_eq, k, -, hi_eq⟩
    subst j' m'
    obtain ⟨hmap, -⟩ := lemma_infisoms i j m hj hm k
    rw [← hi_eq] at hmap
    have hcar : (DyadicTriangle.map (dyadicAffineOfMatrix (shearMat2 k) 0)
        (genHat i j m hj hm)).carrier = (genHat i' j m hj' hm').carrier :=
      congrArg DyadicTriangle.carrier hmap
    let hcast : ∀ {S₁ S₂ : Set DyadicPlane}, S₁ = S₂ → S₁ ≃∘ S₂ :=
      fun {S₁ S₂} hS ↦ by subst hS; exact DyadicMidEquiv.refl _
    let ι : (genHat i j m hj hm).carrier ≃∘ (genHat i' j m hj' hm').carrier :=
      (DyadicTriangle.carrierEquivMap (dyadicAffineOfMatrix (shearMat2 k) 0)
        (genHat i j m hj hm)).trans (hcast hcar)
    dsimp only [T, T']
    refine ⟨ι, shearMat2 k, 0, shearMat2_det_pos k, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← (genHat i j m hj hm).carrier_map _, hmap]
    · intro x
      have hc1 : ∀ {S₁ S₂ : Set DyadicPlane} (hS : S₁ = S₂) (p : S₁),
          ((hcast hS p : DyadicPlane)) = p.1 := by
        intro S₁ S₂ hS p; subst hS; rfl
      simp only [ι, DyadicMidEquiv.trans_apply, hc1]
      rfl
    · exact (congrArg DyadicTriangle.A hmap).trans (genHat_A _ _ _ _ _)
    · exact (congrArg DyadicTriangle.B hmap).trans (genHat_B _ _ _ _ _)
    · exact (congrArg DyadicTriangle.C hmap).trans (genHat_C _ _ _ _ _)

/-! ## Remark `R:hathat`, Corollaries `C:nonisomhats` & `R:hatright`, and Examples -/

/-- Remark `R:hathat`: for a representative hat $T_{i,j,m}$:
1. $m - i$ is even, so $T_{m-i,j,m,0}$ is not representative, while $T_{i,j,m}$ is
   $\circ$-isomorphic to $T_{m-i,j,m,0}$ via $(A, B, C) \mapsto (C', B', A')$.
2. For every odd $k \in \mathbb{Z}$, $T_{m-i+jk,j,m}$ is a representative hat $\circ$-isomorphic to
   $T_{i,j,m}$ (in particular $T_{m-i+j,j,m}$ for $k = 1$).
3. For any odd $k \in \mathbb{Z}$ and representative hat $T_{l,j',m'}$, $T_{m-i+jk,j,m}$ is
   pointed-oriented isomorphic to $T_{l,j',m'}$ iff $j' = j$, $m' = m$, and $l = m - i + j k''$
   for some odd integer $k''$. -/
theorem remark_hathat {i : ℤ} {j m : ℕ} {hj : 0 < j} {hm : 0 < m}
    (hrep : IsRepHatParams i j m) :
    Even ((m : ℤ) - i) ∧
    ¬ IsRepHatParams ((m : ℤ) - i) j m ∧
    Nonempty ((genHat i j m hj hm).carrier ≃∘ (genHat ((m : ℤ) - i) j m hj hm).carrier) ∧
    (∀ k : ℤ, Odd k →
      IsRepHatParams ((m : ℤ) - i + (j : ℤ) * k) j m ∧
      Nonempty ((genHat i j m hj hm).carrier ≃∘
        (genHat ((m : ℤ) - i + (j : ℤ) * k) j m hj hm).carrier)) ∧
    IsRepHatParams ((m : ℤ) - i + (j : ℤ)) j m ∧
    Nonempty ((genHat i j m hj hm).carrier ≃∘
      (genHat ((m : ℤ) - i + (j : ℤ)) j m hj hm).carrier) ∧
    (∀ (k : ℤ) (_hk : Odd k) {l : ℤ} {j' m' : ℕ} {hj' : 0 < j'} {hm' : 0 < m'}
      (_hrep' : IsRepHatParams l j' m'),
      PointedOrientedIso (genHat ((m : ℤ) - i + (j : ℤ) * k) j m hj hm)
        (genHat l j' m' hj' hm') ↔
        j' = j ∧ m' = m ∧ ∃ k'' : ℤ, Odd k'' ∧ l = (m : ℤ) - i + (j : ℤ) * k'') := by
  obtain ⟨hi_odd, -, hj_odd, -, hm_odd⟩ := hrep
  have hev_mi : Even ((m : ℤ) - i) := by
    obtain ⟨a, rfl⟩ := hi_odd
    obtain ⟨b, hb⟩ := odd_natCast hm_odd
    rw [hb]; exact ⟨b - a, by ring⟩
  have hnot_rep : ¬ IsRepHatParams ((m : ℤ) - i) j m :=
    fun h ↦ (Int.not_even_iff_odd.mpr h.1) hev_mi
  obtain ⟨ι₁⟩ := (remark_infisoms i j m hj hm).2.2.2.2.1
  have hodd_k : ∀ k : ℤ, Odd k →
      IsRepHatParams ((m : ℤ) - i + (j : ℤ) * k) j m ∧
      Nonempty ((genHat i j m hj hm).carrier ≃∘
        (genHat ((m : ℤ) - i + (j : ℤ) * k) j m hj hm).carrier) := by
    intro k hk
    have hodd_l : Odd ((m : ℤ) - i + (j : ℤ) * k) :=
      hev_mi.add_odd ((odd_natCast hj_odd).mul hk)
    obtain ⟨ι₂⟩ := (lemma_infisoms ((m : ℤ) - i) j m hj hm k).2
    exact ⟨⟨hodd_l, hj, hj_odd, hm, hm_odd⟩, ⟨ι₁.trans ι₂⟩⟩
  have hk1 := hodd_k 1 odd_one
  rw [mul_one] at hk1
  refine ⟨hev_mi, hnot_rep, ⟨ι₁⟩, hodd_k, hk1.1, hk1.2, ?_⟩
  intro k hk l j' m' hj' hm' hrep'
  rw [(proposition_hathat (hodd_k k hk).1 hrep').2]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨k', hk', rfl⟩
    refine ⟨k + k', hk.add_even hk', ?_⟩
    ring
  · rintro ⟨k'', hk'', rfl⟩
    have hev_diff : Even (k'' - k) := by
      obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hk''
      exact ⟨b - a, by ring⟩
    refine ⟨k'' - k, hev_diff, ?_⟩
    ring

/-- Canonical representative odd coordinate $2 r + 1 \in \{1, 3, \dots, 2j - 1\}$ indexed by
$r \in \mathrm{Fin}\, j$. -/
def repOddIndex (r : ℕ) : ℤ := 2 * (r : ℤ) + 1

/-- Definitional formula for `repOddIndex`. -/
theorem repOddIndex_def (r : ℕ) : repOddIndex r = 2 * (r : ℤ) + 1 := rfl

/-- `repOddIndex r` is always odd. -/
theorem repOddIndex_odd (r : ℕ) : Odd (repOddIndex r) := ⟨(r : ℤ), rfl⟩

/-- For $r < j$, `repOddIndex r` satisfies $1 \le 2 r + 1 \le 2 j - 1$. -/
theorem repOddIndex_bounds {j : ℕ} (r : Fin j) :
    1 ≤ repOddIndex r.1 ∧ repOddIndex r.1 ≤ 2 * (j : ℤ) - 1 := by
  rw [repOddIndex_def]; constructor <;> omega

private theorem odd_int_mod_two_mul_decomp {j : ℕ} (hj : 0 < j) {i : ℤ} (hi_odd : Odd i) :
    ∃! r : Fin j, ∃ k : ℤ, Even k ∧ i = repOddIndex r.1 + (j : ℤ) * k := by
  have h2j_pos : (0 : ℤ) < 2 * (j : ℤ) := by omega
  let q : ℤ := (i - 1) / (2 * (j : ℤ))
  let rem : ℤ := (i - 1) % (2 * (j : ℤ))
  have hdiv_mod : (2 * (j : ℤ)) * q + rem = i - 1 := Int.mul_ediv_add_emod (i - 1) (2 * (j : ℤ))
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg (i - 1) h2j_pos.ne'
  have hrem_lt : rem < 2 * (j : ℤ) := Int.emod_lt_of_pos (i - 1) h2j_pos
  have hev_i1 : Even (i - 1) := by obtain ⟨a, rfl⟩ := hi_odd; exact ⟨a, by ring⟩
  have hev_rem : Even rem := by
    obtain ⟨a, ha⟩ := hev_i1
    refine ⟨a - (j : ℤ) * q, ?_⟩
    linarith
  obtain ⟨s, hs⟩ := hev_rem
  have hs_nn : 0 ≤ s := by omega
  have hs_lt : s < (j : ℤ) := by omega
  let r : Fin j := ⟨s.toNat, by omega⟩
  have hr_cast : (r.1 : ℤ) = s := Int.toNat_of_nonneg hs_nn
  refine ⟨r, ⟨2 * q, ⟨q, by ring⟩, ?_⟩, ?_⟩
  · simp only [repOddIndex_def, hr_cast]; linarith
  · rintro r' ⟨k, ⟨t, rfl⟩, hi_eq⟩
    simp only [repOddIndex_def] at hi_eq
    have hdiff : 2 * ((r'.1 : ℤ) - (r.1 : ℤ)) = 2 * (j : ℤ) * (q - t) := by linarith
    have hdvd : (j : ℤ) ∣ (r'.1 : ℤ) - (r.1 : ℤ) := ⟨q - t, by linarith⟩
    have habs : |(r'.1 : ℤ) - (r.1 : ℤ)| < (j : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hzero : (r'.1 : ℤ) - (r.1 : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    ext; omega

/-- Corollary `C:nonisomhats`: for any positive odd integers $j$ and $m$, there are exactly $j$
pointed-oriented isomorphism classes of representative hats $T_{i,j,m}$. Each class is uniquely
represented by $T_{2r+1, j, m}$ with $r \in \mathrm{Fin}\, j$ (i.e.
$2r + 1 \in \{1, 3, \dots, 2j - 1\}$), and the quotient of odd $i \in \mathbb{Z}$ by
pointed-oriented isomorphism is in bijection with $\mathrm{Fin}\, j$. -/
theorem corollary_nonisomhats {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) :
    (∀ (i : ℤ), Odd i →
      ∃! r : Fin j, PointedOrientedIso (genHat i j m hj hm)
        (genHat (repOddIndex r.1) j m hj hm)) ∧
    (∀ r₁ r₂ : Fin j,
      PointedOrientedIso (genHat (repOddIndex r₁.1) j m hj hm)
        (genHat (repOddIndex r₂.1) j m hj hm) → r₁ = r₂) ∧
    (∃ e : Quotient (Setoid.mk
        (fun a b : { i : ℤ // Odd i } ↦
          PointedOrientedIso (genHat a.1 j m hj hm) (genHat b.1 j m hj hm))
        ⟨fun _ ↦ pointedOrientedIso_refl _,
         fun h ↦ pointedOrientedIso_symm h,
         fun h₁ h₂ ↦ pointedOrientedIso_trans h₁ h₂⟩) ≃ Fin j,
      ∀ r : Fin j,
        e (Quotient.mk _ ⟨repOddIndex r.1, repOddIndex_odd r.1⟩) = r) := by
  have huniq : ∀ i : ℤ, Odd i →
      ∃! r : Fin j, PointedOrientedIso (genHat i j m hj hm)
        (genHat (repOddIndex r.1) j m hj hm) := by
    intro i hi_odd
    obtain ⟨r, ⟨k, hk, hi_eq⟩, hr_uniq⟩ := odd_int_mod_two_mul_decomp hj hi_odd
    have hrep_i : IsRepHatParams i j m := ⟨hi_odd, hj, hj_odd, hm, hm_odd⟩
    refine ⟨r, ?_, ?_⟩
    · dsimp only
      rw [(proposition_hathat hrep_i
        ⟨repOddIndex_odd r.1, hj, hj_odd, hm, hm_odd⟩).2]
      refine ⟨rfl, rfl, -k, hk.neg, ?_⟩
      linarith
    · intro r' hpi
      rw [(proposition_hathat hrep_i
        ⟨repOddIndex_odd r'.1, hj, hj_odd, hm, hm_odd⟩).2] at hpi
      obtain ⟨-, -, k', hk', h_eq⟩ := hpi
      exact hr_uniq r' ⟨-k', hk'.neg, by linarith⟩
  have hpair : ∀ r₁ r₂ : Fin j,
      PointedOrientedIso (genHat (repOddIndex r₁.1) j m hj hm)
        (genHat (repOddIndex r₂.1) j m hj hm) → r₁ = r₂ := by
    intro r₁ r₂ hpi
    exact ((huniq (repOddIndex r₁.1) (repOddIndex_odd r₁.1)).unique
      hpi (pointedOrientedIso_refl _)).symm
  let S : Setoid { i : ℤ // Odd i } :=
    ⟨fun a b ↦ PointedOrientedIso (genHat a.1 j m hj hm) (genHat b.1 j m hj hm),
     ⟨fun _ ↦ pointedOrientedIso_refl _,
      fun h ↦ pointedOrientedIso_symm h,
      fun h₁ h₂ ↦ pointedOrientedIso_trans h₁ h₂⟩⟩
  let f : { i : ℤ // Odd i } → Fin j :=
    fun a ↦ Classical.choose (huniq a.1 a.2)
  have hf_spec : ∀ a : { i : ℤ // Odd i },
      PointedOrientedIso (genHat a.1 j m hj hm)
        (genHat (repOddIndex (f a).1) j m hj hm) :=
    fun a ↦ (Classical.choose_spec (huniq a.1 a.2)).1
  have hf_wd : ∀ a b : { i : ℤ // Odd i }, S.r a b → f a = f b := by
    intro a b hab
    have hpi : PointedOrientedIso (genHat (repOddIndex (f a).1) j m hj hm)
        (genHat (repOddIndex (f b).1) j m hj hm) :=
      pointedOrientedIso_trans (pointedOrientedIso_symm (hf_spec a))
        (pointedOrientedIso_trans hab (hf_spec b))
    exact hpair (f a) (f b) hpi
  let toFun : Quotient S → Fin j := Quotient.lift f hf_wd
  let invFun : Fin j → Quotient S := fun r ↦ Quotient.mk S ⟨repOddIndex r.1, repOddIndex_odd r.1⟩
  have hto_inv : ∀ r : Fin j, toFun (invFun r) = r := by
    intro r
    change f ⟨repOddIndex r.1, repOddIndex_odd r.1⟩ = r
    exact hpair _ r (pointedOrientedIso_symm (hf_spec ⟨repOddIndex r.1, repOddIndex_odd r.1⟩))
  refine ⟨huniq, hpair, ⟨⟨toFun, invFun, ?_, hto_inv⟩, hto_inv⟩⟩
  intro q; refine Quotient.inductionOn q fun a ↦ Quotient.sound ?_
  exact pointedOrientedIso_symm (hf_spec a)

/-- Corollary `R:hatright`: a representative hat $T_{i,j,m}$ is pointed-oriented isomorphic to the
right hat $T_{0,j,m,0}$ precisely when $j \mid i$. More generally, $T_{i,j,m}$ is pointed-oriented
isomorphic to an odd-sided right hat $T_{0,j',m',0}$ precisely when $j' = j$, $m' = m$, and
$j \mid i$. -/
theorem corollary_hatright {i : ℤ} {j m : ℕ} {hj : 0 < j} {hm : 0 < m}
    (hrep : IsRepHatParams i j m) :
    (PointedOrientedIso (genHat i j m hj hm) (rightTriangle j m hj hm) ↔ (j : ℤ) ∣ i) ∧
    (∀ {j' m' : ℕ} {hj' : 0 < j'} {hm' : 0 < m'}, Odd j' → Odd m' →
      (PointedOrientedIso (genHat i j m hj hm) (rightTriangle j' m' hj' hm') ↔
        j' = j ∧ m' = m ∧ (j : ℤ) ∣ i)) := by
  obtain ⟨hi_odd, -, hj_odd, -, hm_odd⟩ := hrep
  have hgen : ∀ {j' m' : ℕ} {hj' : 0 < j'} {hm' : 0 < m'}, Odd j' → Odd m' →
      (PointedOrientedIso (genHat i j m hj hm) (rightTriangle j' m' hj' hm') ↔
        j' = j ∧ m' = m ∧ (j : ℤ) ∣ i) := by
    intro j' m' hj' hm' hj'_odd hm'_odd
    rw [rightTriangle_def]
    constructor
    · intro h
      obtain ⟨rfl, rfl, k, hk⟩ :=
        hat_vert_eq_of_pointedOriented hj_odd hm_odd hj'_odd hm'_odd h
      exact ⟨rfl, rfl, ⟨-k, by linarith⟩⟩
    · rintro ⟨hj_eq, hm_eq, ⟨q, hi_eq⟩⟩
      subst j' m'
      obtain ⟨hmap, -⟩ := lemma_infisoms ((j : ℤ) * q) j m hj hm (-q)
      have hz : (j : ℤ) * q + (j : ℤ) * (-q) = 0 := by ring
      rw [hz, ← hi_eq] at hmap
      have hcar : (DyadicTriangle.map (dyadicAffineOfMatrix (shearMat2 (-q)) 0)
          (genHat i j m hj hm)).carrier = (genHat 0 j m hj' hm').carrier :=
        congrArg DyadicTriangle.carrier hmap
      let hcast : ∀ {S₁ S₂ : Set DyadicPlane}, S₁ = S₂ → S₁ ≃∘ S₂ :=
        fun {S₁ S₂} hS ↦ by subst hS; exact DyadicMidEquiv.refl _
      let ι' : (genHat i j m hj hm).carrier ≃∘ (genHat 0 j m hj' hm').carrier :=
        (DyadicTriangle.carrierEquivMap (dyadicAffineOfMatrix (shearMat2 (-q)) 0)
          (genHat i j m hj hm)).trans (hcast hcar)
      refine ⟨ι', shearMat2 (-q), 0, shearMat2_det_pos (-q), ?_, ?_, ?_, ?_, ?_⟩
      · rw [← (genHat i j m hj hm).carrier_map _, hmap]
      · intro x
        have hc1 : ∀ {S₁ S₂ : Set DyadicPlane} (hS : S₁ = S₂) (p : S₁),
            ((hcast hS p : DyadicPlane)) = p.1 := by
          intro S₁ S₂ hS p; subst hS; rfl
        simp only [ι', DyadicMidEquiv.trans_apply, hc1]
        rfl
      · exact (congrArg DyadicTriangle.A hmap).trans (genHat_A _ _ _ _ _)
      · exact (congrArg DyadicTriangle.B hmap).trans (genHat_B _ _ _ _ _)
      · exact (congrArg DyadicTriangle.C hmap).trans (genHat_C _ _ _ _ _)
  refine ⟨?_, @hgen⟩
  rw [hgen hj_odd hm_odd]
  exact ⟨fun ⟨_, _, hd⟩ ↦ hd, fun hd ↦ ⟨rfl, rfl, hd⟩⟩

private theorem oddPartNat_eq_of_odd_decide {n : ℕ} (hn : n % 2 = 1) : oddPartNat n = n :=
  oddPartNat_eq_self_of_odd (Nat.odd_iff.mpr hn)

/-- Example `Ex:isohats`: $T_{1,3,19}$ and $T_{7,3,19}$ both have boundary type $(1, 3, 19)$ and
are pointed-oriented isomorphic (since $3 \mid 7 - 1$), whereas $T_{1,3,19}$ is $\circ$-isomorphic
(but not pointed-oriented isomorphic) to $T_{18,3,19,0}$ and $T_{21,3,19}$, and both $T_{1,3,19}$
and $T_{21,3,19}$ are $\circ$-isomorphic to the right triangle $T_{3,19} = T_{0,3,19,0}$. -/
theorem example_isohats :
    let T₁ := genHat 1 3 19 (by decide) (by decide)
    let T₂ := genHat 7 3 19 (by decide) (by decide)
    let T₃ := genHat 18 3 19 (by decide) (by decide)
    let T₄ := genHat 21 3 19 (by decide) (by decide)
    let Tr := repRightTriangle 3 19 (by decide) (by decide)
    T₁.boundaryType = ![1, 3, 19] ∧
    T₂.boundaryType = ![1, 3, 19] ∧
    PointedOrientedIso T₁ T₂ ∧
    Nonempty (T₁.carrier ≃∘ T₃.carrier) ∧
    Nonempty (T₁.carrier ≃∘ T₄.carrier) ∧
    ¬ PointedOrientedIso T₁ T₄ ∧
    Nonempty (T₁.carrier ≃∘ Tr.carrier) ∧
    Nonempty (T₄.carrier ≃∘ Tr.carrier) ∧
    PointedOrientedIso T₄ Tr := by
  intro T₁ T₂ T₃ T₄ Tr
  have hrep1 : IsRepHatParams 1 3 19 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hrep2 : IsRepHatParams 7 3 19 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hrep4 : IsRepHatParams 21 3 19 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hbt1 : T₁.boundaryType = ![1, 3, 19] := by
    dsimp [T₁]; rw [genHat_boundaryType]
    have hg1 : Int.gcd (1 : ℤ) (3 : ℕ) = 1 := by decide
    have hg2 : ((19 : ℕ) - (1 : ℤ)).gcd (3 : ℕ) = 3 := by decide
    rw [hg1, hg2, oddPartNat_eq_of_odd_decide (n := 1) (by decide),
      oddPartNat_eq_of_odd_decide (n := 3) (by decide),
      oddPartNat_eq_of_odd_decide (n := 19) (by decide)]
  have hbt2 : T₂.boundaryType = ![1, 3, 19] := by
    dsimp [T₂]; rw [genHat_boundaryType]
    have hg1 : Int.gcd (7 : ℤ) (3 : ℕ) = 1 := by decide
    have hg2 : ((19 : ℕ) - (7 : ℤ)).gcd (3 : ℕ) = 3 := by decide
    rw [hg1, hg2, oddPartNat_eq_of_odd_decide (n := 1) (by decide),
      oddPartNat_eq_of_odd_decide (n := 3) (by decide),
      oddPartNat_eq_of_odd_decide (n := 19) (by decide)]
  have h12 : PointedOrientedIso T₁ T₂ :=
    ((proposition_hathat hrep1 hrep2).2).mpr ⟨rfl, rfl, 2, by decide, by norm_num⟩
  have hrk := @remark_hathat 1 3 19 (by decide) (by decide) hrep1
  have h13 : Nonempty (T₁.carrier ≃∘ T₃.carrier) := by
    simpa [T₁, T₃] using hrk.2.2.1
  have h14 : Nonempty (T₁.carrier ≃∘ T₄.carrier) := by
    simpa [T₁, T₄] using hrk.2.2.2.2.2.1
  have hn14 : ¬ PointedOrientedIso T₁ T₄ := by
    rw [(proposition_hathat hrep1 hrep4).2]
    rintro ⟨-, -, k, ⟨a, rfl⟩, heq⟩; omega
  have h4r : PointedOrientedIso T₄ Tr := by
    dsimp [T₄, Tr]
    rw [repRightTriangle_def]
    exact ((@corollary_hatright 21 3 19 _ _ hrep4).1).mpr (⟨7, by norm_num⟩ : (3 : ℤ) ∣ 21)
  obtain ⟨ι₁₄⟩ := h14
  obtain ⟨ι₄r, h4r_rest⟩ := h4r
  exact ⟨hbt1, hbt2, h12, h13, ⟨ι₁₄⟩, hn14, ⟨ι₁₄.trans ι₄r⟩, ⟨ι₄r⟩, ⟨ι₄r, h4r_rest⟩⟩

/-- Example `Ex:nisohats`: $T_{1,5,29}$ and $T_{7,5,29}$ both have boundary type $(1, 1, 29)$, yet
are not pointed-oriented isomorphic because $5 \nmid 7 - 1 = 6$. -/
theorem example_nisohats :
    let T₁ := genHat 1 5 29 (by decide) (by decide)
    let T₂ := genHat 7 5 29 (by decide) (by decide)
    T₁.boundaryType = ![1, 1, 29] ∧
    T₂.boundaryType = ![1, 1, 29] ∧
    ¬ PointedOrientedIso T₁ T₂ := by
  intro T₁ T₂
  have hrep1 : IsRepHatParams 1 5 29 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hrep2 : IsRepHatParams 7 5 29 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hbt1 : T₁.boundaryType = ![1, 1, 29] := by
    dsimp [T₁]; rw [genHat_boundaryType]
    have hg1 : Int.gcd (1 : ℤ) (5 : ℕ) = 1 := by decide
    have hg2 : ((29 : ℕ) - (1 : ℤ)).gcd (5 : ℕ) = 1 := by decide
    rw [hg1, hg2, oddPartNat_eq_of_odd_decide (n := 1) (by decide),
      oddPartNat_eq_of_odd_decide (n := 29) (by decide)]
  have hbt2 : T₂.boundaryType = ![1, 1, 29] := by
    dsimp [T₂]; rw [genHat_boundaryType]
    have hg1 : Int.gcd (7 : ℤ) (5 : ℕ) = 1 := by decide
    have hg2 : ((29 : ℕ) - (7 : ℤ)).gcd (5 : ℕ) = 1 := by decide
    rw [hg1, hg2, oddPartNat_eq_of_odd_decide (n := 1) (by decide),
      oddPartNat_eq_of_odd_decide (n := 29) (by decide)]
  have hn12 : ¬ PointedOrientedIso T₁ T₂ := by
    rw [(proposition_hathat hrep1 hrep2).2]
    rintro ⟨-, -, k, -, heq⟩; omega
  exact ⟨hbt1, hbt2, hn12⟩

/-! ## Encoding Triples and Theorem `T:charactdyadtrs` -/

/-- Encoding triple condition on $(i, j, m) \in \mathbb{Z} \times \mathbb{N} \times \mathbb{N}$:
$j$ and $m$ are positive odd integers and $i \in \{1, 3, \dots, 2j - 1\}$. -/
def IsEncodingTriple (i : ℤ) (j m : ℕ) : Prop :=
  Odd i ∧ 1 ≤ i ∧ i ≤ 2 * (j : ℤ) - 1 ∧ 0 < j ∧ Odd j ∧ 0 < m ∧ Odd m

/-- Definitional formula for `IsEncodingTriple`. -/
theorem isEncodingTriple_def (i : ℤ) (j m : ℕ) :
    IsEncodingTriple i j m ↔
      Odd i ∧ 1 ≤ i ∧ i ≤ 2 * (j : ℤ) - 1 ∧ 0 < j ∧ Odd j ∧ 0 < m ∧ Odd m := Iff.rfl

/-- Every encoding triple gives representative-hat parameters. -/
theorem IsEncodingTriple.isRepHatParams {i : ℤ} {j m : ℕ} (h : IsEncodingTriple i j m) :
    IsRepHatParams i j m :=
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- For $r \in \mathrm{Fin}\, j$ and positive odd $j, m$, `(repOddIndex r.1, j, m)` is an encoding
triple. -/
theorem isEncodingTriple_repOddIndex {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (hj_odd : Odd j) (hm_odd : Odd m) (r : Fin j) :
    IsEncodingTriple (repOddIndex r.1) j m :=
  ⟨repOddIndex_odd r.1, (repOddIndex_bounds r).1, (repOddIndex_bounds r).2,
    hj, hj_odd, hm, hm_odd⟩

/-- Every encoding triple $(i, j, m)$ has $i = \mathrm{repOddIndex}(r)$ for a unique
$r \in \mathrm{Fin}\, j$. -/
theorem exists_fin_of_isEncodingTriple {i : ℤ} {j m : ℕ} (h : IsEncodingTriple i j m) :
    ∃ r : Fin j, i = repOddIndex r.1 := by
  obtain ⟨⟨a, rfl⟩, hlo, hhi, hj, -, -, -⟩ := h
  have ha : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨a.toNat, by omega⟩, ?_⟩
  rw [repOddIndex_def, ha]

/-- A pointed dyadic triangle: a non-degenerate dyadic triangle $T$ together with a distinguished
(pointed) vertex $P \in \{T.A, T.B, T.C\}$. -/
@[ext] structure PointedDyadicTriangle where
  /-- Underlying non-degenerate dyadic triangle. -/
  triangle : DyadicTriangle
  /-- Distinguished pointed vertex of `triangle`. -/
  pointed : DyadicPlane
  /-- Membership of `pointed` in `triangle.verts`. -/
  pointed_mem : pointed ∈ triangle.verts

namespace PointedDyadicTriangle

private def dyadicMidEquivCast {S₁ S₂ T₁ T₂ : Set DyadicPlane}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (e : S₁ ≃∘ T₁) : S₂ ≃∘ T₂ := by
  cases hS; cases hT; exact e

private theorem dyadicMidEquivCast_apply {S₁ S₂ T₁ T₂ : Set DyadicPlane}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (e : S₁ ≃∘ T₁) (x : S₂) :
    (dyadicMidEquivCast hS hT e x : DyadicPlane) = (e ⟨x.1, hS ▸ x.2⟩ : DyadicPlane) := by
  cases hS; cases hT; rfl

/-- Reorder the vertices of `PT.triangle` cyclically so that `PT.pointed` is placed first,
preserving vertex orientation (`signedArea` and `IsClockwise`) and carrier set. -/
noncomputable def toOrderedTriangle (PT : PointedDyadicTriangle) : DyadicTriangle :=
  @dite DyadicTriangle (PT.pointed = PT.triangle.A) (Classical.propDecidable _)
    (fun _ ↦ PT.triangle)
    (fun _ ↦
      @dite DyadicTriangle (PT.pointed = PT.triangle.B) (Classical.propDecidable _)
        (fun _ ↦
          { A := PT.triangle.B
            B := PT.triangle.C
            C := PT.triangle.A
            noncollinear := by
              have hs : det2 (embedReal 2 PT.triangle.C - embedReal 2 PT.triangle.B)
                  (embedReal 2 PT.triangle.A - embedReal 2 PT.triangle.B) =
                  det2 (embedReal 2 PT.triangle.B - embedReal 2 PT.triangle.A)
                    (embedReal 2 PT.triangle.C - embedReal 2 PT.triangle.A) := by
                simp only [det2_def, Pi.sub_apply]; ring
              rw [hs]; exact PT.triangle.noncollinear })
        (fun _ ↦
          { A := PT.triangle.C
            B := PT.triangle.A
            C := PT.triangle.B
            noncollinear := by
              have hs : det2 (embedReal 2 PT.triangle.A - embedReal 2 PT.triangle.C)
                  (embedReal 2 PT.triangle.B - embedReal 2 PT.triangle.C) =
                  det2 (embedReal 2 PT.triangle.B - embedReal 2 PT.triangle.A)
                    (embedReal 2 PT.triangle.C - embedReal 2 PT.triangle.A) := by
                simp only [det2_def, Pi.sub_apply]; ring
              rw [hs]; exact PT.triangle.noncollinear }))

@[simp] theorem toOrderedTriangle_A (PT : PointedDyadicTriangle) :
    PT.toOrderedTriangle.A = PT.pointed := by
  classical
  dsimp [toOrderedTriangle]
  split_ifs with hA hB
  · exact hA.symm
  · exact hB.symm
  · have hm := PT.pointed_mem
    simp only [DyadicTriangle.verts_def, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd h hA
    · exact absurd h hB
    · exact h.symm

theorem toOrderedTriangle_verts (PT : PointedDyadicTriangle) :
    PT.toOrderedTriangle.verts = PT.triangle.verts := by
  classical
  dsimp [toOrderedTriangle]
  split_ifs with hA hB
  · rfl
  · rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [DyadicTriangle.verts_def, DyadicTriangle.verts_def]
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem toOrderedTriangle_carrier (PT : PointedDyadicTriangle) :
    PT.toOrderedTriangle.carrier = PT.triangle.carrier := by
  rw [DyadicTriangle.carrier_def, DyadicTriangle.carrier_def, PT.toOrderedTriangle_verts]

theorem toOrderedTriangle_signedArea (PT : PointedDyadicTriangle) :
    PT.toOrderedTriangle.signedArea = PT.triangle.signedArea := by
  classical
  dsimp [toOrderedTriangle]
  split_ifs with hA hB
  · rfl
  · rw [DyadicTriangle.signedArea_def, DyadicTriangle.signedArea_def]
    simp only [det2_def, Pi.sub_apply]; ring
  · rw [DyadicTriangle.signedArea_def, DyadicTriangle.signedArea_def]
    simp only [det2_def, Pi.sub_apply]; ring

theorem toOrderedTriangle_isClockwise_iff (PT : PointedDyadicTriangle) :
    PT.toOrderedTriangle.IsClockwise ↔ PT.triangle.IsClockwise := by
  rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def,
    PT.toOrderedTriangle_signedArea]

/-- Constructor for a pointed dyadic triangle from a generalized hat `genHat i j m hj hm` pointed
at the origin $(0, 0)$. -/
def ofHat (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) : PointedDyadicTriangle where
  triangle := genHat i j m hj hm
  pointed := mkVec2 0 0
  pointed_mem := (genHat i j m hj hm).A_mem_verts

@[simp] theorem ofHat_toOrderedTriangle (i : ℤ) (j m : ℕ) (hj : 0 < j) (hm : 0 < m) :
    (ofHat i j m hj hm).toOrderedTriangle = genHat i j m hj hm :=
  dite_eq_left rfl

/-- Two pointed dyadic triangles are pointed-oriented isomorphic if their cyclically ordered
triangles are `PointedOrientedIso` (equivalently, there is an orientation-preserving affine
equivalence sending one carrier onto the other and mapping `PT₁.pointed` to `PT₂.pointed`). -/
def IsPointedIso (PT₁ PT₂ : PointedDyadicTriangle) : Prop :=
  PointedOrientedIso PT₁.toOrderedTriangle PT₂.toOrderedTriangle

/-- Definitional formula for `PointedDyadicTriangle.IsPointedIso`. -/
theorem isPointedIso_def (PT₁ PT₂ : PointedDyadicTriangle) :
    PT₁.IsPointedIso PT₂ ↔ PointedOrientedIso PT₁.toOrderedTriangle PT₂.toOrderedTriangle :=
  Iff.rfl

theorem isPointedIso_refl (PT : PointedDyadicTriangle) : PT.IsPointedIso PT :=
  pointedOrientedIso_refl _

theorem isPointedIso_symm {PT₁ PT₂ : PointedDyadicTriangle} (h : PT₁.IsPointedIso PT₂) :
    PT₂.IsPointedIso PT₁ :=
  pointedOrientedIso_symm h

theorem isPointedIso_trans {PT₁ PT₂ PT₃ : PointedDyadicTriangle}
    (h₁ : PT₁.IsPointedIso PT₂) (h₂ : PT₂.IsPointedIso PT₃) :
    PT₁.IsPointedIso PT₃ :=
  pointedOrientedIso_trans h₁ h₂

/-- When `PT₁` and `PT₂` have the same orientation of vertices, `PT₁.IsPointedIso PT₂` holds if and
only if there is a $\circ$-isomorphism
$\iota : PT_1.\mathrm{triangle}.\mathrm{carrier} \simeq_\circ
PT_2.\mathrm{triangle}.\mathrm{carrier}$
mapping $PT_1.\mathrm{pointed} \mapsto PT_2.\mathrm{pointed}$ whose unique affine extension has
positive determinant. -/
theorem isPointedIso_iff_exists_pointed_det_pos {PT₁ PT₂ : PointedDyadicTriangle}
    (horient : PT₁.triangle.IsClockwise ↔ PT₂.triangle.IsClockwise) :
    PT₁.IsPointedIso PT₂ ↔
      ∃ (ι : PT₁.triangle.carrier ≃∘ PT₂.triangle.carrier)
        (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
        0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
        dyadicAffineOfMatrix M b '' PT₁.triangle.carrier = PT₂.triangle.carrier ∧
        (∀ x : PT₁.triangle.carrier, (ι x : DyadicPlane) = dyadicAffineOfMatrix M b x.1) ∧
        dyadicAffineOfMatrix M b PT₁.pointed = PT₂.pointed := by
  let T₁ := PT₁.toOrderedTriangle
  let T₂ := PT₂.toOrderedTriangle
  have horient' : T₁.IsClockwise ↔ T₂.IsClockwise :=
    PT₁.toOrderedTriangle_isClockwise_iff.trans
      (horient.trans PT₂.toOrderedTriangle_isClockwise_iff.symm)
  constructor
  · rintro ⟨ι, M, b, hdet, himg, hι, hA, -, -⟩
    have hcar1 : T₁.carrier = PT₁.triangle.carrier := PT₁.toOrderedTriangle_carrier
    have hcar2 : T₂.carrier = PT₂.triangle.carrier := PT₂.toOrderedTriangle_carrier
    refine ⟨dyadicMidEquivCast hcar1 hcar2 ι, M, b, hdet, ?_, ?_, ?_⟩
    · rwa [← hcar1, ← hcar2]
    · intro x
      rw [dyadicMidEquivCast_apply]
      exact hι ⟨x.1, hcar1.symm.subset x.2⟩
    · rw [← PT₁.toOrderedTriangle_A, ← PT₂.toOrderedTriangle_A]; exact hA
  · rintro ⟨ι', M, b, hdet, himg, hι', hpt⟩
    let φ := dyadicAffineOfMatrix M b
    have hcar1 : T₁.carrier = PT₁.triangle.carrier := PT₁.toOrderedTriangle_carrier
    have hcar2 : T₂.carrier = PT₂.triangle.carrier := PT₂.toOrderedTriangle_carrier
    let ι : T₁.carrier ≃∘ T₂.carrier := dyadicMidEquivCast hcar1.symm hcar2.symm ι'
    have hι : ∀ x : T₁.carrier, (ι x : DyadicPlane) = dyadicAffineOfMatrix M b x.1 := by
      intro x
      rw [dyadicMidEquivCast_apply]
      exact hι' ⟨x.1, hcar1.subset x.2⟩
    have hA : φ T₁.A = T₂.A := by
      rw [PT₁.toOrderedTriangle_A, PT₂.toOrderedTriangle_A]; exact hpt
    have hwB := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.B, T₁.B_mem_carrier⟩).mp
      (Or.inr (Or.inl rfl))
    have hwC := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.C, T₁.C_mem_carrier⟩).mp
      (Or.inr (Or.inr rfl))
    rw [hι ⟨T₁.B, T₁.B_mem_carrier⟩] at hwB
    rw [hι ⟨T₁.C, T₁.C_mem_carrier⟩] at hwC
    have hAB : φ T₁.A ≠ φ T₁.B := fun he ↦ T₁.A_ne_B (φ.injective he)
    have hAC : φ T₁.A ≠ φ T₁.C := fun he ↦ T₁.A_ne_C (φ.injective he)
    have hBC : φ T₁.B ≠ φ T₁.C := fun he ↦ T₁.B_ne_C (φ.injective he)
    have hB : φ T₁.B = T₂.B := by
      rcases hwB with h | h | h
      · exact absurd (hA.trans h.symm) hAB
      · exact h
      · exfalso
        have hC : φ T₁.C = T₂.B := by
          rcases hwC with hc | hc | hc
          · exact absurd (hA.trans hc.symm) hAC
          · exact hc
          · exact absurd (h.trans hc.symm) hBC
        let T₂swap : DyadicTriangle :=
          { A := T₂.A
            B := T₂.C
            C := T₂.B
            noncollinear := by
              have hs : det2 (embedReal 2 T₂.C - embedReal 2 T₂.A)
                  (embedReal 2 T₂.B - embedReal 2 T₂.A) =
                  -det2 (embedReal 2 T₂.B - embedReal 2 T₂.A)
                    (embedReal 2 T₂.C - embedReal 2 T₂.A) := by
                simp only [det2_def, Pi.sub_apply]; ring
              rw [hs]; exact neg_ne_zero.mpr T₂.noncollinear }
        have hro := remark_orient (T := T₁) (T' := T₂swap) M b hA h hC
        have hcw_1 : T₁.IsClockwise ↔ T₂swap.IsClockwise := hro.2.1 hdet
        have hcw_swap : T₂swap.IsClockwise ↔ ¬ T₂.IsClockwise := by
          rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def,
            DyadicTriangle.signedArea_def, DyadicTriangle.signedArea_def]
          change (1 / 2 : ℝ) * det2 (embedReal 2 T₂.C - embedReal 2 T₂.A)
              (embedReal 2 T₂.B - embedReal 2 T₂.A) < 0 ↔
            ¬ (1 / 2 : ℝ) * det2 (embedReal 2 T₂.B - embedReal 2 T₂.A)
              (embedReal 2 T₂.C - embedReal 2 T₂.A) < 0
          have hs : det2 (embedReal 2 T₂.C - embedReal 2 T₂.A)
              (embedReal 2 T₂.B - embedReal 2 T₂.A) =
              -det2 (embedReal 2 T₂.B - embedReal 2 T₂.A)
                (embedReal 2 T₂.C - embedReal 2 T₂.A) := by
            simp only [det2_def, Pi.sub_apply]; ring
          have hnz : (1 / 2 : ℝ) * det2 (embedReal 2 T₂.B - embedReal 2 T₂.A)
              (embedReal 2 T₂.C - embedReal 2 T₂.A) ≠ 0 :=
            mul_ne_zero (by norm_num) T₂.noncollinear
          rw [hs]
          rcases lt_trichotomy ((1 / 2 : ℝ) * det2 (embedReal 2 T₂.B - embedReal 2 T₂.A)
              (embedReal 2 T₂.C - embedReal 2 T₂.A)) 0 with hlt | heq | hgt
          · constructor
            · intro h1; linarith
            · intro h1; exact absurd hlt h1
          · exact absurd heq hnz
          · constructor
            · intro _ h1; linarith
            · intro _; linarith
        tauto
    have hC : φ T₁.C = T₂.C := by
      rcases hwC with hc | hc | hc
      · exact absurd (hA.trans hc.symm) hAC
      · exact absurd (hB.trans hc.symm) hBC
      · exact hc
    refine ⟨ι, M, b, hdet, ?_, hι, hA, hB, hC⟩
    rwa [hcar1, hcar2]

/-- Reflection of a pointed dyadic triangle across the $x$-axis, reversing vertex orientation
while preserving the pointed vertex. -/
noncomputable def reflectX (PT : PointedDyadicTriangle) : PointedDyadicTriangle where
  triangle := PT.triangle.map reflX_affineEquiv
  pointed := reflX_affineEquiv PT.pointed
  pointed_mem := by
    have hm := PT.pointed_mem
    simp only [DyadicTriangle.verts_def, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (congrArg reflX_affineEquiv h)
    · exact Or.inr (Or.inl (congrArg reflX_affineEquiv h))
    · exact Or.inr (Or.inr (congrArg reflX_affineEquiv h))

theorem reflectX_isClockwise_iff (PT : PointedDyadicTriangle) :
    PT.reflectX.triangle.IsClockwise ↔ ¬ PT.triangle.IsClockwise := by
  have hsa : PT.reflectX.triangle.signedArea = -PT.triangle.signedArea := by
    change (PT.triangle.map reflX_affineEquiv).signedArea = -PT.triangle.signedArea
    rw [reflX_affineEquiv_def, PT.triangle.signedArea_map_of_matrix _ 0, mkGL2_val, det_mkMat2]
    simp [toRealHom_apply]
  rw [DyadicTriangle.isClockwise_def, DyadicTriangle.isClockwise_def, hsa]
  rcases lt_trichotomy PT.triangle.signedArea 0 with hlt | heq | hgt
  · constructor
    · intro h1; linarith
    · intro h1; exact absurd hlt h1
  · exact absurd heq PT.triangle.signedArea_ne_zero
  · constructor
    · intro _ h1; linarith
    · intro _; linarith

private theorem reflectX_reflectX (PT : PointedDyadicTriangle) :
    PT.reflectX.reflectX = PT := by
  let Mrx : GL (Fin 2) DyadicRat := mkGL2 1 0 0 (-1) (by norm_num)
  have hMrx_sq : Mrx * Mrx = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Mrx, Matrix.mul_apply, Fin.sum_univ_two]
  have hrx_inv : reflX_affineEquiv.trans reflX_affineEquiv =
      AffineEquiv.refl DyadicRat DyadicPlane := by
    rw [reflX_affineEquiv_def]
    change (dyadicAffineOfMatrix Mrx 0).trans (dyadicAffineOfMatrix Mrx 0) = _
    rw [dyadicAffineOfMatrix_trans, hMrx_sq, Matrix.zero_vecMul, add_zero]
    ext p; simp [dyadicAffineOfMatrix_apply]
  apply PointedDyadicTriangle.ext
  · apply DyadicTriangle.ext <;>
      exact congrFun (congrArg DFunLike.coe hrx_inv) _
  · exact congrFun (congrArg DFunLike.coe hrx_inv) PT.pointed

theorem isPointedIso_reflectX_iff (PT₁ PT₂ : PointedDyadicTriangle) :
    PT₁.reflectX.IsPointedIso PT₂.reflectX ↔ PT₁.IsPointedIso PT₂ := by
  let Mrx : GL (Fin 2) DyadicRat := mkGL2 1 0 0 (-1) (by norm_num)
  have hMrx_sq : Mrx * Mrx = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Mrx, Matrix.mul_apply, Fin.sum_univ_two]
  have hrx_inv : reflX_affineEquiv.trans reflX_affineEquiv =
      AffineEquiv.refl DyadicRat DyadicPlane := by
    rw [reflX_affineEquiv_def]
    change (dyadicAffineOfMatrix Mrx 0).trans (dyadicAffineOfMatrix Mrx 0) = _
    rw [dyadicAffineOfMatrix_trans, hMrx_sq, Matrix.zero_vecMul, add_zero]
    ext p; simp [dyadicAffineOfMatrix_apply]
  have hf : ∀ Q₁ Q₂ : PointedDyadicTriangle,
      Q₁.IsPointedIso Q₂ → Q₁.reflectX.IsPointedIso Q₂.reflectX := by
    intro Q₁ Q₂ hq
    have hor1 : Q₁.triangle.IsClockwise ↔ Q₂.triangle.IsClockwise := by
      obtain ⟨_, M, b, hdet, -, -, hA, hB, hC⟩ := hq
      have hro := remark_orient M b hA hB hC
      exact Q₁.toOrderedTriangle_isClockwise_iff.symm.trans
        ((hro.2.1 hdet).trans Q₂.toOrderedTriangle_isClockwise_iff)
    have hor2 : Q₁.reflectX.triangle.IsClockwise ↔ Q₂.reflectX.triangle.IsClockwise := by
      rw [Q₁.reflectX_isClockwise_iff, Q₂.reflectX_isClockwise_iff]; exact not_congr hor1
    obtain ⟨ι, M, b, hdet, himg, hι, hpt⟩ := (isPointedIso_iff_exists_pointed_det_pos hor1).mp hq
    rw [isPointedIso_iff_exists_pointed_det_pos hor2]
    let e₁ : Q₁.reflectX.triangle.carrier ≃∘ Q₁.triangle.carrier :=
      (Q₁.triangle.carrierEquivMap reflX_affineEquiv).symm
    let e₂ : Q₂.triangle.carrier ≃∘ Q₂.reflectX.triangle.carrier :=
      Q₂.triangle.carrierEquivMap reflX_affineEquiv
    let M' : GL (Fin 2) DyadicRat := Mrx * (M * Mrx)
    let b' : DyadicPlane := Matrix.vecMul b (Mrx : Matrix (Fin 2) (Fin 2) DyadicRat)
    have hφ' : dyadicAffineOfMatrix M' b' =
        reflX_affineEquiv.trans ((dyadicAffineOfMatrix M b).trans reflX_affineEquiv) := by
      rw [reflX_affineEquiv_def]
      change dyadicAffineOfMatrix (Mrx * (M * Mrx))
          (Matrix.vecMul b (Mrx : Matrix (Fin 2) (Fin 2) DyadicRat)) =
        (dyadicAffineOfMatrix Mrx 0).trans
          ((dyadicAffineOfMatrix M b).trans (dyadicAffineOfMatrix Mrx 0))
      rw [dyadicAffineOfMatrix_trans, dyadicAffineOfMatrix_trans, Matrix.zero_vecMul,
        zero_add, add_zero]
    have hdet' : 0 < (M' : Matrix (Fin 2) (Fin 2) DyadicRat).det := by
      have hmr : (Mrx : Matrix (Fin 2) (Fin 2) DyadicRat).det = -1 := by
        rw [mkGL2_val, det_mkMat2]; norm_num
      dsimp [M']; rw [Matrix.det_mul, Matrix.det_mul, hmr]; nlinarith
    refine ⟨(e₁.trans ι).trans e₂, M', b', hdet', ?_, ?_, ?_⟩
    · rw [hφ']
      change (reflX_affineEquiv.trans ((dyadicAffineOfMatrix M b).trans reflX_affineEquiv)) ''
          (Q₁.triangle.map reflX_affineEquiv).carrier =
        (Q₂.triangle.map reflX_affineEquiv).carrier
      rw [Q₁.triangle.carrier_map, Q₂.triangle.carrier_map]
      ext p; simp only [AffineEquiv.coe_trans, Function.comp_apply, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hxx : reflX_affineEquiv (reflX_affineEquiv x) = x :=
          congrFun (congrArg DFunLike.coe hrx_inv) x
        rw [hxx]
        have hmx : dyadicAffineOfMatrix M b x ∈ Q₂.triangle.carrier :=
          himg ▸ Set.mem_image_of_mem (dyadicAffineOfMatrix M b) hx
        exact ⟨dyadicAffineOfMatrix M b x, hmx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ (dyadicAffineOfMatrix M b) '' Q₁.triangle.carrier := by rwa [himg]
        rcases hy' with ⟨x, hx, rfl⟩
        have hxx : reflX_affineEquiv (reflX_affineEquiv x) = x :=
          congrFun (congrArg DFunLike.coe hrx_inv) x
        exact ⟨reflX_affineEquiv x, ⟨x, hx, rfl⟩, by rw [hxx]⟩
    · intro x
      rw [hφ']
      have h1 : (e₁ x).1 = reflX_affineEquiv x.1 := by
        have hsym : reflX_affineEquiv (e₁ x).1 = x.1 :=
          congrArg Subtype.val ((Q₁.triangle.carrierEquivMap reflX_affineEquiv).apply_symm_apply x)
        calc (e₁ x).1 = reflX_affineEquiv (reflX_affineEquiv (e₁ x).1) :=
              (congrFun (congrArg DFunLike.coe hrx_inv) (e₁ x).1).symm
          _ = reflX_affineEquiv x.1 := congrArg reflX_affineEquiv hsym
      have h2 : (e₂ (ι (e₁ x))).1 = reflX_affineEquiv (ι (e₁ x)).1 := rfl
      change (e₂ (ι (e₁ x))).1 =
        reflX_affineEquiv (dyadicAffineOfMatrix M b (reflX_affineEquiv x.1))
      rw [h2, hι (e₁ x), h1]
    · rw [hφ']
      change reflX_affineEquiv (dyadicAffineOfMatrix M b
        (reflX_affineEquiv (reflX_affineEquiv Q₁.pointed))) = reflX_affineEquiv Q₂.pointed
      have hxx : reflX_affineEquiv (reflX_affineEquiv Q₁.pointed) = Q₁.pointed :=
        congrFun (congrArg DFunLike.coe hrx_inv) Q₁.pointed
      rw [hxx, hpt]
  constructor
  · intro h
    have h1 := hf PT₁.reflectX PT₂.reflectX h
    have hrr : ∀ Q : PointedDyadicTriangle, Q.reflectX.reflectX = Q := fun Q ↦ by
      apply PointedDyadicTriangle.ext
      · apply DyadicTriangle.ext <;>
          exact congrFun (congrArg DFunLike.coe hrx_inv) _
      · exact congrFun (congrArg DFunLike.coe hrx_inv) Q.pointed
    rwa [hrr PT₁, hrr PT₂] at h1
  · exact hf PT₁ PT₂

/-- The class $\mathcal{R}(PT)$ of all representative hat triples $(i, j, m)$ whose representative
hat $T_{i,j,m}$ is pointed-oriented isomorphic to `PT`. -/
def repHatSet (PT : PointedDyadicTriangle) : Set (ℤ × ℕ × ℕ) :=
  { t | IsRepHatParams t.1 t.2.1 t.2.2 ∧
    ∃ (hj : 0 < t.2.1) (hm : 0 < t.2.2), PT.IsPointedIso (ofHat t.1 t.2.1 t.2.2 hj hm) }

/-- Definitional formula for `PointedDyadicTriangle.repHatSet`. -/
theorem repHatSet_def (PT : PointedDyadicTriangle) (i : ℤ) (j m : ℕ) :
    (i, j, m) ∈ PT.repHatSet ↔
      IsRepHatParams i j m ∧
      ∃ (hj : 0 < j) (hm : 0 < m), PT.IsPointedIso (ofHat i j m hj hm) :=
  Iff.rfl

/-- Every clockwise pointed dyadic triangle admits a unique encoding triple in `PT.repHatSet`. -/
theorem existsUnique_encodingTriple_mem_repHatSet {PT : PointedDyadicTriangle}
    (hPT : PT.triangle.IsClockwise) :
    ∃! t : ℤ × ℕ × ℕ, IsEncodingTriple t.1 t.2.1 t.2.2 ∧ t ∈ PT.repHatSet := by
  have hord_cw : PT.toOrderedTriangle.IsClockwise :=
    PT.toOrderedTriangle_isClockwise_iff.mpr hPT
  obtain ⟨i, j, m, hj, hm, M, b, hrep, hdet, hmap, hA, -⟩ :=
    theorem_reprhats_pointed_clockwise hord_cw
  let ι : PT.toOrderedTriangle.carrier ≃∘ (genHat i j m hj hm).carrier :=
    dyadicMidEquivCast rfl (congrArg DyadicTriangle.carrier hmap)
      (PT.toOrderedTriangle.carrierEquivMap (dyadicAffineOfMatrix M b))
  have hiso1 : PT.IsPointedIso (ofHat i j m hj hm) := by
    rw [isPointedIso_def, ofHat_toOrderedTriangle]
    refine ⟨ι, M, b, hdet, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← PT.toOrderedTriangle.carrier_map _, hmap]
    · intro x
      rw [dyadicMidEquivCast_apply]
      rfl
    · exact (congrArg DyadicTriangle.A hmap).trans (genHat_A i j m hj hm)
    · exact (congrArg DyadicTriangle.B hmap).trans (genHat_B i j m hj hm)
    · exact (congrArg DyadicTriangle.C hmap).trans (genHat_C i j m hj hm)
  have hj_odd : Odd j := hrep.2.2.1
  have hm_odd : Odd m := hrep.2.2.2.2
  obtain ⟨r, hr_iso, hr_uniq⟩ := (corollary_nonisomhats hj hm hj_odd hm_odd).1 i hrep.1
  let t₀ : ℤ × ℕ × ℕ := (repOddIndex r.1, j, m)
  have henc₀ : IsEncodingTriple t₀.1 t₀.2.1 t₀.2.2 :=
    isEncodingTriple_repOddIndex hj hm hj_odd hm_odd r
  have hiso₀ : PT.IsPointedIso (ofHat t₀.1 t₀.2.1 t₀.2.2 hj hm) :=
    isPointedIso_trans hiso1 (by simpa [isPointedIso_def, ofHat_toOrderedTriangle] using hr_iso)
  refine ⟨t₀, ⟨henc₀, henc₀.isRepHatParams, hj, hm, hiso₀⟩, ?_⟩
  rintro ⟨i', j', m'⟩ ⟨henc', -, hj', hm', hiso'⟩
  have hhat_iso : PointedOrientedIso (genHat t₀.1 j m hj hm) (genHat i' j' m' hj' hm') := by
    have ht := isPointedIso_trans (isPointedIso_symm hiso₀) hiso'
    simpa [isPointedIso_def, ofHat_toOrderedTriangle] using ht
  obtain ⟨rfl, rfl, -⟩ :=
    ((proposition_hathat henc₀.isRepHatParams henc'.isRepHatParams).2).mp hhat_iso
  obtain ⟨r', hri'⟩ := exists_fin_of_isEncodingTriple henc'
  dsimp only at hri'
  have hr'_eq : r' = r := hr_uniq r' (by
    have ht := isPointedIso_trans (isPointedIso_symm hiso1) hiso'
    simpa [isPointedIso_def, ofHat_toOrderedTriangle, hri'] using ht)
  rw [hri', hr'_eq]

/-- Explicit description of $\mathcal{R}(PT)$ for a clockwise pointed dyadic triangle `PT` with
canonical encoding triple `(i₀, j₀, m₀)`: it consists precisely of `(i₀ + j₀ * k, j₀, m₀)` as `k`
ranges over even integers. -/
theorem mem_repHatSet_iff_of_encodingTriple {PT : PointedDyadicTriangle}
    {i₀ : ℤ} {j₀ m₀ : ℕ} (henc : IsEncodingTriple i₀ j₀ m₀)
    (hmem : (i₀, j₀, m₀) ∈ PT.repHatSet) (i : ℤ) (j m : ℕ) :
    (i, j, m) ∈ PT.repHatSet ↔ j = j₀ ∧ m = m₀ ∧ ∃ k : ℤ, Even k ∧ i = i₀ + (j₀ : ℤ) * k := by
  obtain ⟨-, hj₀, hm₀, hiso₀⟩ := hmem
  constructor
  · rintro ⟨hrep, hj, hm, hiso⟩
    have hhat : PointedOrientedIso (genHat i₀ j₀ m₀ hj₀ hm₀) (genHat i j m hj hm) := by
      have ht := isPointedIso_trans (isPointedIso_symm hiso₀) hiso
      simpa [isPointedIso_def, ofHat_toOrderedTriangle] using ht
    exact ((proposition_hathat henc.isRepHatParams hrep).2).mp hhat
  · rintro ⟨hj_eq, hm_eq, k, hk, hi_eq⟩
    have hi_odd : Odd (i₀ + (j₀ : ℤ) * k) := by
      obtain ⟨a, ha⟩ := henc.1
      obtain ⟨b, hb⟩ := hk
      exact ⟨a + (j₀ : ℤ) * b, by rw [ha, hb]; ring⟩
    have hrep : IsRepHatParams (i₀ + (j₀ : ℤ) * k) j₀ m₀ :=
      ⟨hi_odd, hj₀, henc.2.2.2.2.1, hm₀, henc.2.2.2.2.2.2⟩
    have hhat : PointedOrientedIso (genHat i₀ j₀ m₀ hj₀ hm₀)
        (genHat (i₀ + (j₀ : ℤ) * k) j₀ m₀ hj₀ hm₀) :=
      ((proposition_hathat henc.isRepHatParams hrep).2).mpr ⟨rfl, rfl, k, hk, rfl⟩
    simp only [hj_eq, hm_eq, hi_eq]
    refine ⟨hrep, hj₀, hm₀, isPointedIso_trans hiso₀ ?_⟩
    simpa [isPointedIso_def, ofHat_toOrderedTriangle] using hhat

/-- The canonical encoding triple $(i, j, m)$ with $i \in \{1, 3, \dots, 2j - 1\}$ characterizing
the pointed-oriented isomorphism class of `PT` (via `PT.repHatSet` when `PT` is clockwise, and
via `PT.reflectX.repHatSet` when `PT` is counterclockwise). -/
noncomputable def encodingTriple (PT : PointedDyadicTriangle) : ℤ × ℕ × ℕ :=
  @dite (ℤ × ℕ × ℕ) PT.triangle.IsClockwise (Classical.propDecidable _)
    (fun hcw ↦ Classical.choose (existsUnique_encodingTriple_mem_repHatSet hcw))
    (fun hncw ↦ Classical.choose
      (existsUnique_encodingTriple_mem_repHatSet ((PT.reflectX_isClockwise_iff).mpr hncw)))

private theorem encodingTriple_of_isClockwise {PT : PointedDyadicTriangle}
    (hcw : PT.triangle.IsClockwise) :
    PT.encodingTriple = Classical.choose (existsUnique_encodingTriple_mem_repHatSet hcw) :=
  dite_eq_left hcw

private theorem encodingTriple_of_not_isClockwise {PT : PointedDyadicTriangle}
    (hncw : ¬ PT.triangle.IsClockwise) :
    PT.encodingTriple = Classical.choose
      (existsUnique_encodingTriple_mem_repHatSet ((PT.reflectX_isClockwise_iff).mpr hncw)) :=
  dite_eq_right hncw

/-- The encoding triple of any pointed dyadic triangle satisfies `IsEncodingTriple`. -/
theorem encodingTriple_isEncodingTriple (PT : PointedDyadicTriangle) :
    IsEncodingTriple PT.encodingTriple.1 PT.encodingTriple.2.1 PT.encodingTriple.2.2 := by
  by_cases hcw : PT.triangle.IsClockwise
  · rw [encodingTriple_of_isClockwise hcw]
    exact (Classical.choose_spec (existsUnique_encodingTriple_mem_repHatSet hcw)).1.1
  · rw [encodingTriple_of_not_isClockwise hcw]
    exact (Classical.choose_spec
      (existsUnique_encodingTriple_mem_repHatSet ((PT.reflectX_isClockwise_iff).mpr hcw))).1.1

/-- For a clockwise pointed dyadic triangle `PT`, its `encodingTriple` belongs to `PT.repHatSet`. -/
theorem encodingTriple_mem_repHatSet {PT : PointedDyadicTriangle}
    (hPT : PT.triangle.IsClockwise) :
    PT.encodingTriple ∈ PT.repHatSet := by
  rw [encodingTriple_of_isClockwise hPT]
  exact (Classical.choose_spec (existsUnique_encodingTriple_mem_repHatSet hPT)).1.2

/-- Uniqueness of the encoding triple in `PT.repHatSet` for a clockwise `PT`. -/
theorem encodingTriple_unique_of_isClockwise {PT : PointedDyadicTriangle}
    (hPT : PT.triangle.IsClockwise) {i : ℤ} {j m : ℕ}
    (henc : IsEncodingTriple i j m) (hmem : (i, j, m) ∈ PT.repHatSet) :
    (i, j, m) = PT.encodingTriple := by
  rw [encodingTriple_of_isClockwise hPT]
  exact (Classical.choose_spec (existsUnique_encodingTriple_mem_repHatSet hPT)).2
    (i, j, m) ⟨henc, hmem⟩

/-- For an encoding triple $(i, j, m)$, `(ofHat i j m hj hm).encodingTriple = (i, j, m)`. -/
theorem encodingTriple_ofHat_of_isEncodingTriple {i : ℤ} {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (henc : IsEncodingTriple i j m) :
    (ofHat i j m hj hm).encodingTriple = (i, j, m) := by
  have hcw : (ofHat i j m hj hm).triangle.IsClockwise := genHat_isClockwise i j m hj hm
  refine (encodingTriple_unique_of_isClockwise hcw henc ?_).symm
  exact ⟨henc.isRepHatParams, hj, hm, isPointedIso_refl _⟩

/-- Theorem `T:charactdyadtrs` (pointed triangle form): two pointed dyadic triangles with the same
orientation of vertices are pointed-oriented isomorphic if and only if they have the same encoding
triples. -/
theorem theorem_charactdyadtrs {PT₁ PT₂ : PointedDyadicTriangle}
    (horient : PT₁.triangle.IsClockwise ↔ PT₂.triangle.IsClockwise) :
    PT₁.IsPointedIso PT₂ ↔ PT₁.encodingTriple = PT₂.encodingTriple := by
  suffices hcw_case : ∀ Q₁ Q₂ : PointedDyadicTriangle,
      Q₁.triangle.IsClockwise → Q₂.triangle.IsClockwise →
      (Q₁.IsPointedIso Q₂ ↔ Q₁.encodingTriple = Q₂.encodingTriple) by
    by_cases h1 : PT₁.triangle.IsClockwise
    · exact hcw_case PT₁ PT₂ h1 (horient.mp h1)
    · have h2 : ¬ PT₂.triangle.IsClockwise := fun h2 ↦ h1 (horient.mpr h2)
      have hr1 : PT₁.reflectX.triangle.IsClockwise := (PT₁.reflectX_isClockwise_iff).mpr h1
      have hr2 : PT₂.reflectX.triangle.IsClockwise := (PT₂.reflectX_isClockwise_iff).mpr h2
      have henc1 : PT₁.encodingTriple = PT₁.reflectX.encodingTriple := by
        rw [encodingTriple_of_not_isClockwise h1, encodingTriple_of_isClockwise hr1]
      have henc2 : PT₂.encodingTriple = PT₂.reflectX.encodingTriple := by
        rw [encodingTriple_of_not_isClockwise h2, encodingTriple_of_isClockwise hr2]
      rw [← isPointedIso_reflectX_iff, henc1, henc2]
      exact hcw_case PT₁.reflectX PT₂.reflectX hr1 hr2
  intro Q₁ Q₂ hQ₁ hQ₂
  have hm₁ := encodingTriple_mem_repHatSet hQ₁
  have hm₂ := encodingTriple_mem_repHatSet hQ₂
  have henc₁ := encodingTriple_isEncodingTriple Q₁
  have henc₂ := encodingTriple_isEncodingTriple Q₂
  obtain ⟨-, hj₁, hm₁_pos, hiso₁⟩ := hm₁
  obtain ⟨-, hj₂, hm₂_pos, hiso₂⟩ := hm₂
  constructor
  · intro hiso
    have hmem12 : Q₁.encodingTriple ∈ Q₂.repHatSet := by
      refine ⟨henc₁.isRepHatParams, hj₁, hm₁_pos, ?_⟩
      exact isPointedIso_trans (isPointedIso_symm hiso) hiso₁
    exact encodingTriple_unique_of_isClockwise hQ₂ henc₁ hmem12
  · intro heq
    have hsame : PointedOrientedIso
        (genHat Q₁.encodingTriple.1 Q₁.encodingTriple.2.1 Q₁.encodingTriple.2.2 hj₁ hm₁_pos)
        (genHat Q₂.encodingTriple.1 Q₂.encodingTriple.2.1 Q₂.encodingTriple.2.2 hj₂ hm₂_pos) := by
      simp only [heq]
      exact pointedOrientedIso_refl _
    refine isPointedIso_trans hiso₁ (isPointedIso_trans ?_ (isPointedIso_symm hiso₂))
    simpa [isPointedIso_def, ofHat_toOrderedTriangle] using hsame

end PointedDyadicTriangle

/-- Theorem `T:charactdyadtrs` (explicit triangle-and-vertex form): two dyadic triangles
$T_1, T_2$ with distinguished vertices $P_1 \in T_1.\mathrm{verts}$, $P_2 \in T_2.\mathrm{verts}$
and the same orientation (`T₁.IsClockwise ↔ T₂.IsClockwise`) admit a pointed orientation-preserving
$\circ$-isomorphism (`∃ ι : T₁.carrier ≃∘ T₂.carrier, ...`) if and only if their pointed triangles
have the same encoding triples. -/
theorem theorem_charactdyadtrs_triangle {T₁ T₂ : DyadicTriangle}
    {P₁ P₂ : DyadicPlane} (hP₁ : P₁ ∈ T₁.verts) (hP₂ : P₂ ∈ T₂.verts)
    (horient : T₁.IsClockwise ↔ T₂.IsClockwise) :
    (∃ (ι : T₁.carrier ≃∘ T₂.carrier)
      (M : GL (Fin 2) DyadicRat) (b : DyadicPlane),
      0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det ∧
      dyadicAffineOfMatrix M b '' T₁.carrier = T₂.carrier ∧
      (∀ x : T₁.carrier, (ι x : DyadicPlane) = dyadicAffineOfMatrix M b x.1) ∧
      dyadicAffineOfMatrix M b P₁ = P₂) ↔
    (PointedDyadicTriangle.mk T₁ P₁ hP₁).encodingTriple =
      (PointedDyadicTriangle.mk T₂ P₂ hP₂).encodingTriple := by
  let PT₁ : PointedDyadicTriangle := ⟨T₁, P₁, hP₁⟩
  let PT₂ : PointedDyadicTriangle := ⟨T₂, P₂, hP₂⟩
  rw [← PointedDyadicTriangle.isPointedIso_iff_exists_pointed_det_pos (PT₁ := PT₁) (PT₂ := PT₂)
    horient]
  exact PointedDyadicTriangle.theorem_charactdyadtrs horient

/-! ## Intended-Domain Non-Vacuity Checks -/

/-- Non-vacuity check: for $(j, m) = (3, 5)$, the $3$ encoding triples $(1, 3, 5)$, $(3, 3, 5)$,
and $(5, 3, 5)$ are valid encoding triples whose representative hats are pairwise non-isomorphic as
pointed oriented triangles and recover their exact encoding triples. -/
theorem nonvacuity_encodingTriple_classes :
    let PT₁ := PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)
    let PT₃ := PointedDyadicTriangle.ofHat 3 3 5 (by decide) (by decide)
    let PT₅ := PointedDyadicTriangle.ofHat 5 3 5 (by decide) (by decide)
    IsEncodingTriple 1 3 5 ∧
    IsEncodingTriple 3 3 5 ∧
    IsEncodingTriple 5 3 5 ∧
    PT₁.encodingTriple = (1, 3, 5) ∧
    PT₃.encodingTriple = (3, 3, 5) ∧
    PT₅.encodingTriple = (5, 3, 5) ∧
    ¬ PT₁.IsPointedIso PT₃ ∧
    ¬ PT₁.IsPointedIso PT₅ ∧
    ¬ PT₃.IsPointedIso PT₅ := by
  intro PT₁ PT₃ PT₅
  have h1 : IsEncodingTriple 1 3 5 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have h3 : IsEncodingTriple 3 3 5 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have h5 : IsEncodingTriple 5 3 5 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have he1 : PT₁.encodingTriple = (1, 3, 5) :=
    PointedDyadicTriangle.encodingTriple_ofHat_of_isEncodingTriple (by decide) (by decide) h1
  have he3 : PT₃.encodingTriple = (3, 3, 5) :=
    PointedDyadicTriangle.encodingTriple_ofHat_of_isEncodingTriple (by decide) (by decide) h3
  have he5 : PT₅.encodingTriple = (5, 3, 5) :=
    PointedDyadicTriangle.encodingTriple_ofHat_of_isEncodingTriple (by decide) (by decide) h5
  have hor13 : PT₁.triangle.IsClockwise ↔ PT₃.triangle.IsClockwise :=
    ⟨fun _ ↦ genHat_isClockwise 3 3 5 (by decide) (by decide),
     fun _ ↦ genHat_isClockwise 1 3 5 (by decide) (by decide)⟩
  have hor15 : PT₁.triangle.IsClockwise ↔ PT₅.triangle.IsClockwise :=
    ⟨fun _ ↦ genHat_isClockwise 5 3 5 (by decide) (by decide),
     fun _ ↦ genHat_isClockwise 1 3 5 (by decide) (by decide)⟩
  have hor35 : PT₃.triangle.IsClockwise ↔ PT₅.triangle.IsClockwise :=
    ⟨fun _ ↦ genHat_isClockwise 5 3 5 (by decide) (by decide),
     fun _ ↦ genHat_isClockwise 3 3 5 (by decide) (by decide)⟩
  refine ⟨h1, h3, h5, he1, he3, he5, ?_, ?_, ?_⟩
  · rw [PointedDyadicTriangle.theorem_charactdyadtrs hor13, he1, he3]; decide
  · rw [PointedDyadicTriangle.theorem_charactdyadtrs hor15, he1, he5]; decide
  · rw [PointedDyadicTriangle.theorem_charactdyadtrs hor35, he3, he5]; decide

/-- Non-vacuity check in the counterclockwise orientation: reflecting $T_{1,3,5}$ and $T_{7,3,5}$
across the $x$-axis yields genuinely counterclockwise pointed triangles (`¬ IsClockwise`) that are
pointed-oriented isomorphic and share the encoding triple $(1, 3, 5)$. -/
theorem nonvacuity_counterclockwise_pointed :
    let PT₁ := (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).reflectX
    let PT₂ := (PointedDyadicTriangle.ofHat 7 3 5 (by decide) (by decide)).reflectX
    ¬ PT₁.triangle.IsClockwise ∧
    ¬ PT₂.triangle.IsClockwise ∧
    PT₁.encodingTriple = (1, 3, 5) ∧
    PT₂.encodingTriple = (1, 3, 5) ∧
    PT₁.IsPointedIso PT₂ := by
  intro PT₁ PT₂
  have hncw1 : ¬ PT₁.triangle.IsClockwise := by
    rw [PointedDyadicTriangle.reflectX_isClockwise_iff]
    exact not_not.mpr (genHat_isClockwise 1 3 5 (by decide) (by decide))
  have hncw2 : ¬ PT₂.triangle.IsClockwise := by
    rw [PointedDyadicTriangle.reflectX_isClockwise_iff]
    exact not_not.mpr (genHat_isClockwise 7 3 5 (by decide) (by decide))
  have hor : PT₁.triangle.IsClockwise ↔ PT₂.triangle.IsClockwise :=
    ⟨fun h ↦ absurd h hncw1, fun h ↦ absurd h hncw2⟩
  have h1 : IsEncodingTriple 1 3 5 := ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩
  have hrep7 : IsRepHatParams 7 3 5 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hiso_cw : (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).IsPointedIso
      (PointedDyadicTriangle.ofHat 7 3 5 (by decide) (by decide)) := by
    rw [PointedDyadicTriangle.isPointedIso_def,
      PointedDyadicTriangle.ofHat_toOrderedTriangle,
      PointedDyadicTriangle.ofHat_toOrderedTriangle,
      ((proposition_hathat h1.isRepHatParams hrep7).2)]
    exact ⟨rfl, rfl, 2, by decide, by norm_num⟩
  have hiso : PT₁.IsPointedIso PT₂ :=
    (PointedDyadicTriangle.isPointedIso_reflectX_iff _ _).mpr hiso_cw
  have he1 :
      (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).encodingTriple = (1, 3, 5) :=
    PointedDyadicTriangle.encodingTriple_ofHat_of_isEncodingTriple (by decide) (by decide) h1
  have he1_refl : PT₁.encodingTriple = (1, 3, 5) := by
    have hrr : PT₁.reflectX = PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide) :=
      PointedDyadicTriangle.reflectX_reflectX _
    rw [PointedDyadicTriangle.encodingTriple_of_not_isClockwise hncw1]
    have henc_spec := (Classical.choose_spec
      (PointedDyadicTriangle.existsUnique_encodingTriple_mem_repHatSet
        ((PT₁.reflectX_isClockwise_iff).mpr hncw1))).1
    have hrep_eq : PT₁.reflectX.repHatSet =
        (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).repHatSet :=
      congrArg PointedDyadicTriangle.repHatSet hrr
    have hmem_orig : (Classical.choose
      (PointedDyadicTriangle.existsUnique_encodingTriple_mem_repHatSet
        ((PT₁.reflectX_isClockwise_iff).mpr hncw1))) ∈
        (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).repHatSet :=
      hrep_eq ▸ henc_spec.2
    have hcw_orig :
        (PointedDyadicTriangle.ofHat 1 3 5 (by decide) (by decide)).triangle.IsClockwise := by
      dsimp [PointedDyadicTriangle.ofHat]
      exact genHat_isClockwise 1 3 5 (by decide) (by decide)
    exact (PointedDyadicTriangle.encodingTriple_unique_of_isClockwise
      hcw_orig henc_spec.1 hmem_orig).trans he1
  have he2_refl : PT₂.encodingTriple = (1, 3, 5) := by
    have hpt2_eq : PT₂.encodingTriple = PT₁.encodingTriple :=
      ((PointedDyadicTriangle.theorem_charactdyadtrs hor).mp hiso).symm
    exact hpt2_eq.trans he1_refl
  exact ⟨hncw1, hncw2, he1_refl, he2_refl, hiso⟩

end Papers.arxiv_2510_05467
