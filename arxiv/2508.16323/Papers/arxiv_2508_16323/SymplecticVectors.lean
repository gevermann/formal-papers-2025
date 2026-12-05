module

public import Papers.arxiv_2508_16323.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection

import Mathlib.Data.Matrix.Basis

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Primitive Integer Vectors and Integral Symplectic Transitivity

Defines `IsPrimitiveVec` on `Fin n → ℤ`, proves basic unimodularity/collinearity facts in dimension
`2`, and establishes transitivity of `TauCeti.GLSymplecticFin g ℤ` (`Sp_{2g}(ℤ)`) on primitive
integer vectors in `Fin (g + g) → ℤ` for all `g ≥ 1`.
-/

public section

open Matrix TauCeti TauCeti.GLSymplecticFin

namespace Papers.arxiv_2508_16323

/-- A vector `v : Fin n → ℤ` is primitive when it admits a dual integer vector `w` with
`v ⬝ᵥ w = 1`. -/
def IsPrimitiveVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → ℤ, v ⬝ᵥ w = 1

theorem isPrimitiveVec_def {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveVec v ↔ ∃ w : Fin n → ℤ, v ⬝ᵥ w = 1 := by rfl

theorem isPrimitiveVec_single {n : ℕ} (i : Fin n) : IsPrimitiveVec (Pi.single i (1 : ℤ)) :=
  ⟨Pi.single i 1, by simp⟩

theorem isPrimitiveVec_of_eq_one {n : ℕ} {v : Fin n → ℤ} (i : Fin n) (hi : v i = 1) :
    IsPrimitiveVec v :=
  ⟨Pi.single i 1, by simp [hi]⟩

theorem isPrimitiveVec_of_eq_neg_one {n : ℕ} {v : Fin n → ℤ} (i : Fin n) (hi : v i = -1) :
    IsPrimitiveVec v :=
  ⟨Pi.single i (-1), by simp [hi]⟩

theorem IsPrimitiveVec.ne_zero {n : ℕ} {v : Fin n → ℤ} (hv : IsPrimitiveVec v) : v ≠ 0 := by
  intro h
  rcases hv with ⟨w, hw⟩
  rw [h, zero_dotProduct] at hw
  omega

theorem isPrimitiveVec_fin2_iff_gcd (v : Fin 2 → ℤ) :
    IsPrimitiveVec v ↔ Int.gcd (v 0) (v 1) = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [dotProduct, Fin.sum_univ_two] at hw
    have hd : ((Int.gcd (v 0) (v 1) : ℕ) : ℤ) ∣ 1 := by
      rw [← hw]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  · intro hg
    refine ⟨![Int.gcdA (v 0) (v 1), Int.gcdB (v 0) (v 1)], ?_⟩
    have h := Int.gcd_eq_gcd_ab (v 0) (v 1)
    rw [hg, Nat.cast_one] at h
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

theorem IsPrimitiveVec.map_gl {n : ℕ} (A : GL (Fin n) ℤ) {v : Fin n → ℤ}
    (hv : IsPrimitiveVec v) : IsPrimitiveVec (A.val *ᵥ v) := by
  rcases hv with ⟨w, hw⟩
  refine ⟨((A⁻¹).val)ᵀ *ᵥ w, ?_⟩
  rw [dotProduct_mulVec, vecMul_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.transpose_one, Matrix.vecMul_one]
  exact hw

theorem isPrimitiveVec_map_gl_iff {n : ℕ} (A : GL (Fin n) ℤ) (v : Fin n → ℤ) :
    IsPrimitiveVec (A.val *ᵥ v) ↔ IsPrimitiveVec v :=
  ⟨fun h ↦ by
    have h' := h.map_gl A⁻¹
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h',
   fun h ↦ h.map_gl A⟩

theorem IsPrimitiveVec.neg {n : ℕ} {v : Fin n → ℤ} (hv : IsPrimitiveVec v) :
    IsPrimitiveVec (-v) := by
  rcases hv with ⟨w, hw⟩
  exact ⟨-w, by simp [hw]⟩

theorem IsPrimitiveVec.collinear_fin2 {u v : Fin 2 → ℤ} (hu : IsPrimitiveVec u)
    (hv : IsPrimitiveVec v) (hdet : u 0 * v 1 - u 1 * v 0 = 0) : v = u ∨ v = -u := by
  rw [isPrimitiveVec_fin2_iff_gcd] at hu hv
  let s := Int.gcdA (u 0) (u 1)
  let t := Int.gcdB (u 0) (u 1)
  have hbez : u 0 * s + u 1 * t = 1 := by
    have h := Int.gcd_eq_gcd_ab (u 0) (u 1)
    rw [hu, Nat.cast_one] at h
    linarith
  let A : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.mk'' !![s, t; -u 1, u 0] <| by
    rw [Matrix.det_fin_two_of]
    rw [show s * u 0 - t * -u 1 = 1 by linarith]
    exact isUnit_one
  let u' := A.val *ᵥ u
  let v' := A.val *ᵥ v
  have hA_coe : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![s, t; -u 1, u 0] := rfl
  have hu'0 : u' 0 = 1 := by
    change (A.val *ᵥ u) 0 = 1
    simp only [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hu'1 : u' 1 = 0 := by
    change (A.val *ᵥ u) 1 = 0
    simp only [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hv'1 : v' 1 = 0 := by
    change (A.val *ᵥ v) 1 = 0
    simp only [hA_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hv'prim : Int.gcd (v' 0) (v' 1) = 1 :=
    (isPrimitiveVec_fin2_iff_gcd v').mp (((isPrimitiveVec_fin2_iff_gcd v).mpr hv).map_gl A)
  rw [hv'1, Int.gcd_zero_right, Int.natAbs_eq_iff, Nat.cast_one] at hv'prim
  have hback : ∀ w : Fin 2 → ℤ, A⁻¹.val *ᵥ (A.val *ᵥ w) = w := fun w ↦ by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rcases hv'prim with hv0 | hv0
  · left
    have heq : v' = u' := by ext i; fin_cases i <;> simp [hu'0, hu'1, hv'1, hv0]
    have := congrArg (A⁻¹.val *ᵥ ·) heq
    rwa [hback, hback] at this
  · right
    have heq : v' = -u' := by ext i; fin_cases i <;> simp [hu'0, hu'1, hv'1, hv0]
    have := congrArg (A⁻¹.val *ᵥ ·) heq
    rwa [Matrix.mulVec_neg, hback, hback] at this

section SymplecticTransitivity

private abbrev inlIdx (m : ℕ) (i : Fin m) : Fin (m + m) := Fin.castAdd m i

private abbrev inrIdx (m : ℕ) (i : Fin m) : Fin (m + m) := Fin.natAdd m i

private lemma inlIdx_ne_inrIdx {m : ℕ} (i j : Fin m) : inlIdx m i ≠ inrIdx m j := by
  intro h; have := congrArg Fin.val h; simp [inlIdx, inrIdx] at this; omega

private lemma inlIdx_inj {m : ℕ} {i j : Fin m} (h : inlIdx m i = inlIdx m j) : i = j := by
  ext; simpa using congrArg Fin.val h

private lemma inrIdx_inj {m : ℕ} {i j : Fin m} (h : inrIdx m i = inrIdx m j) : i = j := by
  ext; have := congrArg Fin.val h; simp [inrIdx] at this; omega

private abbrev sToMat {m : ℕ} (g : GLSymplecticFin m ℤ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  ((g : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)

private def sAct {m : ℕ} (g : GLSymplecticFin m ℤ) (v : Fin (m + m) → ℤ) :
    Fin (m + m) → ℤ :=
  sToMat g *ᵥ v

private lemma sAct_one {m : ℕ} (v : Fin (m + m) → ℤ) : sAct (1 : GLSymplecticFin m ℤ) v = v := by
  simp [sAct, sToMat]

private lemma sAct_mul {m : ℕ} (g h : GLSymplecticFin m ℤ) (v : Fin (m + m) → ℤ) :
    sAct (g * h) v = sAct g (sAct h v) := by simp [sAct, sToMat, mulVec_mulVec]

private lemma jFin_single_inl {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) :
    Pi.single (inlIdx m i) (1 : ℤ) ⬝ᵥ (JFin m ℤ *ᵥ u) = -u (inrIdx m i) := by
  rw [single_dotProduct, one_mul, mulVec, dotProduct, ← finSumFinEquiv.sum_comp]
  simp only [JFin_eq_submatrix, submatrix_apply, inlIdx, ← finSumFinEquiv_apply_left,
    Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.neg_apply, Matrix.one_apply, neg_mul, ite_mul, one_mul,
    finSumFinEquiv_apply_right, inrIdx]
  simp [Finset.sum_neg_distrib]

private lemma jFin_single_inr {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) :
    Pi.single (inrIdx m i) (1 : ℤ) ⬝ᵥ (JFin m ℤ *ᵥ u) = u (inlIdx m i) := by
  rw [single_dotProduct, one_mul, mulVec, dotProduct, ← finSumFinEquiv.sum_comp]
  simp only [JFin_eq_submatrix, submatrix_apply, inrIdx, ← finSumFinEquiv_apply_right,
    Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    finSumFinEquiv_apply_left, inlIdx]

private lemma sTransvection_act {m : ℕ} (v : Fin (m + m) → ℤ) (c : ℤ) (u : Fin (m + m) → ℤ) :
    sAct (symplecticTransvection v c) u = u + (c * (v ⬝ᵥ (JFin m ℤ *ᵥ u))) • v :=
  coe_symplecticTransvection_mulVec v c u

private lemma sPosLong_act {m : ℕ} (i : Fin m) (c : ℤ) (v : Fin (m + m) → ℤ) (x : Fin (m + m)) :
    sAct (symplecticTransvection (Pi.single (inlIdx m i) 1) (-c)) v x =
      if x = inlIdx m i then v (inlIdx m i) + c * v (inrIdx m i) else v x := by
  rw [sTransvection_act, jFin_single_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = inlIdx m i
  · subst hx; simp
  · rw [ite_eq_right hx, Pi.single_eq_of_ne hx, mul_zero, add_zero]

private lemma sNegLong_act {m : ℕ} (i : Fin m) (c : ℤ) (v : Fin (m + m) → ℤ) (x : Fin (m + m)) :
    sAct (symplecticTransvection (Pi.single (inrIdx m i) 1) c) v x =
      if x = inrIdx m i then v (inrIdx m i) + c * v (inlIdx m i) else v x := by
  rw [sTransvection_act, jFin_single_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = inrIdx m i
  · subst hx; simp
  · rw [ite_eq_right hx, Pi.single_eq_of_ne hx, mul_zero, add_zero]

private def sDiffShort {m : ℕ} {i j : Fin m} (_hij : i ≠ j) (c : ℤ) : GLSymplecticFin m ℤ :=
  symplecticTransvection (Pi.single (inlIdx m i) 1 + Pi.single (inrIdx m j) 1) c *
    (symplecticTransvection (Pi.single (inlIdx m i) 1) (-c) *
      symplecticTransvection (Pi.single (inrIdx m j) 1) (-c))

private lemma sDiffShort_act {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℤ) (v : Fin (m + m) → ℤ)
    (x : Fin (m + m)) :
    sAct (sDiffShort hij c) v x =
      if x = inlIdx m i then v (inlIdx m i) + c * v (inlIdx m j)
      else if x = inrIdx m j then v (inrIdx m j) - c * v (inrIdx m i)
      else v x := by
  let v₁ := sAct (symplecticTransvection (Pi.single (inrIdx m j) 1) (-c)) v
  let v₂ := sAct (symplecticTransvection (Pi.single (inlIdx m i) 1) (-c)) v₁
  have hv1 (y : Fin (m + m)) : v₁ y =
      if y = inrIdx m j then v (inrIdx m j) - c * v (inlIdx m j) else v y := by
    change sAct (symplecticTransvection (Pi.single (inrIdx m j) 1) (-c)) v y = _
    rw [sNegLong_act]; split_ifs with h <;> [ring; rfl]
  have hv2 (y : Fin (m + m)) : v₂ y =
      if y = inlIdx m i then v (inlIdx m i) + c * v (inrIdx m i)
      else if y = inrIdx m j then v (inrIdx m j) - c * v (inlIdx m j) else v y := by
    change sAct (symplecticTransvection (Pi.single (inlIdx m i) 1) (-c)) v₁ y = _
    rw [sPosLong_act]
    by_cases hy : y = inlIdx m i
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left rfl, hv1, hv1,
        ite_eq_right (inlIdx_ne_inrIdx i j), ite_eq_right (fun h ↦ hij (inrIdx_inj h))]
    · rw [ite_eq_right hy, ite_eq_right hy, hv1]
  have hdot : (Pi.single (inlIdx m i) (1 : ℤ) + Pi.single (inrIdx m j) 1) ⬝ᵥ
      (JFin m ℤ *ᵥ v₂) = -v (inrIdx m i) + v (inlIdx m j) := by
    rw [add_dotProduct, jFin_single_inl, jFin_single_inr, hv2, hv2,
      ite_eq_right (inlIdx_ne_inrIdx i i).symm, ite_eq_right (fun h ↦ hij (inrIdx_inj h)),
      ite_eq_right (fun h ↦ hij (inlIdx_inj h).symm), ite_eq_right (inlIdx_ne_inrIdx j j)]
  rw [sDiffShort, sAct_mul, sAct_mul]
  change sAct (symplecticTransvection (Pi.single (inlIdx m i) 1 + Pi.single (inrIdx m j) 1) c)
    v₂ x = _
  rw [sTransvection_act, hdot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, hv2]
  by_cases hx1 : x = inlIdx m i
  · subst hx1
    rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_same,
      Pi.single_eq_of_ne (inlIdx_ne_inrIdx i j), add_zero]
    ring
  · rw [ite_eq_right hx1, ite_eq_right hx1, Pi.single_eq_of_ne hx1, zero_add]
    by_cases hx2 : x = inrIdx m j
    · subst hx2; rw [ite_eq_left rfl, ite_eq_left rfl, Pi.single_eq_same]; ring
    · rw [ite_eq_right hx2, ite_eq_right hx2, Pi.single_eq_of_ne hx2, mul_zero, add_zero]

private def sPlaneSwap {m : ℕ} (i : Fin m) : GLSymplecticFin m ℤ :=
  symplecticTransvection (Pi.single (inlIdx m i) 1) (-1) *
    symplecticTransvection (Pi.single (inrIdx m i) 1) (-1) *
    symplecticTransvection (Pi.single (inlIdx m i) 1) (-1)

private lemma sPlaneSwap_act_inr {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) :
    sAct (sPlaneSwap i) u (inrIdx m i) = -u (inlIdx m i) := by
  simp only [sPlaneSwap, sAct_mul, sPosLong_act, sNegLong_act, ite_true,
    ite_eq_right (inlIdx_ne_inrIdx i i).symm, ite_eq_right (inlIdx_ne_inrIdx i i)]
  ring

private lemma sPlaneSwap_act_inl {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) :
    sAct (sPlaneSwap i) u (inlIdx m i) = u (inrIdx m i) := by
  simp only [sPlaneSwap, sAct_mul, sPosLong_act, sNegLong_act, ite_true,
    ite_eq_right (inlIdx_ne_inrIdx i i).symm, ite_eq_right (inlIdx_ne_inrIdx i i)]
  ring

private lemma sPlaneSwap_act_oth {m : ℕ} (i : Fin m) (u : Fin (m + m) → ℤ) {x : Fin (m + m)}
    (hx1 : x ≠ inlIdx m i) (hx2 : x ≠ inrIdx m i) :
    sAct (sPlaneSwap i) u x = u x := by
  simp only [sPlaneSwap, sAct_mul, sPosLong_act, sNegLong_act, ite_eq_right hx1, ite_eq_right hx2]

private lemma sClear_plane_inr {m : ℕ} (i : Fin m) (v : Fin (m + m) → ℤ) :
    ∃ h : GLSymplecticFin m ℤ, sAct h v (inrIdx m i) = 0 ∧
      ∀ x, x ≠ inlIdx m i → x ≠ inrIdx m i → sAct h v x = v x := by
  suffices ∀ (k : ℕ) (w : Fin (m + m) → ℤ), (w (inrIdx m i)).natAbs ≤ k →
      ∃ h : GLSymplecticFin m ℤ, sAct h w (inrIdx m i) = 0 ∧
        ∀ x, x ≠ inlIdx m i → x ≠ inrIdx m i → sAct h w x = w x from
    this (v (inrIdx m i)).natAbs v le_rfl
  intro k
  induction k using Nat.strongRecOn with | ind k ih =>
  intro w hk
  by_cases h0 : w (inrIdx m i) = 0
  · exact ⟨1, by rw [sAct_one]; exact h0, fun _ _ _ ↦ by rw [sAct_one]⟩
  · let q := w (inlIdx m i) / w (inrIdx m i)
    let g1 := symplecticTransvection (Pi.single (inlIdx m i) 1) (-(-q))
    let g := sPlaneSwap i * g1
    have hw1_inl : sAct g1 w (inlIdx m i) = w (inlIdx m i) % w (inrIdx m i) := by
      rw [sPosLong_act, ite_eq_left rfl]
      linarith [(Int.mul_ediv_add_emod (w (inlIdx m i)) (w (inrIdx m i))).symm]
    have hrem : (sAct g w (inrIdx m i)).natAbs < k := by
      rw [sAct_mul, sPlaneSwap_act_inr, hw1_inl, Int.natAbs_neg]
      have h1 := Int.emod_nonneg (w (inlIdx m i)) h0
      have h2 : w (inlIdx m i) % w (inrIdx m i) < |w (inrIdx m i)| := by
        rw [← Int.emod_abs]; exact Int.emod_lt_of_pos _ (abs_pos.mpr h0)
      exact lt_of_lt_of_le
        (by simpa only [Int.natAbs_abs] using Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2) hk
    obtain ⟨h', hh'_0, hh'_oth⟩ := ih _ hrem (sAct g w) le_rfl
    refine ⟨h' * g, by rw [sAct_mul]; exact hh'_0, fun x hx1 hx2 ↦ ?_⟩
    rw [sAct_mul, hh'_oth x hx1 hx2, sAct_mul, sPlaneSwap_act_oth i _ hx1 hx2,
      sPosLong_act, ite_eq_right hx1]

private lemma sClear_all_inr {m : ℕ} (v : Fin (m + m) → ℤ) :
    ∃ h : GLSymplecticFin m ℤ, ∀ i : Fin m, sAct h v (inrIdx m i) = 0 := by
  suffices ∀ (s : Finset (Fin m)), ∃ h : GLSymplecticFin m ℤ,
      ∀ i ∈ s, sAct h v (inrIdx m i) = 0 from
    let ⟨h, hs⟩ := this Finset.univ; ⟨h, fun i ↦ hs i (Finset.mem_univ i)⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert a s has ih =>
    obtain ⟨h1, hh1_s⟩ := ih
    obtain ⟨h2, hh2_a, hh2_oth⟩ := sClear_plane_inr a (sAct h1 v)
    refine ⟨h2 * h1, fun i hi ↦ ?_⟩
    rw [sAct_mul]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hh2_a
    · rw [hh2_oth (inrIdx m i) (inlIdx_ne_inrIdx a i).symm
        (fun h ↦ has ((inrIdx_inj h).symm ▸ his))]
      exact hh1_s i his

private lemma sDiffShort_preserves_inr_zero {m : ℕ} {a b : Fin m} (hab : a ≠ b) (c : ℤ)
    {u : Fin (m + m) → ℤ} (hu : ∀ j : Fin m, u (inrIdx m j) = 0) (j : Fin m) :
    sAct (sDiffShort hab c) u (inrIdx m j) = 0 := by
  rw [sDiffShort_act, ite_eq_right (inlIdx_ne_inrIdx a j).symm]
  by_cases hjb : j = b
  · subst hjb; rw [ite_eq_left rfl, hu j, hu a, mul_zero, sub_zero]
  · rw [ite_eq_right (fun h ↦ hjb (inrIdx_inj h)), hu j]

private def sInlSwap {m : ℕ} {a b : Fin m} (hab : a ≠ b) : GLSymplecticFin m ℤ :=
  sDiffShort hab 1 * sDiffShort hab.symm (-1) * sDiffShort hab 1

private lemma sClear_inl_pair {m : ℕ} (i : Fin m) (v : Fin ((m + 1) + (m + 1)) → ℤ)
    (h_inr : ∀ j : Fin (m + 1), v (inrIdx (m + 1) j) = 0) :
    ∃ h : GLSymplecticFin (m + 1) ℤ,
      sAct h v (inlIdx (m + 1) i.castSucc) = 0 ∧
      (∀ j : Fin (m + 1), sAct h v (inrIdx (m + 1) j) = 0) ∧
      (∀ j : Fin m, j ≠ i →
        sAct h v (inlIdx (m + 1) j.castSucc) = v (inlIdx (m + 1) j.castSucc)) := by
  have hil : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
  suffices ∀ (k : ℕ) (w : Fin ((m + 1) + (m + 1)) → ℤ),
      (∀ j : Fin (m + 1), w (inrIdx (m + 1) j) = 0) →
      (w (inlIdx (m + 1) i.castSucc)).natAbs ≤ k →
      ∃ h : GLSymplecticFin (m + 1) ℤ,
        sAct h w (inlIdx (m + 1) i.castSucc) = 0 ∧
        (∀ j : Fin (m + 1), sAct h w (inrIdx (m + 1) j) = 0) ∧
        (∀ j : Fin m, j ≠ i →
          sAct h w (inlIdx (m + 1) j.castSucc) = w (inlIdx (m + 1) j.castSucc)) from
    this (v (inlIdx (m + 1) i.castSucc)).natAbs v h_inr le_rfl
  intro k
  induction k using Nat.strongRecOn with | ind k ih =>
  intro w hwinr hk
  by_cases h0 : w (inlIdx (m + 1) i.castSucc) = 0
  · exact ⟨1, by rw [sAct_one]; exact h0, fun j ↦ by rw [sAct_one]; exact hwinr j,
      fun _ _ ↦ by rw [sAct_one]⟩
  · let q := w (inlIdx (m + 1) (Fin.last m)) / w (inlIdx (m + 1) i.castSucc)
    let g1 := sDiffShort hil.symm (-q)
    let g := sInlSwap hil * g1
    have hw1_last : sAct g1 w (inlIdx (m + 1) (Fin.last m)) =
        w (inlIdx (m + 1) (Fin.last m)) % w (inlIdx (m + 1) i.castSucc) := by
      rw [sDiffShort_act, ite_eq_left rfl]
      linarith [(Int.mul_ediv_add_emod (w (inlIdx (m + 1) (Fin.last m)))
        (w (inlIdx (m + 1) i.castSucc))).symm]
    have hg2_i : ∀ u : Fin ((m + 1) + (m + 1)) → ℤ,
        sAct (sInlSwap hil) u (inlIdx (m + 1) i.castSucc) = u (inlIdx (m + 1) (Fin.last m)) := by
      intro u
      simp only [sInlSwap, sAct_mul, sDiffShort_act, ite_true,
        ite_eq_right (fun h ↦ hil.symm (inlIdx_inj h)),
        ite_eq_right (fun h ↦ hil (inlIdx_inj h)),
        ite_eq_right (inlIdx_ne_inrIdx _ _)]
      ring
    have hg_inr : ∀ j : Fin (m + 1), sAct g w (inrIdx (m + 1) j) = 0 := fun j ↦ by
      simp only [g, sInlSwap, sAct_mul]
      exact sDiffShort_preserves_inr_zero hil 1 (sDiffShort_preserves_inr_zero hil.symm (-1)
        (sDiffShort_preserves_inr_zero hil 1 (sDiffShort_preserves_inr_zero hil.symm (-q) hwinr)))
        j
    have hrem : (sAct g w (inlIdx (m + 1) i.castSucc)).natAbs < k := by
      rw [sAct_mul, hg2_i, hw1_last]
      have h1 := Int.emod_nonneg (w (inlIdx (m + 1) (Fin.last m))) h0
      have h2 : w (inlIdx (m + 1) (Fin.last m)) % w (inlIdx (m + 1) i.castSucc) <
          |w (inlIdx (m + 1) i.castSucc)| := by
        rw [← Int.emod_abs]; exact Int.emod_lt_of_pos _ (abs_pos.mpr h0)
      exact lt_of_lt_of_le
        (by simpa only [Int.natAbs_abs] using Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2) hk
    obtain ⟨h', hh'_0, hh'_inr, hh'_oth⟩ := ih _ hrem (sAct g w) hg_inr le_rfl
    refine ⟨h' * g, by rw [sAct_mul]; exact hh'_0,
      fun j ↦ by rw [sAct_mul]; exact hh'_inr j, fun j hji ↦ ?_⟩
    have hji' := (Fin.castSucc_injective m).ne hji
    have hjl := Fin.castSucc_ne_last j
    rw [sAct_mul, hh'_oth j hji]
    simp only [g, g1, sInlSwap, sAct_mul, sDiffShort_act,
      ite_eq_right (fun h ↦ hji' (inlIdx_inj h)),
      ite_eq_right (fun h ↦ hjl (inlIdx_inj h)),
      ite_eq_right (inlIdx_ne_inrIdx _ _)]

private lemma sClear_all_inl_castSucc {m : ℕ} (v : Fin ((m + 1) + (m + 1)) → ℤ)
    (h_inr : ∀ j : Fin (m + 1), v (inrIdx (m + 1) j) = 0) :
    ∃ h : GLSymplecticFin (m + 1) ℤ,
      (∀ i : Fin m, sAct h v (inlIdx (m + 1) i.castSucc) = 0) ∧
      (∀ j : Fin (m + 1), sAct h v (inrIdx (m + 1) j) = 0) := by
  suffices ∀ (s : Finset (Fin m)), ∃ h : GLSymplecticFin (m + 1) ℤ,
      (∀ i ∈ s, sAct h v (inlIdx (m + 1) i.castSucc) = 0) ∧
      (∀ j : Fin (m + 1), sAct h v (inrIdx (m + 1) j) = 0) from
    let ⟨h, hs, hinr⟩ := this Finset.univ
    ⟨h, fun i ↦ hs i (Finset.mem_univ i), hinr⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ hi ↦ absurd hi (Finset.notMem_empty _),
      fun j ↦ by rw [sAct_one]; exact h_inr j⟩
  | insert a s has ih =>
    obtain ⟨h1, hh1_s, hh1_inr⟩ := ih
    obtain ⟨h2, hh2_a, hh2_inr, hh2_oth⟩ := sClear_inl_pair a (sAct h1 v) hh1_inr
    refine ⟨h2 * h1, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [sAct_mul]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hh2_a
      · rw [hh2_oth i (fun h ↦ has (h ▸ his))]; exact hh1_s i his
    · rw [sAct_mul]; exact hh2_inr j

/-- **Symplectic transitivity on primitive vectors**: any primitive vector
`v : Fin (g + g) → ℤ` (`g ≥ 1`) is mapped to `Pi.single (inr (Fin.rev 0)) 1` by some element of
`TauCeti.GLSymplecticFin g ℤ`. -/
theorem exists_glSymplecticFin_mulVec_eq_ref {g : ℕ} (hg : 1 ≤ g) {v : Fin (g + g) → ℤ}
    (hv : IsPrimitiveVec v) :
    ∃ A : TauCeti.GLSymplecticFin g ℤ,
      A.1.val *ᵥ v = Pi.single (finSumFinEquiv (Sum.inr (Fin.rev ⟨0, hg⟩))) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hrev : Fin.rev ⟨0, hg⟩ = Fin.last m := by ext; simp
  rw [hrev]
  obtain ⟨ha, hha_inr⟩ := sClear_all_inr v
  obtain ⟨hb, hhb_inl, hhb_inr⟩ := sClear_all_inl_castSucc (sAct ha v) hha_inr
  let w := sAct (hb * ha) v
  have hw_prim : IsPrimitiveVec w := by
    simpa [w, sAct_mul, sAct, sToMat] using (hv.map_gl ha.1).map_gl hb.1
  have hw_eq : w = w (inlIdx (m + 1) (Fin.last m)) •
      Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
    ext x
    refine Fin.addCases (fun y ↦ ?_) (fun y ↦ ?_) x
    · induction y using Fin.lastCases with
      | last => simp [inlIdx]
      | cast i =>
        have h0 : w (inlIdx (m + 1) i.castSucc) = 0 := by simpa [w, sAct_mul] using hhb_inl i
        rw [h0, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (fun h ↦ Fin.castSucc_ne_last i (inlIdx_inj h)), mul_zero]
    · have h0 : w (inrIdx (m + 1) y) = 0 := by simpa [w, sAct_mul] using hhb_inr y
      rw [h0, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (inlIdx_ne_inrIdx (Fin.last m) y).symm, mul_zero]
  have hd_unit : IsUnit (w (inlIdx (m + 1) (Fin.last m))) := by
    rcases hw_prim with ⟨u, hu⟩
    rw [hw_eq, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul] at hu
    exact ⟨⟨w (inlIdx (m + 1) (Fin.last m)), u (inlIdx (m + 1) (Fin.last m)), hu,
      (mul_comm _ _).trans hu⟩, rfl⟩
  have h_e : ∃ A0 : GLSymplecticFin (m + 1) ℤ,
      sAct A0 v = Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
    rcases Int.isUnit_iff.mp hd_unit with hd1 | hdm1
    · exact ⟨hb * ha, by change w = _; rw [hw_eq, hd1, one_smul]⟩
    · refine ⟨(sPlaneSwap (Fin.last m) * sPlaneSwap (Fin.last m)) * (hb * ha), ?_⟩
      rw [sAct_mul]; change sAct (sPlaneSwap (Fin.last m) * sPlaneSwap (Fin.last m)) w = _
      rw [hw_eq, hdm1, neg_one_smul]
      ext x
      by_cases hx1 : x = inlIdx (m + 1) (Fin.last m)
      · subst hx1
        simp only [sAct_mul, sPlaneSwap_act_inl, sPlaneSwap_act_inr, Pi.neg_apply,
          Pi.single_eq_same]
        norm_num
      · by_cases hx2 : x = inrIdx (m + 1) (Fin.last m)
        · subst hx2
          simp only [sAct_mul, sPlaneSwap_act_inr, sPlaneSwap_act_inl, Pi.neg_apply,
            Pi.single_eq_of_ne (inlIdx_ne_inrIdx _ _).symm, neg_zero]
        · rw [sAct_mul, sPlaneSwap_act_oth _ _ hx1 hx2, sPlaneSwap_act_oth _ _ hx1 hx2,
            Pi.neg_apply, Pi.single_eq_of_ne hx1, neg_zero]
  obtain ⟨A0, hA0⟩ := h_e
  refine ⟨(sPlaneSwap (Fin.last m))⁻¹ * A0, ?_⟩
  change sAct ((sPlaneSwap (Fin.last m))⁻¹ * A0) v = _
  rw [sAct_mul, hA0]
  have hswap : sAct (sPlaneSwap (Fin.last m)) (Pi.single (inrIdx (m + 1) (Fin.last m)) 1) =
      Pi.single (inlIdx (m + 1) (Fin.last m)) 1 := by
    ext x
    by_cases hx1 : x = inlIdx (m + 1) (Fin.last m)
    · subst hx1; rw [sPlaneSwap_act_inl, Pi.single_eq_same, Pi.single_eq_same]
    · by_cases hx2 : x = inrIdx (m + 1) (Fin.last m)
      · subst hx2
        rw [sPlaneSwap_act_inr, Pi.single_eq_of_ne (inlIdx_ne_inrIdx _ _),
          Pi.single_eq_of_ne (inlIdx_ne_inrIdx _ _).symm, neg_zero]
      · rw [sPlaneSwap_act_oth _ _ hx1 hx2, Pi.single_eq_of_ne hx2, Pi.single_eq_of_ne hx1]
  rw [← hswap, ← sAct_mul, inv_mul_cancel, sAct_one]
  rfl

/-- **Symplectic transitivity**: any two primitive vectors in `Fin (g + g) → ℤ` (`g ≥ 1`) are
equivalent under `TauCeti.GLSymplecticFin g ℤ`. -/
theorem exists_glSymplecticFin_mulVec_eq {g : ℕ} (hg : 1 ≤ g) {u v : Fin (g + g) → ℤ}
    (hu : IsPrimitiveVec u) (hv : IsPrimitiveVec v) :
    ∃ A : TauCeti.GLSymplecticFin g ℤ, A.1.val *ᵥ u = v := by
  obtain ⟨A1, hA1⟩ := exists_glSymplecticFin_mulVec_eq_ref hg hu
  obtain ⟨A2, hA2⟩ := exists_glSymplecticFin_mulVec_eq_ref hg hv
  refine ⟨A2⁻¹ * A1, ?_⟩
  change sAct (A2⁻¹ * A1) u = v
  rw [sAct_mul]
  change (A2⁻¹).1.val *ᵥ (A1.1.val *ᵥ u) = v
  rw [hA1, ← hA2, Matrix.mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
    Subgroup.coe_one, Units.val_one, Matrix.one_mulVec]

end SymplecticTransitivity

end Papers.arxiv_2508_16323
