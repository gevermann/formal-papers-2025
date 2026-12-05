module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, Varadharaj Ravi
   Srinivasan, "A note on internality of certain differential systems", arXiv:2509.02439,
   https://arxiv.org/abs/2509.02439, DOI: https://doi.org/10.4153/S0008439526101787. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02439.AlmostInternalConstants
public import Papers.arxiv_2509_02439.RiccatiInternality

import PaperLib.FieldTheory.DifferentialGalois.AutonomousDerivation
import PaperLib.FieldTheory.DifferentialGalois.RationalDifferential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Internality of the Nonautonomous Jin--Moosa Differential System (`arXiv:2509.02439`)

This module formalizes Theorem 3 (`\label{thm-nonaut}`, lines 157–171) of Partha Kumbhakar and
Varadharaj Ravi Srinivasan, *A note on internality of certain differential systems*
(`arXiv:2509.02439`):

Over a characteristic-zero differential field `(K, D_K)` with universal differential extension
`(U, D_U)` and a rational function `f : RatFunc K`, the system `x' = f(x), y' = x y`
(`skewExpSystem f RatFunc.X`) is almost internal to the constants and `x' = f(x)` (`ode1System f`)
is internal to the constants if and only if
`f(X) = a₂ X² + a₁ X + a₀` for some `a₀, a₁ ∈ K` and a nonzero rational number `a₂ ∈ ℚˣ`.

Note that the source's hypothesis `f ≠ 0` is mathematically redundant (since `a₂ ≠ 0` prevents
`f = 0` on the right-hand side and the forward proof produces `a₂ ∈ ℚˣ` directly without using
`f ≠ 0`), so omitting it slightly generalizes Theorem 3 cleanly.

## Main declarations

* `Papers.arxiv_2509_02439.nonautonomous_almostInternal_and_internal_iff`
* `Papers.arxiv_2509_02439.nonautonomous_riccati_nonvacuity_witness`

## Source correspondence

Corresponds to `PKVRS_IC.tex`, lines 157–171.

## Formalization Notes

None.
-/

public section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2509_02439

noncomputable section

universe u

section ForwardHelpers

private lemma coeff_add_mul_of_natDegree_le {R : Type*} [Semiring R] {A B : R[X]} {a b : ℕ}
    (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi), zero_mul]
    · have hj : b < j := by
        by_contra hle
        exact hne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj), mul_zero]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr rfl)).elim

private lemma coeff_X_sq_mul_derivative_mul {M : Type*} [Field M] (P Q : M[X]) :
    (Polynomial.X ^ 2 * P.derivative * Q).coeff (P.natDegree + Q.natDegree + 1) =
      (P.natDegree : M) * P.coeff P.natDegree * Q.coeff Q.natDegree := by
  rcases eq_or_ne P.natDegree 0 with hp0 | hp0
  · have hPd : P.derivative = 0 := Polynomial.derivative_of_natDegree_zero hp0
    simp [hp0, hPd]
  · have hPd_deg : P.derivative.natDegree ≤ P.natDegree - 1 := by
      by_cases h0 : P.derivative = 0
      · simp [h0]
      · have hlt := Polynomial.natDegree_derivative_lt hp0
        omega
    have hXPd_deg : (Polynomial.X ^ 2 * P.derivative).natDegree ≤ P.natDegree + 1 :=
      Polynomial.natDegree_mul_le.trans <| by
        have hX2 : (Polynomial.X ^ 2 : M[X]).natDegree ≤ 2 := by simp
        omega
    have heq : P.natDegree + Q.natDegree + 1 = (P.natDegree + 1) + Q.natDegree := by omega
    rw [heq, coeff_add_mul_of_natDegree_le hXPd_deg le_rfl]
    have hcoeff : (Polynomial.X ^ 2 * P.derivative).coeff (P.natDegree + 1) =
        (P.natDegree : M) * P.coeff P.natDegree := by
      have heq1 : P.natDegree + 1 = (P.natDegree - 1) + 2 := by omega
      rw [heq1, Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative]
      have heq2 : P.natDegree - 1 + 1 = P.natDegree := by omega
      have hcast : ((P.natDegree - 1 : ℕ) : M) + 1 = (P.natDegree : M) := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hp0), Nat.cast_one, sub_add_cancel]
      rw [heq2, hcast, mul_comm]
    rw [hcoeff]

private lemma rat_eq_of_int_mul_eq_nat {M : Type*} [Field M] [CharZero M]
    {a₂ : M} {p q n : ℕ} (hn : 0 < n) (h : ((p : M) - (q : M)) * a₂ = (n : M)) :
    ∃ r : ℚ, r ≠ 0 ∧ a₂ = algebraMap ℚ M r := by
  have hpq : ((p : M) - (q : M)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact (Nat.cast_ne_zero.mpr hn.ne') h.symm
  have hpq_int : (p : ℤ) - (q : ℤ) ≠ 0 := fun h0 ↦ hpq <| by
    have h1 : (((p : ℤ) - (q : ℤ) : ℤ) : M) = 0 := by rw [h0, Int.cast_zero]
    push_cast at h1
    exact h1
  have hpq_rat : ((p : ℚ) - (q : ℚ)) ≠ 0 := by
    have h1 : (((p : ℤ) - (q : ℤ) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpq_int
    push_cast at h1
    exact h1
  refine ⟨(n : ℚ) / ((p : ℚ) - (q : ℚ)),
    div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hpq_rat, ?_⟩
  rw [map_div₀, map_natCast, map_sub, map_natCast, map_natCast]
  exact eq_div_of_mul_eq hpq (by rw [mul_comm]; exact h)

private lemma forward_poly_ode_of_autonRatFuncDeriv {k M : Type*} [CommRing k] [Field M]
    [Algebra k M] (D_M : Derivation k M M) (a₀ a₁ a₂ : M) (n : ℕ) (z : RatFunc M)
    (hDz : Derivation.autonRatFuncDeriv D_M
        (algebraMap M[X] (RatFunc M) (Polynomial.C a₂ * Polynomial.X ^ 2 +
          Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)) z =
      (n : RatFunc M) * RatFunc.X * z) :
    let F_poly : M[X] := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₀
    (D_M.polyMapCoeffs z.num + F_poly * z.num.derivative) * z.denom -
      z.num * (D_M.polyMapCoeffs z.denom + F_poly * z.denom.derivative) =
      Polynomial.C (n : M) * Polynomial.X * z.num * z.denom := by
  let F_poly : M[X] := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
    Polynomial.C a₀
  let D_poly : M[X] → M[X] := fun R ↦ D_M.polyMapCoeffs R + F_poly * R.derivative
  have hD_poly_eq : ∀ R : M[X],
      Derivation.autonRatFuncDeriv D_M (algebraMap M[X] (RatFunc M) F_poly)
          (algebraMap M[X] (RatFunc M) R) =
        algebraMap M[X] (RatFunc M) (D_poly R) := fun R ↦ by
    rw [Derivation.autonRatFuncDeriv_apply, Derivation.primRatFuncDerivation_algebraMap,
      RatFunc.deriv_algebraMap, ← map_mul, ← map_add]
    have hprim_eq : Derivation.primPolyDerivation D_M 0 R = D_M.polyMapCoeffs R := by
      ext m; simp
    rw [hprim_eq]
  let P : M[X] := z.num
  let Q : M[X] := z.denom
  have hQ0 : Q ≠ 0 := z.denom_ne_zero
  have hz_frac : z = algebraMap M[X] (RatFunc M) P / algebraMap M[X] (RatFunc M) Q :=
    z.num_div_denom.symm
  have hD_frac := hDz
  conv_lhs at hD_frac => rw [hz_frac, Derivation.leibniz_div, hD_poly_eq P, hD_poly_eq Q]
  conv_rhs at hD_frac => rw [hz_frac]
  have hQ_ne : algebraMap M[X] (RatFunc M) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ0
  have hmul := congrArg (· * algebraMap M[X] (RatFunc M) Q ^ 2) hD_frac
  have hLHS : ((algebraMap M[X] (RatFunc M) Q)⁻¹ ^ 2 •
      (algebraMap M[X] (RatFunc M) Q • algebraMap M[X] (RatFunc M) (D_poly P) -
        algebraMap M[X] (RatFunc M) P • algebraMap M[X] (RatFunc M) (D_poly Q))) *
      algebraMap M[X] (RatFunc M) Q ^ 2 =
      algebraMap M[X] (RatFunc M) (D_poly P * Q - P * D_poly Q) := by
    simp only [smul_eq_mul, map_sub, map_mul]
    field_simp [hQ_ne]
  have hRHS : ((n : RatFunc M) * RatFunc.X *
      (algebraMap M[X] (RatFunc M) P / algebraMap M[X] (RatFunc M) Q)) *
      algebraMap M[X] (RatFunc M) Q ^ 2 =
      algebraMap M[X] (RatFunc M) (Polynomial.C (n : M) * Polynomial.X * P * Q) := by
    rw [map_mul, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_natCast]
    field_simp [hQ_ne]
  rw [hLHS, hRHS] at hmul
  exact RatFunc.algebraMap_injective M hmul

private lemma forward_poly_ode_coeff_eq {k M : Type*} [CommRing k] [Field M] [Algebra k M]
    (D_M : Derivation k M M) (a₀ a₁ a₂ : M) (n : ℕ) (P Q : M[X]) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hpoly_ode :
      (D_M.polyMapCoeffs P + (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀) * P.derivative) * Q -
      P * (D_M.polyMapCoeffs Q + (Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) * Q.derivative) =
        Polynomial.C (n : M) * Polynomial.X * P * Q) :
    ((P.natDegree : M) - (Q.natDegree : M)) * a₂ = (n : M) := by
  let p := P.natDegree
  let q := Q.natDegree
  have hdeg_polyMap : ∀ R : M[X], (D_M.polyMapCoeffs R).natDegree ≤ R.natDegree := fun R ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [Derivation.coeff_polyMapCoeffs, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]
  have hcoeff_polyMap_PQ : (D_M.polyMapCoeffs P * Q).coeff (p + q + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt <|
      (Polynomial.natDegree_mul_le.trans (add_le_add (hdeg_polyMap P) le_rfl)).trans_lt (by omega)
  have hcoeff_polyMap_QP : (P * D_M.polyMapCoeffs Q).coeff (p + q + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt <|
      (Polynomial.natDegree_mul_le.trans (add_le_add le_rfl (hdeg_polyMap Q))).trans_lt (by omega)
  let L_poly : M[X] := Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hdeg_L : L_poly.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans <| max_le
      (Polynomial.natDegree_mul_le.trans (by simp)) (by simp)
  have hcoeff_LPQ : (L_poly * P.derivative * Q).coeff (p + q + 1) = 0 := by
    by_cases hPd0 : P.derivative = 0
    · simp [hPd0]
    · have hPd_lt := Polynomial.natDegree_derivative_lt fun h0 ↦
        hPd0 (Polynomial.derivative_of_natDegree_zero h0)
      have hdeg_lt : (L_poly * P.derivative * Q).natDegree < p + q + 1 :=
        (Polynomial.natDegree_mul_le.trans
          (add_le_add (Polynomial.natDegree_mul_le.trans
            (add_le_add hdeg_L le_rfl)) le_rfl)).trans_lt (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
  have hcoeff_PQ_L : (P * (L_poly * Q.derivative)).coeff (p + q + 1) = 0 := by
    by_cases hQd0 : Q.derivative = 0
    · simp [hQd0]
    · have hQd_lt := Polynomial.natDegree_derivative_lt fun h0 ↦
        hQd0 (Polynomial.derivative_of_natDegree_zero h0)
      have hdeg_lt : (P * (L_poly * Q.derivative)).natDegree < p + q + 1 :=
        (Polynomial.natDegree_mul_le.trans
          (add_le_add le_rfl (Polynomial.natDegree_mul_le.trans
            (add_le_add hdeg_L le_rfl)))).trans_lt (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
  have hLHS_decomp :
      (D_M.polyMapCoeffs P + (Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀) * P.derivative) * Q -
      P * (D_M.polyMapCoeffs Q + (Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) * Q.derivative) =
      D_M.polyMapCoeffs P * Q + Polynomial.C a₂ * (Polynomial.X ^ 2 * P.derivative * Q) +
        L_poly * P.derivative * Q -
      (P * D_M.polyMapCoeffs Q + Polynomial.C a₂ * (Polynomial.X ^ 2 * Q.derivative * P) +
        P * (L_poly * Q.derivative)) := by
    dsimp [L_poly]
    ring
  have hRHS_coeff : (Polynomial.C (n : M) * Polynomial.X * P * Q).coeff (p + q + 1) =
      (n : M) * P.coeff p * Q.coeff q := by
    have heq : Polynomial.C (n : M) * Polynomial.X * P * Q =
        Polynomial.C (n : M) * ((Polynomial.X * P) * Q) := by ring
    have hXP_deg : (Polynomial.X * P).natDegree ≤ p + 1 := by
      have hX : (Polynomial.X : M[X]).natDegree ≤ 1 := by simp
      exact Polynomial.natDegree_mul_le.trans (by dsimp [p]; omega)
    have hadd_eq : p + q + 1 = (p + 1) + q := by omega
    rw [heq, Polynomial.coeff_C_mul, hadd_eq, coeff_add_mul_of_natDegree_le hXP_deg le_rfl,
      Polynomial.coeff_X_mul]
    ring
  have hcoeff_eq := congrArg (fun R : M[X] ↦ R.coeff (p + q + 1)) hpoly_ode
  have hQcoeff : (Polynomial.X ^ 2 * Q.derivative * P).coeff (p + q + 1) =
      (q : M) * Q.coeff q * P.coeff p := by
    have h1 := coeff_X_sq_mul_derivative_mul Q P
    change (Polynomial.X ^ 2 * Q.derivative * P).coeff (q + p + 1) =
      (q : M) * Q.coeff q * P.coeff p at h1
    rwa [add_comm q p] at h1
  rw [hLHS_decomp, hRHS_coeff, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, hcoeff_polyMap_PQ, hcoeff_polyMap_QP,
    hcoeff_LPQ, hcoeff_PQ_L, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_X_sq_mul_derivative_mul P Q, hQcoeff] at hcoeff_eq
  simp only [zero_add, add_zero] at hcoeff_eq
  have hP_lc : P.coeff p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hQ_lc : Q.coeff q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hmul_eq : ((p : M) - (q : M)) * a₂ * (P.coeff p * Q.coeff q) =
      (n : M) * (P.coeff p * Q.coeff q) := by
    linear_combination hcoeff_eq
  exact mul_right_cancel₀ (mul_ne_zero hP_lc hQ_lc) hmul_eq

private lemma nonautonomous_forward
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K)
    (h_almost : IsAlmostInternalToConstants (K := K) D_U (skewExpSystem f RatFunc.X))
    (h_int : IsInternalToConstants (K := K) D_U (ode1System f)) :
    ∃ (a₀ a₁ : K) (a₂ : ℚ), a₂ ≠ 0 ∧
      f = RatFunc.C (algebraMap ℚ K a₂) * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X +
        RatFunc.C a₀ := by
  classical
  obtain ⟨a₀, a₁, a₂, hf⟩ := (f_is_riccati hU f).mp h_int
  obtain ⟨M, hM_diff, hM_fg, hprop⟩ :=
    prop_ddaac_almostInternal_twoVar hU.extends (skewExpSystem f RatFunc.X) h_almost
  let _ : IsScalarTower k M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_M : Derivation k M M := hM_diff.restrictDerivation
  have hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a) := fun _ ↦ rfl
  obtain ⟨xy, hxy_M⟩ := exists_genericSolution_over hU hM_diff hM_fg (skewExpSystem f RatFunc.X)
  obtain ⟨⟨u₁, u₂, hu₁_mem, hu₂_mem, _, hnot_sub⟩, -⟩ := hprop xy hxy_M
  let x : U := xy 0
  let y : U := xy 1
  have hxy_eq : ![x, y] = xy := by
    ext i
    fin_cases i <;> rfl
  have hxy_M' : IsGenericSolution (K := M) D_U
      (mapODESystem (algebraMap K M) (skewExpSystem f RatFunc.X)) ![x, y] :=
    hxy_eq ▸ hxy_M
  let f_M : RatFunc M := RatFunc.mapFieldHom (algebraMap K M) f
  have hmap_sys : mapODESystem (algebraMap K M) (skewExpSystem f RatFunc.X) =
      skewExpSystem f_M (RatFunc.X : RatFunc M) := by
    rw [mapODESystem_skewExpSystem]
    change skewExpSystem f_M (RatFunc.mapFieldHom (algebraMap K M) RatFunc.X) = _
    rw [RatFunc.mapFieldHom_X]
  rw [hmap_sys, isGenericSolution_skewExpSystem_iff] at hxy_M'
  obtain ⟨hx_tr, hy_tr, hDx, hDy⟩ := hxy_M'
  have hDy_xy : D_U y = x * y := by
    simpa [RatFunc.num_X, RatFunc.denom_X] using hDy
  have hDx_M : D_U x = Polynomial.aeval x f_M.num / Polynomial.aeval x f_M.denom := hDx
  let E : IntermediateField M U := M⟮x⟯
  have hE_diff : E.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_adjoin hMU {x} fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hDx_M]
      exact (IntermediateField.mem_adjoin_simple_iff M _).mpr ⟨f_M.num, f_M.denom, rfl⟩
  let _ : IsScalarTower k E U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_E : Derivation k E E := hE_diff.restrictDerivation
  have hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a) := fun a ↦
    Subtype.ext (hMU a)
  have hEU : ∀ a : E, D_U (algebraMap E U a) = algebraMap E U (D_E a) := fun _ ↦ rfl
  let F : IntermediateField E U := E⟮y⟯
  have hx_E : x ∈ E := IntermediateField.mem_adjoin_simple_self M x
  have hF_diff : F.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_adjoin hEU {y} fun z hz ↦ by
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [hDy_xy]
      exact F.mul_mem (F.algebraMap_mem ⟨x, hx_E⟩) (IntermediateField.mem_adjoin_simple_self E y)
  let _ : IsScalarTower k F U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_F : Derivation k F F := hF_diff.restrictDerivation
  have hEF : ∀ a : E, D_F (algebraMap E F a) = algebraMap E F (D_E a) := fun a ↦
    Subtype.ext (hEU a)
  have hFU : ∀ a : F, D_U (algebraMap F U a) = algebraMap F U (D_F a) := fun _ ↦ rfl
  have hadj_sub : ∀ z ∈ IntermediateField.adjoin M (Set.range xy), z ∈ F := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      fin_cases i
      · exact F.algebraMap_mem ⟨x, hx_E⟩
      · exact IntermediateField.mem_adjoin_simple_self E y
    | algebraMap m =>
      exact F.algebraMap_mem (⟨algebraMap M U m, E.algebraMap_mem m⟩ : E)
    | add _ _ _ _ hu hv => exact F.add_mem hu hv
    | inv _ _ hu => exact F.inv_mem hu
    | mul _ _ _ _ hu hv => exact F.mul_mem hu hv
  have hex_w : ∃ w₀ : D_U.constantSubfield,
      (w₀ : U) ∈ IntermediateField.adjoin M (Set.range xy) ∧ (w₀ : U) ∉ E := by
    rcases hnot_sub with h1 | h2
    · exact ⟨u₁, hu₁_mem, h1⟩
    · exact ⟨u₂, hu₂_mem, h2⟩
  obtain ⟨w₀, hw₀_mem, hw₀_not_E⟩ := hex_w
  let wF : F := ⟨(w₀ : U), hadj_sub _ hw₀_mem⟩
  have hwF_notMem : wF ∉ Set.range (algebraMap E F) := by
    rintro ⟨a, ha⟩
    apply hw₀_not_E
    have hval := congrArg Subtype.val ha
    change (a : U) = (w₀ : U) at hval
    rw [← hval]
    exact a.2
  have hwF_const : D_F wF = 0 := Subtype.ext <| by
    change D_U (w₀ : U) = 0
    exact Derivation.mem_constantSubfield_iff.mp w₀.2
  let yF : F := IntermediateField.AdjoinSimple.gen E y
  have hyF_tr : Transcendental E yF := fun ⟨p, hp0, hp⟩ ↦ hy_tr ⟨p, hp0, by
    have h1 := congrArg F.val hp
    rw [map_zero, ← Polynomial.aeval_algHom_apply F.val] at h1
    exact h1⟩
  have hyF_gen : E⟮yF⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    have hyF_mem : ∀ w, (hw : w ∈ F) → (⟨w, hw⟩ : F) ∈ E⟮yF⟯ := by
      intro w hw
      induction hw using IntermediateField.adjoin_induction with
      | mem u hu =>
        rcases Set.mem_singleton_iff.mp hu with rfl
        exact IntermediateField.mem_adjoin_simple_self E yF
      | algebraMap a => exact E⟮yF⟯.algebraMap_mem a
      | add _ _ _ _ ihu ihv => exact E⟮yF⟯.add_mem ihu ihv
      | inv _ _ ihu => exact E⟮yF⟯.inv_mem ihu
      | mul _ _ _ _ ihu ihv => exact E⟮yF⟯.mul_mem ihu ihv
    exact hyF_mem z hz
  let xE : E := IntermediateField.AdjoinSimple.gen M x
  have hDyF : D_F yF = algebraMap E F xE * yF := Subtype.ext <| by
    change D_U y = x * y
    exact hDy_xy
  obtain ⟨n, z, hn_pos, hz0, hDz⟩ :=
    Derivation.exists_deriv_eq_nsmul_mul_of_mem_constantSubfield_expRatFunc
      hEF hyF_tr hyF_gen hDyF hwF_notMem hwF_const
  let e_E : E ≃ₐ[M] RatFunc M := (RatFunc.algEquivOfTranscendental x hx_tr).symm
  let z_M : RatFunc M := e_E z
  have hzM_ne : z_M ≠ 0 := fun h0 ↦ hz0 (e_E.injective (h0.trans (map_zero e_E).symm))
  have hev_zM : Derivation.evalTranscendentalHom hx_tr z_M = (z : U) := by
    simp [Derivation.evalTranscendentalHom_def, z_M, e_E]
  have hev_xE : Derivation.evalTranscendentalHom hx_tr RatFunc.X = (xE : U) := by
    simp [Derivation.evalTranscendentalHom_def, RatFunc.algEquivOfTranscendental_X, xE]
  have hDz_M : Derivation.autonRatFuncDeriv D_M f_M z_M = (n : RatFunc M) * RatFunc.X * z_M := by
    apply (Derivation.evalTranscendentalHom hx_tr).injective
    have h1 : Derivation.evalTranscendentalHom hx_tr (Derivation.autonRatFuncDeriv D_M f_M z_M) =
        D_U (z : U) := by
      rw [← Derivation.apply_evalTranscendentalHom hMU hx_tr f_M
        (hDx_M.trans (Derivation.evalTranscendentalHom_eq_div hx_tr f_M).symm) z_M, hev_zM]
    have h2 : D_U (z : U) = algebraMap E U (D_E z) := rfl
    change Derivation.evalTranscendentalHom hx_tr (Derivation.autonRatFuncDeriv D_M f_M z_M) =
      Derivation.evalTranscendentalHom hx_tr ((n : RatFunc M) * RatFunc.X * z_M)
    rw [h1, h2, hDz, map_mul, map_mul, map_natCast, map_mul, map_mul, map_natCast, hev_xE,
      hev_zM]
    rfl
  let a₀_M : M := algebraMap K M a₀
  let a₁_M : M := algebraMap K M a₁
  let a₂_M : M := algebraMap K M a₂
  let F_poly : M[X] := Polynomial.C a₂_M * Polynomial.X ^ 2 + Polynomial.C a₁_M * Polynomial.X +
    Polynomial.C a₀_M
  have hfM_poly : f_M = algebraMap M[X] (RatFunc M) F_poly := by
    dsimp [f_M, F_poly, a₀_M, a₁_M, a₂_M]
    rw [hf]
    simp [RatFunc.mapFieldHom_C, RatFunc.mapFieldHom_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hpoly_ode := forward_poly_ode_of_autonRatFuncDeriv D_M a₀_M a₁_M a₂_M n z_M
    (hfM_poly ▸ hDz_M)
  have ha₂_M_eq := forward_poly_ode_coeff_eq D_M a₀_M a₁_M a₂_M n z_M.num z_M.denom
    (RatFunc.num_ne_zero hzM_ne) z_M.denom_ne_zero hpoly_ode
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨q₂, hq₂_ne, hq₂_eq⟩ := rat_eq_of_int_mul_eq_nat hn_pos ha₂_M_eq
  have ha₂_eq : a₂ = algebraMap ℚ K q₂ := (algebraMap K M).injective <| by
    change a₂_M = algebraMap K M (algebraMap ℚ K q₂)
    rw [← IsScalarTower.algebraMap_apply ℚ K M, hq₂_eq]
  exact ⟨a₀, a₁, q₂, hq₂_ne, ha₂_eq ▸ hf⟩

end ForwardHelpers

section ConverseHelpers

private lemma exists_root_zpow_neg_eq {U : Type*} [Field U] [IsAlgClosed U]
    {m₁ : ℤ} (hm₁ : m₁ ≠ 0) {m₂ : ℕ} {v : U} (hv : v ≠ 0) :
    ∃ y : U, y ≠ 0 ∧ y ^ (-m₁) = v ^ (m₂ : ℤ) := by
  let k₁ : ℕ := m₁.natAbs
  have hk₁ : 0 < k₁ := Int.natAbs_pos.mpr hm₁
  let rhs : U := if 0 ≤ m₁ then (v ^ m₂)⁻¹ else v ^ m₂
  let P : U[X] := Polynomial.X ^ k₁ - Polynomial.C rhs
  have hP_deg : P.degree ≠ 0 := by
    intro h0
    have hcoeff := Polynomial.coeff_eq_zero_of_degree_lt
      (h0.trans_lt (Nat.cast_pos.mpr hk₁))
    have h1 : P.coeff k₁ = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hk₁.ne']
    exact one_ne_zero (h1.symm.trans hcoeff)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root P hP_deg
  have hy_pow : y ^ k₁ = rhs := by
    have h1 : y ^ k₁ - rhs = 0 := by simpa [P, Polynomial.IsRoot] using hy
    exact sub_eq_zero.mp h1
  have hrhs0 : rhs ≠ 0 := by
    dsimp [rhs]
    split_ifs
    · exact inv_ne_zero (pow_ne_zero m₂ hv)
    · exact pow_ne_zero m₂ hv
  have hy0 : y ≠ 0 := fun h0 ↦ hrhs0 (by rw [← hy_pow, h0, zero_pow hk₁.ne'])
  refine ⟨y, hy0, ?_⟩
  by_cases hm_nonneg : 0 ≤ m₁
  · have hm_eq : m₁ = (k₁ : ℤ) := (Int.natAbs_of_nonneg hm_nonneg).symm
    have hrhs_eq : rhs = (v ^ m₂)⁻¹ := by simp [rhs, hm_nonneg]
    rw [hm_eq, zpow_neg, zpow_natCast, hy_pow, hrhs_eq, inv_inv, zpow_natCast]
  · have hm_neg : m₁ ≤ 0 := by omega
    have hm_eq : -m₁ = (k₁ : ℤ) := (Int.ofNat_natAbs_of_nonpos hm_neg).symm
    have hrhs_eq : rhs = v ^ m₂ := by simp [rhs, hm_nonneg]
    rw [hm_eq, zpow_natCast, hy_pow, hrhs_eq, zpow_natCast]

private lemma exists_root_pow_eq_zpow_neg {U : Type*} [Field U] [IsAlgClosed U]
    {m₁ : ℤ} {m₂ : ℕ} (hm₂ : 0 < m₂) {y : U} (hy : y ≠ 0) :
    ∃ v : U, v ≠ 0 ∧ v ^ m₂ = y ^ (-m₁) := by
  let P : U[X] := Polynomial.X ^ m₂ - Polynomial.C (y ^ (-m₁))
  have hP_deg : P.degree ≠ 0 := by
    intro h0
    have hcoeff := Polynomial.coeff_eq_zero_of_degree_lt
      (h0.trans_lt (Nat.cast_pos.mpr hm₂))
    have h1 : P.coeff m₂ = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hm₂.ne']
    exact one_ne_zero (h1.symm.trans hcoeff)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root P hP_deg
  have hv_pow : v ^ m₂ = y ^ (-m₁) := by
    have h1 : v ^ m₂ - y ^ (-m₁) = 0 := by simpa [P, Polynomial.IsRoot] using hv
    exact sub_eq_zero.mp h1
  have hv0 : v ≠ 0 := fun h0 ↦ zpow_ne_zero (-m₁) hy (by rw [← hv_pow, h0, zero_pow hm₂.ne'])
  exact ⟨v, hv0, hv_pow⟩

private lemma algIndep_xy_of_algIndep_vw
    {K U : Type*} [Field K] [Field U] [Algebra K U]
    {a₂ : K} (ha₂ : a₂ ≠ 0) {m₁ : ℤ} (hm₁ : m₁ ≠ 0) {m₂ : ℕ} (hm₂ : 0 < m₂)
    {v w x y : U} (hvw : AlgebraicIndependent K ![v, w])
    (hv0 : v ≠ 0) (hy0 : y ≠ 0) (hyv : y ^ (-m₁) = v ^ (m₂ : ℤ))
    (hx_eq : x = -w / (algebraMap K U a₂ * v)) :
    AlgebraicIndependent K ![x, y] := by
  classical
  let k₁ : ℕ := m₁.natAbs
  have hk₁ : 0 < k₁ := Int.natAbs_pos.mpr hm₁
  let N : IntermediateField K U := IntermediateField.adjoin K ({v, w, y} : Set U)
  let L₁ : IntermediateField K U := IntermediateField.adjoin K ({v, w} : Set U)
  let L₂ : IntermediateField K U := IntermediateField.adjoin K ({x, y} : Set U)
  have hL₁_le : L₁ ≤ N := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
    rcases hz with rfl | rfl <;> exact IntermediateField.subset_adjoin K _ (by simp)
  let _ : Algebra L₁ N := RingHom.toAlgebra (IntermediateField.inclusion hL₁_le)
  let _ : IsScalarTower K L₁ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower L₁ N U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hv_L₁ : v ∈ L₁ := IntermediateField.subset_adjoin K _ (by simp)
  have hw_L₁ : w ∈ L₁ := IntermediateField.subset_adjoin K _ (by simp)
  have hy_alg_L₁ : IsAlgebraic L₁ y := by
    let P : L₁[X] := Polynomial.X ^ k₁ -
      Polynomial.C (⟨if 0 ≤ m₁ then (v ^ m₂)⁻¹ else v ^ m₂, by
        split_ifs
        · exact L₁.inv_mem (pow_mem hv_L₁ m₂)
        · exact pow_mem hv_L₁ m₂⟩ : L₁)
    refine ⟨P, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : L₁[X] ↦ p.coeff k₁) h0
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hk₁.ne'] at hc
    · simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change y ^ k₁ - (if 0 ≤ m₁ then (v ^ m₂)⁻¹ else v ^ m₂) = 0
      by_cases hm_nonneg : 0 ≤ m₁
      · have hm_eq : m₁ = (k₁ : ℤ) := (Int.natAbs_of_nonneg hm_nonneg).symm
        simp only [hm_nonneg, ↓reduceIte, sub_eq_zero]
        have h1 : (y ^ k₁ : U)⁻¹ = v ^ m₂ := by
          simpa [hm_eq, zpow_neg, zpow_natCast] using hyv
        calc y ^ k₁ = ((y ^ k₁ : U)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (v ^ m₂)⁻¹ := by rw [h1]
      · have hm_neg : m₁ ≤ 0 := by omega
        have hm_eq : -m₁ = (k₁ : ℤ) := (Int.ofNat_natAbs_of_nonpos hm_neg).symm
        simp only [hm_nonneg, ↓reduceIte, sub_eq_zero]
        simpa [hm_eq, zpow_natCast] using hyv
  have hL₁_N_alg : Algebra.IsAlgebraic L₁ N := by
    constructor
    rintro ⟨z, hz⟩
    have hz_alg : IsAlgebraic L₁ z := by
      induction hz using IntermediateField.adjoin_induction with
      | mem u hu =>
        rcases hu with hu | hu | hu
        · rw [hu]
          exact isAlgebraic_algebraMap (⟨v, hv_L₁⟩ : L₁)
        · rw [hu]
          exact isAlgebraic_algebraMap (⟨w, hw_L₁⟩ : L₁)
        · rw [hu]
          exact hy_alg_L₁
      | algebraMap a => exact isAlgebraic_algebraMap (⟨algebraMap K U a, L₁.algebraMap_mem a⟩ : L₁)
      | add _ _ _ _ ha hb => exact ha.add hb
      | inv _ _ ha => exact IsAlgebraic.inv_iff.mpr ha
      | mul _ _ _ _ ha hb => exact ha.mul hb
    obtain ⟨p, hp0, hp⟩ := hz_alg
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    change (IsScalarTower.toAlgHom L₁ N U) (Polynomial.aeval (⟨z, hz⟩ : N) p) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom L₁ N U)]
    exact hp
  have htr_L₁ : Algebra.trdeg K L₁ = 2 := by
    have hrange : ({v, w} : Set U) = Set.range ![v, w] := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      tauto
    have hL₁_eq : L₁ = IntermediateField.adjoin K (Set.range ![v, w]) :=
      congrArg (IntermediateField.adjoin K) hrange
    rw [(IntermediateField.equivOfEq hL₁_eq).trdeg_eq]
    exact (algebraicIndependent_iff_trdeg_adjoin_eq ![v, w]).mp hvw
  have htr_N : Algebra.trdeg K N = 2 := by
    have hadd := trdeg_add_eq (R := K) (S := L₁) (A := N)
    rw [htr_L₁, (trdeg_eq_zero (R := L₁) (A := N)), add_zero] at hadd
    exact hadd.symm
  have hL₂_le : L₂ ≤ N := IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
    rcases hz with rfl | rfl
    · rw [hx_eq]
      exact N.div_mem (N.neg_mem (IntermediateField.subset_adjoin K _ (by simp)))
        (N.mul_mem (N.algebraMap_mem a₂) (IntermediateField.subset_adjoin K _ (by simp)))
    · exact IntermediateField.subset_adjoin K _ (by simp)
  let _ : Algebra L₂ N := RingHom.toAlgebra (IntermediateField.inclusion hL₂_le)
  let _ : IsScalarTower K L₂ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower L₂ N U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hx_L₂ : x ∈ L₂ := IntermediateField.subset_adjoin K _ (by simp)
  have hy_L₂ : y ∈ L₂ := IntermediateField.subset_adjoin K _ (by simp)
  have hv_alg_L₂ : IsAlgebraic L₂ v := by
    let P : L₂[X] := Polynomial.X ^ m₂ - Polynomial.C (⟨y ^ (-m₁), zpow_mem hy_L₂ (-m₁)⟩ : L₂)
    refine ⟨P, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : L₂[X] ↦ p.coeff m₂) h0
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hm₂.ne'] at hc
    · simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change v ^ m₂ - y ^ (-m₁) = 0
      rw [hyv, zpow_natCast, sub_self]
  have hw_eq : w = -(algebraMap K U a₂ * x * v) := by
    rw [hx_eq]
    have ha₂U : algebraMap K U a₂ ≠ 0 := (map_ne_zero _).mpr ha₂
    field_simp [ha₂U, hv0]
  have hw_alg_L₂ : IsAlgebraic L₂ w := by
    rw [hw_eq]
    exact ((isAlgebraic_algebraMap (⟨algebraMap K U a₂, L₂.algebraMap_mem a₂⟩ : L₂)).mul
      (isAlgebraic_algebraMap (⟨x, hx_L₂⟩ : L₂)) |>.mul hv_alg_L₂).neg
  have hL₂_N_alg : Algebra.IsAlgebraic L₂ N := by
    constructor
    rintro ⟨z, hz⟩
    have hz_alg : IsAlgebraic L₂ z := by
      induction hz using IntermediateField.adjoin_induction with
      | mem u hu =>
        rcases hu with hu | hu | hu
        · rw [hu]; exact hv_alg_L₂
        · rw [hu]; exact hw_alg_L₂
        · rw [hu]; exact isAlgebraic_algebraMap (⟨y, hy_L₂⟩ : L₂)
      | algebraMap a => exact isAlgebraic_algebraMap (⟨algebraMap K U a, L₂.algebraMap_mem a⟩ : L₂)
      | add _ _ _ _ ha hb => exact ha.add hb
      | inv _ _ ha => exact IsAlgebraic.inv_iff.mpr ha
      | mul _ _ _ _ ha hb => exact ha.mul hb
    obtain ⟨p, hp0, hp⟩ := hz_alg
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    change (IsScalarTower.toAlgHom L₂ N U) (Polynomial.aeval (⟨z, hz⟩ : N) p) = 0
    rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom L₂ N U)]
    exact hp
  have htr_L₂ : Algebra.trdeg K L₂ = 2 := by
    have hadd := trdeg_add_eq (R := K) (S := L₂) (A := N)
    rw [htr_N, (trdeg_eq_zero (R := L₂) (A := N)), add_zero] at hadd
    exact hadd
  have hrange : ({x, y} : Set U) = Set.range ![x, y] := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  have hL₂_eq : L₂ = IntermediateField.adjoin K (Set.range ![x, y]) :=
    congrArg (IntermediateField.adjoin K) hrange
  rw [algebraicIndependent_iff_trdeg_adjoin_eq, ← (IntermediateField.equivOfEq hL₂_eq).trdeg_eq]
  exact htr_L₂

private lemma isAlgebraic_of_pow_eq_isAlgebraic {L U : Type*} [Field L] [Field U] [Algebra L U]
    {k : ℕ} (hk : 0 < k) {z y : U} (hz : IsAlgebraic L z) (hy : y ^ k = z) :
    IsAlgebraic L y := by
  have _ : Algebra.IsAlgebraic L L⟮z⟯ := IntermediateField.isAlgebraic_adjoin fun _ hw ↦ by
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact hz.isIntegral
  have hy_Lz : IsAlgebraic L⟮z⟯ y := by
    refine ⟨Polynomial.X ^ k - Polynomial.C ⟨z, IntermediateField.mem_adjoin_simple_self L z⟩,
      ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : L⟮z⟯[X] ↦ p.coeff k) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, hk.ne'] at hc
    · simp [hy]
  exact hy_Lz.restrictScalars L

private lemma exists_two_secondOrder_solutions
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (a₁ c₀ : K) :
    ∃ (v₁ w₁ v₂ w₂ : U),
      AlgebraicIndependent K ![v₁, w₁, v₂, w₂] ∧
      D_U v₁ = w₁ ∧
      D_U w₁ = algebraMap K U a₁ * w₁ - algebraMap K U c₀ * v₁ ∧
      D_U v₂ = w₂ ∧
      D_U w₂ = algebraMap K U a₁ * w₂ - algebraMap K U c₀ * v₂ := by
  let B₀ : IntermediateField K U := ⊥
  have hB₀_diff : B₀.IsDifferentialIntermediateField D_U := by
    intro z hz
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [hU.extends]
    exact B₀.algebraMap_mem (D_K c)
  have hB₀_fg : Derivation.IsDiffFinitelyGenerated K hB₀_diff.restrictDerivation := by
    refine Derivation.IsDiffFinitelyGenerated.of_adjoin_eq_top
      hB₀_diff.restrictDerivation (S := ∅) ?_
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
    change algebraMap K B₀ c ∈ IntermediateField.adjoin K ((∅ : Finset B₀) : Set B₀)
    exact IntermediateField.algebraMap_mem _ c
  let c_a₁ : FractionRing (MvPolynomial (Fin 4) B₀) :=
    algebraMap B₀ (FractionRing (MvPolynomial (Fin 4) B₀)) (algebraMap K B₀ a₁)
  let c_c₀ : FractionRing (MvPolynomial (Fin 4) B₀) :=
    algebraMap B₀ (FractionRing (MvPolynomial (Fin 4) B₀)) (algebraMap K B₀ c₀)
  let sys4 : Fin 4 → FractionRing (MvPolynomial (Fin 4) B₀) :=
    ![PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 1,
      c_a₁ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 1 -
        c_c₀ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 0,
      PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 3,
      c_a₁ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 3 -
        c_c₀ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 2]
  obtain ⟨u₄, hu₄_ind, hu₄_ode⟩ :=
    hU.exists_algIndep_mvRatFuncODESystem_solution hB₀_diff hB₀_fg sys4
  have hu₄_K : AlgebraicIndependent K u₄ :=
    hu₄_ind.restrictScalars (algebraMap K B₀).injective
  have hφ_K : ∀ c : K, PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hu₄_ind
      (algebraMap B₀ (FractionRing (MvPolynomial (Fin 4) B₀)) (algebraMap K B₀ c)) =
      algebraMap K U c := fun c ↦ by
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply K B₀ U]
  have hu₄_eq : ![u₄ 0, u₄ 1, u₄ 2, u₄ 3] = u₄ := by
    ext i
    fin_cases i <;> rfl
  refine ⟨u₄ 0, u₄ 1, u₄ 2, u₄ 3, hu₄_eq.symm ▸ hu₄_K, ?_, ?_, ?_, ?_⟩
  · exact (hu₄_ode 0).trans
      (PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX hu₄_ind 1)
  · have h1 := hu₄_ode 1
    rw [show sys4 1 = c_a₁ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 1 -
        c_c₀ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 0 from rfl,
      map_sub, map_mul, map_mul, hφ_K, hφ_K,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX] at h1
    exact h1
  · exact (hu₄_ode 2).trans
      (PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX hu₄_ind 3)
  · have h1 := hu₄_ode 3
    rw [show sys4 3 = c_a₁ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 3 -
        c_c₀ * PaperLib.MvPolynomial.fractionRingX B₀ (Fin 4) 2 from rfl,
      map_sub, map_mul, map_mul, hφ_K, hφ_K,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX] at h1
    exact h1

private lemma riccati_skewExp_sol_of_secondOrder {k K U : Type*} [CommRing k] [Field K] [CharZero K]
    [Field U] [CharZero U] [Algebra k U] [Algebra K U]
    {D_U : Derivation k U U} {f : RatFunc K} {a₀ a₁ : K} {q₂ : ℚ} (hq₂ : q₂ ≠ 0)
    (heval_f : ∀ z : U, Polynomial.aeval z f.num / Polynomial.aeval z f.denom =
      algebraMap K U (algebraMap ℚ K q₂) * z ^ 2 + algebraMap K U a₁ * z + algebraMap K U a₀)
    (ha₂_eq : algebraMap K U (algebraMap ℚ K q₂) = (q₂.num : U) / (q₂.den : U))
    (ha₂_deriv : D_U (algebraMap K U (algebraMap ℚ K q₂)) = 0)
    {v w x y : U} (hv0 : v ≠ 0) (hy0 : y ≠ 0)
    (hDv : D_U v = w)
    (hDw : D_U w = algebraMap K U a₁ * w - algebraMap K U (algebraMap ℚ K q₂ * a₀) * v)
    (hyv : y ^ (-q₂.num) = v ^ (q₂.den : ℤ))
    (hx_eq : x = -w / (algebraMap K U (algebraMap ℚ K q₂) * v)) :
    D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom ∧
      D_U y = (Polynomial.aeval x (RatFunc.X : RatFunc K).num /
        Polynomial.aeval x (RatFunc.X : RatFunc K).denom) * y := by
  let a₂ : K := algebraMap ℚ K q₂
  have ha₂U : algebraMap K U a₂ ≠ 0 := by
    rw [ha₂_eq]
    exact div_ne_zero (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hq₂))
      (Nat.cast_ne_zero.mpr q₂.den_nz)
  have hw_eq : w = -algebraMap K U a₂ * x * v := by
    rw [hx_eq]
    dsimp [a₂] at ha₂U ⊢
    field_simp [ha₂U, hv0]
  refine ⟨?_, ?_⟩
  · rw [heval_f x]
    have hDx_div : D_U x =
        ((algebraMap K U a₂ * v) * (-D_U w) - (-w) * (algebraMap K U a₂ * D_U v +
          D_U (algebraMap K U a₂) * v)) / (algebraMap K U a₂ * v) ^ 2 := by
      conv_lhs => rw [hx_eq]
      rw [D_U.leibniz_div, map_neg, D_U.leibniz]
      simp_rw [smul_eq_mul]
      dsimp [a₂]
      rw [div_eq_mul_inv, inv_pow]
      ring
    rw [hDx_div, ha₂_deriv, zero_mul, add_zero, hDv, hDw, hx_eq]
    dsimp [a₂] at ha₂U ⊢
    simp only [map_mul]
    field_simp [ha₂U, hv0]
    ring
  · have hlog_y := Derivation.logDeriv_zpow D_U hy0 (-q₂.num)
    have hlog_v := Derivation.logDeriv_zpow D_U hv0 (q₂.den : ℤ)
    rw [hyv] at hlog_y
    have hlog := hlog_v.symm.trans hlog_y
    rw [hDv] at hlog
    have hm₁_U : (-q₂.num : U) ≠ 0 := by
      have hm₁ : (-q₂.num : ℤ) ≠ 0 := neg_ne_zero.mpr (Rat.num_ne_zero.mpr hq₂)
      exact_mod_cast hm₁
    have hm₂_U : (q₂.den : U) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
    have hDy_div : D_U y / y = x := by
      apply mul_left_cancel₀ hm₁_U
      have hlog' : (q₂.den : U) * (w / v) = (-q₂.num : U) * (D_U y / y) := by
        simpa using hlog
      rw [← hlog', hw_eq, mul_div_cancel_right₀ _ hv0, ha₂_eq]
      field_simp [hm₂_U]
    have hDy_eq : D_U y = x * y := (div_eq_iff hy0).mp hDy_div
    simpa [RatFunc.num_X, RatFunc.denom_X] using hDy_eq

private lemma wronskian_combo_isAlgebraic
    {k K U : Type*} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k U] [Algebra K U]
    {D_U : Derivation k U U} {a₁ c₀ : K} {q₂ : ℚ} (hq₂ : q₂ ≠ 0)
    {v₁ w₁ v₂ w₂ x₁ y₁ x₂ y₂ v w x y : U}
    (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0)
    (hW_ne : v₁ * w₂ - v₂ * w₁ ≠ 0)
    (hDv₁ : D_U v₁ = w₁) (hDw₁ : D_U w₁ = algebraMap K U a₁ * w₁ - algebraMap K U c₀ * v₁)
    (hDv₂ : D_U v₂ = w₂) (hDw₂ : D_U w₂ = algebraMap K U a₁ * w₂ - algebraMap K U c₀ * v₂)
    (hDv : D_U v = w) (hDw : D_U w = algebraMap K U a₁ * w - algebraMap K U c₀ * v)
    (hy₁_pow : y₁ ^ (-q₂.num) = v₁ ^ (q₂.den : ℤ))
    (hy₂_pow : y₂ ^ (-q₂.num) = v₂ ^ (q₂.den : ℤ))
    (hv_pow : v ^ q₂.den = y ^ (-q₂.num))
    (hx₁_eq : x₁ = -w₁ / (algebraMap K U (algebraMap ℚ K q₂) * v₁))
    (hx₂_eq : x₂ = -w₂ / (algebraMap K U (algebraMap ℚ K q₂) * v₂))
    (hx_eq : x = -w / (algebraMap K U (algebraMap ℚ K q₂) * v)) :
    ∃ (c : Fin 2 → D_U.constantSubfield),
      let L : IntermediateField K U := IntermediateField.adjoin K
        (Set.range (Function.uncurry ![ ![x₁, y₁], ![x₂, y₂] ]) ∪
          Set.range (fun p ↦ (c p : U)))
      IsAlgebraic L x ∧ IsAlgebraic L y := by
  let a₂ : K := algebraMap ℚ K q₂
  have ha₂U : algebraMap K U a₂ ≠ 0 := by
    have ha₂ : a₂ ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hq₂
    exact (map_ne_zero (algebraMap K U)).mpr ha₂
  let W : U := v₁ * w₂ - v₂ * w₁
  have hDW : D_U W = algebraMap K U a₁ * W := by
    dsimp [W]
    rw [map_sub, D_U.leibniz, D_U.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hDv₁, hDw₂, hDv₂, hDw₁]
    ring
  let c₁_val : U := (v * w₂ - v₂ * w) / W
  let c₂_val : U := (v₁ * w - v * w₁) / W
  have hDc₁ : D_U c₁_val = 0 := by
    have hnum : D_U (v * w₂ - v₂ * w) = algebraMap K U a₁ * (v * w₂ - v₂ * w) := by
      rw [map_sub, D_U.leibniz, D_U.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hDv, hDw₂, hDv₂, hDw]
      ring
    dsimp [c₁_val]
    rw [D_U.leibniz_div, hnum, hDW, smul_eq_mul, smul_eq_mul]
    ring
  have hDc₂ : D_U c₂_val = 0 := by
    have hnum : D_U (v₁ * w - v * w₁) = algebraMap K U a₁ * (v₁ * w - v * w₁) := by
      rw [map_sub, D_U.leibniz, D_U.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hDv₁, hDw, hDv, hDw₁]
      ring
    dsimp [c₂_val]
    rw [D_U.leibniz_div, hnum, hDW, smul_eq_mul, smul_eq_mul]
    ring
  let c : Fin 2 → D_U.constantSubfield :=
    ![⟨c₁_val, Derivation.mem_constantSubfield_iff.mpr hDc₁⟩,
      ⟨c₂_val, Derivation.mem_constantSubfield_iff.mpr hDc₂⟩]
  refine ⟨c, ?_⟩
  let L : IntermediateField K U := IntermediateField.adjoin K
    (Set.range (Function.uncurry ![ ![x₁, y₁], ![x₂, y₂] ]) ∪ Set.range (fun p ↦ (c p : U)))
  have hx₁_L : x₁ ∈ L := IntermediateField.subset_adjoin K _ (Or.inl ⟨(0, 0), rfl⟩)
  have hy₁_L : y₁ ∈ L := IntermediateField.subset_adjoin K _ (Or.inl ⟨(0, 1), rfl⟩)
  have hx₂_L : x₂ ∈ L := IntermediateField.subset_adjoin K _ (Or.inl ⟨(1, 0), rfl⟩)
  have hy₂_L : y₂ ∈ L := IntermediateField.subset_adjoin K _ (Or.inl ⟨(1, 1), rfl⟩)
  have hc₁_L : c₁_val ∈ L := IntermediateField.subset_adjoin K _ (Or.inr ⟨0, rfl⟩)
  have hc₂_L : c₂_val ∈ L := IntermediateField.subset_adjoin K _ (Or.inr ⟨1, rfl⟩)
  have hm₂ : 0 < q₂.den := Nat.pos_of_ne_zero q₂.den_nz
  have hv₁_eq : ((⟨y₁ ^ (-q₂.num), zpow_mem hy₁_L (-q₂.num)⟩ : L) : U) = v₁ ^ q₂.den := by
    simpa [zpow_natCast] using hy₁_pow
  have hv₁_alg : IsAlgebraic L v₁ :=
    isAlgebraic_of_pow_eq_isAlgebraic hm₂
      (isAlgebraic_algebraMap (⟨y₁ ^ (-q₂.num), zpow_mem hy₁_L (-q₂.num)⟩ : L)) hv₁_eq.symm
  have hv₂_eq : ((⟨y₂ ^ (-q₂.num), zpow_mem hy₂_L (-q₂.num)⟩ : L) : U) = v₂ ^ q₂.den := by
    simpa [zpow_natCast] using hy₂_pow
  have hv₂_alg : IsAlgebraic L v₂ :=
    isAlgebraic_of_pow_eq_isAlgebraic hm₂
      (isAlgebraic_algebraMap (⟨y₂ ^ (-q₂.num), zpow_mem hy₂_L (-q₂.num)⟩ : L)) hv₂_eq.symm
  have hw₁_eq : w₁ = -(algebraMap K U a₂ * x₁ * v₁) := by
    rw [hx₁_eq]
    dsimp [a₂] at ha₂U ⊢
    field_simp [ha₂U, hv₁0]
  have hw₂_eq : w₂ = -(algebraMap K U a₂ * x₂ * v₂) := by
    rw [hx₂_eq]
    dsimp [a₂] at ha₂U ⊢
    field_simp [ha₂U, hv₂0]
  have hw₁_alg : IsAlgebraic L w₁ := by
    rw [hw₁_eq]
    exact ((isAlgebraic_algebraMap (⟨algebraMap K U a₂, L.algebraMap_mem a₂⟩ : L)).mul
      (isAlgebraic_algebraMap (⟨x₁, hx₁_L⟩ : L)) |>.mul hv₁_alg).neg
  have hw₂_alg : IsAlgebraic L w₂ := by
    rw [hw₂_eq]
    exact ((isAlgebraic_algebraMap (⟨algebraMap K U a₂, L.algebraMap_mem a₂⟩ : L)).mul
      (isAlgebraic_algebraMap (⟨x₂, hx₂_L⟩ : L)) |>.mul hv₂_alg).neg
  have hv_eq : v = c₁_val * v₁ + c₂_val * v₂ := by
    have hW' : W ≠ 0 := hW_ne
    rw [show c₁_val * v₁ + c₂_val * v₂ =
        ((v * w₂ - v₂ * w) * v₁ + (v₁ * w - v * w₁) * v₂) / W by
      dsimp [c₁_val, c₂_val]; ring]
    rw [eq_div_iff hW']
    dsimp [W]
    ring
  have hw_eq : w = c₁_val * w₁ + c₂_val * w₂ := by
    have hW' : W ≠ 0 := hW_ne
    rw [show c₁_val * w₁ + c₂_val * w₂ =
        ((v * w₂ - v₂ * w) * w₁ + (v₁ * w - v * w₁) * w₂) / W by
      dsimp [c₁_val, c₂_val]; ring]
    rw [eq_div_iff hW']
    dsimp [W]
    ring
  have hv_alg : IsAlgebraic L v := by
    rw [hv_eq]
    exact ((isAlgebraic_algebraMap (⟨c₁_val, hc₁_L⟩ : L)).mul hv₁_alg).add
      ((isAlgebraic_algebraMap (⟨c₂_val, hc₂_L⟩ : L)).mul hv₂_alg)
  have hw_alg : IsAlgebraic L w := by
    rw [hw_eq]
    exact ((isAlgebraic_algebraMap (⟨c₁_val, hc₁_L⟩ : L)).mul hw₁_alg).add
      ((isAlgebraic_algebraMap (⟨c₂_val, hc₂_L⟩ : L)).mul hw₂_alg)
  have hx_alg : IsAlgebraic L x := by
    rw [hx_eq, div_eq_mul_inv]
    exact hw_alg.neg.mul
      ((isAlgebraic_algebraMap (⟨algebraMap K U a₂, L.algebraMap_mem a₂⟩ : L)).mul hv_alg).inv
  have hy_alg : IsAlgebraic L y := by
    let m₁ : ℤ := q₂.num
    let k₁ : ℕ := m₁.natAbs
    have hk₁ : 0 < k₁ := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq₂)
    by_cases hm_nonneg : 0 ≤ m₁
    · have hm_eq : m₁ = (k₁ : ℤ) := (Int.natAbs_of_nonneg hm_nonneg).symm
      have hy_pow : y ^ k₁ = (v ^ q₂.den)⁻¹ := by
        have h1 : (y ^ k₁)⁻¹ = v ^ q₂.den := by
          simpa [m₁, hm_eq, zpow_neg, zpow_natCast] using hv_pow.symm
        rw [← h1, inv_inv]
      exact isAlgebraic_of_pow_eq_isAlgebraic hk₁ ((hv_alg.pow q₂.den).inv) hy_pow
    · have hm_neg : m₁ ≤ 0 := by omega
      have hm_eq : -m₁ = (k₁ : ℤ) := (Int.ofNat_natAbs_of_nonpos hm_neg).symm
      have hy_pow : y ^ k₁ = v ^ q₂.den := by
        simpa [m₁, hm_eq, zpow_natCast] using hv_pow.symm
      exact isAlgebraic_of_pow_eq_isAlgebraic hk₁ (hv_alg.pow q₂.den) hy_pow
  exact ⟨hx_alg, hy_alg⟩

private lemma nonautonomous_converse
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K)
    (a₀ a₁ : K) (q₂ : ℚ) (hq₂ : q₂ ≠ 0)
    (hf : f = RatFunc.C (algebraMap ℚ K q₂) * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X +
      RatFunc.C a₀) :
    IsAlmostInternalToConstants (K := K) D_U (skewExpSystem f RatFunc.X) ∧
      IsInternalToConstants (K := K) D_U (ode1System f) := by
  classical
  have _ : IsAlgClosed U := hU.isAlgClosed
  have _ : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  let a₂ : K := algebraMap ℚ K q₂
  have ha₂ : a₂ ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hq₂
  refine ⟨?_, (f_is_riccati hU f).mpr ⟨a₀, a₁, a₂, hf⟩⟩
  have heval_f : ∀ z : U, Polynomial.aeval z f.num / Polynomial.aeval z f.denom =
      algebraMap K U a₂ * z ^ 2 + algebraMap K U a₁ * z + algebraMap K U a₀ := fun z ↦ by
    have hp : f = algebraMap K[X] (RatFunc K) (Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) := by
      rw [hf]
      simp [a₂, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hp, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]
    simp
  let m₁ : ℤ := q₂.num
  let m₂ : ℕ := q₂.den
  have hm₁ : m₁ ≠ 0 := Rat.num_ne_zero.mpr hq₂
  have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero q₂.den_nz
  have hq₂_eq : q₂ = (m₁ : ℚ) / (m₂ : ℚ) := (Rat.num_div_den q₂).symm
  have ha₂_eq : algebraMap K U a₂ = (m₁ : U) / (m₂ : U) := by
    dsimp [a₂]
    rw [← IsScalarTower.algebraMap_apply ℚ K U, hq₂_eq, map_div₀, map_intCast, map_natCast]
  have ha₂_deriv : D_U (algebraMap K U a₂) = 0 := by
    have hD_int : ∀ z : ℤ, D_U (z : U) = 0 := fun z ↦ by
      rw [← zsmul_one z, map_zsmul, D_U.map_one_eq_zero, smul_zero]
    have hD_nat : ∀ n : ℕ, D_U (n : U) = 0 := fun n ↦ by simp
    rw [ha₂_eq, D_U.leibniz_div, hD_int, hD_nat, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨v₁, w₁, v₂, w₂, hu₄_K, hDv₁, hDw₁, hDv₂, hDw₂⟩ :=
    exists_two_secondOrder_solutions hU a₁ (a₂ * a₀)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hu₄_K.ne_zero (i := 0) h0
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hu₄_K.ne_zero (i := 2) h0
  have hW_ne : v₁ * w₂ - v₂ * w₁ ≠ 0 := by
    intro h0
    let P_W : MvPolynomial (Fin 4) K :=
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 1
    have hP_ne : P_W ≠ 0 := by
      intro hP0
      have hev := congrArg (MvPolynomial.aeval (![1, 0, 0, 1] : Fin 4 → K)) hP0
      simp [P_W] at hev
    have hev_0 : MvPolynomial.aeval ![v₁, w₁, v₂, w₂] P_W = 0 := by
      simpa [P_W] using h0
    exact hP_ne ((algebraicIndependent_iff_injective_aeval.mp hu₄_K) (by rw [hev_0, map_zero]))
  obtain ⟨y₁, hy₁_ne, hy₁_pow⟩ := exists_root_zpow_neg_eq (m₂ := m₂) hm₁ hv₁_ne
  obtain ⟨y₂, hy₂_ne, hy₂_pow⟩ := exists_root_zpow_neg_eq (m₂ := m₂) hm₁ hv₂_ne
  let x₁ : U := -w₁ / (algebraMap K U a₂ * v₁)
  let x₂ : U := -w₂ / (algebraMap K U a₂ * v₂)
  have h1_ode := riccati_skewExp_sol_of_secondOrder hq₂ heval_f ha₂_eq ha₂_deriv hv₁_ne hy₁_ne
    hDv₁ hDw₁ hy₁_pow rfl
  have h2_ode := riccati_skewExp_sol_of_secondOrder hq₂ heval_f ha₂_eq ha₂_deriv hv₂_ne hy₂_ne
    hDv₂ hDw₂ hy₂_pow rfl
  have hvw₁ : AlgebraicIndependent K ![v₁, w₁] := by
    have h01 : ![v₁, w₁] = ![v₁, w₁, v₂, w₂] ∘ ![0, 1] := by
      ext i; fin_cases i <;> rfl
    rw [h01]
    exact hu₄_K.comp ![0, 1] (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide))
  have hvw₂ : AlgebraicIndependent K ![v₂, w₂] := by
    have h23 : ![v₂, w₂] = ![v₁, w₁, v₂, w₂] ∘ ![2, 3] := by
      ext i; fin_cases i <;> rfl
    rw [h23]
    exact hu₄_K.comp ![2, 3] (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide))
  have hx₁y₁_ind := algIndep_xy_of_algIndep_vw ha₂ hm₁ hm₂ hvw₁ hv₁_ne hy₁_ne hy₁_pow rfl
  have hx₂y₂_ind := algIndep_xy_of_algIndep_vw ha₂ hm₁ hm₂ hvw₂ hv₂_ne hy₂_ne hy₂_pow rfl
  let ySol : Fin 2 → Fin 2 → U := ![ ![x₁, y₁], ![x₂, y₂] ]
  rw [isAlmostInternalToConstants_iff]
  refine ⟨2, ySol, fun i ↦ ?_, fun xy hxy ↦ ?_⟩
  · fin_cases i
    · change IsGenericSolution (K := K) D_U (skewExpSystem f RatFunc.X) ![x₁, y₁]
      rw [isGenericSolution_skewExpSystem_iff]
      obtain ⟨hx1, hy1⟩ := (algebraicIndependent_finTwo_iff x₁ y₁).mp hx₁y₁_ind
      exact ⟨hx1, hy1, h1_ode.1, h1_ode.2⟩
    · change IsGenericSolution (K := K) D_U (skewExpSystem f RatFunc.X) ![x₂, y₂]
      rw [isGenericSolution_skewExpSystem_iff]
      obtain ⟨hx2, hy2⟩ := (algebraicIndependent_finTwo_iff x₂ y₂).mp hx₂y₂_ind
      exact ⟨hx2, hy2, h2_ode.1, h2_ode.2⟩
  · let x : U := xy 0
    let y : U := xy 1
    have hxy_eq : ![x, y] = xy := by
      ext i
      fin_cases i <;> rfl
    have hxy' : IsGenericSolution (K := K) D_U (skewExpSystem f RatFunc.X) ![x, y] :=
      hxy_eq ▸ hxy
    rw [isGenericSolution_skewExpSystem_iff] at hxy'
    obtain ⟨hx_tr, hy_tr, hDx, hDy⟩ := hxy'
    have hDx_alg : D_U x =
        algebraMap K U a₂ * x ^ 2 + algebraMap K U a₁ * x + algebraMap K U a₀ := by
      rw [← heval_f x]
      exact hDx
    have hDy_alg : D_U y = x * y := by
      simpa [RatFunc.num_X, RatFunc.denom_X] using hDy
    have hy0 : y ≠ 0 := fun h0 ↦ hy_tr (h0 ▸ isAlgebraic_zero)
    obtain ⟨v, hv0, hv_pow⟩ := exists_root_pow_eq_zpow_neg (m₁ := m₁) hm₂ hy0
    have hDv : D_U v = -(algebraMap K U a₂ * x * v) := by
      have hlog_v := Derivation.logDeriv_zpow D_U hv0 (m₂ : ℤ)
      have hlog_y := Derivation.logDeriv_zpow D_U hy0 (-m₁)
      have hlog_v' : D_U (y ^ (-m₁)) / y ^ (-m₁) = ((m₂ : ℤ) : U) * (D_U v / v) := by
        simpa [zpow_natCast, hv_pow] using hlog_v
      have hlog := hlog_v'.symm.trans hlog_y
      rw [hDy_alg, mul_div_cancel_right₀ _ hy0] at hlog
      have hm₂_U : (m₂ : U) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
      have hDv_div : D_U v / v = -(algebraMap K U a₂ * x) := by
        apply mul_left_cancel₀ hm₂_U
        have h1 : (m₂ : U) * (D_U v / v) = (-m₁ : U) * x := by simpa using hlog
        rw [h1, ha₂_eq]
        field_simp [hm₂_U]
      exact ((div_eq_iff hv0).mp hDv_div).trans (neg_mul _ v)
    let w : U := D_U v
    have hDw : D_U w = algebraMap K U a₁ * w - algebraMap K U (a₂ * a₀) * v := by
      dsimp [w]
      rw [hDv, map_neg, Derivation.leibniz, Derivation.leibniz, ha₂_deriv]
      simp only [smul_eq_mul, mul_zero, add_zero, hDx_alg, hDv, map_mul]
      ring
    have hx_eq : x = -w / (algebraMap K U a₂ * v) := by
      rw [show w = -(algebraMap K U a₂ * x * v) from hDv]
      field_simp [(map_ne_zero _).mpr ha₂, hv0]
    obtain ⟨c, hcx, hcy⟩ := wronskian_combo_isAlgebraic hq₂ hv₁_ne hv₂_ne hW_ne hDv₁ hDw₁
      hDv₂ hDw₂ rfl hDw hy₁_pow hy₂_pow hv_pow rfl rfl hx_eq
    refine ⟨2, c, fun j ↦ ?_⟩
    fin_cases j
    · exact hcx
    · exact hcy

end ConverseHelpers

section MainTheorem

/-- **Theorem 3 (`\label{thm-nonaut}`, Kumbhakar–Srinivasan)**: over a characteristic-zero
differential field `(K, D_K)` with universal differential extension `(U, D_U)` and `f : RatFunc K`,
the skew-exponential system `x' = f(x), y' = x y` (`skewExpSystem f RatFunc.X`) is almost internal
to the constants and `x' = f(x)` (`ode1System f`) is internal to the constants if and only if
`f(X) = a₂ X² + a₁ X + a₀` for some `a₀, a₁ : K` and a nonzero rational number `a₂ : ℚ`. -/
theorem nonautonomous_almostInternal_and_internal_iff
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K) :
    (IsAlmostInternalToConstants (K := K) D_U (skewExpSystem f RatFunc.X) ∧
      IsInternalToConstants (K := K) D_U (ode1System f)) ↔
      ∃ (a₀ a₁ : K) (a₂ : ℚ), a₂ ≠ 0 ∧
        f = RatFunc.C (algebraMap ℚ K a₂) * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X +
          RatFunc.C a₀ := by
  constructor
  · rintro ⟨h_almost, h_int⟩
    exact nonautonomous_forward hU f h_almost h_int
  · rintro ⟨a₀, a₁, a₂, ha₂, hf⟩
    exact nonautonomous_converse hU f a₀ a₁ a₂ ha₂ hf

/-- **Intended-domain non-vacuity witness**: there exists a characteristic-zero differential
field `(K, D_K)` with non-vanishing derivation (`∃ t : K, D_K t ≠ 0`, realized by `K = RatFunc ℚ`
and `D_K = RatFunc.deriv`), a universal differential extension `(U, D_U)`, and a nonzero rational
function `f : RatFunc K` (realized by `X² + T`) satisfying both
`IsAlmostInternalToConstants (K := K) D_U (skewExpSystem f RatFunc.X)` and
`IsInternalToConstants (K := K) D_U (ode1System f)`. -/
theorem nonautonomous_riccati_nonvacuity_witness :
    ∃ (K U : Type) (_ : Field K) (_ : CharZero K) (_ : Field U)
      (_ : Algebra ℚ K) (_ : Algebra ℚ U) (_ : Algebra K U) (_ : IsScalarTower ℚ K U)
      (D_K : Derivation ℚ K K) (D_U : Derivation ℚ U U) (f : RatFunc K),
      (∃ t : K, D_K t ≠ 0) ∧ f ≠ 0 ∧
      D_K.IsUniversalDiffExtension D_U ∧
      IsAlmostInternalToConstants (K := K) D_U (skewExpSystem f RatFunc.X) ∧
      IsInternalToConstants (K := K) D_U (ode1System f) := by
  let K := RatFunc ℚ
  let D_K : Derivation ℚ K K :=
    { toFun := RatFunc.deriv
      map_add' := RatFunc.deriv_add
      map_smul' := fun r x ↦ by
        have hr : algebraMap ℚ K r = RatFunc.C r := RingHom.congr_fun (RingHom.ext_rat _ _) r
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, hr, RatFunc.deriv_mul,
          RatFunc.deriv_C, zero_mul, zero_add]
      map_one_eq_zero' := RatFunc.deriv_one
      leibniz' := fun x y ↦ by
        change RatFunc.deriv (x * y) = x * RatFunc.deriv y + y * RatFunc.deriv x
        rw [RatFunc.deriv_mul, mul_comm y, add_comm] }
  have hDK_X : D_K RatFunc.X ≠ 0 := by
    change RatFunc.deriv RatFunc.X ≠ 0
    rw [RatFunc.deriv_X]
    exact one_ne_zero
  obtain ⟨U, fU, cU, aQU, aKU, towU, D_U, hU⟩ := Derivation.exists_isUniversalDiffExtension K D_K
  let _ := fU
  let _ := aQU
  let _ := aKU
  let _ := towU
  let f : RatFunc K := RatFunc.X ^ 2 + RatFunc.C (RatFunc.X : K)
  have hf : f = RatFunc.C (algebraMap ℚ K 1) * RatFunc.X ^ 2 +
      RatFunc.C (0 : K) * RatFunc.X + RatFunc.C (RatFunc.X : K) := by
    simp [f]
  have hf0 : f ≠ 0 := by
    intro h0
    have hnum : (Polynomial.X ^ 2 + Polynomial.C (RatFunc.X : K) : K[X]) = 0 := by
      apply RatFunc.algebraMap_injective K
      simpa [f, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff 2) hnum
    simp at hcoeff
  obtain ⟨h_almost, h_int⟩ := (nonautonomous_almostInternal_and_internal_iff hU f).mpr
    ⟨RatFunc.X, 0, 1, one_ne_zero, hf⟩
  exact ⟨K, U, inferInstance, inferInstance, fU, inferInstance, aQU, aKU, towU, D_K, D_U, f,
    ⟨RatFunc.X, hDK_X⟩, hf0, hU, h_almost, h_int⟩

end MainTheorem

end

end Papers.arxiv_2509_02439
