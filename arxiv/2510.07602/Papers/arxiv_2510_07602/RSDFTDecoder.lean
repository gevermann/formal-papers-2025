module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.InformationTheory.Coding.BerlekampMassey.Basic
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Papers.arxiv_2510_07602.HGP

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Ideal-Theoretic DFT and Syndrome Decoding for Reed–Solomon and Dual Reed–Solomon Codes

This module provides the Reed–Solomon and dual Reed–Solomon syndrome-decoding machinery used in
Sections 4.2 and 5 of *Noisy-Syndrome Decoding of Hypergraph Product Codes* (`arXiv:2510.07602`):
* Primitive roots in characteristic `2` (`odd_of_isPrimitiveRoot_charTwo`,
  `natCast_eq_one_of_isPrimitiveRoot_charTwo`, `exists_isPrimitiveRoot_galoisField_two`).
* Ideal-theoretic factorization `prod_X_sub_pow_eq_X_pow_sub_one` and explicit inverse DFT
  interpolation `idftPoly` with `idftPoly_eval`, `eq_idftPoly_of_eval`, and
  `mem_reedSolomonCode_iff_idftPoly_coeff_eq_zero`.
* Universal DFT + Berlekamp–Massey + Chien search + Forney's formula syndrome decoder
  `dftSyndromeDecode` (`dftSyndromeDecode_correct`), built on `InformationTheory.berlekampMasseyRun`
  from `PaperLib.InformationTheory.Coding.BerlekampMassey.Basic`.
* Matrix-level bridges `rsMatrixSyndromeDecode` (radius `(m - k) / 2` for any parity-check matrix
  of `RS_q(γ; m; k)`) and `rsDualMatrixSyndromeDecode` (radius `k / 2` for any parity-check matrix
  of `(RS_q(γ; m; k))⊥`, using `coe_grsNodalUnit_isPrimitiveRoot`).
-/

public section

noncomputable section

open Matrix Polynomial

namespace Papers.arxiv_2510_07602

/-! ### 1. Primitive roots in characteristic `2` and ideal-theoretic DFT structure -/

section IdealDFT

/-- In characteristic `2`, the order `m > 0` of any primitive `m`-th root of unity is odd. -/
theorem odd_of_isPrimitiveRoot_charTwo {F : Type*} [Field F] [CharP F 2] {γ : F} {m : ℕ}
    (hm : 0 < m) (hγ : IsPrimitiveRoot γ m) : Odd m := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨q, hq⟩ := hnot
  have hsq : (γ ^ q + 1) ^ 2 = 0 := by
    calc (γ ^ q + 1) ^ 2 = (γ ^ q) ^ 2 + 2 * (γ ^ q) + 1 := by ring
      _ = (γ ^ q) ^ 2 + 1 := by simp [CharTwo.two_eq_zero]
      _ = γ ^ (q + q) + 1 := by rw [← pow_mul, mul_two]
      _ = γ ^ m + 1 := by rw [hq]
      _ = 1 + 1 := by rw [hγ.pow_eq_one]
      _ = 0 := CharTwo.add_self_eq_zero 1
  have h1 : γ ^ q + 1 = 0 := sq_eq_zero_iff.mp hsq
  have hpow : γ ^ q = 1 := CharTwo.add_eq_zero.mp h1
  have hdvd : m ∣ q := hγ.dvd_of_pow_eq_one q hpow
  have hq_pos : 0 < q := by omega
  have hle : m ≤ q := Nat.le_of_dvd hq_pos hdvd
  omega

/-- In characteristic `2`, `(m : F) = 1` for every `m > 0` admitting a primitive `m`-th root. -/
theorem natCast_eq_one_of_isPrimitiveRoot_charTwo {F : Type*} [Field F] [CharP F 2] {γ : F} {m : ℕ}
    (hm : 0 < m) (hγ : IsPrimitiveRoot γ m) : (m : F) = 1 := by
  obtain ⟨q, rfl⟩ := odd_of_isPrimitiveRoot_charTwo hm hγ
  push_cast
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp [h2]

/-- Existence of a primitive `(2 ^ d - 1)`-th root of unity in `GaloisField 2 d` for every
`d ≠ 0`. -/
theorem exists_isPrimitiveRoot_galoisField_two (d : ℕ) (hd : d ≠ 0) :
    ∃ γ : GaloisField 2 d, IsPrimitiveRoot γ (2 ^ d - 1) := by
  classical
  have _ : NeZero d := ⟨hd⟩
  have _ : Fintype (GaloisField 2 d) := Fintype.ofFinite (GaloisField 2 d)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 d)ˣ)
  have hcard_F : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d hd
  have hcard_units : Fintype.card (GaloisField 2 d)ˣ = 2 ^ d - 1 := by
    rw [Fintype.card_units, hcard_F]
  have hord : orderOf g = 2 ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  refine ⟨(g : GaloisField 2 d), ?_⟩
  have hord_coe : orderOf (g : GaloisField 2 d) = 2 ^ d - 1 :=
    (orderOf_injective (Units.coeHom (GaloisField 2 d)) Units.val_injective g).trans hord
  rw [← hord_coe]
  exact IsPrimitiveRoot.orderOf (g : GaloisField 2 d)

/-- Powers `t ↦ γ ^ (t : ℕ)` on `Fin m` are injective for any primitive `m`-th root `γ`. -/
theorem injective_pow_fin_of_isPrimitiveRoot {F : Type*} [CommMonoidWithZero F] {γ : F} {m : ℕ}
    (hγ : IsPrimitiveRoot γ m) :
    Function.Injective (fun t : Fin m ↦ γ ^ (t : ℕ)) :=
  fun i j hij ↦ Fin.ext (hγ.injOn_pow (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2) hij)

/-- Ideal-theoretic factorization: for a primitive `m`-th root of unity `γ` (`m > 0`),
`∏ t : Fin m, (X - C (γ ^ t)) = X ^ m - 1`. -/
theorem prod_X_sub_pow_eq_X_pow_sub_one {F : Type*} [Field F] {γ : F} {m : ℕ}
    (hm : 0 < m) (hγ : IsPrimitiveRoot γ m) :
    (∏ t : Fin m, (Polynomial.X - Polynomial.C (γ ^ (t : ℕ)))) = Polynomial.X ^ m - 1 := by
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  have hmonic_lhs : (∏ t : Fin m, (Polynomial.X - Polynomial.C (γ ^ (t : ℕ)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hmonic_rhs : (Polynomial.X ^ m - (1 : F[X])).Monic := by
    rw [sub_eq_add_neg]
    exact (Polynomial.monic_X_pow m).add_of_left
      (by
        have hlt : ((-1 : F[X]).degree) < ((Polynomial.X ^ m : F[X]).degree) := by
          rw [Polynomial.degree_neg, Polynomial.degree_one, Polynomial.degree_X_pow]
          exact_mod_cast hm
        exact hlt)
  have hdeg_lhs : (∏ t : Fin m, (Polynomial.X - Polynomial.C (γ ^ (t : ℕ)))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdeg_rhs : (Polynomial.X ^ m - (1 : F[X])).natDegree = m := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow m
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hm
  have hdvd : (∏ t : Fin m, (Polynomial.X - Polynomial.C (γ ^ (t : ℕ)))) ∣
      (Polynomial.X ^ m - 1) := by
    refine Finset.prod_dvd_of_coprime ?_ fun t _ ↦ ?_
    · intro i _ j _ hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hij (hinj heq)))
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
        pow_mul, hγ.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hmonic_rhs.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hmonic_lhs.ne_zero hq0
    rw [← hq, hdeg_lhs, hdeg_rhs] at hmul
    omega
  have hlc : q.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hq
    rw [hmonic_rhs.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic_lhs.leadingCoeff,
      one_mul] at h1
    exact h1.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
    have hc : q.coeff 0 = 1 := by rw [← hdeg_q, Polynomial.coeff_natDegree]; exact hlc
    rw [hc, map_one]
  rw [hq, hq1, mul_one]

/-- Explicit inverse discrete Fourier transform (interpolation) polynomial
`E(X) = ∑_{j < m} ((1 / m) ∑_{t < m} e_t γ^{-j t}) X^j` of degree `< m`. -/
def idftPoly {F : Type*} [Field F] (γ : F) (m : ℕ) (e : Fin m → F) : F[X] :=
  ∑ j : Fin m,
    Polynomial.C ((m : F)⁻¹ * ∑ t : Fin m, e t * (γ⁻¹) ^ ((j : ℕ) * (t : ℕ))) *
      Polynomial.X ^ (j : ℕ)

/-- Coefficient formula for `idftPoly` at `j < m`. -/
theorem idftPoly_coeff {F : Type*} [Field F] (γ : F) (m : ℕ) (e : Fin m → F)
    {j : ℕ} (hj : j < m) :
    (idftPoly γ m e).coeff j =
      (m : F)⁻¹ * ∑ t : Fin m, e t * (γ⁻¹) ^ (j * (t : ℕ)) := by
  rw [idftPoly, ← Polynomial.lcoeff_apply j, map_sum]
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h)
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coefficients of `idftPoly` vanish for all `j ≥ m`. -/
theorem idftPoly_coeff_eq_zero_of_ge {F : Type*} [Field F] (γ : F) (m : ℕ) (e : Fin m → F)
    {j : ℕ} (hj : m ≤ j) :
    (idftPoly γ m e).coeff j = 0 := by
  rw [idftPoly, ← Polynomial.lcoeff_apply j, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : j ≠ (i : ℕ) := by omega
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  simp [hne]

/-- `idftPoly γ m e` lies in `Polynomial.degreeLT F m`. -/
theorem idftPoly_mem_degreeLT {F : Type*} [Field F] (γ : F) (m : ℕ) (e : Fin m → F) :
    idftPoly γ m e ∈ Polynomial.degreeLT F m := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : idftPoly γ m e = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
  · rw [Polynomial.degree_eq_natDegree h0]
    norm_cast
    by_contra hge
    push Not at hge
    have hc := idftPoly_coeff_eq_zero_of_ge γ m e hge
    rw [Polynomial.coeff_natDegree] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc

/-- `idftPoly` is additive in `e`. -/
theorem idftPoly_add {F : Type*} [Field F] (γ : F) (m : ℕ) (e₁ e₂ : Fin m → F) :
    idftPoly γ m (e₁ + e₂) = idftPoly γ m e₁ + idftPoly γ m e₂ := by
  ext j
  by_cases hj : j < m
  · rw [Polynomial.coeff_add, idftPoly_coeff _ _ _ hj, idftPoly_coeff _ _ _ hj,
      idftPoly_coeff _ _ _ hj, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun t _ ↦ by simp [add_mul]
  · push Not at hj
    rw [Polynomial.coeff_add, idftPoly_coeff_eq_zero_of_ge _ _ _ hj,
      idftPoly_coeff_eq_zero_of_ge _ _ _ hj, idftPoly_coeff_eq_zero_of_ge _ _ _ hj, add_zero]

/-- `idftPoly` maps `0` to `0`. -/
theorem idftPoly_zero {F : Type*} [Field F] (γ : F) (m : ℕ) :
    idftPoly γ m (0 : Fin m → F) = 0 := by
  ext j
  by_cases hj : j < m
  · simp [idftPoly_coeff _ _ _ hj]
  · push Not at hj
    simp [idftPoly_coeff_eq_zero_of_ge _ _ _ hj]

/-- **DFT Inversion**: `(idftPoly γ m e).eval (γ ^ r) = e r` whenever `γ` is a primitive `m`-th
root of unity and `(m : F) ≠ 0`. -/
theorem idftPoly_eval {F : Type*} [Field F] {γ : F} {m : ℕ}
    (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (e : Fin m → F) (r : Fin m) :
    (idftPoly γ m e).eval (γ ^ (r : ℕ)) = e r := by
  have hm_pos : 0 < m := Fin.pos r
  have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  rw [idftPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hre : (∑ j : Fin m, (m : F)⁻¹ * (∑ t : Fin m, e t * (γ⁻¹) ^ ((j : ℕ) * (t : ℕ))) *
      (γ ^ (r : ℕ)) ^ (j : ℕ)) =
      (m : F)⁻¹ * ∑ t : Fin m, e t * ∑ j : Fin m, (γ ^ (r : ℕ) * (γ⁻¹) ^ (t : ℕ)) ^ (j : ℕ) := by
    rw [Finset.mul_sum]
    calc ∑ j : Fin m, (m : F)⁻¹ * (∑ t : Fin m, e t * (γ⁻¹) ^ ((j : ℕ) * (t : ℕ))) *
            (γ ^ (r : ℕ)) ^ (j : ℕ)
        = ∑ j : Fin m, ∑ t : Fin m,
            (m : F)⁻¹ * (e t * ((γ ^ (r : ℕ) * (γ⁻¹) ^ (t : ℕ)) ^ (j : ℕ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ) (j : ℕ)]
          ring
      _ = ∑ t : Fin m, ∑ j : Fin m,
            (m : F)⁻¹ * (e t * ((γ ^ (r : ℕ) * (γ⁻¹) ^ (t : ℕ)) ^ (j : ℕ))) :=
          Finset.sum_comm
      _ = ∑ t : Fin m, (m : F)⁻¹ * (e t * ∑ j : Fin m,
            (γ ^ (r : ℕ) * (γ⁻¹) ^ (t : ℕ)) ^ (j : ℕ)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hre, Finset.sum_eq_single r]
  · have h1 : γ ^ (r : ℕ) * (γ⁻¹) ^ (r : ℕ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hγ0, one_pow]
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_comm (e r) (m : F), ← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  · intro t _ ht
    set ω : F := γ ^ (r : ℕ) * (γ⁻¹) ^ (t : ℕ)
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      apply ht
      apply hinj
      have hmul : ω * γ ^ (t : ℕ) = γ ^ (r : ℕ) := by
        dsimp only [ω]
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ0, one_pow, mul_one]
      rw [h1, one_mul] at hmul
      exact hmul
    have hω_pow : ω ^ m = 1 := by
      dsimp only [ω]
      rw [mul_pow, ← pow_mul, mul_comm (r : ℕ) m, pow_mul, hγ.pow_eq_one, one_pow, one_mul,
        ← pow_mul, mul_comm (t : ℕ) m, pow_mul, inv_pow, hγ.pow_eq_one, inv_one, one_pow]
    have hsum_zero : ∑ j : Fin m, ω ^ (j : ℕ) = 0 := by
      have hfin : ∑ j : Fin m, ω ^ (j : ℕ) = ∑ j ∈ Finset.range m, ω ^ j :=
        Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) m
      rw [hfin]
      have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, ω ^ j) * (ω - 1) = ω ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
      have hgeom_m := hgeom m
      rw [hω_pow, sub_self] at hgeom_m
      exact (mul_eq_zero.mp hgeom_m).resolve_right (sub_ne_zero.mpr hω_ne1)
    rw [hsum_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Uniqueness of the degree-`< m` interpolating polynomial: any `E ∈ degreeLT F m` matching `e`
on `{1, γ, ..., γ^{m-1}}` equals `idftPoly γ m e`. -/
theorem eq_idftPoly_of_eval {F : Type*} [Field F] {γ : F} {m : ℕ}
    (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) {E : F[X]}
    (hE : E ∈ Polynomial.degreeLT F m) {e : Fin m → F}
    (heval : ∀ r : Fin m, E.eval (γ ^ (r : ℕ)) = e r) :
    E = idftPoly γ m e := by
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  have h1 : TauCeti.grsEvalLinearMap (fun t : Fin m ↦ γ ^ (t : ℕ)) 1 m ⟨E, hE⟩ =
      TauCeti.grsEvalLinearMap (fun t : Fin m ↦ γ ^ (t : ℕ)) 1 m
        ⟨idftPoly γ m e, idftPoly_mem_degreeLT γ m e⟩ := by
    ext r
    simp only [TauCeti.grsEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul]
    rw [heval r, idftPoly_eval hγ hm e r]
  have hsub := TauCeti.injective_grsEvalLinearMap hinj 1 (by simp : m ≤ Fintype.card (Fin m)) h1
  exact congrArg Subtype.val hsub

/-- Characterization of Reed–Solomon codewords via vanishing high-order DFT coefficients:
`c ∈ RS_q(γ; m; k)` iff `(idftPoly γ m c).coeff j = 0` for all `k ≤ j < m`. -/
theorem mem_reedSolomonCode_iff_idftPoly_coeff_eq_zero {F : Type*} [Field F] {γ : F} {m k : ℕ}
    (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m) {c : Fin m → F} :
    c ∈ TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k ↔
      ∀ j : ℕ, k ≤ j → j < m → (idftPoly γ m c).coeff j = 0 := by
  rw [TauCeti.mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfeval⟩ j hkj hjm
    have hfm : f ∈ Polynomial.degreeLT F m :=
      Polynomial.degreeLT_mono hk hf
    have heq : f = idftPoly γ m c := eq_idftPoly_of_eval hγ hm hfm hfeval
    rw [← heq]
    by_cases hf0 : f = 0
    · simp [hf0]
    · rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0] at hf
      have hdeg : f.natDegree < k := by exact_mod_cast hf
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hzero
    refine ⟨idftPoly γ m c, ?_, fun r ↦ idftPoly_eval hγ hm c r⟩
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : idftPoly γ m c = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
    · rw [Polynomial.degree_eq_natDegree h0]
      norm_cast
      by_contra hge
      push Not at hge
      have hlt_m : (idftPoly γ m c).natDegree < m := by
        have hmem := idftPoly_mem_degreeLT γ m c
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0] at hmem
        exact_mod_cast hmem
      have hc0 := hzero _ hge hlt_m
      rw [Polynomial.coeff_natDegree] at hc0
      exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc0

end IdealDFT

/-! ### 2. DFT + Berlekamp–Massey + Chien + Forney syndrome decoder (RS and RS⊥) -/

section DFTBMDecoder

/-- Power-sum syndrome `S_r = ∑_{i < m} e_i α^{(r+1) i}` for `α ∈ F`. -/
private def powerSumSyndrome {F : Type*} [Field F] {m : ℕ} (α : F) (e : Fin m → F) (r : ℕ) : F :=
  ∑ i : Fin m, e i * α ^ ((r + 1) * (i : ℕ))

/-- Error-locator polynomial `∏_{e_i ≠ 0} (1 - α^i X)` over `F`. -/
private def errLocPoly {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (α : F) (e : Fin m → F) :
    F[X] :=
  ∏ i ∈ Finset.univ.filter fun i : Fin m ↦ e i ≠ 0,
    (1 - Polynomial.C (α ^ (i : ℕ)) * Polynomial.X)

private lemma errLocPoly_coeff_zero {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (α : F) (e : Fin m → F) : (errLocPoly α e).coeff 0 = 1 := by
  rw [errLocPoly]
  refine Finset.prod_induction _ (fun p : F[X] ↦ p.coeff 0 = 1)
    (fun p q hp hq ↦ by rw [Polynomial.mul_coeff_zero, hp, hq, mul_one])
    (by simp) fun i _ ↦ by simp

private lemma errLocPoly_natDegree_le {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (α : F) (e : Fin m → F) : (errLocPoly α e).natDegree ≤ hammingNorm e := by
  rw [errLocPoly, hammingNorm, Finset.card_eq_sum_ones]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))

private lemma isLFSRGenerator_errLocPoly {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {α : F} (hα : α ≠ 0) (e : Fin m → F) (N : ℕ) :
    InformationTheory.IsLFSRGenerator (powerSumSyndrome α e) N (errLocPoly α e)
      (hammingNorm e) := by
  rw [InformationTheory.isLFSRGenerator_iff]
  refine ⟨errLocPoly_coeff_zero α e, errLocPoly_natDegree_le α e, fun k hkL _ ↦ ?_⟩
  set L := hammingNorm e
  set Λ := errLocPoly α e
  simp only [powerSumSyndrome, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hei : e i = 0
  · simp [hei]
  · have hαi : α ^ (i : ℕ) ≠ 0 := pow_ne_zero (i : ℕ) hα
    set x : F := α ^ (i : ℕ)
    have hcongr : ∑ j ∈ Finset.range (L + 1), Λ.coeff j * (e i * α ^ ((k - j + 1) * (i : ℕ))) =
        e i * x ^ (k + 1) * ∑ j ∈ Finset.range (L + 1), Λ.coeff j * (x⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j < L + 1 := Finset.mem_range.mp hj
      have hpow : x ^ (k - j + 1) = x ^ (k + 1) * (x⁻¹) ^ j := by
        calc x ^ (k - j + 1) = x ^ (k - j + 1) * (x ^ j * (x⁻¹) ^ j) := by
              rw [← mul_pow, mul_inv_cancel₀ hαi, one_pow, mul_one]
          _ = (x ^ (k - j + 1) * x ^ j) * (x⁻¹) ^ j := by ring
          _ = x ^ (k + 1) * (x⁻¹) ^ j := by
              rw [← pow_add, show k - j + 1 + j = k + 1 by omega]
      have hpm : α ^ ((k - j + 1) * (i : ℕ)) = x ^ (k - j + 1) := by
        dsimp only [x]; rw [← pow_mul, mul_comm (k - j + 1) (i : ℕ)]
      rw [hpm, hpow]; ring
    have heval : ∑ j ∈ Finset.range (L + 1), Λ.coeff j * (x⁻¹) ^ j = Λ.eval (x⁻¹) :=
      (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (errLocPoly_natDegree_le α e)) (x⁻¹)).symm
    have hroot : Λ.eval (x⁻¹) = 0 := by
      rw [show Λ = errLocPoly α e from rfl, errLocPoly, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩) ?_
      simp [x, mul_inv_cancel₀ hαi]
    rw [hcongr, heval, hroot, mul_zero]

private lemma hammingNorm_le_of_isLFSRGenerator_powerSum {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} {α : F} (hα0 : α ≠ 0) (hinj : Function.Injective (fun i : Fin m ↦ α ^ (i : ℕ)))
    {e : Fin m → F} {M : ℕ} {Λ : F[X]} {L : ℕ} (hM : L + hammingNorm e ≤ M)
    (hgen : InformationTheory.IsLFSRGenerator (powerSumSyndrome α e) M Λ L) :
    hammingNorm e ≤ L := by
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ e i ≠ 0
  set s : ℕ := S.card
  have hs_eq : s = hammingNorm e := rfl
  let idx : Fin s ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hidx_ne : ∀ j : Fin s, e (idx j) ≠ 0 :=
    fun j ↦ (Finset.mem_filter.mp (S.equivFin.symm j).2).2
  let u : Fin s → F := fun j ↦ α ^ (idx j : ℕ)
  have hu_inj : Function.Injective u := hinj.comp idx.injective
  have hu_ne : ∀ j : Fin s, u j ≠ 0 := fun j ↦ pow_ne_zero _ hα0
  let P : F[X] := ∑ j ∈ Finset.range (L + 1), Polynomial.C (Λ.coeff j) * Polynomial.X ^ (L - j)
  have hP_deg : P.natDegree ≤ L := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjL : j < L + 1 := Finset.mem_range.mp hj
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    omega
  have hP_coeffL : P.coeff L = 1 := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply L, map_sum, Finset.sum_eq_single 0]
    · simp [Polynomial.lcoeff_apply, hgen.1]
    · intro j hj hj0
      have hjL : j < L + 1 := Finset.mem_range.mp hj
      simp [Polynomial.lcoeff_apply, show L ≠ L - j by omega]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ L)) h0
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hP_coeffL
    exact zero_ne_one hP_coeffL
  let w : Fin s → F := fun j ↦ e (idx j) * u j * P.eval (u j)
  have hVw : (Matrix.vandermonde u)ᵀ *ᵥ w = 0 := by
    ext r
    have hrec := hgen.2.2 (L + (r : ℕ)) (Nat.le_add_right L r) (by omega)
    have hsum_eq : ∑ j ∈ Finset.range (L + 1), Λ.coeff j * powerSumSyndrome α e (L + r.1 - j) =
        ∑ q : Fin s, (u q) ^ (r : ℕ) * w q := by
      have hinner : ∀ j ∈ Finset.range (L + 1),
          powerSumSyndrome α e (L + r.1 - j) =
            ∑ q : Fin s, e (idx q) * (u q) ^ (L + r.1 - j + 1) := by
        intro j _
        rw [powerSumSyndrome]
        have hsub : ∑ i : Fin m, e i * α ^ ((L + r.1 - j + 1) * (i : ℕ)) =
            ∑ i ∈ S, e i * α ^ ((L + r.1 - j + 1) * (i : ℕ)) := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
          rw [Finset.mem_filter, not_and, not_not] at hiS
          simp [hiS (Finset.mem_univ i)]
        rw [hsub]
        refine Finset.sum_bij (fun i hi ↦ S.equivFin ⟨i, hi⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ Subtype.ext_iff.mp (S.equivFin.injective hab))
          (fun q _ ↦ ⟨(S.equivFin.symm q).1, (S.equivFin.symm q).2, by simp⟩)
          fun i hi ↦ ?_
        dsimp only [idx, u]
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.symm_apply_apply, Function.Embedding.coe_subtype]
        rw [← pow_mul, mul_comm (L + r.1 - j + 1) (i : ℕ)]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hinner j hj, Finset.mul_sum], Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hPeval : P.eval (u q) = ∑ j ∈ Finset.range (L + 1), Λ.coeff j * (u q) ^ (L - j) := by
        dsimp only [P]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp
      dsimp only [w]
      simp_rw [hPeval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show L + r.1 - j + 1 = r.1 + 1 + (L - j) by omega]
      ring
    rw [hsum_eq] at hrec
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply] using hrec
  have hvand_ne : (Matrix.vandermonde u)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (hu_inj.ne hj.ne')
  have hunit : IsUnit (Matrix.vandermonde u)ᵀ.det := isUnit_iff_ne_zero.mpr hvand_ne
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin s) (Fin s) F) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (((Matrix.vandermonde u)ᵀ)⁻¹ * (Matrix.vandermonde u)ᵀ) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = ((Matrix.vandermonde u)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde u)ᵀ *ᵥ w) :=
          (Matrix.mulVec_mulVec w _ _).symm
      _ = 0 := by rw [hVw, Matrix.mulVec_zero]
  have hP_roots : ∀ q : Fin s, u q ∈ P.roots.toFinset := fun q ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hwq : e (idx q) * u q * P.eval (u q) = 0 := congrFun hw0 q
    exact (mul_eq_zero.mp hwq).resolve_left (mul_ne_zero (hidx_ne q) (hu_ne q))
  have hcard_le : (Finset.univ.image u).card ≤ P.roots.toFinset.card :=
    Finset.card_le_card fun x hx ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      exact hP_roots q
  have himg_card : (Finset.univ.image u).card = s := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
  have hroots_card : P.roots.toFinset.card ≤ L :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
  omega

/-- Congruence for `berlekampMasseyRun`: two sequences agreeing on `< N` yield identical BM
states at step `N`. -/
private lemma berlekampMasseyRun_congr {F : Type*} [Field F] {S₁ S₂ : ℕ → F} {N : ℕ}
    (h : ∀ j < N, S₁ j = S₂ j) :
    InformationTheory.berlekampMasseyRun S₁ N = InformationTheory.berlekampMasseyRun S₂ N := by
  induction N with
  | zero => simp [InformationTheory.berlekampMasseyRun_zero]
  | succ k ih =>
    rw [InformationTheory.berlekampMasseyRun_succ, InformationTheory.berlekampMasseyRun_succ]
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [hprev]
    have hdisc : (InformationTheory.berlekampMasseyRun S₂ k).discrepancy S₁ k =
        (InformationTheory.berlekampMasseyRun S₂ k).discrepancy S₂ k := by
      simp only [InformationTheory.BMState.discrepancy_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h (k - i) (by omega)]
    rw [InformationTheory.BMState.step_def, InformationTheory.BMState.step_def, hdisc]

/-- Telescoping polynomial identity for Forney's formula:
`(1 - C a * X) * ∑_{r < M} C (a^{r+1}) * X^r = C a - C (a^{M+1}) * X^M`. -/
private lemma one_sub_C_mul_X_mul_geom_poly {F : Type*} [CommRing F] (a : F) (M : ℕ) :
    (1 - Polynomial.C a * Polynomial.X) *
        (∑ r ∈ Finset.range M, Polynomial.C (a ^ (r + 1)) * Polynomial.X ^ r) =
      Polynomial.C a - Polynomial.C (a ^ (M + 1)) * Polynomial.X ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : Polynomial.C a * Polynomial.C (a ^ (M + 1)) = Polynomial.C (a ^ (M + 2)) := by
      rw [← map_mul]; congr 1; ring
    have hX : Polynomial.X * (Polynomial.X : F[X]) ^ M = Polynomial.X ^ (M + 1) := by ring
    calc (Polynomial.C a - Polynomial.C (a ^ (M + 1)) * Polynomial.X ^ M) +
          (1 - Polynomial.C a * Polynomial.X) *
            (Polynomial.C (a ^ (M + 1)) * Polynomial.X ^ M)
        = Polynomial.C a -
            (Polynomial.C a * Polynomial.C (a ^ (M + 1))) * (Polynomial.X * Polynomial.X ^ M) := by
          ring
      _ = Polynomial.C a - Polynomial.C (a ^ (M + 1 + 1)) * Polynomial.X ^ (M + 1) := by
          rw [hpow, hX]

/-- Derivative evaluation of `∏ i ∈ s, (1 - C (x i) * X)` at `a` when `x t * a = 1`. -/
private lemma eval_derivative_prod_one_sub {F ι : Type*} [CommRing F] [DecidableEq ι]
    (s : Finset ι) (x : ι → F) {t : ι} (ht : t ∈ s) {a : F} (ha : x t * a = 1) :
    (Polynomial.derivative (∏ i ∈ s, (1 - Polynomial.C (x i) * Polynomial.X))).eval a =
      -x t * ∏ j ∈ s.erase t, (1 - x j * a) := by
  rw [← Finset.mul_prod_erase s _ ht, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_mul]
  have h0 : (1 - Polynomial.C (x t) * Polynomial.X).eval a = 0 := by
    simp [ha]
  have hd : (Polynomial.derivative (1 - Polynomial.C (x t) * Polynomial.X)).eval a = -x t := by
    simp
  rw [h0, zero_mul, add_zero, hd, Polynomial.eval_prod]
  simp

/-- **Universal DFT + Berlekamp–Massey + Chien + Forney syndrome decoder**:
recovers an error vector `e : Fin m → F` from its `m - k` DFT syndrome coefficients
`S r = (idftPoly γ m e).coeff (k + r)` whenever `2 * hammingNorm e ≤ m - k`. -/
def dftSyndromeDecode {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m k : ℕ) (S : Fin (m - k) → F) : Fin m → F :=
  let M : ℕ := 2 * ((m - k) / 2)
  let seq : ℕ → F := fun r ↦ if h : r < m - k then (m : F) * S ⟨r, h⟩ else 0
  let Λ : F[X] := (InformationTheory.berlekampMasseyRun seq M).connPoly
  let Spoly : F[X] := ∑ r ∈ Finset.range M, Polynomial.C (seq r) * Polynomial.X ^ r
  let Ω : F[X] := ∑ d ∈ Finset.range M, Polynomial.C ((Λ * Spoly).coeff d) * Polynomial.X ^ d
  fun t : Fin m ↦
    if Λ.eval (γ ^ (t : ℕ)) = 0 then
      -((γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) * Ω.eval (γ ^ (t : ℕ)) /
        (Polynomial.derivative Λ).eval (γ ^ (t : ℕ)))
    else
      0

/-- **Exactness of `dftSyndromeDecode`**: recovers every error `e : Fin m → F` of weight
`2 * hammingNorm e ≤ m - k` from its `m - k` DFT syndrome coefficients. -/
theorem dftSyndromeDecode_correct {F : Type*} [Field F] [DecidableEq F]
    {γ : F} {m k : ℕ} (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m)
    (e : Fin m → F) (he : 2 * hammingNorm e ≤ m - k) :
    dftSyndromeDecode γ m k (fun r ↦ (idftPoly γ m e).coeff (k + (r : ℕ))) = e := by
  by_cases hm0 : m = 0
  · subst hm0; ext t; exact Fin.elim0 t
  have hγ0 : γ ≠ 0 := hγ.ne_zero hm0
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  let M : ℕ := 2 * ((m - k) / 2)
  have hM_le : M ≤ m - k := Nat.mul_div_le (m - k) 2
  have h2w_le : 2 * hammingNorm e ≤ M := by omega
  let eTwist : Fin m → F := fun t ↦ e t * γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ))
  have heT_supp : ∀ t : Fin m, eTwist t ≠ 0 ↔ e t ≠ 0 := fun t ↦ by
    dsimp only [eTwist]
    have hfac : γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hγ0) (pow_ne_zero _ (inv_ne_zero hγ0))
    constructor
    · intro h he0; exact h (by simp [he0])
    · intro he0; rw [mul_assoc]; exact mul_ne_zero he0 hfac
  have hwt_eq : hammingNorm eTwist = hammingNorm e := by
    simp only [hammingNorm]
    congr 1; ext t; simp [heT_supp t]
  let seq : ℕ → F :=
    fun r ↦ if h : r < m - k then (m : F) * (idftPoly γ m e).coeff (k + r) else 0
  have hseq_eq : ∀ r < M, seq r = powerSumSyndrome γ⁻¹ eTwist r := by
    intro r hr
    have hrm : r < m - k := lt_of_lt_of_le hr hM_le
    simp only [seq, hrm, ↓reduceDIte, idftPoly_coeff γ m e (by omega : k + r < m),
      mul_inv_cancel_left₀ hm, powerSumSyndrome, eTwist]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpow : γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ)) * (γ⁻¹) ^ ((r + 1) * (t : ℕ)) =
        (γ⁻¹) ^ ((k + r) * (t : ℕ)) := by
      have hexp : k * (t : ℕ) + (r + 1) * (t : ℕ) = (t : ℕ) + (k + r) * (t : ℕ) := by ring
      rw [mul_assoc, ← pow_add, hexp, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ0,
        one_pow, one_mul]
    calc e t * (γ⁻¹) ^ ((k + r) * (t : ℕ))
        = e t * (γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ)) * (γ⁻¹) ^ ((r + 1) * (t : ℕ))) := by
          rw [hpow]
      _ = e t * γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ)) * (γ⁻¹) ^ ((r + 1) * (t : ℕ)) := by ring
  have hbm_congr : InformationTheory.berlekampMasseyRun seq M =
      InformationTheory.berlekampMasseyRun (powerSumSyndrome γ⁻¹ eTwist) M :=
    berlekampMasseyRun_congr hseq_eq
  have hgen : InformationTheory.IsLFSRGenerator (powerSumSyndrome γ⁻¹ eTwist) M
      (errLocPoly γ⁻¹ eTwist) (hammingNorm eTwist) :=
    isLFSRGenerator_errLocPoly (inv_ne_zero hγ0) eTwist M
  have hmin : ∀ Λ' L', InformationTheory.IsLFSRGenerator (powerSumSyndrome γ⁻¹ eTwist) M Λ' L' →
      hammingNorm eTwist ≤ L' := by
    intro Λ' L' h'
    by_contra hlt
    push Not at hlt
    have hle := hammingNorm_le_of_isLFSRGenerator_powerSum (inv_ne_zero hγ0)
      (injective_pow_fin_of_isPrimitiveRoot hγ.inv) (by omega) h'
    omega
  have hbm := InformationTheory.eq_connPoly_of_isLFSRGenerator_of_two_mul_le hgen hmin (by omega)
  have hΛ_eq : (InformationTheory.berlekampMasseyRun seq M).connPoly = errLocPoly γ⁻¹ eTwist := by
    rw [hbm_congr, hbm.1]
  set Λ : F[X] := errLocPoly γ⁻¹ eTwist
  set S_supp : Finset (Fin m) := Finset.univ.filter fun t : Fin m ↦ eTwist t ≠ 0
  set Spoly : F[X] := ∑ r ∈ Finset.range M, Polynomial.C (seq r) * Polynomial.X ^ r
  set Ω : F[X] := ∑ d ∈ Finset.range M, Polynomial.C ((Λ * Spoly).coeff d) * Polynomial.X ^ d
  let Ω_exact : F[X] := ∑ i ∈ S_supp,
    Polynomial.C (eTwist i * (γ⁻¹) ^ (i : ℕ)) *
      ∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X)
  have hΩ_eq : Ω = Ω_exact := by
    have hprod_eq : Λ * Spoly =
        Ω_exact - Polynomial.X ^ M * ∑ i ∈ S_supp,
          Polynomial.C (eTwist i * ((γ⁻¹) ^ (i : ℕ)) ^ (M + 1)) *
            ∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X) := by
      have hSpoly : Spoly = ∑ i ∈ S_supp, Polynomial.C (eTwist i) *
          ∑ r ∈ Finset.range M, Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (r + 1)) * Polynomial.X ^ r := by
        dsimp only [Spoly]
        have h1 : ∑ r ∈ Finset.range M, Polynomial.C (seq r) * Polynomial.X ^ r =
            ∑ r ∈ Finset.range M, ∑ i ∈ S_supp,
              Polynomial.C (eTwist i) * (Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (r + 1)) *
                Polynomial.X ^ r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hseq_eq r (Finset.mem_range.mp hr), powerSumSyndrome]
          simp only [map_sum, Finset.sum_mul]
          rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin m ↦ eTwist t ≠ 0) Finset.univ)]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul, pow_mul', mul_assoc]
          · intro i _ hi
            have hei0 : eTwist i = 0 := by
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [hei0]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      rw [hSpoly, Finset.mul_sum]
      have hterm : ∀ i ∈ S_supp,
          Λ * (Polynomial.C (eTwist i) *
            ∑ r ∈ Finset.range M,
              Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (r + 1)) * Polynomial.X ^ r) =
          Polynomial.C (eTwist i * (γ⁻¹) ^ (i : ℕ)) *
            (∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X)) -
          Polynomial.X ^ M * (Polynomial.C (eTwist i * ((γ⁻¹) ^ (i : ℕ)) ^ (M + 1)) *
            (∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X))) := by
        intro i hi
        have hΛi : Λ = (1 - Polynomial.C ((γ⁻¹) ^ (i : ℕ)) * Polynomial.X) *
            ∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X) := by
          dsimp only [Λ, errLocPoly]
          exact (Finset.mul_prod_erase S_supp _ hi).symm
        set Λi := ∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X)
        have htel := one_sub_C_mul_X_mul_geom_poly ((γ⁻¹) ^ (i : ℕ)) M
        calc Λ * (Polynomial.C (eTwist i) *
              ∑ r ∈ Finset.range M,
                Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (r + 1)) * Polynomial.X ^ r)
            = Polynomial.C (eTwist i) * Λi *
                ((1 - Polynomial.C ((γ⁻¹) ^ (i : ℕ)) * Polynomial.X) *
                  ∑ r ∈ Finset.range M,
                    Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (r + 1)) * Polynomial.X ^ r) := by
              rw [hΛi]; ring
          _ = Polynomial.C (eTwist i) * Λi *
                (Polynomial.C ((γ⁻¹) ^ (i : ℕ)) -
                  Polynomial.C (((γ⁻¹) ^ (i : ℕ)) ^ (M + 1)) * Polynomial.X ^ M) := by
              rw [htel]
          _ = Polynomial.C (eTwist i * (γ⁻¹) ^ (i : ℕ)) * Λi -
                Polynomial.X ^ M *
                  (Polynomial.C (eTwist i * ((γ⁻¹) ^ (i : ℕ)) ^ (M + 1)) * Λi) := by
              simp only [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hΩ_exact_deg : ∀ d, M ≤ d → Ω_exact.coeff d = 0 := by
      intro d hd
      rw [← Polynomial.lcoeff_apply d, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hcard_pos : 1 ≤ S_supp.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hdeg_le : (Polynomial.C (eTwist i * (γ⁻¹) ^ (i : ℕ)) *
          ∏ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X)).natDegree ≤
          S_supp.card - 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_prod_le (S_supp.erase i)
          (fun j : Fin m ↦ 1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X)).trans ?_
        calc ∑ j ∈ S_supp.erase i, (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X).natDegree
            ≤ ∑ _j ∈ S_supp.erase i, 1 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact (Polynomial.natDegree_sub_le _ _).trans
                (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
          _ = (S_supp.erase i).card := by simp
          _ = S_supp.card - 1 := Finset.card_erase_of_mem hi
      have hS_card : S_supp.card = hammingNorm e := hwt_eq
      rw [Polynomial.lcoeff_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    ext d
    by_cases hd : d < M
    · have hcΩ : Ω.coeff d = (Λ * Spoly).coeff d := by
        dsimp only [Ω]
        rw [← Polynomial.lcoeff_apply d, map_sum, Finset.sum_eq_single d]
        · simp [Polynomial.lcoeff_apply]
        · intro b _ hb; simp [Polynomial.lcoeff_apply, hb.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hd) h
      rw [hcΩ, hprod_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      simp [show ¬ M ≤ d by omega]
    · push Not at hd
      have hcΩ : Ω.coeff d = 0 := by
        dsimp only [Ω]
        rw [← Polynomial.lcoeff_apply d, map_sum]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hne : d ≠ b := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.lcoeff_apply, hne]
      rw [hcΩ, hΩ_exact_deg d hd]
  ext t
  change (if (InformationTheory.berlekampMasseyRun seq M).connPoly.eval (γ ^ (t : ℕ)) = 0 then
      -((γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) *
        (∑ d ∈ Finset.range M,
          Polynomial.C (((InformationTheory.berlekampMasseyRun seq M).connPoly * Spoly).coeff d) *
            Polynomial.X ^ d).eval (γ ^ (t : ℕ)) /
        (Polynomial.derivative
          (InformationTheory.berlekampMasseyRun seq M).connPoly).eval (γ ^ (t : ℕ)))
    else 0) = e t
  rw [hΛ_eq]
  change (if Λ.eval (γ ^ (t : ℕ)) = 0 then
      -((γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) * Ω.eval (γ ^ (t : ℕ)) /
        (Polynomial.derivative Λ).eval (γ ^ (t : ℕ)))
    else 0) = e t
  have hroot_iff : Λ.eval (γ ^ (t : ℕ)) = 0 ↔ e t ≠ 0 := by
    rw [← heT_supp t]
    dsimp only [Λ, errLocPoly]
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi, hev⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sub_eq_zero] at hev
      have heq_pow : γ ^ (t : ℕ) = γ ^ (i : ℕ) := by
        calc γ ^ (t : ℕ) = γ ^ (i : ℕ) * ((γ⁻¹) ^ (i : ℕ) * γ ^ (t : ℕ)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, one_mul]
          _ = γ ^ (i : ℕ) := by rw [← hev, mul_one]
      have hti : t = i := hinj heq_pow
      rw [hti]
      exact (Finset.mem_filter.mp hi).2
    · intro het
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, het⟩, ?_⟩
      simp [inv_mul_cancel₀ (pow_ne_zero (t : ℕ) hγ0)]
  by_cases het : e t = 0
  · have hnr : Λ.eval (γ ^ (t : ℕ)) ≠ 0 := fun h ↦ (hroot_iff.mp h) het
    simp [hnr, het]
  · have hr : Λ.eval (γ ^ (t : ℕ)) = 0 := hroot_iff.mpr het
    simp only [hr, ↓reduceIte, hΩ_eq]
    have htS : t ∈ S_supp := Finset.mem_filter.mpr ⟨Finset.mem_univ t, (heT_supp t).mpr het⟩
    have ha : (γ⁻¹) ^ (t : ℕ) * γ ^ (t : ℕ) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hγ0, one_pow]
    have hΩ_eval : Ω_exact.eval (γ ^ (t : ℕ)) =
        eTwist t * (γ⁻¹) ^ (t : ℕ) *
          ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)) := by
      dsimp only [Ω_exact]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single t]
      · simp [Polynomial.eval_prod]
      · intro i hi hit
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : ∏ j ∈ S_supp.erase i,
            (1 - Polynomial.C ((γ⁻¹) ^ (j : ℕ)) * Polynomial.X).eval (γ ^ (t : ℕ)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hit.symm, htS⟩) ?_
          simp [inv_mul_cancel₀ (pow_ne_zero (t : ℕ) hγ0)]
        rw [hzero, mul_zero]
      · intro h; exact absurd htS h
    have hΛ'_eval : (Polynomial.derivative Λ).eval (γ ^ (t : ℕ)) =
        -((γ⁻¹) ^ (t : ℕ)) * ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)) :=
      eval_derivative_prod_one_sub S_supp (fun i ↦ (γ⁻¹) ^ (i : ℕ)) htS ha
    have hprod_ne : ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ ?_
      have hjt : j ≠ t := (Finset.mem_erase.mp hj).1
      have h1 : (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ) = 1 := (sub_eq_zero.mp h0).symm
      have heq_pow : γ ^ (t : ℕ) = γ ^ (j : ℕ) := by
        calc γ ^ (t : ℕ) = γ ^ (j : ℕ) * ((γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, one_mul]
          _ = γ ^ (j : ℕ) := by rw [h1, mul_one]
      exact hjt (hinj heq_pow).symm
    have hdenom_ne : -((γ⁻¹) ^ (t : ℕ)) *
        ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hγ0))) hprod_ne
    rw [hΩ_eval, hΛ'_eval]
    have hdiv : -(eTwist t * (γ⁻¹) ^ (t : ℕ) *
        ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ))) /
        (-((γ⁻¹) ^ (t : ℕ)) *
          ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ))) = eTwist t := by
      rw [div_eq_iff hdenom_ne]
      ring
    calc -((γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) *
            (eTwist t * (γ⁻¹) ^ (t : ℕ) *
              ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ))) /
            (-((γ⁻¹) ^ (t : ℕ)) *
              ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ))))
        = (γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) *
            (-(eTwist t * (γ⁻¹) ^ (t : ℕ) *
              ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ))) /
            (-((γ⁻¹) ^ (t : ℕ)) *
              ∏ j ∈ S_supp.erase t, (1 - (γ⁻¹) ^ (j : ℕ) * γ ^ (t : ℕ)))) := by ring
      _ = (γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) * eTwist t := by rw [hdiv]
      _ = e t := by
          dsimp only [eTwist]
          calc (γ⁻¹) ^ (t : ℕ) * γ ^ (k * (t : ℕ)) *
                (e t * γ ^ (t : ℕ) * (γ⁻¹) ^ (k * (t : ℕ)))
              = e t * ((γ⁻¹) ^ (t : ℕ) * γ ^ (t : ℕ)) *
                  (γ ^ (k * (t : ℕ)) * (γ⁻¹) ^ (k * (t : ℕ))) := by ring
            _ = e t := by
                rw [← mul_pow, inv_mul_cancel₀ hγ0, one_pow, mul_one, ← mul_pow,
                  mul_inv_cancel₀ hγ0, one_pow, mul_one]

/-- Syndrome decoder for **any** parity-check matrix `H` of `RS_q(γ; m; k)`, lifting `H`-syndromes
to DFT syndromes and applying `dftSyndromeDecode`. -/
def rsMatrixSyndromeDecode {F r : Type*} [Field F] [DecidableEq F]
    (γ : F) (m k : ℕ) (H : Matrix r (Fin m) F) (syn : r → F) : Fin m → F :=
  let x₀ : Fin m → F := Function.invFun (fun x : Fin m → F ↦ H *ᵥ x) syn
  dftSyndromeDecode γ m k (fun j ↦ (idftPoly γ m x₀).coeff (k + (j : ℕ)))

/-- Exactness of `rsMatrixSyndromeDecode`: for **any** parity-check matrix `H` of
`RS_q(γ; m; k)` (`γ` primitive `m`-th root, `(m : F) ≠ 0`, `k ≤ m`), `rsMatrixSyndromeDecode`
is an exact noiseless syndrome decoder up to `(m - k) / 2` errors. -/
theorem isSyndromeDecoder_rsMatrixSyndromeDecode {F r : Type*} [Field F] [DecidableEq F]
    {γ : F} {m k : ℕ} (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m)
    {H : Matrix r (Fin m) F}
    (hH : H.checkedBy = TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k) :
    IsSyndromeDecoder H ((m - k) / 2) (rsMatrixSyndromeDecode γ m k H) := by
  intro e he
  dsimp only [rsMatrixSyndromeDecode]
  set x₀ : Fin m → F := Function.invFun (fun x : Fin m → F ↦ H *ᵥ x) (H *ᵥ e)
  have hx₀ : H *ᵥ x₀ = H *ᵥ e := Function.invFun_eq (⟨e, rfl⟩ : ∃ x, H *ᵥ x = H *ᵥ e)
  have hdiff : x₀ - e ∈ TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k := by
    rw [← hH, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, hx₀, sub_self]
  have hzero := (mem_reedSolomonCode_iff_idftPoly_coeff_eq_zero hγ hm hk).mp hdiff
  have hsyn_eq : (fun j : Fin (m - k) ↦ (idftPoly γ m x₀).coeff (k + (j : ℕ))) =
      (fun j : Fin (m - k) ↦ (idftPoly γ m e).coeff (k + (j : ℕ))) := by
    ext j
    have hsub : x₀ = (x₀ - e) + e := by abel
    rw [hsub, idftPoly_add, Polynomial.coeff_add,
      hzero (k + j.1) (Nat.le_add_right _ _) (by omega), zero_add]
  rw [hsyn_eq]
  exact dftSyndromeDecode_correct hγ hm hk e (by omega)

/-- Exact nodal-weight evaluation for primitive `m`-th roots of unity:
`(grsNodalUnit hα t : F) = (m : F)⁻¹ * γ ^ t`. -/
theorem coe_grsNodalUnit_isPrimitiveRoot {F : Type*} [Field F] {γ : F} {m : ℕ}
    (hγ : IsPrimitiveRoot γ m) (t : Fin m) :
    (TauCeti.grsNodalUnit (injective_pow_fin_of_isPrimitiveRoot hγ) t : F) =
      (m : F)⁻¹ * γ ^ (t : ℕ) := by
  have hm_pos : 0 < m := Fin.pos t
  have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
  rw [TauCeti.coe_grsNodalUnit, Finset.prod_inv_distrib]
  have hprod : ∏ j ∈ Finset.univ.erase t, (γ ^ (t : ℕ) - γ ^ (j : ℕ)) =
      (m : F) * (γ⁻¹) ^ (t : ℕ) := by
    have hfac := prod_X_sub_pow_eq_X_pow_sub_one hm_pos hγ
    have hsplit : (Polynomial.X ^ m - (1 : F[X])) =
        (Polynomial.X - Polynomial.C (γ ^ (t : ℕ))) *
          ∏ j ∈ Finset.univ.erase t, (Polynomial.X - Polynomial.C (γ ^ (j : ℕ))) := by
      rw [← hfac, ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin m ↦ Polynomial.X - Polynomial.C (γ ^ (j : ℕ))) (Finset.mem_univ t)]
    have hderiv := congrArg (fun p : F[X] ↦ (Polynomial.derivative p).eval (γ ^ (t : ℕ))) hsplit
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_prod, sub_self, zero_mul,
      add_zero] at hderiv
    rw [← hderiv]
    have hpow : (γ ^ (t : ℕ)) ^ (m - 1) = (γ⁻¹) ^ (t : ℕ) := by
      have hmul : (γ ^ (t : ℕ)) ^ (m - 1) * γ ^ (t : ℕ) = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos, ← pow_mul, mul_comm, pow_mul, hγ.pow_eq_one,
          one_pow]
      calc (γ ^ (t : ℕ)) ^ (m - 1)
          = (γ ^ (t : ℕ)) ^ (m - 1) * (γ ^ (t : ℕ) * (γ⁻¹) ^ (t : ℕ)) := by
            rw [← mul_pow, mul_inv_cancel₀ hγ0, one_pow, mul_one]
        _ = ((γ ^ (t : ℕ)) ^ (m - 1) * γ ^ (t : ℕ)) * (γ⁻¹) ^ (t : ℕ) := by ring
        _ = (γ⁻¹) ^ (t : ℕ) := by rw [hmul, one_mul]
    rw [hpow]
  rw [hprod, mul_inv, inv_pow, inv_inv]

/-- Explicit characterization of `(RS_q(γ; m; k))⊥` via coordinate scaling:
`c ∈ (RS_q(γ; m; k))⊥` iff `(fun t ↦ (m : F) * (γ⁻¹)^t * c t) ∈ RS_q(γ; m; m - k)`. -/
theorem mem_euclideanDual_reedSolomonCode_iff_scale {F : Type*} [Field F] {γ : F} {m k : ℕ}
    (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m) {c : Fin m → F} :
    c ∈ (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k).euclideanDual ↔
      (fun t : Fin m ↦ (m : F) * (γ⁻¹) ^ (t : ℕ) * c t) ∈
        TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) (m - k) := by
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  rw [TauCeti.euclideanDual_reedSolomonCode hinj (by simpa using hk), TauCeti.mem_grsCode,
    TauCeti.mem_reedSolomonCode, Fintype.card_fin]
  constructor
  · rintro ⟨f, hf, hfev⟩
    refine ⟨f, hf, fun t ↦ ?_⟩
    have hm_pos : 0 < m := Fin.pos t
    have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
    have ht := hfev t
    rw [coe_grsNodalUnit_isPrimitiveRoot hγ t] at ht
    rw [← ht]
    calc f.eval (γ ^ (t : ℕ))
        = ((m : F) * (m : F)⁻¹) * ((γ⁻¹) ^ (t : ℕ) * γ ^ (t : ℕ)) * f.eval (γ ^ (t : ℕ)) := by
          rw [mul_inv_cancel₀ hm, ← mul_pow, inv_mul_cancel₀ hγ0, one_pow, mul_one, one_mul]
      _ = (m : F) * (γ⁻¹) ^ (t : ℕ) * ((m : F)⁻¹ * γ ^ (t : ℕ) * f.eval (γ ^ (t : ℕ))) := by ring
  · rintro ⟨f, hf, hfev⟩
    refine ⟨f, hf, fun t ↦ ?_⟩
    have hm_pos : 0 < m := Fin.pos t
    have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
    rw [coe_grsNodalUnit_isPrimitiveRoot hγ t, hfev t]
    calc (m : F)⁻¹ * γ ^ (t : ℕ) * ((m : F) * (γ⁻¹) ^ (t : ℕ) * c t)
        = ((m : F)⁻¹ * (m : F)) * (γ ^ (t : ℕ) * (γ⁻¹) ^ (t : ℕ)) * c t := by ring
      _ = c t := by
          rw [inv_mul_cancel₀ hm, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, mul_one, one_mul]

/-- Syndrome decoder for **any** parity-check matrix `H` of the Euclidean dual
`(RS_q(γ; m; k))⊥`, reducing via diagonal scaling to `dftSyndromeDecode` on
`RS_q(γ; m; m - k)`. -/
def rsDualMatrixSyndromeDecode {F r : Type*} [Field F] [DecidableEq F]
    (γ : F) (m k : ℕ) (H : Matrix r (Fin m) F) (syn : r → F) : Fin m → F :=
  let x₀ : Fin m → F := Function.invFun (fun x : Fin m → F ↦ H *ᵥ x) syn
  let y₀ : Fin m → F := fun t ↦ (m : F) * (γ⁻¹) ^ (t : ℕ) * x₀ t
  let yhat : Fin m → F :=
    dftSyndromeDecode γ m (m - k) (fun j ↦ (idftPoly γ m y₀).coeff ((m - k) + (j : ℕ)))
  fun t ↦ (m : F)⁻¹ * γ ^ (t : ℕ) * yhat t

/-- Exactness of `rsDualMatrixSyndromeDecode`: for **any** parity-check matrix `H` of
`(RS_q(γ; m; k))⊥` (`γ` primitive `m`-th root, `(m : F) ≠ 0`, `k ≤ m`),
`rsDualMatrixSyndromeDecode` is an exact noiseless syndrome decoder up to `k / 2` errors. -/
theorem isSyndromeDecoder_rsDualMatrixSyndromeDecode {F r : Type*} [Field F] [DecidableEq F]
    {γ : F} {m k : ℕ} (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m)
    {H : Matrix r (Fin m) F}
    (hH : H.checkedBy = (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k).euclideanDual) :
    IsSyndromeDecoder H (k / 2) (rsDualMatrixSyndromeDecode γ m k H) := by
  intro e he
  dsimp only [rsDualMatrixSyndromeDecode]
  set x₀ : Fin m → F := Function.invFun (fun x : Fin m → F ↦ H *ᵥ x) (H *ᵥ e)
  have hx₀ : H *ᵥ x₀ = H *ᵥ e := Function.invFun_eq (⟨e, rfl⟩ : ∃ x, H *ᵥ x = H *ᵥ e)
  have hdiff : x₀ - e ∈
      (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k).euclideanDual := by
    rw [← hH, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, hx₀, sub_self]
  have hdiff_s := (mem_euclideanDual_reedSolomonCode_iff_scale hγ hm hk).mp hdiff
  let scale : (Fin m → F) → (Fin m → F) := fun v t ↦ (m : F) * (γ⁻¹) ^ (t : ℕ) * v t
  have hdiff_eq : scale x₀ - scale e = scale (x₀ - e) := by
    ext t; simp [scale, mul_sub]
  have hdiff_s' : scale x₀ - scale e ∈
      TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) (m - k) := by
    rw [hdiff_eq]
    exact hdiff_s
  have hzero := (mem_reedSolomonCode_iff_idftPoly_coeff_eq_zero hγ hm (Nat.sub_le m k)).mp
    hdiff_s'
  have hsyn_eq : (fun j : Fin (m - (m - k)) ↦ (idftPoly γ m (scale x₀)).coeff ((m - k) + (j : ℕ))) =
      (fun j : Fin (m - (m - k)) ↦ (idftPoly γ m (scale e)).coeff ((m - k) + (j : ℕ))) := by
    ext j
    have hsub : scale x₀ = (scale x₀ - scale e) + scale e := by abel
    rw [hsub, idftPoly_add, Polynomial.coeff_add,
      hzero ((m - k) + j.1) (Nat.le_add_right _ _) (by omega), zero_add]
  have hwt_scale : hammingNorm (scale e) = hammingNorm e := by
    simp only [hammingNorm]
    congr 1; ext t
    have hm_pos : 0 < m := Fin.pos t
    have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
    simp [scale, hm, hγ0]
  have hdec := dftSyndromeDecode_correct hγ hm (Nat.sub_le m k) (scale e)
    (by rw [hwt_scale]; omega)
  change (fun t : Fin m ↦ (m : F)⁻¹ * γ ^ (t : ℕ) *
      dftSyndromeDecode γ m (m - k)
        (fun j ↦ (idftPoly γ m (scale x₀)).coeff ((m - k) + (j : ℕ))) t) = e
  rw [hsyn_eq, hdec]
  ext t
  have hm_pos : 0 < m := Fin.pos t
  have hγ0 : γ ≠ 0 := hγ.ne_zero (Nat.ne_of_gt hm_pos)
  dsimp only [scale]
  calc (m : F)⁻¹ * γ ^ (t : ℕ) * ((m : F) * (γ⁻¹) ^ (t : ℕ) * e t)
      = ((m : F)⁻¹ * (m : F)) * (γ ^ (t : ℕ) * (γ⁻¹) ^ (t : ℕ)) * e t := by ring
    _ = e t := by
        rw [inv_mul_cancel₀ hm, ← mul_pow, mul_inv_cancel₀ hγ0, one_pow, mul_one, one_mul]

end DFTBMDecoder

end Papers.arxiv_2510_07602

end
