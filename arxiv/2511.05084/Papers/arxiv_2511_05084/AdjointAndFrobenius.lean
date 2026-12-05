module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Gómez-Torrecillas, F. J. Lobillo,
   Gabriel Navarro, Paolo Santonastaso, "Adjoint and duality for rank-metric codes in a skew
   polynomial framework", arXiv:2511.05084 (v1), https://arxiv.org/abs/2511.05084. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05084.SkewQuotient
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import PaperLib.Algebra.Algebra.Frobenius
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Algebra.Frobenius.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Adjoint Anti-Isomorphism and Frobenius Duality for Skew Polynomial Quotients

This module formalizes the second half of Section 3 and Section 4 of
*Adjoint and duality for rank-metric codes in a skew polynomial framework* (`arXiv:2511.05084v1`):

1. **Central inverse of `x^i`, universal lifting, and anti-isomorphism `Θ`**:
   `exists_central_inv_X_pow`, `oreLift`, `psiToOpp`, `thetaRingEquivOpp`, `thetaCenterRingEquiv`,
   `thetaAlgEquivOpp`, and `thetaRingEquivOpp_symm_eq`.
2. **Adjoint element and matrix transposition**:
   `adjointElem`, `adjointElem_eq_mul_z`, `transposeAlgEquiv`, `transposeAlgEquiv_adjointElem`,
   and `exists_conj_transpose_eq`.
3. **Frobenius algebra structure and correspondence of bilinear forms**:
   `skewQuotFrobFunc`, `isFrobeniusFunctional_skewQuotFrobFunc`, `skewQuotFrobBilin`, and
   `exists_unit_frobBilin_eq`.

## Main declarations

* `Papers.«arxiv-2511.05084».exists_central_inv_X_pow`,
  `Papers.«arxiv-2511.05084».oreLift`, `Papers.«arxiv-2511.05084».psiToOpp`,
  `Papers.«arxiv-2511.05084».thetaRingEquivOpp`,
  `Papers.«arxiv-2511.05084».thetaAlgEquivOpp`,
  `Papers.«arxiv-2511.05084».adjointElem`,
  `Papers.«arxiv-2511.05084».transposeAlgEquiv`,
  `Papers.«arxiv-2511.05084».exists_conj_transpose_eq`.

## Source correspondence

Formalizes Section 3 (from Lemma 3.1 onwards) and Section 4 of
`newmain.tex` (`arXiv:2511.05084v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

section AdjointAndFrobenius

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem exists_central_inv_X_pow [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    ∃ z : SkewRing σ,
      (∀ p : SkewRing σ, z * p = p * z) ∧
      natDegree z < F_poly.natDegree * Module.finrank F L ∧
      ∀ i ∈ Finset.Icc 1 (Module.finrank F L * F_poly.natDegree),
        quotMk (centralSkewPoly σ F_poly)
          (z * (X : SkewRing σ) ^ (Module.finrank F L * F_poly.natDegree - i) *
            (X : SkewRing σ) ^ i) = 1 := by
  classical
  let f := centralSkewPoly σ F_poly
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hpos : 0 < n * s :=
    centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  let u := (isUnit_gen_skewQuotRing σ hF0).unit
  let g_ns : CenterSubalgebra σ F_poly :=
    ⟨gen f ^ (n * s), gen_pow_mul_finrank_mem_center hσ F_poly s⟩
  have hg_ne : g_ns ≠ 0 := fun h0 ↦ (u ^ (n * s)).ne_zero (congrArg Subtype.val h0)
  let w : CenterSubalgebra σ F_poly := g_ns⁻¹
  have hw_mul : (w : SkewQuotRing σ F_poly) * gen f ^ (n * s) = 1 :=
    congrArg Subtype.val (inv_mul_cancel₀ hg_ne)
  have hmem := (mem_centerSubalgebra_iff hσ hF_monic hF_irred w.1).mp w.2
  choose c hc using fun k ↦ (hmem (n * k)).1
  let z : SkewRing σ := ∑ k ∈ Finset.range s,
    C (algebraMap F L (c k)) * (X : SkewRing σ) ^ (n * k)
  refine ⟨z, fun p ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (comm_C_algebraMap_mul_X_pow hσ (c k) k p).symm
  · rw [mul_comm s n]
    refine skewRing_natDegree_sum_lt _ _ hpos fun k hk ↦ ?_
    rw [C_mul_X_pow_eq_monomial]
    exact (natDegree_monomial_le _ _).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) Module.finrank_pos)
  · have hz_mk : quotMk f z = w.1 := by
      rw [map_sum]
      have hsum : ∑ k ∈ Finset.range s,
          quotMk f (C (algebraMap F L (c k)) * (X : SkewRing σ) ^ (n * k)) =
          ∑ k ∈ Finset.range s, baseHom f (quotCoeff hσ hF_monic w.1 (n * k)) * gen f ^ (n * k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, quotMk_C, quotMk_X, hc k]
      rw [hsum]
      exact sum_range_mul_eq_sum_range hσ hF_monic hF_irred w.1 w.2
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).2,
      map_mul, map_pow, quotMk_X, hz_mk, hw_mul]

/-- Universal property of `SkewRing σ` for ring homomorphisms into a ring `S`. -/
def oreLift {S : Type*} [Ring S] (σ : L ≃ₐ[F] L) (Φ : L →+* S) (x' : S)
    (h : ∀ α : L, x' * Φ α = Φ (σ α) * x') : SkewRing σ →+* S :=
  TauCeti.OreExtension.lift Φ x' (fun α ↦ by
    have hz : ((0 : RightSigmaDerivation σ.symm.toRingEquiv).toLeftSigmaDerivation : L → L) α =
        0 := by
      rw [RightSigmaDerivation.toLeftSigmaDerivation_zero]; rfl
    change x' * Φ α = Φ (σ α) * x' +
      Φ (((0 : RightSigmaDerivation σ.symm.toRingEquiv).toLeftSigmaDerivation : L → L) α)
    rw [hz, map_zero, add_zero]
    exact h α)

theorem oreLift_C {S : Type*} [Ring S] (σ : L ≃ₐ[F] L) (Φ : L →+* S) (x' : S)
    (h : ∀ α : L, x' * Φ α = Φ (σ α) * x') (α : L) :
    oreLift σ Φ x' h (C α) = Φ α :=
  lift_C Φ x' _ α

@[simp]
theorem oreLift_X {S : Type*} [Ring S] (σ : L ≃ₐ[F] L) (Φ : L →+* S) (x' : S)
    (h : ∀ α : L, x' * Φ α = Φ (σ α) * x') :
    oreLift σ Φ x' h X = x' :=
  lift_X Φ x' _

theorem oreLift_unique {S : Type*} [Ring S] (σ : L ≃ₐ[F] L) (Φ : L →+* S) (x' : S)
    (h : ∀ α : L, x' * Φ α = Φ (σ α) * x') (Ψ : SkewRing σ →+* S)
    (hC : ∀ α : L, Ψ (C α) = Φ α) (hX : Ψ X = x') :
    Ψ = oreLift σ Φ x' h :=
  ringHom_ext (fun α ↦ (hC α).trans (oreLift_C σ Φ x' h α).symm)
    (hX.trans (oreLift_X σ Φ x' h).symm)

theorem oreLift_apply {S : Type*} [Ring S] (σ : L ≃ₐ[F] L) (Φ : L →+* S) (x' : S)
    (h : ∀ α : L, x' * Φ α = Φ (σ α) * x') (p : SkewRing σ) :
    oreLift σ Φ x' h p =
      ∑ i ∈ Finset.range (natDegree p + 1), Φ (coeff p i) * x' ^ i := by
  conv_lhs => rw [skewRing_eq_sum_C_mul_X_pow p, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, oreLift_C, oreLift_X]

/-- Canonical ring homomorphism from `L` into `(TwoSidedQuotient f)ᵐᵒᵖ`. -/
def opBaseHom {σ : L ≃ₐ[F] L} (f : SkewRing σ) : L →+* (TwoSidedQuotient f)ᵐᵒᵖ where
  toFun α := MulOpposite.op (baseHom f α)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [mul_comm x y, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add, MulOpposite.op_add]

/-- Surjective ring homomorphism from `SkewRing σ` onto
`(SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ` sending `∑ a_i x^i` to `∑ σ^{-i}(a_i) x^{-i}`. -/
def psiToOpp [Finite L] {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0) :
    SkewRing σ →+* (SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ :=
  oreLift σ
    (opBaseHom (centralSkewPoly σ (reciprocalPoly F_poly)))
    (MulOpposite.op (↑(isUnit_gen_skewQuotRing σ
      (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit⁻¹ :
        SkewQuotRing σ (reciprocalPoly F_poly)))
    (fun α ↦ by
      apply MulOpposite.unop_injective
      let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
      let hu := isUnit_gen_skewQuotRing σ (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
      let u := hu.unit
      let inv_u : SkewQuotRing σ (reciprocalPoly F_poly) := ↑u⁻¹
      change baseHom f_hat α * inv_u = inv_u * baseHom f_hat (σ α)
      have hu_eq : (u : SkewQuotRing σ (reciprocalPoly F_poly)) = gen f_hat := hu.unit_spec
      have hcomm : (u : SkewQuotRing σ (reciprocalPoly F_poly)) * baseHom f_hat α =
          baseHom f_hat (σ α) * (u : SkewQuotRing σ (reciprocalPoly F_poly)) := by
        rw [hu_eq, ← quotMk_X]
        simp only [← quotMk_C, ← map_mul, skewRing_X_mul_C]
      calc baseHom f_hat α * inv_u
          = inv_u * ((u : SkewQuotRing σ (reciprocalPoly F_poly)) * baseHom f_hat α) * inv_u := by
            simp only [inv_u, ← mul_assoc, u.inv_mul, one_mul]
        _ = inv_u * (baseHom f_hat (σ α) * (u : SkewQuotRing σ (reciprocalPoly F_poly))) *
              inv_u := by rw [hcomm]
        _ = inv_u * baseHom f_hat (σ α) := by
            simp only [inv_u, mul_assoc, u.mul_inv, mul_one])

theorem psiToOpp_C [Finite L] {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0) (α : L) :
    psiToOpp hF_monic hF0 (C α) =
      MulOpposite.op (baseHom (centralSkewPoly σ (reciprocalPoly F_poly)) α) :=
  oreLift_C ..

@[simp]
theorem psiToOpp_X [Finite L] {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0) :
    psiToOpp hF_monic hF0 X =
      MulOpposite.op (↑(isUnit_gen_skewQuotRing σ
        (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit⁻¹ :
          SkewQuotRing σ (reciprocalPoly F_poly)) :=
  oreLift_X ..

theorem inv_gen_pow_mul_baseHom {σ : L ≃ₐ[F] L} {f : SkewRing σ}
    (u : (TwoSidedQuotient f)ˣ) (hu : (u : TwoSidedQuotient f) = gen f) (i : ℕ) (a : L) :
    (↑u⁻¹ : TwoSidedQuotient f) ^ i * baseHom f a =
      baseHom f ((σ.symm ^ i) a) * (↑u⁻¹ : TwoSidedQuotient f) ^ i := by
  have hcomm : gen f ^ i * baseHom f ((σ.symm ^ i) a) = baseHom f a * gen f ^ i := by
    rw [← quotMk_X]
    simp only [← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C]
    have hpow : (σ ^ i) ((σ.symm ^ i) a) = a := by
      change (σ ^ i * σ⁻¹ ^ i) a = a
      rw [inv_pow, mul_inv_cancel, AlgEquiv.one_apply]
    rw [hpow]
  have h1 : (u ^ i : (TwoSidedQuotient f)ˣ) = gen f ^ i := by rw [Units.val_pow_eq_pow_val, hu]
  have h2 : (↑u⁻¹ : TwoSidedQuotient f) ^ i = ↑((u ^ i)⁻¹) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
  calc (↑u⁻¹ : TwoSidedQuotient f) ^ i * baseHom f a
      = ↑((u ^ i)⁻¹) * (baseHom f a * ↑(u ^ i)) * ↑((u ^ i)⁻¹) := by
        simp only [h2, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = ↑((u ^ i)⁻¹) * (↑(u ^ i) * baseHom f ((σ.symm ^ i) a)) * ↑((u ^ i)⁻¹) := by
        rw [h1, hcomm]
    _ = baseHom f ((σ.symm ^ i) a) * (↑u⁻¹ : TwoSidedQuotient f) ^ i := by
        rw [← mul_assoc (↑((u ^ i)⁻¹) : TwoSidedQuotient f), ← Units.val_mul, inv_mul_cancel,
          Units.val_one, one_mul, h2]


private theorem sum_op_eq {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    ∑ i ∈ s, MulOpposite.op (f i) = MulOpposite.op (∑ i ∈ s, f i) :=
  (map_sum (MulOpposite.opAddEquiv : M ≃+ Mᵐᵒᵖ) f s).symm

theorem unop_psiToOpp_apply [Finite L] {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0)
    (p : SkewRing σ) :
    (psiToOpp hF_monic hF0 p).unop =
      ∑ i ∈ Finset.range (natDegree p + 1),
        baseHom (centralSkewPoly σ (reciprocalPoly F_poly)) ((σ.symm ^ i) (coeff p i)) *
          (↑(isUnit_gen_skewQuotRing σ
            (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit⁻¹ :
              SkewQuotRing σ (reciprocalPoly F_poly)) ^ i := by
  rw [psiToOpp, oreLift_apply]
  change (∑ i ∈ Finset.range (natDegree p + 1),
    MulOpposite.op (baseHom _ (coeff p i)) * (MulOpposite.op _) ^ i).unop = _
  simp only [← MulOpposite.op_pow, ← MulOpposite.op_mul]
  rw [sum_op_eq, MulOpposite.unop_op]
  exact Finset.sum_congr rfl fun i _ ↦
    inv_gen_pow_mul_baseHom _ (isUnit_gen_skewQuotRing σ
      (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit_spec i (coeff p i)

theorem psiToOpp_surjective [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF0 : F_poly.coeff 0 ≠ 0) :
    Function.Surjective (psiToOpp (σ := σ) hF_monic hF0) := by
  classical
  let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
  let hu_hat := isUnit_gen_skewQuotRing σ (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)
  let u_hat := hu_hat.unit
  have _ : Finite (SkewQuotRing σ (reciprocalPoly F_poly)) :=
    finite_skewQuotRing hσ (reciprocalPoly_monic hF0)
  have _ : Finite (SkewQuotRing σ (reciprocalPoly F_poly))ˣ :=
    Finite.of_injective Units.val Units.val_injective
  let _ := Fintype.ofFinite (SkewQuotRing σ (reciprocalPoly F_poly))ˣ
  let k := orderOf u_hat
  have hk0 : 0 < k := orderOf_pos u_hat
  have hgen_pow : MulOpposite.op (gen f_hat) = psiToOpp hF_monic hF0 (X ^ (k - 1)) := by
    rw [map_pow, psiToOpp_X, ← MulOpposite.op_pow, ← Units.val_pow_eq_pow_val]
    congr 1
    calc (gen f_hat : SkewQuotRing σ (reciprocalPoly F_poly))
        = ↑u_hat := hu_hat.unit_spec.symm
      _ = ↑((1 : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ) * u_hat) := by rw [one_mul]
      _ = ↑((u_hat⁻¹) ^ k * u_hat) := by rw [inv_pow, pow_orderOf_eq_one, inv_one]
      _ = ↑((u_hat⁻¹) ^ (k - 1) * (u_hat⁻¹ * u_hat)) := congrArg Units.val (by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk0])
      _ = ↑(u_hat⁻¹ ^ (k - 1)) := by rw [inv_mul_cancel, mul_one]
  intro y
  induction y using MulOpposite.rec' with
  | h b =>
    obtain ⟨q, rfl⟩ := quotMk_surjective f_hat b
    induction q using induction_on_mul with
    | C a =>
      refine ⟨C a, ?_⟩
      rw [psiToOpp_C, quotMk_C]
    | X =>
      refine ⟨X ^ (k - 1), ?_⟩
      rw [← hgen_pow, quotMk_X]
    | add p q ihp ihq =>
      obtain ⟨p', hp'⟩ := ihp; obtain ⟨q', hq'⟩ := ihq
      refine ⟨p' + q', ?_⟩
      rw [map_add, hp', hq', ← MulOpposite.op_add, ← map_add]
    | mul p q ihp ihq =>
      obtain ⟨p', hp'⟩ := ihp; obtain ⟨q', hq'⟩ := ihq
      refine ⟨q' * p', ?_⟩
      rw [map_mul, hp', hq', ← MulOpposite.op_mul, ← map_mul]

theorem psiToOpp_centralSkewPoly [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    psiToOpp hF_monic hF0 (centralSkewPoly σ F_poly) = 0 := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zero]
  let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hF_hat_monic := reciprocalPoly_monic hF0
  have hF_hat_irred := reciprocalPoly_irreducible hF_irred hF0
  have hF_hat0 := reciprocalPoly_coeff_zero_ne_zero hF_monic hF0
  obtain ⟨z_hat, _, _, hz_hat⟩ := exists_central_inv_X_pow hσ hF_hat_monic hF_hat_irred hF_hat0
  have hdeg_hat : (reciprocalPoly F_poly).natDegree = s := reciprocalPoly_natDegree hF0
  have hpos : 0 < n * s :=
    centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  have hz_ns : quotMk f_hat z_hat * gen f_hat ^ (n * s) = 1 := by
    have h1 := hz_hat (n * (reciprocalPoly F_poly).natDegree)
      (Finset.mem_Icc.mpr ⟨hdeg_hat ▸ hpos, le_rfl⟩)
    rw [hdeg_hat, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, quotMk_X] at h1
    exact h1
  let hu_hat := isUnit_gen_skewQuotRing σ hF_hat0
  let u_hat := hu_hat.unit
  have hpsi : (psiToOpp hF_monic hF0 (centralSkewPoly σ F_poly)).unop =
      ∑ i ∈ Finset.range (s + 1),
        (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ (n * i) *
          baseHom f_hat (algebraMap F L (F_poly.coeff i)) := by
    have h0 := congrArg (fun x ↦ (psiToOpp hF_monic hF0 x).unop) (centralSkewPoly_def σ F_poly)
    rw [h0, map_sum]
    simp only [map_mul, map_pow, psiToOpp_C, psiToOpp_X, ← MulOpposite.op_pow,
      ← MulOpposite.op_mul]
    rw [sum_op_eq, MulOpposite.unop_op]
  rw [hpsi]
  calc ∑ i ∈ Finset.range (s + 1),
        (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ (n * i) *
          baseHom f_hat (algebraMap F L (F_poly.coeff i))
      = quotMk f_hat z_hat * gen f_hat ^ (n * s) *
          ∑ i ∈ Finset.range (s + 1),
            (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ (n * i) *
              baseHom f_hat (algebraMap F L (F_poly.coeff i)) := by rw [hz_ns, one_mul]
    _ = quotMk f_hat z_hat * ∑ i ∈ Finset.range (s + 1),
          baseHom f_hat (algebraMap F L (F_poly.coeff i)) * gen f_hat ^ (n * (s - i)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hns_eq : n * s = n * (s - i) + n * i := by rw [← Nat.mul_add, Nat.sub_add_cancel his]
          have hcomm : gen f_hat ^ (n * (s - i)) *
              baseHom f_hat (algebraMap F L (F_poly.coeff i)) =
              baseHom f_hat (algebraMap F L (F_poly.coeff i)) * gen f_hat ^ (n * (s - i)) :=
            (Subalgebra.mem_center_iff.mp
              (gen_pow_mul_finrank_mem_center hσ (reciprocalPoly F_poly) (s - i)) _).symm
          have hu_pow : (u_hat ^ (n * i) : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ) =
              gen f_hat ^ (n * i) := by rw [Units.val_pow_eq_pow_val, hu_hat.unit_spec]
          have hinv_pow : (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ (n * i) =
              ↑((u_hat ^ (n * i))⁻¹) := by rw [← Units.val_pow_eq_pow_val, inv_pow]
          calc gen f_hat ^ (n * s) * ((↑u_hat⁻¹ : _) ^ (n * i) *
                baseHom f_hat (algebraMap F L (F_poly.coeff i)))
              = gen f_hat ^ (n * (s - i)) *
                  (↑(u_hat ^ (n * i)) * ↑((u_hat ^ (n * i))⁻¹)) *
                  baseHom f_hat (algebraMap F L (F_poly.coeff i)) := by
                  rw [hns_eq, pow_add, hu_pow, hinv_pow, mul_assoc, mul_assoc, mul_assoc]
            _ = baseHom f_hat (algebraMap F L (F_poly.coeff i)) * gen f_hat ^ (n * (s - i)) := by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, hcomm]
    _ = quotMk f_hat z_hat * baseHom f_hat (algebraMap F L (F_poly.coeff 0)) *
          quotMk f_hat f_hat := by
          rw [mul_assoc]
          congr 1
          rw [← Finset.sum_range_reflect (fun i ↦
            baseHom f_hat (algebraMap F L (F_poly.coeff i)) * gen f_hat ^ (n * (s - i))) (s + 1)]
          change _ = baseHom f_hat (algebraMap F L (F_poly.coeff 0)) *
            quotMk f_hat (centralSkewPoly σ (reciprocalPoly F_poly))
          rw [centralSkewPoly_def, hdeg_hat, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.sub_sub_self hjs,
            map_mul, map_pow, quotMk_C, quotMk_X, ← mul_assoc]
          congr 1
          rw [← map_mul, ← map_mul, coeff_reciprocalPoly F_poly hjs, mul_inv_cancel_left₀ hF0]
    _ = 0 := by rw [quotMk_self, mul_zero]

/-- Ring anti-isomorphism `Θ : R_F ≃+* (R_{\hat{F}})^{op}`. -/
def thetaRingEquivOpp [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) :
    SkewQuotRing σ F_poly ≃+* (SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ := by
  have _ : IsSimpleRing (SkewQuotRing σ F_poly) :=
    isSimpleRing_skewQuotRing hσ hF_monic hF_irred hF0
  have hnt := nontrivial_skewQuotRing hσ (reciprocalPoly_monic hF0)
    (reciprocalPoly_irreducible hF_irred hF0)
  have _ : Nontrivial (SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ :=
    ⟨⟨MulOpposite.op hnt.exists_pair_ne.choose,
      MulOpposite.op hnt.exists_pair_ne.choose_spec.choose,
      fun h ↦ hnt.exists_pair_ne.choose_spec.choose_spec (MulOpposite.op_injective h)⟩⟩
  let φ : SkewQuotRing σ F_poly →+* (SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ :=
    quotLift (centralSkewPoly σ F_poly) (psiToOpp hF_monic hF0)
      (psiToOpp_centralSkewPoly hσ hF_monic hF_irred hF0)
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨p, rfl⟩ := psiToOpp_surjective hσ hF_monic hF0 y
    exact ⟨quotMk _ p, quotLift_quotMk _ _ _ p⟩
  exact RingEquiv.ofBijective φ ⟨RingHom.injective φ, hsurj⟩

theorem thetaRingEquivOpp_quotMk [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) (p : SkewRing σ) :
    thetaRingEquivOpp hσ hF_monic hF_irred hF0 (quotMk (centralSkewPoly σ F_poly) p) =
      psiToOpp hF_monic hF0 p :=
  quotLift_quotMk _ _ (psiToOpp_centralSkewPoly hσ hF_monic hF_irred hF0) p

theorem thetaRingEquivOpp_baseHom [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) (α : L) :
    thetaRingEquivOpp hσ hF_monic hF_irred hF0 (baseHom (centralSkewPoly σ F_poly) α) =
      MulOpposite.op (baseHom (centralSkewPoly σ (reciprocalPoly F_poly)) α) := by
  rw [← quotMk_C, thetaRingEquivOpp_quotMk, psiToOpp_C]

@[simp]
theorem thetaRingEquivOpp_gen [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    thetaRingEquivOpp hσ hF_monic hF_irred hF0 (gen (centralSkewPoly σ F_poly)) =
      MulOpposite.op (↑(isUnit_gen_skewQuotRing σ
        (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit⁻¹ :
          SkewQuotRing σ (reciprocalPoly F_poly)) := by
  rw [← quotMk_X, thetaRingEquivOpp_quotMk, psiToOpp_X]

theorem unop_thetaRingEquivOpp_eq [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) (a : SkewQuotRing σ F_poly) :
    (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop =
      ∑ i ∈ Finset.range (Module.finrank F L * F_poly.natDegree),
        baseHom (centralSkewPoly σ (reciprocalPoly F_poly))
          ((σ.symm ^ i) (quotCoeff hσ hF_monic a i)) *
          (↑(isUnit_gen_skewQuotRing σ
            (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit⁻¹ :
              SkewQuotRing σ (reciprocalPoly F_poly)) ^ i := by
  conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred a]
  simp only [map_sum, map_mul, map_pow, thetaRingEquivOpp_baseHom, thetaRingEquivOpp_gen,
    ← MulOpposite.op_pow, ← MulOpposite.op_mul]
  rw [sum_op_eq, MulOpposite.unop_op]
  exact Finset.sum_congr rfl fun i _ ↦
    inv_gen_pow_mul_baseHom _ (isUnit_gen_skewQuotRing σ
      (reciprocalPoly_coeff_zero_ne_zero hF_monic hF0)).unit_spec i (quotCoeff hσ hF_monic a i)

/-- Canonical ring isomorphism between the centers `CenterSubalgebra σ F_poly` and
`CenterSubalgebra σ (reciprocalPoly F_poly)` induced by `thetaRingEquivOpp`. -/
def thetaCenterRingEquiv [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    CenterSubalgebra σ F_poly ≃+* CenterSubalgebra σ (reciprocalPoly F_poly) where
  toFun e := ⟨(thetaRingEquivOpp hσ hF_monic hF_irred hF0 e.1).unop, by
    rw [Subalgebra.mem_center_iff]
    intro y
    obtain ⟨x, hx⟩ := (thetaRingEquivOpp hσ hF_monic hF_irred hF0).surjective (MulOpposite.op y)
    have hy : y = (thetaRingEquivOpp hσ hF_monic hF_irred hF0 x).unop := by
      rw [hx, MulOpposite.unop_op]
    rw [hy, ← MulOpposite.unop_mul, ← MulOpposite.unop_mul, ← map_mul, ← map_mul,
      Subalgebra.mem_center_iff.mp e.2 x]⟩
  invFun e := ⟨(thetaRingEquivOpp hσ hF_monic hF_irred hF0).symm (MulOpposite.op e.1), by
    rw [Subalgebra.mem_center_iff]
    intro y
    apply (thetaRingEquivOpp hσ hF_monic hF_irred hF0).injective
    apply MulOpposite.unop_injective
    simp only [map_mul, MulOpposite.unop_mul, RingEquiv.apply_symm_apply, MulOpposite.unop_op]
    exact (Subalgebra.mem_center_iff.mp e.2 _).symm⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e := Subtype.ext (by simp)
  map_mul' e₁ e₂ := Subtype.ext (by
    change (thetaRingEquivOpp hσ hF_monic hF_irred hF0 (e₁.1 * e₂.1)).unop = _
    rw [(Subalgebra.mem_center_iff.mp e₁.2 e₂.1).symm, map_mul, MulOpposite.unop_mul]
    rfl)
  map_add' e₁ e₂ := Subtype.ext (by simp)

/-- The `CenterSubalgebra σ F_poly`-algebra structure on `SkewQuotRing σ (reciprocalPoly F_poly)`
induced via `thetaCenterRingEquiv`. -/
@[instance_reducible]
noncomputable def adjointAlgebra [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    Algebra (CenterSubalgebra σ F_poly) (SkewQuotRing σ (reciprocalPoly F_poly)) where
  smul e b := (thetaCenterRingEquiv hσ hF_monic hF_irred hF0 e).1 * b
  algebraMap :=
    (Subalgebra.val (CenterSubalgebra σ (reciprocalPoly F_poly))).toRingHom.comp
      (thetaCenterRingEquiv hσ hF_monic hF_irred hF0).toRingHom
  commutes' e b :=
    (Subalgebra.mem_center_iff.mp (thetaCenterRingEquiv hσ hF_monic hF_irred hF0 e).2 b).symm
  smul_def' _ _ := rfl

/-- `CenterSubalgebra σ F_poly`-algebra anti-isomorphism
`R_F ≃ₐ[E_F] (R_{\hat{F}})^{op}`. -/
def thetaAlgEquivOpp [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
      (SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  { __ := thetaRingEquivOpp hσ hF_monic hF_irred hF0
    commutes' := fun e ↦ MulOpposite.unop_injective (by
      change (thetaRingEquivOpp hσ hF_monic hF_irred hF0 e.1).unop =
        (MulOpposite.op ((thetaCenterRingEquiv hσ hF_monic hF_irred hF0 e).1)).unop
      rfl) }

/-- Ring equivalence induced by equality of defining polynomials `F₁ = F₂`. -/
def quotCastOfPolyEq {σ : L ≃ₐ[F] L} {F₁ F₂ : Polynomial F} (h : F₁ = F₂) :
    SkewQuotRing σ F₁ ≃+* SkewQuotRing σ F₂ := by
  subst h; exact RingEquiv.refl _

theorem quotCastOfPolyEq_quotMk {σ : L ≃ₐ[F] L} {F₁ F₂ : Polynomial F} (h : F₁ = F₂)
    (p : SkewRing σ) :
    quotCastOfPolyEq h (quotMk (centralSkewPoly σ F₁) p) = quotMk (centralSkewPoly σ F₂) p := by
  subst h; rfl

theorem thetaRingEquivOpp_symm_eq [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (b : SkewQuotRing σ (reciprocalPoly F_poly)) :
    (thetaRingEquivOpp hσ hF_monic hF_irred hF0).symm (MulOpposite.op b) =
      ∑ i ∈ Finset.range (Module.finrank F L * F_poly.natDegree),
        baseHom (centralSkewPoly σ F_poly)
          ((σ.symm ^ i) (quotCoeff hσ (reciprocalPoly_monic hF0) b i)) *
          (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly) ^ i := by
  have hF_hat_monic := reciprocalPoly_monic hF0
  have hF_hat_irred := reciprocalPoly_irreducible hF_irred hF0
  have hF_hat0 := reciprocalPoly_coeff_zero_ne_zero hF_monic hF0
  have hrec : reciprocalPoly (reciprocalPoly F_poly) = F_poly :=
    reciprocalPoly_reciprocalPoly hF_monic hF0
  let cast : SkewQuotRing σ (reciprocalPoly (reciprocalPoly F_poly)) ≃+* SkewQuotRing σ F_poly :=
    quotCastOfPolyEq hrec
  let θ_hat := thetaRingEquivOpp hσ hF_hat_monic hF_hat_irred hF_hat0
  let θ_bar : SkewQuotRing σ (reciprocalPoly F_poly) →+* (SkewQuotRing σ F_poly)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (cast (θ_hat x).unop)
      map_one' := by simp [θ_hat]
      map_mul' := fun x y ↦ by simp [θ_hat, MulOpposite.op_mul]
      map_zero' := by simp [θ_hat]
      map_add' := fun x y ↦ by simp [θ_hat] }
  let u_F := (isUnit_gen_skewQuotRing σ hF0).unit
  let u_hat := (isUnit_gen_skewQuotRing σ hF_hat0).unit
  have hu_cast : cast (↑(isUnit_gen_skewQuotRing σ
      (reciprocalPoly_coeff_zero_ne_zero hF_hat_monic hF_hat0)).unit⁻¹ :
        SkewQuotRing σ (reciprocalPoly (reciprocalPoly F_poly))) =
      (↑u_F⁻¹ : SkewQuotRing σ F_poly) := by
    apply u_F.isUnit.mul_left_cancel
    rw [show (u_F : SkewQuotRing σ F_poly) * (↑u_F⁻¹ : SkewQuotRing σ F_poly) = 1 from u_F.mul_inv]
    have hu_F_eq : (u_F : SkewQuotRing σ F_poly) =
        cast (gen (centralSkewPoly σ (reciprocalPoly (reciprocalPoly F_poly)))) := by
      change quotMk (centralSkewPoly σ F_poly) X =
        cast (quotMk (centralSkewPoly σ (reciprocalPoly (reciprocalPoly F_poly))) X)
      exact (quotCastOfPolyEq_quotMk hrec X).symm
    rw [hu_F_eq, ← map_mul]
    have h2 : gen (centralSkewPoly σ (reciprocalPoly (reciprocalPoly F_poly))) *
        (↑(isUnit_gen_skewQuotRing σ
          (reciprocalPoly_coeff_zero_ne_zero hF_hat_monic hF_hat0)).unit⁻¹ :
          SkewQuotRing σ (reciprocalPoly (reciprocalPoly F_poly))) = 1 :=
      (isUnit_gen_skewQuotRing σ
        (reciprocalPoly_coeff_zero_ne_zero hF_hat_monic hF_hat0)).unit.mul_inv
    rw [h2, map_one]
  have hcomp : ∀ a : SkewQuotRing σ F_poly,
      (θ_bar (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop).unop = a := by
    let φ : SkewQuotRing σ F_poly →+* SkewQuotRing σ F_poly :=
      { toFun := fun a ↦ (θ_bar (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop).unop
        map_one' := by simp [θ_bar, θ_hat]
        map_mul' := fun x y ↦ by simp [θ_bar, θ_hat]
        map_zero' := by simp [θ_bar, θ_hat]
        map_add' := fun x y ↦ by simp [θ_bar, θ_hat] }
    change ∀ a, φ a = RingHom.id _ a
    intro a
    congr 1
    apply quotRingHom_ext
    apply ringHom_ext
    · intro α
      change cast (θ_hat (thetaRingEquivOpp hσ hF_monic hF_irred hF0
        (quotMk (centralSkewPoly σ F_poly) (C α))).unop).unop =
        quotMk (centralSkewPoly σ F_poly) (C α)
      rw [quotMk_C, thetaRingEquivOpp_baseHom, MulOpposite.unop_op, thetaRingEquivOpp_baseHom,
        MulOpposite.unop_op, ← quotMk_C, quotCastOfPolyEq_quotMk, quotMk_C]
    · simp only [RingHom.comp_apply, quotMk_X, RingHom.id_apply]
      have hmul1 : (thetaRingEquivOpp hσ hF_monic hF_irred hF0
          (gen (centralSkewPoly σ F_poly))).unop *
          gen (centralSkewPoly σ (reciprocalPoly F_poly)) = 1 := by
        rw [thetaRingEquivOpp_gen, MulOpposite.unop_op]
        exact u_hat.inv_mul
      have hgen_hat : (θ_bar (gen (centralSkewPoly σ (reciprocalPoly F_poly)))).unop =
          (↑u_F⁻¹ : SkewQuotRing σ F_poly) := by
        change cast (θ_hat (gen (centralSkewPoly σ (reciprocalPoly F_poly)))).unop = _
        rw [thetaRingEquivOpp_gen, MulOpposite.unop_op]
        exact hu_cast
      have hmul2 := congrArg (fun x ↦ (θ_bar x).unop) hmul1
      simp only [map_mul, MulOpposite.unop_mul, map_one, MulOpposite.unop_one, hgen_hat] at hmul2
      change (θ_bar (thetaRingEquivOpp hσ hF_monic hF_irred hF0
        (gen (centralSkewPoly σ F_poly))).unop).unop = gen (centralSkewPoly σ F_poly)
      calc (θ_bar (thetaRingEquivOpp hσ hF_monic hF_irred hF0
            (gen (centralSkewPoly σ F_poly))).unop).unop
          = (u_F : SkewQuotRing σ F_poly) * (↑u_F⁻¹ : SkewQuotRing σ F_poly) *
              (θ_bar (thetaRingEquivOpp hσ hF_monic hF_irred hF0
                (gen (centralSkewPoly σ F_poly))).unop).unop := by
              rw [u_F.mul_inv, one_mul]
        _ = gen (centralSkewPoly σ F_poly) := by rw [mul_assoc, hmul2, mul_one]; rfl
  have hsymm : (thetaRingEquivOpp hσ hF_monic hF_irred hF0).symm (MulOpposite.op b) =
      (θ_bar b).unop := by
    apply (thetaRingEquivOpp hσ hF_monic hF_irred hF0).injective
    apply MulOpposite.unop_injective
    rw [RingEquiv.apply_symm_apply, MulOpposite.unop_op]
    obtain ⟨a, ha⟩ := (thetaRingEquivOpp hσ hF_monic hF_irred hF0).surjective (MulOpposite.op b)
    have hb : b = (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop := by
      rw [ha, MulOpposite.unop_op]
    rw [hb, hcomp a]
  rw [hsymm]
  change cast (θ_hat b).unop = _
  rw [unop_thetaRingEquivOpp_eq hσ hF_hat_monic hF_hat_irred hF_hat0 b, map_sum,
    reciprocalPoly_natDegree hF0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, hu_cast]
  congr 1
  rw [← quotMk_C, quotCastOfPolyEq_quotMk, quotMk_C]

/-! ### 4. Adjoint element and matrix transposition -/

/-- The adjoint element `Θ(a) ∈ R_{\hat{F}}` of `a ∈ R_F`. -/
def adjointElem [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (a : SkewQuotRing σ F_poly) :
    SkewQuotRing σ (reciprocalPoly F_poly) :=
  (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop

theorem adjointElem_def [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (a : SkewQuotRing σ F_poly) :
    adjointElem hσ hF_monic hF_irred hF0 a =
      (thetaRingEquivOpp hσ hF_monic hF_irred hF0 a).unop :=
  rfl

@[simp]
theorem adjointElem_zero [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) :
    adjointElem hσ hF_monic hF_irred hF0 0 = 0 := by
  simp [adjointElem_def]

@[simp]
theorem adjointElem_one [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) :
    adjointElem hσ hF_monic hF_irred hF0 1 = 1 := by
  simp [adjointElem_def]

@[simp]
theorem adjointElem_add [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (a b : SkewQuotRing σ F_poly) :
    adjointElem hσ hF_monic hF_irred hF0 (a + b) =
      adjointElem hσ hF_monic hF_irred hF0 a + adjointElem hσ hF_monic hF_irred hF0 b := by
  simp [adjointElem_def]

@[simp]
theorem adjointElem_mul [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) (a b : SkewQuotRing σ F_poly) :
    adjointElem hσ hF_monic hF_irred hF0 (a * b) =
      adjointElem hσ hF_monic hF_irred hF0 b * adjointElem hσ hF_monic hF_irred hF0 a := by
  simp [adjointElem_def]

theorem adjointElem_bijective [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) :
    Function.Bijective (adjointElem hσ hF_monic hF_irred hF0) :=
  MulOpposite.unop_bijective.comp (thetaRingEquivOpp hσ hF_monic hF_irred hF0).bijective

theorem adjointElem_eq_mul_z [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0) {z : SkewRing σ} (hz_comm : ∀ p : SkewRing σ, z * p = p * z)
    (hz_inv : ∀ i ∈ Finset.Icc 1 (Module.finrank F L * (reciprocalPoly F_poly).natDegree),
      quotMk (centralSkewPoly σ (reciprocalPoly F_poly))
        (z * (X : SkewRing σ) ^ (Module.finrank F L * (reciprocalPoly F_poly).natDegree - i) *
          (X : SkewRing σ) ^ i) = 1)
    (a : SkewQuotRing σ F_poly) :
    adjointElem hσ hF_monic hF_irred hF0 a =
      quotMk (centralSkewPoly σ (reciprocalPoly F_poly))
        (z * ∑ i ∈ Finset.range (Module.finrank F L * F_poly.natDegree),
          C ((σ ^ (Module.finrank F L * F_poly.natDegree - i))
            (quotCoeff hσ hF_monic a i)) *
            (X : SkewRing σ) ^ (Module.finrank F L * F_poly.natDegree - i)) := by
  let f_hat := centralSkewPoly σ (reciprocalPoly F_poly)
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hF_hat_monic := reciprocalPoly_monic hF0
  have hF_hat_irred := reciprocalPoly_irreducible hF_irred hF0
  have hF_hat0 := reciprocalPoly_coeff_zero_ne_zero hF_monic hF0
  have hdeg_hat : (reciprocalPoly F_poly).natDegree = s := reciprocalPoly_natDegree hF0
  have hpos : 0 < n * s :=
    centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  let u_hat := (isUnit_gen_skewQuotRing σ hF_hat0).unit
  rw [adjointElem_def, unop_thetaRingEquivOpp_eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hins : i < n * s := Finset.mem_range.mp hi
  have hsigma : (σ ^ (n * s - i)) (quotCoeff hσ hF_monic a i) =
      (σ.symm ^ i) (quotCoeff hσ hF_monic a i) := by
    have his : i ≤ n * s := le_of_lt hins
    have h1 : σ ^ (n * s) = 1 := by rw [pow_mul, galGen_pow_finrank hσ, one_pow]
    calc (σ ^ (n * s - i)) (quotCoeff hσ hF_monic a i)
        = (σ ^ (n * s - i)) ((σ ^ i) ((σ.symm ^ i) (quotCoeff hσ hF_monic a i))) := by
          congr 1
          change quotCoeff hσ hF_monic a i = (σ ^ i * σ⁻¹ ^ i) (quotCoeff hσ hF_monic a i)
          rw [inv_pow, mul_inv_cancel, AlgEquiv.one_apply]
      _ = (σ.symm ^ i) (quotCoeff hσ hF_monic a i) := by
          rw [← AlgEquiv.mul_apply, ← pow_add, Nat.sub_add_cancel his, h1, AlgEquiv.one_apply]
  have hu_pow_eq : (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ i =
      quotMk f_hat (z * (X : SkewRing σ) ^ (n * s - i)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hns := hz_inv (n * (reciprocalPoly F_poly).natDegree)
        (Finset.mem_Icc.mpr ⟨hdeg_hat ▸ hpos, le_rfl⟩)
      rw [hdeg_hat, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, quotMk_X] at hns
      simp only [pow_zero]
      calc (1 : SkewQuotRing σ (reciprocalPoly F_poly))
          = quotMk f_hat z * gen f_hat ^ (n * s) := hns.symm
        _ = quotMk f_hat (z * (X : SkewRing σ) ^ (n * s - 0)) := by
            rw [Nat.sub_zero, map_mul, map_pow, quotMk_X]
    · have hi1 := hz_inv i (Finset.mem_Icc.mpr ⟨hi0, hdeg_hat ▸ le_of_lt hins⟩)
      rw [hdeg_hat, map_mul, map_pow, quotMk_X] at hi1
      have hu_i : (u_hat ^ i : (SkewQuotRing σ (reciprocalPoly F_poly))ˣ) = gen f_hat ^ i := by
        rw [Units.val_pow_eq_pow_val]; rfl
      have hinv_i : (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ i = ↑((u_hat ^ i)⁻¹) := by
        rw [← Units.val_pow_eq_pow_val, inv_pow]
      calc (↑u_hat⁻¹ : SkewQuotRing σ (reciprocalPoly F_poly)) ^ i
          = 1 * ↑((u_hat ^ i)⁻¹) := by rw [hinv_i, one_mul]
        _ = quotMk f_hat (z * (X : SkewRing σ) ^ (n * s - i)) *
              (↑(u_hat ^ i) * ↑((u_hat ^ i)⁻¹)) := by rw [← hi1, hu_i, mul_assoc]
        _ = quotMk f_hat (z * (X : SkewRing σ) ^ (n * s - i)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [hsigma, hu_pow_eq, ← quotMk_C, ← map_mul, ← mul_assoc, ← hz_comm, mul_assoc]

/-- Canonical `CenterSubalgebra σ F_poly`-algebra isomorphism
`SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin n) (Fin n) E_F`
intertwining `adjointElem` with matrix transposition. -/
def transposeAlgEquiv [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  let eOp : SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      ((SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ)ᵐᵒᵖ :=
    AlgEquiv.opOp (CenterSubalgebra σ F_poly) (SkewQuotRing σ (reciprocalPoly F_poly))
  let eTheta : ((SkewQuotRing σ (reciprocalPoly F_poly))ᵐᵒᵖ)ᵐᵒᵖ ≃ₐ[CenterSubalgebra σ F_poly]
      (SkewQuotRing σ F_poly)ᵐᵒᵖ :=
    AlgEquiv.op (thetaAlgEquivOpp hσ hF_monic hF_irred hF0).symm
  let eM : (SkewQuotRing σ F_poly)ᵐᵒᵖ ≃ₐ[CenterSubalgebra σ F_poly]
      (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))ᵐᵒᵖ :=
    AlgEquiv.op M_RF
  let eTrans : (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly))ᵐᵒᵖ ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly) :=
    { toFun := fun M ↦ M.unopᵀ
      invFun := fun M ↦ MulOpposite.op Mᵀ
      left_inv := fun M ↦ by simp
      right_inv := fun M ↦ by simp
      map_mul' := fun M N ↦ by
        induction M using MulOpposite.rec' with
        | h M => induction N using MulOpposite.rec' with
          | h N => simp [Matrix.transpose_mul]
      map_add' := fun M N ↦ by
        induction M using MulOpposite.rec' with
        | h M => induction N using MulOpposite.rec' with
          | h N => simp
      commutes' := fun e ↦ by
        change (MulOpposite.op (algebraMap (CenterSubalgebra σ F_poly)
          (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
            (CenterSubalgebra σ F_poly)) e)).unopᵀ = _
        rw [MulOpposite.unop_op, Algebra.algebraMap_eq_smul_one]
        ext i j
        simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm] }
  eOp.trans (eTheta.trans (eM.trans eTrans))

theorem transposeAlgEquiv_adjointElem [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))
    (a : SkewQuotRing σ F_poly) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    let _ := adjointAlgebra hσ hF_monic hF_irred hF0
    (M_RF a)ᵀ = transposeAlgEquiv hσ hF_monic hF_irred hF0 M_RF
      (adjointElem hσ hF_monic hF_irred hF0 a) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have h1 : (thetaAlgEquivOpp hσ hF_monic hF_irred hF0).symm
      (MulOpposite.op (adjointElem hσ hF_monic hF_irred hF0 a)) = a := by
    have hsub : MulOpposite.op (adjointElem hσ hF_monic hF_irred hF0 a) =
        thetaRingEquivOpp hσ hF_monic hF_irred hF0 a :=
      MulOpposite.op_unop _
    change (thetaRingEquivOpp hσ hF_monic hF_irred hF0).symm
      (MulOpposite.op (adjointElem hσ hF_monic hF_irred hF0 a)) = a
    rw [hsub, RingEquiv.symm_apply_apply]
  change (M_RF a)ᵀ =
    (M_RF ((thetaAlgEquivOpp hσ hF_monic hF_irred hF0).symm
      (MulOpposite.op (adjointElem hσ hF_monic hF_irred hF0 a))))ᵀ
  rw [h1]

theorem exists_conj_transpose_eq [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly))
    (M_RFhat :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      let _ := adjointAlgebra hσ hF_monic hF_irred hF0
      SkewQuotRing σ (reciprocalPoly F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    ∃ N : (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))ˣ,
      ∀ a : SkewQuotRing σ F_poly,
        (↑N⁻¹ : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)) *
          M_RFhat (adjointElem hσ hF_monic hF_irred hF0 a) *
          (N : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
            (CenterSubalgebra σ F_poly)) =
          (M_RF a)ᵀ := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  let _ := adjointAlgebra hσ hF_monic hF_irred hF0
  have : NeZero (Module.finrank F L) := ⟨Nat.pos_iff_ne_zero.mp Module.finrank_pos⟩
  let φ : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly) ≃ₐ[CenterSubalgebra σ F_poly]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly) :=
    M_RFhat.symm.trans (transposeAlgEquiv hσ hF_monic hF_irred hF0 M_RF)
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv (CenterSubalgebra σ F_poly) φ
  refine ⟨u⁻¹, fun a ↦ ?_⟩
  have h1 := hu (M_RFhat (adjointElem hσ hF_monic hF_irred hF0 a))
  simp only [φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h1
  rw [← transposeAlgEquiv_adjointElem hσ hF_monic hF_irred hF0 M_RF a] at h1
  simpa [inv_inv] using h1.symm

/-! ### 5. Frobenius algebra structure and correspondence of bilinear forms -/

theorem charP_skewQuotRing [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) :
    CharP (SkewQuotRing σ F_poly) (ringChar F) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let φ : F →+* SkewQuotRing σ F_poly :=
    (baseHom (centralSkewPoly σ F_poly)).comp (algebraMap F L)
  exact (RingHom.charP_iff φ (RingHom.injective φ) (ringChar F)).mp (ringChar.charP F)

private theorem quotCoeff_zero [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (i : ℕ) :
    quotCoeff hσ hF_monic 0 i = 0 := by
  rw [quotCoeff_def, quotRep_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [map_zero, Pi.zero_apply, map_zero, zero_mul, coeff_zero]

private theorem quotCoeff_add [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (a b : SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (a + b) i =
      quotCoeff hσ hF_monic a i + quotCoeff hσ hF_monic b i := by
  rw [quotCoeff_def, quotRep_def, finsetSum_coeff, quotCoeff_def, quotRep_def, finsetSum_coeff,
    quotCoeff_def, quotRep_def, finsetSum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, Pi.add_apply, map_add, add_mul, coeff_add]

private theorem quotCoeff_nsmul [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (m : ℕ) (a : SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (m • a) i = m • quotCoeff hσ hF_monic a i := by
  induction m with
  | zero => simp [quotCoeff_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, quotCoeff_add, ih]

/-- Canonical `ZMod p`-algebra structure on any ring of characteristic `p`. -/
@[instance_reducible]
def zmodAlg (R : Type*) [Ring R] (p : ℕ) [CharP R p] : Algebra (ZMod p) R where
  algebraMap := ZMod.castHom dvd_rfl R
  smul c r := ZMod.castHom dvd_rfl R c * r
  commutes' c x := by
    rcases ZMod.intCast_surjective c with ⟨k, rfl⟩
    change ZMod.castHom dvd_rfl R k * x = x * ZMod.castHom dvd_rfl R k
    rw [map_intCast, Int.cast_comm]
  smul_def' _ _ := rfl

private theorem zmodAlg_natCast_smul (R : Type*) [Ring R] (p : ℕ) [CharP R p]
    (m : ℕ) (x : R) :
    (let _ : Algebra (ZMod p) R := zmodAlg R p; (m : ZMod p) • x = m • x) := by
  change ZMod.castHom dvd_rfl R m * x = m • x
  rw [map_natCast, nsmul_eq_mul]

/-- The prime-field Frobenius linear functional $\epsilon_F : R_F \to \mathbb{F}_p$ defined by
$\epsilon_F\left(\sum_{i=0}^{ns-1} g_i x^i\right) = \mathrm{Tr}_{q^n/p}(g_0)$. -/
def skewQuotFrobFunc [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
      charP_skewQuotRing hσ hF_monic hF_irred
    let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
      zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
    SkewQuotRing σ F_poly →ₗ[ZMod (ringChar F)] ZMod (ringChar F) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
    charP_skewQuotRing hσ hF_monic hF_irred
  let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
    zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
  have _ : CharP L (ringChar F) :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) (ringChar F)).mp
      (ringChar.charP F)
  let _ : Algebra (ZMod (ringChar F)) L := zmodAlg L (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  { toFun := fun a ↦ Algebra.trace (ZMod (ringChar F)) L (quotCoeff hσ hF_monic a 0)
    map_add' := fun a b ↦ by rw [quotCoeff_add, map_add]
    map_smul' := fun c a ↦ by
      rw [← ZMod.natCast_zmod_val c, RingHom.id_apply,
        zmodAlg_natCast_smul (SkewQuotRing σ F_poly) (ringChar F),
        quotCoeff_nsmul, map_nsmul]
      simp [nsmul_eq_mul] }

/-- **Proposition 4.1** (`th:bilinearformonRF`): $\epsilon_F : R_F \to \mathbb{F}_p$ is a
Frobenius functional on $R_F$ over $\mathbb{F}_p$. -/
theorem isFrobeniusFunctional_skewQuotFrobFunc [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
      charP_skewQuotRing hσ hF_monic hF_irred
    let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
      zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
    LinearMap.IsFrobeniusFunctional (k := ZMod (ringChar F)) (A := SkewQuotRing σ F_poly)
      (skewQuotFrobFunc hσ hF_monic hF_irred) := by
  classical
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
    charP_skewQuotRing hσ hF_monic hF_irred
  let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
    zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
  have _ : CharP L (ringChar F) :=
    (RingHom.charP_iff (algebraMap F L) (RingHom.injective _) (ringChar F)).mp
      (ringChar.charP F)
  let _ : Algebra (ZMod (ringChar F)) L := zmodAlg L (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  let _ := Fintype.ofFinite (SkewQuotRing σ F_poly)
  have htr_nd : ∀ {x : L}, x ≠ 0 → ∃ y : L, Algebra.trace (ZMod (ringChar F)) L (x * y) ≠ 0 := by
    intro x hx
    have htr := (traceForm_nondegenerate (ZMod (ringChar F)) L).1 x
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    exact hx (htr hf)
  refine LinearMap.IsFrobeniusFunctional.of_left
    (k := ZMod (ringChar F)) (A := SkewQuotRing σ F_poly) fun a ha ↦ ?_
  by_contra ha0
  let f := centralSkewPoly σ F_poly
  let n := Module.finrank F L
  let s := F_poly.natDegree
  have hpos : 0 < n * s :=
    centralSkewPoly_natDegree σ hF_monic ▸ centralSkewPoly_natDegree_pos σ hF_monic hF_irred
  let r := quotRep hσ hF_monic a
  have hr0 : r ≠ 0 := fun hr ↦ ha0 (by
    rw [← quotMk_quotRep hσ hF_monic a]
    change quotMk f r = 0
    rw [hr, map_zero])
  have hr_deg : natDegree r < n * s := quotRep_natDegree_lt hσ hF_monic hF_irred a
  let k := natDegree r
  have hak : coeff r k ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · apply hr0
      ext i
      rw [coeff_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hk0 ▸ h0
      · exact natDegree_le_iff.mp (le_of_eq hk0) i hipos
    · obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hkpos)
      have hle : natDegree r ≤ k' := by
        refine natDegree_le_iff.mpr fun j hj ↦ ?_
        have hj' : k ≤ j := by omega
        rcases Nat.eq_or_lt_of_le hj' with rfl | hgt
        · exact h0
        · exact natDegree_le_iff.mp (le_refl k) j hgt
      change k ≤ k' at hle
      omega
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hrC : r = C (coeff r 0) := by
      ext i
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · rw [coeff_C]
        split_ifs
        · omega
        · exact natDegree_le_iff.mp (le_of_eq hk0) i hipos
    have ha_eq : a = baseHom f (coeff r 0) := by
      rw [← quotMk_quotRep hσ hF_monic a]
      change quotMk f r = baseHom f (coeff r 0)
      rw [hrC, quotMk_C, coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have ha0' : coeff r 0 ≠ 0 := hk0 ▸ hak
    obtain ⟨c, hc⟩ := htr_nd ha0'
    have hc0 : quotCoeff hσ hF_monic (a * baseHom f c) 0 = coeff r 0 * c := by
      have hab : a * baseHom f c =
          ∑ j ∈ Finset.range (n * s),
            baseHom f (if j = 0 then coeff r 0 * c else 0) * gen f ^ j := by
        rw [Finset.sum_eq_single 0
          (fun j _ hj0 ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), RingHom.map_zero, zero_mul])
          (fun hm ↦ absurd (Finset.mem_range.mpr hpos) hm)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ha_eq, map_mul, pow_zero, mul_one]
      rw [hab, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hpos,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hzero := ha (baseHom f c)
    change Algebra.trace (ZMod (ringChar F)) L (quotCoeff hσ hF_monic (a * baseHom f c) 0) = 0
      at hzero
    rw [hc0] at hzero
    exact hc hzero
  · let m := n * s - k
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hr_deg
    have hkm : k + m = n * s := Nat.add_sub_cancel' (le_of_lt hr_deg)
    have hF0L : -algebraMap F L (F_poly.coeff 0) ≠ 0 :=
      neg_ne_zero.mpr ((map_ne_zero (algebraMap F L)).mpr hF0)
    have hprod_ne : coeff r k * (-algebraMap F L (F_poly.coeff 0)) ≠ 0 :=
      mul_ne_zero hak hF0L
    obtain ⟨y, hy⟩ := htr_nd hprod_ne
    let c : L := (σ.symm ^ k) y
    have hsig_c : (σ ^ k) c = y := by
      change (σ ^ k * σ⁻¹ ^ k) y = y
      rw [inv_pow, mul_inv_cancel, AlgEquiv.one_apply]
    let b : SkewQuotRing σ F_poly := baseHom f c * gen f ^ m
    have ha_sum : a = ∑ i ∈ Finset.range (k + 1), baseHom f (coeff r i) * gen f ^ i := by
      have h1 := congrArg (quotMk f) (skewRing_eq_sum_C_mul_X_pow r)
      rw [quotMk_quotRep, map_sum] at h1
      simp_rw [map_mul, map_pow, quotMk_C, quotMk_X] at h1
      exact h1
    have hgen_ns : gen f ^ (n * s) =
        ∑ j ∈ Finset.range s, baseHom f (-algebraMap F L (F_poly.coeff j)) * gen f ^ (n * j) := by
      have h0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
      rw [quotMk_self, Finset.sum_range_succ, hF_monic.coeff_natDegree, map_one,
        C_one, one_mul, map_add, map_pow, quotMk_X, map_sum] at h0
      simp_rw [map_mul, map_pow, quotMk_C, quotMk_X] at h0
      have h1 := eq_neg_of_add_eq_zero_right h0.symm
      rw [← Finset.sum_neg_distrib] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_neg, neg_mul]
    have hab_eq : a * b =
        (∑ i ∈ Finset.range k,
          baseHom f (coeff r i * (σ ^ i) c) * gen f ^ (i + m)) +
        (∑ j ∈ Finset.range s,
          baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff j))) *
            gen f ^ (n * j)) := by
      rw [ha_sum, Finset.sum_mul, Finset.sum_range_succ]
      have hterm : ∀ i : ℕ,
          baseHom f (coeff r i) * gen f ^ i * b =
            baseHom f (coeff r i * (σ ^ i) c) * gen f ^ (i + m) := fun i ↦ by
        have hcomm : gen f ^ i * baseHom f c = baseHom f ((σ ^ i) c) * gen f ^ i := by
          rw [← quotMk_X]
          simp only [← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C]
        calc baseHom f (coeff r i) * gen f ^ i * (baseHom f c * gen f ^ m)
            = baseHom f (coeff r i) * (gen f ^ i * baseHom f c) * gen f ^ m := by
                simp only [mul_assoc]
          _ = baseHom f (coeff r i) * (baseHom f ((σ ^ i) c) * gen f ^ i) * gen f ^ m := by
                rw [hcomm]
          _ = baseHom f (coeff r i * (σ ^ i) c) * gen f ^ (i + m) := by
                rw [← mul_assoc, ← map_mul, mul_assoc, ← pow_add]
      simp_rw [hterm]
      rw [hkm, hgen_ns, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← map_mul]
    have hcoeff1 : quotCoeff hσ hF_monic
        (∑ i ∈ Finset.range k, baseHom f (coeff r i * (σ ^ i) c) * gen f ^ (i + m)) 0 = 0 := by
      have haux : ∀ m' : ℕ, m' ≤ k → quotCoeff hσ hF_monic
          (∑ i ∈ Finset.range m', baseHom f (coeff r i * (σ ^ i) c) * gen f ^ (i + m)) 0 = 0 := by
        intro m' hm'
        induction m' with
        | zero => rw [Finset.range_zero, Finset.sum_empty, quotCoeff_zero]
        | succ k' ih =>
          rw [Finset.sum_range_succ, quotCoeff_add, ih (by omega), zero_add]
          have hlt : k' + m < n * s := by omega
          have hpos' : 0 < k' + m := by omega
          have hsingle : baseHom f (coeff r k' * (σ ^ k') c) * gen f ^ (k' + m) =
              ∑ t ∈ Finset.range (n * s),
                baseHom f (if t = k' + m then coeff r k' * (σ ^ k') c else 0) * gen f ^ t := by
            rw [Finset.sum_eq_single (k' + m)
              (fun t _ hne ↦ by
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), RingHom.map_zero, zero_mul])
              (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm)]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [hsingle, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hpos]
          split_ifs
          · omega
          · rfl
      exact haux k (le_refl k)
    have hcoeff2 : quotCoeff hσ hF_monic
        (∑ j ∈ Finset.range s,
          baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff j))) *
            gen f ^ (n * j)) 0 =
        coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0)) := by
      have hs_pos : 0 < s := F_poly.natDegree_pos_iff_degree_pos.mpr
        (Irreducible.degree_pos hF_irred)
      have hn_pos : 0 < n := Module.finrank_pos
      obtain ⟨s', hs_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs_pos)
      have hsplit : ∑ j ∈ Finset.range s,
          baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff j))) *
            gen f ^ (n * j) =
          (baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0))) *
            gen f ^ 0) +
          ∑ j ∈ Finset.range s',
            baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff (j + 1)))) *
              gen f ^ (n * (j + 1)) := by
        rw [hs_eq, Finset.sum_range_succ', mul_zero]
        exact add_comm _ _
      rw [hsplit, quotCoeff_add]
      have h0_term : quotCoeff hσ hF_monic
          (baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0))) *
            gen f ^ 0) 0 =
          coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0)) := by
        have hsingle : baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0))) *
            gen f ^ 0 =
            ∑ t ∈ Finset.range (n * s),
              baseHom f (if t = 0 then
                coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff 0)) else 0) *
                gen f ^ t := by
          rw [Finset.sum_eq_single 0
            (fun t _ hne ↦ by
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), RingHom.map_zero, zero_mul])
            (fun hm ↦ absurd (Finset.mem_range.mpr hpos) hm)]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        rw [hsingle, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hpos,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hrest : ∀ m' : ℕ, m' ≤ s' → quotCoeff hσ hF_monic
          (∑ j ∈ Finset.range m',
            baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff (j + 1)))) *
              gen f ^ (n * (j + 1))) 0 = 0 := by
        intro m' hm'
        induction m' with
        | zero => rw [Finset.range_zero, Finset.sum_empty, quotCoeff_zero]
        | succ m'' ih =>
          rw [Finset.sum_range_succ, quotCoeff_add, ih (by omega), zero_add]
          have hlt : n * (m'' + 1) < n * s := by
            have : m'' + 1 < s := by omega
            exact Nat.mul_lt_mul_of_pos_left this hn_pos
          have hpos' : 0 < n * (m'' + 1) := Nat.mul_pos hn_pos (by omega)
          have hsingle :
              baseHom f (coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff (m'' + 1)))) *
                gen f ^ (n * (m'' + 1)) =
              ∑ t ∈ Finset.range (n * s),
                baseHom f (if t = n * (m'' + 1) then
                  coeff r k * (σ ^ k) c * (-algebraMap F L (F_poly.coeff (m'' + 1))) else 0) *
                  gen f ^ t := by
            rw [Finset.sum_eq_single (n * (m'' + 1))
              (fun t _ hne ↦ by
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), RingHom.map_zero, zero_mul])
              (fun hm ↦ absurd (Finset.mem_range.mpr hlt) hm)]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [hsingle, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hpos]
          split_ifs
          · omega
          · rfl
      rw [h0_term, hrest s' (le_refl s'), add_zero]
    have hc0 : quotCoeff hσ hF_monic (a * b) 0 =
        coeff r k * (-algebraMap F L (F_poly.coeff 0)) * y := by
      rw [hab_eq, quotCoeff_add, hcoeff1, zero_add, hcoeff2, hsig_c]
      ring
    have hzero := ha b
    change Algebra.trace (ZMod (ringChar F)) L (quotCoeff hσ hF_monic (a * b) 0) = 0 at hzero
    rw [hc0] at hzero
    exact hy hzero

/-- The Frobenius bilinear form
$\langle a, b \rangle_F = \epsilon_F(ab) = \mathrm{Tr}_{q^n/p}((ab)_0)$ on $R_F$
(`eq:bilinearoverRF`). -/
def skewQuotFrobBilin [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (a b : SkewQuotRing σ F_poly) :
    ZMod (ringChar F) :=
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
    charP_skewQuotRing hσ hF_monic hF_irred
  let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
    zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
  skewQuotFrobFunc hσ hF_monic hF_irred (a * b)

private theorem exists_unit_trace_mul_eq {p n : ℕ} [Fact (Nat.Prime p)]
    {E A : Type*} [Field E] [Finite E] [Algebra (ZMod p) E]
    [Ring A] [Finite A] [Algebra (ZMod p) A]
    (M_RF : A ≃ₐ[ZMod p] Matrix (Fin n) (Fin n) E)
    {ε : A →ₗ[ZMod p] ZMod p} (hε : LinearMap.IsFrobeniusFunctional ε) :
    ∃ U : (Matrix (Fin n) (Fin n) E)ˣ,
      ∀ a b : A,
        Algebra.trace (ZMod p) E (Matrix.trace (M_RF a * (M_RF b * U.1))) = ε (a * b) := by
  classical
  let _ := Fintype.ofFinite E
  have htr_ndE : ∀ {x : E}, x ≠ 0 → ∃ y : E, Algebra.trace (ZMod p) E (x * y) ≠ 0 := by
    intro x hx
    have htr := (traceForm_nondegenerate (ZMod p) E).1 x
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    exact hx (htr hf)
  let ψ : Matrix (Fin n) (Fin n) E →ₗ[ZMod p] ZMod p :=
    { toFun := fun M ↦ Algebra.trace (ZMod p) E (Matrix.trace M)
      map_add' := fun M N ↦ by rw [Matrix.trace_add, map_add]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Matrix.trace_smul, map_smul, smul_eq_mul] }
  have hψ : LinearMap.IsFrobeniusFunctional ψ := by
    refine LinearMap.isFrobeniusFunctional_iff.mpr ⟨fun M hM ↦ ?_, fun N hN ↦ ?_⟩
    · refine Matrix.ext_iff_trace_mul_right.mpr fun X ↦ ?_
      by_contra htr0
      rw [Matrix.zero_mul, Matrix.trace_zero] at htr0
      obtain ⟨y, hy⟩ := htr_ndE htr0
      have hzero := hM (X * Matrix.diagonal (fun _ : Fin n ↦ y))
      dsimp [ψ] at hzero
      have htr : Matrix.trace (M * (X * Matrix.diagonal (fun _ : Fin n ↦ y))) =
          Matrix.trace (M * X) * y := by
        rw [← Matrix.mul_assoc, Matrix.trace, Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.mul_diagonal]
      rw [htr] at hzero
      exact hy hzero
    · refine Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_
      by_contra htr0
      rw [Matrix.mul_zero, Matrix.trace_zero] at htr0
      obtain ⟨y, hy⟩ := htr_ndE htr0
      have hzero := hN (Matrix.diagonal (fun _ : Fin n ↦ y) * X)
      dsimp [ψ] at hzero
      have htr : Matrix.trace (Matrix.diagonal (fun _ : Fin n ↦ y) * X * N) =
          Matrix.trace (X * N) * y := by
        rw [Matrix.mul_assoc, Matrix.trace, Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.diagonal_mul]
        exact mul_comm _ _
      rw [htr] at hzero
      exact hy hzero
  obtain ⟨u, hu, _⟩ := (hψ.comp_algEquiv M_RF).existsUnique_unit_of_isFrobeniusFunctional hε
  refine ⟨Units.map M_RF.toMonoidHom u, fun a b ↦ ?_⟩
  have h1 := hu (a * b)
  dsimp [ψ] at h1 ⊢
  rw [h1]
  change Algebra.trace (ZMod p) E (Matrix.trace (M_RF a * (M_RF b * M_RF u.1))) =
    Algebra.trace (ZMod p) E (Matrix.trace (M_RF (u.1 * (a * b))))
  rw [map_mul, map_mul, ← Matrix.mul_assoc (M_RF a), Matrix.trace_mul_comm _ (M_RF u.1)]

/-- **Theorem 4.2** (`th:correspondencebilinear`): for any $E_F$-algebra isomorphism
$M_{R_F} : R_F \simeqₐ[E_F] M_n(E_F)$, there exists an invertible matrix $U \in \mathrm{GL}_n(E_F)$
such that $\langle M_{R_F}(a), M_{R_F}(b) U \rangle = \langle a, b \rangle_F$ for all
$a, b \in R_F$. -/
theorem exists_unit_frobBilin_eq [Finite F] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0)
    (M_RF :
      have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly]
        Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
          (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
    have _ : CharP (CenterSubalgebra σ F_poly) (ringChar F) :=
      (RingHom.charP_iff (algebraMap F (CenterSubalgebra σ F_poly)) (RingHom.injective _)
        (ringChar F)).mp (ringChar.charP F)
    let _ : Algebra (ZMod (ringChar F)) (CenterSubalgebra σ F_poly) :=
      zmodAlg (CenterSubalgebra σ F_poly) (ringChar F)
    ∃ U : (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))ˣ,
      ∀ a b : SkewQuotRing σ F_poly,
        Algebra.trace (ZMod (ringChar F)) (CenterSubalgebra σ F_poly)
            (Matrix.trace (M_RF a * (M_RF b * U.1))) =
          skewQuotFrobBilin hσ hF_monic hF_irred a b := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred;
  have _ : CharP (CenterSubalgebra σ F_poly) (ringChar F) :=
    (RingHom.charP_iff (algebraMap F (CenterSubalgebra σ F_poly)) (RingHom.injective _)
      (ringChar F)).mp (ringChar.charP F)
  let _ : Algebra (ZMod (ringChar F)) (CenterSubalgebra σ F_poly) :=
    zmodAlg (CenterSubalgebra σ F_poly) (ringChar F)
  have _ : CharP (SkewQuotRing σ F_poly) (ringChar F) :=
    charP_skewQuotRing hσ hF_monic hF_irred
  let _ : Algebra (ZMod (ringChar F)) (SkewQuotRing σ F_poly) :=
    zmodAlg (SkewQuotRing σ F_poly) (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  have _ : Finite (SkewQuotRing σ F_poly) := finite_skewQuotRing hσ hF_monic
  have _ : NeZero (Module.finrank F L) := ⟨Nat.pos_iff_ne_zero.mp Module.finrank_pos⟩
  have _ : Finite (CenterSubalgebra σ F_poly) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
  let M_RF_Fp : SkewQuotRing σ F_poly ≃ₐ[ZMod (ringChar F)]
      Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly) :=
    { __ := M_RF.toRingEquiv
      commutes' := fun c ↦ by
        rw [← ZMod.natCast_zmod_val c]
        change M_RF (algebraMap (ZMod (ringChar F)) (SkewQuotRing σ F_poly) (c.val : ℕ)) =
          algebraMap (ZMod (ringChar F))
            (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
              (CenterSubalgebra σ F_poly)) (c.val : ℕ)
        rw [map_natCast, map_natCast, map_natCast] }
  exact exists_unit_trace_mul_eq M_RF_Fp
    (isFrobeniusFunctional_skewQuotFrobFunc hσ hF_monic hF_irred hF0)

end AdjointAndFrobenius

end Papers.arxiv_2511_05084
