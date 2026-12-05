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

public import Papers.arxiv_2511_05084.MRDConstructions
public import Papers.arxiv_2511_05084.AdjointAndDualCodes
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Finite-Field and Skew-Quotient Helpers for Sheekey Nuclear Parameters

Public finite-field Frobenius-power and skew-quotient transfer helpers for Theorems 5.16 and 5.18
of `arXiv:2511.05084v1`. All proofs use standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05084

open TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Finite-field Frobenius-power and fixed-subfield helpers -/

section FiniteFieldHelpers

/-- A finite field of order `p ^ e` (`p` prime) has characteristic `p`. -/
lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p e : ℕ} [hp : Fact p.Prime] (hF : Fintype.card F = p ^ e) : CharP F p := by
  obtain ⟨q, _, m, hq_prime, hcard⟩ := FiniteField.card' F
  have he0 : e ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hF; exact (Fintype.one_lt_card (α := F)).ne' hF
  have hpq : p = q := ((Nat.Prime.dvd_iff_eq hq_prime hp.out.ne_one).mp
    (hp.out.dvd_of_dvd_pow (by rw [← hcard, hF]; exact dvd_pow_self p he0))).symm
  rwa [hpq]

/-- The `k`-th power of `frobeniusAlgEquivOfAlgebraic K L` sends `y` to `y ^ (|K| ^ k)`. -/
lemma frobeniusAlgEquiv_pow_apply {K L : Type*} [Field K] [Fintype K]
    [Field L] [Finite L] [Algebra K L] (k : ℕ) (y : L) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ k) y = y ^ (Fintype.card K ^ k) := by
  have h : ⇑((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ k) =
      (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic K L))^[k] := by
    induction k with
    | zero => ext x; simp
    | succ k ih => ext x; rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']
  rw [h, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- `y ↦ y ^ (p ^ (e * j))` generates `Gal(L / F)` when `|F| = p ^ e` and `j.Coprime [L : F]`. -/
theorem zpowers_eq_top_of_frobenius_pow {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {p e j : ℕ} (hF : Fintype.card F = p ^ e)
    (σ : L ≃ₐ[F] L) (hσ : ∀ y : L, σ y = y ^ (p ^ (e * j)))
    (hj : Nat.Coprime j (Module.finrank F L)) : Subgroup.zpowers σ = ⊤ := by
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hσ_eq : σ = τ ^ j := by ext y; rw [hσ y, frobeniusAlgEquiv_pow_apply, hF, ← pow_mul]
  have hord : orderOf σ = Module.finrank F L := by
    rw [hσ_eq, orderOf_pow, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      hj.symm.gcd_eq_one, Nat.div_one]
  have hcard_le : Nat.card ((⊤ : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) ≤
      Nat.card ((Subgroup.zpowers σ : Subgroup (L ≃ₐ[F] L)) : Set (L ≃ₐ[F] L)) := by
    change Nat.card (⊤ : Subgroup (L ≃ₐ[F] L)) ≤ Nat.card (Subgroup.zpowers σ)
    rw [Nat.card_zpowers, hord, Nat.card_congr (Subgroup.topEquiv (G := L ≃ₐ[F] L)).toEquiv,
      IsGalois.card_aut_eq_finrank F L]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard_le
  exact SetLike.coe_injective
    (Set.eq_of_subset_of_ncard_le (fun _ _ ↦ trivial) hcard_le (Set.toFinite _))

/-- Upgrades a ring automorphism of a `ZMod p`-algebra `L` to `L ≃ₐ[ZMod p] L`. -/
@[expose] def zmodAlgEquivOfPow {L : Type*} [Field L] {p : ℕ} [Algebra (ZMod p) L]
    (ρ : L ≃+* L) : L ≃ₐ[ZMod p] L where
  __ := ρ; commutes' c := by obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c; simp

@[simp]
theorem zmodAlgEquivOfPow_apply {L : Type*} [Field L] {p : ℕ} [Algebra (ZMod p) L]
    (ρ : L ≃+* L) (x : L) : zmodAlgEquivOfPow (p := p) ρ x = ρ x := rfl

/-- Cardinality of the fixed subfield of `y ↦ y ^ (p ^ h)` in `L` of degree `m` over `ZMod p`. -/
theorem frobeniusZModPow_fixedField_card {L : Type*} [Field L] [Finite L] {p : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) L] {m h : ℕ} (hm : Module.finrank (ZMod p) L = m)
    (ρ : L ≃+* L) (hρ : ∀ y : L, ρ y = y ^ (p ^ h)) :
    Nat.card { x : L // ρ x = x } = p ^ Nat.gcd m h := by
  let _ := Fintype.ofFinite L; let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  have hρ_eq : zmodAlgEquivOfPow (p := p) ρ = τ ^ h := by
    ext y; change ρ y = (τ ^ h) y; rw [hρ y, frobeniusAlgEquiv_pow_apply, ZMod.card p]
  let K₀ := IntermediateField.fixedField (Subgroup.zpowers (τ ^ h))
  have hmem : ∀ x : L, x ∈ K₀ ↔ ρ x = x := fun x ↦ by
    rw [IntermediateField.mem_fixedField_iff]
    refine ⟨fun hx ↦ ?_, fun hx g hg ↦ ?_⟩
    · have h1 := hx (τ ^ h) (Subgroup.mem_zpowers _); rw [← hρ_eq] at h1; exact h1
    · obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have h1 : (τ ^ h) x = x := by rw [← hρ_eq]; exact hx
      clear hg; induction t using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add, zpow_one, AlgEquiv.mul_apply, h1, ih]
      | pred i ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply,
          show ((τ ^ h)⁻¹) x = x from (AlgEquiv.symm_apply_eq (τ ^ h)).mpr h1.symm, ih]
  have hmul : Module.finrank (ZMod p) K₀ * Module.finrank K₀ L = m := by
    rw [Module.finrank_mul_finrank, hm]
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_pow,
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hm] at hmul
  have hm_pos : 0 < m := hm ▸ Module.finrank_pos
  have hfin_K₀ : Module.finrank (ZMod p) K₀ = Nat.gcd m h := Nat.mul_right_cancel
    (Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left m h)) (Nat.gcd_pos_of_pos_left h hm_pos))
    (hmul.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left m h)).symm)
  let _ := Fintype.ofFinite K₀
  let e : { x : L // ρ x = x } ≃ K₀ :=
    ⟨fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩, fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p), hfin_K₀, ZMod.card p]

/-- Cardinality of `fixSubfield F ρ` when `|F| = p ^ e` and `ρ y = y ^ (p ^ h)`. -/
theorem card_fixSubfield_frobenius_pow {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {p e h : ℕ} [Fact p.Prime] (hF : Fintype.card F = p ^ e)
    (ρ : L ≃+* L) (hρ : ∀ y : L, ρ y = y ^ (p ^ h)) :
    Nat.card (fixSubfield F ρ) = p ^ Nat.gcd e h := by
  have _ : CharP F p := charP_of_card_eq_prime_pow hF
  let _ : Algebra (ZMod p) F := _root_.ZMod.algebra F p
  have hm : Module.finrank (ZMod p) F = e := Nat.pow_right_injective (Fact.out : Nat.Prime p).one_lt
    (by have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
        rw [ZMod.card p, hF] at hc; exact hc.symm)
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F
  have hτ : ∀ c : F, (τ ^ h).toRingEquiv c = c ^ (p ^ h) := fun c ↦ by
    change (τ ^ h) c = _; rw [frobeniusAlgEquiv_pow_apply, ZMod.card p]
  have hmem : ∀ c : F, c ∈ fixSubfield F ρ ↔ (τ ^ h).toRingEquiv c = c := fun c ↦ by
    rw [mem_fixSubfield_iff, hρ, ← map_pow, (algebraMap F L).injective.eq_iff, hτ c]
  let e' : fixSubfield F ρ ≃ { c : F // (τ ^ h).toRingEquiv c = c } :=
    ⟨fun c ↦ ⟨c.1, (hmem c.1).mp c.2⟩, fun c ↦ ⟨c.1, (hmem c.1).mpr c.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr e').trans (frobeniusZModPow_fixedField_card hm (τ ^ h).toRingEquiv hτ)

/-- Reduces an integer power of the `ZMod p`-Frobenius of `L` to a natural power `r`. -/
theorem exists_frobenius_pow_of_zpow {L : Type*} [Field L] [Finite L] {p : ℕ}
    [Fact p.Prime] [Algebra (ZMod p) L] (z : ℤ) :
    ∃ r : ℕ, Nat.gcd (Module.finrank (ZMod p) L) r = Int.gcd (Module.finrank (ZMod p) L) z ∧
      ((Module.finrank (ZMod p) L : ℤ) ∣ (r : ℤ) - z) ∧
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) ^ z).toRingEquiv =
        ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) ^ r).toRingEquiv := by
  let _ := Fintype.ofFinite L; let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  let m := Module.finrank (ZMod p) L; let r : ℕ := (z % (m : ℤ)).toNat
  have hr_cast : (r : ℤ) = z % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr Module.finrank_pos).ne')
  have hdiv := (Int.mul_ediv_add_emod z (m : ℤ)).symm; rw [← hr_cast] at hdiv
  have hτ_m : τ ^ m = 1 := by
    change τ ^ Module.finrank (ZMod p) L = 1
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, pow_orderOf_eq_one]
  refine ⟨r, by rw [Nat.gcd_comm, ← Int.gcd_natCast_natCast, hr_cast, Int.gcd_emod, Int.gcd_comm],
    ⟨-(z / (m : ℤ)), by dsimp [m]; linarith⟩, congrArg AlgEquiv.toRingEquiv ?_⟩
  conv_lhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, hτ_m, one_zpow, one_mul, zpow_natCast]

/-- Evaluates `(σ ^ t) (ρ.symm y)` as `y ^ (p ^ m)` via the `ZMod p`-Frobenius power `m`. -/
lemma frobeniusPow_comp_symm_apply {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    {p e j h t m : ℕ} [Fact p.Prime] [Algebra (ZMod p) L]
    (σ : L ≃ₐ[F] L) (hσ_pow : ∀ y : L, σ y = y ^ (p ^ (e * j)))
    (ρ : L ≃+* L) (hρ_pow : ∀ y : L, ρ y = y ^ (p ^ h))
    (hm_eq : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) ^
        ((t * e * j : ℕ) - (h : ℤ))).toRingEquiv =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L) ^ m).toRingEquiv) (y : L) :
    (σ ^ t) (ρ.symm y) = y ^ (p ^ m) := by
  let _ := Fintype.ofFinite L; let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) L
  have hτ_pow (a : ℕ) (x : L) : (τ ^ a) x = x ^ (p ^ a) := by
    rw [frobeniusAlgEquiv_pow_apply, ZMod.card p]
  have hρ_alg : zmodAlgEquivOfPow (p := p) ρ = τ ^ h := by
    ext x; change ρ x = (τ ^ h) x; rw [hρ_pow x, hτ_pow]
  have hσ_alg : zmodAlgEquivOfPow (p := p) σ.toRingEquiv = τ ^ (e * j) := by
    ext x; change σ x = (τ ^ (e * j)) x; rw [hσ_pow x, hτ_pow]
  have hρ_symm : ρ.symm y = (τ ^ (-(h : ℤ))) y := ρ.symm_apply_eq.mpr <| Eq.symm (by
    change (zmodAlgEquivOfPow (p := p) ρ) ((τ ^ (-(h : ℤ))) y) = y
    rw [hρ_alg, ← zpow_natCast, ← AlgEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      AlgEquiv.one_apply])
  calc (σ ^ t) (ρ.symm y) = ((τ ^ (e * j)) ^ t) ((τ ^ (-(h : ℤ))) y) := by
        rw [hρ_symm]; clear hρ_symm hm_eq
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply]
          change (zmodAlgEquivOfPow (p := p) σ.toRingEquiv) _ = (τ ^ (e * j)) _
          rw [hσ_alg]
    _ = (τ ^ ((t * e * j : ℕ) - (h : ℤ))) y := by
        rw [← pow_mul, ← zpow_natCast, ← AlgEquiv.mul_apply, ← zpow_add]; congr 2; push_cast; ring
    _ = (τ ^ m) y := by
        change (τ ^ ((t * e * j : ℕ) - (h : ℤ))).toRingEquiv y = (τ ^ m).toRingEquiv y; rw [hm_eq]
    _ = y ^ (p ^ m) := hτ_pow m y

/-- Any finite ring `R` satisfying `IsField R` and `Nat.card R = p ^ d` (`0 < d`, `p` prime)
is ring-isomorphic to `GaloisField p d`. -/
theorem ringEquiv_galoisField_of_card {R : Type*} [Ring R] [Finite R]
    (hR : IsField R) (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (hcard : Nat.card R = p ^ d) : Nonempty (R ≃+* GaloisField p d) := by
  let _ : Field R := hR.toField; let _ := Fintype.ofFinite R
  have _ : Finite (GaloisField p d) := Nat.finite_of_card_ne_zero (by
    rw [GaloisField.card p d hd.ne']; exact pow_ne_zero d (Fact.out : Nat.Prime p).ne_zero)
  let _ := Fintype.ofFinite (GaloisField p d)
  exact ⟨FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
      GaloisField.card p d hd.ne'])⟩

/-- Transfers `IsField`, cardinality `p ^ d`, and `GaloisField p d` equivalence along `R ≃+* S`. -/
lemma isField_card_galois_of_ringEquiv {R S : Type*} [Ring R] [Finite R]
    [Field S] (e : R ≃+* S) (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hS : Nat.card S = p ^ d) :
    IsField R ∧ Nat.card R = p ^ d ∧ Nonempty (R ≃+* GaloisField p d) :=
  let hf : IsField R := MulEquiv.isField (Field.toIsField S) e.toMulEquiv
  let hc : Nat.card R = p ^ d := (Nat.card_congr e.toEquiv).trans hS
  ⟨hf, hc, ringEquiv_galoisField_of_card hf p hd hc⟩

/-- A commutative ring satisfying `IsField R` is isomorphic to `Rᵐᵒᵖ`. -/
lemma opp_ringEquiv_of_isField {R : Type*} [Ring R] (hR : IsField R) : Nonempty (Rᵐᵒᵖ ≃+* R) :=
  ⟨{ toFun := MulOpposite.unop, invFun := MulOpposite.op, left_inv := MulOpposite.op_unop,
     right_inv := MulOpposite.unop_op,
     map_mul' := fun a b ↦ by rw [MulOpposite.unop_mul]; exact hR.mul_comm b.unop a.unop
     map_add' := fun _ _ ↦ rfl }⟩

/-- Transposition identifies `rightIdealiser C` with `(leftIdealiser (adjointAddSubgroup C))ᵐᵒᵖ`. -/
def rightIdealiserEquivLeftIdealiserAdjoint {K : Type*} [Field K] {n : ℕ}
    (C : AddSubgroup (Matrix (Fin n) (Fin n) K)) :
    rightIdealiser C ≃+* (leftIdealiser (adjointAddSubgroup C))ᵐᵒᵖ where
  toFun B := MulOpposite.op ⟨B.1ᵀ, fun _ ⟨X, hX, hXeq⟩ ↦
    ⟨X * B.1, B.2 X hX, hXeq ▸ Matrix.transpose_mul X B.1⟩⟩
  invFun A := ⟨A.unop.1ᵀ, fun X hX ↦ by
    obtain ⟨Y, hY, hYX⟩ := A.unop.2 Xᵀ ⟨X, hX, rfl⟩
    have h1 := congrArg Matrix.transpose hYX
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at h1
    exact h1 ▸ hY⟩
  left_inv _ := by ext; simp
  right_inv _ := MulOpposite.unop_injective (by ext; simp)
  map_mul' _ _ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_mul])
  map_add' _ _ := MulOpposite.unop_injective (by ext; simp [Matrix.transpose_add])

end FiniteFieldHelpers

/-! ### 2. Skew-quotient coefficient, inverse-generator, and transfer helpers -/

section SkewHelpers
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- A monic irreducible polynomial over a field has positive degree. -/
lemma pos_natDeg {F_poly : Polynomial F} (hm : F_poly.Monic) (hi : Irreducible F_poly) :
    0 < F_poly.natDegree :=
  Nat.pos_of_ne_zero fun h ↦
    hi.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hm h ▸ isUnit_one)

/-- Extracts the `i`-th skew-quotient coefficient as an additive group homomorphism. -/
@[expose] def quotCoeff_hom [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (i : ℕ) : SkewQuotRing σ F_poly →+ L where
  toFun a := quotCoeff hσ hF_monic a i
  map_zero' := by
    rw [quotCoeff_def, quotRep_def, finsetSum_coeff]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [map_zero, Pi.zero_apply, map_zero, zero_mul,
      coeff_zero]
  map_add' _ _ := by
    simp only [quotCoeff_def, quotRep_def, finsetSum_coeff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, Pi.add_apply, map_add, add_mul, coeff_add]

@[simp]
theorem quotCoeff_hom_apply [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (i : ℕ) (a : SkewQuotRing σ F_poly) :
    quotCoeff_hom hσ hF_monic i a = quotCoeff hσ hF_monic a i := rfl

/-- Additivity of `quotCoeff` under subtraction. -/
lemma quotCoeff_sub_loc [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (a b : SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (a - b) i = quotCoeff hσ hF_monic a i - quotCoeff hσ hF_monic b i :=
  (quotCoeff_hom hσ hF_monic i).map_sub a b

/-- Additivity of `quotCoeff` over finite sums. -/
lemma quotCoeff_sum_loc {ι : Type*} [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (T : Finset ι) (g : ι → SkewQuotRing σ F_poly) (i : ℕ) :
    quotCoeff hσ hF_monic (∑ j ∈ T, g j) i = ∑ j ∈ T, quotCoeff hσ hF_monic (g j) i :=
  map_sum (quotCoeff_hom hσ hF_monic i) g T

/-- The `i`-th coefficient of `baseHom _ c * gen _ ^ j` (`j < n * s`) is `c` if `i = j` else `0`. -/
lemma quotCoeff_baseHom_mul_gen_pow [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (c : L) {j : ℕ}
    (hj : j < Module.finrank F L * F_poly.natDegree) (i : ℕ) :
    quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) c *
      gen (centralSkewPoly σ F_poly) ^ j) i = if i = j then c else 0 := by
  classical
  let f := centralSkewPoly σ F_poly
  by_cases hi : i < Module.finrank F L * F_poly.natDegree
  · have hsingle : baseHom f c * gen f ^ j = ∑ k ∈ Finset.range (Module.finrank F L *
        F_poly.natDegree), baseHom f (if k = j then c else 0) * gen f ^ k := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj, map_zero, zero_mul])
        (fun hm ↦ absurd (Finset.mem_range.mpr hj) hm)]; simp
    rw [hsingle, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hi]
  · rw [quotCoeff_eq_zero_of_le hσ hF_monic hF_irred _ (not_lt.mp hi), eq_comm, ite_eq_right_iff]
    rintro rfl; exact absurd hj hi

/-- Commutation relation `gen f ^ r * baseHom f α = baseHom f ((σ ^ r) α) * gen f ^ r`. -/
lemma gen_pow_mul_baseHom (σ : L ≃ₐ[F] L) (f : SkewRing σ) (r : ℕ) (α : L) :
    gen f ^ r * baseHom f α = baseHom f ((σ ^ r) α) * gen f ^ r := by
  rw [← quotMk_X]; simp only [← quotMk_C, ← map_pow, ← map_mul, skewRing_X_pow_mul_C]

/-- Multiplication rule for monomials `baseHom f a * gen f ^ j` in `SkewQuotRing`. -/
lemma baseHom_mul_gen_pow_mul (σ : L ≃ₐ[F] L) (f : SkewRing σ) (a b : L) (j k : ℕ) :
    (baseHom f a * gen f ^ j) * (baseHom f b * gen f ^ k) =
      baseHom f (a * (σ ^ j) b) * gen f ^ (j + k) := by
  rw [mul_assoc (baseHom f a), ← mul_assoc (gen f ^ j), gen_pow_mul_baseHom,
    mul_assoc (baseHom f ((σ ^ j) b)), ← mul_assoc (baseHom f a), ← map_mul, ← pow_add]

/-- Reduction of `gen (centralSkewPoly σ F_poly) ^ (n * s)` by the defining polynomial relation. -/
lemma gen_pow_finrank_mul_natDegree {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) :
    gen (centralSkewPoly σ F_poly) ^ (Module.finrank F L * F_poly.natDegree) =
      -∑ r ∈ Finset.range F_poly.natDegree,
        baseHom (centralSkewPoly σ F_poly) (algebraMap F L (F_poly.coeff r)) *
          gen (centralSkewPoly σ F_poly) ^ (Module.finrank F L * r) := by
  let f := centralSkewPoly σ F_poly
  have h0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
  rw [quotMk_self, Finset.sum_range_succ, hF_monic.coeff_natDegree, map_one, C_one, one_mul,
    map_add, map_pow, quotMk_X, map_sum] at h0
  simp_rw [map_mul, map_pow, quotMk_C, quotMk_X] at h0
  exact eq_neg_of_add_eq_zero_right h0.symm

/-- Coefficient `(i + 1)` of right multiplication by `gen (centralSkewPoly σ F_poly)`. -/
lemma quotCoeff_mul_gen_of_lt [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (a : SkewQuotRing σ F_poly) {i : ℕ} (hi : i + 1 < Module.finrank F L * F_poly.natDegree) :
    quotCoeff hσ hF_monic (a * gen (centralSkewPoly σ F_poly)) (i + 1) =
      quotCoeff hσ hF_monic a i - if Module.finrank F L ∣ (i + 1) then
        quotCoeff hσ hF_monic a (Module.finrank F L * F_poly.natDegree - 1) *
          algebraMap F L (F_poly.coeff ((i + 1) / Module.finrank F L)) else 0 := by
  classical
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos
  have hns : 0 < n * s := Nat.mul_pos hn (pos_natDeg hF_monic hF_irred)
  have ha : a = (∑ t ∈ Finset.range (n * s - 1),
      baseHom f (quotCoeff hσ hF_monic a t) * gen f ^ t) +
      baseHom f (quotCoeff hσ hF_monic a (n * s - 1)) * gen f ^ (n * s - 1) := by
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred a,
      (Nat.sub_add_cancel hns).symm, Finset.sum_range_succ]
  have ha_mul : a * gen f =
      (∑ t ∈ Finset.range (n * s - 1), baseHom f (quotCoeff hσ hF_monic a t) * gen f ^ (t + 1)) -
      ∑ r ∈ Finset.range s, baseHom f (quotCoeff hσ hF_monic a (n * s - 1) *
        algebraMap F L (F_poly.coeff r)) * gen f ^ (n * r) := by
    conv_lhs => rw [ha, add_mul, Finset.sum_mul]
    rw [sub_eq_add_neg]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← pow_succ]
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hns, gen_pow_finrank_mul_natDegree hF_monic,
        mul_neg, Finset.mul_sum, neg_inj]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← map_mul]
  have hi_pred : i < n * s - 1 := Nat.lt_sub_of_add_lt hi
  have hi1_lt : i + 1 < n * s := hi
  rw [ha_mul, quotCoeff_sub_loc, quotCoeff_sum_loc, quotCoeff_sum_loc]; congr 1
  · rw [Finset.sum_eq_single i (fun t ht hti ↦ by
        have ht1 : t + 1 < n * s :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Finset.mem_range.mp ht) 1)
            (Nat.sub_add_cancel hns).le
        rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ ht1,
          ite_eq_right_iff.mpr fun h ↦ absurd (Nat.succ.inj h).symm hti])
        (fun hm ↦ absurd (Finset.mem_range.mpr hi_pred) hm),
      quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hi1_lt, ite_eq_left_iff.mpr (by simp)]
  · split_ifs with hdvd
    · rcases hdvd with ⟨r, hr⟩; have hr_s : r < s := Nat.lt_of_mul_lt_mul_left (hr ▸ hi)
      rw [Finset.sum_eq_single r (fun t ht htr ↦ by
          rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _
            (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ht) hn),
            ite_eq_right_iff.mpr fun h ↦ absurd (Nat.eq_of_mul_eq_mul_left hn (h.symm.trans hr))
              htr])
          (fun hm ↦ absurd (Finset.mem_range.mpr hr_s) hm),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ (Nat.mul_lt_mul_of_pos_left hr_s hn),
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim),
        show (i + 1) / n = r by rw [hr, Nat.mul_div_right _ hn]]
    · exact Finset.sum_eq_zero fun r hr ↦ by
        rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _
          (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hn),
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨r, h⟩ hdvd]

/-- Explicit expansion of `(gen (centralSkewPoly σ F_poly))⁻¹` when `F_poly.coeff 0 ≠ 0`. -/
lemma inv_gen_eq_sum [Finite L] {σ : L ≃ₐ[F] L} {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) :
    (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly) =
      ∑ r ∈ Finset.Icc 1 F_poly.natDegree,
        baseHom (centralSkewPoly σ F_poly)
          (algebraMap F L (-(F_poly.coeff 0)⁻¹ * F_poly.coeff r)) *
          gen (centralSkewPoly σ F_poly) ^ (Module.finrank F L * r - 1) := by
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos; have _ : 0 < s := pos_natDeg hF_monic hF_irred
  let u := (isUnit_gen_skewQuotRing σ hF0).unit
  let q : SkewQuotRing σ F_poly := ∑ r ∈ Finset.Icc 1 s,
    baseHom f (algebraMap F L (-(F_poly.coeff 0)⁻¹ * F_poly.coeff r)) * gen f ^ (n * r - 1)
  have hmul : q * gen f = 1 := by
    have hf0 := congrArg (quotMk f) (centralSkewPoly_def σ F_poly)
    rw [quotMk_self, show Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), map_add, map_sum] at hf0
    simp only [mul_zero, pow_zero, mul_one, map_mul, map_pow, quotMk_C, quotMk_X] at hf0
    have hsum_eq : ∑ r ∈ Finset.Icc 1 s,
        baseHom f (algebraMap F L (F_poly.coeff r)) * gen f ^ (n * r) =
        -baseHom f (algebraMap F L (F_poly.coeff 0)) := eq_neg_of_add_eq_zero_right hf0.symm
    have hq_eq : q * gen f = -baseHom f (algebraMap F L (F_poly.coeff 0)⁻¹) *
        ∑ r ∈ Finset.Icc 1 s, baseHom f (algebraMap F L (F_poly.coeff r)) * gen f ^ (n * r) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hn (Finset.mem_Icc.mp hr).1),
        ← mul_assoc]; congr 1
      rw [neg_mul, map_neg, map_mul, map_neg, map_mul, neg_mul]
    rw [hq_eq, hsum_eq, mul_neg, neg_mul, neg_neg, ← map_mul, ← map_mul, inv_mul_cancel₀ hF0,
      map_one, map_one]
  calc (↑u⁻¹ : SkewQuotRing σ F_poly) = (q * gen f) * ↑u⁻¹ := by rw [hmul, one_mul]
    _ = q * (u.1 * ↑u⁻¹) := by rw [(isUnit_gen_skewQuotRing σ hF0).unit_spec, mul_assoc]
    _ = q := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Coefficient formula for `baseHom _ c * (gen _)⁻¹` in `SkewQuotRing`. -/
lemma quotCoeff_baseHom_mul_inv_gen [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) (hF0 : F_poly.coeff 0 ≠ 0) (c : L) {i : ℕ}
    (hi : i < Module.finrank F L * F_poly.natDegree) :
    quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) c *
      (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly)) i =
      if Module.finrank F L ∣ (i + 1) then
        c * algebraMap F L (-(F_poly.coeff 0)⁻¹ * F_poly.coeff ((i + 1) / Module.finrank F L))
      else 0 := by
  classical
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hn : 0 < n := Module.finrank_pos
  rw [inv_gen_eq_sum hF_monic hF_irred hF0, Finset.mul_sum, quotCoeff_sum_loc]
  split_ifs with hdvd
  · rcases hdvd with ⟨r, hr⟩
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hr; exact Nat.succ_ne_zero i hr
    have hrs : r ≤ s := Nat.le_of_mul_le_mul_left (hr ▸ Nat.succ_le_of_lt hi) hn
    have hnr1 : n * r - 1 + 1 = n * r := Nat.sub_add_cancel (Nat.mul_pos hn hr1)
    have hnrs : n * r - 1 < n * s :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos hn hr1) one_pos) (Nat.mul_le_mul_left n hrs)
    rw [Finset.sum_eq_single r (fun t ht htr ↦ by
        have hnt1 : n * t - 1 + 1 = n * t :=
          Nat.sub_add_cancel (Nat.mul_pos hn (Finset.mem_Icc.mp ht).1)
        have hnts : n * t - 1 < n * s := lt_of_lt_of_le
          (Nat.sub_lt (Nat.mul_pos hn (Finset.mem_Icc.mp ht).1) one_pos)
          (Nat.mul_le_mul_left n (Finset.mem_Icc.mp ht).2)
        rw [← mul_assoc, ← map_mul, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hnts,
          ite_eq_right_iff.mpr fun h ↦ absurd (Nat.eq_of_mul_eq_mul_left hn
            ((show n * t = i + 1 from hnt1 ▸ congrArg (· + 1) h.symm).trans hr)) htr])
        (fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, hrs⟩) hm),
      ← mul_assoc, ← map_mul, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hnrs,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.succ.inj (hr.trans hnr1.symm)) h),
      show (i + 1) / n = r by rw [hr, Nat.mul_div_right _ hn], map_mul]
  · exact Finset.sum_eq_zero fun r hr ↦ by
      have hnr1 : n * r - 1 + 1 = n * r :=
        Nat.sub_add_cancel (Nat.mul_pos hn (Finset.mem_Icc.mp hr).1)
      have hnrs : n * r - 1 < n * s := lt_of_lt_of_le
        (Nat.sub_lt (Nat.mul_pos hn (Finset.mem_Icc.mp hr).1) one_pos)
        (Nat.mul_le_mul_left n (Finset.mem_Icc.mp hr).2)
      rw [← mul_assoc, ← map_mul, quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred _ hnrs,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨r, hnr1 ▸ congrArg (· + 1) h⟩ hdvd]

/-- Commutation of `gen⁻¹` against `baseHom`. -/
lemma inv_gen_mul_baseHom [Finite L] {σ : L ≃ₐ[F] L} {F_poly : Polynomial F}
    (hF0 : F_poly.coeff 0 ≠ 0) (α : L) :
    (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly) *
        baseHom (centralSkewPoly σ F_poly) α =
      baseHom (centralSkewPoly σ F_poly) (σ.symm α) *
        ↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ := by
  simpa only [pow_one] using inv_gen_pow_mul_baseHom (isUnit_gen_skewQuotRing σ hF0).unit
    (isUnit_gen_skewQuotRing σ hF0).unit_spec 1 α

/-- Elements commuting with all `baseHom _ α` are supported on indices divisible by `[L : F]`. -/
lemma dvd_finrank_of_comm_baseHom [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) {z : SkewQuotRing σ F_poly}
    (hcomm : ∀ α : L, z * baseHom (centralSkewPoly σ F_poly) α =
      baseHom (centralSkewPoly σ F_poly) α * z) (i : ℕ) :
    ¬ Module.finrank F L ∣ i → quotCoeff hσ hF_monic z i = 0 := by
  intro hndvd; by_contra hi0
  let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
  have hi_lt : i < n * s := by
    by_contra hge; exact hi0 (quotCoeff_eq_zero_of_le hσ hF_monic hF_irred z (not_lt.mp hge))
  have hord : orderOf σ = Module.finrank F L := by
    have h1 := Nat.card_zpowers σ; rw [hσ] at h1
    have h2 : Nat.card (L ≃ₐ[F] L) = orderOf σ := by
      simpa [Nat.card_univ, Subgroup.coe_top] using h1
    rw [IsGalois.card_aut_eq_finrank F L] at h2; exact h2.symm
  apply hndvd; rw [← hord, orderOf_dvd_iff_pow_eq_one]; ext α
  have heq := congrArg (fun x ↦ quotCoeff hσ hF_monic x i) (hcomm α)
  have hL : z * baseHom f α = ∑ j ∈ Finset.range (n * s),
      baseHom f (quotCoeff hσ hF_monic z j * (σ ^ j) α) * gen f ^ j := by
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_assoc, gen_pow_mul_baseHom, ← mul_assoc, ← map_mul]
  have hR : baseHom f α * z = ∑ j ∈ Finset.range (n * s),
      baseHom f (α * quotCoeff hσ hF_monic z j) * gen f ^ j := by
    conv_lhs => rw [eq_sum_baseHom_mul_gen_pow hσ hF_monic hF_irred z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← map_mul]
  rw [hL, hR, quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hi_lt,
    quotCoeff_sum_baseHom_mul_gen_pow hσ hF_monic _ hi_lt, mul_comm α] at heq
  exact mul_left_cancel₀ hi0 heq

/-- Reducing `baseHom f α * gen f ^ m` preserves index residue classes modulo `[L : F]`. -/
lemma quotCoeff_baseHom_mul_gen_pow_mod_ne [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly) :
    ∀ m (α : L) {j : ℕ}, j % Module.finrank F L ≠ m % Module.finrank F L →
      quotCoeff hσ hF_monic (baseHom (centralSkewPoly σ F_poly) α *
        gen (centralSkewPoly σ F_poly) ^ m) j = 0 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α j hmod
    let f := centralSkewPoly σ F_poly; let n := Module.finrank F L; let s := F_poly.natDegree
    by_cases hm : m < n * s
    · rw [quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred α hm j,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg (· % n) h) hmod]
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hm)
      have hn0 : 0 < n := Module.finrank_pos
      rw [pow_add, ← mul_assoc, gen_pow_finrank_mul_natDegree hF_monic, mul_neg, Finset.mul_sum,
        show quotCoeff hσ hF_monic (-_) j = -quotCoeff hσ hF_monic _ j from
          (quotCoeff_hom hσ hF_monic j).map_neg _,
        quotCoeff_sum_loc, neg_eq_zero, Finset.sum_eq_zero]
      intro t ht; have hts := Finset.mem_range.mp ht
      rw [mul_assoc (baseHom f α), ← mul_assoc (gen f ^ m'), gen_pow_mul_baseHom,
        show baseHom f α * (baseHom f ((σ ^ m') (algebraMap F L (F_poly.coeff t))) * gen f ^ m' *
            gen f ^ (n * t)) =
          baseHom f (α * (σ ^ m') (algebraMap F L (F_poly.coeff t))) * gen f ^ (m' + n * t) by
          rw [map_mul, mul_assoc (baseHom f _), ← pow_add, ← mul_assoc]]
      exact ih (m' + n * t) (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hts hn0) m') _
        (by simpa [n, Nat.add_mul_mod_self_left] using hmod)

/-- Elements commuting with `baseHom _ α` and `gen⁻¹` lie in `CenterSubalgebra σ F_poly`. -/
lemma mem_centerSubalgebra_of_comm_baseHom_and_inv_gen [Finite L] {σ : L ≃ₐ[F] L}
    {F_poly : Polynomial F} (hF0 : F_poly.coeff 0 ≠ 0) {z : SkewQuotRing σ F_poly}
    (hcommL : ∀ α : L, z * baseHom (centralSkewPoly σ F_poly) α =
      baseHom (centralSkewPoly σ F_poly) α * z)
    (hcommX : z * (↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ : SkewQuotRing σ F_poly) =
      ↑(isUnit_gen_skewQuotRing σ hF0).unit⁻¹ * z) : z ∈ CenterSubalgebra σ F_poly := by
  let f := centralSkewPoly σ F_poly; let u := (isUnit_gen_skewQuotRing σ hF0).unit
  have hu : u.1 = gen f := (isUnit_gen_skewQuotRing σ hF0).unit_spec
  have hX : z * gen f = gen f * z := by
    calc z * gen f = (u.1 * ↑u⁻¹) * (z * u.1) := by
          rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = u.1 * (↑u⁻¹ * z) * u.1 := by simp only [mul_assoc]
      _ = u.1 * (z * ↑u⁻¹) * u.1 := by rw [hcommX]
      _ = gen f * z := by
          rw [← mul_assoc u.1 z ↑u⁻¹, mul_assoc (u.1 * z) ↑u⁻¹ u.1, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, mul_one, hu]
  rw [Subalgebra.mem_center_iff]; intro y; obtain ⟨p, rfl⟩ := quotMk_surjective f y
  induction p using induction_on_mul with
  | C α => exact quotMk_C f α ▸ (hcommL α).symm
  | X => exact quotMk_X f ▸ hX.symm
  | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
  | mul p q hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]

/-- Monomials `baseHom _ α * gen _ ^ i` (`1 ≤ i < s * k`) lie in `sheekeyCode`. -/
lemma baseHom_mul_gen_pow_mem_sheekeyCode {σ : L ≃ₐ[F] L} (F_poly : Polynomial F)
    {k i : ℕ} (hi1 : 1 ≤ i) (hi : i < F_poly.natDegree * k) (α η : L) (ρ : L ≃+* L) :
    baseHom (centralSkewPoly σ F_poly) α * gen (centralSkewPoly σ F_poly) ^ i ∈
      sheekeyCode σ F_poly k η ρ := by
  rw [mem_sheekeyCode_def]; refine ⟨fun j ↦ if j = i then α else 0, ?_⟩
  have hi0 : i ≠ 0 := by omega
  simp only [hi0.symm, ↓reduceIte, map_zero, mul_zero, zero_mul, zero_add, add_zero]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, map_zero, zero_mul])
      (fun hm ↦ absurd (Finset.mem_Ico.mpr ⟨hi1, hi⟩) hm),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), map_mul, map_pow, quotMk_C, quotMk_X]

/-- When `1 < s * k`, `gen (centralSkewPoly σ F_poly)` belongs to `sheekeyCode`. -/
lemma gen_mem_sheekeyCode {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) {k : ℕ}
    (hsk : 1 < F_poly.natDegree * k) (η : L) (ρ : L ≃+* L) :
    gen (centralSkewPoly σ F_poly) ∈ sheekeyCode σ F_poly k η ρ := by
  simpa only [map_one, one_mul, pow_one] using
    baseHom_mul_gen_pow_mem_sheekeyCode (σ := σ) F_poly le_rfl hsk 1 η ρ

/-- When `η = 0`, every scalar `baseHom _ α` belongs to `sheekeyCode`. -/
lemma baseHom_mem_sheekeyCode_zero {σ : L ≃ₐ[F] L} (F_poly : Polynomial F) (k : ℕ)
    (ρ : L ≃+* L) (α : L) :
    baseHom (centralSkewPoly σ F_poly) α ∈ sheekeyCode σ F_poly k 0 ρ := by
  rw [mem_sheekeyCode_def]; refine ⟨fun i ↦ if i = 0 then α else 0, ?_⟩
  have hsum : ∑ i ∈ Finset.Ico 1 (F_poly.natDegree * k),
      C (if i = 0 then α else 0) * (X : SkewRing σ) ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Ico.mp hi).1; omega,
      map_zero, zero_mul]
  simp only [↓reduceIte, hsum, zero_mul, map_zero, add_zero, quotMk_C]

/-- Transfers a matrix subring whose elements are images of `baseHom _ c` (`c ∈ R`) to `R`. -/
lemma subring_map_baseHom_ringEquiv {E : Type*} [Field E] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M : SkewQuotRing σ F_poly ≃+* Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E)
    (T : Subring (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E)) (R : Subring L)
    (hT : ∀ A, A ∈ T ↔ ∃ c ∈ R, M (baseHom (centralSkewPoly σ F_poly) c) = A) :
    Nonempty (T ≃+* R) := by
  let _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; let f := centralSkewPoly σ F_poly
  let φ : R →+* T := (M.toRingHom.comp ((baseHom f).comp R.subtype)).codRestrict T
    (fun c ↦ (hT _).mpr ⟨c.1, c.2, rfl⟩)
  let e : R ≃+* T := RingEquiv.ofBijective φ
    ⟨fun _ _ h ↦ Subtype.ext (RingHom.injective (baseHom f) (M.injective (Subtype.ext_iff.mp h))),
     fun A ↦ by obtain ⟨c, hc, hce⟩ := (hT A.1).mp A.2; exact ⟨⟨c, hc⟩, Subtype.ext hce⟩⟩
  exact ⟨e.symm⟩

/-- Transfers a left-multiplier characterization to `leftIdealiser (S.map M) ≃+* R`. -/
lemma leftIdealiser_map_ringEquiv {E : Type*} [Field E] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M : SkewQuotRing σ F_poly ≃+* Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E)
    (S : AddSubgroup (SkewQuotRing σ F_poly)) (R : Subring L)
    (hR : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S, u * a ∈ S) ↔ ∃ c ∈ R, u = baseHom (centralSkewPoly σ F_poly) c) :
    Nonempty (leftIdealiser (S.map M.toAddMonoidHom) ≃+* R) :=
  subring_map_baseHom_ringEquiv hσ hF_monic hF_irred M _ R fun A ↦ by
    rw [mem_leftIdealiser_iff]
    have h1 : (∀ X ∈ S.map M.toAddMonoidHom, A * X ∈ S.map M.toAddMonoidHom) ↔
        ∀ a ∈ S, M.symm A * a ∈ S := by
      simp only [AddSubgroup.mem_map]
      refine ⟨fun h a ha ↦ ?_, fun h _ ⟨a, ha, haX⟩ ↦ ⟨M.symm A * a, h a ha, by
        rw [← haX]; change M (M.symm A * a) = A * M a; rw [map_mul, M.apply_symm_apply]⟩⟩
      obtain ⟨b, hb, hba⟩ := h (M a) ⟨a, ha, rfl⟩
      exact (show M.symm A * a = b from
        M.injective (by rw [map_mul, M.apply_symm_apply]; exact hba.symm)) ▸ hb
    rw [h1, hR (M.symm A)]
    exact ⟨fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, by rw [← hce, M.apply_symm_apply]⟩,
      fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, by rw [← hce, M.symm_apply_apply]⟩⟩

/-- Transfers a right-multiplier characterization to `rightIdealiser (S.map M) ≃+* R`. -/
lemma rightIdealiser_map_ringEquiv {E : Type*} [Field E] [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M : SkewQuotRing σ F_poly ≃+* Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E)
    (S : AddSubgroup (SkewQuotRing σ F_poly)) (R : Subring L)
    (hR : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S, a * u ∈ S) ↔ ∃ c ∈ R, u = baseHom (centralSkewPoly σ F_poly) c) :
    Nonempty (rightIdealiser (S.map M.toAddMonoidHom) ≃+* R) :=
  subring_map_baseHom_ringEquiv hσ hF_monic hF_irred M _ R fun A ↦ by
    rw [mem_rightIdealiser_iff]
    have h1 : (∀ X ∈ S.map M.toAddMonoidHom, X * A ∈ S.map M.toAddMonoidHom) ↔
        ∀ a ∈ S, a * M.symm A ∈ S := by
      simp only [AddSubgroup.mem_map]
      refine ⟨fun h a ha ↦ ?_, fun h _ ⟨a, ha, haX⟩ ↦ ⟨a * M.symm A, h a ha, by
        rw [← haX]; change M (a * M.symm A) = M a * A; rw [map_mul, M.apply_symm_apply]⟩⟩
      obtain ⟨b, hb, hba⟩ := h (M a) ⟨a, ha, rfl⟩
      exact (show a * M.symm A = b from
        M.injective (by rw [map_mul, M.apply_symm_apply]; exact hba.symm)) ▸ hb
    rw [h1, hR (M.symm A)]
    exact ⟨fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, by rw [← hce, M.apply_symm_apply]⟩,
      fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, by rw [← hce, M.symm_apply_apply]⟩⟩

/-- Elements of `CenterSubalgebra σ F_poly` map to scalar matrices commuting with all matrices. -/
lemma centerSubalgebra_comm [Finite L] {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤)
    {F_poly : Polynomial F} (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (e : CenterSubalgebra σ F_poly)
    (X : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly)) :
    M_RF e.1 * X = X * M_RF e.1 := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let _ : Field (CenterSubalgebra σ F_poly) := fieldCenterSubalgebra hσ hF_monic hF_irred
  have hc := M_RF.commutes e
  change M_RF (algebraMap (CenterSubalgebra σ F_poly) (SkewQuotRing σ F_poly) e) * X =
    X * M_RF (algebraMap (CenterSubalgebra σ F_poly) (SkewQuotRing σ F_poly) e)
  rw [hc, Algebra.commutes]

/-- For an MRD matrix code `C₁` with `minRankDist C₁ < [L : F]`, `centraliser C₁` is `M_RF '' E`. -/
lemma centraliser_eq_range_of_isMRD_lt [Finite L]
    {σ : L ≃ₐ[F] L} (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F}
    (hF_monic : F_poly.Monic) (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C₁ : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hMRD : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      have _ := finite_skewQuotRing hσ hF_monic
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      have _ : Finite (CenterSubalgebra σ F_poly) := Subtype.finite
      let _ := Fintype.ofFinite (CenterSubalgebra σ F_poly)
      IsMRDCode (C₁ : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))))
    (hd_lt : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      minRankDist (C₁ : Set (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly))) < Module.finrank F L)
    (A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
      (CenterSubalgebra σ F_poly)) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    A ∈ centraliser C₁ ↔ ∃ e : CenterSubalgebra σ F_poly, M_RF e.1 = A := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred; have _ := finite_skewQuotRing hσ hF_monic
  let E := CenterSubalgebra σ F_poly; let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
  have _ : Finite E := Subtype.finite; let _ := Fintype.ofFinite E
  refine ⟨fun hA ↦ ?_, fun ⟨e, h⟩ X _ ↦ h ▸ centerSubalgebra_comm hσ hF_monic hF_irred M_RF e X⟩
  have he := centraliserAlgEquivOfIsMRD hMRD hd_lt
  have _ : FiniteDimensional E (centraliser C₁) := he.symm.toLinearEquiv.finiteDimensional
  have hsurj : Function.Surjective (Algebra.ofId E (centraliser C₁)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.toLinearEquiv.finrank_eq.symm).mp
      (show Function.Injective (Algebra.ofId E (centraliser C₁)).toLinearMap from
        centraliser_contains_field Module.finrank_pos C₁)
  obtain ⟨e, he_eq⟩ := hsurj ⟨A, hA⟩
  refine ⟨e, ?_⟩; have hmat := congrArg Subtype.val he_eq
  change algebraMap E (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E) e = A at hmat
  rwa [← M_RF.commutes e] at hmat

/-- Identifies `centraliser C₁` with `CenterSubalgebra σ F_poly` from its range description. -/
lemma centraliser_ringEquiv_center [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C₁ : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (hCen : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      ∀ A, A ∈ centraliser C₁ ↔ ∃ z : CenterSubalgebra σ F_poly, M_RF z.1 = A) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    Nonempty (centraliser C₁ ≃+* CenterSubalgebra σ F_poly) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let E := CenterSubalgebra σ F_poly; let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
  let φ : E →+* centraliser C₁ := (M_RF.toRingHom.comp E.val).codRestrict (centraliser C₁)
    (fun z ↦ (hCen _).mpr ⟨z, rfl⟩)
  exact ⟨(RingEquiv.ofBijective φ ⟨fun _ _ h ↦ Subtype.ext (M_RF.injective (Subtype.ext_iff.mp h)),
    fun A ↦ by obtain ⟨z, hz⟩ := (hCen A.1).mp A.2; exact ⟨z, Subtype.ext hz⟩⟩).symm⟩

/-- Identifies `codeCentre C₁` with `R.comap (algebraMap F L)`. -/
lemma codeCentre_ringEquiv_of_subring [Finite L] {σ : L ≃ₐ[F] L}
    (hσ : Subgroup.zpowers σ = ⊤) {F_poly : Polynomial F} (hF_monic : F_poly.Monic)
    (hF_irred : Irreducible F_poly)
    (M_RF : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      SkewQuotRing σ F_poly ≃ₐ[CenterSubalgebra σ F_poly] Matrix (Fin (Module.finrank F L))
        (Fin (Module.finrank F L)) (CenterSubalgebra σ F_poly))
    (C₁ : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      AddSubgroup (Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L))
        (CenterSubalgebra σ F_poly)))
    (S : AddSubgroup (SkewQuotRing σ F_poly)) (R : Subring L)
    (hL : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      ∀ A, A ∈ leftIdealiser C₁ ↔ ∀ a ∈ S, M_RF.symm A * a ∈ S)
    (hR : ∀ u : SkewQuotRing σ F_poly,
      (∀ a ∈ S, u * a ∈ S) ↔ ∃ c ∈ R, u = baseHom (centralSkewPoly σ F_poly) c)
    (hCen : have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
      let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
      ∀ A, A ∈ centraliser C₁ ↔ ∃ z : CenterSubalgebra σ F_poly, M_RF z.1 = A) :
    have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
    let _ := fieldCenterSubalgebra hσ hF_monic hF_irred
    Nonempty (codeCentre C₁ ≃+* R.comap (algebraMap F L)) := by
  have _ := nontrivial_skewQuotRing hσ hF_monic hF_irred
  let E := CenterSubalgebra σ F_poly; let _ : Field E := fieldCenterSubalgebra hσ hF_monic hF_irred
  let f := centralSkewPoly σ F_poly; let R_F : Subring F := R.comap (algebraMap F L)
  have hpos : 0 < Module.finrank F L * F_poly.natDegree :=
    Nat.mul_pos Module.finrank_pos (pos_natDeg hF_monic hF_irred)
  have hmem_iff : ∀ A : Matrix (Fin (Module.finrank F L)) (Fin (Module.finrank F L)) E,
      A ∈ codeCentre C₁ ↔ ∃ x : R_F, M_RF (baseHom f (algebraMap F L x.1)) = A := fun A ↦ by
    rw [mem_codeCentre_iff, hL A, hR (M_RF.symm A), hCen A]
    constructor
    · rintro ⟨⟨c, hcR, hcu⟩, ⟨z, rfl⟩⟩; rw [M_RF.symm_apply_apply] at hcu
      have h0 := ((mem_centerSubalgebra_iff hσ hF_monic hF_irred _).mp (hcu ▸ z.2) 0).1
      rw [← mul_one (baseHom f c), ← pow_zero (gen f),
        quotCoeff_baseHom_mul_gen_pow hσ hF_monic hF_irred c hpos 0,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h0
      obtain ⟨x, rfl⟩ := h0; exact ⟨⟨x, hcR⟩, by rw [hcu]⟩
    · rintro ⟨⟨x, hxR⟩, rfl⟩
      refine ⟨⟨algebraMap F L x, hxR, M_RF.symm_apply_apply _⟩,
        ⟨⟨baseHom f (algebraMap F L x), ?_⟩, rfl⟩⟩
      rw [← algebraMap_skewQuotRing_eq]; exact Subalgebra.algebraMap_mem _ x
  let φ : R_F →+* codeCentre C₁ :=
    (M_RF.toRingHom.comp ((baseHom f).comp ((algebraMap F L).comp R_F.subtype))).codRestrict
      (codeCentre C₁) (fun x ↦ (hmem_iff _).mpr ⟨x, rfl⟩)
  exact ⟨(RingEquiv.ofBijective φ ⟨fun _ _ hab ↦ Subtype.ext ((algebraMap F L).injective
      (RingHom.injective (baseHom f) (M_RF.injective (Subtype.ext_iff.mp hab)))),
    fun A ↦ by obtain ⟨x, hx⟩ := (hmem_iff A.1).mp A.2; exact ⟨x, Subtype.ext hx⟩⟩).symm⟩

end SkewHelpers

end Papers.arxiv_2511_05084
