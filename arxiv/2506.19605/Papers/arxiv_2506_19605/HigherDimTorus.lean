module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19605.DeBruijnStrip
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Generalizations to Higher Dimensions: De Bruijn N-Tori

Formalizes Section 6.2 of Ming Hsuan Kang and Yu Hsuan Hsieh, *De Bruijn Tori Without Zeros:
A Field-Theoretic Perspective* (`arXiv:2506.19605v1`): higher-dimensional De Bruijn $N$-tori
for pairwise coprime dimension factorizations $p^n - 1 = \prod_{k=1}^N P_k$, bijective element
correspondence, and the $N$-torus sampling-pattern characterization.

## Main declarations

* `nTorusHat`, `nTorusHat_mul_eq_prod`, `nTorusShift`, `nTorusShiftEquiv`,
  `bijective_nTorusShift`, `deBruijnNTorusElem`, `deBruijnNTorus`.
* `pos_of_prod_eq_card_sub_one`, `pow_nTorusHat_pow_eq_one`, `orderOf_pow_nTorusHat`,
  `deBruijnNTorusElem_nTorusShift`, `injective_deBruijnNTorusElem`,
  `bijective_deBruijnNTorusElem`, `deBruijnNTorusElemEquiv`.
* `nTorusValuePattern`, `nTorusPatternElem`, `IsNTorusLinearlyIndependentPattern`,
  `IsNTorusBasisPattern`, `IsNTorusSamplingPattern`, `nTorusSamplingCoordMap`,
  `isNTorusSamplingPattern_iff_isNTorusBasisPattern`, `nTorus_three_dim_witness`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`),
  Section 6.2 (lines 747--763).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19605

/-! ### 1. De Bruijn N-Torus Construction and Bijection (Section 6.2) -/

section NTorus

/-- Complementary dimension product $\hat{P}_k = \prod_{i \ne k} P_i$. -/
def nTorusHat {N : ℕ} (P : Fin N → ℕ) (k : Fin N) : ℕ :=
  ∏ i ∈ Finset.univ.erase k, P i
theorem nTorusHat_def {N : ℕ} (P : Fin N → ℕ) :
    nTorusHat P = fun k ↦ ∏ i ∈ Finset.univ.erase k, P i := by rfl
@[simp, grind =] theorem nTorusHat_apply {N : ℕ} (P : Fin N → ℕ) (k : Fin N) :
    nTorusHat P k = ∏ i ∈ Finset.univ.erase k, P i := by rfl

/-- `P k * nTorusHat P k` equals the full product `∏ i, P i`. -/
theorem nTorusHat_mul_eq_prod {N : ℕ} (P : Fin N → ℕ) (k : Fin N) :
    P k * nTorusHat P k = ∏ i : Fin N, P i := by
  rw [nTorusHat_apply]; exact Finset.mul_prod_erase Finset.univ P (Finset.mem_univ k)
/-- `nTorusHat P k` divides `∏ i, P i`. -/
theorem nTorusHat_dvd_prod {N : ℕ} (P : Fin N → ℕ) (k : Fin N) :
    nTorusHat P k ∣ ∏ i : Fin N, P i :=
  ⟨P k, by rw [← nTorusHat_mul_eq_prod P k, mul_comm]⟩
/-- For `j ≠ k`, `P j` divides `nTorusHat P k`. -/
theorem dvd_nTorusHat_of_ne {N : ℕ} (P : Fin N → ℕ) {j k : Fin N} (hjk : j ≠ k) :
    P j ∣ nTorusHat P k :=
  Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
/-- Pairwise coprimality of `P` implies `Nat.Coprime (P k) (nTorusHat P k)`. -/
theorem coprime_nTorusHat {N : ℕ} {P : Fin N → ℕ}
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (k : Fin N) :
    Nat.Coprime (P k) (nTorusHat P k) := by
  rw [nTorusHat_apply]
  exact Nat.Coprime.prod_right fun i hi ↦ hcop (Finset.mem_erase.mp hi).1.symm

/-- Toroidal translation operator $T_a(i) = i + a$ on `∀ k : Fin N, ZMod (P k)`. -/
def nTorusShift {N : ℕ} (P : Fin N → ℕ) (a i : ∀ k : Fin N, ZMod (P k)) :
    ∀ k : Fin N, ZMod (P k) := i + a
theorem nTorusShift_def {N : ℕ} (P : Fin N → ℕ) (a : ∀ k : Fin N, ZMod (P k)) :
    nTorusShift P a = fun i ↦ i + a := by rfl
@[simp, grind =] theorem nTorusShift_apply {N : ℕ} (P : Fin N → ℕ)
    (a i : ∀ k : Fin N, ZMod (P k)) : nTorusShift P a i = i + a := by rfl
/-- Shifting an $N$-torus coordinate by `0` is the identity. -/
theorem nTorusShift_zero {N : ℕ} (P : Fin N → ℕ) (i : ∀ k : Fin N, ZMod (P k)) :
    nTorusShift P 0 i = i := add_zero i
/-- Composing two $N$-torus translations adds their shift vectors. -/
theorem nTorusShift_nTorusShift {N : ℕ} (P : Fin N → ℕ) (a₁ a₂ i : ∀ k : Fin N, ZMod (P k)) :
    nTorusShift P a₁ (nTorusShift P a₂ i) = nTorusShift P (a₁ + a₂) i := by
  simp [add_assoc, add_comm a₁ a₂]

/-- Bundled permutation of `∀ k : Fin N, ZMod (P k)` given by `nTorusShift P a`. -/
def nTorusShiftEquiv {N : ℕ} (P : Fin N → ℕ) (a : ∀ k : Fin N, ZMod (P k)) :
    (∀ k : Fin N, ZMod (P k)) ≃ (∀ k : Fin N, ZMod (P k)) where
  toFun := nTorusShift P a
  invFun := nTorusShift P (-a)
  left_inv i := by simp
  right_inv i := by simp
theorem nTorusShiftEquiv_def {N : ℕ} (P : Fin N → ℕ) (a : ∀ k : Fin N, ZMod (P k)) :
    ⇑(nTorusShiftEquiv P a) = nTorusShift P a := by rfl
@[simp, grind =] theorem nTorusShiftEquiv_apply {N : ℕ} (P : Fin N → ℕ)
    (a i : ∀ k : Fin N, ZMod (P k)) : nTorusShiftEquiv P a i = i + a := by rfl
@[simp, grind =] theorem nTorusShiftEquiv_symm_apply {N : ℕ} (P : Fin N → ℕ)
    (a i : ∀ k : Fin N, ZMod (P k)) : (nTorusShiftEquiv P a).symm i = i + -a := by rfl
/-- Every $N$-torus translation `nTorusShift P a` is a bijection. -/
theorem bijective_nTorusShift {N : ℕ} (P : Fin N → ℕ) (a : ∀ k : Fin N, ZMod (P k)) :
    Function.Bijective (nTorusShift P a) :=
  (nTorusShiftEquiv P a).bijective

/-- Toroidal tensor $A_{i_1, \dots, i_N} = \prod_{k=1}^N \beta_k^{i_k}$ in `E`. -/
def deBruijnNTorusElem {N : ℕ} {E : Type*} [CommMonoid E] (P : Fin N → ℕ)
    (β : Fin N → E) (i : ∀ k : Fin N, ZMod (P k)) : E :=
  ∏ k : Fin N, β k ^ (i k).val
theorem deBruijnNTorusElem_def {N : ℕ} {E : Type*} [CommMonoid E] (P : Fin N → ℕ)
    (β : Fin N → E) :
    deBruijnNTorusElem P β = fun i ↦ ∏ k : Fin N, β k ^ (i k).val := by rfl
@[simp, grind =] theorem deBruijnNTorusElem_apply {N : ℕ} {E : Type*} [CommMonoid E]
    (P : Fin N → ℕ) (β : Fin N → E) (i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElem P β i = ∏ k : Fin N, β k ^ (i k).val := by rfl
/-- At the origin `0`, `deBruijnNTorusElem P β 0 = 1`. -/
theorem deBruijnNTorusElem_zero {N : ℕ} {E : Type*} [CommMonoid E] (P : Fin N → ℕ)
    (β : Fin N → E) : deBruijnNTorusElem P β 0 = 1 := by simp

private lemma pow_zmod_val_add_n {E : Type*} [Monoid E] {n : ℕ} [NeZero n] {x : E}
    (hx : x ^ n = 1) (i a : ZMod n) : x ^ (i + a).val = x ^ i.val * x ^ a.val := by
  rw [ZMod.val_add, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod (i.val + a.val) n]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]
/-- Multiplicative translation law for `deBruijnNTorusElem` when `∀ k, β k ^ P k = 1`. -/
theorem deBruijnNTorusElem_nTorusShift_of_pow_eq_one {N : ℕ} {E : Type*} [CommMonoid E]
    {P : Fin N → ℕ} [∀ k, NeZero (P k)] {β : Fin N → E} (hβ : ∀ k, β k ^ P k = 1)
    (a i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElem P β (nTorusShift P a i) =
      deBruijnNTorusElem P β i * deBruijnNTorusElem P β a := by
  simp only [deBruijnNTorusElem_apply, nTorusShift_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ pow_zmod_val_add_n (hβ k) (i k) (a k)

/-- Algebraic De Bruijn $N$-torus $B_{i_1, \dots, i_N} = \psi(A_{i_1, \dots, i_N})$ over `F`. -/
def deBruijnNTorus {N : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E] (P : Fin N → ℕ)
    (ψ : E →ₗ[F] F) (β : Fin N → E) (i : ∀ k : Fin N, ZMod (P k)) : F :=
  ψ (deBruijnNTorusElem P β i)
theorem deBruijnNTorus_def {N : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : Fin N → ℕ) (ψ : E →ₗ[F] F) (β : Fin N → E) :
    deBruijnNTorus P ψ β = fun i ↦ ψ (deBruijnNTorusElem P β i) := by rfl
@[simp, grind =] theorem deBruijnNTorus_apply {N : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] (P : Fin N → ℕ) (ψ : E →ₗ[F] F) (β : Fin N → E)
    (i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorus P ψ β i = ψ (deBruijnNTorusElem P β i) := by rfl

section PrimitiveNTorus
variable {E : Type*} [Field E] [Finite E]

variable (E) in
/-- Every factor `P k` in `(∏ k, P k) = Nat.card E - 1` is positive. -/
theorem pos_of_prod_eq_card_sub_one {N : ℕ} {P : Fin N → ℕ}
    (hprod : (∏ k : Fin N, P k) = Nat.card E - 1) (k : Fin N) : 0 < P k := by
  have hpos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [← hprod] at hpos
  exact Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem P (Finset.mem_univ k)) hpos
variable (E) in
/-- Every complementary product `nTorusHat P k` in `(∏ k, P k) = Nat.card E - 1` is positive. -/
theorem nTorusHat_pos {N : ℕ} {P : Fin N → ℕ}
    (hprod : (∏ k : Fin N, P k) = Nat.card E - 1) (k : Fin N) : 0 < nTorusHat P k := by
  have hpos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [← hprod] at hpos
  exact Nat.pos_of_dvd_of_pos (nTorusHat_dvd_prod P k) hpos
/-- For `hα : IsPrimitiveElement E α` and `(∏ k, P k) = Nat.card E - 1`,
`(α ^ nTorusHat P k) ^ P k = 1`. -/
theorem pow_nTorusHat_pow_eq_one {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (k : Fin N) : (α ^ nTorusHat P k) ^ P k = 1 := by
  rw [← pow_mul, mul_comm, nTorusHat_mul_eq_prod P k, hprod, hα.pow_card_sub_one]
/-- The generator `β_k = α ^ nTorusHat P k` has multiplicative order `P k`. -/
theorem orderOf_pow_nTorusHat {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (k : Fin N) : orderOf (α ^ nTorusHat P k) = P k := by
  have hhat : 0 < nTorusHat P k := nTorusHat_pos E hprod k
  rw [orderOf_pow' α hhat.ne', isPrimitiveElement_iff_orderOf_eq.mp hα, ← hprod,
    ← nTorusHat_mul_eq_prod P k, Nat.gcd_eq_right (dvd_mul_left (nTorusHat P k) (P k)),
    Nat.mul_div_cancel (P k) hhat]
/-- Translation law for `deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k)` under
`nTorusShift P a`. -/
theorem deBruijnNTorusElem_nTorusShift {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (a i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) (nTorusShift P a i) =
      deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i *
        deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) a := by
  have : ∀ k, NeZero (P k) := fun k ↦ ⟨(pos_of_prod_eq_card_sub_one E hprod k).ne'⟩
  exact deBruijnNTorusElem_nTorusShift_of_pow_eq_one
    (fun k ↦ pow_nTorusHat_pow_eq_one hα hprod k) a i
omit [Finite E] in
/-- For `β_k = α ^ nTorusHat P k`, `deBruijnNTorusElem` evaluates to a single power of `α`. -/
theorem deBruijnNTorusElem_pow_eq {N : ℕ} (P : Fin N → ℕ) (α : E)
    (i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i =
      α ^ (∑ k : Fin N, nTorusHat P k * (i k).val) := by
  rw [deBruijnNTorusElem_apply]
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
omit [Finite E] in
/-- Every entry `deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i` is nonzero. -/
theorem deBruijnNTorusElem_ne_zero {N : ℕ} (P : Fin N → ℕ) {α : E}
    (hα : IsPrimitiveElement E α) (i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i ≠ 0 := by
  rw [deBruijnNTorusElem_pow_eq]; exact pow_ne_zero _ hα.ne_zero

/-- When `(∏ k, P k) = Nat.card E - 1` and `P` is pairwise coprime, `deBruijnNTorusElem` with
`β_k = α ^ nTorusHat P k` is injective on `∀ k : Fin N, ZMod (P k)`. -/
theorem injective_deBruijnNTorusElem {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) :
    Function.Injective (deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k)) := by
  have : ∀ k, NeZero (P k) := fun k ↦ ⟨(pos_of_prod_eq_card_sub_one E hprod k).ne'⟩
  intro i j hij
  rw [deBruijnNTorusElem_pow_eq, deBruijnNTorusElem_pow_eq, hα.pow_eq_pow_iff_modeq, ← hprod]
    at hij
  funext k₀
  have hmod : (∑ k : Fin N, nTorusHat P k * (i k).val) ≡
      (∑ k : Fin N, nTorusHat P k * (j k).val) [MOD P k₀] :=
    hij.of_dvd (Finset.dvd_prod_of_mem P (Finset.mem_univ k₀))
  have hcast : ((∑ k : Fin N, nTorusHat P k * (i k).val : ℕ) : ZMod (P k₀)) =
      ((∑ k : Fin N, nTorusHat P k * (j k).val : ℕ) : ZMod (P k₀)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simp only [Nat.cast_sum, Nat.cast_mul] at hcast
  have hterm (f : ∀ k : Fin N, ZMod (P k)) :
      (∑ k : Fin N, (nTorusHat P k : ZMod (P k₀)) * ((f k).val : ZMod (P k₀))) =
        (nTorusHat P k₀ : ZMod (P k₀)) * ((f k₀).val : ZMod (P k₀)) := by
    refine Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)
    have hzero : (nTorusHat P k : ZMod (P k₀)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_nTorusHat_of_ne P hne.symm)
    rw [hzero, zero_mul]
  rw [hterm i, hterm j] at hcast
  have hunit : IsUnit (nTorusHat P k₀ : ZMod (P k₀)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (coprime_nTorusHat hcop k₀).symm
  simpa [ZMod.natCast_zmod_val] using hunit.mul_left_cancel hcast

/-- Bijectivity of `i ↦ ∏ k, (α ^ nTorusHat P k) ^ (i k).val` onto `{x : E // x ≠ 0}` when
`(∏ k, P k) = Nat.card E - 1` and `Pairwise (Function.onFun Nat.Coprime P)`. -/
theorem bijective_deBruijnNTorusElem {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) :
    Function.Bijective (fun i : ∀ k : Fin N, ZMod (P k) ↦
      (⟨deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i,
        deBruijnNTorusElem_ne_zero P hα i⟩ : {x : E // x ≠ 0})) := by
  have : ∀ k, NeZero (P k) := fun k ↦ ⟨(pos_of_prod_eq_card_sub_one E hprod k).ne'⟩
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun i₁ i₂ hij ↦ injective_deBruijnNTorusElem hα hprod hcop (Subtype.mk.inj hij), ?_⟩
  rw [Nat.card_pi]; simp_rw [Nat.card_zmod]
  rw [hprod, ← Nat.card_congr hα.finPowEquiv, Nat.card_fin]

/-- Explicit bijection `(∀ k : Fin N, ZMod (P k)) ≃ {x : E // x ≠ 0}` via
`deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k)`. -/
noncomputable def deBruijnNTorusElemEquiv {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) :
    (∀ k : Fin N, ZMod (P k)) ≃ {x : E // x ≠ 0} :=
  Equiv.ofBijective _ (bijective_deBruijnNTorusElem hα hprod hcop)
theorem deBruijnNTorusElemEquiv_def {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (i : ∀ k : Fin N, ZMod (P k)) :
    deBruijnNTorusElemEquiv hα hprod hcop i =
      ⟨deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i,
        deBruijnNTorusElem_ne_zero P hα i⟩ := by rfl
@[simp, grind =] theorem coe_deBruijnNTorusElemEquiv_apply {N : ℕ} {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) (i : ∀ k : Fin N, ZMod (P k)) :
    (deBruijnNTorusElemEquiv hα hprod hcop i : E) =
      deBruijnNTorusElem P (fun k ↦ α ^ nTorusHat P k) i := by rfl

end PrimitiveNTorus

/-! ### 2. N-Torus Sampling Pattern Characterization -/

section NTorusPatterns

/-- Value pattern $B|_{T_a(S)}$ of an $N$-torus `B` extracted at shift `a` along `S`. -/
def nTorusValuePattern {N : ℕ} {F : Type*} (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k)))
    (a : ∀ k : Fin N, ZMod (P k)) : ↑S → F :=
  fun i ↦ B (nTorusShift P a i.1)
theorem nTorusValuePattern_def {N : ℕ} {F : Type*} (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k)))
    (a : ∀ k : Fin N, ZMod (P k)) :
    nTorusValuePattern P B S a = fun i ↦ B (nTorusShift P a i.1) := by rfl
@[simp, grind =] theorem nTorusValuePattern_apply {N : ℕ} {F : Type*} (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k)))
    (a : ∀ k : Fin N, ZMod (P k)) (i : ↑S) :
    nTorusValuePattern P B S a i = B (nTorusShift P a i.1) := by rfl

/-- Ambient field elements $A|_S$ indexed by `↑S` in an $N$-torus. -/
def nTorusPatternElem {N : ℕ} {E : Type*} [CommMonoid E] (P : Fin N → ℕ)
    (β : Fin N → E) (S : Finset (∀ k : Fin N, ZMod (P k))) : ↑S → E :=
  fun i ↦ deBruijnNTorusElem P β i.1
theorem nTorusPatternElem_def {N : ℕ} {E : Type*} [CommMonoid E] (P : Fin N → ℕ)
    (β : Fin N → E) (S : Finset (∀ k : Fin N, ZMod (P k))) :
    nTorusPatternElem P β S = fun i ↦ deBruijnNTorusElem P β i.1 := by rfl
@[simp, grind =] theorem nTorusPatternElem_apply {N : ℕ} {E : Type*} [CommMonoid E]
    (P : Fin N → ℕ) (β : Fin N → E) (S : Finset (∀ k : Fin N, ZMod (P k))) (i : ↑S) :
    nTorusPatternElem P β S i = deBruijnNTorusElem P β i.1 := by rfl

section FieldNTorusPatterns
variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- `S` is `F`-linearly independent if `nTorusPatternElem P β S` is linearly independent. -/
def IsNTorusLinearlyIndependentPattern {N : ℕ} (P : Fin N → ℕ) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) : Prop :=
  LinearIndependent F (nTorusPatternElem P β S)
theorem isNTorusLinearlyIndependentPattern_def {N : ℕ} (P : Fin N → ℕ) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusLinearlyIndependentPattern F P β S =
      LinearIndependent F (nTorusPatternElem P β S) := by rfl
@[grind =] theorem isNTorusLinearlyIndependentPattern_iff {N : ℕ} (P : Fin N → ℕ)
    (β : Fin N → E) (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusLinearlyIndependentPattern F P β S ↔
      LinearIndependent F (nTorusPatternElem P β S) := by rfl

/-- `S` is an $N$-torus `F`-basis pattern if `nTorusPatternElem P β S` is `F`-linearly
independent and spans `E`. -/
def IsNTorusBasisPattern {N : ℕ} (P : Fin N → ℕ) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) : Prop :=
  IsNTorusLinearlyIndependentPattern F P β S ∧
    Submodule.span F (Set.range (nTorusPatternElem P β S)) = ⊤
theorem isNTorusBasisPattern_def {N : ℕ} (P : Fin N → ℕ) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusBasisPattern F P β S = (IsNTorusLinearlyIndependentPattern F P β S ∧
      Submodule.span F (Set.range (nTorusPatternElem P β S)) = ⊤) := by rfl
@[grind =] theorem isNTorusBasisPattern_iff {N : ℕ} (P : Fin N → ℕ) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusBasisPattern F P β S ↔ (IsNTorusLinearlyIndependentPattern F P β S ∧
      Submodule.span F (Set.range (nTorusPatternElem P β S)) = ⊤) := by rfl

end FieldNTorusPatterns

/-- A linearly independent $N$-torus pattern is an `F`-basis pattern iff
`S.card = Module.finrank F E`. -/
theorem isNTorusBasisPattern_iff_card_eq_finrank {N : ℕ} {F E : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] {P : Fin N → ℕ} {β : Fin N → E}
    {S : Finset (∀ k : Fin N, ZMod (P k))}
    (hli : IsNTorusLinearlyIndependentPattern F P β S) :
    IsNTorusBasisPattern F P β S ↔ S.card = Module.finrank F E := by
  have : Module.Finite F E := Module.Finite.of_finite
  refine ⟨fun h ↦ ?_, fun hcard ↦ ⟨hli, ?_⟩⟩
  · simpa using (Module.finrank_eq_card_basis (Module.Basis.mk h.1 h.2.ge)).symm
  · apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard]

/-- `S` is an $N$-torus sampling pattern for `B` if its shifted value patterns are nonzero,
pairwise distinct, and cover every nonzero vector in `↑S → F`. -/
def IsNTorusSamplingPattern {N : ℕ} {F : Type*} [Zero F] (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k))) : Prop :=
  (∀ a, nTorusValuePattern P B S a ≠ 0) ∧ Function.Injective (nTorusValuePattern P B S) ∧
    ∀ v : ↑S → F, v ≠ 0 → ∃ a : ∀ k : Fin N, ZMod (P k), nTorusValuePattern P B S a = v
theorem isNTorusSamplingPattern_def {N : ℕ} {F : Type*} [Zero F] (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusSamplingPattern P B S = ((∀ a, nTorusValuePattern P B S a ≠ 0) ∧
      Function.Injective (nTorusValuePattern P B S) ∧
      ∀ v : ↑S → F, v ≠ 0 → ∃ a : ∀ k : Fin N, ZMod (P k), nTorusValuePattern P B S a = v) := by
  rfl
@[grind =] theorem isNTorusSamplingPattern_iff {N : ℕ} {F : Type*} [Zero F] (P : Fin N → ℕ)
    (B : (∀ k : Fin N, ZMod (P k)) → F) (S : Finset (∀ k : Fin N, ZMod (P k))) :
    IsNTorusSamplingPattern P B S ↔ ((∀ a, nTorusValuePattern P B S a ≠ 0) ∧
      Function.Injective (nTorusValuePattern P B S) ∧
      ∀ v : ↑S → F, v ≠ 0 → ∃ a : ∀ k : Fin N, ZMod (P k), nTorusValuePattern P B S a = v) := by
  rfl

/-- Every nonzero tuple on `↑S` occurs at a unique $N$-torus shift of a sampling pattern. -/
theorem IsNTorusSamplingPattern.existsUnique {N : ℕ} {F : Type*} [Zero F] {P : Fin N → ℕ}
    {B : (∀ k : Fin N, ZMod (P k)) → F} {S : Finset (∀ k : Fin N, ZMod (P k))}
    (h : IsNTorusSamplingPattern P B S) {v : ↑S → F} (hv : v ≠ 0) :
    ∃! a : ∀ k : Fin N, ZMod (P k), nTorusValuePattern P B S a = v :=
  let ⟨_, hinj, hsurj⟩ := (isNTorusSamplingPattern_iff P B S).mp h
  let ⟨a, ha⟩ := hsurj v hv
  ⟨a, ha, fun _ ha' ↦ hinj (ha'.trans ha.symm)⟩

/-- `F`-linear sampling coordinate map $E \to (\uparrow S \to F)$ sending `z` to
`i ↦ ψ (deBruijnNTorusElem P β i.1 * z)`. -/
def nTorusSamplingCoordMap {N : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : Fin N → ℕ) (ψ : E →ₗ[F] F) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) : E →ₗ[F] (↑S → F) where
  toFun z i := ψ (deBruijnNTorusElem P β i.1 * z)
  map_add' z₁ z₂ := by ext i; simp [mul_add]
  map_smul' c z := by ext i; simp
theorem nTorusSamplingCoordMap_def {N : ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : Fin N → ℕ) (ψ : E →ₗ[F] F) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) (z : E) :
    nTorusSamplingCoordMap P ψ β S z = fun i ↦ ψ (deBruijnNTorusElem P β i.1 * z) := by rfl
@[simp, grind =] theorem nTorusSamplingCoordMap_apply {N : ℕ} {F E : Type*} [Field F]
    [Field E] [Algebra F E] (P : Fin N → ℕ) (ψ : E →ₗ[F] F) (β : Fin N → E)
    (S : Finset (∀ k : Fin N, ZMod (P k))) (z : E) (i : ↑S) :
    nTorusSamplingCoordMap P ψ β S z i = ψ (deBruijnNTorusElem P β i.1 * z) := by rfl

/-- Shifted value pattern of `deBruijnNTorus P ψ β` via `nTorusSamplingCoordMap`. -/
theorem nTorusValuePattern_deBruijnNTorus_eq {N : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] {P : Fin N → ℕ} [∀ k, NeZero (P k)] {β : Fin N → E}
    (hβ : ∀ k, β k ^ P k = 1) (ψ : E →ₗ[F] F) (S : Finset (∀ k : Fin N, ZMod (P k)))
    (a : ∀ k : Fin N, ZMod (P k)) :
    nTorusValuePattern P (deBruijnNTorus P ψ β) S a =
      nTorusSamplingCoordMap P ψ β S (deBruijnNTorusElem P β a) := by
  ext i
  rw [nTorusValuePattern_apply, deBruijnNTorus_apply,
    deBruijnNTorusElem_nTorusShift_of_pow_eq_one hβ, nTorusSamplingCoordMap_apply]

/-- `nTorusSamplingCoordMap P ψ β S` is bijective iff `S` is an $N$-torus `F`-basis pattern
when `ψ ≠ 0` and `S.card = Module.finrank F E`. -/
theorem bijective_nTorusSamplingCoordMap_iff_isNTorusBasisPattern {N : ℕ} {F E : Type*}
    [Field F] [Field E] [Finite E] [Algebra F E] {P : Fin N → ℕ} {ψ : E →ₗ[F] F}
    (hψ : ψ ≠ 0) (β : Fin N → E) {S : Finset (∀ k : Fin N, ZMod (P k))}
    (hcard : S.card = Module.finrank F E) :
    Function.Bijective (nTorusSamplingCoordMap P ψ β S) ↔ IsNTorusBasisPattern F P β S := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  refine ⟨fun hbij ↦ ?_, fun hB ↦ ?_⟩
  · let coord : ↑S → Module.Dual F E := fun i ↦
      ψ.comp (LinearMap.mulLeft F (nTorusPatternElem P β S i))
    have hcoord_li : LinearIndependent F coord := by
      rw [Fintype.linearIndependent_iff]; intro a ha i₀
      obtain ⟨z, hz⟩ := hbij.2 (Pi.single i₀ (1 : F))
      have h0 : (∑ i : ↑S, a i • coord i) z = 0 := by rw [ha]; rfl
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hce (i : ↑S) : a i * coord i z = a i * (Pi.single i₀ (1 : F) : ↑S → F) i :=
        congrArg (a i * ·) (congrFun hz i)
      simp_rw [hce] at h0
      rwa [Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [Pi.single_eq_of_ne hj]),
        Pi.single_eq_same, mul_one] at h0
    have hli : IsNTorusLinearlyIndependentPattern F P β S := by
      rw [isNTorusLinearlyIndependentPattern_iff, Fintype.linearIndependent_iff]; intro a ha
      refine (Fintype.linearIndependent_iff.mp hcoord_li) a (LinearMap.ext fun z ↦ ?_)
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, coord, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        nTorusPatternElem_apply]
      rw [show ∑ i : ↑S, a i * ψ (deBruijnNTorusElem P β i.1 * z) =
          ψ ((∑ i : ↑S, a i • nTorusPatternElem P β S i) * z) by
        rw [Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, map_smul, smul_eq_mul, nTorusPatternElem_apply],
        ha, zero_mul, map_zero]
    exact (isNTorusBasisPattern_iff_card_eq_finrank hli).mpr hcard
  · have hinj : Function.Injective (nTorusSamplingCoordMap P ψ β S) :=
      (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
        by_contra hz0
        have hvan : ∀ w ∈ Submodule.span F (Set.range (nTorusPatternElem P β S)),
            ψ (w * z) = 0 := fun w hw ↦
          Submodule.span_induction (p := fun w _ ↦ ψ (w * z) = 0)
            (by rintro _ ⟨i, rfl⟩; simpa using congrFun hz i) (by simp)
            (fun u v _ _ hu hv ↦ by rw [add_mul, map_add, hu, hv, add_zero])
            (fun c u _ hu ↦ by rw [smul_mul_assoc, map_smul, hu, smul_zero]) hw
        apply hψ; ext y
        simpa [inv_mul_cancel_right₀ hz0 y] using hvan (y * z⁻¹) (by rw [hB.2]; trivial)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard])).mp hinj⟩

/-- Higher-dimensional sampling-pattern characterization (Section 6.2): for the De Bruijn
$N$-torus `deBruijnNTorus P ψ (fun k ↦ α ^ nTorusHat P k)` with `ψ ≠ 0`, a pattern `S` of
cardinality `Module.finrank F E` is an $N$-torus sampling pattern iff it is an $N$-torus
`F`-basis pattern. -/
theorem isNTorusSamplingPattern_iff_isNTorusBasisPattern {N : ℕ} {F E : Type*} [Field F]
    [Field E] [Finite E] [Algebra F E] {P : Fin N → ℕ} {α : E}
    (hα : IsPrimitiveElement E α) (hprod : (∏ k : Fin N, P k) = Nat.card E - 1)
    (hcop : Pairwise (Function.onFun Nat.Coprime P)) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0)
    {S : Finset (∀ k : Fin N, ZMod (P k))} (hcard : S.card = Module.finrank F E) :
    IsNTorusSamplingPattern P (deBruijnNTorus P ψ (fun k ↦ α ^ nTorusHat P k)) S ↔
      IsNTorusBasisPattern F P (fun k ↦ α ^ nTorusHat P k) S := by
  have : ∀ k, NeZero (P k) := fun k ↦ ⟨(pos_of_prod_eq_card_sub_one E hprod k).ne'⟩
  let β : Fin N → E := fun k ↦ α ^ nTorusHat P k
  let Φ := nTorusSamplingCoordMap P ψ β S
  let e := deBruijnNTorusElemEquiv hα hprod hcop
  have hval (a : ∀ k : Fin N, ZMod (P k)) :
      nTorusValuePattern P (deBruijnNTorus P ψ β) S a = Φ (e a : E) := by
    rw [coe_deBruijnNTorusElemEquiv_apply]
    exact nTorusValuePattern_deBruijnNTorus_eq
      (fun k ↦ pow_nTorusHat_pow_eq_one hα hprod k) ψ S a
  rw [← bijective_nTorusSamplingCoordMap_iff_isNTorusBasisPattern hψ β hcard]
  refine ⟨fun hsamp ↦ ?_, fun hbij ↦ ⟨fun a ↦ ?_, fun a₁ a₂ ha ↦ ?_, fun v hv ↦ ?_⟩⟩
  · have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ by
      by_contra hx0; obtain ⟨a, ha⟩ := e.surjective ⟨x, hx0⟩
      exact (isNTorusSamplingPattern_iff _ _ _).mp hsamp |>.1 a
        (by rw [hval a, congrArg Subtype.val ha, hx])
    have : Module.Finite F E := Module.Finite.of_finite
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard])).mp hinj⟩
  · rw [hval a, Ne, map_eq_zero_iff Φ hbij.1]; exact (e a).2
  · rw [hval a₁, hval a₂] at ha; exact e.injective (Subtype.ext (hbij.1 ha))
  · obtain ⟨x, hx⟩ := hbij.2 v
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact hv hx.symm
    obtain ⟨a, ha⟩ := e.surjective ⟨x, hx0⟩
    exact ⟨a, by rw [hval a, congrArg Subtype.val ha, hx]⟩

/-- Intended-domain 3-torus non-vacuity witness: over `GaloisField 2 8`
(`2^8 - 1 = 255 = 3 * 5 * 17`), the pairwise coprime dimensions `P = ![3, 5, 17]` satisfy
`∏ k, P k = |E| - 1`, yield generators of orders `3`, `5`, and `17`, and admit an `8`-element
`ZMod 2`-sampling pattern on the `3 × 5 × 17` trace De Bruijn `3`-torus. -/
theorem nTorus_three_dim_witness :
    let P : Fin 3 → ℕ := ![3, 5, 17]
    ∃ α : GaloisField 2 8, IsPrimitiveElement (GaloisField 2 8) α ∧
      (∏ k : Fin 3, P k) = Nat.card (GaloisField 2 8) - 1 ∧
      Pairwise (Function.onFun Nat.Coprime P) ∧
      (∀ k : Fin 3, orderOf (α ^ nTorusHat P k) = P k) ∧
      ∃ S : Finset (∀ k : Fin 3, ZMod (P k)), S.card = 8 ∧
        IsNTorusSamplingPattern P
          (deBruijnNTorus P (Algebra.trace (ZMod 2) (GaloisField 2 8))
            (fun k ↦ α ^ nTorusHat P k)) S := by
  classical
  intro P
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement (GaloisField 2 8)
  have hfin8 : Module.finrank (ZMod 2) (GaloisField 2 8) = 8 := GaloisField.finrank 2 (by decide)
  have hcard2 : Nat.card (ZMod 2) = 2 := by rw [Nat.card_zmod]
  have hcard : Nat.card (GaloisField 2 8) = 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 8), hcard2, hfin8]; decide
  have hprod : (∏ k : Fin 3, P k) = Nat.card (GaloisField 2 8) - 1 := by
    rw [hcard, Fin.prod_univ_three]; decide
  have hcop : Pairwise (Function.onFun Nat.Coprime P) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hord : ∀ k : Fin 3, orderOf (α ^ nTorusHat P k) = P k :=
    fun k ↦ orderOf_pow_nTorusHat hα hprod k
  let e := deBruijnNTorusElemEquiv hα hprod hcop
  let b := Module.Basis.ofVectorSpace (ZMod 2) (GaloisField 2 8)
  have hb_ne (i : Module.Basis.ofVectorSpaceIndex (ZMod 2) (GaloisField 2 8)) : b i ≠ 0 :=
    b.ne_zero i
  let f : Module.Basis.ofVectorSpaceIndex (ZMod 2) (GaloisField 2 8) →
      ∀ k : Fin 3, ZMod (P k) := fun i ↦ e.symm ⟨b i, hb_ne i⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    b.injective (congrArg Subtype.val (e.symm.injective h))
  let S : Finset (∀ k : Fin 3, ZMod (P k)) := Finset.univ.image f
  have hS_card : S.card = 8 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
      ← Module.finrank_eq_card_basis b, hfin8]
  let g : ↑S ≃ Module.Basis.ofVectorSpaceIndex (ZMod 2) (GaloisField 2 8) :=
    { toFun := fun p ↦ (Finset.mem_image.mp p.2).choose
      invFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      left_inv := fun p ↦ Subtype.ext (Finset.mem_image.mp p.2).choose_spec.2
      right_inv := fun i ↦ hf_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ i))).choose_spec.2 }
  have hpat_eq : nTorusPatternElem P (fun k ↦ α ^ nTorusHat P k) S = b ∘ g := by
    funext p
    rw [Function.comp_apply, nTorusPatternElem_apply,
      ← coe_deBruijnNTorusElemEquiv_apply hα hprod hcop p.1]
    have hspec := (Finset.mem_image.mp p.2).choose_spec.2
    change (e p.1 : GaloisField 2 8) = b (g p)
    rw [← hspec]; exact congrArg Subtype.val (e.apply_symm_apply ⟨b (g p), hb_ne _⟩)
  have hli : IsNTorusLinearlyIndependentPattern (ZMod 2) P (fun k ↦ α ^ nTorusHat P k) S := by
    rw [isNTorusLinearlyIndependentPattern_iff, hpat_eq]
    exact b.linearIndependent.comp g g.injective
  have hbas : IsNTorusBasisPattern (ZMod 2) P (fun k ↦ α ^ nTorusHat P k) S :=
    (isNTorusBasisPattern_iff_card_eq_finrank hli).mpr (hS_card.trans hfin8.symm)
  have hsamp := (isNTorusSamplingPattern_iff_isNTorusBasisPattern hα hprod hcop
    (trace_ne_zero (ZMod 2) (GaloisField 2 8)) (hS_card.trans hfin8.symm)).mpr hbas
  exact ⟨α, hα, hprod, hcop, hord, S, hS_card, hsamp⟩

end NTorusPatterns
end NTorus

end Papers.arxiv_2506_19605
