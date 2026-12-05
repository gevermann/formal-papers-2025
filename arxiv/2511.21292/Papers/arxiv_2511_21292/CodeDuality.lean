module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCodeAut
public import Papers.arxiv_2511_21292.BlockAffineCode
public import Papers.arxiv_2511_21292.Defs
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Differential.Comparison
import TauCeti.FieldTheory.FunctionField.Differential.Residue
import TauCeti.FieldTheory.FunctionField.Different.Separating
import TauCeti.InformationTheory.Coding.Duality

/-!
# Euclidean Duality of One-Point Abdón–Torres Codes and Principal Divisors

Develops the code-theoretic and divisor-theoretic infrastructure needed to determine the
automorphism groups of one-point algebraic geometry codes $C_m = C(\mathcal{D}, m P_\infty)$ from
the Abdón–Torres function field $Y_2 / \mathbb{F}_{q^2}$ ($q = 2^n \ge 4$) under standard Lean
axioms:

1. **One-point Abdón–Torres codes and Euclidean duality**: canonical enumeration of all $q^3 / 2$
   finite rational places, the principal divisor of $t = x^{q^2} - x$, the canonical differential
   $\eta = \mathrm{d}x / t$, and the Euclidean dual identity $C_m^\perp = C_{M - m}$ for
   $M = (q^3 + q^2 - 2q - 4) / 2$.
2. **Degree-zero class map, principality criterion, shifted coordinates, and rational code
   rigidity**: $\phi \colon \mathrm{Div}(Y_2) \to \mathrm{Pic}^0(Y_2)$, the zero-set principality
   criterion, principal divisors of $z_\beta - \gamma$ for $z_\beta = y + \beta^2 x^2 + \beta x$,
   $(q+1)$-torsion of rational point classes, and rational algebraic geometry code rigidity.

## Main declarations

- `Papers.arxiv_2511_21292.dualParam`, `Papers.arxiv_2511_21292.artinSchreierImage`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.FiniteRationalIdx`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.canonicalPlaceEnum`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.onePointCode`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.abdonTorresCode`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_x_pow_card_sub_x`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.euclideanDual_onePointCode`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.onePointCode_eq_top_of_gt_dualParam`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.permutationAut_onePointCode_dual`.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.picZeroMap`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.exists_principal_sum_of_goppaEvalCode_eq`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.picZeroMap_sum_of_goppaEvalCode_eq`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.shiftedY`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_shiftedY_sub_C_of_mem_fiber`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_shiftedY_sub_C_of_mem_sdiff`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.succ_two_pow_nsmul_picZeroMap_ofPoint`,
  `Papers.arxiv_2511_21292.exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq`,
  `Papers.arxiv_2511_21292.exists_affine_of_ratFuncReedSolomonCode_eq`.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`): Section 5, Theorem `\label{prop:5.2}`,
  Lemma `\label{lem:5.3}`, Proposition `\label{prop:5.5}`, and Lemma `\label{lem:rat_codes}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

/-! ### 1. One-Point Abdón–Torres Codes and Euclidean Duality -/

/-- The duality parameter `M = ((2^n)^3 + (2^n)^2 - 2 * 2^n - 4) / 2` governing the Euclidean
dual `C_m^⊥ = C_{M - m}` of one-point Abdón–Torres codes. -/
def dualParam (n : ℕ) : ℕ :=
  ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 2 * 2 ^ n - 4) / 2

theorem dualParam_def (n : ℕ) :
    dualParam n = ((2 ^ n) ^ 3 + (2 ^ n) ^ 2 - 2 * 2 ^ n - 4) / 2 := by rfl

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

private lemma poles_x :
    Divisor.poles h.isFunctionField (Units.mk0 x h.transcendental_x.ne_zero) =
      (2 ^ (n - 1) : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_zsmul]
  by_cases hQ : Q = h.inftyPlace
  · subst hQ; rw [h.ord_inftyPlace_x, WeilDivisor.coeff_ofPoint_self, mul_one, neg_neg,
      max_eq_left (by positivity)]
  · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero]
    have hnn := Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQ)
    exact max_eq_right (by omega)

private lemma ord_inftyPlace_sub_C_local {z : F} (hz : h.inftyPlace.ord z < 0) (c : k) :
    h.inftyPlace.ord (z - algebraMap k F c) = h.inftyPlace.ord z := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hca_ord : h.inftyPlace.ord (algebraMap k F c) = 0 :=
      h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap c)
    rw [sub_eq_add_neg, h.inftyPlace.ord_add_eq_min_of_ord_ne hz0
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hc0))
      (by rw [h.inftyPlace.ord_neg, hca_ord]; exact hz.ne),
      h.inftyPlace.ord_neg, hca_ord, min_eq_left hz.le]

/-- The canonical index type of finite affine rational places of the Abdón–Torres function field:
pairs `(a, b) ∈ k × k` satisfying `h(b) = a ^ (2 ^ n + 1)`. -/
abbrev FiniteRationalIdx (_h : IsAbdonTorresCoordinates k n x y) : Type _ :=
  {p : k × k // (abdonTorresPoly k n).eval p.2 = p.1 ^ (2 ^ n + 1)}

/-- Canonical enumeration of all finite affine rational places of the Abdón–Torres function field
indexed by `h.FiniteRationalIdx`. -/
noncomputable def canonicalPlaceEnum (p : h.FiniteRationalIdx) : Place k F :=
  h.affinePlace p.2

theorem canonicalPlaceEnum_injective : Function.Injective h.canonicalPlaceEnum := fun _ _ heq ↦ by
  obtain ⟨ha, hb⟩ := (h.affinePlace_inj _ _).mp heq
  exact Subtype.ext (Prod.ext ha hb)

theorem canonicalPlaceEnum_ne_inftyPlace (p : h.FiniteRationalIdx) :
    h.canonicalPlaceEnum p ≠ h.inftyPlace := h.affinePlace_ne_inftyPlace p.2

section OnePointCodeDef

variable {ι : Type*} {P : ι → Place k F}

/-- The one-point algebraic geometry code `C_L(P, m P_∞)` on the Abdón–Torres function field for
an arbitrary integer parameter `m : ℤ`. -/
noncomputable def onePointCode (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (m : ℤ) : LinearCode k ι :=
  Divisor.goppaEvalCode (G := m • WeilDivisor.ofPoint h.inftyPlace) hP fun i ↦ by
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]

theorem onePointCode_def (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace) (m : ℤ) :
    h.onePointCode hP hPne m =
      Divisor.goppaEvalCode (G := m • WeilDivisor.ofPoint h.inftyPlace) hP fun i ↦ by
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero] := by rfl

/-- The one-point Abdón–Torres algebraic geometry code `C_m = C(D, m P_∞)` for `m : ℕ`. -/
noncomputable def abdonTorresCode (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (m : ℕ) : LinearCode k ι := h.onePointCode hP hPne (m : ℤ)

theorem abdonTorresCode_def (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (m : ℕ) : h.abdonTorresCode hP hPne m = h.onePointCode hP hPne (m : ℤ) := by rfl

end OnePointCodeDef

private lemma intCast_dualParam_eq :
    (dualParam n : ℤ) =
      (((2 ^ n) ^ 3 / 2 : ℕ) : ℤ) + ((((2 ^ n) ^ 2 - 4) / 2 : ℕ) : ℤ) - 2 * (2 ^ (n - 1) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  set s := 2 ^ r
  have hs : 1 ≤ s := Nat.two_pow_pos r
  have h2r : 2 ^ (r + 2) = 4 * s := by dsimp only [s]; ring
  have h2r1 : (2 ^ (r + 2 - 1) : ℤ) = 2 * (s : ℤ) := by
    rw [show r + 2 - 1 = r + 1 by omega]; dsimp only [s]; push_cast; ring
  have hd_nat : dualParam (r + 2) = 32 * s ^ 3 + 8 * s ^ 2 - 4 * s - 2 := by
    rw [dualParam, h2r, show (4 * s) ^ 3 + (4 * s) ^ 2 - 2 * (4 * s) - 4 =
      2 * (32 * s ^ 3 + 8 * s ^ 2 - 4 * s - 2) by
        have : 4 * s + 2 ≤ 32 * s ^ 3 + 8 * s ^ 2 := by nlinarith
        have : (4 * s) ^ 3 + (4 * s) ^ 2 = 64 * s ^ 3 + 16 * s ^ 2 := by ring
        omega, Nat.mul_div_right _ (by decide)]
  have hc_nat : (2 ^ (r + 2)) ^ 3 / 2 = 32 * s ^ 3 := by
    rw [h2r, show (4 * s) ^ 3 = 2 * (32 * s ^ 3) by ring, Nat.mul_div_right _ (by decide)]
  have hdiff_nat : ((2 ^ (r + 2)) ^ 2 - 4) / 2 = 8 * s ^ 2 - 2 := by
    rw [h2r, show (4 * s) ^ 2 - 4 = 2 * (8 * s ^ 2 - 2) by
      have : 2 ≤ 8 * s ^ 2 := by nlinarith
      have : (4 * s) ^ 2 = 16 * s ^ 2 := by ring
      omega, Nat.mul_div_right _ (by decide)]
  rw [hd_nat, hc_nat, hdiff_nat, h2r1]
  have : 4 * s + 2 ≤ 32 * s ^ 3 + 8 * s ^ 2 := by nlinarith
  have : 2 ≤ 8 * s ^ 2 := by nlinarith
  omega

private lemma weilDifferentialDivisor_dx [Algebra.IsSeparable k⟮x⟯ F] :
    weilDifferentialDivisor h.isFunctionField h.isIntegrallyClosedIn
        (weilDifferentialOfSeparating h.isFunctionField h.transcendental_x).2
        (by simpa using weilDifferentialOfSeparating_ne_zero h.isFunctionField h.transcendental_x) =
      ((((2 ^ n) ^ 2 - 4) / 2 : ℕ) - 2 * (2 ^ (n - 1) : ℤ)) •
        WeilDivisor.ofPoint h.inftyPlace := by
  let _ := h.finiteDimensional_adjoin_x
  rw [weilDifferentialDivisor_weilDifferentialOfSeparating h.isFunctionField h.isIntegrallyClosedIn
      h.transcendental_x,
    Divisor.different_ratFunc_eq_different_adjoin h.isFunctionField h.transcendental_x,
    h.poles_x, h.different_adjoin_x, smul_smul, ← add_smul]
  congr 1; ring

omit h in
private lemma X_pow_card_sub_X_eq_prod {L : Type*} [Field L] [Fintype L] :
    (X ^ Fintype.card L - X : L[X]) = ∏ a : L, (X - C a) := by
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C (fun a : L ↦ a) Finset.univ)
    ((monic_X_pow (R := L) (Fintype.card L)).sub_of_left
      (by rw [degree_X, degree_X_pow]; exact_mod_cast Fintype.one_lt_card (α := L)))
    (Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ hxy ↦ hxy) hab)
      fun a _ ↦ dvd_iff_isRoot.mpr (by simp [IsRoot.def, FiniteField.pow_card a])) ?_
  rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact (natDegree_sub_le _ _).trans
    (max_le (natDegree_X_pow_le _) (natDegree_X_le.trans Fintype.one_lt_card.le))

section FiniteFieldCodes

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

theorem degree_canonicalPlaceEnum (p : h.FiniteRationalIdx) :
    (h.canonicalPlaceEnum p).degree = 1 := h.degree_affinePlace hk p.2

theorem canonicalPlaceEnum_surjective {Q : Place k F} (hQ : Q.degree = 1)
    (hQne : Q ≠ h.inftyPlace) : ∃ p : h.FiniteRationalIdx, h.canonicalPlaceEnum p = Q := by
  rcases h.eq_inftyPlace_or_exists_affinePlace hk hQ with rfl | ⟨a, b, hb, rfl⟩
  · exact absurd rfl hQne
  · exact ⟨⟨(a, b), hb⟩, rfl⟩

theorem card_finiteRationalIdx [Fintype h.FiniteRationalIdx] :
    Fintype.card h.FiniteRationalIdx = (2 ^ n) ^ 3 / 2 := by
  classical
  have hrat := h.rationalPlaceCard_eq hk
  set R : Finset (Place k F) := insert h.inftyPlace (Finset.univ.image h.canonicalPlaceEnum)
  have hinf : h.inftyPlace ∉ Finset.univ.image h.canonicalPlaceEnum := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun p ↦ h.canonicalPlaceEnum_ne_inftyPlace p
  have hR : (R : Set (Place k F)) = {Q : Place k F | Q.degree = 1} := by
    ext Q; simp only [R, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨by
        rintro (rfl | ⟨p, rfl⟩); exacts [h.degree_inftyPlace, h.degree_canonicalPlaceEnum hk p],
      fun hQ ↦ if hQinf : Q = h.inftyPlace then Or.inl hQinf
        else Or.inr (h.canonicalPlaceEnum_surjective hk hQ hQinf)⟩
  rw [rationalPlaceCard_def, ← hR, Set.ncard_coe_finset, Finset.card_insert_of_notMem hinf,
    Finset.card_image_of_injective _ h.canonicalPlaceEnum_injective, Finset.card_univ] at hrat
  omega

private lemma card_enum_eq {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    Fintype.card ι = (2 ^ n) ^ 3 / 2 := by
  classical
  let _ : Fintype h.FiniteRationalIdx := Fintype.ofFinite _
  let φ : ι → h.FiniteRationalIdx := fun i ↦
    Classical.choose (h.canonicalPlaceEnum_surjective hk (hP i) (hPne i))
  have hφ : ∀ i, h.canonicalPlaceEnum (φ i) = P i := fun i ↦
    Classical.choose_spec (h.canonicalPlaceEnum_surjective hk (hP i) (hPne i))
  have hbij : Function.Bijective φ := ⟨fun i₁ i₂ heq ↦ hPinj (by rw [← hφ i₁, ← hφ i₂, heq]),
    fun p ↦ by
      obtain ⟨i, hi⟩ := hPsurj _ (h.degree_canonicalPlaceEnum hk p)
        (h.canonicalPlaceEnum_ne_inftyPlace p)
      exact ⟨i, h.canonicalPlaceEnum_injective ((hφ i).trans hi)⟩⟩
  rw [Fintype.card_congr (Equiv.ofBijective φ hbij), h.card_finiteRationalIdx hk]

omit h [Finite k] in
private lemma prod_x_sub_C_eq [Fintype k] :
    (∏ a : k, (x - algebraMap k F a)) = x ^ (2 ^ n) ^ 2 - x := by
  have hpoly := congrArg (aeval x) (X_pow_card_sub_X_eq_prod (L := k))
  simp only [map_sub, map_pow, aeval_X, map_prod, aeval_C, Fintype.card_eq_nat_card, hk] at hpoly
  exact hpoly.symm

omit [Finite k] in
private lemma prod_sub_of_ne_eq_one [Fintype k] [DecidableEq k] (a : k) :
    (∏ c ∈ Finset.univ.erase a, (a - c)) = 1 := by
  have := h.char_two
  have hderiv := congrArg (eval a ∘ derivative) (X_pow_card_sub_X_eq_prod (L := k))
  dsimp only [Function.comp_apply] at hderiv
  have hcard_zero : ((Fintype.card k : ℕ) : k) = 0 := by
    rw [Fintype.card_eq_nat_card, hk]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    rw [show (2 ^ (r + 1)) ^ 2 = 2 * (2 * (2 ^ r) ^ 2) by ring, Nat.cast_mul,
      CharP.cast_eq_zero, zero_mul]
  have hlhs : eval a (derivative (X ^ Fintype.card k - X : k[X])) = 1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcard_zero, map_zero, zero_mul,
      zero_sub, eval_neg, eval_one, CharTwo.neg_eq]
  have hrhs : eval a (derivative (∏ c : k, (X - C c))) = ∏ c ∈ Finset.univ.erase a, (a - c) := by
    rw [(Finset.mul_prod_erase Finset.univ (fun c : k ↦ X - C c) (Finset.mem_univ a)).symm,
      derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    exact Finset.prod_congr rfl fun c _ ↦ by simp
  rw [hlhs, hrhs] at hderiv; exact hderiv.symm

/-- `x ^ ((2 ^ n) ^ 2) - x ≠ 0` in the Abdón–Torres function field over `𝔽_{(2^n)^2}`. -/
theorem x_pow_card_sub_x_ne_zero : x ^ (2 ^ n) ^ 2 - x ≠ 0 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [← prod_x_sub_C_eq hk]
  exact Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)

/-- The principal divisor of `x ^ ((2 ^ n) ^ 2) - x` equals
`goppaEvalDivisor P - ((2 ^ n) ^ 3 / 2) • P_∞` for any enumeration `P` of all finite rational
places. -/
theorem principal_x_pow_card_sub_x {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) :
    Divisor.principal h.isFunctionField
        (Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk)) =
      Divisor.goppaEvalDivisor P -
        (((2 ^ n) ^ 3 / 2 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let u : k → Fˣ := fun a ↦ Units.mk0 (x - algebraMap k F a)
    (fun h0 ↦ h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a))
  have hval_prod : ∀ s : Finset k, ((∏ a ∈ s, u a : Fˣ) : F) = ∏ a ∈ s, (u a : F) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]
  have hu_prod : Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk) =
      ∏ a : k, u a := Units.ext <| by rw [Units.val_mk0, hval_prod]; exact (prod_x_sub_C_eq hk).symm
  have hprinc_prod : ∀ s : Finset k,
      Divisor.principal h.isFunctionField (∏ a ∈ s, u a) =
        ∑ a ∈ s, Divisor.principal h.isFunctionField (u a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [Divisor.principal_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Divisor.principal_mul, Finset.sum_insert ha, ih]
  rw [hu_prod, hprinc_prod Finset.univ]
  have hsum_eq : ∑ a : k, Divisor.principal h.isFunctionField (u a) =
      -(((Fintype.card k : ℤ) * (2 ^ (n - 1) : ℤ)) • WeilDivisor.ofPoint h.inftyPlace) +
        ∑ a : k, ∑ v ∈ (abdonTorresFiber k n (a ^ (2 ^ n + 1))).attach,
          WeilDivisor.ofPoint (h.affinePlace (mem_abdonTorresFiber.mp v.2)) := by
    simp_rw [show ∀ a : k, Divisor.principal h.isFunctionField (u a) =
        -(2 ^ (n - 1) : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
          ∑ v ∈ (abdonTorresFiber k n (a ^ (2 ^ n + 1))).attach,
            WeilDivisor.ofPoint (h.affinePlace (mem_abdonTorresFiber.mp v.2))
        from fun a ↦ h.principal_x_sub_C hk a]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul,
      smul_smul, mul_neg, neg_smul]
  have hcoeff_inf : (Fintype.card k : ℤ) * (2 ^ (n - 1) : ℤ) = (((2 ^ n) ^ 3 / 2 : ℕ) : ℤ) := by
    rw [Fintype.card_eq_nat_card, hk]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
    rw [Nat.add_sub_cancel, show (2 ^ (m + 1)) ^ 3 / 2 = (2 ^ (m + 1)) ^ 2 * 2 ^ m by
      rw [show (2 ^ (m + 1)) ^ 3 = 2 * ((2 ^ (m + 1)) ^ 2 * 2 ^ m) by ring,
        Nat.mul_div_right _ (by decide)]]; push_cast; rfl
  rw [hsum_eq, hcoeff_inf, sub_eq_neg_add]; congr 1
  refine WeilDivisor.ext fun Q ↦ ?_
  change (∑ a : k, ∑ v ∈ (abdonTorresFiber k n (a ^ (2 ^ n + 1))).attach,
      WeilDivisor.ofPoint (h.affinePlace (mem_abdonTorresFiber.mp v.2))) Q =
    (Divisor.goppaEvalDivisor P).coeff Q
  rw [Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun _ _ ↦ Finsupp.finsetSum_apply _ _ _]
  by_cases hQrat : Q.degree = 1 ∧ Q ≠ h.inftyPlace
  · obtain ⟨i, hi⟩ := hPsurj Q hQrat.1 hQrat.2
    rw [← hi, Divisor.coeff_goppaEvalDivisor_apply hPinj i]
    rcases h.eq_inftyPlace_or_exists_affinePlace hk hQrat.1 with hinf | ⟨a₀, b₀, hb₀, hQeq⟩
    · exact absurd hinf hQrat.2
    · rw [hi, hQeq, Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single ⟨b₀, mem_abdonTorresFiber.mpr hb₀⟩]
        · exact WeilDivisor.coeff_ofPoint_self _
        · exact fun _ _ hv ↦ WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
            hv (Subtype.ext ((h.affinePlace_inj _ _).mp heq.symm).2)
        · exact fun hnot ↦ absurd (Finset.mem_attach _ _) hnot
      · exact fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ WeilDivisor.coeff_ofPoint_of_ne fun heq ↦
          ha ((h.affinePlace_inj _ _).mp heq.symm).1
      · exact fun hnot ↦ absurd (Finset.mem_univ a₀) hnot
  · rw [Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i (heq : Q = P i) ↦
      hQrat ⟨heq.symm ▸ hP i, heq.symm ▸ hPne i⟩]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ hQrat
        ⟨heq ▸ h.degree_affinePlace hk _, heq ▸ h.affinePlace_ne_inftyPlace _⟩

private lemma residue_div_eq_evalAtRational {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) {f : F}
    (hf : f ∈ (h.affinePlace hb).integers) :
    (h.affinePlace hb).residue (h.degree_affinePlace hk hb) (h.ord_affinePlace_x_sub_C hb)
        (f * (x ^ (2 ^ n) ^ 2 - x)⁻¹) =
      (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb) ⟨f, hf⟩ := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  set P := h.affinePlace hb
  have hP : P.degree = 1 := h.degree_affinePlace hk hb
  have hord : P.ord (x - algebraMap k F a) = 1 := h.ord_affinePlace_x_sub_C hb
  have hxP : x ∈ P.integers := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  set u : F := ∏ c ∈ Finset.univ.erase a, (x - algebraMap k F c)
  have ht_fac : x ^ (2 ^ n) ^ 2 - x = (x - algebraMap k F a) * u := by
    rw [← prod_x_sub_C_eq hk]
    exact (Finset.mul_prod_erase Finset.univ (fun c : k ↦ x - algebraMap k F c)
      (Finset.mem_univ a)).symm
  have hu_mem : u ∈ P.integers := prod_mem fun c _ ↦ sub_mem hxP (P.algebraMap_mem_integers c)
  have hu_eval : P.evalAtRational hP ⟨u, hu_mem⟩ = 1 := by
    rw [show (⟨u, hu_mem⟩ : P.integers) =
        ∏ c ∈ Finset.univ.erase a, (⟨x, hxP⟩ - algebraMap k P.integers c) by
      apply Subtype.ext; simp [u, SubmonoidClass.coe_finsetProd], map_prod,
      Finset.prod_congr rfl fun c _ ↦ by
        rw [map_sub, Place.evalAtRational_algebraMap, h.evalAtRational_affinePlace_x hk hb]]
    exact h.prod_sub_of_ne_eq_one hk a
  have hu_ne : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap c)
  have hu_val : P.valuation u = 1 :=
    le_antisymm (P.mem_integers_iff.mp hu_mem) (not_lt.mp fun hlt ↦ one_ne_zero <| by
      rw [← hu_eval, P.evalAtRational_eq_zero_iff_valuation_lt_one hP]; exact hlt)
  have hinv_u : u⁻¹ ∈ P.integers := by rw [Place.mem_integers_iff, map_inv₀, hu_val, inv_one]
  have hinv_u_eval : P.evalAtRational hP ⟨u⁻¹, hinv_u⟩ = 1 := by
    have h1 := congrArg (P.evalAtRational hP)
      (Subtype.ext (inv_mul_cancel₀ hu_ne) : (⟨u⁻¹, hinv_u⟩ : P.integers) * ⟨u, hu_mem⟩ = 1)
    rwa [map_mul, map_one, hu_eval, mul_one] at h1
  set c : k := P.evalAtRational hP ⟨f, hf⟩
  have hdiff_lt : P.valuation (f * u⁻¹ - algebraMap k F c) < 1 :=
    (P.evalAtRational_eq_zero_iff_valuation_lt_one hP
      (⟨f, hf⟩ * ⟨u⁻¹, hinv_u⟩ - algebraMap k P.integers c)).mp (by
        rw [map_sub, map_mul, hinv_u_eval, mul_one, Place.evalAtRational_algebraMap, sub_self])
  have hsub_mem : f * (x ^ (2 ^ n) ^ 2 - x)⁻¹ - algebraMap k F c * (x - algebraMap k F a)⁻¹ ∈
      P.integers := by
    rw [show f * (x ^ (2 ^ n) ^ 2 - x)⁻¹ - algebraMap k F c * (x - algebraMap k F a)⁻¹ =
        (f * u⁻¹ - algebraMap k F c) * (x - algebraMap k F a)⁻¹ by rw [ht_fac, mul_inv]; ring,
      Place.mem_integers_iff, map_mul, map_inv₀]
    rcases eq_or_ne (f * u⁻¹ - algebraMap k F c) 0 with h0 | hne0
    · simp [h0]
    · have hpos := (P.valuation_lt_one_iff_ord_pos hne0).mp hdiff_lt
      have hxa0 : x - algebraMap k F a ≠ 0 := fun h0 ↦
        h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
      rw [P.valuation_eq_exp_neg_ord hne0, P.valuation_eq_exp_neg_ord hxa0, hord,
        ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
  rw [P.residue_eq_of_sub_mem_integers hP hord hsub_mem, ← Algebra.smul_def, map_smul,
    P.residue_inv_uniformizer hP hord, smul_eq_mul, mul_one]

/-- **Euclidean dual of a one-point Abdón–Torres code**: for every `m : ℤ` and any enumeration
`P` of all finite rational places of `F`,
`(C_L(P, m P_∞)) ^ ⊥ = C_L(P, (M - m) P_∞)` where `M = dualParam n`. -/
theorem euclideanDual_onePointCode {ι : Type*} [Fintype ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (m : ℤ) :
    Submodule.euclideanDual (h.onePointCode hP hPne m) =
      h.onePointCode hP hPne ((dualParam n : ℤ) - m) := by
  classical
  let _ := h.isSeparable_adjoin_x
  have hcoeff : ∀ (r : ℤ) (i : ι), (r • WeilDivisor.ofPoint h.inftyPlace).coeff (P i) = 0 :=
    fun r i ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPne i), mul_zero]
  rw [h.onePointCode_def, h.onePointCode_def,
    ← Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode h.isFunctionField h.isIntegrallyClosedIn
      hPinj hP (hcoeff m)]
  set ωx : Module.Dual k ↥(repartitionSpace k F) :=
    (weilDifferentialOfSeparating h.isFunctionField h.transcendental_x :
      Module.Dual k ↥(repartitionSpace k F))
  have hωx_mem : ωx ∈ weilDifferentialSpace k F :=
    (weilDifferentialOfSeparating h.isFunctionField h.transcendental_x).2
  have hωx_ne : ωx ≠ 0 := by
    simpa [ωx] using weilDifferentialOfSeparating_ne_zero h.isFunctionField h.transcendental_x
  set tU : Fˣ := Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk)
  set η : Module.Dual k ↥(repartitionSpace k F) :=
    repartitionDualMul h.isFunctionField ((tU⁻¹ : Fˣ) : F) ωx
  have hη_mem : η ∈ weilDifferentialSpace k F :=
    repartitionDualMul_mem_weilDifferentialSpace h.isFunctionField _ hωx_mem
  have hη_ne : η ≠ 0 := repartitionDualMul_ne_zero h.isFunctionField (Units.ne_zero tU⁻¹) hωx_ne
  set W : Divisor k F :=
    (dualParam n : ℤ) • WeilDivisor.ofPoint h.inftyPlace - Divisor.goppaEvalDivisor P
  have hW_eq :
      weilDifferentialDivisor h.isFunctionField h.isIntegrallyClosedIn hη_mem hη_ne = W := by
    rw [weilDifferentialDivisor_repartitionDualMul h.isFunctionField h.isIntegrallyClosedIn
        hωx_mem hωx_ne tU⁻¹, Divisor.principal_inv,
      h.principal_x_pow_card_sub_x hk hPinj hP hPne hPsurj, h.weilDifferentialDivisor_dx]
    dsimp only [W]; rw [h.intCast_dualParam_eq, sub_smul, sub_smul, add_smul]; abel
  have hW_gr : IsGreatest {D : Divisor k F | η ∈ weilDifferentialFiltration D} W :=
    hW_eq ▸ isGreatest_weilDifferentialDivisor h.isFunctionField h.isIntegrallyClosedIn hη_mem hη_ne
  set D : Divisor k F := m • WeilDivisor.ofPoint h.inftyPlace - Divisor.goppaEvalDivisor P
  have hWD : W - D = ((dualParam n : ℤ) - m) • WeilDivisor.ofPoint h.inftyPlace := by
    dsimp only [W, D]; rw [sub_smul]; abel
  let eEquiv := riemannRochSpaceEquivWeilDifferentialFiltration
    h.isFunctionField h.isIntegrallyClosedIn hW_gr D
  have hcomp :
      ∀ (f : riemannRochSpace (((dualParam n : ℤ) - m) • WeilDivisor.ofPoint h.inftyPlace)),
        Divisor.goppaDiffLinearMap P (m • WeilDivisor.ofPoint h.inftyPlace)
            (eEquiv ⟨f.1, hWD.symm ▸ f.2⟩) =
          Divisor.goppaEvalLinearMap hP (hcoeff ((dualParam n : ℤ) - m)) f := by
    intro f; ext i
    rw [Divisor.goppaDiffLinearMap_apply, Divisor.goppaEvalLinearMap_apply,
      riemannRochSpaceEquivWeilDifferentialFiltration_apply]
    change repartitionDualComponent
        (repartitionDualMul h.isFunctionField f.1
          (repartitionDualMul h.isFunctionField (x ^ (2 ^ n) ^ 2 - x)⁻¹ ωx)) (P i) 1 = _
    rw [repartitionDualMul_repartitionDualMul, repartitionDualComponent_repartitionDualMul, mul_one]
    rcases h.eq_inftyPlace_or_exists_affinePlace hk (hP i) with hinf | ⟨a, b, hb, hPi⟩
    · exact absurd hinf (hPne i)
    · have hPi_ord : (P i).ord (x - algebraMap k F a) = 1 := hPi ▸ h.ord_affinePlace_x_sub_C hb
      rw [repartitionDualComponent_weilDifferentialOfSeparating h.isFunctionField h.transcendental_x
        (hP i) hPi_ord]
      exact (fun (Q : Place k F) (hQeq : Q = h.affinePlace hb) (hQ : Q.degree = 1)
          (hQord : Q.ord (x - algebraMap k F a) = 1) (hfQ : f.1 ∈ Q.integers) ↦
        hQeq ▸ h.residue_div_eq_evalAtRational hk hb (hQeq ▸ hfQ) :
          ∀ (Q : Place k F) (_ : Q = h.affinePlace hb) (hQ : Q.degree = 1)
            (hQord : Q.ord (x - algebraMap k F a) = 1) (hfQ : f.1 ∈ Q.integers),
            Q.residue hQ hQord (f.1 * (x ^ (2 ^ n) ^ 2 - x)⁻¹) = Q.evalAtRational hQ ⟨f.1, hfQ⟩)
        (P i) hPi (hP i) hPi_ord _
  ext v; simp only [Divisor.mem_goppaDiffCode_iff, Divisor.mem_goppaEvalCode_iff]
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨⟨(eEquiv.symm ω).1, hWD ▸ (eEquiv.symm ω).2⟩, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨eEquiv ⟨f.1, hWD.symm ▸ f.2⟩, (hcomp f).trans hf⟩⟩
  rw [← hcomp, show (⟨(eEquiv.symm ω).1, _⟩ : riemannRochSpace (W - D)) = eEquiv.symm ω from rfl,
    eEquiv.apply_symm_apply, hω]

/-- For `m > dualParam n`, the dual code vanishes and `onePointCode hP hPne m = ⊤`. -/
theorem onePointCode_eq_top_of_gt_dualParam {ι : Type*} [Finite ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) {m : ℤ}
    (hm : (dualParam n : ℤ) < m) : h.onePointCode hP hPne m = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hdual_bot : Submodule.euclideanDual (h.onePointCode hP hPne m) = ⊥ := by
    rw [h.euclideanDual_onePointCode hk hPinj hP hPne hPsurj m, h.onePointCode_def]
    have hneg :
        Divisor.degree (((dualParam n : ℤ) - m) • WeilDivisor.ofPoint h.inftyPlace) < 0 := by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace, Nat.cast_one, mul_one]
      omega
    have hLbot := riemannRochSpace_eq_bot_of_degree_neg h.isFunctionField hneg
    ext v; simp only [Divisor.mem_goppaEvalCode_iff, Submodule.mem_bot]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨0, map_zero _⟩⟩
    rw [← hf, show f = 0 from Subtype.ext (by simpa [hLbot] using f.2), map_zero]
  rw [← Submodule.euclideanDual_euclideanDual (h.onePointCode hP hPne m), hdual_bot]; ext v; simp

/-- Permutation automorphism groups of dual one-point Abdón–Torres codes coincide:
`Aut(C_m) = Aut(C_{M - m})`. -/
theorem permutationAut_onePointCode_dual {ι : Type*} [Finite ι] {P : ι → Place k F}
    (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q) (m : ℤ) :
    TauCeti.permutationAut (h.onePointCode hP hPne m) =
      TauCeti.permutationAut (h.onePointCode hP hPne ((dualParam n : ℤ) - m)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← h.euclideanDual_onePointCode hk hPinj hP hPne hPsurj m,
    TauCeti.permutationAut_euclideanDual]

end FiniteFieldCodes

/-! ### 3. Degree-Zero Class Map and Zero-Set Principality Criterion -/

/-- The group homomorphism `φ : Div(F) →+ Pic⁰(F)` sending `E` to `[E - (deg E) P_∞]`. -/
noncomputable def picZeroMap :
    Divisor k F →+ (Divisor.degreeClass h.isFunctionField).ker where
  toFun E := Divisor.degreeZeroClassHom h.isFunctionField
    ⟨E - Divisor.degree E • WeilDivisor.ofPoint h.inftyPlace, by
      rw [AddMonoidHom.mem_ker, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
        h.degree_inftyPlace, Nat.cast_one, mul_one, sub_self]⟩
  map_zero' := (Divisor.degreeZeroClassHom_eq_zero_iff h.isFunctionField).mpr ⟨1, by simp⟩
  map_add' E₁ E₂ := by
    rw [← map_add]; congr 1; apply Subtype.ext
    change (E₁ + E₂) - Divisor.degree (E₁ + E₂) • WeilDivisor.ofPoint h.inftyPlace =
      (E₁ - Divisor.degree E₁ • WeilDivisor.ofPoint h.inftyPlace) +
        (E₂ - Divisor.degree E₂ • WeilDivisor.ofPoint h.inftyPlace)
    rw [Divisor.degree_add, add_smul]; abel

theorem picZeroMap_def (E : Divisor k F) :
    h.picZeroMap E = Divisor.degreeZeroClassHom h.isFunctionField
      ⟨E - Divisor.degree E • WeilDivisor.ofPoint h.inftyPlace, by
        rw [AddMonoidHom.mem_ker, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
          h.degree_inftyPlace, Nat.cast_one, mul_one, sub_self]⟩ := by rfl

@[simp] theorem picZeroMap_eq_zero_iff (E : Divisor k F) :
    h.picZeroMap E = 0 ↔
      ∃ u : Fˣ, Divisor.principal h.isFunctionField u =
        E - Divisor.degree E • WeilDivisor.ofPoint h.inftyPlace := by
  rw [h.picZeroMap_def, Divisor.degreeZeroClassHom_eq_zero_iff]

@[simp] theorem picZeroMap_ofPoint_inftyPlace :
    h.picZeroMap (WeilDivisor.ofPoint h.inftyPlace) = 0 := by
  rw [h.picZeroMap_eq_zero_iff]
  exact ⟨1, by simp [Divisor.degree_ofPoint, h.degree_inftyPlace]⟩

private lemma principal_eq_of_zeros {u : Fˣ} {m : ℕ} {S : Finset (Place k F)}
    (hcard : S.card = m) (hS : ∀ Q ∈ S, Q.degree = 1 ∧ Q ≠ h.inftyPlace)
    (hinf : -(m : ℤ) ≤ h.inftyPlace.ord (u : F))
    (hfin : ∀ Q : Place k F, Q ≠ h.inftyPlace → 0 ≤ Q.ord (u : F))
    (hpos : ∀ Q ∈ S, 1 ≤ Q.ord (u : F)) :
    Divisor.principal h.isFunctionField u =
      -(m : ℤ) • WeilDivisor.ofPoint h.inftyPlace + ∑ Q ∈ S, WeilDivisor.ofPoint Q := by
  classical
  set D0 : Divisor k F := Divisor.principal h.isFunctionField u +
    (m : ℤ) • WeilDivisor.ofPoint h.inftyPlace - ∑ Q ∈ S, WeilDivisor.ofPoint Q
  have hD0_nn : 0 ≤ D0 := (WeilDivisor.nonneg_iff _).mpr fun Q ↦ by
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, Divisor.coeff_principal,
      WeilDivisor.coeff_zsmul]
    change 0 ≤ Q.ord (u : F) + (m : ℤ) * (WeilDivisor.ofPoint h.inftyPlace).coeff Q -
      (∑ R ∈ S, WeilDivisor.ofPoint R) Q
    rw [Finsupp.finsetSum_apply]
    by_cases hQinf : Q = h.inftyPlace
    · subst hQinf
      rw [WeilDivisor.coeff_ofPoint_self, mul_one, Finset.sum_eq_zero fun R hR ↦
        show (WeilDivisor.ofPoint R) h.inftyPlace = 0 from
          WeilDivisor.coeff_ofPoint_of_ne (hS R hR).2.symm, sub_zero]; omega
    · rw [WeilDivisor.coeff_ofPoint_of_ne hQinf, mul_zero, add_zero]
      by_cases hQS : Q ∈ S
      · rw [Finset.sum_eq_single Q (fun R _ hRQ ↦ show (WeilDivisor.ofPoint R) Q = 0 from
            WeilDivisor.coeff_ofPoint_of_ne hRQ.symm)
          (fun hnot ↦ absurd hQS hnot), show (WeilDivisor.ofPoint Q) Q = 1 from
            WeilDivisor.coeff_ofPoint_self Q]
        have := hpos Q hQS; omega
      · rw [Finset.sum_eq_zero fun R hR ↦ show (WeilDivisor.ofPoint R) Q = 0 from
          WeilDivisor.coeff_ofPoint_of_ne fun heq ↦ hQS (heq ▸ hR), sub_zero]
        exact hfin Q hQinf
  have hD0_deg : Divisor.degree D0 = 0 := by
    dsimp only [D0]
    rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_principal, zero_add,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace, Nat.cast_one, mul_one,
      map_sum, Finset.sum_congr rfl fun Q hQ ↦ by
        rw [Divisor.degree_ofPoint, (hS Q hQ).1, Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sub_self]
  have hsub := sub_eq_zero.mp ((Divisor.degree_eq_zero_iff h.isFunctionField hD0_nn).mp hD0_deg)
  rw [neg_smul, ← hsub]; abel

/-- **Zero-set principality criterion**: if a coordinate permutation `e : Perm ι` of all finite
rational places preserves `C_L(P, m P_∞)` with `m ≤ (2^n)^3 / 2`, and `w ∈ L(m P_∞) \ {0}`
vanishes on a subset `K ⊆ ι` of size `m`, then `-m P_∞ + ∑_{i ∈ K} P(e i)` is principal. -/
theorem exists_principal_sum_of_goppaEvalCode_eq [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
    {ι : Type*} [Finite ι] {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {m : ℕ} (_hm : m ≤ (2 ^ n) ^ 3 / 2)
    (hcode : h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ))
    {K : Finset ι} (hK : K.card = m) {w : F}
    (hw : w ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) (hw0 : w ≠ 0)
    (hKw : ∀ i ∈ K, 0 < (P i).ord w) :
    ∃ u : Fˣ, Divisor.principal h.isFunctionField u =
      -(m : ℤ) • WeilDivisor.ofPoint h.inftyPlace + ∑ i ∈ K, WeilDivisor.ofPoint (P (e i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = (2 ^ n) ^ 3 / 2 := h.card_enum_eq hk hPinj hP hPne hPsurj
  have hcoeff : ∀ (P' : ι → Place k F), (∀ i, P' i ≠ h.inftyPlace) →
      ∀ i, ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace).coeff (P' i) = 0 :=
    fun P' hP'ne i ↦ by rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hP'ne i),
      mul_zero]
  have hprinc_of_zeros : ∀ (P' : ι → Place k F), Function.Injective P' →
      (∀ i, (P' i).degree = 1) → (∀ i, P' i ≠ h.inftyPlace) →
      ∀ {v : F}, v ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) →
      ∀ (hv0 : v ≠ 0), (∀ i ∈ K, 0 < (P' i).ord v) →
      Divisor.principal h.isFunctionField (Units.mk0 v hv0) =
        -(m : ℤ) • WeilDivisor.ofPoint h.inftyPlace + ∑ i ∈ K, WeilDivisor.ofPoint (P' i) := by
    intro P' hP'inj hP' hP'ne v hv hv0 hKv
    have hord_ge : ∀ Q : Place k F,
        -((m : ℤ) * (WeilDivisor.ofPoint h.inftyPlace).coeff Q) ≤ Q.ord v := fun Q ↦ by
      have hvQ := mem_riemannRochSpace_iff.mp hv Q
      rw [Q.valuation_eq_exp_neg_ord hv0, WeilDivisor.coeff_zsmul, WithZero.exp_le_exp] at hvQ
      omega
    rw [← Finset.sum_image (f := WeilDivisor.ofPoint) (g := P') fun _ _ _ _ heq ↦ hP'inj heq]
    refine h.principal_eq_of_zeros ((Finset.card_image_of_injective K hP'inj).trans hK)
      (fun Q hQ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact ⟨hP' i, hP'ne i⟩)
      (by simpa [WeilDivisor.coeff_ofPoint_self] using hord_ge h.inftyPlace)
      (fun Q hQ ↦ by simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using hord_ge Q)
      fun Q hQ ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ; exact hKv i hi
  by_cases hm_eq : m = Fintype.card ι
  · refine ⟨Units.mk0 (x ^ (2 ^ n) ^ 2 - x) (h.x_pow_card_sub_x_ne_zero hk), ?_⟩
    rw [h.principal_x_pow_card_sub_x hk hPinj hP hPne hPsurj,
      Finset.eq_univ_of_card K (by omega),
      Equiv.sum_comp e (fun i ↦ WeilDivisor.ofPoint (P i)), ← Divisor.goppaEvalDivisor_def,
      ← hcard, ← hm_eq, neg_smul, sub_eq_neg_add]
  · have hw_princ := hprinc_of_zeros P hPinj hP hPne hw hw0 hKw
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, i₀ ∉ K := by
      by_contra h; push Not at h
      have := congrArg Finset.card (Finset.eq_univ_iff_forall.mpr h)
      rw [hK, Finset.card_univ] at this; omega
    have hmem_code : Divisor.goppaEvalLinearMap hP (hcoeff P hPne) ⟨w, hw⟩ ∈
        Divisor.goppaEvalCode (fun i ↦ hP (e i)) (hcoeff (P ∘ e) (fun i ↦ hPne (e i))) := by
      rw [← h.onePointCode_def (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ), ← hcode,
        h.onePointCode_def]
      exact Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨w', hw'⟩ := Divisor.mem_goppaEvalCode_iff.mp hmem_code
    have hord_i₀ : (P i₀).ord w = 0 := by
      have hc := congrArg (fun D : Divisor k F ↦ D.coeff (P i₀)) hw_princ
      rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (hPne i₀), mul_zero, zero_add] at hc
      have hsum0 : (∑ j ∈ K, WeilDivisor.ofPoint (P j)).coeff (P i₀) = 0 := by
        change (∑ j ∈ K, WeilDivisor.ofPoint (P j)) (P i₀) = 0; rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun j hj ↦ show (WeilDivisor.ofPoint (P j)) (P i₀) = 0 from
          WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne fun heq ↦ hi₀ (heq ▸ hj))
      rwa [hsum0] at hc
    have hw'_ne0 : w'.1 ≠ 0 := fun h0 ↦ by
      have hev : (P (e i₀)).evalAtRational (hP (e i₀))
            ⟨w'.1, Divisor.mem_integers_of_mem_riemannRochSpace
              (hcoeff (P ∘ e) (fun i ↦ hPne (e i)) i₀) w'.2⟩ =
          (P i₀).evalAtRational (hP i₀)
            ⟨w, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff P hPne i₀) hw⟩ := by
        simpa [Divisor.goppaEvalLinearMap_apply] using congrFun hw' i₀
      have h0' : (P (e i₀)).evalAtRational (hP (e i₀))
          ⟨w'.1, Divisor.mem_integers_of_mem_riemannRochSpace
            (hcoeff (P ∘ e) (fun i ↦ hPne (e i)) i₀) w'.2⟩ = 0 := by
        rw [show (⟨w'.1, _⟩ : (P (e i₀)).integers) = 0 from Subtype.ext h0, map_zero]
      have hw0_ev := hev.symm.trans h0'
      rw [(P i₀).evalAtRational_eq_zero_iff_valuation_lt_one (hP i₀),
        (P i₀).valuation_lt_one_iff_ord_pos hw0, hord_i₀] at hw0_ev
      exact lt_irrefl 0 hw0_ev
    have hKw' : ∀ i ∈ K, 0 < (P (e i)).ord w'.1 := fun i hi ↦ by
      have hev : (P (e i)).evalAtRational (hP (e i))
            ⟨w'.1, Divisor.mem_integers_of_mem_riemannRochSpace
              (hcoeff (P ∘ e) (fun j ↦ hPne (e j)) i) w'.2⟩ =
          (P i).evalAtRational (hP i)
            ⟨w, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff P hPne i) hw⟩ := by
        simpa [Divisor.goppaEvalLinearMap_apply] using congrFun hw' i
      have hw_zero : (P i).evalAtRational (hP i)
          ⟨w, Divisor.mem_integers_of_mem_riemannRochSpace (hcoeff P hPne i) hw⟩ = 0 := by
        rw [(P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i),
          (P i).valuation_lt_one_iff_ord_pos hw0]; exact hKw i hi
      have hw'_zero := hev.trans hw_zero
      rwa [(P (e i)).evalAtRational_eq_zero_iff_valuation_lt_one (hP (e i)),
        (P (e i)).valuation_lt_one_iff_ord_pos hw'_ne0] at hw'_zero
    exact ⟨Units.mk0 w'.1 hw'_ne0,
      hprinc_of_zeros (P ∘ e) (hPinj.comp e.injective) (fun i ↦ hP (e i)) (fun i ↦ hPne (e i))
        w'.2 hw'_ne0 hKw'⟩

/-- Class-group formulation of the zero-set principality criterion:
`h.picZeroMap (∑ i ∈ K, ofPoint (P (e i))) = 0`. -/
theorem picZeroMap_sum_of_goppaEvalCode_eq [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
    {ι : Type*} [Finite ι] {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace)
    (hPsurj : ∀ Q : Place k F, Q.degree = 1 → Q ≠ h.inftyPlace → ∃ i, P i = Q)
    (e : Equiv.Perm ι) {m : ℕ} (hm : m ≤ (2 ^ n) ^ 3 / 2)
    (hcode : h.onePointCode hP hPne (m : ℤ) =
      h.onePointCode (fun i ↦ hP (e i)) (fun i ↦ hPne (e i)) (m : ℤ))
    {K : Finset ι} (hK : K.card = m) {w : F}
    (hw : w ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) (hw0 : w ≠ 0)
    (hKw : ∀ i ∈ K, 0 < (P i).ord w) :
    h.picZeroMap (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = 0 := by
  obtain ⟨u, hu⟩ := h.exists_principal_sum_of_goppaEvalCode_eq hk hPinj hP hPne hPsurj e hm hcode
    hK hw hw0 hKw
  have hdegK : Divisor.degree (∑ i ∈ K, WeilDivisor.ofPoint (P (e i))) = (m : ℤ) := by
    rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [Divisor.degree_ofPoint, hP (e i), Nat.cast_one],
      Finset.sum_const, nsmul_eq_mul, mul_one, hK]
  rw [h.picZeroMap_eq_zero_iff, hdegK, sub_eq_neg_add, ← neg_smul]
  exact ⟨u, hu⟩

end IsAbdonTorresCoordinates

/-! ### 3. The Artin–Schreier Image and Principal Divisors of Shifted Coordinates `z_β - γ` -/

/-- The Artin–Schreier image `S = {δ^2 + δ | δ ∈ k}` inside a finite field `k`. -/
noncomputable def artinSchreierImage (k : Type*) [Field k] [Finite k] : Finset k :=
  (Set.toFinite {γ : k | ∃ δ : k, δ ^ 2 + δ = γ}).toFinset

theorem artinSchreierImage_def (k : Type*) [Field k] [Finite k] :
    artinSchreierImage k = (Set.toFinite {γ : k | ∃ δ : k, δ ^ 2 + δ = γ}).toFinset := by rfl

@[simp] theorem mem_artinSchreierImage_iff {k : Type*} [Field k] [Finite k] {γ : k} :
    γ ∈ artinSchreierImage k ↔ ∃ δ : k, δ ^ 2 + δ = γ := by simp [artinSchreierImage]

private lemma sq_add_self_eq_iff {k : Type*} [Field k] [CharP k 2] (w δ : k) :
    w ^ 2 + w = δ ^ 2 + δ ↔ w = δ ∨ w = δ + 1 := by
  constructor
  · intro hfw
    have hfac : (w + δ) * (w + δ + 1) = 0 := by
      calc (w + δ) * (w + δ + 1) = (w ^ 2 + w) + (δ ^ 2 + δ) + 2 * (w * δ) := by ring
        _ = 0 := by rw [hfw, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero, zero_mul, zero_add]
    exact (mul_eq_zero.mp hfac).imp CharTwo.add_eq_zero.mp fun h2 ↦
      CharTwo.add_eq_zero.mp (by rwa [add_assoc] at h2)
  · rintro (rfl | rfl)
    · rfl
    · rw [add_pow_expChar _ _ 2, one_pow]
      have h1 : (1 : k) + 1 = 0 := CharTwo.add_self_eq_zero 1; linear_combination h1

/-- Over a finite field `k` of characteristic `2` with `|k| = (2^n)^2`, the Artin–Schreier image
`{δ^2 + δ | δ ∈ k}` has cardinality `(2^n)^2 / 2`. -/
theorem card_artinSchreierImage {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hk : Nat.card k = (2 ^ n) ^ 2) :
    (artinSchreierImage k).card = (2 ^ n) ^ 2 / 2 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  let f : k → k := fun δ ↦ δ ^ 2 + δ
  have himg : artinSchreierImage k = Finset.univ.image f := by ext γ; simp [f]
  have hfib : ∀ γ ∈ Finset.univ.image f, (Finset.univ.filter fun δ ↦ f δ = γ).card = 2 := by
    intro γ hγ; obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hγ
    have hset : Finset.univ.filter (fun w : k ↦ f w = f δ) = {δ, δ + 1} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f, sq_add_self_eq_iff]
    rw [hset, Finset.card_pair fun h0 ↦ one_ne_zero (by linear_combination -h0)]
  have hcard := Finset.card_eq_sum_card_image f (Finset.univ : Finset k)
  rw [Finset.card_univ, Fintype.card_eq_nat_card, hk,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ← himg] at hcard; omega

/-- Over `𝔽_{(2^n)^2}` (`1 ≤ n`), every fiber `T_{β^(2^n+1)}` is contained in the Artin–Schreier
image `{δ^2 + δ | δ ∈ k}`. -/
theorem abdonTorresFiber_pow_subset_artinSchreierImage {k : Type*} [Field k] [Finite k] [CharP k 2]
    {n : ℕ} (hn : 1 ≤ n) (hk : Nat.card k = (2 ^ n) ^ 2) (β : k) :
    abdonTorresFiber k n (β ^ (2 ^ n + 1)) ⊆ artinSchreierImage k := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hnorm : (β ^ (2 ^ n + 1)) ^ (2 ^ n) = β ^ (2 ^ n + 1) :=
    CharTwo.add_eq_zero.mp (pow_succ_two_pow_pow_add_self hk β)
  set S : Finset k := Finset.univ.filter fun v : k ↦ v ^ (2 ^ n) + v = β ^ (2 ^ n + 1)
  have hScard : S.card = 2 ^ n := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun v ↦ v ^ (2 ^ n) + v = β ^ (2 ^ n + 1))
        fun v ↦ by simp [S])]
    exact FiniteField.natCard_pow_add_self_eq (p := 2) hk hnorm
  let f : k → k := fun v ↦ v ^ 2 + v
  have hf_sub : S.image f ⊆ abdonTorresFiber k n (β ^ (2 ^ n + 1)) := fun b hb ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    rw [mem_abdonTorresFiber, eval_abdonTorresPoly_sq_add_self hn, (Finset.mem_filter.mp hv).2]
  have hfib : ∀ b ∈ S.image f, ({w ∈ S | f w = b} : Finset k).card ≤ 2 := fun b hb ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
    refine (Finset.card_le_card (t := {v, v + 1}) fun w hw ↦ ?_).trans Finset.card_le_two
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (sq_add_self_eq_iff w v).mp (Finset.mem_filter.mp hw).2
  have hle_sum : 2 ^ n ≤ (S.image f).card * 2 := by
    rw [← hScard, Finset.card_eq_sum_card_image f S]
    simpa [smul_eq_mul] using Finset.sum_le_sum hfib
  have hcard_ge : 2 ^ (n - 1) ≤ (S.image f).card := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ] at hle_sum; rw [Nat.add_sub_cancel]; omega
  have heq : S.image f = abdonTorresFiber k n (β ^ (2 ^ n + 1)) :=
    Finset.eq_of_subset_of_card_le hf_sub
      (by rw [card_abdonTorresFiber_pow hn hk β]; exact hcard_ge)
  intro γ hγ; rw [← heq] at hγ
  obtain ⟨δ, -, rfl⟩ := Finset.mem_image.mp hγ
  exact mem_artinSchreierImage_iff.mpr ⟨δ, rfl⟩

private lemma pow_card_sq_eq {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) (a : k) : a ^ ((2 ^ n) ^ 2) = a := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [← hk, ← Fintype.card_eq_nat_card]; exact FiniteField.pow_card a

private lemma one_lt_two_pow_of_card_sq {k : Type*} [Field k] [Finite k] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) : 1 < 2 ^ n := by
  let _ : Fintype k := Fintype.ofFinite k
  have h1 := Fintype.one_lt_card (α := k); rw [Fintype.card_eq_nat_card, hk] at h1
  by_contra hle; push Not at hle
  have := Nat.mul_le_mul hle hle; rw [← sq, one_mul] at this; omega

private lemma card_pow_succ_eq {k : Type*} [Field k] [Finite k] [DecidableEq k] {n : ℕ}
    (hk : Nat.card k = (2 ^ n) ^ 2) {u : k} (hu0 : u ≠ 0) (hu : u ^ (2 ^ n) = u) :
    let _ : Fintype k := Fintype.ofFinite k
    (Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = u).card = 2 ^ n + 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  dsimp only
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord_g : orderOf g = (2 ^ n) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      Fintype.card_eq_nat_card, hk]
  have h1lt : 1 < 2 ^ n := one_lt_two_pow_of_card_sq hk
  have h1le : 1 ≤ 2 ^ n := by omega
  have h1le_sq : 1 ≤ (2 ^ n) ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 u hu0))
  have hpow : g ^ (m * (2 ^ n - 1 : ℤ)) = 1 := by
    rw [zpow_mul, hm]; apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_one, Units.val_mk0,
      show (2 ^ n - 1 : ℤ) = ((2 ^ n - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one], zpow_natCast]
    exact mul_right_cancel₀ hu0 (by rw [← pow_succ, Nat.sub_add_cancel h1le, hu, one_mul])
  have hdvd : ((2 ^ n) ^ 2 - 1 : ℤ) ∣ m * (2 ^ n - 1 : ℤ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hpow
    rwa [hord_g, Nat.cast_sub h1le_sq, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      at h1
  obtain ⟨r, hr⟩ := hdvd
  rw [show ((2 ^ n) ^ 2 - 1 : ℤ) = (2 ^ n + 1 : ℤ) * (2 ^ n - 1 : ℤ) by ring] at hr
  have hne1 : (2 ^ n - 1 : ℤ) ≠ 0 := by
    have h2z : (1 : ℤ) < ((2 ^ n : ℕ) : ℤ) := Nat.one_lt_cast.mpr h1lt
    push_cast at h2z; omega
  have hmr : m = (2 ^ n + 1 : ℤ) * r := mul_right_cancel₀ hne1 (by linear_combination hr)
  set θ : k := ((g ^ r : kˣ) : k)
  have hθ : θ ^ (2 ^ n + 1) = u := by
    dsimp only [θ]; rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm,
      show ((2 ^ n + 1 : ℕ) : ℤ) * r = m by push_cast; exact hmr.symm, hm, Units.val_mk0]
  have hθ0 : θ ≠ 0 := fun h0 ↦ hu0 (by rw [← hθ, h0, zero_pow (by positivity)])
  set ζ : kˣ := g ^ (2 ^ n - 1)
  have hord_ζ : orderOf ζ = 2 ^ n + 1 := by
    rw [orderOf_pow, hord_g, show (2 ^ n) ^ 2 - 1 = (2 ^ n - 1) * (2 ^ n + 1) by
      zify [h1le, h1le_sq]; ring, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]
  set U := Finset.univ.filter fun a : k ↦ a ^ (2 ^ n + 1) = u
  have hle : U.card ≤ 2 ^ n + 1 := by
    have hsub : U.val ≤ (X ^ (2 ^ n + 1) - C u : k[X]).roots :=
      (Multiset.le_iff_subset U.nodup).mpr fun a ha ↦
        (mem_roots (X_pow_sub_C_ne_zero (by positivity) u)).mpr <| by
          simp [(Finset.mem_filter.mp ha).2, IsRoot.def]
    have := (Multiset.card_le_card hsub).trans (card_roots' _)
    rwa [natDegree_X_pow_sub_C] at this
  let φ : Fin (2 ^ n + 1) → k := fun j ↦ ((ζ ^ (j : ℕ) : kˣ) : k) * θ
  have hζ_pow : ζ ^ (2 ^ n + 1) = 1 := hord_ζ ▸ pow_orderOf_eq_one ζ
  have hφ_mem : ∀ j, φ j ∈ U := fun j ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp only [φ]; rw [mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (j : ℕ), pow_mul,
      hζ_pow, one_pow, Units.val_one, one_mul, hθ]⟩
  have hφ_inj : Function.Injective φ := fun j₁ j₂ heq ↦ Fin.ext <| by
    have hmod := pow_inj_mod.mp
      (Units.ext (mul_right_cancel₀ hθ0 heq) : ζ ^ (j₁ : ℕ) = ζ ^ (j₂ : ℕ))
    rwa [hord_ζ, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
  have hge : 2 ^ n + 1 ≤ U.card := by
    have := Finset.card_le_card (show Finset.univ.image φ ⊆ U from fun a ha ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha; exact hφ_mem j)
    rwa [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin] at this
  omega

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

/-- The shifted coordinate `z_β = y + β^2 x^2 + β x` for `β ∈ k`. -/
def shiftedY (_h : IsAbdonTorresCoordinates k n x y) (β : k) : F :=
  y + algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x

theorem shiftedY_def (β : k) :
    h.shiftedY β = y + algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x := by rfl

private lemma shiftedY_sub_C_mem_integers {Q : Place k F} (hQ : Q ≠ h.inftyPlace) (β γ : k) :
    h.shiftedY β - algebraMap k F γ ∈ Q.integers := by
  rw [h.shiftedY_def]
  exact sub_mem (add_mem (add_mem (h.y_mem_integers_of_ne_inftyPlace hQ)
    (mul_mem (Q.algebraMap_mem_integers _) (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQ) 2)))
    (mul_mem (Q.algebraMap_mem_integers _) (h.x_mem_integers_of_ne_inftyPlace hQ)))
    (Q.algebraMap_mem_integers γ)

private lemma ord_inftyPlace_shiftedY (β : k) :
    h.inftyPlace.ord (h.shiftedY β) = -((2 ^ n + 1 : ℕ) : ℤ) := by
  have hy_ord := h.ord_inftyPlace_y; have hx_ord := h.ord_inftyPlace_x
  have h2n : (2 ^ n : ℤ) = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le; rw [Nat.add_sub_cancel, pow_succ]; ring
  have htail_ge : -(2 ^ n : ℤ) ≤ h.inftyPlace.ord
      (algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x) := by
    by_cases hβ : β = 0
    · simp [hβ]
    · have h1_ord : h.inftyPlace.ord (algebraMap k F (β ^ 2) * x ^ 2) = -(2 ^ n : ℤ) := by
        rw [h.inftyPlace.ord_mul ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hβ))
            (pow_ne_zero 2 h.transcendental_x.ne_zero),
          h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _), zero_add,
          h.inftyPlace.ord_pow, hx_ord, h2n]; ring
      have h2_ord : h.inftyPlace.ord (algebraMap k F β * x) = -(2 ^ (n - 1) : ℤ) := by
        rw [h.inftyPlace.ord_mul ((_root_.map_ne_zero _).mpr hβ) h.transcendental_x.ne_zero,
          h.inftyPlace.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _), zero_add, hx_ord]
      have hlt : h.inftyPlace.ord (algebraMap k F (β ^ 2) * x ^ 2) <
          h.inftyPlace.ord (algebraMap k F β * x) := by
        rw [h1_ord, h2_ord, h2n]; linarith [show (0 : ℤ) < 2 ^ (n - 1) by positivity]
      rw [h.inftyPlace.ord_add_eq_min_of_ord_ne
        (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hβ))
          (pow_ne_zero 2 h.transcendental_x.ne_zero))
        (mul_ne_zero ((_root_.map_ne_zero _).mpr hβ) h.transcendental_x.ne_zero) hlt.ne,
        min_eq_left hlt.le, h1_ord]
  rw [h.shiftedY_def, add_assoc]
  by_cases htail0 : algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x = 0
  · rw [htail0, add_zero, hy_ord]
  · have hlt : h.inftyPlace.ord y <
        h.inftyPlace.ord (algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x) := by
      rw [hy_ord]; push_cast at htail_ge ⊢; omega
    rw [h.inftyPlace.ord_add_eq_min_of_ord_ne h.transcendental_y.ne_zero htail0 hlt.ne,
      min_eq_left hlt.le, hy_ord]

theorem shiftedY_sub_C_ne_zero (β γ : k) : h.shiftedY β - algebraMap k F γ ≠ 0 := fun h0 ↦ by
  have hord := h.ord_inftyPlace_sub_C_local
    (by rw [h.ord_inftyPlace_shiftedY β]; exact neg_neg_of_pos (by positivity)) γ
  rw [h0, h.inftyPlace.ord_zero, h.ord_inftyPlace_shiftedY β] at hord
  exact (neg_neg_of_pos (by positivity : (0 : ℤ) < ((2 ^ n + 1 : ℕ) : ℤ))).ne' hord

private lemma eval_abdonTorresPoly_shiftedY [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2) (β : k) :
    (abdonTorresPoly F n).eval (h.shiftedY β) =
      (x + algebraMap k F (β ^ (2 ^ n))) ^ (2 ^ n + 1) +
        algebraMap k F (β ^ (2 ^ n + 1)) := by
  have := h.char_two; have := h.charP_top
  have hbx : (abdonTorresPoly F n).eval
      (algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x) =
      (algebraMap k F β * x) ^ (2 ^ n) + algebraMap k F β * x := by
    rw [show algebraMap k F (β ^ 2) * x ^ 2 + algebraMap k F β * x =
      (algebraMap k F β * x) ^ 2 + (algebraMap k F β * x) by rw [mul_pow, map_pow],
      eval_abdonTorresPoly_sq_add_self h.one_le]
  rw [h.shiftedY_def, add_assoc, eval_abdonTorresPoly_add, h.eval_equation, hbx, mul_pow, ← map_pow]
  have hexp : (x + algebraMap k F (β ^ (2 ^ n))) ^ (2 ^ n + 1) =
      x ^ (2 ^ n + 1) + algebraMap k F (β ^ (2 ^ n)) * x ^ (2 ^ n) +
        algebraMap k F β * x + algebraMap k F (β ^ (2 ^ n + 1)) := by
    rw [pow_succ, add_pow_expChar_pow _ _ 2 n, ← map_pow, ← pow_mul, ← sq, pow_card_sq_eq hk β]
    calc (x ^ (2 ^ n) + algebraMap k F β) * (x + algebraMap k F (β ^ (2 ^ n)))
        = x ^ (2 ^ n + 1) + algebraMap k F (β ^ (2 ^ n)) * x ^ (2 ^ n) +
            algebraMap k F β * x + algebraMap k F β * algebraMap k F (β ^ (2 ^ n)) := by
          rw [pow_succ]; ring
      _ = x ^ (2 ^ n + 1) + algebraMap k F (β ^ (2 ^ n)) * x ^ (2 ^ n) +
            algebraMap k F β * x + algebraMap k F (β ^ (2 ^ n + 1)) := by
          rw [← map_mul, ← pow_succ']
  rw [hexp, add_assoc _ (algebraMap k F (β ^ (2 ^ n + 1))), CharTwo.add_self_eq_zero, add_zero,
    add_assoc]

section ShiftedYDivisors

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

private lemma eval_shiftedY_sub_C_eq {β γ : k} {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1))
    (hmem : h.shiftedY β - algebraMap k F γ ∈ (h.affinePlace hb).integers) :
    (h.affinePlace hb).evalAtRational (h.degree_affinePlace hk hb)
        ⟨h.shiftedY β - algebraMap k F γ, hmem⟩ = b + β ^ 2 * a ^ 2 + β * a - γ := by
  set P := h.affinePlace hb
  have hxP := h.x_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  have hyP := h.y_mem_integers_of_ne_inftyPlace (h.affinePlace_ne_inftyPlace hb)
  rw [show (⟨h.shiftedY β - algebraMap k F γ, hmem⟩ : P.integers) =
      ⟨y, hyP⟩ + algebraMap k P.integers (β ^ 2) * ⟨x, hxP⟩ ^ 2 +
        algebraMap k P.integers β * ⟨x, hxP⟩ - algebraMap k P.integers γ from Subtype.ext rfl,
    map_sub, map_add, map_add, map_mul, map_mul, Place.evalAtRational_algebraMap,
    Place.evalAtRational_algebraMap, Place.evalAtRational_algebraMap, map_pow,
    h.evalAtRational_affinePlace_x hk hb, h.evalAtRational_affinePlace_y hk hb]

private lemma shiftedY_zero_eval_eq {β γ : k} {Q : Place k F}
    (hQval : Q.valuation (h.shiftedY β - algebraMap k F γ) < 1) :
    Q.valuation ((x + algebraMap k F (β ^ (2 ^ n))) ^ (2 ^ n + 1) -
      algebraMap k F ((abdonTorresPoly k n).eval γ + β ^ (2 ^ n + 1))) < 1 := by
  have := h.char_two; have := h.charP_top
  rw [show (x + algebraMap k F (β ^ (2 ^ n))) ^ (2 ^ n + 1) -
      algebraMap k F ((abdonTorresPoly k n).eval γ + β ^ (2 ^ n + 1)) =
      (abdonTorresPoly F n).eval (h.shiftedY β - algebraMap k F γ) by
    rw [eval_abdonTorresPoly_sub, h.eval_abdonTorresPoly_shiftedY hk β,
      ← map_abdonTorresPoly (algebraMap k F), eval_map_apply, map_add, CharTwo.sub_eq_add,
      CharTwo.sub_eq_add]; abel_nf, eval_abdonTorresPoly]
  exact Q.valuation.map_sum_lt one_ne_zero fun j _ ↦ by
    rw [map_pow]; exact pow_lt_one₀ zero_le hQval (Nat.two_pow_pos j).ne'

/-- The affine curve equation holds for `(β^(2^n), γ + β^(2·2^n + 2) + β^(2^n + 1))` whenever
`γ ∈ T_{β^(2^n + 1)}`. -/
theorem eval_shiftedY_fiber_point {β γ : k}
    (hγ : γ ∈ abdonTorresFiber k n (β ^ (2 ^ n + 1))) :
    (abdonTorresPoly k n).eval (γ + β ^ (2 * 2 ^ n + 2) + β ^ (2 ^ n + 1)) =
      (β ^ (2 ^ n)) ^ (2 ^ n + 1) := by
  have := h.char_two
  rw [add_assoc, eval_abdonTorresPoly_add, mem_abdonTorresFiber.mp hγ,
    show β ^ (2 * 2 ^ n + 2) + β ^ (2 ^ n + 1) = (β ^ (2 ^ n + 1)) ^ 2 + β ^ (2 ^ n + 1) by
      rw [← pow_mul]; congr 1; ring,
    eval_abdonTorresPoly_sq_add_self h.one_le, pow_succ_two_pow_pow_add_self hk β, add_zero]
  symm
  rw [pow_succ, ← pow_mul, ← sq, pow_card_sq_eq hk β, ← pow_succ']

/-- **Principal divisor of `z_β - γ` for `γ ∈ T_{β^(2^n+1)}`**:
`(z_β - γ) = (2^n + 1)(P_{β^(2^n), γ + β^(2·2^n + 2) + β^(2^n + 1)} - P_∞)`. -/
theorem principal_shiftedY_sub_C_of_mem_fiber {β γ : k}
    (hγ : γ ∈ abdonTorresFiber k n (β ^ (2 ^ n + 1))) :
    Divisor.principal h.isFunctionField
        (Units.mk0 (h.shiftedY β - algebraMap k F γ) (h.shiftedY_sub_C_ne_zero β γ)) =
      ((2 ^ n + 1 : ℕ) : ℤ) •
        (WeilDivisor.ofPoint (h.affinePlace (h.eval_shiftedY_fiber_point hk hγ)) -
          WeilDivisor.ofPoint h.inftyPlace) := by
  classical
  have := h.char_two; have := h.charP_top
  have hb := h.eval_shiftedY_fiber_point hk hγ
  set a₀ : k := β ^ (2 ^ n)
  set b₀ : k := γ + β ^ (2 * 2 ^ n + 2) + β ^ (2 ^ n + 1)
  set P₀ := h.affinePlace hb
  set u : Fˣ := Units.mk0 (h.shiftedY β - algebraMap k F γ) (h.shiftedY_sub_C_ne_zero β γ)
  have hord_inf : h.inftyPlace.ord (u : F) = -((2 ^ n + 1 : ℕ) : ℤ) := by
    rw [Units.val_mk0, h.ord_inftyPlace_sub_C_local
      (by rw [h.ord_inftyPlace_shiftedY β]; exact neg_neg_of_pos (by positivity)),
      h.ord_inftyPlace_shiftedY β]
  have hord_out : ∀ Q : Place k F, Q ≠ h.inftyPlace → Q ≠ P₀ → Q.ord (u : F) = 0 := by
    intro Q hQinf hQP₀
    have hnn := Q.mem_integers_iff_ord_nonneg.mp (h.shiftedY_sub_C_mem_integers hQinf β γ)
    by_contra hne0
    have hv_lt : Q.valuation (h.shiftedY β - algebraMap k F γ) < 1 := by
      change Q.valuation (u : F) < 1
      rw [Q.valuation_eq_exp_neg_ord u.ne_zero, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact neg_neg_of_pos (lt_of_le_of_ne hnn (Ne.symm hne0))
    have hxpow_lt := h.shiftedY_zero_eval_eq hk hv_lt
    rw [mem_abdonTorresFiber.mp hγ, CharTwo.add_self_eq_zero, map_zero, sub_zero] at hxpow_lt
    have hx_lt : Q.valuation (x - algebraMap k F a₀) < 1 := by
      rw [CharTwo.sub_eq_add]; by_contra! hx_ge
      exact not_lt_of_ge (map_pow Q.valuation (x + algebraMap k F a₀) (2 ^ n + 1) ▸
        one_le_pow₀ hx_ge) hxpow_lt
    have hy_lt : Q.valuation (y - algebraMap k F b₀) < 1 := by
      have hdecomp : y - algebraMap k F b₀ =
          (h.shiftedY β - algebraMap k F γ) +
            algebraMap k F (β ^ 2) * (x - algebraMap k F a₀) ^ 2 +
            algebraMap k F β * (x - algebraMap k F a₀) := by
        rw [h.shiftedY_def, CharTwo.sub_eq_add x, add_pow_expChar _ _ 2,
          show algebraMap k F b₀ = algebraMap k F γ + algebraMap k F (β ^ 2) *
              algebraMap k F a₀ ^ 2 + algebraMap k F β * algebraMap k F a₀ by
            dsimp only [b₀, a₀]; rw [map_add, map_add, ← map_pow, ← map_mul, ← pow_mul, ← pow_add,
              show 2 + 2 ^ n * 2 = 2 * 2 ^ n + 2 by ring, ← map_mul, ← pow_succ' β],
          CharTwo.sub_eq_add, CharTwo.sub_eq_add]; ring_nf; simp [CharTwo.two_eq_zero]
      rw [hdecomp]
      refine Valuation.map_add_lt _ (Valuation.map_add_lt _ hv_lt ?_) ?_
      · rw [map_mul, map_pow Q.valuation]
        exact (mul_le_mul_of_nonneg_right (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers _))
          zero_le).trans_lt (by rw [one_mul]; exact pow_lt_one₀ zero_le hx_lt (by decide))
      · rw [map_mul]
        exact (mul_le_mul_of_nonneg_right (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers _))
          zero_le).trans_lt (by simpa using hx_lt)
    exact hQP₀ (h.eq_affinePlace_of_valuation_lt_one hk hb hx_lt hy_lt)
  have hsupp : (Divisor.principal h.isFunctionField u).support ⊆ {P₀, h.inftyPlace} := fun Q hQ ↦ by
    rw [Divisor.mem_support_principal_iff] at hQ; rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hnot; exact hQ (hord_out Q hnot.2 hnot.1)
  have hdeg0 := Divisor.degree_principal h.isFunctionField u
  rw [Divisor.degree_eq_sum_support, Finset.sum_subset hsupp (fun Q _ hQnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hQnot, zero_mul]),
    Finset.sum_pair (h.affinePlace_ne_inftyPlace hb), ← WeilDivisor.coeff, ← WeilDivisor.coeff,
    Divisor.coeff_principal, Divisor.coeff_principal, hord_inf, h.degree_inftyPlace,
    h.degree_affinePlace hk hb] at hdeg0
  have hord_P₀ : P₀.ord (u : F) = ((2 ^ n + 1 : ℕ) : ℤ) := by push_cast at hdeg0 ⊢; linarith
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]
  by_cases hQ₁ : Q = P₀
  · subst hQ₁; rw [hord_P₀, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb), sub_zero, mul_one]
  · by_cases hQ₂ : Q = h.inftyPlace
    · subst hQ₂; rw [hord_inf, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
        WeilDivisor.coeff_ofPoint_self]; ring
    · rw [hord_out Q hQ₂ hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
        WeilDivisor.coeff_ofPoint_of_ne hQ₂, sub_self, mul_zero]

/-- **Every rational place has `(2^n + 1)`-torsion image in `Pic⁰(F)`**: for every degree-$1$ place
`Q` of `F`, `(2^n + 1) • h.picZeroMap (WeilDivisor.ofPoint Q) = 0`. -/
theorem succ_two_pow_nsmul_picZeroMap_ofPoint {Q : Place k F} (hQ : Q.degree = 1) :
    (2 ^ n + 1) • h.picZeroMap (WeilDivisor.ofPoint Q) = 0 := by
  have := h.char_two
  rcases h.eq_inftyPlace_or_exists_affinePlace hk hQ with rfl | ⟨a, b, hb, rfl⟩
  · simp
  · set β : k := a ^ (2 ^ n)
    have hβq : β ^ (2 ^ n) = a := by dsimp only [β]; rw [← pow_mul, ← sq, pow_card_sq_eq hk a]
    set γ : k := b + β ^ (2 * 2 ^ n + 2) + β ^ (2 ^ n + 1)
    have hγ_mem : γ ∈ abdonTorresFiber k n (β ^ (2 ^ n + 1)) := by
      rw [mem_abdonTorresFiber]
      dsimp only [γ]
      rw [add_assoc, eval_abdonTorresPoly_add, hb,
        show β ^ (2 * 2 ^ n + 2) + β ^ (2 ^ n + 1) = (β ^ (2 ^ n + 1)) ^ 2 + β ^ (2 ^ n + 1) by
          rw [← pow_mul]; congr 1; ring,
        eval_abdonTorresPoly_sq_add_self h.one_le, pow_succ_two_pow_pow_add_self hk β, add_zero,
        show β ^ (2 ^ n + 1) = a ^ (2 ^ n + 1) by
          dsimp only [β]; rw [pow_succ, ← pow_mul, ← sq, pow_card_sq_eq hk a, ← pow_succ']]
    have hplace_eq : h.affinePlace (h.eval_shiftedY_fiber_point hk hγ_mem) = h.affinePlace hb :=
      (h.affinePlace_inj _ _).mpr ⟨hβq, by dsimp only [γ]; ring_nf; simp [CharTwo.two_eq_zero]⟩
    rw [← map_nsmul, h.picZeroMap_eq_zero_iff]
    refine ⟨Units.mk0 (h.shiftedY β - algebraMap k F γ) (h.shiftedY_sub_C_ne_zero β γ), ?_⟩
    rw [h.principal_shiftedY_sub_C_of_mem_fiber hk hγ_mem, hplace_eq, map_nsmul,
      Divisor.degree_ofPoint, h.degree_affinePlace hk hb, nsmul_eq_mul, Nat.cast_one, mul_one,
      smul_sub, ← natCast_zsmul]

/-- **Principal divisor of `z_β - γ` for `γ ∈ S \ T_{β^(2^n+1)}`**: there exists a `Finset` of
`2^n + 1` distinct finite rational places `S_γ` such that
`(z_β - γ) = -(2^n + 1) P_∞ + ∑_{Q ∈ S_γ} Q`. -/
theorem principal_shiftedY_sub_C_of_mem_sdiff {β γ : k}
    (hγS : γ ∈ artinSchreierImage k) (hγnot : γ ∉ abdonTorresFiber k n (β ^ (2 ^ n + 1))) :
    ∃ S : Finset (Place k F), S.card = 2 ^ n + 1 ∧
      (∀ Q ∈ S, Q.degree = 1 ∧ Q ≠ h.inftyPlace) ∧
      Divisor.principal h.isFunctionField
          (Units.mk0 (h.shiftedY β - algebraMap k F γ) (h.shiftedY_sub_C_ne_zero β γ)) =
        -((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
          ∑ Q ∈ S, WeilDivisor.ofPoint Q := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have := h.char_two; have := h.charP_top
  obtain ⟨δ, rfl⟩ := mem_artinSchreierImage_iff.mp hγS
  set e : k := (abdonTorresPoly k n).eval (δ ^ 2 + δ) + β ^ (2 ^ n + 1)
  have he0 : e ≠ 0 := fun h0 ↦ hγnot (mem_abdonTorresFiber.mpr (CharTwo.add_eq_zero.mp h0))
  have he_fix : e ^ (2 ^ n) = e := by
    dsimp only [e]; rw [add_pow_expChar_pow _ _ 2 n,
      CharTwo.add_eq_zero.mp (pow_succ_two_pow_pow_add_self hk β),
      eval_abdonTorresPoly_sq_add_self h.one_le δ, add_pow_expChar_pow _ _ 2 n,
      ← pow_mul, ← sq, pow_card_sq_eq hk δ, add_comm δ]
  set A : Finset k := Finset.univ.filter fun a : k ↦ (a + β ^ (2 ^ n)) ^ (2 ^ n + 1) = e
  have hAcard : A.card = 2 ^ n + 1 := by
    let shift : k ≃ k := Equiv.addRight (β ^ (2 ^ n))
    rw [show A = (Finset.univ.filter fun u : k ↦ u ^ (2 ^ n + 1) = e).map shift.symm.toEmbedding by
      ext a; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun ha ↦ ⟨a + β ^ (2 ^ n), ha, by simp [shift]⟩,
        fun ⟨u, hu, heq⟩ ↦ heq ▸ by simpa [shift] using hu⟩, Finset.card_map]
    exact card_pow_succ_eq hk he0 he_fix
  have hb_of_mem : ∀ a ∈ A,
      (abdonTorresPoly k n).eval ((δ ^ 2 + δ) + β ^ 2 * a ^ 2 + β * a) = a ^ (2 ^ n + 1) := by
    intro a ha
    rw [add_assoc, eval_abdonTorresPoly_add,
      show (abdonTorresPoly k n).eval (δ ^ 2 + δ) = e + β ^ (2 ^ n + 1) by
        dsimp only [e]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero],
      show β ^ 2 * a ^ 2 + β * a = (β * a) ^ 2 + β * a by ring,
      eval_abdonTorresPoly_sq_add_self h.one_le,
      ← (Finset.mem_filter.mp ha).2, pow_succ (a + β ^ (2 ^ n)), add_pow_expChar_pow _ _ 2 n,
      ← pow_mul, ← sq, pow_card_sq_eq hk β, mul_pow]
    have h1 : β * β ^ (2 ^ n) = β ^ (2 ^ n + 1) := by rw [pow_succ']
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    linear_combination h1 + ((β * a) ^ (2 ^ n) + β * a + β ^ (2 ^ n + 1)) * h2
  let mkP : {a : k // a ∈ A} → Place k F := fun a ↦ h.affinePlace (hb_of_mem a.1 a.2)
  have hmkP_inj : Function.Injective mkP := fun a₁ a₂ heq ↦
    Subtype.ext ((h.affinePlace_inj _ _).mp heq).1
  set S : Finset (Place k F) := A.attach.image mkP
  have hScard : S.card = 2 ^ n + 1 := by
    rw [Finset.card_image_of_injective _ hmkP_inj, Finset.card_attach, hAcard]
  have hSrat : ∀ Q ∈ S, Q.degree = 1 ∧ Q ≠ h.inftyPlace := fun Q hQ ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨h.degree_affinePlace hk _, h.affinePlace_ne_inftyPlace _⟩
  set u : Fˣ := Units.mk0 (h.shiftedY β - algebraMap k F (δ ^ 2 + δ))
    (h.shiftedY_sub_C_ne_zero β (δ ^ 2 + δ))
  have hord_inf : h.inftyPlace.ord (u : F) = -((2 ^ n + 1 : ℕ) : ℤ) := by
    rw [Units.val_mk0, h.ord_inftyPlace_sub_C_local
      (by rw [h.ord_inftyPlace_shiftedY β]; exact neg_neg_of_pos (by positivity)),
      h.ord_inftyPlace_shiftedY β]
  have hpos_S : ∀ Q ∈ S, 1 ≤ Q.ord (u : F) := fun Q hQ ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hQ
    have hmem := h.shiftedY_sub_C_mem_integers (h.affinePlace_ne_inftyPlace (hb_of_mem a.1 a.2))
      β (δ ^ 2 + δ)
    have hev := h.eval_shiftedY_sub_C_eq hk (β := β) (γ := δ ^ 2 + δ) (hb_of_mem a.1 a.2) hmem
    rw [show ((δ ^ 2 + δ) + β ^ 2 * a.1 ^ 2 + β * a.1) + β ^ 2 * a.1 ^ 2 + β * a.1 -
        (δ ^ 2 + δ) = 0 by rw [CharTwo.sub_eq_add]; ring_nf; simp [CharTwo.two_eq_zero]] at hev
    have hv := ((mkP a).evalAtRational_eq_zero_iff_valuation_lt_one
      (h.degree_affinePlace hk _) _).mp hev
    have := ((mkP a).valuation_lt_one_iff_ord_pos u.ne_zero).mp hv; omega
  exact ⟨S, hScard, hSrat, h.principal_eq_of_zeros hScard hSrat hord_inf.ge
    (fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.shiftedY_sub_C_mem_integers hQ β (δ ^ 2 + δ)))
    hpos_S⟩

end ShiftedYDivisors

end IsAbdonTorresCoordinates

/-! ### 5. Rational Algebraic Geometry Code Rigidity -/

section RationalCodeRigidity

/-- **Rational algebraic geometry code rigidity**: equal functional Goppa codes on `RatFunc k`
with `1 ≤ deg E = deg E' ≤ |ι| - 3` arise from a `k`-automorphism `σ : RatFunc k ≃ₐ[k] RatFunc k`
mapping `P i` to `P' i` for every `i`. -/
theorem exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq {k ι : Type*} [Field k] [Fintype ι]
    {P P' : ι → Place k (RatFunc k)} (hPinj : Function.Injective P)
    (hP'inj : Function.Injective P') (hP : ∀ i, (P i).degree = 1)
    (hP' : ∀ i, (P' i).degree = 1) {E E' : Divisor k (RatFunc k)}
    (hE : ∀ i, E.coeff (P i) = 0) (hE' : ∀ i, E'.coeff (P' i) = 0)
    (hEpos : 1 ≤ Divisor.degree E) (hdeg_eq : Divisor.degree E = Divisor.degree E')
    (hEub : Divisor.degree E ≤ (Fintype.card ι : ℤ) - 3)
    (hcode : Divisor.goppaEvalCode hP hE = Divisor.goppaEvalCode hP' hE') :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, ∀ i, σ • P i = P' i :=
  Divisor.exists_algEquiv_smul_eq_of_ratFunc_goppaEvalCode_eq hPinj hP'inj hP hP' hE hE' hEpos
    hdeg_eq hEub hcode

/-- **Affine rigidity for full-length rational Reed–Solomon codes**: if two enumerations
`x, x' : ι ≃ k` give the same rational Reed–Solomon code `C_L(P_x, m P_∞)` with
`1 ≤ m ≤ |ι| - 3`, then `x' i = a * x i + b` for some `a : kˣ` and `b : k`. -/
theorem exists_affine_of_ratFuncReedSolomonCode_eq {k ι : Type*} [Field k] [Fintype ι]
    {x x' : ι ≃ k} {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℤ) ≤ (Fintype.card ι : ℤ) - 3)
    (hcode : Divisor.ratFuncReedSolomonCode x m = Divisor.ratFuncReedSolomonCode x' m) :
    ∃ (a : kˣ) (b : k), ∀ i, x' i = (a : k) * x i + b :=
  Divisor.exists_affine_of_ratFuncReedSolomonCode_eq hm1 hm2 hcode

end RationalCodeRigidity

end Papers.arxiv_2511_21292
