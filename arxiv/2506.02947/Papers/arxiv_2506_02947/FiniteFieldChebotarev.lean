module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2506_02947.FiniteFieldCyclotomic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Chebotarëv's Theorem Over Finite Fields (Primitive Case) and Zhang's Bound

Finite-field Chebotarëv theorems, averaged cyclotomic Schur sum, alternative cyclotomic-sum proof
over characteristic-zero fields, improved bound `maxSchurModDiff p`, and Zhang's Theorem A from
Tarek Emmrich and Stefan Kunis, *Real and finite field versions of Chebotarev's theorem*
(`arXiv:2506.02947`, version `2025-09-30`, Sections 1 and 4), proved under standard Lean axioms.

## Main declarations & source correspondence (`main.tex`)

- `\label{shiftIndicesCharq}` (`lines 554–570`): `det_submatrix_fourierMatrix_scaleFin_pow`,
  `det_submatrix_fourierMatrix_scaleFin_pow_eq_zero_iff`,
  `det_submatrix_fourierMatrix_eq_zero_iff_forall_range`,
  `det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_range`,
  `det_submatrix_fourierMatrix_eq_zero_iff_forall_Ico`,
  `det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_Ico`.
- `\label{EvaluationSumOfSchur}` (`lines 605–668`) & `\label{remarkProof}` (`lines 670–683`):
  `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb`, `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb_ediv`,
  `schurZeroModCount_mul_sub_eval_one_ne_zero`, `not_cyclotomic_dvd_substPowAlgHom_via_sum`,
  `det_submatrix_fourierMatrix_ne_zero_via_cyclotomic_sum`.
- `\label{FourierFiniteFixedSets}` (`lines 701–724`): `tupleSortOrderEmb`,
  `not_cyclotomic_zmod_dvd_substPowAlgHom_of_not_dvd`,
  `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd`,
  `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd_ediv`,
  `det_submatrix_fourierMatrix_orderEmb_ne_zero_of_not_dvd`,
  `det_submatrix_fourierMatrix_ne_zero_of_not_dvd`,
  `det_submatrix_fourierMatrix_ne_zero_of_not_dvd_ediv`,
  `det_submatrix_galoisField_fourierMatrix_ne_zero_of_not_dvd`.
- `\label{FourierfiniteGreater}` (`lines 730–746`) & `\label{th:introFiniteF}` (`lines 239–242`):
  `maxSchurModDiff`, `maxSchurModDiff_def`, `maxSchurModDiff_eq_sup_ediv`,
  `natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff`,
  `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_maxSchurModDiff`,
  `det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt`,
  `det_submatrix_galoisField_fourierMatrix_ne_zero_of_maxSchurModDiff`,
  `exists_isPrimitiveRoot_galoisField`, `chebotarev_finiteField_sufficiently_large`,
  `chebotarev_finiteField_sufficiently_large_field`.
- Zhang's Theorem A (`lines 522–538`): `zhangGamma`, `zhangGamma_def`, `zhangGamma_eq_sup_div`,
  `eval_one_schurOfOrderEmb_le_zhangGamma`, `zhang_theorem_A`, `zhang_theorem_A_galoisField`,
  `not_cyclotomic_zmod_dvd_substPowAlgHom_of_zhangGamma_lt`,
  `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_zhangGamma_lt`.
- Source discrepancies: see `README.md#formalization-notes` for Table 1's `p = 3` entry.
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial

/-- Strictly increasing `OrderEmbedding` obtained by sorting an injective `a : Fin k → Fin p`. -/
def tupleSortOrderEmb {p k : ℕ} {a : Fin k → Fin p} (ha : Function.Injective a) :
    Fin k ↪o Fin p :=
  OrderEmbedding.ofStrictMono (a ∘ Tuple.sort a)
    ((Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective))

@[simp]
theorem tupleSortOrderEmb_apply {p k : ℕ} {a : Fin k → Fin p} (ha : Function.Injective a)
    (i : Fin k) : tupleSortOrderEmb ha i = a (Tuple.sort a i) := by simp [tupleSortOrderEmb]

private lemma pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {ω : M} {p : ℕ} (hω : ω ^ p = 1)
    (m : ℕ) : ω ^ (m % p) = ω ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hω, one_pow, one_mul]

private lemma vandermonde_pow_det_ne_zero {F : Type*} [Field F] {p k : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω p) {b : Fin k → Fin p} (hb : Function.Injective b) :
    (Matrix.vandermonde (fun j ↦ ω ^ (b j : ℕ))).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr fun heq ↦
      (Finset.mem_Ioi.mp hj).ne (hb (Fin.ext (hω.pow_inj (b j).isLt (b i).isLt heq))).symm

private lemma det_submatrix_fourierMatrix_tupleSort_eq {K : Type*} [CommRing K] {p k : ℕ} (ω : K)
    {a : Fin k → Fin p} (ha : Function.Injective a) (b : Fin k → Fin p) :
    ((fourierMatrix p ω).submatrix a b).det = ((Equiv.Perm.sign (Tuple.sort a).symm : ℤ) : K) *
      ((fourierMatrix p ω).submatrix (tupleSortOrderEmb ha) b).det := by
  rw [show (fourierMatrix p ω).submatrix a b =
    ((fourierMatrix p ω).submatrix (tupleSortOrderEmb ha) b).submatrix (Tuple.sort a).symm id by
      ext; simp, Matrix.det_permute]

private lemma sign_cast_ne_zero {R : Type*} [Ring R] [Nontrivial R] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign σ : ℤ) : R) ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma adjoinRoot_cyclotomic_pow_eq_one {R : Type*} [CommRing R] (p : ℕ) :
    (AdjoinRoot.root (cyclotomic p R)) ^ p = 1 := by
  have h0 := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one p R)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0

private lemma adjoinRoot_cyclotomic_of_injective {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : p.Prime) : Function.Injective (AdjoinRoot.of (cyclotomic p R)) := by
  rw [injective_iff_map_eq_zero]; intro z hz; by_contra hznz
  have hdeg := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hz) (C_ne_zero.mpr hznz)
  rw [natDegree_cyclotomic, Nat.totient_prime hp, natDegree_C] at hdeg
  have := hp.one_lt; omega

private lemma charP_adjoinRoot_zmod {q : ℕ} [Fact q.Prime] (P : (ZMod q)[X])
    [Fact (Irreducible P)] : CharP (AdjoinRoot P) q :=
  (RingHom.charP_iff (AdjoinRoot.of P) (AdjoinRoot.of P).injective q).mp (ZMod.charP q)

/-! ### 1. Frobenius column shifting in characteristic `q` -/

/-- Scaling columns by `q ^ l` mod `p` in char `q` raises a Fourier minor to the `q ^ l` power. -/
theorem det_submatrix_fourierMatrix_scaleFin_pow {K : Type*} [CommRing K] {p q k : ℕ}
    (hq : q.Prime) [CharP K q] {ω : K} (hω : ω ^ p = 1) (a b : Fin k → Fin p) (l : ℕ) :
    ((fourierMatrix p ω).submatrix a (scaleFin p (q ^ l) b)).det =
      ((fourierMatrix p ω).submatrix a b).det ^ (q ^ l) := by
  have : Fact q.Prime := ⟨hq⟩
  let f : K →+* K := iterateFrobenius K q l
  have hmap : ((fourierMatrix p ω).submatrix a b).map f =
      (fourierMatrix p ω).submatrix a (scaleFin p (q ^ l) b) := by
    ext i j; simp only [Matrix.map_apply, Matrix.submatrix_apply, fourierMatrix_apply,
      scaleFin_apply]
    change (ω ^ ((a i : ℕ) * (b j : ℕ))) ^ (q ^ l) = _
    rw [← pow_mul, mul_assoc, mul_comm (b j : ℕ) (q ^ l), pow_mul ω (a i : ℕ) (q ^ l * (b j : ℕ)),
      ← pow_mod_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow])
        (q ^ l * (b j : ℕ)), ← pow_mul]
  rw [← hmap, ← RingHom.mapMatrix_apply, ← f.map_det]; rfl

/-- Over a char-`q` field, scaling columns by `q ^ l` mod `p` preserves minor vanishing. -/
theorem det_submatrix_fourierMatrix_scaleFin_pow_eq_zero_iff {F : Type*} [Field F] {p q k : ℕ}
    (hq : q.Prime) [CharP F q] {ω : F} (hω : ω ^ p = 1) (a b : Fin k → Fin p) (l : ℕ) :
    ((fourierMatrix p ω).submatrix a (scaleFin p (q ^ l) b)).det = 0 ↔
      ((fourierMatrix p ω).submatrix a b).det = 0 := by
  rw [det_submatrix_fourierMatrix_scaleFin_pow hq hω a b l,
    pow_eq_zero_iff (pow_ne_zero l hq.ne_zero)]

/-- Over a char-`q` field (`1 < p`), a minor vanishes iff all `q ^ l`-shifted minors vanish. -/
theorem det_submatrix_fourierMatrix_eq_zero_iff_forall_range {F : Type*} [Field F] {p q k : ℕ}
    (hp : 1 < p) (hq : q.Prime) [CharP F q] {ω : F} (hω : ω ^ p = 1) (a b : Fin k → Fin p) :
    ((fourierMatrix p ω).submatrix a b).det = 0 ↔ ∀ l ∈ Finset.range (p - 1),
      ((fourierMatrix p ω).submatrix a (scaleFin p (q ^ l) b)).det = 0 :=
  ⟨fun h0 l _ ↦ (det_submatrix_fourierMatrix_scaleFin_pow_eq_zero_iff hq hω a b l).mpr h0,
    fun hall ↦ by simpa [scaleFin_one] using hall 0 (Finset.mem_range.mpr (Nat.sub_pos_of_lt hp))⟩

/-- Lemma `\label{shiftIndicesCharq}` on `finiteFieldFourierMatrix p P` for `P ∣ Φ_p`. -/
theorem det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_range {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {P : (ZMod q)[X]} (hP : P ∣ cyclotomic p (ZMod q))
    (hPirr : Irreducible P) (a b : Fin k → Fin p) :
    ((finiteFieldFourierMatrix p P).submatrix a b).det = 0 ↔ ∀ l ∈ Finset.range (p - 1),
      ((finiteFieldFourierMatrix p P).submatrix a (scaleFin p (q ^ l) b)).det = 0 := by
  have : Fact q.Prime := ⟨hq⟩; have : Fact (Irreducible P) := ⟨hPirr⟩
  have := charP_adjoinRoot_zmod P; rw [finiteFieldFourierMatrix_def]
  exact det_submatrix_fourierMatrix_eq_zero_iff_forall_range hp.one_lt hq
    (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq hP hPirr).pow_eq_one a b

/-- When `orderOf (q : ZMod p) = p - 1`, a minor vanishes iff all `l ∈ Ico 1 p` shifts vanish. -/
theorem det_submatrix_fourierMatrix_eq_zero_iff_forall_Ico {F : Type*} [Field F] {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) [CharP F q]
    {ω : F} (hω : ω ^ p = 1) (a b : Fin k → Fin p) :
    ((fourierMatrix p ω).submatrix a b).det = 0 ↔
      ∀ l ∈ Finset.Ico 1 p, ((fourierMatrix p ω).submatrix a (scaleFin p l b)).det = 0 := by
  have hbij := frobenius_pow_bijOn_Ico hp hq hpq hord
  have hmod : ∀ i : ℕ, scaleFin p (q ^ i % p) b = scaleFin p (q ^ i) b := fun _ ↦ by
    ext; simp [Nat.mod_mul_mod]
  rw [det_submatrix_fourierMatrix_eq_zero_iff_forall_range hp.one_lt hq hω a b]
  refine ⟨fun hall l hl ↦ ?_, fun hall i hi ↦ hmod i ▸ hall (q ^ i % p) (hbij.mapsTo hi)⟩
  obtain ⟨i, hi, rfl⟩ := hbij.surjOn hl; exact (hmod i).symm ▸ hall i hi

/-- Specialization of `det_submatrix_fourierMatrix_eq_zero_iff_forall_Ico` to `AdjoinRoot Φ_p`. -/
theorem det_submatrix_finiteFieldFourierMatrix_eq_zero_iff_forall_Ico {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (a b : Fin k → Fin p) :
    ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det = 0 ↔
      ∀ l ∈ Finset.Ico 1 p, ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a
        (scaleFin p l b)).det = 0 := by
  let Pbar := cyclotomic p (ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have hIrr := (irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord
  have : Fact (Irreducible Pbar) := ⟨hIrr⟩; have := charP_adjoinRoot_zmod Pbar
  rw [finiteFieldFourierMatrix_def]
  exact det_submatrix_fourierMatrix_eq_zero_iff_forall_Ico hp hq hpq hord
    (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq dvd_rfl hIrr).pow_eq_one a b

/-! ### 2. Averaged Schur sum in `ℤ[X]/(Φ_p(X))` -/

private lemma adjoinRoot_cyclotomic_sum_range_pow_mul_eq_zero {p : ℕ} (hp : p.Prime)
    {c : ℕ} (hc : ¬ p ∣ c) :
    ∑ i ∈ Finset.range p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ (c * i) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hζ := adjoinRoot_cyclotomic_pow_eq_one (R := ℤ) p
  have hc_nz : (c : ZMod p) ≠ 0 := fun h0 ↦ hc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hsum : ∑ i ∈ Finset.range p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ (c * i) =
      ∑ m ∈ Finset.range p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ m :=
    Finset.sum_bij (fun i _ ↦ (c * i) % p) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hp.pos))
      (fun i₁ hi₁ i₂ hi₂ hmod ↦ by
        have hz : ((c : ZMod p) * (i₁ : ZMod p)) = (c : ZMod p) * (i₂ : ZMod p) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]; exact hmod
        have hmeq := (ZMod.natCast_eq_natCast_iff i₁ i₂ p).mp (mul_left_cancel₀ hc_nz hz)
        exact hmeq.eq_of_lt_of_lt (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂))
      (fun m hm ↦ by
        let iz : ZMod p := (c : ZMod p)⁻¹ * (m : ZMod p)
        refine ⟨iz.val, Finset.mem_range.mpr iz.val_lt, ?_⟩
        have hmul : ((c * iz.val : ℕ) : ZMod p) = (m : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]; simp [iz, ← mul_assoc, mul_inv_cancel₀ hc_nz]
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)] using
          (ZMod.natCast_eq_natCast_iff (c * iz.val) m p).mp hmul)
      (fun i _ ↦ (pow_mod_of_pow_eq_one hζ (c * i)).symm)
  have h0 : AdjoinRoot.mk (cyclotomic p ℤ) (∑ m ∈ Finset.range p, (X : ℤ[X]) ^ m) = 0 := by
    rw [← cyclotomic_eq_sum_range ℤ hp]; exact AdjoinRoot.mk_self
  rw [map_sum] at h0; rw [hsum]; simpa [AdjoinRoot.mk_X] using h0

private lemma adjoinRoot_cyclotomic_sum_Ico_pow_mul {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∑ l ∈ Finset.Ico 1 p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ (l * d) =
      if p ∣ d then ((p : ℤ) - 1) else -1 := by
  have hζ := adjoinRoot_cyclotomic_pow_eq_one (R := ℤ) p
  split_ifs with hd
  · rcases hd with ⟨m, rfl⟩
    have hterm : ∀ l ∈ Finset.Ico 1 p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ (l * (p * m)) = 1 :=
      fun l _ ↦ by rw [show l * (p * m) = p * (l * m) by ring, pow_mul, hζ, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]; push_cast; rfl
  · have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      have := hp.pos; ext; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum' : ∑ l ∈ Finset.range p, (AdjoinRoot.root (cyclotomic p ℤ)) ^ (l * d) = 0 := by
      simpa only [mul_comm] using adjoinRoot_cyclotomic_sum_range_pow_mul_eq_zero hp hd
    rw [hrange, Finset.sum_insert (by simp), zero_mul, pow_zero] at hsum'
    simpa using eq_neg_of_add_eq_zero_right hsum'

private lemma mk_substPowAlgHom_schurOfOrderEmb (p : ℕ) {k : ℕ} (a : Fin k ↪o Fin p)
    (b : Fin k → Fin p) (l : ℕ) :
    AdjoinRoot.mk (cyclotomic p ℤ)
        (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a)) =
      ∑ μ ∈ (schurOfOrderEmb ℕ a).support,
        ((schurOfOrderEmb ℕ a).coeff μ : AdjoinRoot (cyclotomic p ℤ)) *
          (AdjoinRoot.root (cyclotomic p ℤ)) ^ (l * ∑ j : Fin k, μ j * (b j : ℕ)) := by
  have hζ := adjoinRoot_cyclotomic_pow_eq_one (R := ℤ) p
  have hs : schurOfOrderEmb ℤ a = ∑ μ ∈ (schurOfOrderEmb ℕ a).support,
      MvPolynomial.monomial μ ((schurOfOrderEmb ℕ a).coeff μ : ℤ) := by
    rw [← map_schurOfOrderEmb (Nat.castRingHom ℤ) a]
    conv_lhs => rw [MvPolynomial.as_sum (schurOfOrderEmb ℕ a)]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [MvPolynomial.map_monomial]
  rw [hs, map_sum, map_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [substPowAlgHom_monomial, ← C_mul_X_pow_eq_monomial, map_mul, AdjoinRoot.mk_C, eq_intCast,
    Int.cast_natCast, map_pow, AdjoinRoot.mk_X]; congr 1
  rw [← pow_mod_of_pow_eq_one hζ (∑ j : Fin k, μ j * (scaleFin p l b j : ℕ)),
    ← pow_mod_of_pow_eq_one hζ (l * ∑ j : Fin k, μ j * (b j : ℕ))]; congr 1
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [scaleFin_apply, Finset.mul_sum, mul_left_comm]
  · have : NeZero p := ⟨hp0⟩
    rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_sum, Nat.cast_mul, scaleFin_apply, ZMod.natCast_mod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma `\label{EvaluationSumOfSchur}` (`main.tex` L605–668)**: in `ℤ[X]/(Φ_p(X))`,
`∑ l ∈ Finset.Ico 1 p, α_{l • b}(s_a) = m_{a, b} * p - s_a(1, …, 1)`. -/
theorem sum_Ico_mk_substPowAlgHom_schurOfOrderEmb {p k : ℕ} (hp : p.Prime)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    ∑ l ∈ Finset.Ico 1 p, AdjoinRoot.mk (cyclotomic p ℤ)
        (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a)) =
      ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) : ℤ) := by
  let S := AdjoinRoot (cyclotomic p ℤ)
  simp_rw [mk_substPowAlgHom_schurOfOrderEmb]; rw [Finset.sum_comm]
  have hsum_terms : (∑ μ ∈ (schurOfOrderEmb ℕ a).support, ∑ l ∈ Finset.Ico 1 p,
        ((schurOfOrderEmb ℕ a).coeff μ : S) *
          (AdjoinRoot.root (cyclotomic p ℤ)) ^ (l * ∑ j : Fin k, μ j * (b j : ℕ))) =
      ∑ μ ∈ (schurOfOrderEmb ℕ a).support, ((schurOfOrderEmb ℕ a).coeff μ : S) *
        if p ∣ ∑ j : Fin k, μ j * (b j : ℕ) then ((p : ℤ) - 1) else -1 :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, adjoinRoot_cyclotomic_sum_Ico_pow_mul hp]
  rw [hsum_terms]
  have heval1 : MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) =
      ∑ μ ∈ (schurOfOrderEmb ℕ a).support, ((schurOfOrderEmb ℕ a).coeff μ : ℤ) := by
    rw [← map_schurOfOrderEmb (Nat.castRingHom ℤ) a]
    conv_lhs => rw [MvPolynomial.as_sum (schurOfOrderEmb ℕ a)]
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  rw [schurZeroModCount_def, heval1]; push_cast
  have hsplit : ∀ μ ∈ (schurOfOrderEmb ℕ a).support,
      ((schurOfOrderEmb ℕ a).coeff μ : S) *
        (if p ∣ ∑ j : Fin k, μ j * (b j : ℕ) then (p : S) - 1 else -1) =
      (if p ∣ ∑ j : Fin k, μ j * (b j : ℕ) then ((schurOfOrderEmb ℕ a).coeff μ : S) * p else 0) -
        ((schurOfOrderEmb ℕ a).coeff μ : S) := fun _ _ ↦ by split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_mul]
  exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)

/-- Explicit Vandermonde-quotient form of `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb`. -/
theorem sum_Ico_mk_substPowAlgHom_schurOfOrderEmb_ediv {p k : ℕ} (hp : p.Prime)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    ∑ l ∈ Finset.Ico 1 p, AdjoinRoot.mk (cyclotomic p ℤ)
        (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a)) =
      ((schurZeroModCount p a b : ℤ) * p -
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i)) /
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i) : ℤ) := by
  rw [sum_Ico_mk_substPowAlgHom_schurOfOrderEmb hp a b, eval_one_schurOfOrderEmb_int_eq_ediv]

/-- For prime `p`, `(schurZeroModCount p a b : ℤ) * p - eval 1 (schurOfOrderEmb ℤ a) ≠ 0`. -/
theorem schurZeroModCount_mul_sub_eval_one_ne_zero {p k : ℕ} (hp : p.Prime)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    (schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) ≠ 0 :=
  fun h0 ↦ not_prime_dvd_eval_one_schurOfOrderEmb_int hp a ⟨schurZeroModCount p a b, by linarith⟩

/-! ### 3. Alternative Chebotarëv proof without `X = 1` -/

private noncomputable def adjoinRootCyclotomicShift {p : ℕ} (hp : p.Prime) (l : ℕ)
    (hl : l ∈ Finset.Ico 1 p) : AdjoinRoot (cyclotomic p ℤ) →+* AdjoinRoot (cyclotomic p ℤ) :=
  let ζ := AdjoinRoot.root (cyclotomic p ℤ)
  AdjoinRoot.lift (AdjoinRoot.of (cyclotomic p ℤ)) (ζ ^ l) (by
    have hl_ndvd : ¬ p ∣ l := fun hd ↦ by
      have := Nat.le_of_dvd (Finset.mem_Ico.mp hl).1 hd; have := (Finset.mem_Ico.mp hl).2; omega
    have hev := congrArg (eval₂RingHom (AdjoinRoot.of (cyclotomic p ℤ)) (ζ ^ l))
      (cyclotomic_eq_sum_range ℤ hp)
    rw [map_sum] at hev; simp only [coe_eval₂RingHom, eval₂_X_pow, ← pow_mul] at hev; rw [hev]
    simpa only [mul_comm] using adjoinRoot_cyclotomic_sum_range_pow_mul_eq_zero hp hl_ndvd)

private lemma adjoinRootCyclotomicShift_mk_substPow {p k : ℕ} (hp : p.Prime)
    {l : ℕ} (hl : l ∈ Finset.Ico 1 p) (b : Fin k → Fin p) (g : MvPolynomial (Fin k) ℤ) :
    adjoinRootCyclotomicShift hp l hl
        (AdjoinRoot.mk (cyclotomic p ℤ) (substPowAlgHom ℤ (fun j ↦ (b j : ℕ)) g)) =
      AdjoinRoot.mk (cyclotomic p ℤ) (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) g) := by
  have hζ := adjoinRoot_cyclotomic_pow_eq_one (R := ℤ) p
  induction g using MvPolynomial.induction_on with
  | C c => simp [substPowAlgHom_def, adjoinRootCyclotomicShift]
  | add _ _ hg₁ hg₂ => simp [map_add, hg₁, hg₂]
  | mul_X _ j hg =>
    rw [map_mul, map_mul, map_mul, map_mul, hg, map_mul]; congr 1
    simp only [substPowAlgHom_X, map_pow, AdjoinRoot.mk_X, adjoinRootCyclotomicShift,
      AdjoinRoot.lift_root, scaleFin_apply, ← pow_mul]
    exact (pow_mod_of_pow_eq_one hζ (l * (b j : ℕ))).symm

/-- **Remark `\label{remarkProof}` (`main.tex` L670–683)**: `¬ cyclotomic p ℤ ∣ α_B(s_A)` proved
via `sum_Ico_mk_substPowAlgHom_schurOfOrderEmb` without evaluating at `X = 1`. -/
theorem not_cyclotomic_dvd_substPowAlgHom_via_sum {p k : ℕ} (hp : p.Prime)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    ¬ cyclotomic p ℤ ∣ substPowAlgHom ℤ (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℤ a) := fun hdvd ↦ by
  have hmk0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  have hsum0 : ∑ l ∈ Finset.Ico 1 p, AdjoinRoot.mk (cyclotomic p ℤ)
      (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a)) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      rw [← adjoinRootCyclotomicShift_mk_substPow hp hl b (schurOfOrderEmb ℤ a), hmk0, map_zero]
  rw [sum_Ico_mk_substPowAlgHom_schurOfOrderEmb hp a b,
    ← map_intCast (AdjoinRoot.of (cyclotomic p ℤ)),
    ← map_zero (AdjoinRoot.of (cyclotomic p ℤ))] at hsum0
  exact schurZeroModCount_mul_sub_eval_one_ne_zero hp a b
    (adjoinRoot_cyclotomic_of_injective hp hsum0)

/-- Alternative proof of Chebotarëv's theorem over any `CharZero` field via cyclotomic sums. -/
theorem det_submatrix_fourierMatrix_ne_zero_via_cyclotomic_sum {K : Type*} [Field K] [CharZero K]
    {p k : ℕ} (hp : p.Prime) {ω : K} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 := by
  rw [det_submatrix_fourierMatrix_tupleSort_eq ω ha b,
    det_submatrix_fourierMatrix_eq_vandermonde_mul_eval]
  refine mul_ne_zero (sign_cast_ne_zero _)
    (mul_ne_zero (vandermonde_pow_det_ne_zero hω hb) fun heval_zero ↦ ?_)
  let P := substPowAlgHom ℤ (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℤ (tupleSortOrderEmb ha))
  have hP_zero : aeval ω P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, show (algebraMap ℤ K) = Int.castRingHom K from rfl,
      map_substPowAlgHom, map_schurOfOrderEmb]; exact heval_zero
  have : Fact p.Prime := ⟨hp⟩
  refine not_cyclotomic_dvd_substPowAlgHom_via_sum hp (tupleSortOrderEmb ha) b ?_
  rw [cyclotomic_eq_minpoly hω hp.pos]
  exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hp.pos) hP_zero

/-! ### 4. Fixed-set finite-field theorem -/

private lemma adjoinRoot_mk_substPow_pow_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (b : Fin k → Fin p) (g : MvPolynomial (Fin k) (ZMod q)) (l : ℕ) :
    (AdjoinRoot.mk (cyclotomic p (ZMod q))
        (substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) g)) ^ (q ^ l) =
      AdjoinRoot.mk (cyclotomic p (ZMod q))
        (substPowAlgHom (ZMod q) (fun j ↦ (scaleFin p (q ^ l) b j : ℕ)) g) := by
  have hζ := adjoinRoot_cyclotomic_pow_eq_one (R := ZMod q) p
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (AdjoinRoot (cyclotomic p (ZMod q))) q :=
    (RingHom.charP_iff (AdjoinRoot.of _) (adjoinRoot_cyclotomic_of_injective hp) q).mp
      (ZMod.charP q)
  have hzpow : ∀ c : ZMod q, c ^ (q ^ l) = c := fun c ↦ by
    induction l with | zero => simp | succ l ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  induction g using MvPolynomial.induction_on with
  | C c => simp [substPowAlgHom_def, algebraMap_eq, AdjoinRoot.mk_C, ← map_pow, hzpow c]
  | add _ _ hg₁ hg₂ => rw [map_add, map_add, map_add, map_add, add_pow_expChar_pow, hg₁, hg₂]
  | mul_X _ j hg =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_pow, hg]; congr 1
    simp only [substPowAlgHom_X, map_pow, AdjoinRoot.mk_X, scaleFin_apply, ← pow_mul]
    rw [mul_comm (b j : ℕ) (q ^ l), ← pow_mod_of_pow_eq_one hζ (q ^ l * (b j : ℕ))]

private noncomputable def intCyclotomicToZModCyclotomic (p q : ℕ) :
    AdjoinRoot (cyclotomic p ℤ) →+* AdjoinRoot (cyclotomic p (ZMod q)) :=
  let Pbar := cyclotomic p (ZMod q)
  AdjoinRoot.lift ((AdjoinRoot.of Pbar).comp (Int.castRingHom (ZMod q))) (AdjoinRoot.root Pbar)
    (by rw [← eval₂_map, map_cyclotomic]; exact AdjoinRoot.eval₂_root Pbar)

/-- **Theorem `\label{FourierFiniteFixedSets}` (`main.tex` L701–724), polynomial form**:
if `orderOf (q : ZMod p) = p - 1` and `¬ q ∣ (m_{A, B} * p - s_A(1))`, then
`¬ cyclotomic p (ZMod q) ∣ substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb _ a)`. -/
theorem not_cyclotomic_zmod_dvd_substPowAlgHom_of_not_dvd {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p)
    (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a))) :
    ¬ cyclotomic p (ZMod q) ∣
        substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb (ZMod q) a) := fun hdvd ↦ by
  let Pbar := cyclotomic p (ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Irreducible Pbar) := ⟨(irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord⟩
  have hmk0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  have hbij := frobenius_pow_bijOn_Ico hp hq hpq hord
  have hscale_mod : ∀ i : ℕ, scaleFin p (q ^ i % p) b = scaleFin p (q ^ i) b := fun _ ↦ by
    ext; simp [Nat.mod_mul_mod]
  have hall0 : ∀ l ∈ Finset.Ico 1 p, AdjoinRoot.mk Pbar
      (substPowAlgHom (ZMod q) (fun j ↦ (scaleFin p l b j : ℕ))
        (schurOfOrderEmb (ZMod q) a)) = 0 := fun l hl ↦ by
    obtain ⟨i, _, rfl⟩ := hbij.surjOn hl
    rw [hscale_mod i,
      ← adjoinRoot_mk_substPow_pow_prime_pow hp hq b (schurOfOrderEmb (ZMod q) a) i,
      hmk0, zero_pow (pow_ne_zero i hq.ne_zero)]
  have hred_sum : intCyclotomicToZModCyclotomic p q
      (∑ l ∈ Finset.Ico 1 p, AdjoinRoot.mk (cyclotomic p ℤ)
        (substPowAlgHom ℤ (fun j ↦ (scaleFin p l b j : ℕ)) (schurOfOrderEmb ℤ a))) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [intCyclotomicToZModCyclotomic, AdjoinRoot.lift_mk, ← eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq, map_substPowAlgHom,
      map_schurOfOrderEmb]
    exact hall0 l hl
  rw [sum_Ico_mk_substPowAlgHom_schurOfOrderEmb hp a b, map_intCast,
    show (((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) : ℤ) :
        AdjoinRoot Pbar) = AdjoinRoot.of Pbar
        (((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) : ℤ) :
          ZMod q) by simp, ← map_zero (AdjoinRoot.of Pbar)] at hred_sum
  exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    ((AdjoinRoot.of Pbar).injective hred_sum))

private lemma adjoinRoot_mk_substPow_eq_zero_of_eval_zero {p q k : ℕ} {Pbar : (ZMod q)[X]}
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p)
    (heval0 : (substPowAlgHom (AdjoinRoot Pbar) (fun j ↦ (b j : ℕ))
      (schurOfOrderEmb (AdjoinRoot Pbar) a)).eval (AdjoinRoot.root Pbar) = 0) :
    AdjoinRoot.mk Pbar
      (substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb (ZMod q) a)) = 0 := by
  rwa [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, ← eval_map,
    map_substPowAlgHom, map_schurOfOrderEmb]

/-- **Theorem `\label{FourierFiniteFixedSets}` (`main.tex` L701–724)** on
`finiteFieldFourierMatrix p (cyclotomic p (ZMod q))`. -/
theorem det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (a : Fin k ↪o Fin p) {b : Fin k → Fin p} (hb : Function.Injective b)
    (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a))) :
    ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det ≠ 0 := by
  let Pbar := cyclotomic p (ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have hIrr := (irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord
  have : Fact (Irreducible Pbar) := ⟨hIrr⟩
  rw [finiteFieldFourierMatrix_def, det_submatrix_fourierMatrix_eq_vandermonde_mul_eval]
  exact mul_ne_zero (vandermonde_pow_det_ne_zero
    (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq dvd_rfl hIrr) hb) fun heval0 ↦
    not_cyclotomic_zmod_dvd_substPowAlgHom_of_not_dvd hp hq hpq hord a b hndvd
      (AdjoinRoot.mk_eq_zero.mp (adjoinRoot_mk_substPow_eq_zero_of_eval_zero a b heval0))

/-- Vandermonde-quotient form of `det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd`. -/
theorem det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd_ediv {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (a : Fin k ↪o Fin p) {b : Fin k → Fin p} (hb : Function.Injective b)
    (hndvd : ¬ (q : ℤ) ∣ ((schurZeroModCount p a b : ℤ) * p -
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i)) /
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i))) :
    ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det ≠ 0 := by
  apply det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd hp hq hpq hord a hb
  rwa [eval_one_schurOfOrderEmb_int_eq_ediv]

private lemma det_submatrix_fourierMatrix_ne_zero_of_finiteField {F : Type*} [Field F] {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) [CharP F q]
    {ω : F} (hω : IsPrimitiveRoot ω p) (a b : Fin k → Fin p)
    (hdet : ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det ≠ 0) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 := by
  let Pbar := cyclotomic p (ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Irreducible Pbar) := ⟨(irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord⟩
  have : NeZero (p : F) := NeZero.of_not_dvd F fun hd ↦
    hpq (((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one).symm
  let φ : AdjoinRoot Pbar →+* F := AdjoinRoot.lift (ZMod.castHom dvd_rfl F) ω (by
    rw [eval₂_eq_eval_map, map_cyclotomic]; exact (isRoot_cyclotomic_iff (n := p)).mpr hω)
  have hroot : φ (AdjoinRoot.root Pbar) = ω := AdjoinRoot.lift_root _
  have hmap : ((finiteFieldFourierMatrix p Pbar).submatrix a b).map φ =
      (fourierMatrix p ω).submatrix a b := by
    rw [finiteFieldFourierMatrix_def, ← Matrix.submatrix_map, fourierMatrix_map, hroot]
  rw [← hmap, ← RingHom.mapMatrix_apply, ← φ.map_det]
  exact fun h0 ↦ hdet (φ.injective (h0.trans (map_zero φ).symm))

/-- **Theorem `\label{FourierFiniteFixedSets}` (`main.tex` L701–724)** over any char-`q` field `F`
for ordered row tuple `a : Fin k ↪o Fin p`. -/
theorem det_submatrix_fourierMatrix_orderEmb_ne_zero_of_not_dvd {F : Type*} [Field F] {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) [CharP F q]
    {ω : F} (hω : IsPrimitiveRoot ω p) (a : Fin k ↪o Fin p) {b : Fin k → Fin p}
    (hb : Function.Injective b) (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a))) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_finiteField hp hq hpq hord hω a b
    (det_submatrix_finiteFieldFourierMatrix_ne_zero_of_not_dvd hp hq hpq hord a hb hndvd)

/-- **Theorem `\label{FourierFiniteFixedSets}` (`main.tex` L701–724)** over any char-`q` field `F`
for arbitrary injective `a, b : Fin k → Fin p` (sorting `a` via `tupleSortOrderEmb`). -/
theorem det_submatrix_fourierMatrix_ne_zero_of_not_dvd {F : Type*} [Field F] {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) [CharP F q]
    {ω : F} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p} (ha : Function.Injective a)
    (hb : Function.Injective b) (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p (tupleSortOrderEmb ha) b : ℤ) * p -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ (tupleSortOrderEmb ha)))) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 := by
  rw [det_submatrix_fourierMatrix_tupleSort_eq ω ha b]
  exact mul_ne_zero (sign_cast_ne_zero _)
    (det_submatrix_fourierMatrix_orderEmb_ne_zero_of_not_dvd hp hq hpq hord hω
      (tupleSortOrderEmb ha) hb hndvd)

/-- Vandermonde-quotient form of `det_submatrix_fourierMatrix_ne_zero_of_not_dvd`. -/
theorem det_submatrix_fourierMatrix_ne_zero_of_not_dvd_ediv {F : Type*} [Field F] {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) [CharP F q]
    {ω : F} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p} (ha : Function.Injective a)
    (hb : Function.Injective b) (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p (tupleSortOrderEmb ha) b : ℤ) * p -
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
            ((tupleSortOrderEmb ha j : ℤ) - tupleSortOrderEmb ha i)) /
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i))) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 := by
  apply det_submatrix_fourierMatrix_ne_zero_of_not_dvd hp hq hpq hord hω ha hb
  rwa [eval_one_schurOfOrderEmb_int_eq_ediv]

/-- Specialization of `det_submatrix_fourierMatrix_ne_zero_of_not_dvd` to `GaloisField`. -/
theorem det_submatrix_galoisField_fourierMatrix_ne_zero_of_not_dvd {p q k : ℕ}
    (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    {ω : GaloisField q (p - 1)} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) (hndvd : ¬ (q : ℤ) ∣
      ((schurZeroModCount p (tupleSortOrderEmb ha) b : ℤ) * p -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ (tupleSortOrderEmb ha)))) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_not_dvd hp Fact.out hpq hord hω ha hb hndvd

/-! ### 5. Improved bound and `\label{th:introFiniteF}` -/

/-- Maximum over `#A = #B` in `Fin p` of `|m_{A, B} * p - s_A(1)|` (`main.tex` L735). -/
noncomputable def maxSchurModDiff (p : ℕ) : ℕ :=
  Finset.univ.sup fun AB : Finset (Fin p) × Finset (Fin p) ↦
    if hAB : AB.1.card = AB.2.card then
      Int.natAbs ((schurZeroModCount p (AB.1.orderEmbOfFin rfl)
        (AB.2.orderEmbOfFin hAB.symm) : ℤ) * p -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ (AB.1.orderEmbOfFin rfl)))
    else 0

/-- Definitional expansion of `Papers.arxiv_2506_02947.maxSchurModDiff`. -/
theorem maxSchurModDiff_def (p : ℕ) :
    maxSchurModDiff p = Finset.univ.sup fun AB : Finset (Fin p) × Finset (Fin p) ↦
      if hAB : AB.1.card = AB.2.card then
        Int.natAbs ((schurZeroModCount p (AB.1.orderEmbOfFin rfl)
          (AB.2.orderEmbOfFin hAB.symm) : ℤ) * p -
          MvPolynomial.eval 1 (schurOfOrderEmb ℤ (AB.1.orderEmbOfFin rfl)))
      else 0 := (rfl)

/-- Vandermonde-quotient form of `maxSchurModDiff p`. -/
theorem maxSchurModDiff_eq_sup_ediv (p : ℕ) :
    maxSchurModDiff p = Finset.univ.sup fun AB : Finset (Fin p) × Finset (Fin p) ↦
      if hAB : AB.1.card = AB.2.card then
        let a := AB.1.orderEmbOfFin rfl; let b := AB.2.orderEmbOfFin hAB.symm
        Int.natAbs ((schurZeroModCount p a b : ℤ) * p -
          (∏ i : Fin AB.1.card, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i)) /
            ∏ i : Fin AB.1.card, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i))
      else 0 := by
  rw [maxSchurModDiff_def]; congr 1; ext AB; split_ifs with hAB
  · dsimp only; rw [eval_one_schurOfOrderEmb_int_eq_ediv]
  · rfl

private lemma orderEmb_image_cast {p k : ℕ} (a : Fin k ↪o Fin p)
    (hkA : (Finset.univ.image a).card = k) (i : Fin k) :
    a i = ((Finset.univ.image a).orderEmbOfFin rfl) (Fin.cast hkA.symm i) := by
  conv_lhs => rw [Finset.orderEmbOfFin_unique' hkA fun j ↦
    Finset.mem_image_of_mem a (Finset.mem_univ j)]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hkA) (h' := rfl)).mpr rfl

private lemma schurZeroModCount_and_eval_eq_of_cast {p k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (a₁ : Fin k₁ ↪o Fin p) (a₂ : Fin k₂ ↪o Fin p) (b₁ : Fin k₁ → Fin p) (b₂ : Fin k₂ → Fin p)
    (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (ha : ∀ i, a₁ i = a₂ (Fin.cast hk i)) (hrange : Set.range b₁ = Set.range b₂) :
    schurZeroModCount p a₁ b₁ = schurZeroModCount p a₂ b₂ ∧
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a₁) =
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a₂) := by
  subst hk; have ha_eq : a₁ = a₂ := RelEmbedding.ext ha; subst ha_eq
  let e₁ : Fin k₁ ≃ Set.range b₁ := Equiv.ofBijective
    (fun i : Fin k₁ ↦ ⟨b₁ i, Set.mem_range_self i⟩)
    ⟨fun _ _ h ↦ hb₁ (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  let e₂ : Fin k₁ ≃ Set.range b₁ := Equiv.ofBijective
    (fun i : Fin k₁ ↦ ⟨b₂ i, hrange ▸ Set.mem_range_self i⟩)
    ⟨fun _ _ h ↦ hb₂ (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      rw [hrange] at hy; obtain ⟨i, hi⟩ := hy; exact ⟨i, Subtype.ext hi⟩⟩
  have hcomp : b₂ ∘ (e₁.trans e₂.symm) = b₁ := by
    ext i; exact congrArg Fin.val (show (e₂ (e₂.symm (e₁ i)) : Fin p) = (e₁ i : Fin p) by
      rw [Equiv.apply_symm_apply])
  exact ⟨hcomp ▸ schurZeroModCount_comp_perm p a₁ b₂ (e₁.trans e₂.symm), rfl⟩

private lemma eval_one_nat_eq_of_cast {p k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (a₁ : Fin k₁ ↪o Fin p) (a₂ : Fin k₂ ↪o Fin p) (ha : ∀ i, a₁ i = a₂ (Fin.cast hk i)) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a₁) = MvPolynomial.eval 1 (schurOfOrderEmb ℕ a₂) := by
  subst hk; exact RelEmbedding.ext ha ▸ rfl

/-- Bound `|(schurZeroModCount p a b : ℤ) * p - s_a(1)| ≤ maxSchurModDiff p` for injective `b`. -/
theorem natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff {p k : ℕ}
    (a : Fin k ↪o Fin p) {b : Fin k → Fin p} (hb : Function.Injective b) :
    Int.natAbs ((schurZeroModCount p a b : ℤ) * p - MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ≤
      maxSchurModDiff p := by
  let A := Finset.univ.image a; let B := Finset.univ.image b
  have hkA : A.card = k := by
    rw [Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin]
  have hkB : B.card = k := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  have hAB : A.card = B.card := hkA.trans hkB.symm
  obtain ⟨hm_eq, hev_eq⟩ := schurZeroModCount_and_eval_eq_of_cast hkA.symm a
    (A.orderEmbOfFin rfl) b (B.orderEmbOfFin hAB.symm) hb
    (B.orderEmbOfFin hAB.symm).injective (orderEmb_image_cast a hkA)
    (by rw [Finset.range_orderEmbOfFin]; ext; simp [B])
  rw [hm_eq, hev_eq, maxSchurModDiff_def]
  simpa only [dite_eq_left hAB] using Finset.le_sup
    (f := fun AB : Finset (Fin p) × Finset (Fin p) ↦ if hAB' : AB.1.card = AB.2.card then
      Int.natAbs ((schurZeroModCount p (AB.1.orderEmbOfFin rfl)
        (AB.2.orderEmbOfFin hAB'.symm) : ℤ) * p -
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ (AB.1.orderEmbOfFin rfl))) else 0)
    (Finset.mem_univ (A, B))

private lemma not_dvd_schurZeroModCount_mul_sub_eval_one_of_maxSchurModDiff_lt {p q k : ℕ}
    (hp : p.Prime) (hlt : maxSchurModDiff p < q) (a : Fin k ↪o Fin p)
    {b : Fin k → Fin p} (hb : Function.Injective b) :
    ¬ (q : ℤ) ∣ ((schurZeroModCount p a b : ℤ) * p -
      MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) := fun hdvd ↦ by
  have hpos := Int.natAbs_pos.mpr (schurZeroModCount_mul_sub_eval_one_ne_zero hp a b)
  have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
  have := natAbs_schurZeroModCount_mul_sub_eval_one_le_maxSchurModDiff a hb; omega

/-- **Corollary `\label{FourierfiniteGreater}` (`main.tex` L730–746)** on `AdjoinRoot Φ_p`. -/
theorem det_submatrix_finiteFieldFourierMatrix_ne_zero_of_maxSchurModDiff {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (hlt : maxSchurModDiff p < q) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det ≠ 0 := by
  let Pbar := cyclotomic p (ZMod q)
  have : Fact q.Prime := ⟨hq⟩
  have hIrr := (irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord
  have : Fact (Irreducible Pbar) := ⟨hIrr⟩; have := charP_adjoinRoot_zmod Pbar
  rw [finiteFieldFourierMatrix_def]
  exact det_submatrix_fourierMatrix_ne_zero_of_not_dvd hp hq hpq hord
    (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq dvd_rfl hIrr) ha hb
    (not_dvd_schurZeroModCount_mul_sub_eval_one_of_maxSchurModDiff_lt hp hlt
      (tupleSortOrderEmb ha) hb)

/-- **Corollary `\label{FourierfiniteGreater}` (`main.tex` L730–746)** over any char-`q` field. -/
theorem det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt {F : Type*} [Field F]
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (hlt : maxSchurModDiff p < q) [CharP F q] {ω : F} (hω : IsPrimitiveRoot ω p)
    {a b : Fin k → Fin p} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_finiteField hp hq hpq hord hω a b
    (det_submatrix_finiteFieldFourierMatrix_ne_zero_of_maxSchurModDiff hp hq hpq hord hlt ha hb)

/-- Specialization of `det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt` to
`GaloisField`. -/
theorem det_submatrix_galoisField_fourierMatrix_ne_zero_of_maxSchurModDiff {p q k : ℕ}
    (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (hlt : maxSchurModDiff p < q) {ω : GaloisField q (p - 1)} (hω : IsPrimitiveRoot ω p)
    {a b : Fin k → Fin p} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt hp Fact.out hpq hord hlt hω ha hb

/-- Non-vacuity witness: `GaloisField q (p - 1)` contains a primitive `p`-th root of unity. -/
theorem exists_isPrimitiveRoot_galoisField {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) :
    ∃ ω : GaloisField q (p - 1), IsPrimitiveRoot ω p := by
  have hIrr := (irreducible_cyclotomic_zmod_iff hp Fact.out hpq).mpr hord
  obtain ⟨e⟩ := adjoinRoot_algEquiv_galoisField hp hpq dvd_rfl hIrr; rw [hord] at e
  exact ⟨e (AdjoinRoot.root (cyclotomic p (ZMod q))),
    (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp Fact.out hpq dvd_rfl hIrr).map_of_injective
      e.injective⟩

/-- **Theorem `\label{th:introFiniteF}` (`main.tex` L239–242)** over `GaloisField q (p - 1)`. -/
theorem chebotarev_finiteField_sufficiently_large {p : ℕ} (hp : p.Prime) :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], p ≠ q → orderOf (q : ZMod p) = p - 1 → Q < q →
      ∀ (ω : GaloisField q (p - 1)), IsPrimitiveRoot ω p →
        ∀ {k : ℕ} {a b : Fin k → Fin p}, Function.Injective a → Function.Injective b →
          ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  ⟨maxSchurModDiff p, fun _ _ hpq hord hlt _ hω _ _ _ ha hb ↦
    det_submatrix_galoisField_fourierMatrix_ne_zero_of_maxSchurModDiff hp hpq hord hlt hω ha hb⟩

/-- Arbitrary-field variant of `chebotarev_finiteField_sufficiently_large`. -/
theorem chebotarev_finiteField_sufficiently_large_field {p : ℕ} (hp : p.Prime) :
    ∃ Q : ℕ, ∀ {F : Type*} [Field F] {q : ℕ}, q.Prime → [CharP F q] →
      p ≠ q → orderOf (q : ZMod p) = p - 1 → Q < q → ∀ {ω : F}, IsPrimitiveRoot ω p →
        ∀ {k : ℕ} {a b : Fin k → Fin p}, Function.Injective a → Function.Injective b →
          ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  ⟨maxSchurModDiff p, fun hq _ hpq hord hlt _ hω _ _ _ ha hb ↦
    det_submatrix_fourierMatrix_ne_zero_of_maxSchurModDiff_lt hp hq hpq hord hlt hω ha hb⟩

/-! ### 6. Zhang's Theorem A (`main.tex` L522–538) -/

/-- Zhang's constant `Γ = max_{A ⊆ Fin p} s_A(1, …, 1)` (`main.tex` L528). -/
noncomputable def zhangGamma (p : ℕ) : ℕ :=
  Finset.univ.sup fun A : Finset (Fin p) ↦
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ (A.orderEmbOfFin rfl))

/-- Definitional expansion of `Papers.arxiv_2506_02947.zhangGamma`. -/
theorem zhangGamma_def (p : ℕ) :
    zhangGamma p = Finset.univ.sup fun A : Finset (Fin p) ↦
      MvPolynomial.eval 1 (schurOfOrderEmb ℕ (A.orderEmbOfFin rfl)) := (rfl)

/-- Explicit Vandermonde-quotient form of `zhangGamma p` (`main.tex` L528). -/
theorem zhangGamma_eq_sup_div (p : ℕ) :
    zhangGamma p = Finset.univ.sup fun A : Finset (Fin p) ↦
      let a := A.orderEmbOfFin rfl
      (∏ i : Fin A.card, ∏ j ∈ Finset.Ioi i, ((a j : ℕ) - a i)) /
        ∏ i : Fin A.card, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i) := by
  rw [zhangGamma_def]; congr 1; ext A; dsimp only
  have hden : 0 < ∏ i : Fin A.card, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      Nat.sub_pos_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj))
  rw [← prod_sub_mul_eval_one_schurOfOrderEmb_nat (A.orderEmbOfFin rfl),
    Nat.mul_div_cancel_left _ hden]

/-- For every `a : Fin k ↪o Fin p`, `MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) ≤ zhangGamma p`. -/
theorem eval_one_schurOfOrderEmb_le_zhangGamma {p k : ℕ} (a : Fin k ↪o Fin p) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) ≤ zhangGamma p := by
  let A : Finset (Fin p) := Finset.univ.image a
  have hkA : A.card = k := by
    rw [Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin]
  rw [eval_one_nat_eq_of_cast hkA.symm a (A.orderEmbOfFin rfl) (orderEmb_image_cast a hkA),
    zhangGamma_def]
  exact Finset.le_sup
    (f := fun S : Finset (Fin p) ↦ MvPolynomial.eval 1 (schurOfOrderEmb ℕ (S.orderEmbOfFin rfl)))
    (Finset.mem_univ A)

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod {R : Type*} [CommRing R] (p i : ℕ) :
    (X ^ p - 1 : R[X]) ∣ X ^ i - X ^ (i % p) := by
  have hi : i = i % p + p * (i / p) := by have := Nat.div_add_mod i p; omega
  conv_rhs => lhs; rw [hi]
  rw [pow_add, pow_mul, show (X ^ (i % p) * (X ^ p) ^ (i / p) - X ^ (i % p) : R[X]) =
      X ^ (i % p) * ((X ^ p) ^ (i / p) - (1 : R[X]) ^ (i / p)) by rw [one_pow, mul_sub, mul_one]]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ p : R[X]) 1 (i / p)) _

private lemma coeff_sum_range_C_mul_X_pow (p : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    (∑ r ∈ Finset.range p, C (f r) * X ^ r).coeff j = if j < p then f j else 0 := by
  rw [← lcoeff_apply, map_sum]; simp_rw [lcoeff_apply, coeff_C_mul_X_pow]; split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hrj; simp [hrj.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot
  · exact Finset.sum_eq_zero fun r hr ↦ by
      simp [show j ≠ r from fun h ↦ hj (h ▸ Finset.mem_range.mp hr)]

/-- **Zhang's polynomial non-divisibility lemma (`main.tex` L522–538)**: for primes `p, q` with
`zhangGamma p < q`, `cyclotomic p (ZMod q)` does not divide `α_b(s_a)` in `(ZMod q)[X]`. -/
theorem not_cyclotomic_zmod_dvd_substPowAlgHom_of_zhangGamma_lt {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hgam : zhangGamma p < q)
    (a : Fin k ↪o Fin p) (b : Fin k → Fin p) :
    ¬ cyclotomic p (ZMod q) ∣
        substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb (ZMod q) a) := by
  have : Fact q.Prime := ⟨hq⟩
  let Pnat : Polynomial ℕ := substPowAlgHom ℕ (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℕ a)
  let P : Polynomial ℤ := substPowAlgHom ℤ (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℤ a)
  have hP_map : P = Pnat.map (Nat.castRingHom ℤ) := by
    rw [show P = substPowAlgHom ℤ (fun j ↦ (b j : ℕ))
      (MvPolynomial.map (Nat.castRingHom ℤ) (schurOfOrderEmb ℕ a)) by rw [map_schurOfOrderEmb]]
    exact (map_substPowAlgHom (Nat.castRingHom ℤ) _ _).symm
  let d : ℕ → ℕ := fun r ↦ ∑ i ∈ Pnat.support, if i % p = r then Pnat.coeff i else 0
  let D : Polynomial ℤ := ∑ r ∈ Finset.range p, C (d r : ℤ) * X ^ r
  let R : Polynomial ℤ := D - C (d (p - 1) : ℤ) * cyclotomic p ℤ
  have hdvd_P_sub_R : cyclotomic p ℤ ∣ P - R := by
    have hP_sum : P = ∑ i ∈ Pnat.support, C (Pnat.coeff i : ℤ) * X ^ i := by
      conv_lhs => rw [hP_map, Pnat.as_sum_support_C_mul_X_pow, Polynomial.map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hD_sum : D = ∑ i ∈ Pnat.support, C (Pnat.coeff i : ℤ) * X ^ (i % p) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Pnat.support) (t := Finset.range p)
        (g := fun i ↦ i % p) (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hp.pos))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (∑ i ∈ Pnat.support with i % p = r, C (Pnat.coeff i : ℤ) * X ^ (i % p)) =
        ∑ i ∈ Pnat.support with i % p = r, C (Pnat.coeff i : ℤ) * X ^ r from
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        ← Finset.sum_mul, Finset.sum_filter]
      simp [d, apply_ite (Nat.cast : ℕ → ℤ), apply_ite C]
    rw [show P - R = (P - D) + C (d (p - 1) : ℤ) * cyclotomic p ℤ by dsimp only [R]; ring]
    refine dvd_add ?_ (dvd_mul_left _ _)
    rw [hP_sum, hD_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ ↦ mul_sub (C (Pnat.coeff i : ℤ)) (X ^ i) (X ^ (i % p)) ▸
      dvd_mul_of_dvd_right ((cyclotomic.dvd_X_pow_sub_one p ℤ).trans
        (X_pow_sub_one_dvd_X_pow_sub_X_pow_mod p i)) _
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    have hdvdP : cyclotomic p ℤ ∣ P := by simpa [hR0] using hdvd_P_sub_R
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd : (p : ℤ) ∣ P.eval 1 := by
      simpa [eval_one_cyclotomic_prime] using map_dvd (evalRingHom (1 : ℤ)) hdvdP
    rw [eval_one_substPowAlgHom] at hp_dvd
    exact not_prime_dvd_eval_one_schurOfOrderEmb_int hp a hp_dvd
  have hR_coeff : ∀ j : ℕ, R.coeff j = if j < p - 1 then (d j : ℤ) - (d (p - 1) : ℤ) else 0 :=
    fun j ↦ by
      have hcyc : (cyclotomic p ℤ).coeff j = if j < p then 1 else 0 := by
        simp [cyclotomic_eq_sum_range ℤ hp]
      dsimp only [R]; rw [coeff_sub, coeff_C_mul,
        coeff_sum_range_C_mul_X_pow p (fun r ↦ (d r : ℤ)) j, hcyc]
      rcases lt_trichotomy j (p - 1) with hj_lt | rfl | hj_gt
      · simp [hj_lt, show j < p by omega]
      · simp [Nat.sub_lt hp.pos Nat.one_pos]
      · simp [not_lt.mpr hj_gt.le, show ¬ j < p by omega]
  have hd_sum : ∑ r ∈ Finset.range p, d r = MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) := by
    simp_rw [show ∀ r, d r = ∑ i ∈ Pnat.support with i % p = r, Pnat.coeff i from
      fun _ ↦ by simp [d, Finset.sum_filter]]
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hp.pos))]
    have hev : Pnat.eval 1 = ∑ i ∈ Pnat.support, Pnat.coeff i := by
      conv_lhs => rw [Pnat.as_sum_support_C_mul_X_pow]
      rw [← coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [← hev, eval_one_substPowAlgHom]
  have hcoeff_lt : ∀ j : ℕ, (R.coeff j).natAbs < q := fun j ↦ by
    rw [hR_coeff j]; split_ifs with hj
    · have hbnd := hd_sum.trans_le (eval_one_schurOfOrderEmb_le_zhangGamma a)
      have h1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (show j < p by omega))).trans hbnd
      have h2 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.sub_lt hp.pos Nat.one_pos))).trans hbnd
      omega
    · simpa using hq.pos
  let Rbar := R.map (Int.castRingHom (ZMod q))
  have hRbar_ne : Rbar ≠ 0 := fun h0 ↦ by
    have hpos : 0 < (R.coeff R.natDegree).natAbs :=
      Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hR_ne)
    have hlt := hcoeff_lt R.natDegree
    have hmod : ((R.coeff R.natDegree : ℤ) : ZMod q) = 0 := by
      simpa [Rbar, coeff_map] using congrArg (fun f ↦ f.coeff R.natDegree) h0
    have := Nat.le_of_dvd hpos
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmod)); omega
  have hRbar_deg : Rbar.natDegree < p - 1 := by
    by_contra hge
    have hzero : Rbar.coeff Rbar.natDegree = 0 := by
      dsimp only [Rbar]; rw [coeff_map, hR_coeff Rbar.natDegree,
        ite_eq_right (not_lt.mpr (le_of_not_gt hge)), map_zero]
    exact leadingCoeff_ne_zero.mpr hRbar_ne hzero
  intro hdvd_zmod
  have hP_zmod : P.map (Int.castRingHom (ZMod q)) =
      substPowAlgHom (ZMod q) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb (ZMod q) a) := by
    rw [map_substPowAlgHom, map_schurOfOrderEmb]
  have hdvd_Rbar : cyclotomic p (ZMod q) ∣ Rbar := by
    have hsub := dvd_sub (hP_zmod.symm ▸ hdvd_zmod) (by
      simpa [map_cyclotomic, Rbar] using
        map_dvd (mapRingHom (Int.castRingHom (ZMod q))) hdvd_P_sub_R)
    rwa [sub_sub_cancel] at hsub
  have hdeg_le := natDegree_le_of_dvd hdvd_Rbar hRbar_ne
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hdeg_le; omega

/-- **Zhang's Theorem A** (`main.tex` L522–538) on `finiteFieldFourierMatrix`. -/
theorem det_submatrix_finiteFieldFourierMatrix_ne_zero_of_zhangGamma_lt {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1)
    (hgam : zhangGamma p < q) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((finiteFieldFourierMatrix p (cyclotomic p (ZMod q))).submatrix a b).det ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hIrr := (irreducible_cyclotomic_zmod_iff hp hq hpq).mpr hord
  have : Fact (Irreducible (cyclotomic p (ZMod q))) := ⟨hIrr⟩
  rw [finiteFieldFourierMatrix_def, det_submatrix_fourierMatrix_tupleSort_eq _ ha b,
    det_submatrix_fourierMatrix_eq_vandermonde_mul_eval]
  exact mul_ne_zero (sign_cast_ne_zero _) (mul_ne_zero
    (vandermonde_pow_det_ne_zero
      (isPrimitiveRoot_adjoinRoot_cyclotomicFactor hp hq hpq dvd_rfl hIrr) hb) fun heval0 ↦
    not_cyclotomic_zmod_dvd_substPowAlgHom_of_zhangGamma_lt hp hq hgam (tupleSortOrderEmb ha) b
      (AdjoinRoot.mk_eq_zero.mp
        (adjoinRoot_mk_substPow_eq_zero_of_eval_zero (tupleSortOrderEmb ha) b heval0)))

/-- **Zhang's Theorem A** (`main.tex` L522–538) over any field `F` of prime characteristic `q`. -/
theorem zhang_theorem_A {F : Type*} [Field F] {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hord : orderOf (q : ZMod p) = p - 1) (hgam : zhangGamma p < q) [CharP F q]
    {ω : F} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_finiteField hp hq hpq hord hω a b
    (det_submatrix_finiteFieldFourierMatrix_ne_zero_of_zhangGamma_lt hp hq hpq hord hgam ha hb)

/-- Specialization of `zhang_theorem_A` to `GaloisField q (p - 1)`. -/
theorem zhang_theorem_A_galoisField {p q k : ℕ} (hp : p.Prime) [Fact q.Prime] (hpq : p ≠ q)
    (hord : orderOf (q : ZMod p) = p - 1) (hgam : zhangGamma p < q)
    {ω : GaloisField q (p - 1)} (hω : IsPrimitiveRoot ω p) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 :=
  zhang_theorem_A hp Fact.out hpq hord hgam hω ha hb

end Papers.arxiv_2506_02947
