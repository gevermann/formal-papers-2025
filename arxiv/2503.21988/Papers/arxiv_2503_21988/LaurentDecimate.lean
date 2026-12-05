module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Kohen, "A Linear Representation for
   Constant Term Sequences mod $p^a$ with Applications to Uniform Recurrence", arXiv:2503.21988,
   https://arxiv.org/abs/2503.21988. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.Frobenius.PowRingHom

/-!
# Multivariate Laurent Polynomials, Decimation $\Lambda_k$, and the Rowland--Zeilberger Congruence

This module develops the foundational multivariate Laurent polynomial infrastructure on Mathlib's
canonical `AddMonoidAlgebra R (Fin r → ℤ)` for constant-term sequences:

1. **Constant term and degree invariants** (`constantTerm`, `laurentDeg`): extraction of the
   constant coefficient and the maximum coordinatewise exponent magnitude
   $\deg Q = \max_{e \in \mathrm{supp}(Q)} \max_j |e_j|$.
2. **Decimation and variable-power expansion** (`laurentLambda`, `expandVars`): the $R$-linear
   decimation operator $\Lambda_k(\sum q_i \mathbf{x}^i) = \sum_{k \mid i} q_i \mathbf{x}^{i/k}$
   (for $k > 0$, and $0$ for $k = 0$) and the ring endomorphism
   $\mathbf{x}^e \mapsto \mathbf{x}^{ke}$, together with their adjunction
   $\mathrm{ct}[Q \cdot R(\mathbf{x}^k)] = \mathrm{ct}[\Lambda_k(Q) \cdot R(\mathbf{x})]$.
3. **Generalized Freshman's dream and Rowland--Zeilberger congruence**:
   `pow_prime_eq_expandVars_zmod`, the general congruence
   `constantTerm_pow_mul_add_of_pow_eq_expandVars` over any commutative semiring (including
   $\mathbb{Z}/p^a\mathbb{Z}$), and `rowlandZeilberger_cong`.
4. **Degree bounds**: `laurentDeg_laurentLambda_zero_le`, `laurentDeg_laurentLambda_pow_mul_le`,
   `laurentDeg_foldl_laurentLambda_le`, and `laurentDeg_foldl_laurentLambda_le_max`.

## Main declarations

* `ConstantTermSeq.constantTerm`: constant coefficient `Q.coeff 0`.
* `ConstantTermSeq.laurentDeg`: maximum coordinatewise exponent absolute value.
* `ConstantTermSeq.laurentLambda`: $R$-linear decimation operator $\Lambda_k$.
* `ConstantTermSeq.expandVars`: variable-power expansion ring endomorphism
  $\mathbf{x}^e \mapsto \mathbf{x}^{k e}$.
* `ConstantTermSeq.constantTerm_mul_expandVars`: for $k > 0$,
  $\mathrm{ct}[P \cdot Q(\mathbf{x}^k)] = \mathrm{ct}[\Lambda_k(P) \cdot Q(\mathbf{x})]$.
* `ConstantTermSeq.pow_prime_eq_expandVars_zmod`: $P(\mathbf{x})^p = P(\mathbf{x}^p)$ over
  $\mathbb{Z}/p\mathbb{Z}$.
* `ConstantTermSeq.constantTerm_pow_mul_add_of_pow_eq_expandVars`: Rowland--Zeilberger congruence
  for any Laurent polynomial satisfying $P^p = \mathrm{expandVars}\; p\; P$.
* `ConstantTermSeq.rowlandZeilberger_cong`: integer congruence modulo prime $p$.
* `ConstantTermSeq.laurentDeg_laurentLambda_zero_le`,
  `ConstantTermSeq.laurentDeg_laurentLambda_pow_mul_le`,
  `ConstantTermSeq.laurentDeg_foldl_laurentLambda_le`,
  `ConstantTermSeq.laurentDeg_foldl_laurentLambda_le_max`: Rowland--Zeilberger degree bounds.

## Source correspondence

`LinRepForConstantTerms.tex`:
- Section 1.1 (`Notation and Conventions`): `ConstantTermSeq.constantTerm`,
  `ConstantTermSeq.laurentDeg`.
- Section 2, Definition of $\Lambda_k$: `ConstantTermSeq.laurentLambda`.
- Section 2, Lemma 1: `ConstantTermSeq.pow_prime_eq_expandVars_zmod`,
  `ConstantTermSeq.constantTerm_pow_mul_add_of_pow_eq_expandVars`,
  `ConstantTermSeq.rowlandZeilberger_cong`.
- Section 2, Lemma 2: `ConstantTermSeq.laurentDeg_laurentLambda_pow_mul_le`,
  `ConstantTermSeq.laurentDeg_foldl_laurentLambda_le`,
  `ConstantTermSeq.laurentDeg_foldl_laurentLambda_le_max`,
  `ConstantTermSeq.laurentDeg_laurentLambda_zero_le`.
-/

@[expose] public section

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Constant term and Laurent degree -/

section ConstantTerm

variable {R : Type*} [Semiring R] {r : ℕ}

/-- The constant term $\mathrm{ct}[Q]$ of a multivariate Laurent polynomial
`Q : AddMonoidAlgebra R (Fin r → ℤ)`, defined as the coefficient at exponent `0`. -/
def constantTerm (Q : AddMonoidAlgebra R (Fin r → ℤ)) : R :=
  Q.coeff 0

/-- Definitional equality for `ConstantTermSeq.constantTerm`. -/
theorem constantTerm_def (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm Q = Q.coeff 0 :=
  rfl

@[simp, grind =]
theorem constantTerm_zero :
    constantTerm (0 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by
  simp [constantTerm_def]

@[simp, grind =]
theorem constantTerm_one :
    constantTerm (1 : AddMonoidAlgebra R (Fin r → ℤ)) = 1 := by
  simp [constantTerm_def]

@[simp, grind =]
theorem constantTerm_add (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (P + Q) = constantTerm P + constantTerm Q := by
  simp [constantTerm_def]

@[simp, grind =]
theorem constantTerm_smul {A : Type*} [SMulZeroClass A R] (a : A)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (a • Q) = a • constantTerm Q := by
  simp [constantTerm_def]

@[simp, grind =]
theorem constantTerm_single (e : Fin r → ℤ) (c : R) :
    constantTerm (AddMonoidAlgebra.single e c) = if e = 0 then c else 0 := by
  simp [constantTerm_def, Finsupp.single_apply]

/-- Constant-term extraction commutes with ring homomorphisms applied to coefficients. -/
@[simp, grind =]
theorem constantTerm_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ Q) = φ (constantTerm Q) := by
  simp [constantTerm_def]

/-- Constant-term extraction is invariant under injective additive exponent maps via `mapDomain`. -/
@[simp]
theorem constantTerm_mapDomain {s : ℕ} {f : (Fin r → ℤ) →+ (Fin s → ℤ)}
    (hf : Function.Injective f) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (AddMonoidAlgebra.mapDomain f Q) = constantTerm Q := by
  rw [constantTerm_def, constantTerm_def, AddMonoidAlgebra.coeff_mapDomain, ← map_zero f]
  exact Finsupp.mapDomain_apply_of_injective hf Q.coeff 0

/-- Constant-term extraction is invariant under injective additive exponent maps via
`AddMonoidAlgebra.mapDomainRingHom`. -/
theorem constantTerm_mapDomain_ringHom {s : ℕ} {f : (Fin r → ℤ) →+ (Fin s → ℤ)}
    (hf : Function.Injective f) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (AddMonoidAlgebra.mapDomainRingHom R f Q) = constantTerm Q := by
  simp [hf]

end ConstantTerm

section ConstantTermRing

variable {R : Type*} [Ring R] {r : ℕ}

@[simp, grind =]
theorem constantTerm_neg (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (-Q) = -constantTerm Q := by
  simp [constantTerm_def]

@[simp, grind =]
theorem constantTerm_sub (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (P - Q) = constantTerm P - constantTerm Q := by
  simp [constantTerm_def]

end ConstantTermRing

section LaurentDeg

variable {R : Type*} [Semiring R] {r : ℕ}

/-- The Laurent degree $\deg Q$ of a multivariate Laurent polynomial
`Q : AddMonoidAlgebra R (Fin r → ℤ)`, defined as the maximum absolute value of any exponent on any
single variable appearing with nonzero coefficient (and `0` for the zero polynomial or `r = 0`). -/
def laurentDeg (Q : AddMonoidAlgebra R (Fin r → ℤ)) : ℕ :=
  Q.coeff.support.sup fun e ↦ Finset.univ.sup fun j ↦ (e j).natAbs

/-- Definitional equality for `ConstantTermSeq.laurentDeg`. -/
theorem laurentDeg_def (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg Q = Q.coeff.support.sup fun e ↦ Finset.univ.sup fun j ↦ (e j).natAbs :=
  rfl

/-- Characterization of `laurentDeg Q ≤ m` in terms of individual support exponents. -/
theorem laurentDeg_le_iff {Q : AddMonoidAlgebra R (Fin r → ℤ)} {m : ℕ} :
    laurentDeg Q ≤ m ↔ ∀ e ∈ Q.coeff.support, ∀ j : Fin r, (e j).natAbs ≤ m := by
  simp [laurentDeg_def, Finset.sup_le_iff]

/-- Every coordinate of an exponent with nonzero coefficient is bounded by `laurentDeg Q`. -/
theorem natAbs_le_laurentDeg_of_coeff_ne_zero {Q : AddMonoidAlgebra R (Fin r → ℤ)}
    {e : Fin r → ℤ} (he : Q.coeff e ≠ 0) (j : Fin r) :
    (e j).natAbs ≤ laurentDeg Q :=
  laurentDeg_le_iff.mp le_rfl e (Finsupp.mem_support_iff.mpr he) j

@[simp, grind =]
theorem laurentDeg_zero :
    laurentDeg (0 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by
  simp [laurentDeg_def]

@[simp, grind =]
theorem laurentDeg_one :
    laurentDeg (1 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by
  refine Nat.eq_zero_of_le_zero (laurentDeg_le_iff.mpr fun e he j ↦ ?_)
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at he
  have he0 : e = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  simp [he0]

/-- Upper bound on the Laurent degree of a monomial `single e c`. -/
theorem laurentDeg_single_le (e : Fin r → ℤ) (c : R) :
    laurentDeg (AddMonoidAlgebra.single e c) ≤ Finset.univ.sup fun j ↦ (e j).natAbs := by
  refine laurentDeg_le_iff.mpr fun e' he' j ↦ ?_
  rw [AddMonoidAlgebra.coeff_single] at he'
  have hmem : e' ∈ ({e} : Finset (Fin r → ℤ)) := Finsupp.support_single_subset he'
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact Finset.le_sup (f := fun j ↦ (e' j).natAbs) (Finset.mem_univ j)

/-- Exact Laurent degree of a nonzero monomial `single e c`. -/
theorem laurentDeg_single (e : Fin r → ℤ) {c : R} (hc : c ≠ 0) :
    laurentDeg (AddMonoidAlgebra.single e c) = Finset.univ.sup fun j ↦ (e j).natAbs := by
  simp [laurentDeg_def, Finsupp.support_single e hc]

/-- Triangle inequality for `laurentDeg` under addition. -/
theorem laurentDeg_add_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (P + Q) ≤ max (laurentDeg P) (laurentDeg Q) := by
  classical
  refine laurentDeg_le_iff.mpr fun e he j ↦ ?_
  rw [AddMonoidAlgebra.coeff_add] at he
  rcases Finset.mem_union.mp (Finsupp.support_add he) with hP | hQ
  · exact (natAbs_le_laurentDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hP) j).trans
      (le_max_left _ _)
  · exact (natAbs_le_laurentDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp hQ) j).trans
      (le_max_right _ _)

/-- Subadditivity of `laurentDeg` under multiplication. -/
theorem laurentDeg_mul_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (P * Q) ≤ laurentDeg P + laurentDeg Q := by
  classical
  refine laurentDeg_le_iff.mpr fun e he j ↦ ?_
  have hne : (P * Q).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
  obtain ⟨e₁, he₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.sum] at hne₁
  obtain ⟨e₂, he₂, hne₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
  have heq : e₁ + e₂ = e := by
    by_contra hne_eq
    simp [hne_eq] at hne₂
  rw [← heq, Pi.add_apply]
  refine (Int.natAbs_add_le (e₁ j) (e₂ j)).trans (add_le_add ?_ ?_)
  · exact natAbs_le_laurentDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp he₁) j
  · exact natAbs_le_laurentDeg_of_coeff_ne_zero (Finsupp.mem_support_iff.mp he₂) j

/-- Power bound for `laurentDeg`: `laurentDeg (P ^ n) ≤ n * laurentDeg P`. -/
theorem laurentDeg_pow_le (P : AddMonoidAlgebra R (Fin r → ℤ)) (n : ℕ) :
    laurentDeg (P ^ n) ≤ n * laurentDeg P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (laurentDeg_mul_le (P ^ n) P).trans (Nat.add_le_add_right ih _)

/-- Mapping coefficients via an additive homomorphism does not increase `laurentDeg`. -/
theorem laurentDeg_map_le {S : Type*} [Semiring S] (φ : R →+ S)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (AddMonoidAlgebra.map φ Q) ≤ laurentDeg Q := by
  refine laurentDeg_le_iff.mpr fun e he j ↦ ?_
  have hne : φ (Q.coeff e) ≠ 0 := by
    simpa [AddMonoidAlgebra.coeff_map] using Finsupp.mem_support_iff.mp he
  exact natAbs_le_laurentDeg_of_coeff_ne_zero (fun h0 ↦ hne (by rw [h0, map_zero])) j

/-- Mapping coefficients via a ring homomorphism does not increase `laurentDeg`. -/
theorem laurentDeg_map_ringHom_le {S : Type*} [Semiring S] (φ : R →+* S)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ Q) ≤ laurentDeg Q :=
  laurentDeg_map_le (φ : R →+ S) Q

end LaurentDeg

section LaurentDegRing

variable {R : Type*} [Ring R] {r : ℕ}

@[simp, grind =]
theorem laurentDeg_neg (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (-Q) = laurentDeg Q := by
  simp [laurentDeg_def]

/-- Triangle inequality for `laurentDeg` under subtraction. -/
theorem laurentDeg_sub_le (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (P - Q) ≤ max (laurentDeg P) (laurentDeg Q) := by
  rw [sub_eq_add_neg]
  simpa [laurentDeg_neg] using laurentDeg_add_le P (-Q)

end LaurentDegRing

/-! ### 2. Decimation $\Lambda_k$ and variable-power expansion -/

private lemma scaleExp_injective {r k : ℕ} (hk : k ≠ 0) :
    Function.Injective (fun e : Fin r → ℤ ↦ fun j ↦ (k : ℤ) * e j) :=
  fun _ _ h ↦ funext fun j ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk) (congrFun h j)

section LaurentLambda

variable {R : Type*} [Semiring R] {r : ℕ}

/-- The $R$-linear decimation operator $\Lambda_k$ on multivariate Laurent polynomials: for `k > 0`,
it sends $\sum q_i \mathbf{x}^i \mapsto \sum_{k \mid i} q_i \mathbf{x}^{i / k}$, and for `k = 0` it
is the zero linear map. -/
noncomputable def laurentLambda (k : ℕ) :
    AddMonoidAlgebra R (Fin r → ℤ) →ₗ[R] AddMonoidAlgebra R (Fin r → ℤ) :=
  if hk : k = 0 then 0
  else
    { toFun := fun Q ↦
        AddMonoidAlgebra.ofCoeff
          (Q.coeff.comapDomain (fun e j ↦ (k : ℤ) * e j)
            (Function.Injective.injOn fun _ _ h ↦ funext fun j ↦
              mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk) (congrFun h j)))
      map_add' := fun P Q ↦ by
        ext e
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
        simp only [Finsupp.comapDomain_apply]
        rfl
      map_smul' := fun a Q ↦ by
        ext e
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
          RingHom.id_apply]
        simp only [Finsupp.comapDomain_apply]
        rfl }

@[simp, grind =]
theorem laurentLambda_zero :
    laurentLambda (R := R) (r := r) 0 = 0 := by
  simp [laurentLambda]

/-- Definitional description of `laurentLambda k Q` for positive `k`. -/
theorem laurentLambda_def {k : ℕ} (hk : 0 < k) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentLambda k Q =
      AddMonoidAlgebra.ofCoeff
        (Q.coeff.comapDomain (fun e j ↦ (k : ℤ) * e j)
          (Function.Injective.injOn fun _ _ h ↦ funext fun j ↦
            mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk.ne') (congrFun h j))) := by
  simp [laurentLambda, hk.ne']

@[simp, grind =]
theorem coeff_laurentLambda (k : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) (e : Fin r → ℤ) :
    (laurentLambda k Q).coeff e =
      if k = 0 then 0 else Q.coeff (fun j ↦ (k : ℤ) * e j) := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), laurentLambda_def (Nat.pos_of_ne_zero hk),
      AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

/-- Coefficient formula for `laurentLambda k Q` when `0 < k`. -/
theorem coeff_laurentLambda_of_pos {k : ℕ} (hk : 0 < k) (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (e : Fin r → ℤ) :
    (laurentLambda k Q).coeff e = Q.coeff (fun j ↦ (k : ℤ) * e j) := by
  simp [hk.ne']

@[simp, grind =]
theorem laurentLambda_one :
    laurentLambda (R := R) (r := r) 1 = LinearMap.id := by
  ext1 Q
  ext e
  simp

/-- Application form of `laurentLambda_one`: $\Lambda_1(Q) = Q$. -/
theorem laurentLambda_one_apply (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentLambda 1 Q = Q := by
  simp

/-- Composition law for decimation: $\Lambda_a \circ \Lambda_b = \Lambda_{ab}$. -/
theorem laurentLambda_comp (a b : ℕ) :
    (laurentLambda (R := R) (r := r) a).comp (laurentLambda b) = laurentLambda (a * b) := by
  ext1 Q
  ext e
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · simp only [LinearMap.comp_apply, coeff_laurentLambda, ha, hb, mul_eq_zero, or_self,
        ↓reduceIte, Nat.cast_mul]
      congr 1
      ext j
      ring

/-- Action of $\Lambda_k$ on a monomial `single e c` whose exponent is a multiple of `k`. -/
theorem laurentLambda_single_mul {k : ℕ} (hk : 0 < k) (e : Fin r → ℤ) (c : R) :
    laurentLambda k (AddMonoidAlgebra.single (fun j ↦ (k : ℤ) * e j) c) =
      AddMonoidAlgebra.single e c := by
  ext e'
  rw [coeff_laurentLambda_of_pos hk, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  have heq : (fun j ↦ (k : ℤ) * e j) = (fun j ↦ (k : ℤ) * e' j) ↔ e = e' :=
    (scaleExp_injective hk.ne').eq_iff
  simp [heq]

/-- Action of $\Lambda_k$ on a monomial `single e c` when `k` divides every coordinate of `e`. -/
theorem laurentLambda_single_of_dvd {k : ℕ} (hk : 0 < k) {e : Fin r → ℤ}
    (he : ∀ j, (k : ℤ) ∣ e j) (c : R) :
    laurentLambda k (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (fun j ↦ e j / (k : ℤ)) c := by
  have heq : (fun j ↦ (k : ℤ) * (e j / (k : ℤ))) = e :=
    funext fun j ↦ Int.mul_ediv_cancel' (he j)
  conv_lhs => rw [← heq]
  exact laurentLambda_single_mul hk (fun j ↦ e j / (k : ℤ)) c

/-- Action of $\Lambda_k$ on a monomial `single e c` when `k` fails to divide some coordinate
of `e`. -/
theorem laurentLambda_single_of_not_dvd {k : ℕ} {e : Fin r → ℤ}
    (he : ∃ j, ¬ (k : ℤ) ∣ e j) (c : R) :
    laurentLambda k (AddMonoidAlgebra.single e c) = 0 := by
  ext e'
  by_cases hk : k = 0
  · subst hk; simp
  · rw [coeff_laurentLambda_of_pos (Nat.pos_of_ne_zero hk), AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
    obtain ⟨j, hj⟩ := he
    have hne : e ≠ fun j ↦ (k : ℤ) * e' j := fun h ↦
      hj ⟨e' j, by simpa using congrFun h j⟩
    simp [hne]

/-- General action of $\Lambda_k$ on a monomial `single e c`. -/
theorem laurentLambda_single (k : ℕ) (e : Fin r → ℤ) (c : R) :
    laurentLambda k (AddMonoidAlgebra.single e c) =
      if k ≠ 0 ∧ ∀ j, (k : ℤ) ∣ e j then
        AddMonoidAlgebra.single (fun j ↦ e j / (k : ℤ)) c
      else 0 := by
  split_ifs with h
  · exact laurentLambda_single_of_dvd (Nat.pos_of_ne_zero h.1) h.2 c
  · by_cases hk : k = 0
    · subst hk; simp
    · push Not at h
      exact laurentLambda_single_of_not_dvd (h hk) c

/-- For `k > 0`, decimation $\Lambda_k$ preserves the constant term. -/
theorem constantTerm_laurentLambda {k : ℕ} (hk : 0 < k) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (laurentLambda k Q) = constantTerm Q := by
  simp [constantTerm_def, coeff_laurentLambda_of_pos hk]
  rfl

/-- Decimation $\Lambda_k$ commutes with ring homomorphisms applied to coefficients. -/
theorem laurentLambda_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S) (k : ℕ)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentLambda k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ Q) =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (laurentLambda k Q) := by
  ext e
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

end LaurentLambda

section ExpandVars

variable {R : Type*} [Semiring R] {r : ℕ}

/-- The ring endomorphism $Q(\mathbf{x}) \mapsto Q(\mathbf{x}^k)$ sending each monomial
$\mathbf{x}^e$ to $\mathbf{x}^{k e}$. -/
noncomputable def expandVars (k : ℕ) :
    AddMonoidAlgebra R (Fin r → ℤ) →+* AddMonoidAlgebra R (Fin r → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom R
    { toFun := fun e j ↦ (k : ℤ) * e j
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [mul_add] }

/-- Definitional expansion of `ConstantTermSeq.expandVars`. -/
theorem expandVars_def (k : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    expandVars k Q = AddMonoidAlgebra.mapDomain (fun e j ↦ (k : ℤ) * e j) Q :=
  rfl

@[simp, grind =]
theorem expandVars_single (k : ℕ) (e : Fin r → ℤ) (c : R) :
    expandVars k (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (fun j ↦ (k : ℤ) * e j) c := by
  simp [expandVars_def]

@[simp, grind =]
theorem expandVars_one :
    expandVars (R := R) (r := r) 1 = RingHom.id (AddMonoidAlgebra R (Fin r → ℤ)) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.id_apply, expandVars_single]
    rfl
  · intro e
    simp

/-- Application form of `expandVars_one`: `expandVars 1 Q = Q`. -/
theorem expandVars_one_apply (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    expandVars 1 Q = Q := by
  simp

/-- Composition law for `expandVars`: `(expandVars a).comp (expandVars b) = expandVars (a * b)`. -/
theorem expandVars_comp (a b : ℕ) :
    (expandVars (R := R) (r := r) a).comp (expandVars b) = expandVars (a * b) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    simp only [RingHom.coe_comp, Function.comp_apply, expandVars_single]
    rfl
  · intro e
    simp only [RingHom.coe_comp, Function.comp_apply, expandVars_single, Nat.cast_mul]
    congr 1
    ext j
    ring

/-- Application form of `expandVars_comp`. -/
theorem expandVars_expandVars (a b : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    expandVars a (expandVars b Q) = expandVars (a * b) Q :=
  RingHom.congr_fun (expandVars_comp a b) Q

/-- For `k > 0`, the coefficient of $\mathbf{x}^{k e}$ in `expandVars k Q` equals `Q.coeff e`. -/
theorem coeff_expandVars_mul {k : ℕ} (hk : 0 < k) (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (e : Fin r → ℤ) :
    (expandVars k Q).coeff (fun j ↦ (k : ℤ) * e j) = Q.coeff e := by
  rw [expandVars_def, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective (scaleExp_injective hk.ne') Q.coeff e

/-- For `k > 0`, decimation $\Lambda_k$ is a left inverse to `expandVars k`. -/
theorem laurentLambda_expandVars {k : ℕ} (hk : 0 < k) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentLambda k (expandVars k Q) = Q := by
  ext e
  rw [coeff_laurentLambda_of_pos hk, coeff_expandVars_mul hk]

/-- Variable expansion `expandVars k` commutes with ring homomorphisms applied to coefficients. -/
theorem expandVars_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S) (k : ℕ)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    expandVars k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ Q) =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (expandVars k Q) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | single e c => simp

/-- Constant-term adjunction for decimation and expansion (right multiplication):
for `k > 0`, $\mathrm{ct}[P \cdot Q(\mathbf{x}^k)] = \mathrm{ct}[\Lambda_k(P) \cdot Q]$. -/
theorem constantTerm_mul_expandVars {k : ℕ} (hk : 0 < k)
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (P * expandVars k Q) = constantTerm (laurentLambda k P * Q) := by
  rw [constantTerm_def, constantTerm_def, AddMonoidAlgebra.coeff_mul_apply_right,
    AddMonoidAlgebra.coeff_mul_apply_right, expandVars_def, AddMonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
  refine Finsupp.sum_congr fun e _ ↦ ?_
  rw [coeff_laurentLambda_of_pos hk]
  congr 2
  ext j
  simp [mul_neg]

/-- Constant-term adjunction for decimation and expansion (left multiplication):
for `k > 0`, $\mathrm{ct}[P(\mathbf{x}^k) \cdot Q] = \mathrm{ct}[P \cdot \Lambda_k(Q)]$. -/
theorem constantTerm_expandVars_mul {k : ℕ} (hk : 0 < k)
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    constantTerm (expandVars k P * Q) = constantTerm (P * laurentLambda k Q) := by
  rw [constantTerm_def, constantTerm_def, AddMonoidAlgebra.coeff_mul_apply_left,
    AddMonoidAlgebra.coeff_mul_apply_left, expandVars_def, AddMonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
  refine Finsupp.sum_congr fun e _ ↦ ?_
  rw [coeff_laurentLambda_of_pos hk]
  congr 2
  ext j
  simp [mul_neg]

end ExpandVars

/-! ### 3. Generalized Freshman's dream and the Rowland--Zeilberger congruence -/

section RowlandZeilberger

/-- Generalized Freshman's dream over $\mathbb{Z}/p\mathbb{Z}$: for any prime `p` and any
`P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)`, $P(\mathbf{x})^p = P(\mathbf{x}^p)$. -/
theorem pow_prime_eq_expandVars_zmod {p : ℕ} (hp : p.Prime) {r : ℕ}
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    P ^ p = expandVars p P := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) = 0 := by
    simp [AddMonoidAlgebra.natCast_def]
  let frob : AddMonoidAlgebra (ZMod p) (Fin r → ℤ) →+* AddMonoidAlgebra (ZMod p) (Fin r → ℤ) :=
    TauCeti.powRingHom (AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) p hp0
  have hmain : ∀ Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ), frob Q = expandVars p Q := by
    intro Q
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add P₁ P₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single e c =>
      simp only [frob, TauCeti.powRingHom_apply, AddMonoidAlgebra.single_pow, ZMod.pow_card,
        expandVars_single, nsmul_eq_mul]
      rfl
  simpa [frob] using hmain P

/-- General Rowland--Zeilberger congruence over any commutative semiring `R`: if
`P ^ p = expandVars p P` and `0 < p`, then
$\mathrm{ct}[P^{pn + k} Q] = \mathrm{ct}[P^n \Lambda_p(P^k Q)]$. -/
theorem constantTerm_pow_mul_add_of_pow_eq_expandVars {R : Type*} [CommSemiring R] {r p : ℕ}
    (hp : 0 < p) {P : AddMonoidAlgebra R (Fin r → ℤ)} (hP : P ^ p = expandVars p P)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) (n k : ℕ) :
    constantTerm (P ^ (p * n + k) * Q) = constantTerm (P ^ n * laurentLambda p (P ^ k * Q)) := by
  calc
    constantTerm (P ^ (p * n + k) * Q)
      = constantTerm ((P ^ k * Q) * (P ^ p) ^ n) := by
          rw [pow_add, pow_mul, mul_assoc, mul_comm ((P ^ p) ^ n) (P ^ k * Q)]
    _ = constantTerm ((P ^ k * Q) * expandVars p (P ^ n)) := by
          rw [hP, map_pow]
    _ = constantTerm (laurentLambda p (P ^ k * Q) * P ^ n) :=
          constantTerm_mul_expandVars hp (P ^ k * Q) (P ^ n)
    _ = constantTerm (P ^ n * laurentLambda p (P ^ k * Q)) := by
          rw [mul_comm]

/-- Specialization of `constantTerm_pow_mul_add_of_pow_eq_expandVars` to $\mathbb{Z}/p\mathbb{Z}$
for a prime `p`. -/
theorem constantTerm_pow_mul_add_zmod {p : ℕ} (hp : p.Prime) {r : ℕ}
    (P Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (n k : ℕ) :
    constantTerm (P ^ (p * n + k) * Q) = constantTerm (P ^ n * laurentLambda p (P ^ k * Q)) :=
  constantTerm_pow_mul_add_of_pow_eq_expandVars hp.pos (pow_prime_eq_expandVars_zmod hp P) Q n k

/-- **Rowland--Zeilberger congruence**: for any prime `p`, integer Laurent polynomials
`P, Q : AddMonoidAlgebra ℤ (Fin r → ℤ)`, and natural numbers `n, k`,
$$\mathrm{ct}[P^{pn+k} \cdot Q] \equiv \mathrm{ct}[P^n \cdot \Lambda_p(P^k Q)] \pmod{p}.$$ -/
theorem rowlandZeilberger_cong {p : ℕ} (hp : p.Prime) {r : ℕ}
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n k : ℕ) :
    ((constantTerm (P ^ (p * n + k) * Q) : ℤ) : ZMod p) =
      ((constantTerm (P ^ n * laurentLambda p (P ^ k * Q)) : ℤ) : ZMod p) := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ
  change φ (constantTerm (P ^ (p * n + k) * Q)) =
    φ (constantTerm (P ^ n * laurentLambda p (P ^ k * Q)))
  rw [← constantTerm_map_ringHom φ, ← constantTerm_map_ringHom φ]
  change constantTerm (Φ (P ^ (p * n + k) * Q)) =
    constantTerm (Φ (P ^ n * laurentLambda p (P ^ k * Q)))
  rw [map_mul, map_pow, map_mul, map_pow, ← laurentLambda_map_ringHom, map_mul, map_pow]
  exact constantTerm_pow_mul_add_zmod hp (Φ P) (Φ Q) n k

end RowlandZeilberger

/-! ### 4. Degree bounds under iterated decimation -/

section DegreeBound

variable {R : Type*} [Semiring R] {r : ℕ}

/-- Decimation by `p > 0` divides the Laurent degree by at least `p`:
`laurentDeg (laurentLambda p Q) ≤ laurentDeg Q / p`. -/
theorem laurentDeg_laurentLambda_zero_le {p : ℕ} (hp : 0 < p)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentDeg (laurentLambda p Q) ≤ laurentDeg Q / p := by
  refine laurentDeg_le_iff.mpr fun e he j ↦ ?_
  have hne : (laurentLambda p Q).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [coeff_laurentLambda_of_pos hp] at hne
  have hle : ((p : ℤ) * e j).natAbs ≤ laurentDeg Q :=
    natAbs_le_laurentDeg_of_coeff_ne_zero hne j
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hle
  exact (Nat.le_div_iff_mul_le hp).mpr hle

/-- Iterating decimation $\Lambda_p$ `s` times divides the Laurent degree bound by `p ^ s`. -/
theorem laurentDeg_iterate_laurentLambda_le {p : ℕ} (hp : 0 < p)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) (s : ℕ) :
    laurentDeg ((laurentLambda p)^[s] Q) ≤ laurentDeg Q / p ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    refine (laurentDeg_laurentLambda_zero_le hp _).trans ?_
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ih

/-- Single-step degree preservation under Rowland--Zeilberger transitions: if `k < p`,
`laurentDeg P - 1 ≤ m`, and `laurentDeg Q ≤ m`, then
`laurentDeg (laurentLambda p (P ^ k * Q)) ≤ m`. -/
theorem laurentDeg_laurentLambda_pow_mul_le {p m k : ℕ} (hk : k < p)
    {P Q : AddMonoidAlgebra R (Fin r → ℤ)}
    (hP : laurentDeg P - 1 ≤ m) (hQ : laurentDeg Q ≤ m) :
    laurentDeg (laurentLambda p (P ^ k * Q)) ≤ m := by
  have hp : 0 < p := Nat.zero_lt_of_lt hk
  refine (laurentDeg_laurentLambda_zero_le hp (P ^ k * Q)).trans ?_
  have hmul : laurentDeg (P ^ k * Q) ≤ k * laurentDeg P + laurentDeg Q :=
    (laurentDeg_mul_le _ _).trans (add_le_add (laurentDeg_pow_le P k) le_rfl)
  have hlt : k * laurentDeg P + laurentDeg Q < p * (m + 1) := by
    have hk_le : k ≤ p - 1 := Nat.le_sub_one_of_lt hk
    have h1 : k * laurentDeg P ≤ (p - 1) * laurentDeg P := Nat.mul_le_mul_right _ hk_le
    have hP' : laurentDeg P ≤ m + 1 := by omega
    have h2 : (p - 1) * laurentDeg P ≤ (p - 1) * (m + 1) := Nat.mul_le_mul_left _ hP'
    have hsplit : (p - 1) * (m + 1) + (m + 1) = p * (m + 1) := by
      cases p with
      | zero => omega
      | succ n => simp [Nat.succ_mul]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (lt_of_le_of_lt hmul hlt))

/-- Iterated degree preservation under any sequence of Rowland--Zeilberger transitions
`ks : List (Fin p)`: if `laurentDeg P - 1 ≤ m` and `laurentDeg Q ≤ m`, every reachable
polynomial has degree at most `m`. -/
theorem laurentDeg_foldl_laurentLambda_le {p m : ℕ}
    {P Q : AddMonoidAlgebra R (Fin r → ℤ)}
    (hP : laurentDeg P - 1 ≤ m) (hQ : laurentDeg Q ≤ m) (ks : List (Fin p)) :
    laurentDeg (ks.foldl (fun cur (k : Fin p) ↦ laurentLambda p (P ^ (k : ℕ) * cur)) Q) ≤ m := by
  induction ks generalizing Q with
  | nil => exact hQ
  | cons k ks ih => exact ih (laurentDeg_laurentLambda_pow_mul_le k.isLt hP hQ)

/-- Explicit maximum bound $\max(\deg P - 1, \deg Q)$ for iterated Rowland--Zeilberger
transitions. -/
theorem laurentDeg_foldl_laurentLambda_le_max {p : ℕ}
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (ks : List (Fin p)) :
    laurentDeg (ks.foldl (fun cur (k : Fin p) ↦ laurentLambda p (P ^ (k : ℕ) * cur)) Q) ≤
      max (laurentDeg P - 1) (laurentDeg Q) :=
  laurentDeg_foldl_laurentLambda_le (le_max_left _ _) (le_max_right _ _) ks

end DegreeBound

end ConstantTermSeq

end Papers.arxiv_2503_21988
