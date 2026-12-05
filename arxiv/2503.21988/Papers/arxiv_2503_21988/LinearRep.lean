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

public import PaperLib.Computability.AutomaticSequence.LinearRecurrence
public import Papers.arxiv_2503_21988.LaurentDecimate

/-!
# Linear Representations, Morphic Realizations, and Constant-Term Projections

This module formalizes the $p$-linear representation, reverse Rowland--Zeilberger state vectors,
prolongable $p$-uniform morphism, and zero-digit contraction lemma for multivariate constant-term
sequences over a commutative semiring `R`:

1. **Computational box $T = [-m, m]^r$ (`LaurentBoxIdx`)**: finite index type
   `Fin r → Set.Icc (-(m : ℤ)) (m : ℤ)` of cardinality $(2m + 1)^r$, with exponent embedding
   `laurentBoxExp`, bounded inverse `laurentBoxIdxOfExp`, and origin `laurentBoxZero`.
2. **Row-vector encoding and coding (`laurentVec`, `laurentOfVec`, `laurentCode`)**: isomorphism
   between bounded-degree Laurent polynomials (`laurentDeg Q ≤ m`) and row vectors
   `LaurentBoxIdx r m → R`, together with the linear coding
   $\mathrm{code}_Q(\vec{u}) = \mathrm{vec}(Q) \cdot \vec{u}$.
3. **Bookkeeping and $p$-linear representation (`rzMatrix`, `rzLinearRep`)**: explicit action of
   $\Lambda_p(P^k \mathbf{x}^i)$ on the box basis and construction of
   `rzLinearRep P Q p m : InfiniteWord.LinearRep p R (LaurentBoxIdx r m)`.
4. **State vectors and automaticity (`rzStateVec`, `rzMatrix_mulVec_rzStateVec`,
   `rzLinearRep_eval_eq`, `isAutomatic_constantTerm_pow_mul`)**: recurrence
   $\gamma(k) V(n) = V(pn + k)$ for any `P` satisfying $P(\mathbf{x})^p = P(\mathbf{x}^p)$, exact
   evaluation `(rzLinearRep P Q p m).eval n = constantTerm (P ^ n * Q)`, and automaticity over
   finite rings.
5. **Morphic realization and zero contraction (`rzMorphism`, `rzFixedPoint`,
   `rzMatrix_zero_pow_eq_single`)**: prolongable $p$-uniform morphism whose fixed point is
   `rzStateVec P m`, scalar equivariance, and collapse of $\gamma(0)^{s'}$ for $s' \ge m + 1$ to
   the rank-one constant-term projector `Matrix.single laurentBoxZero laurentBoxZero 1`.

## Main declarations

* `ConstantTermSeq.LaurentBoxIdx`, `ConstantTermSeq.card_laurentBoxIdx`,
  `ConstantTermSeq.laurentBoxExp`, `ConstantTermSeq.laurentBoxIdxOfExp`,
  `ConstantTermSeq.laurentBoxZero`.
* `ConstantTermSeq.laurentVec`, `ConstantTermSeq.laurentOfVec`,
  `ConstantTermSeq.laurentDeg_laurentOfVec_le`, `ConstantTermSeq.laurentVec_laurentOfVec`,
  `ConstantTermSeq.laurentOfVec_laurentVec`, `ConstantTermSeq.laurentCode`,
  `ConstantTermSeq.laurentCodeWord`.
* `ConstantTermSeq.laurentLambda_pow_mul_single_exp`, `ConstantTermSeq.laurentDeg_eq_zero_imp`.
* `ConstantTermSeq.rzMatrix`, `ConstantTermSeq.laurentVec_vecMul_rzMatrix`,
  `ConstantTermSeq.rzMatrix_zero_mulVec_piSingle`, `ConstantTermSeq.rzLinearRep`,
  `ConstantTermSeq.rzLinearRep_step_zero_mulVec_final`,
  `ConstantTermSeq.rzLinearRep_evalWord_append_zeros`.
* `ConstantTermSeq.rzStateVec`, `ConstantTermSeq.dotProduct_laurentVec_rzStateVec`,
  `ConstantTermSeq.rzMatrix_mulVec_rzStateVec`, `ConstantTermSeq.rzLinearRep_stateVec_eq`,
  `ConstantTermSeq.rzLinearRep_eval_eq`, `ConstantTermSeq.rzLinearRep_eval_zmod`,
  `ConstantTermSeq.isAutomatic_constantTerm_pow_mul`, `ConstantTermSeq.isAutomatic_rzStateVec`,
  `ConstantTermSeq.isAutomatic_constantTerm_pow_mul_zmod`.
* `ConstantTermSeq.rzMorphism`, `ConstantTermSeq.isProlongable_rzMorphism`,
  `ConstantTermSeq.rzFixedPoint`, `ConstantTermSeq.rzFixedPoint_eq_rzStateVec`,
  `ConstantTermSeq.rzMorphism_block_smul`, `ConstantTermSeq.rzMorphism_pow_block_smul`.
* `ConstantTermSeq.rzMatrix_zero_pow_eq_single`,
  `ConstantTermSeq.rzMatrix_zero_pow_eq_single_of_le`,
  `ConstantTermSeq.rzLinearRep_wordProd_replicate_zero`,
  `ConstantTermSeq.rzMatrix_zero_pow_mulVec`.

## Source correspondence

`LinRepForConstantTerms.tex` (Section 3):
- Definition of $\mathrm{vec}(Q)$ and $\mathrm{code}_Q$: `ConstantTermSeq.LaurentBoxIdx`,
  `ConstantTermSeq.laurentVec`, `ConstantTermSeq.laurentOfVec`,
  `ConstantTermSeq.laurentCode`, `ConstantTermSeq.laurentCodeWord`.
- `\label{bookkeeping}`: `ConstantTermSeq.laurentLambda_pow_mul_single_exp`.
- `\label{linrepdef}`: `ConstantTermSeq.rzMatrix`, `ConstantTermSeq.rzLinearRep`,
  `ConstantTermSeq.laurentVec_vecMul_rzMatrix`, `ConstantTermSeq.rzLinearRep_eval_eq`.
- `\label{Vdef}`: `ConstantTermSeq.rzStateVec`.
- `\label{Vlemma}`: `ConstantTermSeq.rzMatrix_mulVec_rzStateVec`.
- `\label{morph}`: `ConstantTermSeq.rzMorphism`, `ConstantTermSeq.isProlongable_rzMorphism`,
  `ConstantTermSeq.rzFixedPoint`, `ConstantTermSeq.rzFixedPoint_eq_rzStateVec`.
- `\label{zero_out}`: `ConstantTermSeq.rzMatrix_zero_pow_eq_single`,
  `ConstantTermSeq.rzLinearRep_wordProd_replicate_zero`,
  `ConstantTermSeq.rzMatrix_zero_pow_mulVec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_21988

namespace ConstantTermSeq

/-! ### 1. Computational box $[-m, m]^r$ -/

section Box

/-- The computational box $[-m, m]^r \subseteq \mathbb{Z}^r$ indexing Laurent polynomials of degree
at most `m` in `r` variables. -/
def LaurentBoxIdx (r m : ℕ) : Type :=
  Fin r → Set.Icc (-(m : ℤ)) (m : ℤ)

instance instFintypeLaurentBoxIdx (r m : ℕ) : Fintype (LaurentBoxIdx r m) :=
  inferInstanceAs (Fintype (Fin r → Set.Icc (-(m : ℤ)) (m : ℤ)))

instance instDecidableEqLaurentBoxIdx (r m : ℕ) : DecidableEq (LaurentBoxIdx r m) :=
  inferInstanceAs (DecidableEq (Fin r → Set.Icc (-(m : ℤ)) (m : ℤ)))

/-- Cardinality of the computational box: $|[-m, m]^r| = (2m + 1)^r$. -/
theorem card_laurentBoxIdx (r m : ℕ) :
    Fintype.card (LaurentBoxIdx r m) = (2 * m + 1) ^ r := by
  change Fintype.card (Fin r → Set.Icc (-(m : ℤ)) (m : ℤ)) = (2 * m + 1) ^ r
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [← Int.natCast_inj]
  simp
  omega

/-- The exponent vector in `Fin r → ℤ` associated to a box index `i : LaurentBoxIdx r m`. -/
def laurentBoxExp {r m : ℕ} (i : LaurentBoxIdx r m) : Fin r → ℤ :=
  fun j ↦ (i j).1

/-- Definitional equality for `ConstantTermSeq.laurentBoxExp`. -/
theorem laurentBoxExp_def {r m : ℕ} (i : LaurentBoxIdx r m) :
    laurentBoxExp i = fun j ↦ (i j).1 := rfl

/-- `laurentBoxExp` is injective on `LaurentBoxIdx r m`. -/
theorem laurentBoxExp_injective {r m : ℕ} :
    Function.Injective (laurentBoxExp (r := r) (m := m)) :=
  fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)

@[simp, grind =]
theorem laurentBoxExp_eq_iff {r m : ℕ} (i j : LaurentBoxIdx r m) :
    laurentBoxExp i = laurentBoxExp j ↔ i = j := laurentBoxExp_injective.eq_iff

/-- Every coordinate of `laurentBoxExp i` has absolute value at most `m`. -/
theorem natAbs_laurentBoxExp_le {r m : ℕ} (i : LaurentBoxIdx r m) (j : Fin r) :
    (laurentBoxExp i j).natAbs ≤ m := by
  have hmem : -(m : ℤ) ≤ (i j).1 ∧ (i j).1 ≤ (m : ℤ) := (i j).2
  change (i j).1.natAbs ≤ m
  omega

/-- Construct a box index in `LaurentBoxIdx r m` from an exponent vector bounded by `m`. -/
def laurentBoxIdxOfExp {r m : ℕ} (e : Fin r → ℤ) (he : ∀ j : Fin r, (e j).natAbs ≤ m) :
    LaurentBoxIdx r m :=
  fun j ↦ ⟨e j, by have := he j; constructor <;> omega⟩

@[simp, grind =]
theorem laurentBoxExp_laurentBoxIdxOfExp {r m : ℕ} (e : Fin r → ℤ)
    (he : ∀ j : Fin r, (e j).natAbs ≤ m) :
    laurentBoxExp (laurentBoxIdxOfExp e he) = e := rfl

@[simp, grind =]
theorem laurentBoxIdxOfExp_laurentBoxExp {r m : ℕ} (i : LaurentBoxIdx r m) :
    laurentBoxIdxOfExp (laurentBoxExp i) (natAbs_laurentBoxExp_le i) = i :=
  laurentBoxExp_injective rfl

/-- The zero-exponent index `0 ∈ [-m, m]^r` corresponding to the constant monomial `1`. -/
def laurentBoxZero {r m : ℕ} : LaurentBoxIdx r m := laurentBoxIdxOfExp 0 (fun _ ↦ by simp)

instance instInhabitedLaurentBoxIdx (r m : ℕ) : Inhabited (LaurentBoxIdx r m) := ⟨laurentBoxZero⟩

@[simp, grind =]
theorem laurentBoxExp_zero {r m : ℕ} : laurentBoxExp (laurentBoxZero (r := r) (m := m)) = 0 := rfl

@[simp, grind =]
theorem laurentBoxExp_eq_zero_iff {r m : ℕ} (i : LaurentBoxIdx r m) :
    laurentBoxExp i = 0 ↔ i = laurentBoxZero := by
  rw [← laurentBoxExp_zero (r := r) (m := m), laurentBoxExp_eq_iff]

end Box

/-! ### 2. Row encoding, reconstruction, and linear coding -/

section Encoding

variable {R : Type*} [Semiring R] {r : ℕ}

/-- Row vector $\mathrm{vec}(Q)$ recording the coefficients of `Q` at all exponents in
`LaurentBoxIdx r m`. -/
def laurentVec (m : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) : LaurentBoxIdx r m → R :=
  fun i ↦ Q.coeff (laurentBoxExp i)

/-- Definitional equality for `ConstantTermSeq.laurentVec`. -/
theorem laurentVec_def (m : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m Q = fun i ↦ Q.coeff (laurentBoxExp i) := rfl

@[simp, grind =]
theorem laurentVec_apply (m : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) (i : LaurentBoxIdx r m) :
    laurentVec m Q i = Q.coeff (laurentBoxExp i) := rfl

@[simp, grind =]
theorem laurentVec_zero (m : ℕ) :
    laurentVec m (0 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := rfl

@[simp, grind =]
theorem laurentVec_add (m : ℕ) (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m (P + Q) = laurentVec m P + laurentVec m Q := rfl

@[simp, grind =]
theorem laurentVec_smul {A : Type*} [SMulZeroClass A R] (m : ℕ) (a : A)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m (a • Q) = a • laurentVec m Q := rfl

/-- `laurentVec` sends `1` to the standard basis vector supported at `laurentBoxZero`. -/
@[simp, grind =]
theorem laurentVec_one_eq_piSingle (m : ℕ) :
    laurentVec m (1 : AddMonoidAlgebra R (Fin r → ℤ)) = Pi.single laurentBoxZero 1 := by
  ext i
  rw [laurentVec_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Pi.single_apply]
  have heq : (0 : Fin r → ℤ) = laurentBoxExp i ↔ i = laurentBoxZero := by
    rw [eq_comm, laurentBoxExp_eq_zero_iff]
  simp [heq]

/-- `laurentVec` commutes with ring homomorphisms applied to coefficients. -/
theorem laurentVec_map_ringHom {S : Type*} [Semiring S] (φ : R →+* S) (m : ℕ)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ Q) = fun i ↦ φ (laurentVec m Q i) :=
  rfl

/-- Reconstruct a bounded-degree Laurent polynomial from a coefficient vector on
`LaurentBoxIdx r m`. -/
noncomputable def laurentOfVec {m : ℕ} (u : LaurentBoxIdx r m → R) :
    AddMonoidAlgebra R (Fin r → ℤ) :=
  ∑ i : LaurentBoxIdx r m, AddMonoidAlgebra.single (laurentBoxExp i) (u i)

/-- Definitional equality for `ConstantTermSeq.laurentOfVec`. -/
theorem laurentOfVec_def {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentOfVec u = ∑ i : LaurentBoxIdx r m, AddMonoidAlgebra.single (laurentBoxExp i) (u i) :=
  rfl

@[simp, grind =]
theorem coeff_laurentOfVec_boxExp {m : ℕ} (u : LaurentBoxIdx r m → R) (i : LaurentBoxIdx r m) :
    (laurentOfVec u).coeff (laurentBoxExp i) = u i := by
  rw [laurentOfVec_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : laurentBoxExp j ≠ laurentBoxExp i := laurentBoxExp_injective.ne hj
    simp [AddMonoidAlgebra.coeff_single, hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

@[simp, grind =]
theorem laurentOfVec_zero (m : ℕ) :
    laurentOfVec (0 : LaurentBoxIdx r m → R) = 0 := by simp [laurentOfVec_def]

@[simp, grind =]
theorem laurentOfVec_add {m : ℕ} (u v : LaurentBoxIdx r m → R) :
    laurentOfVec (u + v) = laurentOfVec u + laurentOfVec v := by
  simp [laurentOfVec_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem laurentOfVec_smul {m : ℕ} (c : R) (u : LaurentBoxIdx r m → R) :
    laurentOfVec (c • u) = c • laurentOfVec u := by simp [laurentOfVec_def, Finset.smul_sum]

@[simp, grind =]
theorem laurentOfVec_piSingle {m : ℕ} (i : LaurentBoxIdx r m) (c : R) :
    laurentOfVec (Pi.single i c) = AddMonoidAlgebra.single (laurentBoxExp i) c := by
  rw [laurentOfVec_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every polynomial reconstructed via `laurentOfVec` has Laurent degree at most `m`. -/
theorem laurentDeg_laurentOfVec_le {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentDeg (laurentOfVec u) ≤ m := by
  refine laurentDeg_le_iff.mpr fun e he j ↦ ?_
  have hne : (laurentOfVec u).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [laurentOfVec_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hi
  have heq : laurentBoxExp i = e := by
    by_contra hne_eq
    simp [hne_eq] at hi
  rw [← heq]
  exact natAbs_laurentBoxExp_le i j

/-- `laurentVec` is a left inverse to `laurentOfVec`. -/
@[simp, grind =]
theorem laurentVec_laurentOfVec {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentVec m (laurentOfVec u) = u := by
  ext i
  rw [laurentVec_apply, coeff_laurentOfVec_boxExp]

/-- `laurentOfVec` is a left inverse to `laurentVec` on polynomials of degree at most `m`. -/
theorem laurentOfVec_laurentVec {m : ℕ} {Q : AddMonoidAlgebra R (Fin r → ℤ)}
    (hQ : laurentDeg Q ≤ m) :
    laurentOfVec (laurentVec m Q) = Q := by
  ext e
  by_cases he : ∀ j : Fin r, (e j).natAbs ≤ m
  · let i : LaurentBoxIdx r m := laurentBoxIdxOfExp e he
    have hi : laurentBoxExp i = e := laurentBoxExp_laurentBoxIdxOfExp e he
    rw [← hi, coeff_laurentOfVec_boxExp, laurentVec_apply]
  · push Not at he
    obtain ⟨j, hj⟩ := he
    have hQ0 : Q.coeff e = 0 := by
      by_contra hne
      have hle := (natAbs_le_laurentDeg_of_coeff_ne_zero hne j).trans hQ
      omega
    have hL0 : (laurentOfVec (laurentVec m Q)).coeff e = 0 := by
      by_contra hne
      have hle := (natAbs_le_laurentDeg_of_coeff_ne_zero hne j).trans
        (laurentDeg_laurentOfVec_le (laurentVec m Q))
      omega
    rw [hL0, hQ0]

/-- Coding map $\mathrm{code}_Q(\vec{u}) = \mathrm{vec}(Q) \cdot \vec{u}$ on a vector
`u : LaurentBoxIdx r m → R`. -/
def laurentCode {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u : LaurentBoxIdx r m → R) : R :=
  dotProduct (laurentVec m Q) u

/-- Definitional equality for `ConstantTermSeq.laurentCode`. -/
theorem laurentCode_def {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u : LaurentBoxIdx r m → R) :
    laurentCode Q u = dotProduct (laurentVec m Q) u := rfl

@[simp, grind =]
theorem laurentCode_zero {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentCode (0 : AddMonoidAlgebra R (Fin r → ℤ)) u = 0 := by simp [laurentCode_def]

@[simp, grind =]
theorem laurentCode_zero_right {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentCode Q (0 : LaurentBoxIdx r m → R) = 0 := by simp [laurentCode_def]

/-- `laurentCode` is additive in the polynomial argument. -/
theorem laurentCode_add_left {m : ℕ} (P Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u : LaurentBoxIdx r m → R) :
    laurentCode (P + Q) u = laurentCode P u + laurentCode Q u := by simp [laurentCode_def]

/-- `laurentCode` is additive in the vector argument. -/
theorem laurentCode_add_right {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u v : LaurentBoxIdx r m → R) :
    laurentCode Q (u + v) = laurentCode Q u + laurentCode Q v := by simp [laurentCode_def]

/-- `laurentCode` is scalar-linear in the polynomial argument. -/
theorem laurentCode_smul_left {m : ℕ} (c : R) (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u : LaurentBoxIdx r m → R) :
    laurentCode (c • Q) u = c * laurentCode Q u := by simp [laurentCode_def]

@[simp, grind =]
theorem laurentCode_one {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentCode (1 : AddMonoidAlgebra R (Fin r → ℤ)) u = u laurentBoxZero := by
  simp [laurentCode_def]

@[simp, grind =]
theorem laurentCode_piSingle {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (i : LaurentBoxIdx r m) (c : R) :
    laurentCode Q (Pi.single i c) = Q.coeff (laurentBoxExp i) * c := by simp [laurentCode_def]

/-- Word-level coding map $\mathrm{code}_Q : (R^T)^* \to R^*$ applying `laurentCode Q`
letterwise. -/
def laurentCodeWord {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (w : List (LaurentBoxIdx r m → R)) : List R :=
  w.map (laurentCode Q)

/-- Definitional equality for `ConstantTermSeq.laurentCodeWord`. -/
theorem laurentCodeWord_def {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (w : List (LaurentBoxIdx r m → R)) :
    laurentCodeWord Q w = w.map (laurentCode Q) := rfl

@[simp, grind =]
theorem laurentCodeWord_nil {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentCodeWord Q ([] : List (LaurentBoxIdx r m → R)) = [] := rfl

@[simp, grind =]
theorem laurentCodeWord_cons {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u : LaurentBoxIdx r m → R) (w : List (LaurentBoxIdx r m → R)) :
    laurentCodeWord Q (u :: w) = laurentCode Q u :: laurentCodeWord Q w := rfl

@[simp, grind =]
theorem laurentCodeWord_append {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (u v : List (LaurentBoxIdx r m → R)) :
    laurentCodeWord Q (u ++ v) = laurentCodeWord Q u ++ laurentCodeWord Q v := List.map_append

@[simp, grind =]
theorem length_laurentCodeWord {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (w : List (LaurentBoxIdx r m → R)) :
    (laurentCodeWord Q w).length = w.length := by simp [laurentCodeWord_def]

@[simp, grind =]
theorem getElem_laurentCodeWord {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (w : List (LaurentBoxIdx r m → R)) (i : ℕ) (hi : i < (laurentCodeWord Q w).length) :
    (laurentCodeWord Q w)[i] = laurentCode Q (w[i]'(length_laurentCodeWord Q w ▸ hi)) := by
  simp [laurentCodeWord_def]

end Encoding

section EncodingComm

variable {R : Type*} [CommSemiring R] {r : ℕ}

/-- `laurentCode` is scalar-linear in the vector argument over a commutative semiring. -/
theorem laurentCode_smul_right {m : ℕ} (Q : AddMonoidAlgebra R (Fin r → ℤ))
    (c : R) (u : LaurentBoxIdx r m → R) :
    laurentCode Q (c • u) = c • laurentCode Q u := by simp [laurentCode_def]

end EncodingComm

section EncodingRing

variable {R : Type*} [Ring R] {r : ℕ}

@[simp, grind =]
theorem laurentVec_neg (m : ℕ) (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m (-Q) = -laurentVec m Q := rfl

@[simp, grind =]
theorem laurentVec_sub (m : ℕ) (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    laurentVec m (P - Q) = laurentVec m P - laurentVec m Q := rfl

@[simp, grind =]
theorem laurentOfVec_neg {m : ℕ} (u : LaurentBoxIdx r m → R) :
    laurentOfVec (-u) = -laurentOfVec u := by simp [laurentOfVec_def]

@[simp, grind =]
theorem laurentOfVec_sub {m : ℕ} (u v : LaurentBoxIdx r m → R) :
    laurentOfVec (u - v) = laurentOfVec u - laurentOfVec v := by
  simp [laurentOfVec_def, Finset.sum_sub_distrib]

end EncodingRing

/-! ### 3. Bookkeeping and the $p$-linear representation -/

section Bookkeeping

variable {R : Type*} [Semiring R] {r : ℕ}

/-- A Laurent polynomial of Laurent degree `0` is a constant monomial. -/
theorem laurentDeg_eq_zero_imp {Q : AddMonoidAlgebra R (Fin r → ℤ)} (hQ : laurentDeg Q = 0) :
    Q = AddMonoidAlgebra.single 0 (constantTerm Q) := by
  ext e
  by_cases he : e = 0
  · subst he
    simp [constantTerm_def]
  · have hne : ∃ j : Fin r, e j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact he (funext hall)
    obtain ⟨j, hj⟩ := hne
    have hQ0 : Q.coeff e = 0 := by
      by_contra hcoeff
      have hle := natAbs_le_laurentDeg_of_coeff_ne_zero hcoeff j
      rw [hQ] at hle
      exact hj (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    simp [hQ0, Ne.symm he]

/-- **Bookkeeping identity**: for `0 < p`, `k < p`, and `laurentDeg P - 1 ≤ m`, expanding
$\Lambda_p(P^k \mathbf{x}^i)$ on the box basis `LaurentBoxIdx r m` yields
$\sum_{j \in T} \mathrm{coeff}_{pj - i}(P^k)\, \mathbf{x}^j$. -/
theorem laurentLambda_pow_mul_single_exp {p m k : ℕ} (hp : 0 < p) (hk : k < p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) (hP : laurentDeg P - 1 ≤ m)
    (i : LaurentBoxIdx r m) :
    laurentLambda p (P ^ k * AddMonoidAlgebra.single (laurentBoxExp i) 1) =
      ∑ j : LaurentBoxIdx r m,
        AddMonoidAlgebra.single (laurentBoxExp j)
          ((P ^ k).coeff (fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t)) := by
  have hi_deg : laurentDeg (AddMonoidAlgebra.single (laurentBoxExp i) (1 : R)) ≤ m := by
    refine (laurentDeg_single_le (laurentBoxExp i) (1 : R)).trans ?_
    exact Finset.sup_le fun j _ ↦ natAbs_laurentBoxExp_le i j
  have hdeg : laurentDeg (laurentLambda p (P ^ k * AddMonoidAlgebra.single (laurentBoxExp i) 1)) ≤
      m :=
    laurentDeg_laurentLambda_pow_mul_le hk hP hi_deg
  rw [← laurentOfVec_laurentVec hdeg, laurentOfVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [laurentVec_apply, coeff_laurentLambda_of_pos hp, AddMonoidAlgebra.coeff_mul_single_apply,
    mul_one]
  rfl

end Bookkeeping

section LinearRepDef

variable {R : Type*} [CommSemiring R] {r : ℕ}

/-- Transition matrix $\gamma(k) = (\mathrm{coeff}_{p j - i}(P^k))_{i, j \in T}$ of the
Rowland--Zeilberger $p$-linear representation on `LaurentBoxIdx r m`. -/
noncomputable def rzMatrix (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m k : ℕ) :
    Matrix (LaurentBoxIdx r m) (LaurentBoxIdx r m) R :=
  Matrix.of fun i j ↦
    (P ^ k).coeff (fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t)

/-- Definitional equality for `ConstantTermSeq.rzMatrix`. -/
theorem rzMatrix_def (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m k : ℕ) :
    rzMatrix P p m k = Matrix.of fun i j ↦
      (P ^ k).coeff (fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t) :=
  rfl

@[simp, grind =]
theorem rzMatrix_apply (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m k : ℕ)
    (i j : LaurentBoxIdx r m) :
    rzMatrix P p m k i j =
      (P ^ k).coeff (fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t) :=
  rfl

/-- Left row-vector action of `rzMatrix P p m k` computes the box coefficients of
$\Lambda_p(P^k Q)$ whenever `laurentDeg Q ≤ m` and `0 < p`. -/
theorem laurentVec_vecMul_rzMatrix {p m : ℕ} (hp : 0 < p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) {Q : AddMonoidAlgebra R (Fin r → ℤ)}
    (hQ : laurentDeg Q ≤ m) (k : ℕ) :
    Matrix.vecMul (laurentVec m Q) (rzMatrix P p m k) =
      laurentVec m (laurentLambda p (P ^ k * Q)) := by
  ext j
  rw [Matrix.vecMul_apply_eq_sum, laurentVec_apply, coeff_laurentLambda_of_pos hp]
  conv_rhs => rw [← laurentOfVec_laurentVec hQ, laurentOfVec_def]
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : AddMonoidAlgebra.single (laurentBoxExp i) (Q.coeff (laurentBoxExp i)) =
      Q.coeff (laurentBoxExp i) • AddMonoidAlgebra.single (laurentBoxExp i) (1 : R) := by
    simp
  rw [laurentVec_apply, rzMatrix_apply, hsingle, mul_smul_comm, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_mul_single_apply,
    mul_one]
  rfl

/-- The `0`-digit transition matrix fixes the constant-term basis column vector
`Pi.single laurentBoxZero 1`. -/
theorem rzMatrix_zero_mulVec_piSingle (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    rzMatrix P p m 0 *ᵥ Pi.single laurentBoxZero (1 : R) = Pi.single laurentBoxZero 1 := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, rzMatrix_apply, pow_zero,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Pi.single_apply]
  have hneg : (0 : Fin r → ℤ) = (fun t ↦ -laurentBoxExp i t) ↔ i = laurentBoxZero := by
    change (0 : Fin r → ℤ) = -laurentBoxExp i ↔ i = laurentBoxZero
    rw [eq_comm, neg_eq_zero, laurentBoxExp_eq_zero_iff]
  simp [hneg]

/-- The $p$-linear representation `(vec(Q), γ, e_0)` computing $\mathrm{ct}[P^n Q]$ over `R`. -/
noncomputable def rzLinearRep (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    InfiniteWord.LinearRep p R (LaurentBoxIdx r m) where
  init := laurentVec m Q
  step d := rzMatrix P p m (d : ℕ)
  final := Pi.single laurentBoxZero 1

/-- Definitional equality for `ConstantTermSeq.rzLinearRep`. -/
theorem rzLinearRep_def (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    rzLinearRep P Q p m =
      ⟨laurentVec m Q, fun d ↦ rzMatrix P p m (d : ℕ), Pi.single laurentBoxZero 1⟩ := rfl

@[simp, grind =]
theorem rzLinearRep_init (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    (rzLinearRep P Q p m).init = laurentVec m Q := rfl

@[simp, grind =]
theorem rzLinearRep_step (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) (d : Fin p) :
    (rzLinearRep P Q p m).step d = rzMatrix P p m (d : ℕ) := rfl

@[simp, grind =]
theorem rzLinearRep_final (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    (rzLinearRep P Q p m).final = Pi.single laurentBoxZero 1 := rfl

/-- Digit `0` fixes the final vector of `rzLinearRep P Q p m`. -/
theorem rzLinearRep_step_zero_mulVec_final {p : ℕ} [NeZero p]
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (m : ℕ) :
    (rzLinearRep P Q p m).step 0 *ᵥ (rzLinearRep P Q p m).final =
      (rzLinearRep P Q p m).final := by
  simpa [rzLinearRep] using rzMatrix_zero_mulVec_piSingle P p m

/-- Appending trailing zero digits preserves `(rzLinearRep P Q p m).evalWord`. -/
theorem rzLinearRep_evalWord_append_zeros {p : ℕ} [NeZero p]
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) (m : ℕ) (w : List (Fin p)) (t : ℕ) :
    (rzLinearRep P Q p m).evalWord (w ++ List.replicate t 0) =
      (rzLinearRep P Q p m).evalWord w :=
  (rzLinearRep P Q p m).eval_append_zeros (rzLinearRep_step_zero_mulVec_final P Q m) w t

end LinearRepDef

/-! ### 4. Reverse Rowland--Zeilberger state vectors and automaticity -/

section StateVec

variable {R : Type*} [CommSemiring R] {r : ℕ}

/-- The $n$-th reverse Rowland--Zeilberger state column vector
$V(n) = (\mathrm{ct}[P^n \mathbf{x}^i])_{i \in T}$. -/
noncomputable def rzStateVec (P : AddMonoidAlgebra R (Fin r → ℤ)) (m n : ℕ) :
    LaurentBoxIdx r m → R :=
  fun i ↦ constantTerm (P ^ n * AddMonoidAlgebra.single (laurentBoxExp i) 1)

/-- Definitional equality for `ConstantTermSeq.rzStateVec`. -/
theorem rzStateVec_def (P : AddMonoidAlgebra R (Fin r → ℤ)) (m n : ℕ) :
    rzStateVec P m n =
      fun i ↦ constantTerm (P ^ n * AddMonoidAlgebra.single (laurentBoxExp i) 1) := rfl

@[simp, grind =]
theorem rzStateVec_apply (P : AddMonoidAlgebra R (Fin r → ℤ)) (m n : ℕ)
    (i : LaurentBoxIdx r m) :
    rzStateVec P m n i = constantTerm (P ^ n * AddMonoidAlgebra.single (laurentBoxExp i) 1) := rfl

/-- Coefficient expression `rzStateVec P m n i = (P ^ n).coeff (-laurentBoxExp i)`. -/
theorem rzStateVec_apply_eq_coeff (P : AddMonoidAlgebra R (Fin r → ℤ)) (m n : ℕ)
    (i : LaurentBoxIdx r m) :
    rzStateVec P m n i = (P ^ n).coeff (-laurentBoxExp i) := by
  simp [rzStateVec_apply, constantTerm_def, AddMonoidAlgebra.coeff_mul_single_apply]

/-- At `n = 0`, `rzStateVec P m 0` is the standard basis vector at `laurentBoxZero`. -/
@[simp, grind =]
theorem rzStateVec_zero_eq_piSingle (P : AddMonoidAlgebra R (Fin r → ℤ)) (m : ℕ) :
    rzStateVec P m 0 = Pi.single laurentBoxZero (1 : R) := by
  ext i
  rw [rzStateVec_apply, pow_zero, one_mul, constantTerm_single, Pi.single_apply]
  have heq : laurentBoxExp i = 0 ↔ i = laurentBoxZero := laurentBoxExp_eq_zero_iff i
  simp [heq]

/-- The `laurentBoxZero`-entry of `rzStateVec P m n` is `constantTerm (P ^ n)`. -/
@[grind =]
theorem rzStateVec_apply_boxZero (P : AddMonoidAlgebra R (Fin r → ℤ)) (m n : ℕ) :
    rzStateVec P m n laurentBoxZero = constantTerm (P ^ n) := by
  simp [rzStateVec_apply, ← AddMonoidAlgebra.one_def]

/-- Pairing `laurentVec m Q` with `rzStateVec P m n` computes `constantTerm (P ^ n * Q)` when
`laurentDeg Q ≤ m`. -/
theorem dotProduct_laurentVec_rzStateVec (P : AddMonoidAlgebra R (Fin r → ℤ))
    {m : ℕ} {Q : AddMonoidAlgebra R (Fin r → ℤ)} (hQ : laurentDeg Q ≤ m) (n : ℕ) :
    dotProduct (laurentVec m Q) (rzStateVec P m n) = constantTerm (P ^ n * Q) := by
  conv_rhs => rw [← laurentOfVec_laurentVec hQ, laurentOfVec_def]
  rw [Finset.mul_sum, constantTerm_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : AddMonoidAlgebra.single (laurentBoxExp i) (Q.coeff (laurentBoxExp i)) =
      Q.coeff (laurentBoxExp i) • AddMonoidAlgebra.single (laurentBoxExp i) (1 : R) := by
    simp
  rw [laurentVec_apply, rzStateVec_apply, constantTerm_def, hsingle, mul_smul_comm,
    AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The coding map `laurentCode Q` evaluated on `rzStateVec P m n` computes
`constantTerm (P ^ n * Q)` whenever `laurentDeg Q ≤ m`. -/
theorem laurentCode_rzStateVec (P : AddMonoidAlgebra R (Fin r → ℤ))
    {m : ℕ} {Q : AddMonoidAlgebra R (Fin r → ℤ)} (hQ : laurentDeg Q ≤ m) (n : ℕ) :
    laurentCode Q (rzStateVec P m n) = constantTerm (P ^ n * Q) :=
  dotProduct_laurentVec_rzStateVec P hQ n

/-- **Reverse Rowland--Zeilberger recurrence**: for `0 < p`, `k < p`, `P ^ p = expandVars p P`, and
`laurentDeg P - 1 ≤ m`, $\gamma(k) \cdot V(n) = V(pn + k)$. -/
theorem rzMatrix_mulVec_rzStateVec {p m k : ℕ} (hp : 0 < p) (hk : k < p)
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (hP : laurentDeg P - 1 ≤ m) (n : ℕ) :
    rzMatrix P p m k *ᵥ rzStateVec P m n = rzStateVec P m (p * n + k) := by
  ext i
  symm
  rw [rzStateVec_apply, constantTerm_pow_mul_add_of_pow_eq_expandVars hp hFrob _ n k,
    laurentLambda_pow_mul_single_exp hp hk P hP i, Finset.mul_sum, constantTerm_def,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsingle : AddMonoidAlgebra.single (laurentBoxExp j)
        ((P ^ k).coeff fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t) =
      ((P ^ k).coeff fun t ↦ (p : ℤ) * laurentBoxExp j t - laurentBoxExp i t) •
        AddMonoidAlgebra.single (laurentBoxExp j) (1 : R) := by
    simp
  rw [rzMatrix_apply, rzStateVec_apply, constantTerm_def, hsingle, mul_smul_comm,
    AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- For `2 ≤ p`, `P ^ p = expandVars p P`, and `laurentDeg P - 1 ≤ m`, the state vector of
`rzLinearRep P Q p m` at `n` equals `rzStateVec P m n`. -/
theorem rzLinearRep_stateVec_eq {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ}
    {P Q : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (hP : laurentDeg P - 1 ≤ m) (n : ℕ) :
    (rzLinearRep P Q p m).stateVec n = rzStateVec P m n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [rzLinearRep]
    · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp
      let d : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
      have hdecomp : p * (n / p) + (d : ℕ) = n := Nat.div_add_mod n p
      calc
        (rzLinearRep P Q p m).stateVec n
          = (rzLinearRep P Q p m).stateVec (p * (n / p) + d) := by rw [hdecomp]
        _ = (rzLinearRep P Q p m).step d *ᵥ (rzLinearRep P Q p m).stateVec (n / p) :=
              InfiniteWord.LinearRep.stateVec_mul_add _ hp
                (rzLinearRep_step_zero_mulVec_final P Q m) d (n / p)
        _ = rzMatrix P p m (d : ℕ) *ᵥ rzStateVec P m (n / p) := by
              rw [rzLinearRep_step, ih (n / p) hlt]
        _ = rzStateVec P m (p * (n / p) + d) :=
              rzMatrix_mulVec_rzStateVec (NeZero.pos p) d.isLt hFrob hP (n / p)
        _ = rzStateVec P m n := by rw [hdecomp]

/-- **Main linear-representation evaluation theorem**: for `2 ≤ p`, `P ^ p = expandVars p P`,
`laurentDeg P - 1 ≤ m`, and `laurentDeg Q ≤ m`,
`(rzLinearRep P Q p m).eval n = constantTerm (P ^ n * Q)`. -/
theorem rzLinearRep_eval_eq {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ}
    {P Q : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (hP : laurentDeg P - 1 ≤ m) (hQ : laurentDeg Q ≤ m) (n : ℕ) :
    (rzLinearRep P Q p m).eval n = constantTerm (P ^ n * Q) := by
  rw [InfiniteWord.LinearRep.eval_eq_dotProduct_stateVec, rzLinearRep_stateVec_eq hp hFrob hP n]
  exact dotProduct_laurentVec_rzStateVec P hQ n

/-- Specialization of `rzLinearRep_eval_eq` over `ZMod p` for a prime `p`. -/
theorem rzLinearRep_eval_zmod {p : ℕ} [NeZero p] (hp : p.Prime) {m : ℕ}
    {P Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)}
    (hP : laurentDeg P - 1 ≤ m) (hQ : laurentDeg Q ≤ m) (n : ℕ) :
    (rzLinearRep P Q p m).eval n = constantTerm (P ^ n * Q) :=
  rzLinearRep_eval_eq hp.two_le (pow_prime_eq_expandVars_zmod hp P) hP hQ n

/-- Over a finite commutative semiring `R`, if `2 ≤ p` and `P ^ p = expandVars p P`, then the
constant-term sequence `n ↦ constantTerm (P ^ n * Q)` is `p`-automatic. -/
theorem isAutomatic_constantTerm_pow_mul {p : ℕ} [NeZero p] [Finite R] (hp : 2 ≤ p)
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    TauCeti.IsAutomatic p fun n ↦ constantTerm (P ^ n * Q) := by
  let m : ℕ := max (laurentDeg P - 1) (laurentDeg Q)
  have heq : (fun n ↦ constantTerm (P ^ n * Q)) = (rzLinearRep P Q p m).eval :=
    funext fun n ↦ (rzLinearRep_eval_eq hp hFrob (le_max_left _ _) (le_max_right _ _) n).symm
  rw [heq]
  exact (rzLinearRep P Q p m).isAutomatic_eval

/-- Over `ZMod p` for a prime `p`, the constant-term sequence `n ↦ constantTerm (P ^ n * Q)` is
`p`-automatic. -/
theorem isAutomatic_constantTerm_pow_mul_zmod {p : ℕ} [NeZero p] (hp : p.Prime)
    (P Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    TauCeti.IsAutomatic p fun n ↦ constantTerm (P ^ n * Q) :=
  isAutomatic_constantTerm_pow_mul hp.two_le (pow_prime_eq_expandVars_zmod hp P) Q

/-- For integer Laurent polynomials `P, Q` and a prime `p`, the sequence
`n ↦ (constantTerm (P ^ n * Q) : ZMod p)` is `p`-automatic. -/
theorem isAutomatic_intCast_constantTerm_pow_mul_zmod {p : ℕ} [NeZero p] (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    TauCeti.IsAutomatic p fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p) := by
  let Φ := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom (ZMod p))
  have heq : (fun n ↦ ((constantTerm (P ^ n * Q) : ℤ) : ZMod p)) =
      fun n ↦ constantTerm (Φ P ^ n * Φ Q) := by
    funext n
    change Int.castRingHom (ZMod p) (constantTerm (P ^ n * Q)) = _
    rw [← constantTerm_map_ringHom (Int.castRingHom (ZMod p)), map_mul, map_pow]
  rw [heq]
  exact isAutomatic_constantTerm_pow_mul_zmod hp (Φ P) (Φ Q)

end StateVec

/-! ### 5. Prolongable $p$-uniform morphism $\sigma$ and fixed point $\alpha$ -/

section Morphism

variable {R : Type*} [CommSemiring R] {r : ℕ}

/-- The $p$-uniform morphism $\sigma(\vec{u}) = (\gamma(0)\vec{u})\cdots(\gamma(p-1)\vec{u})$ on
`LaurentBoxIdx r m → R`. -/
noncomputable def rzMorphism (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    TauCeti.UniformMorphism p (LaurentBoxIdx r m → R) :=
  (rzLinearRep P 1 p m).toUniformMorphism

/-- Definitional equality for `ConstantTermSeq.rzMorphism`. -/
theorem rzMorphism_def (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) :
    rzMorphism P p m = (rzLinearRep P 1 p m).toUniformMorphism := rfl

@[simp, grind =]
theorem rzMorphism_block (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ)
    (u : LaurentBoxIdx r m → R) (d : Fin p) :
    (rzMorphism P p m).block u d = rzMatrix P p m (d : ℕ) *ᵥ u := rfl

/-- `rzMorphism P p m` is prolongable at `rzStateVec P m 0` (the constant-term basis vector). -/
theorem isProlongable_rzMorphism {p : ℕ} [NeZero p]
    (P : AddMonoidAlgebra R (Fin r → ℤ)) (m : ℕ) :
    (rzMorphism P p m).IsProlongable (rzStateVec P m 0) := by
  rw [rzStateVec_zero_eq_piSingle]
  exact (rzLinearRep P 1 p m).isProlongable_toUniformMorphism_iff.mpr
    (rzLinearRep_step_zero_mulVec_final P 1 m)

/-- The infinite fixed point $\alpha = \sigma^\omega(V(0))$ of `rzMorphism P p m`. -/
noncomputable def rzFixedPoint (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) [NeZero p] :
    ℕ → (LaurentBoxIdx r m → R) :=
  (rzMorphism P p m).fixedPoint (rzStateVec P m 0)

/-- Definitional equality for `ConstantTermSeq.rzFixedPoint`. -/
theorem rzFixedPoint_def (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) [NeZero p] :
    rzFixedPoint P p m = (rzMorphism P p m).fixedPoint (rzStateVec P m 0) := rfl

@[simp, grind =]
theorem rzFixedPoint_zero (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ) [NeZero p] :
    rzFixedPoint P p m 0 = rzStateVec P m 0 := TauCeti.UniformMorphism.fixedPoint_zero _ _

/-- For `2 ≤ p`, `P ^ p = expandVars p P`, and `laurentDeg P - 1 ≤ m`, the $n$-th term of
`rzFixedPoint P p m` equals `rzStateVec P m n`. -/
theorem rzFixedPoint_eq_rzStateVec {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ}
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (hP : laurentDeg P - 1 ≤ m) (n : ℕ) :
    rzFixedPoint P p m n = rzStateVec P m n := by
  rw [rzFixedPoint_def, rzMorphism_def, rzStateVec_zero_eq_piSingle, ← rzLinearRep_final P 1 p m,
    InfiniteWord.LinearRep.fixedPoint_toUniformMorphism (rzLinearRep P 1 p m) hp
      (rzLinearRep_step_zero_mulVec_final P 1 m)]
  exact rzLinearRep_stateVec_eq hp hFrob hP n

/-- Over a finite commutative semiring `R`, `rzStateVec P m` is `p`-automatic whenever `2 ≤ p`,
`P ^ p = expandVars p P`, and `laurentDeg P - 1 ≤ m`. -/
theorem isAutomatic_rzStateVec {p : ℕ} [NeZero p] [Finite R] (hp : 2 ≤ p) {m : ℕ}
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hFrob : P ^ p = expandVars p P)
    (hP : laurentDeg P - 1 ≤ m) :
    TauCeti.IsAutomatic p (rzStateVec P m) := by
  have heq : rzStateVec P m = rzFixedPoint P p m :=
    funext fun n ↦ (rzFixedPoint_eq_rzStateVec hp hFrob hP n).symm
  rw [heq, rzFixedPoint_def]
  exact (rzMorphism P p m).isAutomatic_fixedPoint (rzStateVec P m 0)

/-- Single-step scalar equivariance of `rzMorphism P p m`:
`(rzMorphism P p m).block (c • u) d = c • (rzMorphism P p m).block u d`. -/
theorem rzMorphism_block_smul (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ)
    (c : R) (u : LaurentBoxIdx r m → R) (d : Fin p) :
    (rzMorphism P p m).block (c • u) d = c • (rzMorphism P p m).block u d := by
  simp [rzMorphism_block, Matrix.mulVec_smul]

/-- Iterated block-power scalar equivariance of `rzMorphism P p m`:
`((rzMorphism P p m).pow t).block (c • u) d = c • ((rzMorphism P p m).pow t).block u d`. -/
theorem rzMorphism_pow_block_smul {p : ℕ} [NeZero p] (P : AddMonoidAlgebra R (Fin r → ℤ))
    (m t : ℕ) (c : R) (u : LaurentBoxIdx r m → R) (d : Fin (p ^ t)) :
    ((rzMorphism P p m).pow t).block (c • u) d = c • ((rzMorphism P p m).pow t).block u d := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    rw [TauCeti.UniformMorphism.pow_succ_block, TauCeti.UniformMorphism.pow_succ_block, ih]
    exact rzMorphism_block_smul P p m c _ _

/-- Word-expansion scalar equivariance of `rzMorphism P p m`:
`(rzMorphism P p m).expandWord (w.map (c • ·)) = ((rzMorphism P p m).expandWord w).map (c • ·)`. -/
theorem rzMorphism_expandWord_smul (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m : ℕ)
    (c : R) (w : List (LaurentBoxIdx r m → R)) :
    (rzMorphism P p m).expandWord (w.map (c • ·)) =
      ((rzMorphism P p m).expandWord w).map (c • ·) := by
  induction w with
  | nil => simp
  | cons u w ih =>
    rw [List.map_cons, TauCeti.UniformMorphism.expandWord_cons,
      TauCeti.UniformMorphism.expandWord_cons, List.map_append, ih]
    congr 1
    simp [TauCeti.UniformMorphism.wordBlock_def, List.map_map, Function.comp_def,
      Matrix.mulVec_smul]

/-- Iterated prefix word scalar equivariance of `rzMorphism P p m`:
`(rzMorphism P p m).iterWord (c • u) t = ((rzMorphism P p m).iterWord u t).map (c • ·)`. -/
theorem rzMorphism_iterWord_smul (P : AddMonoidAlgebra R (Fin r → ℤ)) (p m t : ℕ)
    (c : R) (u : LaurentBoxIdx r m → R) :
    (rzMorphism P p m).iterWord (c • u) t = ((rzMorphism P p m).iterWord u t).map (c • ·) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [TauCeti.UniformMorphism.iterWord_succ, TauCeti.UniformMorphism.iterWord_succ, ih,
      rzMorphism_expandWord_smul]

end Morphism

/-! ### 6. Zero-digit contraction $\gamma(0)^s = e_{0, 0}$ -/

section ZeroOut

variable {R : Type*} [CommSemiring R] {r : ℕ}

private lemma vecMul_rzMatrix_zero_pow {p m : ℕ} (hp : 0 < p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) (u : LaurentBoxIdx r m → R) (s' : ℕ) :
    Matrix.vecMul u ((rzMatrix P p m 0) ^ s') =
      laurentVec m ((laurentLambda p)^[s'] (laurentOfVec u)) := by
  induction s' with
  | zero => simp
  | succ s' ih =>
    have hdeg : laurentDeg ((laurentLambda p)^[s'] (laurentOfVec u)) ≤ m :=
      (laurentDeg_iterate_laurentLambda_le hp (laurentOfVec u) s').trans
        ((Nat.div_le_self _ _).trans (laurentDeg_laurentOfVec_le u))
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, laurentVec_vecMul_rzMatrix hp P hdeg 0,
      pow_zero, one_mul, Function.iterate_succ_apply']

/-- Explicit threshold `m + 1 ≤ s'` for the zero-digit contraction: for `2 ≤ p` and
`s' ≥ m + 1`, `(rzMatrix P p m 0) ^ s' = Matrix.single laurentBoxZero laurentBoxZero (1 : R)`. -/
theorem rzMatrix_zero_pow_eq_single_of_le {p m : ℕ} (hp : 2 ≤ p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) {s' : ℕ} (hs' : m + 1 ≤ s') :
    (rzMatrix P p m 0) ^ s' = Matrix.single laurentBoxZero laurentBoxZero (1 : R) := by
  have hp0 : 0 < p := by omega
  have hlt : m < p ^ s' := by
    have hm_pow : m < 2 ^ (m + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
    exact hm_pow.trans_le ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right hp0 hs'))
  have hvec : ∀ u : LaurentBoxIdx r m → R,
      Matrix.vecMul u ((rzMatrix P p m 0) ^ s') = u laurentBoxZero • Pi.single laurentBoxZero 1 :=
    fun u ↦ by
      rw [vecMul_rzMatrix_zero_pow hp0 P u s']
      have hdeg0 : laurentDeg ((laurentLambda p)^[s'] (laurentOfVec u)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (laurentDeg_iterate_laurentLambda_le hp0 (laurentOfVec u) s').trans ?_
        rw [Nat.div_eq_of_lt ((laurentDeg_laurentOfVec_le u).trans_lt hlt)]
      have hct : ∀ t : ℕ, constantTerm ((laurentLambda p)^[t] (laurentOfVec u)) =
          u laurentBoxZero := fun t ↦ by
        induction t with
        | zero =>
          simp only [Function.iterate_zero_apply, constantTerm_def, ← laurentBoxExp_zero]
          exact coeff_laurentOfVec_boxExp u laurentBoxZero
        | succ k ih => rw [Function.iterate_succ_apply', constantTerm_laurentLambda hp0, ih]
      have hsingle : AddMonoidAlgebra.single (0 : Fin r → ℤ) (u laurentBoxZero) =
          u laurentBoxZero • (1 : AddMonoidAlgebra R (Fin r → ℤ)) := by
        simp [AddMonoidAlgebra.one_def]
      rw [laurentDeg_eq_zero_imp hdeg0, hct s', hsingle, laurentVec_smul,
        laurentVec_one_eq_piSingle]
  ext i j
  have hrow := congrFun (hvec (Pi.single i 1)) j
  rw [Matrix.single_one_vecMul, Matrix.row_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Pi.single_apply] at hrow
  by_cases hi : i = laurentBoxZero <;> by_cases hj : j = laurentBoxZero <;>
    simp_all [eq_comm]

/-- **Zero-digit contraction**: for `2 ≤ p`, there exists `s` (namely `m + 1`) such that for all
`s' ≥ s`, `(rzMatrix P p m 0) ^ s' = Matrix.single laurentBoxZero laurentBoxZero (1 : R)`. -/
theorem rzMatrix_zero_pow_eq_single {p : ℕ} (hp : 2 ≤ p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) (m : ℕ) :
    ∃ s : ℕ, ∀ s' ≥ s,
      (rzMatrix P p m 0) ^ s' = Matrix.single laurentBoxZero laurentBoxZero (1 : R) :=
  ⟨m + 1, fun _ hs' ↦ rzMatrix_zero_pow_eq_single_of_le hp P hs'⟩

/-- Word-product form of the zero-digit contraction: for `2 ≤ p` and `m + 1 ≤ s'`,
`(rzLinearRep P Q p m).wordProd (List.replicate s' 0)` is the constant-term projector
`Matrix.single laurentBoxZero laurentBoxZero 1`. -/
theorem rzLinearRep_wordProd_replicate_zero {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    (P Q : AddMonoidAlgebra R (Fin r → ℤ)) {m s' : ℕ} (hs' : m + 1 ≤ s') :
    (rzLinearRep P Q p m).wordProd (List.replicate s' 0) =
      Matrix.single laurentBoxZero laurentBoxZero (1 : R) := by
  rw [InfiniteWord.LinearRep.wordProd_def, List.map_replicate, List.prod_replicate,
    rzLinearRep_step, Fin.val_zero]
  exact rzMatrix_zero_pow_eq_single_of_le hp P hs'

/-- Column-vector action of `(rzMatrix P p m 0) ^ s'` for `s' ≥ m + 1`:
`((rzMatrix P p m 0) ^ s') *ᵥ u = u laurentBoxZero • rzStateVec P m 0`. -/
theorem rzMatrix_zero_pow_mulVec {p : ℕ} (hp : 2 ≤ p)
    (P : AddMonoidAlgebra R (Fin r → ℤ)) {m s' : ℕ} (hs' : m + 1 ≤ s')
    (u : LaurentBoxIdx r m → R) :
    ((rzMatrix P p m 0) ^ s') *ᵥ u = u laurentBoxZero • rzStateVec P m 0 := by
  rw [rzMatrix_zero_pow_eq_single_of_le hp P hs', Matrix.single_mulVec_eq, one_mul,
    rzStateVec_zero_eq_piSingle]

end ZeroOut

/-! ### 7. Concrete sanity checks -/

section SanityCheck

/-- Box cardinality sanity check: $|[-1, 1]^1| = 3$. -/
example : Fintype.card (LaurentBoxIdx 1 1) = 3 := by rw [card_laurentBoxIdx]; decide

/-- Concrete verification of `rzLinearRep` on the Catalan Laurent polynomials
$P(x) = x^{-1} + 2 + x$, $Q(x) = 1 - x$ modulo $p = 2$ at $n = 0, 1, 2$
($C_0 = 1 \equiv 1$, $C_1 = 1 \equiv 1$, $C_2 = 2 \equiv 0 \pmod 2$). -/
example :
    let eNeg : Fin 1 → ℤ := fun _ ↦ -1
    let ePos : Fin 1 → ℤ := fun _ ↦ 1
    let P : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ) :=
      AddMonoidAlgebra.single eNeg 1 + 2 + AddMonoidAlgebra.single ePos 1
    let Q : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ) := 1 - AddMonoidAlgebra.single ePos 1
    (rzLinearRep P Q 2 1).eval 0 = 1 ∧ (rzLinearRep P Q 2 1).eval 1 = 1 ∧
      (rzLinearRep P Q 2 1).eval 2 = 0 := by
  intro eNeg ePos P Q
  have htwo0 : (2 : AddMonoidAlgebra (ZMod 2) (Fin 1 → ℤ)) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [AddMonoidAlgebra.ofNat_def, h2, AddMonoidAlgebra.single_zero]
  have hP_deg : laurentDeg P ≤ 1 := by
    refine (laurentDeg_add_le _ _).trans (max_le ?_ ?_)
    · refine (laurentDeg_add_le _ _).trans (max_le ?_ ?_)
      · exact (laurentDeg_single_le eNeg 1).trans (Finset.sup_le fun _ _ ↦ by decide)
      · rw [htwo0]; simp
    · exact (laurentDeg_single_le ePos 1).trans (Finset.sup_le fun _ _ ↦ by decide)
  have hP : laurentDeg P - 1 ≤ 1 := Nat.sub_le_of_le_add (hP_deg.trans (by decide))
  have hQ : laurentDeg Q ≤ 1 :=
    (laurentDeg_sub_le _ _).trans
      (max_le (by simp) ((laurentDeg_single_le ePos 1).trans (Finset.sup_le fun _ _ ↦ by decide)))
  have hP_simp : P = AddMonoidAlgebra.single eNeg 1 + AddMonoidAlgebra.single ePos 1 := by
    dsimp only [P]; rw [htwo0, add_zero]
  have hne : ePos ≠ 0 := fun h ↦ by simpa [ePos] using congrFun h 0
  have hneNeg : eNeg ≠ 0 := fun h ↦ by simpa [eNeg] using congrFun h 0
  have hsum_zero : eNeg + ePos = 0 := by ext i; simp [eNeg, ePos]
  have hsum_pos : ePos + ePos ≠ 0 := fun h ↦ by simpa [ePos] using congrFun h 0
  have hsum_neg : eNeg + eNeg ≠ 0 := fun h ↦ by simpa [eNeg] using congrFun h 0
  have hsum_neg2 : eNeg + eNeg + ePos ≠ 0 := fun h ↦ by simpa [eNeg, ePos] using congrFun h 0
  have hsum_pos2 : ePos + ePos + ePos ≠ 0 := fun h ↦ by simpa [ePos] using congrFun h 0
  have heval := fun n ↦ rzLinearRep_eval_zmod (by decide : Nat.Prime 2) hP hQ n
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0, pow_zero, one_mul]; simp [Q, hne]
  · rw [heval 1, pow_one, hP_simp]; dsimp only [Q]
    rw [mul_sub, add_mul, add_mul, mul_one, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, hsum_zero]
    simp [hne, hneNeg, hsum_pos]
  · rw [heval 2, pow_two, hP_simp]; dsimp only [Q]
    rw [add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, hsum_zero,
      show ePos + eNeg = 0 by rw [add_comm]; exact hsum_zero]
    simp only [mul_one]
    have h2 : (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (1 : ZMod 2) +
        AddMonoidAlgebra.single (0 : Fin 1 → ℤ) 1) = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← AddMonoidAlgebra.single_add, h11, AddMonoidAlgebra.single_zero]
    rw [show AddMonoidAlgebra.single (eNeg + eNeg) (1 : ZMod 2) + AddMonoidAlgebra.single 0 1 +
          (AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single (ePos + ePos) 1) =
        AddMonoidAlgebra.single (eNeg + eNeg) 1 +
          (AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 0 1) +
          AddMonoidAlgebra.single (ePos + ePos) 1 by abel, h2, add_zero]
    simp [mul_sub, add_mul, hsum_neg, hsum_pos, hsum_neg2, hsum_pos2]

end SanityCheck

end ConstantTermSeq

end Papers.arxiv_2503_21988
