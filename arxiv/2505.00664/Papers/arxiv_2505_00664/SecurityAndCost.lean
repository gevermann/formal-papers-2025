module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00664.CirculantAction
public import Papers.arxiv_2505_00664.OrderAndLandau
public import Papers.arxiv_2505_00664.SemigroupIrreducibility
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Private Key Uniqueness, Units of `Mat_n(ℕ)` and `Circ_n(ℕ)`, and O–L Attack Analysis

This module formalizes Sections 3.4, 3.5, and 3.6 of `arXiv:2505.00664v4`:
- Private key uniqueness for circulant exponentiation actions when exponent sums lie strictly below
  `ord(M)` (Theorems 31 and 32, Corollary 33), together with unconditional uniqueness when the
  target exponent sums lie strictly below `elemPreperiod M`;
- Characterization of the unit groups `U(Mat_n(ℕ))` and `U(Circ_n(ℕ))` (Theorems 34 and 35),
  including the sharp cardinality `|U(Circ_n(ℕ))| = n` for `1 ≤ n`;
- Analysis of the Otmani–Kalachi / O–L linear-algebra attack: compatibility of the MMR bilinear
  polynomial family and non-compatibility of binomial polynomial maps under the exponentiation
  action over additively idempotent semirings (Section 3.6 and Proposition 36);
- Sharpness witnesses and counterexamples for key uniqueness bounds, non-circulant permutation
  matrices, and Theorem 26 / Definition 20 (over `ZMod 2` and `Bool × Bool`).

## Main declarations

- `Papers.«arxiv-2505.00664».circulant_mulVec_comm`: commutativity `Circ(a) *ᵥ b = Circ(b) *ᵥ a`.
- `Papers.«arxiv-2505.00664».unique_private_key_one`,
  `Papers.«arxiv-2505.00664».unique_private_key_one_of_lt_preperiod`: uniqueness for `n = 1`.
- `Papers.«arxiv-2505.00664».unique_private_key`,
  `Papers.«arxiv-2505.00664».unique_private_key_of_lt_preperiod`: general uniqueness.
- `Papers.«arxiv-2505.00664».unique_private_key_bounded_entries`: uniqueness under entry bounds.
- `Papers.«arxiv-2505.00664».isUnit_matrix_nat_iff`: `U(Mat_n(ℕ))` consists of permutation
  matrices.
- `Papers.«arxiv-2505.00664».isUnit_circulantSubsemiring_nat_iff`,
  `Papers.«arxiv-2505.00664».isUnit_circulant_nat_iff`,
  `Papers.«arxiv-2505.00664».card_units_circulantSubsemiring_nat`: characterization and cardinality
  of `U(Circ_n(ℕ))`.
- `Papers.«arxiv-2505.00664».mmr_linear_family_compat`: compatibility of the MMR linear family.
- `Papers.«arxiv-2505.00664».ol_attack_binom_sq`,
  `Papers.«arxiv-2505.00664».ol_attack_noncompat_witness`: binomial non-compatibility for
  exponentiation over additively idempotent semirings.
- `Papers.«arxiv-2505.00664».private_key_not_unique_without_bound`,
  `Papers.«arxiv-2505.00664».noncyclic_permMatrix_not_circulant`: sharpness witnesses for the
  `< elemOrder M` uniqueness bound and the strict inclusion `U(Circ_n(ℕ)) ⊂ U(Mat_n(ℕ))`.
- `Papers.«arxiv-2505.00664».isIrreducibleSemigroup_of_add_idemp`,
  `Papers.«arxiv-2505.00664».zmod2_addZeroIrreducible`,
  `Papers.«arxiv-2505.00664».invertible_not_genPerm_over_zmod2`,
  `Papers.«arxiv-2505.00664».invertible_not_genPerm_of_disjoint_directSum`: counterexamples to
  Theorem 26 / Definition 20 without additive idempotence (`ZMod 2`) and under disjoint direct
  sums (`Bool × Bool`).
- `Papers.«arxiv-2505.00664».zeroDirectSum_boolProd_witness`: non-vacuity witness showing
  `Bool × Bool` with componentwise `||` admits a nontrivial `IsZeroDirectSum` decomposition.

## Source correspondence

- Theorem 31 (`Circulant_key_exchange_revised.tex`, lines 718–724, `\label{thm:unique1}`):
  `unique_private_key_one` (with preperiod strengthening `unique_private_key_one_of_lt_preperiod`).
- Theorem 32 (`Circulant_key_exchange_revised.tex`, lines 726–732, `\label{thm:unique2}`):
  `circulant_mulVec_comm`, `unique_private_key` (with preperiod strengthening
  `unique_private_key_of_lt_preperiod`).
- Corollary 33 (`Circulant_key_exchange_revised.tex`, lines 734–740, `\label{cor:unique}`):
  `unique_private_key_bounded_entries`.
- Theorem 34 (`Circulant_key_exchange_revised.tex`, lines 748–750): `isUnit_matrix_nat_iff`.
- Theorem 35 (`Circulant_key_exchange_revised.tex`, lines 754–758):
  `isUnit_circulantSubsemiring_nat_iff`, `isUnit_circulant_nat_iff`,
  `card_units_circulantSubsemiring_nat`.
- Section 3.6 MMR compatibility (`Circulant_key_exchange_revised.tex`, lines 775–780):
  `mmr_linear_family_compat`.
- Proposition 36 (`Circulant_key_exchange_revised.tex`, lines 795–805, `\label{prop:OL}`):
  `ol_attack_binom_sq`, `ol_attack_noncompat_witness`.
- Definition 20 & Theorem 26 (`Circulant_key_exchange_revised.tex`, lines 293–295 and 344–346,
  `arXiv:2505.00664v4`): `isIrreducibleSemigroup_of_add_idemp`, `zmod2_addZeroIrreducible`,
  `invertible_not_genPerm_over_zmod2`, `invertible_not_genPerm_of_disjoint_directSum`.

## Formalization notes

- **Sharpness witness (`private_key_not_unique_without_bound`)**: Theorems 31 and 32
  (`Circulant_key_exchange_revised.tex`, lines 718–732, `arXiv:2505.00664v4`) already state the
  upper bounds `x ≤ ord(M) - 1` and `(Xb)_i ≤ ord(M) - 1` on `X`;
  `private_key_not_unique_without_bound` is a sharpness witness showing that this `< elemOrder M`
  bound on `X` cannot be dropped when the target exponent lies in the periodic tail
  `[elemPreperiod M, elemOrder M)` (whereas below `elemPreperiod M`, uniqueness holds
  unconditionally without bounding `X`, as shown in `unique_private_key_one_of_lt_preperiod` and
  `unique_private_key_of_lt_preperiod`).
- **Sharpness witness (`noncyclic_permMatrix_not_circulant`)**: Theorem 35
  (`Circulant_key_exchange_revised.tex`, lines 754–756, `arXiv:2505.00664v4`) already states that
  `U(Circ_n(ℕ))` consists of the "circulant permutation matrices" (which for `1 ≤ n` are precisely
  the `n` cyclic shift matrices `Matrix.circulant (Pi.single k 1)`);
  `noncyclic_permMatrix_not_circulant` is a sharpness witness showing that `U(Circ_n(ℕ))` is
  strictly smaller than `U(Mat_n(ℕ))` for `n ≥ 3`.
- Theorem 26 (`Circulant_key_exchange_revised.tex`, lines 344–346, `arXiv:2505.00664v4`) cites
  Kendziorra–Schmidt–Zumbrägel (2013) while omitting both the additive idempotence hypothesis
  (`∀ x : R, x + x = x`) and the `{0}`-intersection form of direct sums (`IsZeroDirectSum` /
  `IsAddZeroIrreducible` instead of Definition 20's `A ∩ B = ∅` at lines 293–295):
  `invertible_not_genPerm_over_zmod2` (with `zmod2_addZeroIrreducible`) exhibits an invertible
  `2 × 2` matrix over the finite field `ZMod 2` (which satisfies both `IsIrreducibleSemigroup` and
  `IsAddZeroIrreducible`) that is not a generalized permutation matrix;
  `isIrreducibleSemigroup_of_add_idemp` proves every additively idempotent additive monoid with `0`
  is vacuously `IsIrreducibleSemigroup` under Definition 20 (`0 = a + b` forces `a = 0 = b`); and
  `invertible_not_genPerm_of_disjoint_directSum` exhibits an invertible `2 × 2` matrix over
  `Bool × Bool` that is not a generalized permutation matrix.
-/

public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators Matrix

section KeyUniqueness

private lemma list_prod_pow_eq_pow_sum {S : Type*} [Monoid S] {α : Type*}
    (M : S) (l : List α) (f : α → ℕ) :
    (l.map fun j ↦ M ^ f j).prod = M ^ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

private lemma list_finRange_sum_eq_finset_sum {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  rw [← List.sum_toFinset f (List.nodup_finRange n)]
  simp

/-- Commutativity of circulant matrix-vector multiplication over a commutative semiring:
`Circ(a) *ᵥ b = Circ(b) *ᵥ a`. -/
lemma circulant_mulVec_comm {R : Type*} [CommSemiring R] {n : ℕ} (a b : Fin n → R) :
    Matrix.circulant a *ᵥ b = Matrix.circulant b *ᵥ a := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext i
    exact Fin.elim0 i
  · have : NeZero n := ⟨hn⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

private lemma circulantExpAction_circulant_pow {S : Type*} [Monoid S] {n : ℕ}
    (M : S) (a b : Fin n → ℕ) (i : Fin n) :
    circulantExpAction (Matrix.circulant a) (fun j ↦ M ^ b j) i =
      M ^ ((Matrix.circulant a *ᵥ b) i) := by
  simp only [circulantExpAction_apply, Matrix.circulant_apply, ← pow_mul]
  rw [list_prod_pow_eq_pow_sum, list_finRange_sum_eq_finset_sum]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Nat.mul_comm _ _

private lemma eq_of_circulant_mulVec_eq {n : ℕ} {b a x : Fin n → ℕ}
    (hdet : ((Matrix.circulant b).map Int.ofNat).det ≠ 0)
    (hvec : Matrix.circulant x *ᵥ b = Matrix.circulant a *ᵥ b) :
    x = a := by
  have hcomm : Matrix.circulant b *ᵥ x = Matrix.circulant b *ᵥ a := by
    rw [circulant_mulVec_comm b x, circulant_mulVec_comm b a, hvec]
  let Bq : Matrix (Fin n) (Fin n) ℚ := (Matrix.circulant b).map (fun z : ℕ ↦ (z : ℚ))
  have hdet_q : Bq.det ≠ 0 := by
    have hmap : Bq.det = (((Matrix.circulant b).map Int.ofNat).det : ℚ) := by
      have hmat : Bq = (Int.castRingHom ℚ).mapMatrix ((Matrix.circulant b).map Int.ofNat) := by
        ext i j
        simp [Bq]
      rw [hmat, ← RingHom.map_det]
      rfl
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdet
  have hmulVec :
      Bq *ᵥ (fun j : Fin n ↦ (x j : ℚ)) = Bq *ᵥ (fun j : Fin n ↦ (a j : ℚ)) := by
    ext i
    have hi := congrFun hcomm i
    simp only [Bq, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi
  have hunit : IsUnit Bq := (Matrix.isUnit_iff_isUnit_det Bq).mpr (Ne.isUnit hdet_q)
  have hvec_q : (fun j : Fin n ↦ (x j : ℚ)) = (fun j : Fin n ↦ (a j : ℚ)) :=
    Matrix.mulVec_injective_of_isUnit hunit hmulVec
  ext j
  exact Nat.cast_injective (congrFun hvec_q j)

/-- Private key uniqueness for `n = 1`: if `a, x < elemOrder M₁` and
`circulant ![x]` and `circulant ![a]` have the same exponentiation action on `![M₁]`, then
`circulant ![x] = circulant ![a]`. -/
theorem unique_private_key_one {R : Type*} [Semiring R] {m : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) R) {a x : ℕ}
    (ha : a < elemOrder M₁) (hx : x < elemOrder M₁)
    (heq : circulantExpAction (Matrix.circulant ![x]) (fun _ : Fin 1 ↦ M₁) =
           circulantExpAction (Matrix.circulant ![a]) (fun _ : Fin 1 ↦ M₁)) :
    Matrix.circulant ![x] = Matrix.circulant ![a] := by
  have h0 := congrFun heq 0
  simp only [circulantExpAction_apply, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Matrix.circulant_apply, sub_self, Matrix.cons_val_zero] at h0
  have hxa : x = a := pow_injOn_Iio_elemOrder M₁ hx ha h0
  subst hxa
  rfl

/-- Unconditional private key uniqueness for `n = 1` below the preperiod: if
`a < elemPreperiod M₁`, then no upper bound on `x` is needed to deduce
`circulant ![x] = circulant ![a]` from equality of the exponentiation actions on `![M₁]`. -/
theorem unique_private_key_one_of_lt_preperiod {R : Type*} [Semiring R] {m : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) R) {a x : ℕ}
    (ha : a < elemPreperiod M₁)
    (heq : circulantExpAction (Matrix.circulant ![x]) (fun _ : Fin 1 ↦ M₁) =
           circulantExpAction (Matrix.circulant ![a]) (fun _ : Fin 1 ↦ M₁)) :
    Matrix.circulant ![x] = Matrix.circulant ![a] := by
  have h0 := congrFun heq 0
  simp only [circulantExpAction_apply, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Matrix.circulant_apply, sub_self, Matrix.cons_val_zero] at h0
  have hxa : x = a := pow_eq_imp_eq_of_lt_elemPreperiod M₁ ha h0
  subst hxa
  rfl

/-- Private key uniqueness for a tuple of powers `j ↦ M ^ b j`: if `Circ(b)` has nonzero integer
determinant and both `Circ(a) *ᵥ b` and `Circ(x) *ᵥ b` have all coordinates strictly below
`elemOrder M`, then equal exponentiation actions force `Circ(x) = Circ(a)`. -/
theorem unique_private_key {R : Type*} [Semiring R] {n m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (b a x : Fin n → ℕ)
    (hdet : ((Matrix.circulant b).map Int.ofNat).det ≠ 0)
    (ha : ∀ i : Fin n, (Matrix.circulant a *ᵥ b) i < elemOrder M)
    (hx : ∀ i : Fin n, (Matrix.circulant x *ᵥ b) i < elemOrder M)
    (heq : circulantExpAction (Matrix.circulant x) (fun j ↦ M ^ b j) =
           circulantExpAction (Matrix.circulant a) (fun j ↦ M ^ b j)) :
    Matrix.circulant x = Matrix.circulant a := by
  have hvec : Matrix.circulant x *ᵥ b = Matrix.circulant a *ᵥ b := by
    ext i
    have hi := congrFun heq i
    rw [circulantExpAction_circulant_pow, circulantExpAction_circulant_pow] at hi
    exact pow_injOn_Iio_elemOrder M (hx i) (ha i) hi
  have hxa : x = a := eq_of_circulant_mulVec_eq hdet hvec
  subst hxa
  rfl

/-- Unconditional private key uniqueness below the preperiod: if `Circ(b)` has nonzero integer
determinant and every coordinate of `Circ(a) *ᵥ b` is strictly below `elemPreperiod M`, then
equal exponentiation actions force `Circ(x) = Circ(a)` with no upper bound on `x`. -/
theorem unique_private_key_of_lt_preperiod {R : Type*} [Semiring R] {n m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (b a x : Fin n → ℕ)
    (hdet : ((Matrix.circulant b).map Int.ofNat).det ≠ 0)
    (ha : ∀ i : Fin n, (Matrix.circulant a *ᵥ b) i < elemPreperiod M)
    (heq : circulantExpAction (Matrix.circulant x) (fun j ↦ M ^ b j) =
           circulantExpAction (Matrix.circulant a) (fun j ↦ M ^ b j)) :
    Matrix.circulant x = Matrix.circulant a := by
  have hvec : Matrix.circulant x *ᵥ b = Matrix.circulant a *ᵥ b := by
    ext i
    have hi := congrFun heq i
    rw [circulantExpAction_circulant_pow, circulantExpAction_circulant_pow] at hi
    exact pow_eq_imp_eq_of_lt_elemPreperiod M (ha i) hi
  have hxa : x = a := eq_of_circulant_mulVec_eq hdet hvec
  subst hxa
  rfl

/-- Private key uniqueness under entry bounds: if `b` has entries in `[1, k]` with
`det Circ(b) ≠ 0`, `a` and `x` have entries at most `t`, and `n * t * k < elemOrder M`, then
equal exponentiation actions on `j ↦ M ^ b j` force `Circ(x) = Circ(a)`. -/
theorem unique_private_key_bounded_entries {R : Type*} [Semiring R] {n m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (b a x : Fin n → ℕ) {k t : ℕ}
    (hb : ∀ j : Fin n, 1 ≤ b j ∧ b j ≤ k)
    (hdet : ((Matrix.circulant b).map Int.ofNat).det ≠ 0)
    (ha : ∀ j : Fin n, a j ≤ t)
    (hx : ∀ j : Fin n, x j ≤ t)
    (hbound : n * t * k < elemOrder M)
    (heq : circulantExpAction (Matrix.circulant x) (fun j ↦ M ^ b j) =
           circulantExpAction (Matrix.circulant a) (fun j ↦ M ^ b j)) :
    Matrix.circulant x = Matrix.circulant a := by
  have hle : ∀ (y : Fin n → ℕ), (∀ j, y j ≤ t) →
      ∀ i : Fin n, (Matrix.circulant y *ᵥ b) i < elemOrder M := by
    intro y hy i
    refine lt_of_le_of_lt ?_ hbound
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply]
    calc
      ∑ j : Fin n, y (i - j) * b j
          ≤ ∑ _j : Fin n, t * k :=
            Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (hy (i - j)) (hb j).2
      _ = n * (t * k) := by simp
      _ = n * t * k := by ring
  exact unique_private_key M b a x hdet (hle a ha) (hle x hx) heq

end KeyUniqueness

section UnitsOverNat

private lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  rcases a with _ | _ | a
  · simp at h
  · exact ⟨rfl, by simpa using h⟩
  · rcases b with _ | _ | b <;> simp at h

/-- The invertible matrices in `Matrix (Fin n) (Fin n) ℕ` are precisely the permutation matrices
`σ.permMatrix ℕ`. -/
theorem isUnit_matrix_nat_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsUnit A ↔ ∃ σ : Equiv.Perm (Fin n), A = σ.permMatrix ℕ := by
  classical
  constructor
  · rintro ⟨⟨A', B, hAB, hBA⟩, rfl⟩
    have hex_col : ∀ i : Fin n, ∃ j : Fin n, A' i j = 1 ∧ B j i = 1 := by
      intro i
      have h1 : (∑ k : Fin n, A' i k * B k i) = 1 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAB i) i
      obtain ⟨j, _, _⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k, A' i k * B k i ≠ 0)
      have hle : A' i j * B j i ≤ ∑ k : Fin n, A' i k * B k i :=
        Finset.single_le_sum (f := fun k ↦ A' i k * B k i) (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      rw [h1] at hle
      exact ⟨j, nat_mul_eq_one (by omega)⟩
    let f : Fin n → Fin n := fun i ↦ Classical.choose (hex_col i)
    have hf_spec : ∀ i : Fin n, A' i (f i) = 1 ∧ B (f i) i = 1 :=
      fun i ↦ Classical.choose_spec (hex_col i)
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfeq
      by_contra hne
      have h0 : (∑ k : Fin n, A' i₁ k * B k i₂) = 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hne] using congrFun (congrFun hAB i₁) i₂
      have hle : A' i₁ (f i₁) * B (f i₁) i₂ ≤ ∑ k : Fin n, A' i₁ k * B k i₂ :=
        Finset.single_le_sum (f := fun k ↦ A' i₁ k * B k i₂) (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_univ (f i₁))
      rw [h0, (hf_spec i₁).1, hfeq, (hf_spec i₂).2] at hle
      omega
    have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
    have hσ_apply : ∀ i : Fin n, σ i = f i := fun _ ↦ rfl
    refine ⟨σ, ?_⟩
    ext i j
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hσi : σ i = j
    · subst j
      simp only [↓reduceIte, hσ_apply]
      exact (hf_spec i).1
    · simp only [hσi, ↓reduceIte]
      by_contra hne0
      have hpos : 1 ≤ A' i j := Nat.one_le_iff_ne_zero.mpr hne0
      have hBj : ∑ k : Fin n, B j k * A' k j = 1 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBA j) j
      obtain ⟨r, _, hne_r⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k, B j k * A' k j ≠ 0)
      have hle_r : B j r * A' r j ≤ ∑ k : Fin n, B j k * A' k j :=
        Finset.single_le_sum (f := fun k ↦ B j k * A' k j) (fun k _ ↦ Nat.zero_le _)
          (Finset.mem_univ r)
      rw [hBj] at hle_r
      have hprod_r : B j r * A' r j = 1 := by omega
      have hBr1 : B j r = 1 := (nat_mul_eq_one hprod_r).1
      by_cases hir : i = r
      · subst r
        have hdiag : ∑ k : Fin n, A' i k * B k i = 1 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAB i) i
        have hsum_ge :
            A' i (σ i) * B (σ i) i + A' i j * B j i ≤ ∑ k : Fin n, A' i k * B k i :=
          Finset.add_le_sum (f := fun k ↦ A' i k * B k i) (fun k _ ↦ Nat.zero_le _)
            (Finset.mem_univ _) (Finset.mem_univ _) hσi
        rw [hdiag, hσ_apply, (hf_spec i).1, (hf_spec i).2, hBr1] at hsum_ge
        omega
      · have hoff : ∑ k : Fin n, A' i k * B k r = 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply, hir] using congrFun (congrFun hAB i) r
        have hle_off : A' i j * B j r ≤ ∑ k : Fin n, A' i k * B k r :=
          Finset.single_le_sum (f := fun k ↦ A' i k * B k r) (fun k _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
        rw [hoff, hBr1] at hle_off
        omega
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨σ.permMatrix ℕ, σ⁻¹.permMatrix ℕ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    · rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The invertible elements of the subsemiring `Circ_n(ℕ)` are precisely the circulant permutation
matrices (for all `n : ℕ`). -/
theorem isUnit_circulantSubsemiring_nat_iff {n : ℕ} (A : circulantSubsemiring ℕ n) :
    IsUnit A ↔ ∃ σ : Equiv.Perm (Fin n), (A : Matrix (Fin n) (Fin n) ℕ) = σ.permMatrix ℕ := by
  classical
  constructor
  · intro hunit
    exact (isUnit_matrix_nat_iff _).mp (hunit.map (circulantSubsemiring ℕ n).subtype)
  · rintro ⟨σ, hσ⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have hA1 : A = 1 := by
        apply Subtype.ext
        ext i
        exact Fin.elim0 i
      rw [hA1]
      exact isUnit_one
    · have : NeZero n := ⟨hn⟩
      rcases A.2 with ⟨c, hc⟩
      have hinv_circ : σ⁻¹.permMatrix ℕ = Matrix.circulant (fun k ↦ c (-k)) := by
        ext i j
        have hji : (σ.permMatrix ℕ) j i = c (j - i) := by
          have := congrFun (congrFun (hσ.symm.trans hc) j) i
          simpa [Matrix.circulant_apply] using this
        have htr : (σ⁻¹.permMatrix ℕ) i j = (σ.permMatrix ℕ) j i := by
          simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
            Option.mem_def, Option.some.injEq]
          by_cases h : σ.symm i = j
          · have h' : σ j = i := ((Equiv.symm_apply_eq σ).mp h).symm
            simp [h, h']
          · have h' : σ j ≠ i := fun h1 ↦ h ((Equiv.symm_apply_eq σ).mpr h1.symm)
            simp [h, h']
        rw [htr, hji, Matrix.circulant_apply, neg_sub]
      let B : circulantSubsemiring ℕ n := ⟨σ⁻¹.permMatrix ℕ, ⟨fun k ↦ c (-k), hinv_circ⟩⟩
      refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
      · apply Subtype.ext
        change (A : Matrix (Fin n) (Fin n) ℕ) * σ⁻¹.permMatrix ℕ = 1
        rw [hσ, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      · apply Subtype.ext
        change σ⁻¹.permMatrix ℕ * (A : Matrix (Fin n) (Fin n) ℕ) = 1
        rw [hσ, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma circulant_single_eq_permMatrix {n : ℕ} [NeZero n] (k : Fin n) :
    Matrix.circulant (Pi.single k (1 : ℕ)) = (Equiv.addRight (-k)).permMatrix ℕ := by
  classical
  ext i j
  simp only [Matrix.circulant_apply, Pi.single_apply, Equiv.Perm.permMatrix,
    Equiv.toPEquiv_apply, PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq,
    Equiv.coe_addRight]
  have hiff : i + -k = j ↔ k = i - j := by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  by_cases h1 : i + -k = j
  · have h2 : k = i - j := hiff.mp h1
    simp [h2]
  · have h2 : k ≠ i - j := fun h ↦ h1 (hiff.mpr h)
    simp [h1, Ne.symm h2]

/-- Sharp characterization of `U(Circ_n(ℕ))`: for `1 ≤ n`, the invertible circulant matrices over
`ℕ` are precisely the `n` cyclic shift permutation matrices `Matrix.circulant (Pi.single k 1)`. -/
theorem isUnit_circulant_nat_iff {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℕ) :
    (IsUnit A ∧ IsCirculant n A) ↔ ∃ k : Fin n, A = Matrix.circulant (Pi.single k 1) := by
  classical
  have hnz : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨hunit, c, rfl⟩
    obtain ⟨σ, hσ⟩ := (isUnit_matrix_nat_iff _).mp hunit
    let k : Fin n := σ⁻¹ 0
    refine ⟨k, ?_⟩
    ext i j
    have h0 : Matrix.circulant c (i - j) 0 = (σ.permMatrix ℕ) (i - j) 0 :=
      congrFun (congrFun hσ (i - j)) 0
    simp only [Matrix.circulant_apply, sub_zero] at h0
    rw [Matrix.circulant_apply, h0]
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Option.mem_def, Option.some.injEq]
    by_cases hk : k = i - j
    · have hσ0 : σ (i - j) = 0 := ((Equiv.symm_apply_eq σ).mp hk).symm
      simp [hk, hσ0]
    · have hσ0 : σ (i - j) ≠ 0 := fun h ↦ hk ((Equiv.symm_apply_eq σ).mpr h.symm)
      simp [hk, hσ0]
  · rintro ⟨k, rfl⟩
    exact ⟨(isUnit_matrix_nat_iff _).mpr ⟨Equiv.addRight (-k), circulant_single_eq_permMatrix k⟩,
      Pi.single k 1, rfl⟩

/-- For `1 ≤ n`, the unit group `(circulantSubsemiring ℕ n)ˣ` has cardinality `n`. -/
theorem card_units_circulantSubsemiring_nat {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (circulantSubsemiring ℕ n)ˣ = n := by
  classical
  have hnz : NeZero n := ⟨by omega⟩
  let u : Fin n → (circulantSubsemiring ℕ n)ˣ := fun k ↦
    { val := ⟨Matrix.circulant (Pi.single k 1), ⟨Pi.single k 1, rfl⟩⟩
      inv := ⟨Matrix.circulant (Pi.single (-k) 1), ⟨Pi.single (-k) 1, rfl⟩⟩
      val_inv := by
        apply Subtype.ext
        change Matrix.circulant (Pi.single k 1) * Matrix.circulant (Pi.single (-k) 1) = 1
        rw [circulant_single_eq_permMatrix k, circulant_single_eq_permMatrix (-k),
          ← Matrix.permMatrix_mul]
        have hmul : Equiv.addRight (-(-k)) * Equiv.addRight (-k) = 1 := by
          ext i
          simp
        rw [hmul, Matrix.permMatrix_one]
      inv_val := by
        apply Subtype.ext
        change Matrix.circulant (Pi.single (-k) 1) * Matrix.circulant (Pi.single k 1) = 1
        rw [circulant_single_eq_permMatrix (-k), circulant_single_eq_permMatrix k,
          ← Matrix.permMatrix_mul]
        have hmul : Equiv.addRight (-k) * Equiv.addRight (-(-k)) = 1 := by
          ext i
          simp
        rw [hmul, Matrix.permMatrix_one] }
  have hinj : Function.Injective u := by
    intro k₁ k₂ heq
    have hmat :
        Matrix.circulant (Pi.single k₁ (1 : ℕ)) = Matrix.circulant (Pi.single k₂ (1 : ℕ)) :=
      congrArg (fun U : (circulantSubsemiring ℕ n)ˣ ↦ (U.1 : Matrix (Fin n) (Fin n) ℕ)) heq
    have h0 := congrFun (congrFun hmat k₁) 0
    simp only [Matrix.circulant_apply, sub_zero, Pi.single_eq_same] at h0
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h0
    exact one_ne_zero h0
  have hsurj : Function.Surjective u := by
    intro U
    have hU_mat : IsUnit (U.1 : Matrix (Fin n) (Fin n) ℕ) ∧
        IsCirculant n (U.1 : Matrix (Fin n) (Fin n) ℕ) :=
      ⟨U.isUnit.map (circulantSubsemiring ℕ n).subtype, U.1.2⟩
    obtain ⟨k, hk⟩ := (isUnit_circulant_nat_iff hn _).mp hU_mat
    refine ⟨k, Units.ext (Subtype.ext ?_)⟩
    exact hk.symm
  rw [← Nat.card_congr (Equiv.ofBijective u ⟨hinj, hsurj⟩), Nat.card_fin]

end UnitsOverNat

section OLAttack

/-- Compatibility of the bilinear MMR polynomial family with left and right multiplication by
elements of `C_R[M₁]` and `C_R[M₂]`. -/
theorem mmr_linear_family_compat {R : Type*} [Semiring R] {m h : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin m) R)
    (c : Fin (h + 1) → Fin (h + 1) → Subsemiring.center R)
    {P Q : Matrix (Fin m) (Fin m) R}
    (hP : P ∈ centerPolySubsemiring R M₁) (hQ : Q ∈ centerPolySubsemiring R M₂)
    (Y : Matrix (Fin m) (Fin m) R) :
    (∑ i : Fin (h + 1), ∑ j : Fin (h + 1),
        Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1 * (P * Y * Q) * M₂ ^ j.1) =
      P * (∑ i : Fin (h + 1), ∑ j : Fin (h + 1),
        Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1 * Y * M₂ ^ j.1) * Q := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hP_comm :
      (Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1) * P =
        P * (Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1) :=
    centerPoly_commute M₁
      ((centerPolySubsemiring R M₁).mul_mem
        (scalar_center_mem_centerPolySubsemiring R M₁ (c i j))
        (pow_mem_centerPolySubsemiring R M₁ i.1))
      hP
  have hQ_comm : Q * M₂ ^ j.1 = M₂ ^ j.1 * Q :=
    centerPoly_commute M₂ hQ (pow_mem_centerPolySubsemiring R M₂ j.1)
  calc
    Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1 * (P * Y * Q) * M₂ ^ j.1
        = ((Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1) * P) * Y * (Q * M₂ ^ j.1) := by
          simp only [mul_assoc]
    _ = (P * (Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1)) * Y * (M₂ ^ j.1 * Q) := by
          rw [hP_comm, hQ_comm]
    _ = P * (Matrix.scalar (Fin m) (c i j).1 * M₁ ^ i.1 * Y * M₂ ^ j.1) * Q := by
          simp only [mul_assoc]

/-- Action of squaring `φ 2` on a binomial polynomial map `P(u) = u ^ s + u ^ t` over an
additively idempotent semiring, yielding the exact compatibility obstruction. -/
theorem ol_attack_binom_sq {R : Type*} [Semiring R] (hidemp : ∀ x : R, x + x = x) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (w : centerPolySubsemiring R M) {s t : ℕ} :
    let P : Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) R := fun u ↦ u ^ s + u ^ t
    let φ : ℕ → Matrix (Fin m) (Fin m) R → Matrix (Fin m) (Fin m) R :=
      fun b u ↦ circulantExpAction (Matrix.circulant ![b]) ![u] 0
    φ 2 (P w.1) = w.1 ^ (2 * s) + w.1 ^ (s + t) + w.1 ^ (2 * t) ∧
    P (φ 2 w.1) = w.1 ^ (2 * s) + w.1 ^ (2 * t) ∧
    (P (φ 2 w.1) = φ 2 (P w.1) ↔
      w.1 ^ (2 * s) + w.1 ^ (s + t) + w.1 ^ (2 * t) = w.1 ^ (2 * s) + w.1 ^ (2 * t)) := by
  intro P φ
  have hφ : ∀ (b : ℕ) (u : Matrix (Fin m) (Fin m) R), φ b u = u ^ b := by
    intro b u
    simp only [φ, circulantExpAction_apply, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.circulant_apply, sub_self, Matrix.cons_val_zero]
  have hmat_idemp : ∀ A : Matrix (Fin m) (Fin m) R, A + A = A := by
    intro A
    ext i j
    exact hidemp (A i j)
  have h1 : φ 2 (P w.1) = w.1 ^ (2 * s) + w.1 ^ (s + t) + w.1 ^ (2 * t) := by
    rw [hφ]
    dsimp only [P]
    rw [sq, add_mul, mul_add, mul_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    have h2s : s + s = 2 * s := by omega
    have hts : t + s = s + t := by omega
    have h2t : t + t = 2 * t := by omega
    rw [h2s, hts, h2t, ← add_assoc, add_assoc (w.1 ^ (2 * s)), hmat_idemp]
  have h2 : P (φ 2 w.1) = w.1 ^ (2 * s) + w.1 ^ (2 * t) := by
    rw [hφ]
    dsimp only [P]
    rw [← pow_mul, ← pow_mul]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, eq_comm]

/-- Non-compatibility witness over any nontrivial additively idempotent semiring `R`: for the
`3 × 3` cyclic shift matrix `M`, `w = M`, and `P(u) = 1 + u`, we have `P (φ 2 M) ≠ φ 2 (P M)`. -/
theorem ol_attack_noncompat_witness (R : Type*) [Semiring R] [Nontrivial R]
    (hidemp : ∀ x : R, x + x = x) :
    ∃ (M : Matrix (Fin 3) (Fin 3) R) (w : centerPolySubsemiring R M) (s t : ℕ),
      s < t ∧
      let P : Matrix (Fin 3) (Fin 3) R → Matrix (Fin 3) (Fin 3) R := fun u ↦ u ^ s + u ^ t
      let φ : ℕ → Matrix (Fin 3) (Fin 3) R → Matrix (Fin 3) (Fin 3) R :=
        fun b u ↦ circulantExpAction (Matrix.circulant ![b]) ![u] 0
      P (φ 2 w.1) ≠ φ 2 (P w.1) := by
  let M : Matrix (Fin 3) (Fin 3) R :=
    Matrix.of fun i j : Fin 3 ↦ if (i.1 + 1) % 3 = j.1 then (1 : R) else 0
  let w : centerPolySubsemiring R M := ⟨M, self_mem_centerPolySubsemiring R M⟩
  refine ⟨M, w, 0, 1, by omega, ?_⟩
  intro P φ heq
  have hmat : M ^ (2 * 0) + M ^ (0 + 1) + M ^ (2 * 1) = M ^ (2 * 0) + M ^ (2 * 1) :=
    (ol_attack_binom_sq hidemp M w).2.2.mp heq
  have h01 := congrFun (congrFun hmat 0) 1
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, pow_zero, pow_one, sq,
    Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three] at h01
  have hM00 : M 0 0 = 0 := by simp [M]
  have hM01 : M 0 1 = 1 := by simp [M]
  have hM02 : M 0 2 = 0 := by simp [M]
  have hM11 : M 1 1 = 0 := by simp [M]
  have hM21 : M 2 1 = 0 := by simp [M]
  have hne01 : ((0 : Fin 3) = (1 : Fin 3)) ↔ False := by decide
  simp only [hne01, ↓reduceIte, hM00, hM01, hM02, hM11, hM21, zero_mul, mul_zero,
    zero_add, add_zero] at h01
  exact one_ne_zero h01

end OLAttack

section SharpnessAndCounterexamples

/-- Sharpness witness for private key uniqueness: for `n = 1` and the `2 × 2` swap matrix
`M₁ = Matrix.of ![![0, 1], ![1, 0]]` (`elemOrder M₁ = 2`, `elemPreperiod M₁ = 0`),
`X = circulant ![3]` satisfies `X • ![M₁] = A • ![M₁]` for `A = circulant ![1]` even though
`X ≠ A`, showing that the `< elemOrder M` upper bound on `X` cannot be dropped in the periodic
tail. -/
theorem private_key_not_unique_without_bound :
    let M₁ : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 1) (Fin 1) ℕ := Matrix.circulant ![1]
    let X : Matrix (Fin 1) (Fin 1) ℕ := Matrix.circulant ![3]
    circulantExpAction X (fun _ : Fin 1 ↦ M₁) =
      circulantExpAction A (fun _ : Fin 1 ↦ M₁) ∧ X ≠ A := by
  intro M₁ A X
  refine ⟨?_, ?_⟩
  · funext k
    fin_cases k
    simp only [circulantExpAction_apply, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.circulant_apply, X, A]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [M₁, pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      decide
  · intro h
    have h00 : X 0 0 = A 0 0 := congrFun (congrFun h 0) 0
    simp only [X, A, Matrix.circulant_apply, sub_self, Matrix.cons_val_zero] at h00
    exact absurd h00 (by decide)

/-- For `n = 3`, the transposition matrix `(swap 0 1).permMatrix ℕ` is a unit in
`Matrix (Fin 3) (Fin 3) ℕ` that is not circulant, showing that `U(Circ_n(ℕ))` is strictly smaller
than `U(Mat_n(ℕ))`. -/
theorem noncyclic_permMatrix_not_circulant :
    let P : Matrix (Fin 3) (Fin 3) ℕ := (Equiv.swap (0 : Fin 3) 1).permMatrix ℕ
    IsUnit P ∧ ¬ IsCirculant 3 P := by
  refine ⟨(isUnit_matrix_nat_iff _).mpr ⟨Equiv.swap (0 : Fin 3) 1, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h01 : ((Equiv.swap (0 : Fin 3) 1).permMatrix ℕ) 0 1 = Matrix.circulant c 0 1 :=
    congrFun (congrFun hc 0) 1
  have h12 : ((Equiv.swap (0 : Fin 3) 1).permMatrix ℕ) 1 2 = Matrix.circulant c 1 2 :=
    congrFun (congrFun hc 1) 2
  have h01' : (1 : ℕ) = c (-1) := by
    simpa [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Matrix.circulant_apply] using h01
  have h12' : (0 : ℕ) = c 2 := by
    simpa [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
      Matrix.circulant_apply] using h12
  have hneg1 : (-1 : Fin 3) = 2 := by decide
  rw [hneg1, ← h12'] at h01'
  exact absurd h01' (by decide)

/-- Every additively idempotent additive monoid with `0` is vacuously `IsIrreducibleSemigroup`
under disjoint direct sums (`A ∩ B = ∅`), since `a + b = 0` forces `a = 0` and `b = 0`. -/
theorem isIrreducibleSemigroup_of_add_idemp {R : Type*} [AddMonoid R]
    (hidemp : ∀ x : R, x + x = x) : IsIrreducibleSemigroup R := by
  rintro ⟨A, B, _, _, hdir, hsum⟩
  have h0 : (0 : R) ∈ semigroupSum A B := by
    rw [hsum]
    exact Set.mem_univ 0
  rcases h0 with ⟨a, ha, b, hb, hab⟩
  have ha0 : a = 0 := by
    calc
      a = a + 0 := (add_zero a).symm
      _ = a + (a + b) := by rw [hab]
      _ = (a + a) + b := (add_assoc a a b).symm
      _ = a + b := by rw [hidemp a]
      _ = 0 := hab
  have hb0 : b = 0 := by
    rw [ha0, zero_add] at hab
    exact hab
  exact Set.disjoint_left.mp hdir.1 (ha0 ▸ ha) (hb0 ▸ hb)

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have h0 : x.val ≠ 0 := fun hv ↦ hx ((ZMod.val_eq_zero x).mp hv)
  have h1 : x.val = 1 := by omega
  calc
    x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
    _ = ((1 : ℕ) : ZMod 2) := by rw [h1]
    _ = 1 := Nat.cast_one

/-- `ZMod 2` is additively zero-irreducible (`IsAddZeroIrreducible (ZMod 2)`). -/
theorem zmod2_addZeroIrreducible : IsAddZeroIrreducible (ZMod 2) := by
  rintro ⟨A, B, hA, hB, hdisj, _⟩
  obtain ⟨a, haA, ha0⟩ : ∃ a ∈ A, a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA
    ext x
    simp only [AddSubmonoid.mem_bot]
    exact ⟨hall x, fun hx ↦ hx ▸ A.zero_mem⟩
  obtain ⟨b, hbB, hb0⟩ : ∃ b ∈ B, b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB
    ext x
    simp only [AddSubmonoid.mem_bot]
    exact ⟨hall x, fun hx ↦ hx ▸ B.zero_mem⟩
  have h1A : (1 : ZMod 2) ∈ A := zmod2_eq_one_of_ne_zero ha0 ▸ haA
  have h1B : (1 : ZMod 2) ∈ B := zmod2_eq_one_of_ne_zero hb0 ▸ hbB
  exact absurd (hdisj 1 h1A h1B) (by decide)

/-- Counterexample showing that additive idempotence cannot be omitted from the characterization
of invertible matrices over finite additively irreducible semirings: `ZMod 2` is both
`IsIrreducibleSemigroup` and `IsAddZeroIrreducible`, yet `Matrix.of ![![1, 1], ![1, 0]]` over
`ZMod 2` is invertible and not a generalized permutation matrix. -/
theorem invertible_not_genPerm_over_zmod2 :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1], ![1, 0]]
    IsIrreducibleSemigroup (ZMod 2) ∧ IsAddZeroIrreducible (ZMod 2) ∧
      IsUnit A ∧ ¬ IsGenPermMatrix A := by
  intro A
  refine ⟨?_, zmod2_addZeroIrreducible, ?_, ?_⟩
  · rintro ⟨S₁, S₂, hS₁, hS₂, hdir, hsum⟩
    have hbounds := card_direct_summand_bounds hS₁ hS₂ hdir hsum
    rw [Nat.card_zmod] at hbounds
    omega
  · let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![1, 1]]
    have hAB : A * B = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        (simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; decide)
    have hBA : B * A = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        (simp only [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; decide)
    exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  · rintro ⟨hrow, _⟩
    obtain ⟨_, _, hj_uniq⟩ := hrow 0
    have h0 := hj_uniq 0 (by simp [A])
    have h1 := hj_uniq 1 (by simp [A])
    exact absurd (h0.trans h1.symm) (by decide)

/-- Counterexample showing that disjoint-subsemigroup irreducibility (`IsIrreducibleSemigroup`)
cannot replace zero-irreducibility (`IsAddZeroIrreducible`) even with additive idempotence: over
`Bool × Bool` with componentwise `||` and `&&`, `x + x = x` and
`IsIrreducibleSemigroup (Bool × Bool)` hold, yet
`Matrix.of ![![(true, false), (false, true)], ![(false, true), (true, false)]]` satisfies
`A * A = 1` (hence `IsUnit A`) without being a generalized permutation matrix. -/
theorem invertible_not_genPerm_of_disjoint_directSum :
    ∃ (R : Type) (_ : Semiring R),
      (∀ x : R, x + x = x) ∧ IsIrreducibleSemigroup R ∧
      ∃ A : Matrix (Fin 2) (Fin 2) R, IsUnit A ∧ ¬ IsGenPermMatrix A := by
  let inst : Semiring (Bool × Bool) :=
    { zero := (false, false)
      one := (true, true)
      add := fun a b ↦ (a.1 || b.1, a.2 || b.2)
      mul := fun a b ↦ (a.1 && b.1, a.2 && b.2)
      nsmul := fun n x ↦ if n = 0 then (false, false) else x
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := by
        intro n ⟨a, b⟩
        cases n <;> cases a <;> cases b <;> rfl
      npow := fun n x ↦ if n = 0 then (true, true) else x
      npow_zero := fun _ ↦ rfl
      npow_succ := by
        intro n ⟨a, b⟩
        cases n <;> cases a <;> cases b <;> rfl
      natCast := fun n ↦ if n = 0 then (false, false) else (true, true)
      natCast_zero := rfl
      natCast_succ := by
        intro n
        cases n <;> rfl
      add_assoc := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      zero_add := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      add_zero := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      add_comm := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
      mul_assoc := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      one_mul := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      mul_one := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      zero_mul := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      mul_zero := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      left_distrib := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      right_distrib := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl }
  have hidemp : ∀ x : Bool × Bool, x + x = x := by
    rintro ⟨a₁, a₂⟩
    cases a₁ <;> cases a₂ <;> rfl
  let A : Matrix (Fin 2) (Fin 2) (Bool × Bool) :=
    Matrix.of ![![(true, false), (false, true)], ![(false, true), (true, false)]]
  refine ⟨Bool × Bool, inst, hidemp, isIrreducibleSemigroup_of_add_idemp hidemp, A, ?_, ?_⟩
  · have hAA : A * A = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> rfl
    exact ⟨⟨A, A, hAA, hAA⟩, rfl⟩
  · rintro ⟨hrow, _⟩
    obtain ⟨_, _, hj_uniq⟩ := hrow 0
    have h0 := hj_uniq 0 (by simp only [A]; intro h; exact absurd h (by decide))
    have h1 := hj_uniq 1 (by simp only [A]; intro h; exact absurd h (by decide))
    exact absurd (h0.trans h1.symm) (by decide)

/-- Non-vacuity witness for `IsZeroDirectSum`: `Bool × Bool` with componentwise `||` admits a
nontrivial decomposition `A ⊕₀ B` (`A = {x | x.2 = false}`, `B = {x | x.1 = false}`) with
`1 < Nat.card A < Nat.card R` and `1 < Nat.card B < Nat.card R` (`1 < 2 < 4`). -/
theorem zeroDirectSum_boolProd_witness :
    ∃ (R : Type) (_ : AddMonoid R) (_ : Finite R) (A B : AddSubmonoid R),
      IsZeroDirectSum A B ∧
      1 < Nat.card A ∧ Nat.card A < Nat.card R ∧
      1 < Nat.card B ∧ Nat.card B < Nat.card R := by
  let inst : AddMonoid (Bool × Bool) :=
    { zero := (false, false)
      add := fun a b ↦ (a.1 || b.1, a.2 || b.2)
      nsmul := fun n x ↦ if n = 0 then (false, false) else x
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := by
        intro n ⟨a, b⟩
        cases n <;> cases a <;> cases b <;> rfl
      add_assoc := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
      zero_add := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl
      add_zero := by
        rintro ⟨a₁, a₂⟩
        cases a₁ <;> cases a₂ <;> rfl }
  let A : AddSubmonoid (Bool × Bool) :=
    { carrier := { x : Bool × Bool | x.2 = false }
      add_mem' := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h₁ h₂
        change (a₂ || b₂) = false
        obtain rfl : a₂ = false := h₁
        obtain rfl : b₂ = false := h₂
        rfl
      zero_mem' := rfl }
  let B : AddSubmonoid (Bool × Bool) :=
    { carrier := { x : Bool × Bool | x.1 = false }
      add_mem' := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h₁ h₂
        change (a₁ || b₁) = false
        obtain rfl : a₁ = false := h₁
        obtain rfl : b₁ = false := h₂
        rfl
      zero_mem' := rfl }
  have hA_ne : A ≠ ⊥ := by
    intro hbot
    have hm : (true, false) ∈ A := rfl
    rw [hbot, AddSubmonoid.mem_bot] at hm
    exact absurd hm (by decide)
  have hB_ne : B ≠ ⊥ := by
    intro hbot
    have hm : (false, true) ∈ B := rfl
    rw [hbot, AddSubmonoid.mem_bot] at hm
    exact absurd hm (by decide)
  have hinter : ∀ x : Bool × Bool, x ∈ A → x ∈ B → x = 0 := by
    rintro ⟨a, b⟩ ha hb
    obtain rfl : b = false := ha
    obtain rfl : a = false := hb
    rfl
  have huniq : ∀ c : Bool × Bool, ∃! p : A × B, p.1.1 + p.2.1 = c := by
    rintro ⟨c₁, c₂⟩
    refine ⟨(⟨(c₁, false), rfl⟩, ⟨(false, c₂), rfl⟩), ?_, ?_⟩
    · cases c₁ <;> cases c₂ <;> rfl
    · rintro ⟨⟨⟨a₁, a₂⟩, ha⟩, ⟨⟨b₁, b₂⟩, hb⟩⟩ hsum
      obtain rfl : a₂ = false := ha
      obtain rfl : b₁ = false := hb
      have hpair : (⟨(a₁, false), rfl⟩ : A).1 + (⟨(false, b₂), rfl⟩ : B).1 = (a₁, b₂) := by
        cases a₁ <;> cases b₂ <;> rfl
      have hceq : (a₁, b₂) = (c₁, c₂) := hpair.symm.trans hsum
      cases hceq
      rfl
  have hcardA : Nat.card A = 2 := by
    have e : A ≃ Bool :=
      { toFun := fun x ↦ x.1.1
        invFun := fun a ↦ ⟨(a, false), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by obtain rfl : b = false := h; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcardB : Nat.card B = 2 := by
    have e : B ≃ Bool :=
      { toFun := fun x ↦ x.1.2
        invFun := fun b ↦ ⟨(false, b), rfl⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by obtain rfl : a = false := h; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcardR : Nat.card (Bool × Bool) = 4 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
  refine ⟨Bool × Bool, inst, inferInstance, A, B, ⟨hA_ne, hB_ne, hinter, huniq⟩, ?_⟩
  omega

end SharpnessAndCounterexamples

end Papers.arxiv_2505_00664
