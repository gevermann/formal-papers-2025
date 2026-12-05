module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16580.TransferMatrix

/-!
# Continued Fraction Formulation and Finite-Truncation Differences

Formalizes Section 9 of `main.tex` (`arXiv:2511.16580v2`):
finite truncations `F_N(q)` (`\eqref{eq:FN-def}`), the Möbius linear-fractional continued
fraction for the normalized ratios `r_n(q) = \widehat{F}_1^{(n)}(q) / \widehat{F}_0^{(n)}(q)`
(Proposition 6), the associated `2 × 2` matrix convergent
representation, and the explicit second-order recurrence and telescoping recovery for the
first differences `\Delta_N(q) = (q)_N F_N(q) - (q)_{N-1} F_{N-1}(q)`
(Corollary 1).

## Main declarations

- `Papers.arxiv_2511_16580.truncBlockSeparatedSeries`,
  `Papers.arxiv_2511_16580.eulerPrefixProd_mul_truncBlockSeparatedSeries`,
  `Papers.arxiv_2511_16580.isUnit_eulerPrefixProd`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_ringInverse_eulerPrefixProd_mul`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_inv_eulerPrefixProd_mul`:
  finite truncation `F_N(q)` and its relation to the Euler prefix product `(q)_N`.
- `Papers.arxiv_2511_16580.ratioSeq`, `Papers.arxiv_2511_16580.mobiusStep`,
  `Papers.arxiv_2511_16580.nestedMobius`, `Papers.arxiv_2511_16580.ratioSeq_succ`,
  `Papers.arxiv_2511_16580.ratioSeq_succ_mul_inv`,
  `Papers.arxiv_2511_16580.ratioSeq_eq_nestedMobius`,
  `Papers.arxiv_2511_16580.eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_ratioSeq`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_ratioSeq`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_inv_mul_one_add_ratioSeq`,
  `Papers.arxiv_2511_16580.ratioSeq_eq_vecMul_normalizedProd`:
  Proposition 6 (`prop:mobius-cf`) and the convergent matrix representation.
- `Papers.arxiv_2511_16580.deltaSeq`, `Papers.arxiv_2511_16580.deltaSeq_one`,
  `Papers.arxiv_2511_16580.deltaSeq_eq_X_pow_mul_normalizedSeq_fst`,
  `Papers.arxiv_2511_16580.deltaSeq_recurrence`,
  `Papers.arxiv_2511_16580.eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_sum_deltaSeq`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq_mul_inv`:
  Corollary 1 (`cor:FN-delta`).
- `Papers.arxiv_2511_16580.blockSeparatedLe_subset_succ`,
  `Papers.arxiv_2511_16580.mem_sdiff_blockSeparatedLe_iff`,
  `Papers.arxiv_2511_16580.truncBlockSeparatedSeries_sub_eq_blockGenSeries_mul`,
  `Papers.arxiv_2511_16580.coeff_truncBlockSeparatedSeries_sub`,
  `Papers.arxiv_2511_16580.coeff_two_deltaSeq_two`,
  `Papers.arxiv_2511_16580.card_sdiff_blockSeparatedLe_two_two`,
  `Papers.arxiv_2511_16580.coeff_two_deltaSeq_two_ne_largestPart`,
  `Papers.arxiv_2511_16580.deltaSeq_two_ne_truncBlockSeparatedSeries_sub`,
  `Papers.arxiv_2511_16580.coeff_ten_deltaSeq_four`,
  `Papers.arxiv_2511_16580.not_forall_coeff_deltaSeq_nonneg`:
  exact largest-part generating series `F_N - F_{N-1}` and counterexamples to the literal
  combinatorial interpretation stated in the Remark following Corollary 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.16580v2`), Section 9
(`main.tex:1283-1393`):

- Finite truncation `\eqref{eq:FN-def}` (`main.tex:1289-1293`): `truncBlockSeparatedSeries`,
  `truncBlockSeparatedSeries_zero`, `eulerPrefixProd_mul_truncBlockSeparatedSeries`,
  `isUnit_eulerPrefixProd`, `truncBlockSeparatedSeries_eq_ringInverse_eulerPrefixProd_mul`,
  `truncBlockSeparatedSeries_eq_inv_eulerPrefixProd_mul`.
- Proposition 6 `\label{prop:mobius-cf}` (`main.tex:1294-1333`): `ratioSeq`, `mobiusStep`,
  `nestedMobius`, `ratioSeq_zero`, `ratioSeq_mul_normalizedSeq_fst`, `ratioSeq_eq_mul_inv`,
  `mobiusStep_eq_mul_inv`, `ratioSeq_succ`, `ratioSeq_succ_mul_inv`, `ratioSeq_eq_nestedMobius`,
  `eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_ratioSeq`,
  `truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_ratioSeq`,
  `truncBlockSeparatedSeries_eq_inv_mul_one_add_ratioSeq`, `ratioSeq_eq_vecMul_normalizedProd`,
  `ratioSeq_eq_vecMul_normalizedProd_mul_inv`, `mobiusStep_eq_vecMul_normalizedTransferMatrix`.
- Corollary 1 `\label{cor:FN-delta}` (`main.tex:1348-1385`): `deltaSeq`,
  `eulerPrefixProd_zero_mul_truncBlockSeparatedSeries_zero`, `deltaSeq_one`,
  `deltaSeq_eq_X_pow_mul_normalizedSeq_fst`, `deltaSeq_recurrence`,
  `eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq`,
  `truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_sum_deltaSeq`,
  `truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq_mul_inv`.
- Remark after Corollary 1 (`main.tex:1387-1393`, disproof and sharp repair):
  `blockSeparatedLe_subset_succ`, `mem_sdiff_blockSeparatedLe_iff`,
  `truncBlockSeparatedSeries_sub_eq_blockGenSeries_mul`, `coeff_truncBlockSeparatedSeries_sub`,
  `coeff_two_deltaSeq_two`, `card_sdiff_blockSeparatedLe_two_two`,
  `coeff_two_deltaSeq_two_ne_largestPart`, `deltaSeq_two_ne_truncBlockSeparatedSeries_sub`,
  `coeff_ten_deltaSeq_four`, `not_forall_coeff_deltaSeq_nonneg`.
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset Matrix PowerSeries

private theorem initialStateVec_vecMul {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R⟦X⟧) (b : Fin 2) :
    (initialStateVec R ᵥ* M) b = M 0 b := by
  rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, initialStateVec_zero, initialStateVec_one,
    one_mul, zero_mul, add_zero]

private theorem dot_finalStateVec {R : Type*} [Semiring R] (v : Fin 2 → R⟦X⟧) :
    v ⬝ᵥ finalStateVec R = v 0 + v 1 := by
  rw [dotProduct, Fin.sum_univ_two, finalStateVec_zero, finalStateVec_one, mul_one, mul_one]

private theorem ringInverse_eq_inv_of_constantCoeff_ne_zero {K : Type*} [Field K]
    (f : K⟦X⟧) (hcc : PowerSeries.constantCoeff f ≠ 0) :
    Ring.inverse f = f⁻¹ := by
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hcc)
  calc
    Ring.inverse f = Ring.inverse f * (f * f⁻¹) := by
      rw [PowerSeries.mul_inv_cancel f hcc, mul_one]
    _ = (Ring.inverse f * f) * f⁻¹ := by rw [mul_assoc]
    _ = f⁻¹ := by rw [Ring.inverse_mul_cancel f hu, one_mul]

/-! ### 1. Finite Truncations `F_N(q)` -/

/-- Finite truncation `F_N(q) := (1, 0) (M_1(q) ⋯ M_N(q)) (1, 1)^T` of the generating series
for block-separated overpartitions. -/
noncomputable def truncBlockSeparatedSeries (R : Type*) [Semiring R] (N : ℕ) : R⟦X⟧ :=
  (initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R

theorem truncBlockSeparatedSeries_def (R : Type*) [Semiring R] (N : ℕ) :
    truncBlockSeparatedSeries R N =
      (initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R := by
  unfold truncBlockSeparatedSeries; rfl

/-- Base value `F_0(q) = 1`. -/
@[simp]
theorem truncBlockSeparatedSeries_zero (R : Type*) [Semiring R] :
    truncBlockSeparatedSeries R 0 = 1 := by
  rw [truncBlockSeparatedSeries_def, transferProd_zero, Matrix.vecMul_one, dot_finalStateVec,
    initialStateVec_zero, initialStateVec_one, add_zero]

/-- Constant term of the finite Euler prefix product `(q)_N` is `1`. -/
@[simp]
theorem constantCoeff_eulerPrefixProd (R : Type*) [CommRing R] (N : ℕ) :
    PowerSeries.constantCoeff (eulerPrefixProd R N) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerPrefixProd_succ, map_mul, ih, one_mul, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero N), sub_zero]

/-- The finite Euler prefix product `(q)_N` is a unit in `R⟦X⟧`. -/
theorem isUnit_eulerPrefixProd (R : Type*) [CommRing R] (N : ℕ) :
    IsUnit (eulerPrefixProd R N) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_eulerPrefixProd]
  exact isUnit_one

/-- Denominator-free truncation identity `(q)_N F_N(q) = \widehat{F}_0^{(N)} + \widehat{F}_1^{(N)}`.
-/
theorem eulerPrefixProd_mul_truncBlockSeparatedSeries (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N * truncBlockSeparatedSeries R N =
      (normalizedSeq R N).1 + (normalizedSeq R N).2 := by
  rw [truncBlockSeparatedSeries_def, eulerPrefixProd_mul_vecMul_transferProd]

/-- Finite truncation over any commutative ring `R`:
`F_N(q) = (q)_N⁻¹ (\widehat{F}_0^{(N)}(q) + \widehat{F}_1^{(N)}(q))`. -/
theorem truncBlockSeparatedSeries_eq_ringInverse_eulerPrefixProd_mul
    (R : Type*) [CommRing R] (N : ℕ) :
    truncBlockSeparatedSeries R N =
      Ring.inverse (eulerPrefixProd R N) * ((normalizedSeq R N).1 + (normalizedSeq R N).2) := by
  rw [← eulerPrefixProd_mul_truncBlockSeparatedSeries,
    Ring.inverse_mul_cancel_left (eulerPrefixProd R N) (truncBlockSeparatedSeries R N)
      (isUnit_eulerPrefixProd R N)]

/-- Finite truncation over any field `K`:
`F_N(q) = (q)_N⁻¹ (\widehat{F}_0^{(N)}(q) + \widehat{F}_1^{(N)}(q))`. -/
theorem truncBlockSeparatedSeries_eq_inv_eulerPrefixProd_mul (K : Type*) [Field K] (N : ℕ) :
    truncBlockSeparatedSeries K N =
      (eulerPrefixProd K N)⁻¹ * ((normalizedSeq K N).1 + (normalizedSeq K N).2) := by
  have hcc : PowerSeries.constantCoeff (eulerPrefixProd K N) ≠ 0 := by
    rw [constantCoeff_eulerPrefixProd]
    exact one_ne_zero
  rw [truncBlockSeparatedSeries_eq_ringInverse_eulerPrefixProd_mul,
    ringInverse_eq_inv_of_constantCoeff_ne_zero _ hcc]

/-! ### 2. Proposition 6: Möbius Continued Fraction for `r_n(q)` -/

/-- Constant term of `\widehat{F}_0^{(n)}(q)` is `1` for every `n`. -/
@[simp]
theorem constantCoeff_normalizedSeq_fst (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.constantCoeff (normalizedSeq R n).1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normalizedSeq_succ]
    dsimp only
    rw [map_add, ih, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.succ_ne_zero n), zero_mul, add_zero]

/-- Constant term of `\widehat{F}_1^{(n)}(q)` is `0` for every `n`. -/
@[simp]
theorem constantCoeff_normalizedSeq_snd (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.constantCoeff (normalizedSeq R n).2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [normalizedSeq_succ]
    dsimp only
    rw [map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.succ_ne_zero n), zero_mul, zero_add, map_mul, ih, mul_zero]

/-- `\widehat{F}_0^{(n)}(q)` is a unit in `R⟦X⟧` for every `n`. -/
theorem isUnit_normalizedSeq_fst (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit (normalizedSeq R n).1 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_normalizedSeq_fst]
  exact isUnit_one

/-- For every `n ≥ 1` and `x ∈ R⟦X⟧`, `1 + q^n x` has constant term `1` and is therefore a unit.
-/
theorem isUnit_one_add_X_pow_mul (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) (x : R⟦X⟧) :
    IsUnit (1 + X ^ n * x : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, map_pow,
    PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul, add_zero]
  exact isUnit_one

/-- Normalized ratio `r_n(q) := \widehat{F}_1^{(n)}(q) / \widehat{F}_0^{(n)}(q)` in `R⟦X⟧`. -/
noncomputable def ratioSeq (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (normalizedSeq R n).2 * Ring.inverse (normalizedSeq R n).1

theorem ratioSeq_def (R : Type*) [CommRing R] (n : ℕ) :
    ratioSeq R n = (normalizedSeq R n).2 * Ring.inverse (normalizedSeq R n).1 := by
  unfold ratioSeq; rfl

/-- Linear-fractional (Möbius) step `G_n(x) := (q^n + (1 - q^n) x) / (1 + q^n x)` in `R⟦X⟧`. -/
noncomputable def mobiusStep (R : Type*) [CommRing R] (n : ℕ) (x : R⟦X⟧) : R⟦X⟧ :=
  (X ^ n + (1 - X ^ n) * x) * Ring.inverse (1 + X ^ n * x)

theorem mobiusStep_def (R : Type*) [CommRing R] (n : ℕ) (x : R⟦X⟧) :
    mobiusStep R n x = (X ^ n + (1 - X ^ n) * x) * Ring.inverse (1 + X ^ n * x) := by
  unfold mobiusStep; rfl

/-- Iterated Möbius continued fraction `G_n(G_{n-1}(⋯ G_1(0) ⋯))`. -/
noncomputable def nestedMobius (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 0
  | n + 1 => mobiusStep R (n + 1) (nestedMobius R n)

@[simp]
theorem nestedMobius_zero (R : Type*) [CommRing R] :
    nestedMobius R 0 = 0 := by
  unfold nestedMobius; rfl

@[simp]
theorem nestedMobius_succ (R : Type*) [CommRing R] (n : ℕ) :
    nestedMobius R (n + 1) = mobiusStep R (n + 1) (nestedMobius R n) := by
  conv_lhs => unfold nestedMobius

/-- Initial ratio `r_0(q) = 0`. -/
@[simp]
theorem ratioSeq_zero (R : Type*) [CommRing R] :
    ratioSeq R 0 = 0 := by
  rw [ratioSeq_def, normalizedSeq_zero, zero_mul]

/-- Clearing the denominator of `r_n(q)`:
`r_n(q) * \widehat{F}_0^{(n)}(q) = \widehat{F}_1^{(n)}(q)`. -/
theorem ratioSeq_mul_normalizedSeq_fst (R : Type*) [CommRing R] (n : ℕ) :
    ratioSeq R n * (normalizedSeq R n).1 = (normalizedSeq R n).2 := by
  rw [ratioSeq_def, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_normalizedSeq_fst R n), mul_one]

/-- Over any field `K`, `r_n(q) = \widehat{F}_1^{(n)}(q) * (\widehat{F}_0^{(n)}(q))⁻¹`. -/
theorem ratioSeq_eq_mul_inv (K : Type*) [Field K] (n : ℕ) :
    ratioSeq K n = (normalizedSeq K n).2 * ((normalizedSeq K n).1)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (normalizedSeq K n).1 ≠ 0 := by
    rw [constantCoeff_normalizedSeq_fst]
    exact one_ne_zero
  rw [ratioSeq_def, ringInverse_eq_inv_of_constantCoeff_ne_zero _ hcc]

/-- Over any field `K` and for `n ≥ 1`,
`G_n(x) = (q^n + (1 - q^n) x) * (1 + q^n x)⁻¹`. -/
theorem mobiusStep_eq_mul_inv (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) (x : K⟦X⟧) :
    mobiusStep K n x = (X ^ n + (1 - X ^ n) * x) * (1 + X ^ n * x)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (1 + X ^ n * x : K⟦X⟧) ≠ 0 := by
    rw [map_add, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul, add_zero]
    exact one_ne_zero
  rw [mobiusStep_def, ringInverse_eq_inv_of_constantCoeff_ne_zero _ hcc]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:rn-mobius}`)**: linear-fractional recurrence
`r_{n+1}(q) = G_{n+1}(r_n(q))` over any commutative ring `R`. -/
theorem ratioSeq_succ (R : Type*) [CommRing R] (n : ℕ) :
    ratioSeq R (n + 1) = mobiusStep R (n + 1) (ratioSeq R n) := by
  have hu1 : IsUnit (normalizedSeq R (n + 1)).1 := isUnit_normalizedSeq_fst R (n + 1)
  have huDen : IsUnit (1 + X ^ (n + 1) * ratioSeq R n) :=
    isUnit_one_add_X_pow_mul R (Nat.succ_pos n) (ratioSeq R n)
  have hden : (normalizedSeq R n).1 * (1 + X ^ (n + 1) * ratioSeq R n) =
      (normalizedSeq R (n + 1)).1 := by
    rw [normalizedSeq_succ]
    dsimp only
    rw [mul_add, mul_one]
    have hmul : (normalizedSeq R n).1 * (X ^ (n + 1) * ratioSeq R n) =
        X ^ (n + 1) * (normalizedSeq R n).2 := by
      calc
        (normalizedSeq R n).1 * (X ^ (n + 1) * ratioSeq R n)
            = X ^ (n + 1) * (ratioSeq R n * (normalizedSeq R n).1) := by ring
        _ = X ^ (n + 1) * (normalizedSeq R n).2 := by
            rw [ratioSeq_mul_normalizedSeq_fst]
    rw [hmul]
  have hnum : (normalizedSeq R n).1 * (X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq R n) =
      (normalizedSeq R (n + 1)).2 := by
    rw [normalizedSeq_succ]
    dsimp only
    rw [mul_add]
    have hmul : (normalizedSeq R n).1 * ((1 - X ^ (n + 1)) * ratioSeq R n) =
        (1 - X ^ (n + 1)) * (normalizedSeq R n).2 := by
      calc
        (normalizedSeq R n).1 * ((1 - X ^ (n + 1)) * ratioSeq R n)
            = (1 - X ^ (n + 1)) * (ratioSeq R n * (normalizedSeq R n).1) := by ring
        _ = (1 - X ^ (n + 1)) * (normalizedSeq R n).2 := by
            rw [ratioSeq_mul_normalizedSeq_fst]
    rw [hmul, mul_comm (normalizedSeq R n).1 (X ^ (n + 1))]
  have hcross :
      (normalizedSeq R (n + 1)).2 * (1 + X ^ (n + 1) * ratioSeq R n) =
        (X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq R n) * (normalizedSeq R (n + 1)).1 := by
    rw [← hnum, ← hden]
    ring
  rw [ratioSeq_def, mobiusStep_def]
  calc
    (normalizedSeq R (n + 1)).2 * Ring.inverse (normalizedSeq R (n + 1)).1
        = ((normalizedSeq R (n + 1)).2 * (1 + X ^ (n + 1) * ratioSeq R n)) *
            Ring.inverse (1 + X ^ (n + 1) * ratioSeq R n) *
            Ring.inverse (normalizedSeq R (n + 1)).1 := by
          rw [mul_assoc (normalizedSeq R (n + 1)).2, Ring.mul_inverse_cancel _ huDen, mul_one]
    _ = ((X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq R n) * (normalizedSeq R (n + 1)).1) *
            Ring.inverse (1 + X ^ (n + 1) * ratioSeq R n) *
            Ring.inverse (normalizedSeq R (n + 1)).1 := by
          rw [hcross]
    _ = (X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq R n) *
            Ring.inverse (1 + X ^ (n + 1) * ratioSeq R n) *
            ((normalizedSeq R (n + 1)).1 * Ring.inverse (normalizedSeq R (n + 1)).1) := by
          ring
    _ = (X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq R n) *
            Ring.inverse (1 + X ^ (n + 1) * ratioSeq R n) := by
          rw [Ring.mul_inverse_cancel _ hu1, mul_one]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:rn-mobius}` over a field)**:
`r_{n+1}(q) = (q^{n+1} + (1 - q^{n+1}) r_n(q)) * (1 + q^{n+1} r_n(q))⁻¹`. -/
theorem ratioSeq_succ_mul_inv (K : Type*) [Field K] (n : ℕ) :
    ratioSeq K (n + 1) =
      (X ^ (n + 1) + (1 - X ^ (n + 1)) * ratioSeq K n) *
        (1 + X ^ (n + 1) * ratioSeq K n)⁻¹ := by
  rw [ratioSeq_succ, mobiusStep_eq_mul_inv K (Nat.succ_pos n)]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:rn-nested}`)**:
`r_n(q)` equals the explicit finite nested Möbius continued fraction `nestedMobius R n`. -/
theorem ratioSeq_eq_nestedMobius (R : Type*) [CommRing R] (n : ℕ) :
    ratioSeq R n = nestedMobius R n := by
  induction n with
  | zero => simp
  | succ n ih => rw [ratioSeq_succ, ih, nestedMobius_succ]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:FN-in-rn}`, denominator-free form)**:
`(q)_N F_N(q) = \widehat{F}_0^{(N)}(q) (1 + r_N(q))`. -/
theorem eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_ratioSeq
    (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N * truncBlockSeparatedSeries R N =
      (normalizedSeq R N).1 * (1 + ratioSeq R N) := by
  rw [eulerPrefixProd_mul_truncBlockSeparatedSeries, mul_add, mul_one, mul_comm,
    ratioSeq_mul_normalizedSeq_fst]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:FN-in-rn}`, `Ring.inverse` form)**:
`F_N(q) = (q)_N⁻¹ \widehat{F}_0^{(N)}(q) (1 + r_N(q))`. -/
theorem truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_ratioSeq
    (R : Type*) [CommRing R] (N : ℕ) :
    truncBlockSeparatedSeries R N =
      Ring.inverse (eulerPrefixProd R N) * (normalizedSeq R N).1 * (1 + ratioSeq R N) := by
  rw [mul_assoc, ← eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_ratioSeq,
    Ring.inverse_mul_cancel_left (eulerPrefixProd R N) (truncBlockSeparatedSeries R N)
      (isUnit_eulerPrefixProd R N)]

/-- **Proposition 6 (`prop:mobius-cf`, `\eqref{eq:FN-in-rn}`, field inverse form)**:
`F_N(q) = (q)_N⁻¹ \widehat{F}_0^{(N)}(q) (1 + r_N(q))` over any field `K`. -/
theorem truncBlockSeparatedSeries_eq_inv_mul_one_add_ratioSeq
    (K : Type*) [Field K] (N : ℕ) :
    truncBlockSeparatedSeries K N =
      (eulerPrefixProd K N)⁻¹ * (normalizedSeq K N).1 * (1 + ratioSeq K N) := by
  have hcc : PowerSeries.constantCoeff (eulerPrefixProd K N) ≠ 0 := by
    rw [constantCoeff_eulerPrefixProd]
    exact one_ne_zero
  rw [truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_ratioSeq,
    ringInverse_eq_inv_of_constantCoeff_ne_zero _ hcc]

/-- Action of the normalized transfer matrix `\widehat{M}_n(q)` on a row vector `(Q, P)` encodes
the Möbius transformation `G_n`: if `Q` is a unit and `n ≥ 1`, then the ratio of entries of
`(Q, P) \widehat{M}_n(q)` equals `G_n(P / Q)`. -/
theorem mobiusStep_eq_vecMul_normalizedTransferMatrix (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (v : Fin 2 → R⟦X⟧) (hv : IsUnit (v 0)) :
    let w := v ᵥ* normalizedTransferMatrix R n
    w 1 * Ring.inverse (w 0) = mobiusStep R n (v 1 * Ring.inverse (v 0)) := by
  intro w
  have hw0 : w 0 = v 0 + X ^ n * v 1 := by
    change (v ᵥ* normalizedTransferMatrix R n) 0 = v 0 + X ^ n * v 1
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, normalizedTransferMatrix_zero_zero,
      normalizedTransferMatrix_one_zero, mul_one, mul_comm (v 1)]
  have hw1 : w 1 = X ^ n * v 0 + (1 - X ^ n) * v 1 := by
    change (v ᵥ* normalizedTransferMatrix R n) 1 = X ^ n * v 0 + (1 - X ^ n) * v 1
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, normalizedTransferMatrix_zero_one,
      normalizedTransferMatrix_one_one, mul_comm (v 0), mul_comm (v 1)]
  set r := v 1 * Ring.inverse (v 0)
  have hr : r * v 0 = v 1 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ hv, mul_one]
  have huDen : IsUnit (1 + X ^ n * r) := isUnit_one_add_X_pow_mul R hn r
  have hden : v 0 * (1 + X ^ n * r) = w 0 := by
    rw [hw0, mul_add, mul_one]
    have hmul : v 0 * (X ^ n * r) = X ^ n * v 1 := by
      calc
        v 0 * (X ^ n * r) = X ^ n * (r * v 0) := by ring
        _ = X ^ n * v 1 := by rw [hr]
    rw [hmul]
  have hnum : v 0 * (X ^ n + (1 - X ^ n) * r) = w 1 := by
    rw [hw1, mul_add]
    have hmul : v 0 * ((1 - X ^ n) * r) = (1 - X ^ n) * v 1 := by
      calc
        v 0 * ((1 - X ^ n) * r) = (1 - X ^ n) * (r * v 0) := by ring
        _ = (1 - X ^ n) * v 1 := by rw [hr]
    rw [hmul, mul_comm (v 0) (X ^ n)]
  have huw0 : IsUnit (w 0) := by
    rw [← hden]
    exact hv.mul huDen
  have hcross : w 1 * (1 + X ^ n * r) = (X ^ n + (1 - X ^ n) * r) * w 0 := by
    rw [← hnum, ← hden]
    ring
  rw [mobiusStep_def]
  calc
    w 1 * Ring.inverse (w 0)
        = (w 1 * (1 + X ^ n * r)) * Ring.inverse (1 + X ^ n * r) * Ring.inverse (w 0) := by
          rw [mul_assoc (w 1), Ring.mul_inverse_cancel _ huDen, mul_one]
    _ = ((X ^ n + (1 - X ^ n) * r) * w 0) * Ring.inverse (1 + X ^ n * r) *
          Ring.inverse (w 0) := by rw [hcross]
    _ = (X ^ n + (1 - X ^ n) * r) * Ring.inverse (1 + X ^ n * r) *
          (w 0 * Ring.inverse (w 0)) := by ring
    _ = (X ^ n + (1 - X ^ n) * r) * Ring.inverse (1 + X ^ n * r) := by
          rw [Ring.mul_inverse_cancel _ huw0, mul_one]

/-- Convergent matrix representation of `r_n(q)` (`main.tex:1326-1333`):
`r_n(q) = P_n(q) / Q_n(q)` where `(Q_n(q), P_n(q)) = (1, 0) \widehat{M}_1(q) ⋯ \widehat{M}_n(q)`
is the first row of the normalized transfer-matrix product. -/
theorem ratioSeq_eq_vecMul_normalizedProd (R : Type*) [CommRing R] (n : ℕ) :
    ratioSeq R n =
      (initialStateVec R ᵥ* normalizedProd R n) 1 *
        Ring.inverse ((initialStateVec R ᵥ* normalizedProd R n) 0) := by
  have hpair := normalizedSeq_eq_normalizedProd R n
  have hf0 : (normalizedSeq R n).1 = normalizedProd R n 0 0 := congrArg Prod.fst hpair
  have hf1 : (normalizedSeq R n).2 = normalizedProd R n 0 1 := congrArg Prod.snd hpair
  rw [ratioSeq_def, initialStateVec_vecMul, initialStateVec_vecMul, hf0, hf1]

/-- Field-inverse form of the convergent matrix representation of `r_n(q)`. -/
theorem ratioSeq_eq_vecMul_normalizedProd_mul_inv (K : Type*) [Field K] (n : ℕ) :
    ratioSeq K n =
      (initialStateVec K ᵥ* normalizedProd K n) 1 *
        ((initialStateVec K ᵥ* normalizedProd K n) 0)⁻¹ := by
  have hpair := normalizedSeq_eq_normalizedProd K n
  have hf0 : (normalizedSeq K n).1 = normalizedProd K n 0 0 := congrArg Prod.fst hpair
  have hf1 : (normalizedSeq K n).2 = normalizedProd K n 0 1 := congrArg Prod.snd hpair
  rw [ratioSeq_eq_mul_inv, initialStateVec_vecMul, initialStateVec_vecMul, hf0, hf1]

/-! ### 3. Corollary 1: First Differences `\Delta_N(q)` and Second-Order Recurrence -/

/-- First difference `\Delta_N(q) := (q)_N F_N(q) - (q)_{N-1} F_{N-1}(q)` of the normalized
finite truncations. -/
noncomputable def deltaSeq (R : Type*) [CommRing R] (N : ℕ) : R⟦X⟧ :=
  eulerPrefixProd R N * truncBlockSeparatedSeries R N -
    eulerPrefixProd R (N - 1) * truncBlockSeparatedSeries R (N - 1)

theorem deltaSeq_def (R : Type*) [CommRing R] (N : ℕ) :
    deltaSeq R N =
      eulerPrefixProd R N * truncBlockSeparatedSeries R N -
        eulerPrefixProd R (N - 1) * truncBlockSeparatedSeries R (N - 1) := by
  unfold deltaSeq; rfl

/-- Initial normalized truncation `(q)_0 F_0(q) = 1`. -/
theorem eulerPrefixProd_zero_mul_truncBlockSeparatedSeries_zero (R : Type*) [CommRing R] :
    eulerPrefixProd R 0 * truncBlockSeparatedSeries R 0 = 1 := by
  simp

/-- Identification `\Delta_N(q) = q^N \widehat{F}_0^{(N-1)}(q)` for every `N ≥ 1`. -/
theorem deltaSeq_eq_X_pow_mul_normalizedSeq_fst (R : Type*) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    deltaSeq R N = X ^ N * (normalizedSeq R (N - 1)).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [deltaSeq_def, eulerPrefixProd_mul_truncBlockSeparatedSeries,
    eulerPrefixProd_mul_truncBlockSeparatedSeries]
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub, normalizedSeq_succ]
  dsimp only
  ring

/-- Initial difference `\Delta_1(q) = q`. -/
@[simp]
theorem deltaSeq_one (R : Type*) [CommRing R] :
    deltaSeq R 1 = X := by
  rw [deltaSeq_eq_X_pow_mul_normalizedSeq_fst R le_rfl]
  simp

/-- Private uncoupled second-order recurrence for `\widehat{F}_0^{(n)}(q)`:
`\widehat{F}_0^{(n+1)} = (1 + q - q^{n+1}) \widehat{F}_0^{(n)} +
 (q^{2n+1} + q^{n+1} - q) \widehat{F}_0^{(n-1)}` for `n ≥ 1`. -/
private theorem normalizedSeq_fst_recurrence (R : Type*) [CommRing R] (k : ℕ) :
    (normalizedSeq R (k + 2)).1 =
      (1 + X - X ^ (k + 2)) * (normalizedSeq R (k + 1)).1 +
        (X ^ (2 * k + 3) + X ^ (k + 2) - X) * (normalizedSeq R k).1 := by
  set a := (normalizedSeq R k).1
  set b := (normalizedSeq R k).2
  have h1 : (normalizedSeq R (k + 1)).1 = a + X ^ (k + 1) * b := by
    rw [normalizedSeq_succ]
  have h2 : (normalizedSeq R (k + 1)).2 = X ^ (k + 1) * a + (1 - X ^ (k + 1)) * b := by
    rw [normalizedSeq_succ]
  have h3 : (normalizedSeq R (k + 2)).1 =
      (normalizedSeq R (k + 1)).1 + X ^ (k + 2) * (normalizedSeq R (k + 1)).2 := by
    rw [normalizedSeq_succ]
  rw [h3, h1, h2]
  have hp1 : (X : R⟦X⟧) ^ (k + 2) = X * X ^ (k + 1) := by
    rw [pow_succ', mul_comm]
  have hp2 : (X : R⟦X⟧) ^ (2 * k + 3) = X * X ^ (k + 1) * X ^ (k + 1) := by
    have hexp : 2 * k + 3 = 1 + (k + 1) + (k + 1) := by omega
    rw [hexp, pow_add, pow_add, pow_one]
  rw [hp1, hp2]
  ring

/-- **Corollary 1 (`cor:FN-delta`, `\eqref{eq:delta-second}`)**: explicit second-order recurrence
for `\Delta_N(q)` for all `N ≥ 2`:
`\Delta_{N+1}(q) = q(1 + q - q^N)\Delta_N(q) + q^2(q^{2N-1} + q^N - q)\Delta_{N-1}(q)`. -/
theorem deltaSeq_recurrence (R : Type*) [CommRing R] {N : ℕ} (hN : 2 ≤ N) :
    deltaSeq R (N + 1) =
      X * (1 + X - X ^ N) * deltaSeq R N +
        X ^ 2 * (X ^ (2 * N - 1) + X ^ N - X) * deltaSeq R (N - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hN1 : 1 ≤ k + 2 := by omega
  have hN0 : 1 ≤ k + 2 - 1 := by omega
  have hN2 : 1 ≤ k + 2 + 1 := by omega
  rw [deltaSeq_eq_X_pow_mul_normalizedSeq_fst R hN2,
    deltaSeq_eq_X_pow_mul_normalizedSeq_fst R hN1,
    deltaSeq_eq_X_pow_mul_normalizedSeq_fst R hN0]
  have hs1 : k + 2 + 1 - 1 = k + 2 := by omega
  have hs2 : k + 2 - 1 = k + 1 := by omega
  have hs3 : k + 1 - 1 = k := by omega
  have hs4 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  rw [hs1, hs2, hs3, hs4, normalizedSeq_fst_recurrence R k]
  have hp1 : (X : R⟦X⟧) ^ (k + 2 + 1) = X * X ^ (k + 2) := by
    rw [pow_succ', mul_comm]
  have hp2 : (X : R⟦X⟧) ^ (k + 2) = X * X ^ (k + 1) := by
    rw [pow_succ', mul_comm]
  rw [hp1, hp2]
  ring

/-- **Corollary 1 (`cor:FN-delta`, `\eqref{eq:FN-from-delta}`, denominator-free form)**:
`(q)_N F_N(q) = 1 + \sum_{j=1}^N \Delta_j(q)`. -/
theorem eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq
    (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N * truncBlockSeparatedSeries R N =
      1 + ∑ j ∈ Finset.Icc 1 N, deltaSeq R j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, deltaSeq_def, Nat.add_sub_cancel, ← add_assoc,
      add_comm (1 : R⟦X⟧), add_assoc, ← ih]
    ring

/-- **Corollary 1 (`cor:FN-delta`, `\eqref{eq:FN-from-delta}`, `Ring.inverse` form)**:
`F_N(q) = (q)_N⁻¹ (1 + \sum_{j=1}^N \Delta_j(q))`. -/
theorem truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_sum_deltaSeq
    (R : Type*) [CommRing R] (N : ℕ) :
    truncBlockSeparatedSeries R N =
      Ring.inverse (eulerPrefixProd R N) * (1 + ∑ j ∈ Finset.Icc 1 N, deltaSeq R j) := by
  rw [← eulerPrefixProd_mul_truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq,
    Ring.inverse_mul_cancel_left (eulerPrefixProd R N) (truncBlockSeparatedSeries R N)
      (isUnit_eulerPrefixProd R N)]

/-- **Corollary 1 (`cor:FN-delta`, `\eqref{eq:FN-from-delta}`, field inverse form)**:
`F_N(q) = (1 + \sum_{j=1}^N \Delta_j(q)) * (q)_N⁻¹`. -/
theorem truncBlockSeparatedSeries_eq_one_add_sum_deltaSeq_mul_inv
    (K : Type*) [Field K] (N : ℕ) :
    truncBlockSeparatedSeries K N =
      (1 + ∑ j ∈ Finset.Icc 1 N, deltaSeq K j) * (eulerPrefixProd K N)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (eulerPrefixProd K N) ≠ 0 := by
    rw [constantCoeff_eulerPrefixProd]
    exact one_ne_zero
  rw [truncBlockSeparatedSeries_eq_ringInverse_mul_one_add_sum_deltaSeq,
    ringInverse_eq_inv_of_constantCoeff_ne_zero _ hcc, mul_comm]

/-! ### 4. Section 9 Remark (`main.tex:1387-1393`): Disproof and Sharp Repair -/

/-- Monotonicity of the part-bounded sets: every block-separated overpartition with parts `≤ k`
also has parts `≤ k + 1`. -/
theorem blockSeparatedLe_subset_succ (k n : ℕ) :
    blockSeparatedLe k n ⊆ blockSeparatedLe (k + 1) n := by
  intro x hx
  rw [mem_blockSeparatedLe] at hx ⊢
  exact ⟨hx.1, fun j hj ↦ (hx.2 j hj).trans (Nat.le_succ k)⟩

/-- Membership characterization of `blockSeparatedLe (k + 1) n \ blockSeparatedLe k n`:
these are precisely the block-separated overpartitions of `n` whose largest part is `k + 1`. -/
theorem mem_sdiff_blockSeparatedLe_iff {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ blockSeparatedLe (k + 1) n \ blockSeparatedLe k n ↔
      IsBlockSeparatedOverpartition x.1 x.2 ∧
        (∀ d ∈ x.1.parts, d ≤ k + 1) ∧ k + 1 ∈ x.1.parts := by
  rw [Finset.mem_sdiff, mem_blockSeparatedLe, mem_blockSeparatedLe]
  constructor
  · rintro ⟨⟨hsep, hle⟩, hnot⟩
    refine ⟨hsep, hle, ?_⟩
    by_contra hmem
    apply hnot
    refine ⟨hsep, fun d hd ↦ ?_⟩
    have h1 := hle d hd
    have h2 : d ≠ k + 1 := fun heq ↦ hmem (heq ▸ hd)
    omega
  · rintro ⟨hsep, hle, hmem⟩
    refine ⟨⟨hsep, hle⟩, fun h ↦ ?_⟩
    have := h.2 (k + 1) hmem
    omega

/-- Exact generating-series identity for block-separated overpartitions with largest part `N ≥ 1`:
`F_N(q) - F_{N-1}(q) = S_N(q) * (2 * F_0^{(N-1)}(q) + F_1^{(N-1)}(q))`. -/
theorem truncBlockSeparatedSeries_sub_eq_blockGenSeries_mul (R : Type*) [CommRing R]
    {N : ℕ} (hN : 1 ≤ N) :
    truncBlockSeparatedSeries R N - truncBlockSeparatedSeries R (N - 1) =
      blockGenSeries R N *
        (2 * (initialStateVec R ᵥ* transferProd R (N - 1)) 0 +
          (initialStateVec R ᵥ* transferProd R (N - 1)) 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, truncBlockSeparatedSeries_def, truncBlockSeparatedSeries_def,
    transferProd_succ, ← Matrix.vecMul_vecMul, dot_finalStateVec, dot_finalStateVec]
  set v := initialStateVec R ᵥ* transferProd R k
  have h0 : (v ᵥ* transferMatrix R (k + 1)) 0 =
      v 0 * (1 + blockGenSeries R (k + 1)) + v 1 * blockGenSeries R (k + 1) := by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, transferMatrix_zero_zero,
      transferMatrix_one_zero]
  have h1 : (v ᵥ* transferMatrix R (k + 1)) 1 =
      v 0 * blockGenSeries R (k + 1) + v 1 := by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, transferMatrix_zero_one,
      transferMatrix_one_one, mul_one]
  rw [h0, h1]
  ring

/-- The `q^n`-coefficient of `F_N(q) - F_{N-1}(q)` counts the block-separated overpartitions of `n`
whose largest part is `N` (`N ≥ 1`). -/
theorem coeff_truncBlockSeparatedSeries_sub (R : Type*) [CommRing R]
    {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (truncBlockSeparatedSeries R N - truncBlockSeparatedSeries R (N - 1)).coeff n =
      ((blockSeparatedLe N n \ blockSeparatedLe (N - 1) n).card : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, map_sub, truncBlockSeparatedSeries_def, truncBlockSeparatedSeries_def,
    coeff_vecMul_transferProd_dot_finalStateVec, coeff_vecMul_transferProd_dot_finalStateVec]
  have hcard := Finset.card_sdiff_add_card_eq_card (blockSeparatedLe_subset_succ k n)
  have hcast :
      ((blockSeparatedLe (k + 1) n \ blockSeparatedLe k n).card : R) +
        ((blockSeparatedLe k n).card : R) = ((blockSeparatedLe (k + 1) n).card : R) := by
    rw [← Nat.cast_add, hcard]
  exact eq_sub_of_add_eq hcast |>.symm

/-- At `N = 2`, the `q^2`-coefficient of `\Delta_2(q) = q^2 \widehat{F}_0^{(1)}(q)` equals `1`. -/
theorem coeff_two_deltaSeq_two : (deltaSeq ℤ 2).coeff 2 = 1 := by
  rw [deltaSeq_eq_X_pow_mul_normalizedSeq_fst ℤ (by omega)]
  have h1 : (normalizedSeq ℤ 1).1 = 1 := by
    rw [normalizedSeq_succ, normalizedSeq_zero]
    simp
  rw [show (2 : ℕ) - 1 = 1 from rfl, h1, mul_one, PowerSeries.coeff_X_pow_self]

/-- There are exactly `2` block-separated overpartitions of `2` with largest part `2`, namely the
plain partition `(2)` and the overlined partition `(\overline{2})`. -/
theorem card_sdiff_blockSeparatedLe_two_two :
    (blockSeparatedLe 2 2 \ blockSeparatedLe 1 2).card = 2 := by
  let p₂ : Nat.Partition 2 :=
    { parts := {2}
      parts_pos := by intro a ha; simp at ha; omega
      parts_sum := by simp }
  have hp₂_mem : (2 : ℕ) ∈ p₂.parts := by simp [p₂]
  have hp₂_le : ∀ d ∈ p₂.parts, d ≤ 2 := by intro d hd; simp [p₂] at hd; omega
  have hp₂_over : IsBlockSeparatedOverpartition p₂ {2} := by
    rw [isBlockSeparatedOverpartition_iff_between]
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact Multiset.mem_toFinset.mpr hp₂_mem
    · intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      omega
  have heq : blockSeparatedLe 2 2 \ blockSeparatedLe 1 2 = {(p₂, ∅), (p₂, {2})} := by
    ext ⟨p, S⟩
    rw [mem_sdiff_blockSeparatedLe_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hsep, _, hmem⟩
      have herase : p.parts.erase 2 = 0 := by
        have hsum : 2 + (p.parts.erase 2).sum = 2 := by
          simpa [Multiset.sum_cons,
            p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hmem)
        refine Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ ?_
        have hpos : 0 < a := p.parts_pos (Multiset.mem_of_mem_erase ha)
        have hle_sum : a ≤ (p.parts.erase 2).sum := Multiset.le_sum_of_mem ha
        omega
      have hp_eq : p = p₂ := by
        apply Nat.Partition.ext
        rw [← Multiset.cons_erase hmem, herase]
        rfl
      subst hp_eq
      have hS_sub : S ⊆ {2} := by
        intro a ha
        have ham := Multiset.mem_toFinset.mp (hsep.isOverpartition ha)
        simpa [p₂] using ham
      rcases Finset.subset_singleton_iff.mp hS_sub with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨isBlockSeparatedOverpartition_empty p₂, hp₂_le, hp₂_mem⟩
      · exact ⟨hp₂_over, hp₂_le, hp₂_mem⟩
  rw [heq, Finset.card_pair]
  intro h
  have hS : (∅ : Finset ℕ) = {2} := (Prod.mk.inj h).2
  exact Finset.notMem_empty 2 (hS ▸ Finset.mem_singleton_self 2)

/-- Disproof of the literal count claim in the Section 9 Remark (`main.tex:1387-1393`): at `N = 2`,
the `q^2`-coefficient of `\Delta_2(q)` (`1`) differs from the number of block-separated
overpartitions of `2` with largest part `2` (`2`). -/
theorem coeff_two_deltaSeq_two_ne_largestPart :
    (deltaSeq ℤ 2).coeff 2 ≠ ((blockSeparatedLe 2 2 \ blockSeparatedLe 1 2).card : ℤ) := by
  rw [coeff_two_deltaSeq_two, card_sdiff_blockSeparatedLe_two_two]
  decide

/-- Series-level disproof of the Section 9 Remark (`main.tex:1387-1393`): `\Delta_2(q)` does not
equal the largest-part generating series `F_2(q) - F_1(q)`. -/
theorem deltaSeq_two_ne_truncBlockSeparatedSeries_sub :
    deltaSeq ℤ 2 ≠ truncBlockSeparatedSeries ℤ 2 - truncBlockSeparatedSeries ℤ 1 := by
  intro h
  have hcoeff := congrArg (PowerSeries.coeff 2) h
  rw [coeff_truncBlockSeparatedSeries_sub ℤ (by omega) 2] at hcoeff
  exact coeff_two_deltaSeq_two_ne_largestPart hcoeff

/-- Explicit negative coefficient of `\Delta_N(q)`: at `N = 4`, the `q^{10}`-coefficient of
`\Delta_4(q) = q^4 \widehat{F}_0^{(3)}(q)` equals `-1`. -/
theorem coeff_ten_deltaSeq_four : (deltaSeq ℤ 4).coeff 10 = -1 := by
  rw [deltaSeq_eq_X_pow_mul_normalizedSeq_fst ℤ (by omega)]
  have h1 : normalizedSeq ℤ 1 = (1, X) := by
    rw [normalizedSeq_succ, normalizedSeq_zero]
    refine Prod.ext ?_ ?_ <;> dsimp <;> ring
  have h2 : normalizedSeq ℤ 2 = (1 + X ^ 3, X + X ^ 2 - X ^ 3) := by
    rw [normalizedSeq_succ, h1]
    refine Prod.ext ?_ ?_ <;> dsimp <;> ring
  have h3 : (normalizedSeq ℤ 3).1 = 1 + X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 := by
    rw [normalizedSeq_succ, h2]
    dsimp
    ring
  have hmul : (X : ℤ⟦X⟧) ^ 4 * (normalizedSeq ℤ 3).1 =
      X ^ 4 + X ^ 7 + X ^ 8 + X ^ 9 - X ^ 10 := by
    rw [h3]
    ring
  rw [show (4 : ℕ) - 1 = 3 from rfl, hmul]
  simp [PowerSeries.coeff_X_pow]

/-- Disproof of non-negativity for `\Delta_N(q)`: `\Delta_N(q)` attains negative integer
coefficients (e.g. `[q^{10}] \Delta_4(q) = -1`), so it is not a combinatorial counting generating
series in general. -/
theorem not_forall_coeff_deltaSeq_nonneg : ¬ ∀ N k : ℕ, 0 ≤ (deltaSeq ℤ N).coeff k := by
  intro h
  have h10 := h 4 10
  rw [coeff_ten_deltaSeq_four] at h10
  omega

end Papers.arxiv_2511_16580
