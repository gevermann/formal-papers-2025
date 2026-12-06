module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Pi
public import Papers.arxiv_2509_23369.MultIndex

/-!
# Hypercomplex Algebras and the XOR Index Theorem

Formalization of Section 3 of Derek Courchesne and Sébastien Tremblay, *Binary Representation
in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1` (`main.tex:330-420`).

## Main declarations

- `HypercomplexBasis`: structure equipping a unital associative `K`-algebra `A` with `n`
  principal units `u : Fin n → A` satisfying `u i ^ 2 = sqSign i` (`sqSign i ∈ {-1, 0, 1}`) and
  `u i * u j = lam • (u j * u i)` for `i ≠ j`, together with the standard basis
  `stdBasis p = ∏ k : Fin n, (u k) ^ (bin n p k).val` indexed by `Fin (2 ^ n)`.
- `HypercomplexBasis.lam_eq_one_or_neg_one` and `lam_eq_one_or_neg_one_counterexample_one`: for
  `2 ≤ n` over an integral domain `K`, the commutation scalar satisfies `lam = 1 ∨ lam = -1`,
  together with the `n = 1` counterexample showing `2 ≤ n` is essential.
- `inversionCount`, `hypercomplexMult`: number of bit inversions `(k, l)` (`l < k`, `p_k = 1`,
  `q_l = 1`) and the explicit standard-basis multiplier function.
- `HypercomplexBasis.hasMultIndex_xor`: the standard basis of any hypercomplex algebra has
  multiplier function `hypercomplexMult h.lam h.sqSign` and index function `bitXor n`.
- `HypercomplexBasis.hypercomplexMult_mem_negOne_zero_one`,
  `HypercomplexBasis.hypercomplexMult_mem_negOne_one`,
  `HypercomplexBasis.hypercomplexMult_eq_one`: value regimes of the multiplier function.
- `ModelHypercomplex`: explicit `2 ^ n`-dimensional model algebra on `Fin (2 ^ n) → K`
  inhabiting `HypercomplexBasis` for every `n`, `lam` with `hlam : lam ^ 2 = 1`, and
  `sqSign : Fin n → {-1, 0, 1}`.

## Source correspondence

- `main.tex:333-343` (Definition 4):
  `HypercomplexBasis`, `ModelHypercomplex`, `ModelHypercomplex.hypercomplexBasis`.
- `main.tex:345-354` (Proposition 5):
  `HypercomplexBasis.lam_eq_one_or_neg_one`, `lam_eq_one_or_neg_one_counterexample_one`.
- `main.tex:355-357` (Remark 6) and `main.tex:358-369`: `unitIndex`, `binaryProd`,
  `HypercomplexBasis.stdBasis_zero`, `HypercomplexBasis.stdBasis_unitIndex`.
- `main.tex:370-400` (Theorem 7): `inversionCount`,
  `hypercomplexMult`, `HypercomplexBasis.hasMultIndex_xor`.
- `main.tex:401-419` (Proposition 8):
  `HypercomplexBasis.hypercomplexMult_mem_negOne_zero_one`,
  `HypercomplexBasis.hypercomplexMult_mem_negOne_one`,
  `HypercomplexBasis.hypercomplexMult_eq_one`.

## Formalization Notes

Proposition 5 (`main.tex:345-354`) infers `λ ∈ {1, -1}` by applying `u_i u_j = λ u_j u_i` for a pair
of distinct indices `i ≠ j` (`1 ≤ i, j ≤ n`), which implicitly assumes `2 ≤ n` (`n ≥ 2`). When
`n ≤ 1`, the condition `∀ i j, i ≠ j → u_i u_j = λ u_j u_i` holds vacuously for any scalar `λ ∈ K`,
including `λ = 0` (`lam_eq_one_or_neg_one_counterexample_one`).
`HypercomplexBasis.lam_eq_one_or_neg_one` makes `2 ≤ n` explicit. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23369

section Definitions

/-- Index in `Fin (2 ^ n)` with a single `1`-bit at position `k : Fin n`, corresponding to the
`k`-th principal unit `u k`. -/
@[expose] def unitIndex (n : ℕ) (k : Fin n) : Fin (2 ^ n) :=
  val n (Pi.single k 1)

theorem unitIndex_def (n : ℕ) (k : Fin n) :
    unitIndex n k = val n (Pi.single k 1) :=
  rfl

@[simp]
theorem bin_unitIndex (n : ℕ) (k : Fin n) :
    bin n (unitIndex n k) = Pi.single k 1 := by
  simp [unitIndex_def]

/-- Ordered product `(List.ofFn fun k : Fin n ↦ (u k) ^ (bin n p k).val).prod` associated to the
`n`-bit binary representation of `p : Fin (2 ^ n)` in a (not necessarily commutative) monoid `A`. -/
@[expose] def binaryProd {A : Type*} [Monoid A] {n : ℕ} (u : Fin n → A) (p : Fin (2 ^ n)) : A :=
  (List.ofFn fun k : Fin n ↦ (u k) ^ (bin n p k).val).prod

theorem binaryProd_def {A : Type*} [Monoid A] {n : ℕ} (u : Fin n → A) (p : Fin (2 ^ n)) :
    binaryProd u p = (List.ofFn fun k : Fin n ↦ (u k) ^ (bin n p k).val).prod :=
  rfl

private lemma list_ofFn_prod_one {A : Type*} [Monoid A] :
    ∀ {n : ℕ} (f : Fin n → A), (∀ k : Fin n, f k = 1) → (List.ofFn f).prod = 1
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      list_ofFn_prod_one (fun j : Fin n ↦ f j.castSucc) (fun j ↦ hf j.castSucc),
      hf (Fin.last n), one_mul]

@[simp]
theorem binaryProd_zero {A : Type*} [Monoid A] {n : ℕ} (u : Fin n → A) :
    binaryProd u 0 = 1 := by
  rw [binaryProd_def]
  exact list_ofFn_prod_one _ fun k ↦ by simp

private lemma list_ofFn_prod_single {A : Type*} [Monoid A] :
    ∀ {n : ℕ} (f : Fin n → A) (k : Fin n),
      (∀ j : Fin n, j ≠ k → f j = 1) → (List.ofFn f).prod = f k
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, f, k, hf => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    revert hf
    refine Fin.lastCases ?_ ?_ k
    · intro hf
      rw [list_ofFn_prod_one (fun j : Fin n ↦ f j.castSucc)
        (fun j ↦ hf j.castSucc (Fin.castSucc_ne_last j)), one_mul]
    · intro i hf
      rw [list_ofFn_prod_single (fun j : Fin n ↦ f j.castSucc) i
        (fun j hji ↦ hf j.castSucc (fun h ↦ hji (Fin.castSucc_injective n h))),
        hf (Fin.last n) (Fin.castSucc_ne_last i).symm, mul_one]

@[simp]
theorem binaryProd_unitIndex {A : Type*} [Monoid A] {n : ℕ} (u : Fin n → A) (k : Fin n) :
    binaryProd u (unitIndex n k) = u k := by
  rw [binaryProd_def,
    list_ofFn_prod_single (fun j : Fin n ↦ (u j) ^ (bin n (unitIndex n k) j).val) k
      (fun j hjk ↦ by simp [Pi.single_eq_of_ne hjk])]
  simp

/-- A hypercomplex algebra structure of order `n` on a unital associative `K`-algebra `A`,
generated by `n` principal units `u : Fin n → A` with quadratic signs `sqSign i ∈ {-1, 0, 1}`
and skew-commutation parameter `lam : K`, equipped with the `2 ^ n`-element standard basis
`stdBasis p = (List.ofFn fun k : Fin n ↦ (u k) ^ (bin n p k).val).prod`. -/
structure HypercomplexBasis (K A : Type*) [CommRing K] [Ring A] [Algebra K A] (n : ℕ) where
  /-- Principal units `u₀, …, u_{n-1}`. -/
  u : Fin n → A
  /-- Skew-commutation scalar `λ ∈ K` satisfying `u i * u j = lam • (u j * u i)` for `i ≠ j`. -/
  lam : K
  /-- Square signs `sqSign i ∈ {-1, 0, 1}` such that `u i * u i = algebraMap K A (sqSign i)`. -/
  sqSign : Fin n → K
  /-- Each quadratic sign belongs to `{-1, 0, 1}`. -/
  sqSign_mem : ∀ i : Fin n, sqSign i ∈ ({-1, 0, 1} : Set K)
  /-- Quadratic relation `u i * u i = algebraMap K A (sqSign i)`. -/
  u_sq : ∀ i : Fin n, u i * u i = algebraMap K A (sqSign i)
  /-- Skew-commutation relation `u i * u j = lam • (u j * u i)` for distinct indices `i ≠ j`. -/
  u_comm : ∀ i j : Fin n, i ≠ j → u i * u j = lam • (u j * u i)
  /-- Standard basis of `A` over `K` indexed by `Fin (2 ^ n)`. -/
  stdBasis : Module.Basis (Fin (2 ^ n)) K A
  /-- Binary product formula expressing every standard basis element in terms of `u`. -/
  stdBasis_eq : ∀ p : Fin (2 ^ n), stdBasis p = binaryProd u p

@[simp]
theorem HypercomplexBasis.stdBasis_zero {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {n : ℕ} (h : HypercomplexBasis K A n) :
    h.stdBasis 0 = 1 := by
  rw [h.stdBasis_eq, binaryProd_zero]

@[simp]
theorem HypercomplexBasis.stdBasis_unitIndex {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {n : ℕ} (h : HypercomplexBasis K A n) (k : Fin n) :
    h.stdBasis (unitIndex n k) = h.u k := by
  rw [h.stdBasis_eq, binaryProd_unitIndex]

/-- Number of inversions `(k, l) : Fin n × Fin n` with `l < k`, bit `k` of `p` equal to `1`, and
bit `l` of `q` equal to `1`. This counts the adjacent transpositions `u k * u l = lam • (u l * u k)`
required to merge `binaryProd u p` and `binaryProd u q`. -/
@[expose] def inversionCount (n : ℕ) (p q : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter fun kl : Fin n × Fin n ↦
    kl.2 < kl.1 ∧ (bin n p kl.1).1 = 1 ∧ (bin n q kl.2).1 = 1).card

theorem inversionCount_def (n : ℕ) (p q : Fin (2 ^ n)) :
    inversionCount n p q =
      (Finset.univ.filter fun kl : Fin n × Fin n ↦
        kl.2 < kl.1 ∧ (bin n p kl.1).1 = 1 ∧ (bin n q kl.2).1 = 1).card :=
  rfl

/-- Multiplier function `s(p, q)` of the standard basis of a hypercomplex algebra with
commutation scalar `lam` and quadratic signs `sqSign`. -/
@[expose] def hypercomplexMult {K : Type*} [CommRing K] {n : ℕ}
    (lam : K) (sqSign : Fin n → K) (p q : Fin (2 ^ n)) : K :=
  (∏ k : Fin n, if (bin n p k).1 = 1 ∧ (bin n q k).1 = 1 then sqSign k else 1) *
    lam ^ inversionCount n p q

theorem hypercomplexMult_def {K : Type*} [CommRing K] {n : ℕ}
    (lam : K) (sqSign : Fin n → K) (p q : Fin (2 ^ n)) :
    hypercomplexMult lam sqSign p q =
      (∏ k : Fin n, if (bin n p k).1 = 1 ∧ (bin n q k).1 = 1 then sqSign k else 1) *
        lam ^ inversionCount n p q :=
  rfl

end Definitions

section AuxiliaryLemmas

private lemma comm_pow_right {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {lam : K} {w v : A} (hwv : w * v = lam • (v * w)) :
    ∀ m : ℕ, w * v ^ m = (lam ^ m) • (v ^ m * w)
  | 0 => by simp
  | m + 1 => by
    calc w * v ^ (m + 1)
        = (w * v ^ m) * v := by rw [pow_succ, mul_assoc]
      _ = ((lam ^ m) • (v ^ m * w)) * v := by rw [comm_pow_right hwv m]
      _ = (lam ^ m) • (v ^ m * (w * v)) := by rw [smul_mul_assoc, mul_assoc]
      _ = (lam ^ m) • (v ^ m * (lam • (v * w))) := by rw [hwv]
      _ = (lam ^ (m + 1)) • (v ^ (m + 1) * w) := by
        rw [mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

private lemma comm_prod_right {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {lam : K} {w : A} :
    ∀ {n : ℕ} (v : Fin n → A) (c : Fin n → ℕ),
      (∀ j : Fin n, w * v j = lam • (v j * w)) →
      w * (List.ofFn fun j : Fin n ↦ (v j) ^ c j).prod =
        (lam ^ (∑ j : Fin n, c j)) • ((List.ofFn fun j : Fin n ↦ (v j) ^ c j).prod * w)
  | 0, _, _, _ => by simp
  | n + 1, v, c, hwv => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.sum_univ_castSucc]
    have ih := comm_prod_right (fun j : Fin n ↦ v j.castSucc) (fun j : Fin n ↦ c j.castSucc)
      (fun j ↦ hwv j.castSucc)
    have hlast := comm_pow_right (hwv (Fin.last n)) (c (Fin.last n))
    calc w * ((List.ofFn fun j : Fin n ↦ (v j.castSucc) ^ c j.castSucc).prod *
            (v (Fin.last n)) ^ c (Fin.last n))
        = (w * (List.ofFn fun j : Fin n ↦ (v j.castSucc) ^ c j.castSucc).prod) *
            (v (Fin.last n)) ^ c (Fin.last n) := by
          rw [mul_assoc]
      _ = ((lam ^ (∑ j : Fin n, c j.castSucc)) •
            ((List.ofFn fun j : Fin n ↦ (v j.castSucc) ^ c j.castSucc).prod * w)) *
            (v (Fin.last n)) ^ c (Fin.last n) := by
          rw [ih]
      _ = (lam ^ (∑ j : Fin n, c j.castSucc)) •
            ((List.ofFn fun j : Fin n ↦ (v j.castSucc) ^ c j.castSucc).prod *
              (w * (v (Fin.last n)) ^ c (Fin.last n))) := by
          rw [smul_mul_assoc, mul_assoc]
      _ = (lam ^ (∑ j : Fin n, c j.castSucc + c (Fin.last n))) •
            (((List.ofFn fun j : Fin n ↦ (v j.castSucc) ^ c j.castSucc).prod *
              (v (Fin.last n)) ^ c (Fin.last n)) * w) := by
          rw [hlast, mul_smul_comm, smul_smul, pow_add, mul_assoc]

private lemma bit_mul_pow_bit {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {w : A} {s : K} (hw : w * w = algebraMap K A s) (a b : Fin 2) :
    w ^ a.1 * w ^ b.1 =
      (if a.1 = 1 ∧ b.1 = 1 then s else 1) • w ^ (a + b).1 := by
  fin_cases a <;> fin_cases b <;> simp [hw, Algebra.algebraMap_eq_smul_one]

private lemma inversionCount_eq_sum {n : ℕ} (p q : Fin (2 ^ n)) :
    inversionCount n p q =
      ∑ k : Fin n, ∑ l : Fin n,
        if l < k then (bin n p k).1 * (bin n q l).1 else 0 := by
  rw [inversionCount_def, Finset.card_filter, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun kl _ ↦ ?_
  generalize bin n p kl.1 = pk, bin n q kl.2 = qk
  fin_cases pk <;> fin_cases qk <;> simp

private lemma inversionCount_succ {n : ℕ} (p q : Fin (2 ^ (n + 1))) :
    inversionCount (n + 1) p q =
      inversionCount n (val n fun j ↦ bin (n + 1) p j.castSucc)
        (val n fun j ↦ bin (n + 1) q j.castSucc) +
        (bin (n + 1) p (Fin.last n)).1 *
          ∑ j : Fin n, (bin (n + 1) q j.castSucc).1 := by
  rw [inversionCount_eq_sum, inversionCount_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
    not_lt_of_ge (Fin.le_last _), bin_val, Finset.mul_sum]

private lemma binaryProd_succ {A : Type*} [Monoid A] {n : ℕ} (u : Fin (n + 1) → A)
    (p : Fin (2 ^ (n + 1))) :
    binaryProd u p =
      binaryProd (fun j : Fin n ↦ u j.castSucc) (val n fun j ↦ bin (n + 1) p j.castSucc) *
        (u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1 := by
  rw [binaryProd_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, binaryProd_def]
  simp

/-- Universal product formula for any family `u : Fin n → A` satisfying the quadratic and
skew-commutation relations, without requiring linear independence. -/
theorem binaryProd_mul_binaryProd {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {lam : K} :
    ∀ {n : ℕ} {u : Fin n → A} {sqSign : Fin n → K},
      (∀ i : Fin n, u i * u i = algebraMap K A (sqSign i)) →
      (∀ i j : Fin n, i ≠ j → u i * u j = lam • (u j * u i)) →
      ∀ p q : Fin (2 ^ n),
        binaryProd u p * binaryProd u q =
          hypercomplexMult lam sqSign p q • binaryProd u (bitXor n p q)
  | 0, u, sqSign, _, _, p, q => by
    simp [binaryProd_def, hypercomplexMult_def, inversionCount_def]
  | n + 1, u, sqSign, hu_sq, hu_comm, p, q => by
    let u' : Fin n → A := fun j ↦ u j.castSucc
    let sqSign' : Fin n → K := fun j ↦ sqSign j.castSucc
    let p' : Fin (2 ^ n) := val n fun j ↦ bin (n + 1) p j.castSucc
    let q' : Fin (2 ^ n) := val n fun j ↦ bin (n + 1) q j.castSucc
    have hu'_sq : ∀ j : Fin n, u' j * u' j = algebraMap K A (sqSign' j) :=
      fun j ↦ hu_sq j.castSucc
    have hu'_comm : ∀ i j : Fin n, i ≠ j → u' i * u' j = lam • (u' j * u' i) :=
      fun i j hij ↦ hu_comm i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective n h))
    have ih := binaryProd_mul_binaryProd hu'_sq hu'_comm p' q'
    have hcomm_last : (u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1 * binaryProd u' q' =
        (lam ^ ((bin (n + 1) p (Fin.last n)).1 * ∑ j : Fin n, (bin (n + 1) q j.castSucc).1)) •
          (binaryProd u' q' * (u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1) := by
      have hcomm_step : ∀ j : Fin n, u (Fin.last n) * u' j = lam • (u' j * u (Fin.last n)) :=
        fun j ↦ hu_comm (Fin.last n) j.castSucc (Fin.castSucc_ne_last j).symm
      generalize bin (n + 1) p (Fin.last n) = bLast
      fin_cases bLast
      · simp
      · simp only [pow_one, one_mul]
        simpa [binaryProd_def, q', bin_val] using
          comm_prod_right u' (fun j : Fin n ↦ (bin n q' j).1) hcomm_step
    have hlast_mul := bit_mul_pow_bit (hu_sq (Fin.last n))
      (bin (n + 1) p (Fin.last n)) (bin (n + 1) q (Fin.last n))
    have hr_cast : (val n fun j : Fin n ↦ bin (n + 1) (bitXor (n + 1) p q) j.castSucc) =
        bitXor n p' q' := by
      apply (binEquiv n).injective
      ext j
      simp [p', q']
    calc binaryProd u p * binaryProd u q
        = (binaryProd u' p' * (u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1) *
            (binaryProd u' q' * (u (Fin.last n)) ^ (bin (n + 1) q (Fin.last n)).1) := by
          rw [binaryProd_succ u p, binaryProd_succ u q]
      _ = binaryProd u' p' *
            ((u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1 * binaryProd u' q') *
            (u (Fin.last n)) ^ (bin (n + 1) q (Fin.last n)).1 := by
          simp only [mul_assoc]
      _ = (lam ^ ((bin (n + 1) p (Fin.last n)).1 * ∑ j : Fin n, (bin (n + 1) q j.castSucc).1)) •
            ((binaryProd u' p' * binaryProd u' q') *
              ((u (Fin.last n)) ^ (bin (n + 1) p (Fin.last n)).1 *
                (u (Fin.last n)) ^ (bin (n + 1) q (Fin.last n)).1)) := by
          rw [hcomm_last, mul_smul_comm, smul_mul_assoc]
          simp only [mul_assoc]
      _ = (lam ^ ((bin (n + 1) p (Fin.last n)).1 * ∑ j : Fin n, (bin (n + 1) q j.castSucc).1)) •
            ((hypercomplexMult lam sqSign' p' q' • binaryProd u' (bitXor n p' q')) *
              ((if (bin (n + 1) p (Fin.last n)).1 = 1 ∧ (bin (n + 1) q (Fin.last n)).1 = 1
                then sqSign (Fin.last n) else 1) •
                (u (Fin.last n)) ^ (bin (n + 1) (bitXor (n + 1) p q) (Fin.last n)).1)) := by
          rw [ih, hlast_mul, bin_bitXor]
      _ = hypercomplexMult lam sqSign p q • binaryProd u (bitXor (n + 1) p q) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
          congr 1
          · rw [hypercomplexMult_def, hypercomplexMult_def, Fin.prod_univ_castSucc,
              inversionCount_succ]
            simp only [p', q', sqSign', bin_val, pow_add]
            ring
          · rw [binaryProd_succ u (bitXor (n + 1) p q), hr_cast]

end AuxiliaryLemmas

section MainTheorems

/-- Commutation parameter constraint (`λ = 1` or `λ = -1`) in a hypercomplex algebra of order
`2 ≤ n` over an integral domain `K`. Note that `2 ≤ n` is essential because the condition
`i ≠ j` in `u_comm` is vacuous when `n ≤ 1`. -/
theorem HypercomplexBasis.lam_eq_one_or_neg_one {K A : Type*} [CommRing K] [IsDomain K]
    [Ring A] [Algebra K A] {n : ℕ} (h : HypercomplexBasis K A n) (hn : 2 ≤ n) :
    h.lam = 1 ∨ h.lam = -1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hi_lt : i₀ < i₁ := Nat.zero_lt_one
  let p : Fin (2 ^ n) := bitXor n (unitIndex n i₀) (unitIndex n i₁)
  have hp_inv : inversionCount n (unitIndex n i₀) (unitIndex n i₁) = 0 := by
    rw [inversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨k, l⟩ _ ⟨hlk, hk, hl⟩
    simp only [bin_unitIndex] at hk hl
    have hk0 : k = i₀ := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hk
    have hl1 : l = i₁ := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hl
    subst hk0 hl1
    exact not_lt_of_gt hi_lt hlk
  have hp_mult : hypercomplexMult h.lam h.sqSign (unitIndex n i₀) (unitIndex n i₁) = 1 := by
    rw [hypercomplexMult_def, hp_inv, pow_zero, mul_one]
    refine Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun ⟨hk0, hk1⟩ ↦ ?_
    simp only [bin_unitIndex] at hk0 hk1
    have hki₀ : k = i₀ := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hk0
    have hki₁ : k = i₁ := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hk1
    exact False.elim (hi (hki₀.symm.trans hki₁))
  have hu_basis : h.u i₀ * h.u i₁ = h.stdBasis p := by
    have hmul := binaryProd_mul_binaryProd h.u_sq h.u_comm (unitIndex n i₀) (unitIndex n i₁)
    rw [binaryProd_unitIndex, binaryProd_unitIndex, hp_mult, one_smul, ← h.stdBasis_eq] at hmul
    exact hmul
  have hcomm2 : h.stdBasis p = (h.lam ^ 2) • h.stdBasis p := by
    calc h.stdBasis p
        = h.u i₀ * h.u i₁ := hu_basis.symm
      _ = h.lam • (h.u i₁ * h.u i₀) := h.u_comm i₀ i₁ hi
      _ = h.lam • (h.lam • (h.u i₀ * h.u i₁)) := by rw [h.u_comm i₁ i₀ hi.symm]
      _ = (h.lam ^ 2) • h.stdBasis p := by rw [hu_basis, smul_smul, sq]
  have hcoord := congr_arg (fun x ↦ h.stdBasis.repr x p) hcomm2
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_one] at hcoord
  exact sq_eq_one_iff.mp hcoord.symm

/-- The standard basis of any hypercomplex algebra has multiplier function
`hypercomplexMult h.lam h.sqSign` and index function `bitXor n`. -/
theorem HypercomplexBasis.hasMultIndex_xor {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    {n : ℕ} (h : HypercomplexBasis K A n) :
    HasMultIndex h.stdBasis (hypercomplexMult h.lam h.sqSign) (bitXor n) := by
  intro p q
  rw [h.stdBasis_eq p, h.stdBasis_eq q, h.stdBasis_eq (bitXor n p q)]
  exact binaryProd_mul_binaryProd h.u_sq h.u_comm p q

private lemma mem_pair_iff {K : Type*} {x a b : K} :
    x ∈ ({a, b} : Set K) ↔ x = a ∨ x = b :=
  Iff.rfl

private lemma mem_triple_iff {K : Type*} {x a b c : K} :
    x ∈ ({a, b, c} : Set K) ↔ x = a ∨ x = b ∨ x = c :=
  Iff.rfl

private lemma pow_mem_negOne_one {K : Type*} [CommRing K] {lam : K}
    (hlam : lam = 1 ∨ lam = -1) : ∀ m : ℕ, lam ^ m ∈ ({-1, 1} : Set K)
  | 0 => by simp
  | m + 1 => by
    rcases mem_pair_iff.mp (pow_mem_negOne_one hlam m) with hm | hm <;>
      rcases hlam with rfl | rfl <;> simp [pow_succ, hm]

private lemma prod_mem_negOne_zero_one {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → K)
    (hf : ∀ k : Fin n, f k ∈ ({-1, 0, 1} : Set K)) :
    (∏ k : Fin n, f k) ∈ ({-1, 0, 1} : Set K) := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s _ ih ↦ ?_
  rw [Finset.prod_insert ‹a ∉ s›]
  rcases mem_triple_iff.mp (hf a) with ha | ha | ha <;>
    rcases mem_triple_iff.mp ih with hs | hs | hs <;> simp [ha, hs]

private lemma prod_mem_negOne_one {K : Type*} [CommRing K] {n : ℕ} (f : Fin n → K)
    (hf : ∀ k : Fin n, f k ∈ ({-1, 1} : Set K)) :
    (∏ k : Fin n, f k) ∈ ({-1, 1} : Set K) := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s _ ih ↦ ?_
  rw [Finset.prod_insert ‹a ∉ s›]
  rcases mem_pair_iff.mp (hf a) with ha | ha <;>
    rcases mem_pair_iff.mp ih with hs | hs <;> simp [ha, hs]

/-- When `lam = 1 ∨ lam = -1` and `sqSign i ∈ {-1, 0, 1}`, every standard basis multiplier
`hypercomplexMult lam sqSign p q` belongs to `{-1, 0, 1}`. -/
theorem hypercomplexMult_mem_negOne_zero_one {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {sqSign : Fin n → K}
    (hlam : lam = 1 ∨ lam = -1) (hsq : ∀ i : Fin n, sqSign i ∈ ({-1, 0, 1} : Set K))
    (p q : Fin (2 ^ n)) :
    hypercomplexMult lam sqSign p q ∈ ({-1, 0, 1} : Set K) := by
  rw [hypercomplexMult_def]
  have hprod := prod_mem_negOne_zero_one
    (fun k : Fin n ↦ if (bin n p k).1 = 1 ∧ (bin n q k).1 = 1 then sqSign k else 1)
    fun k ↦ by split_ifs <;> simp [hsq]
  have hpow := pow_mem_negOne_one hlam (inversionCount n p q)
  rcases mem_triple_iff.mp hprod with hp | hp | hp <;>
    rcases mem_pair_iff.mp hpow with hl | hl <;> rw [hp, hl] <;> simp

/-- When `lam = 1 ∨ lam = -1` and `sqSign i ∈ {-1, 1}`, every standard basis multiplier
`hypercomplexMult lam sqSign p q` belongs to `{-1, 1}`. -/
theorem hypercomplexMult_mem_negOne_one {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {sqSign : Fin n → K}
    (hlam : lam = 1 ∨ lam = -1) (hsq : ∀ i : Fin n, sqSign i ∈ ({-1, 1} : Set K))
    (p q : Fin (2 ^ n)) :
    hypercomplexMult lam sqSign p q ∈ ({-1, 1} : Set K) := by
  rw [hypercomplexMult_def]
  have hprod := prod_mem_negOne_one
    (fun k : Fin n ↦ if (bin n p k).1 = 1 ∧ (bin n q k).1 = 1 then sqSign k else 1)
    fun k ↦ by split_ifs <;> simp [hsq]
  have hpow := pow_mem_negOne_one hlam (inversionCount n p q)
  rcases mem_pair_iff.mp hprod with hp | hp <;>
    rcases mem_pair_iff.mp hpow with hl | hl <;> rw [hp, hl] <;> simp

/-- When `lam = 1` and `sqSign i = 1` for all `i`, every standard basis multiplier equals `1`. -/
theorem hypercomplexMult_eq_one {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {sqSign : Fin n → K}
    (hlam : lam = 1) (hsq : ∀ i : Fin n, sqSign i = 1)
    (p q : Fin (2 ^ n)) :
    hypercomplexMult lam sqSign p q = 1 := by
  rw [hypercomplexMult_def, hlam, one_pow, mul_one]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs
  · exact hsq k
  · rfl

private lemma inversionCount_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) (p q : Fin (2 ^ n)) :
    inversionCount n p q = 0 := by
  rw [inversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨k, l⟩ _ ⟨hlk, _, _⟩
  have hk := k.2
  have hl := l.2
  omega

/-- In any hypercomplex algebra over an integral domain `K`, every standard basis multiplier
belongs to `{-1, 0, 1}`. -/
theorem HypercomplexBasis.hypercomplexMult_mem_negOne_zero_one {K A : Type*} [CommRing K]
    [IsDomain K] [Ring A] [Algebra K A] {n : ℕ} (h : HypercomplexBasis K A n)
    (p q : Fin (2 ^ n)) :
    hypercomplexMult h.lam h.sqSign p q ∈ ({-1, 0, 1} : Set K) := by
  by_cases hn : 2 ≤ n
  · exact Papers.arxiv_2509_23369.hypercomplexMult_mem_negOne_zero_one
      (h.lam_eq_one_or_neg_one hn) h.sqSign_mem p q
  · rw [hypercomplexMult_def, inversionCount_eq_zero_of_lt_two (by omega) p q, pow_zero, mul_one]
    exact prod_mem_negOne_zero_one _ fun k ↦ by split_ifs <;> simp [h.sqSign_mem]

/-- In any hypercomplex algebra over an integral domain `K` with `h.sqSign i ∈ {-1, 1}`, every
standard basis multiplier belongs to `{-1, 1}`. -/
theorem HypercomplexBasis.hypercomplexMult_mem_negOne_one {K A : Type*} [CommRing K]
    [IsDomain K] [Ring A] [Algebra K A] {n : ℕ} (h : HypercomplexBasis K A n)
    (hsq : ∀ i : Fin n, h.sqSign i ∈ ({-1, 1} : Set K))
    (p q : Fin (2 ^ n)) :
    hypercomplexMult h.lam h.sqSign p q ∈ ({-1, 1} : Set K) := by
  by_cases hn : 2 ≤ n
  · exact Papers.arxiv_2509_23369.hypercomplexMult_mem_negOne_one
      (h.lam_eq_one_or_neg_one hn) hsq p q
  · rw [hypercomplexMult_def, inversionCount_eq_zero_of_lt_two (by omega) p q, pow_zero, mul_one]
    exact prod_mem_negOne_one _ fun k ↦ by split_ifs <;> simp [hsq]

/-- In a hypercomplex algebra with `h.lam = 1` and `h.sqSign i = 1`, every standard basis
multiplier equals `1`. -/
theorem HypercomplexBasis.hypercomplexMult_eq_one {K A : Type*} [CommRing K]
    [Ring A] [Algebra K A] {n : ℕ} (h : HypercomplexBasis K A n)
    (hlam : h.lam = 1) (hsq : ∀ i : Fin n, h.sqSign i = 1) (p q : Fin (2 ^ n)) :
    hypercomplexMult h.lam h.sqSign p q = 1 :=
  Papers.arxiv_2509_23369.hypercomplexMult_eq_one hlam hsq p q

end MainTheorems

section Model

/-- Canonical `2 ^ n`-dimensional hypercomplex algebra model on `Fin (2 ^ n) → K` with standard
basis multiplication `e_p * e_q = hypercomplexMult lam sqSign p q • e_{bitXor n p q}`. -/
@[ext]
structure ModelHypercomplex (K : Type*) [CommRing K] (n : ℕ) (lam : K) (hlam : lam ^ 2 = 1)
    (sqSign : Fin n → K) where
  /-- Coordinate vector in the standard basis indexed by `Fin (2 ^ n)`. -/
  coeff : Fin (2 ^ n) → K

namespace ModelHypercomplex

section LinearStructure

variable {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K}

instance : Zero (ModelHypercomplex K n lam hlam sqSign) := ⟨⟨0⟩⟩
instance : Add (ModelHypercomplex K n lam hlam sqSign) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩
instance : Neg (ModelHypercomplex K n lam hlam sqSign) := ⟨fun x ↦ ⟨-x.coeff⟩⟩
instance : Sub (ModelHypercomplex K n lam hlam sqSign) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩
instance : SMul ℕ (ModelHypercomplex K n lam hlam sqSign) := ⟨fun c x ↦ ⟨c • x.coeff⟩⟩
instance : SMul ℤ (ModelHypercomplex K n lam hlam sqSign) := ⟨fun c x ↦ ⟨c • x.coeff⟩⟩

instance : AddCommGroup (ModelHypercomplex K n lam hlam sqSign) where
  add_assoc a b c := ModelHypercomplex.ext (add_assoc a.coeff b.coeff c.coeff)
  zero_add a := ModelHypercomplex.ext (zero_add a.coeff)
  add_zero a := ModelHypercomplex.ext (add_zero a.coeff)
  nsmul m a := m • a
  nsmul_zero a := ModelHypercomplex.ext (zero_nsmul a.coeff)
  nsmul_succ m a := ModelHypercomplex.ext (succ_nsmul a.coeff m)
  zsmul m a := m • a
  zsmul_zero' a := ModelHypercomplex.ext (zero_zsmul a.coeff)
  zsmul_succ' m a := ModelHypercomplex.ext (SubNegMonoid.zsmul_succ' m a.coeff)
  zsmul_neg' m a := ModelHypercomplex.ext (SubNegMonoid.zsmul_neg' m a.coeff)
  neg_add_cancel a := ModelHypercomplex.ext (neg_add_cancel a.coeff)
  add_comm a b := ModelHypercomplex.ext (add_comm a.coeff b.coeff)
  sub_eq_add_neg a b := ModelHypercomplex.ext (sub_eq_add_neg a.coeff b.coeff)

@[simp]
theorem coeff_zero (r : Fin (2 ^ n)) : (0 : ModelHypercomplex K n lam hlam sqSign).coeff r = 0 :=
  rfl

@[simp]
theorem coeff_add (x y : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    (x + y).coeff r = x.coeff r + y.coeff r :=
  rfl

/-- Standard basis vector `e_p` of `ModelHypercomplex K n lam hlam sqSign`. -/
@[expose] noncomputable def basisVec (p : Fin (2 ^ n)) : ModelHypercomplex K n lam hlam sqSign :=
  ⟨Pi.single (M := fun _ ↦ K) p 1⟩

@[simp]
theorem coeff_basisVec_same (p : Fin (2 ^ n)) :
    (basisVec p : ModelHypercomplex K n lam hlam sqSign).coeff p = 1 :=
  Pi.single_eq_same (M := fun _ ↦ K) p 1

@[simp]
theorem coeff_basisVec_of_ne {p r : Fin (2 ^ n)} (h : r ≠ p) :
    (basisVec p : ModelHypercomplex K n lam hlam sqSign).coeff r = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ K) h 1

end LinearStructure

section Cocycle

private lemma bit_cocycle_exp (a b c : Fin 2) :
    a.1 * b.1 + (a + b).1 * c.1 = b.1 * c.1 + a.1 * (b + c).1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma inv_cocycle_mod_two {n : ℕ} (p q w : Fin (2 ^ n)) :
    (inversionCount n p q + inversionCount n (bitXor n p q) w) % 2 =
      (inversionCount n q w + inversionCount n p (bitXor n q w)) % 2 := by
  rw [inversionCount_eq_sum p q, inversionCount_eq_sum (bitXor n p q) w,
    inversionCount_eq_sum q w, inversionCount_eq_sum p (bitXor n q w)]
  simp_rw [← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
  have hmod : ∀ s : Finset (Fin n × Fin n), ∀ f g : Fin n × Fin n → ℕ,
      (∀ x ∈ s, f x % 2 = g x % 2) → (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
    intro s f g
    classical
    refine Finset.induction_on s (fun _ ↦ rfl) fun a s' ha ih hfg ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
      hfg a (Finset.mem_insert_self a s'),
      ih (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)), ← Nat.add_mod]
  refine hmod Finset.univ _ _ fun kl _ ↦ ?_
  by_cases hkl : kl.2 < kl.1
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hkl h), bin_bitXor]
    generalize bin n p kl.1 = pk, bin n q kl.1 = qk, bin n q kl.2 = ql, bin n w kl.2 = wl
    fin_cases pk <;> fin_cases qk <;> fin_cases ql <;> fin_cases wl <;> decide
  · simp [hkl]

private lemma pow_eq_of_mod_two_eq {K : Type*} [CommRing K] {lam : K} (hlam : lam ^ 2 = 1)
    {a b : ℕ} (hab : a % 2 = b % 2) : lam ^ a = lam ^ b := by
  have hpow : ∀ m : ℕ, lam ^ m = lam ^ (m % 2) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hlam, one_pow, one_mul]
  rw [hpow a, hpow b, hab]

private lemma hypercomplexMult_cocycle {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} (hlam : lam ^ 2 = 1) (sqSign : Fin n → K) (p q w : Fin (2 ^ n)) :
    hypercomplexMult lam sqSign p q * hypercomplexMult lam sqSign (bitXor n p q) w =
      hypercomplexMult lam sqSign q w * hypercomplexMult lam sqSign p (bitXor n q w) := by
  rw [hypercomplexMult_def, hypercomplexMult_def, hypercomplexMult_def, hypercomplexMult_def,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← pow_add,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← pow_add]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [bin_bitXor]
    have h := bit_cocycle_exp (bin n p k) (bin n q k) (bin n w k)
    generalize bin n p k = pk, bin n q k = qk, bin n w k = wk at h ⊢
    fin_cases pk <;> fin_cases qk <;> fin_cases wk <;> simp [mul_comm]
  · exact pow_eq_of_mod_two_eq hlam (inv_cocycle_mod_two p q w)

end Cocycle

section RingStructure

/-- Coordinate vector of the hypercomplex product `x * y` in `ModelHypercomplex`. -/
@[expose] def mulCoeff {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x y : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) : K :=
  ∑ p : Fin (2 ^ n),
    x.coeff p * y.coeff (bitXor n p r) * hypercomplexMult lam sqSign p (bitXor n p r)

theorem mulCoeff_def {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x y : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff x y r =
      ∑ p : Fin (2 ^ n),
        x.coeff p * y.coeff (bitXor n p r) * hypercomplexMult lam sqSign p (bitXor n p r) :=
  rfl

theorem mulCoeff_one_left {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff (basisVec 0) x r = x.coeff r := by
  unfold mulCoeff
  rw [Finset.sum_eq_single 0]
  · simp [hypercomplexMult_def, inversionCount_def]
  · intro p _ hp
    simp [coeff_basisVec_of_ne hp]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

theorem mulCoeff_one_right {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff x (basisVec 0) r = x.coeff r := by
  unfold mulCoeff
  rw [Finset.sum_eq_single r]
  · simp [hypercomplexMult_def, inversionCount_def]
  · intro p _ hp
    have hne : bitXor n p r ≠ 0 := by
      intro h0
      have hp' := congr_arg (fun z ↦ bitXor n z r) h0
      rw [bitXor_cancel_right, zero_bitXor] at hp'
      exact hp hp'
    simp [coeff_basisVec_of_ne hne]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

theorem mulCoeff_assoc {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x y z : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff ⟨mulCoeff x y⟩ z r = mulCoeff x ⟨mulCoeff y z⟩ r := by
  unfold mulCoeff
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  apply Finset.sum_nbij' (M := K) (fun u ↦ bitXor n p u) (fun q ↦ bitXor n p q)
  · intro _ _
    exact Finset.mem_univ _
  · intro _ _
    exact Finset.mem_univ _
  · intro u _
    exact bitXor_cancel_left n p u
  · intro q _
    exact bitXor_cancel_left n p q
  intro u _
  have hxor : bitXor n (bitXor n p u) (bitXor n p r) = bitXor n u r := by
    rw [bitXor_comm n p u, bitXor_assoc, bitXor_cancel_left]
  rw [hxor]
  have hcoc := hypercomplexMult_cocycle hlam sqSign p (bitXor n p u) (bitXor n u r)
  have hxor2 : bitXor n (bitXor n p u) (bitXor n u r) = bitXor n p r := by
    rw [← bitXor_assoc, bitXor_cancel_right]
  rw [hxor2, bitXor_cancel_left] at hcoc
  calc x.coeff p * y.coeff (bitXor n p u) *
          hypercomplexMult lam sqSign p (bitXor n p u) * z.coeff (bitXor n u r) *
          hypercomplexMult lam sqSign u (bitXor n u r)
      = x.coeff p * y.coeff (bitXor n p u) * z.coeff (bitXor n u r) *
          (hypercomplexMult lam sqSign p (bitXor n p u) *
            hypercomplexMult lam sqSign u (bitXor n u r)) := by ring
    _ = x.coeff p * y.coeff (bitXor n p u) * z.coeff (bitXor n u r) *
          (hypercomplexMult lam sqSign (bitXor n p u) (bitXor n u r) *
            hypercomplexMult lam sqSign p (bitXor n p r)) := by rw [hcoc]
    _ = x.coeff p * (y.coeff (bitXor n p u) * z.coeff (bitXor n u r) *
          hypercomplexMult lam sqSign (bitXor n p u) (bitXor n u r)) *
          hypercomplexMult lam sqSign p (bitXor n p r) := by ring

theorem mulCoeff_add_left {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x y z : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff x (y + z) r = mulCoeff x y r + mulCoeff x z r := by
  unfold mulCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [coeff_add]
  ring

theorem mulCoeff_add_right {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x y z : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff (x + y) z r = mulCoeff x z r + mulCoeff y z r := by
  unfold mulCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [coeff_add]
  ring

theorem mulCoeff_zero_left {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff 0 x r = 0 := by
  unfold mulCoeff
  simp

theorem mulCoeff_zero_right {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (x : ModelHypercomplex K n lam hlam sqSign) (r : Fin (2 ^ n)) :
    mulCoeff x 0 r = 0 := by
  unfold mulCoeff
  simp

noncomputable instance instRing {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} :
    Ring (ModelHypercomplex K n lam hlam sqSign) where
  toAddCommGroup := inferInstance
  one := basisVec 0
  mul x y := ⟨mulCoeff x y⟩
  one_mul x := ModelHypercomplex.ext (funext (mulCoeff_one_left x))
  mul_one x := ModelHypercomplex.ext (funext (mulCoeff_one_right x))
  mul_assoc x y z := ModelHypercomplex.ext (funext (mulCoeff_assoc x y z))
  left_distrib x y z := ModelHypercomplex.ext (funext (mulCoeff_add_left x y z))
  right_distrib x y z := ModelHypercomplex.ext (funext (mulCoeff_add_right x y z))
  zero_mul x := ModelHypercomplex.ext (funext (mulCoeff_zero_left x))
  mul_zero x := ModelHypercomplex.ext (funext (mulCoeff_zero_right x))

noncomputable instance instAlgebra {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} :
    Algebra K (ModelHypercomplex K n lam hlam sqSign) where
  smul c x := ⟨c • x.coeff⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨c • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩
      map_one' := by
        ext r
        change (1 : K) * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r =
          (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r
        ring
      map_mul' := fun c d ↦ by
        ext r
        change (c * d) * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r =
          mulCoeff ⟨c • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩
            ⟨d • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩ r
        unfold mulCoeff
        rw [Finset.sum_eq_single 0]
        · by_cases hr : r = 0
          · subst hr
            simp [hypercomplexMult_def, inversionCount_def]
          · simp [coeff_basisVec_of_ne hr]
        · intro p _ hp
          simp [coeff_basisVec_of_ne hp]
        · intro h0
          exact False.elim (h0 (Finset.mem_univ 0))
      map_zero' := by
        ext r
        change (0 : K) * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r = 0
        ring
      map_add' := fun c d ↦ by
        ext r
        change (c + d) * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r =
          c * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r +
            d * (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff r
        ring }
  commutes' := fun c x ↦ by
    ext r
    change mulCoeff ⟨c • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩ x r =
      mulCoeff x ⟨c • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩ r
    unfold mulCoeff
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single r]
    · simp [hypercomplexMult_def, inversionCount_def, mul_comm]
    · intro p _ hp
      have hne : bitXor n p r ≠ 0 := by
        intro h0
        have hp' := congr_arg (fun z ↦ bitXor n z r) h0
        rw [bitXor_cancel_right, zero_bitXor] at hp'
        exact hp hp'
      simp [coeff_basisVec_of_ne hne]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
    · intro p _ hp
      simp [coeff_basisVec_of_ne hp]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  smul_def' := fun c x ↦ by
    ext r
    change c * x.coeff r =
      mulCoeff ⟨c • (basisVec 0 : ModelHypercomplex K n lam hlam sqSign).coeff⟩ x r
    unfold mulCoeff
    rw [Finset.sum_eq_single 0]
    · simp [hypercomplexMult_def, inversionCount_def]
    · intro p _ hp
      simp [coeff_basisVec_of_ne hp]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))

@[simp]
theorem coeff_smul {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (c : K) (x : ModelHypercomplex K n lam hlam sqSign)
    (r : Fin (2 ^ n)) :
    (c • x).coeff r = c * x.coeff r :=
  rfl

/-- Coordinate `K`-linear equivalence
`ModelHypercomplex K n lam hlam sqSign ≃ₗ[K] (Fin (2 ^ n) →₀ K)`. -/
noncomputable def reprLinearEquiv {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} :
    ModelHypercomplex K n lam hlam sqSign ≃ₗ[K] (Fin (2 ^ n) →₀ K) where
  toFun x := Finsupp.equivFunOnFinite.symm x.coeff
  invFun f := ⟨Finsupp.equivFunOnFinite f⟩
  map_add' _ _ := by ext; rfl
  map_smul' c x := by
    ext r
    simp
  left_inv _ := rfl
  right_inv f := Finsupp.equivFunOnFinite.symm_apply_apply f

/-- Standard `K`-basis `{e_p}_{p ∈ Fin (2 ^ n)}` of `ModelHypercomplex K n lam hlam sqSign`. -/
noncomputable def stdBasis (K : Type*) [CommRing K] (n : ℕ) (lam : K) (hlam : lam ^ 2 = 1)
    (sqSign : Fin n → K) :
    Module.Basis (Fin (2 ^ n)) K (ModelHypercomplex K n lam hlam sqSign) :=
  Module.Basis.ofRepr reprLinearEquiv

@[simp]
theorem stdBasis_apply {K : Type*} [CommRing K] {n : ℕ} {lam : K} {hlam : lam ^ 2 = 1}
    {sqSign : Fin n → K} (p : Fin (2 ^ n)) :
    stdBasis K n lam hlam sqSign p = basisVec p := by
  apply reprLinearEquiv.injective
  ext r
  have h : (stdBasis K n lam hlam sqSign).repr (stdBasis K n lam hlam sqSign p) =
      Finsupp.single p 1 :=
    Module.Basis.repr_self _ _
  have h' : (reprLinearEquiv (stdBasis K n lam hlam sqSign p)) r = (Finsupp.single p 1) r :=
    congr_arg (fun f : Fin (2 ^ n) →₀ K ↦ f r) h
  rw [h']
  have hsymm :
      (Finsupp.equivFunOnFinite.symm
        (basisVec (lam := lam) (hlam := hlam) (sqSign := sqSign) p).coeff) r =
        (basisVec (lam := lam) (hlam := hlam) (sqSign := sqSign) p).coeff r :=
    congr_fun
      (Finsupp.equivFunOnFinite.apply_symm_apply
        (basisVec (lam := lam) (hlam := hlam) (sqSign := sqSign) p).coeff) r
  change (Finsupp.single p (1 : K)) r =
    (Finsupp.equivFunOnFinite.symm
      (basisVec (lam := lam) (hlam := hlam) (sqSign := sqSign) p).coeff) r
  rw [hsymm]
  by_cases hrp : r = p
  · subst hrp
    simp
  · simp [Ne.symm hrp, coeff_basisVec_of_ne hrp]

theorem basisVec_mul_basisVec {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} (p q : Fin (2 ^ n)) :
    basisVec p * basisVec q =
      hypercomplexMult lam sqSign p q • (basisVec (bitXor n p q) :
        ModelHypercomplex K n lam hlam sqSign) := by
  ext r
  change mulCoeff (basisVec p) (basisVec q) r =
    (hypercomplexMult lam sqSign p q • (basisVec (bitXor n p q) :
      ModelHypercomplex K n lam hlam sqSign)).coeff r
  unfold mulCoeff
  rw [Finset.sum_eq_single p]
  · simp only [coeff_basisVec_same, one_mul, coeff_smul]
    by_cases hr : bitXor n p q = r
    · subst hr
      simp
    · have hq : bitXor n p r ≠ q := by
        intro h
        apply hr
        rw [← h, bitXor_cancel_left]
      simp [coeff_basisVec_of_ne (Ne.symm hr), coeff_basisVec_of_ne hq]
  · intro a _ ha
    simp [coeff_basisVec_of_ne ha]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

theorem basisVec_u_sq {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} (i : Fin n) :
    (basisVec (unitIndex n i) : ModelHypercomplex K n lam hlam sqSign) *
      basisVec (unitIndex n i) = algebraMap K _ (sqSign i) := by
  rw [basisVec_mul_basisVec, bitXor_self, hypercomplexMult_def]
  have hprod_i : (∏ j : Fin n,
      if (bin n (unitIndex n i) j).1 = 1 ∧ (bin n (unitIndex n i) j).1 = 1
      then sqSign j else 1) = sqSign i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hinv_i : inversionCount n (unitIndex n i) (unitIndex n i) = 0 := by
    rw [inversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨hba, ha, hb⟩
    simp only [bin_unitIndex] at ha hb
    have hai : a = i := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at ha
    have hbi : b = i := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hb
    subst hai hbi
    exact lt_irrefl _ hba
  rw [hprod_i, hinv_i, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one]
  rfl

theorem basisVec_u_comm {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} (i j : Fin n) (hij : i ≠ j) :
    (basisVec (unitIndex n i) : ModelHypercomplex K n lam hlam sqSign) *
      basisVec (unitIndex n j) =
      lam • (basisVec (unitIndex n j) * basisVec (unitIndex n i)) := by
  rw [basisVec_mul_basisVec, basisVec_mul_basisVec, bitXor_comm n (unitIndex n j),
    smul_smul, hypercomplexMult_def, hypercomplexMult_def]
  have hprod_zero : ∀ a b : Fin n, a ≠ b →
      (∏ r : Fin n, if (bin n (unitIndex n a) r).1 = 1 ∧ (bin n (unitIndex n b) r).1 = 1
        then sqSign r else 1) = 1 := by
    intro a b hab
    refine Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hra, hrb⟩ ↦ ?_
    simp only [bin_unitIndex] at hra hrb
    have hra' : r = a := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hra
    have hrb' : r = b := by
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hrb
    exact False.elim (hab (hra'.symm.trans hrb'))
  have hinv_pair : ∀ a b : Fin n, a ≠ b →
      inversionCount n (unitIndex n a) (unitIndex n b) = if b < a then 1 else 0 := by
    intro a b hab
    rw [inversionCount_eq_sum, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · by_cases hba : b < a <;> simp [hba]
      · intro s _ hsb
        simp [Pi.single_eq_of_ne hsb]
      · intro hb
        exact False.elim (hb (Finset.mem_univ b))
    · intro r _ hra
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Pi.single_eq_of_ne hra]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  rw [hprod_zero i j hij, hprod_zero j i hij.symm, hinv_pair i j hij, hinv_pair j i hij.symm]
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · have hnot : ¬ j < i := not_lt_of_gt hij_lt
    simp [hnot, hij_lt, ← sq, hlam]
  · exact False.elim (hij rfl)
  · have hnot : ¬ i < j := not_lt_of_gt hji_lt
    simp [hji_lt, hnot]

theorem basisVec_eq_binaryProd {K : Type*} [CommRing K] {n : ℕ}
    {lam : K} {hlam : lam ^ 2 = 1} {sqSign : Fin n → K} :
    ∀ (m : ℕ) (p : Fin (2 ^ n)), p.1 = m →
      (basisVec p : ModelHypercomplex K n lam hlam sqSign) =
        binaryProd (fun k : Fin n ↦ basisVec (unitIndex n k)) p := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp
    by_cases hm : m = 0
    · subst hm
      have hp0 : p = 0 := Fin.ext hp
      subst hp0
      rw [binaryProd_zero]
      rfl
    · have hp_pos : 0 < p.1 := by omega
      have hex : ∃ k : Fin n, (bin n p k).1 = 1 := by
        by_contra hall
        push Not at hall
        have hp0 : p = 0 := by
          apply (binEquiv n).injective
          ext k
          have hklt : (bin n p k).1 < 2 := (bin n p k).2
          have hk0 : bin n p k = 0 := by
            ext
            have := hall k
            omega
          simp [hk0]
        subst hp0
        exact absurd hp_pos (lt_irrefl 0)
      let k := Finset.min' (Finset.univ.filter fun j : Fin n ↦ (bin n p j).1 = 1)
        (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      have hk_mem : k ∈ Finset.univ.filter fun j : Fin n ↦ (bin n p j).1 = 1 :=
        Finset.min'_mem _ _
      have hk_bit : (bin n p k).1 = 1 := (Finset.mem_filter.mp hk_mem).2
      have hk_min : ∀ j : Fin n, (bin n p j).1 = 1 → k ≤ j :=
        fun j hj ↦ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      let q : Fin (2 ^ n) := bitXor n (unitIndex n k) p
      have hq_bits : ∀ j : Fin n, (bin n q j).1 = if j = k then 0 else (bin n p j).1 := by
        intro j
        simp only [q, bin_bitXor, bin_unitIndex]
        by_cases hjk : j = k
        · rw [hjk, Pi.single_eq_same]
          have h1 : bin n p k = 1 := by
            ext
            exact hk_bit
          simp [h1]
        · simp [hjk]
      have hq_lt : q.1 < p.1 := by
        have hsum : ∀ (r : Fin (2 ^ n)), r.1 = ∑ j : Fin n, (bin n r j).1 * 2 ^ j.1 :=
          fun r ↦ ((val_apply n (bin n r)).symm.trans (congr_arg Fin.val (val_bin n r))).symm
        rw [hsum q, hsum p]
        refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
        · intro j _
          rw [hq_bits j]
          split_ifs
          · simp
          · exact le_rfl
        · rw [hq_bits k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hk_bit, one_mul, zero_mul]
          exact Nat.two_pow_pos k.1
      have hmult_kq : hypercomplexMult lam sqSign (unitIndex n k) q = 1 := by
        rw [hypercomplexMult_def]
        have hprod1 : (∏ j : Fin n,
            if (bin n (unitIndex n k) j).1 = 1 ∧ (bin n q j).1 = 1 then sqSign j else 1) = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ ?_
          simp only [bin_unitIndex] at h1
          have hjk : j = k := by
            by_contra hne
            simp [Pi.single_eq_of_ne hne] at h1
          rw [hjk, hq_bits k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h2
          exact absurd h2 (by decide)
        have hinv0 : inversionCount n (unitIndex n k) q = 0 := by
          rw [inversionCount_eq_sum, Finset.sum_eq_single k]
          · refine Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hbk : b < k
            · have hne : b ≠ k := ne_of_lt hbk
              have hq0 : (bin n p b).1 = 0 := by
                have hb2 := (bin n p b).2
                have hnot1 : (bin n p b).1 ≠ 1 := fun h1 ↦ not_lt_of_ge (hk_min b h1) hbk
                omega
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbk h), hq_bits b,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hq0, mul_zero]
            · simp [hbk]
          · intro a _ hak
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [Pi.single_eq_of_ne hak]
          · intro hk'
            exact False.elim (hk' (Finset.mem_univ k))
        rw [hprod1, hinv0, pow_zero, mul_one]
      have hp_eq : bitXor n (unitIndex n k) q = p := bitXor_cancel_left n (unitIndex n k) p
      have hbasis_step : (basisVec p : ModelHypercomplex K n lam hlam sqSign) =
          basisVec (unitIndex n k) * basisVec q := by
        rw [basisVec_mul_basisVec, hmult_kq, one_smul, hp_eq]
      have hbin_step : binaryProd (fun i : Fin n ↦ (basisVec (unitIndex n i) :
          ModelHypercomplex K n lam hlam sqSign)) p =
          basisVec (unitIndex n k) *
            binaryProd (fun i : Fin n ↦ basisVec (unitIndex n i)) q := by
        have hmul := binaryProd_mul_binaryProd
          (basisVec_u_sq (lam := lam) (hlam := hlam) (sqSign := sqSign))
          (basisVec_u_comm (lam := lam) (hlam := hlam) (sqSign := sqSign)) (unitIndex n k) q
        rw [binaryProd_unitIndex, hmult_kq, one_smul, hp_eq] at hmul
        exact hmul.symm
      rw [hbasis_step, hbin_step, ih q.1 (hp ▸ hq_lt) q rfl]

/-- Endows `ModelHypercomplex K n lam hlam sqSign` with a `HypercomplexBasis` for any `n`, any
`lam` with `hlam : lam ^ 2 = 1`, and any `sqSign : Fin n → {-1, 0, 1}`. -/
@[expose] noncomputable def hypercomplexBasis {K : Type*} [CommRing K] (n : ℕ)
    (lam : K) (hlam : lam ^ 2 = 1) (sqSign : Fin n → K)
    (hsq : ∀ i : Fin n, sqSign i ∈ ({-1, 0, 1} : Set K)) :
    HypercomplexBasis K (ModelHypercomplex K n lam hlam sqSign) n where
  u := fun k : Fin n ↦ basisVec (unitIndex n k)
  lam := lam
  sqSign := sqSign
  sqSign_mem := hsq
  u_sq := basisVec_u_sq
  u_comm := basisVec_u_comm
  stdBasis := stdBasis K n lam hlam sqSign
  stdBasis_eq := fun p ↦ by
    rw [stdBasis_apply]
    exact basisVec_eq_binaryProd (lam := lam) (hlam := hlam) (sqSign := sqSign) p.1 p rfl

end RingStructure

end ModelHypercomplex

end Model

section Counterexamples

/-- Counterexample showing that `2 ≤ n` in `HypercomplexBasis.lam_eq_one_or_neg_one`
(Proposition 5, `main.tex:345-354`) is essential: at `n = 1`, the condition
`∀ i j, i ≠ j → u i * u j = lam • (u j * u i)` holds vacuously for any scalar `lam : K`,
including `lam = 0 ∉ {1, -1}`. -/
theorem lam_eq_one_or_neg_one_counterexample_one :
    ∃ h : HypercomplexBasis ℤ (ModelHypercomplex ℤ 1 1 (one_pow 2) (fun _ ↦ (-1 : ℤ))) 1,
      h.lam ≠ 1 ∧ h.lam ≠ -1 := by
  let h₁ := ModelHypercomplex.hypercomplexBasis 1 (1 : ℤ) (one_pow 2) (fun _ ↦ (-1 : ℤ))
    (fun _ ↦ Or.inl rfl)
  let h : HypercomplexBasis ℤ (ModelHypercomplex ℤ 1 1 (one_pow 2) (fun _ ↦ (-1 : ℤ))) 1 :=
    { u := h₁.u
      lam := 0
      sqSign := h₁.sqSign
      sqSign_mem := h₁.sqSign_mem
      u_sq := h₁.u_sq
      u_comm := fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
      stdBasis := h₁.stdBasis
      stdBasis_eq := h₁.stdBasis_eq }
  refine ⟨h, by decide, by decide⟩

end Counterexamples

end Papers.arxiv_2509_23369
