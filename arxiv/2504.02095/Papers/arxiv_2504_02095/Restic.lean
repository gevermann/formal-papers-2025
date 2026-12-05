module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Colin Percival, Yan X Zhang,
   "Chunking Attacks on File Backup Services using Content-Defined Chunking", arXiv:2504.02095,
   https://arxiv.org/abs/2504.02095. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restic (Rabin Fingerprint) Parameter Extraction Attacks

Formalizes Section 3.3 of `arXiv:2504.02095` (*Chunking Attacks on File Backup Services using
Content-Defined Chunking* by Boris Alexeev, Colin Percival, and Yan X Zhang): the Restic 64-byte
(`512`-bit) Rabin fingerprint over `GF(2)[X]` modulo a hidden irreducible degree-`53` polynomial
`P(X)`, Attack 5 (linear-algebra elimination solving for the low `21` bits of `P(X)`), and
Attack 6 (remainder guessing and GCD with `X^{2^{53}} + X`), including the exact finite-field
irreducible polynomial count
`(2^d - 2) / d` for prime `d`, the expected number of degree-`d` irreducible factors
`(2^d - 2) / (d · 2^d)`, the `< 1 / (2 d²)` multi-factor bound, and the exact `2⁻²¹`
false-positive probability.

## Main definitions

- `Papers.arxiv_2504_02095.bytesToBits` and `Papers.arxiv_2504_02095.bitsToPoly`:
  64-byte (`512`-bit) big-endian encoding into `GF(2)[X]` (`main.tex:349,359`).
- `Papers.arxiv_2504_02095.IsResticClash`: Rabin fingerprint clash predicate
  `∀ j < 21, (A % P).coeff j = 0` (`main.tex:351,360`).
- `Papers.arxiv_2504_02095.resticCandidateRemainders`: The `2³²`-element set of candidate
  remainders `R(X)` of degree `< 53` with `21` low zero bits (`main.tex:388`).
- `Papers.arxiv_2504_02095.irredPolysZMod2` and `Papers.arxiv_2504_02095.irredDivisors`:
  Irreducible polynomials of degree `d` over `GF(2)` and those dividing a given polynomial.

## Main results

- `Papers.arxiv_2504_02095.isResticClash_linear_comb`: `GF(2)`-linear combinations of Restic
  clashes remain Restic clashes (`main.tex:370`).
- `Papers.arxiv_2504_02095.restic_attack5_exists_low_degree`: From `459` clashes of degree
  `≤ 511`, rank-nullity guarantees a nonzero linear combination `A'` of degree `≤ 53`
  (`main.tex:368-371`).
- `Papers.arxiv_2504_02095.restic_attack5_recover_low_bits`: If `A'.natDegree = 53`, then
  `A' / P = 1` and `P.coeff j = A'.coeff j` for all `j < 21` (`main.tex:372-373`).
- `Papers.arxiv_2504_02095.restic_attack5_remaining_candidates_card`: Using irreducibility
  (`P.eval 1 = 1`), fixing the low `21` bits leaves at most `2³¹` candidates (`main.tex:374`).
- `Papers.arxiv_2504_02095.ncard_irredPolysZMod2_prime`: For prime `d`, there are exactly
  `(2^d - 2) / d` irreducible polynomials of degree `d` over `GF(2)` (`main.tex:398`), together
  with `Papers.arxiv_2504_02095.not_dvd_irred_formula_four` showing the formula requires `d`
  prime.
- `Papers.arxiv_2504_02095.restic_attack6_gcd_dvd`: Attack 6 completeness (`P ∣ gcd(S - R₀,
  X^{2^{53}} + X)`) and repeated-squaring GCD reduction (`main.tex:383-395`).
- `Papers.arxiv_2504_02095.expected_irred_divisors_eq`,
  `Papers.arxiv_2504_02095.prob_two_irred_divisors_lt`, and
  `Papers.arxiv_2504_02095.restic_false_positive_prob`: Exact probabilistic analysis of
  Attack 6 (`main.tex:398`).
-/

public section

namespace Papers.arxiv_2504_02095

open Polynomial

/-- Degree of Restic's hidden irreducible modulus polynomial `P(X) ∈ GF(2)[X]` (`main.tex:356`). -/
def resticDegree : ℕ := 53

/-- Window size in bits for Restic's Rabin fingerprint (`64 · 8 = 512` bits; `main.tex:337,349`). -/
def resticWindowBits : ℕ := 512

/-- Number of trailing zero bits required in the remainder `R(X)` for a Restic clash
(`21`; `main.tex:337,351`). -/
def resticZeroBits : ℕ := 21

/-- Converts a 64-byte window `Fin 64 → Fin 256` into `512` bits `Fin 512 → ZMod 2` in big-endian
bit order within each byte (`main.tex:349`). -/
def bytesToBits (B : Fin 64 → Fin 256) : Fin 512 → ZMod 2 :=
  fun i ↦ (((B ⟨i.val / 8, by omega⟩).val / 2 ^ (7 - i.val % 8)) % 2 : ℕ)

/-- Big-endian polynomial encoding `∑_{i=0}^{n-1} b_i X^{n - 1 - i} ∈ GF(2)[X]` matching
`main.tex:349,359` (`n = 512`). -/
noncomputable def bitsToPoly {n : ℕ} (b : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (b i) * X ^ (n - 1 - i.val)

/-- Little-endian polynomial encoding `∑_{i=0}^{n-1} c_i X^i ∈ GF(2)[X]` of degree `< n`. -/
noncomputable def coeffPoly {n : ℕ} (c : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (c i) * X ^ i.val

/-- Coefficients of `coeffPoly c`. -/
theorem coeffPoly_coeff {n : ℕ} (c : Fin n → ZMod 2) (k : ℕ) :
    (coeffPoly c).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  unfold coeffPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hne
      have hne' : k ≠ i.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.val := by omega
    simp [hne]

/-- `coeffPoly` is injective. -/
theorem coeffPoly_injective (n : ℕ) : Function.Injective (@coeffPoly n) := by
  intro c₁ c₂ h
  ext i
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff i.val) h
  simpa [coeffPoly_coeff, i.isLt] using hc

/-- Every polynomial `coeffPoly c` has `degree < n`. -/
theorem coeffPoly_degree_lt {n : ℕ} (c : Fin n → ZMod 2) :
    (coeffPoly c).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeffPoly_coeff]
  have hnot : ¬ k < n := by omega
  simp [hnot]

/-- Every polynomial `coeffPoly c` has `natDegree < n` when `0 < n`. -/
theorem coeffPoly_natDegree_lt {n : ℕ} (hn : 0 < n) (c : Fin n → ZMod 2) :
    (coeffPoly c).natDegree < n := by
  by_cases h0 : coeffPoly c = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hn
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (coeffPoly_degree_lt c)

/-- Every polynomial of `degree < n` equals `coeffPoly` of its first `n` coefficients. -/
theorem coeffPoly_of_degree_lt {n : ℕ} {f : (ZMod 2)[X]} (hf : f.degree < n) :
    coeffPoly (fun i : Fin n ↦ f.coeff i.val) = f := by
  ext k
  rw [coeffPoly_coeff]
  by_cases hk : k < n
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    exact ((Polynomial.degree_lt_iff_coeff_zero f n).mp hf k (by omega)).symm

/-- `bitsToPoly b` equals `coeffPoly (b ∘ Fin.rev)`. -/
theorem bitsToPoly_eq_coeffPoly_rev {n : ℕ} (b : Fin n → ZMod 2) :
    bitsToPoly b = coeffPoly (b ∘ Fin.rev) := by
  unfold bitsToPoly coeffPoly
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

/-- Every 512-bit Restic window polynomial has `natDegree ≤ 511` (`main.tex:369`). -/
theorem bitsToPoly_natDegree_le {n : ℕ} (hn : 0 < n) (b : Fin n → ZMod 2) :
    (bitsToPoly b).natDegree ≤ n - 1 := by
  rw [bitsToPoly_eq_coeffPoly_rev]
  have hlt := coeffPoly_natDegree_lt hn (b ∘ Fin.rev)
  omega

/-- Every nonzero polynomial in `(ZMod 2)[X]` is monic. -/
theorem monic_of_ne_zero_zmod2 {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  change f.leadingCoeff = 1
  generalize f.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact (hlc rfl).elim
  · rfl

/-- Over `GF(2)[X]`, addition and subtraction coincide. -/
theorem poly_zmod2_sub_eq_add (f g : (ZMod 2)[X]) : f - g = f + g := by
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
  generalize f.coeff k = a
  generalize g.coeff k = b
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem natDegree_eq_of_associated {p q : (ZMod 2)[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  rcases h with ⟨u, rfl⟩
  by_cases hp : p = 0
  · simp [hp]
  · have hu0 : (u : (ZMod 2)[X]) ≠ 0 := u.ne_zero
    have hudeg : (u : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.natDegree_mul hp hu0, hudeg, add_zero]

private theorem eq_of_associated_zmod2 {p q : (ZMod 2)[X]} (h : Associated p q) : p = q := by
  rcases h with ⟨u, rfl⟩
  have hu0 : (u : (ZMod 2)[X]) ≠ 0 := u.ne_zero
  have hudeg : (u : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
  have hu_one : (u : (ZMod 2)[X]) = 1 := by
    have hmon := monic_of_ne_zero_zmod2 hu0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hudeg]
    have hlc : (u : (ZMod 2)[X]).coeff 0 = 1 := by rw [← hudeg]; exact hmon
    rw [hlc, map_one]
  rw [hu_one, mul_one]

private theorem poly_mul_add_mod {P Q R : (ZMod 2)[X]} (hP : P ≠ 0) (hR : R.degree < P.degree) :
    (P * Q + R) % P = R := by
  have hdiv : P * ((P * Q + R) / P) + (P * Q + R) % P = P * Q + R :=
    EuclideanDomain.div_add_mod (P * Q + R) P
  have hdiff : P * ((P * Q + R) / P - Q) = R - (P * Q + R) % P := by
    linear_combination hdiv
  have hmod_lt : ((P * Q + R) % P).degree < P.degree := Polynomial.degree_mod_lt _ hP
  have hzero : R - (P * Q + R) % P = 0 := by
    by_contra hne
    have hlt : (R - (P * Q + R) % P).degree < P.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hR hmod_lt)
    have hdvd : P ∣ R - (P * Q + R) % P := ⟨(P * Q + R) / P - Q, hdiff.symm⟩
    have hle : P.degree ≤ (R - (P * Q + R) % P).degree := Polynomial.degree_le_of_dvd hdvd hne
    exact not_lt_of_ge hle hlt
  exact (sub_eq_zero.mp hzero).symm

/-- Restic clash predicate (`main.tex:351,360`): polynomial `A` clashes under secret modulus `P`
iff the lowest `21` coefficients of `A % P` vanish. -/
def IsResticClash (P A : (ZMod 2)[X]) : Prop :=
  ∀ j : ℕ, j < resticZeroBits → (A % P).coeff j = 0

/-- Equivalently, `A` is a Restic clash iff `X²¹ ∣ (A % P)` in `GF(2)[X]`. -/
theorem isResticClash_iff_X_pow_dvd (P A : (ZMod 2)[X]) :
    IsResticClash P A ↔ X ^ resticZeroBits ∣ A % P := by
  unfold IsResticClash
  rw [Polynomial.X_pow_dvd_iff]

/-! ### Attack 5: Solving for `R(X)` via Linear Algebra -/

/-- Linearity of Restic clashes (`main.tex:370`): any `GF(2)`-linear combination of Restic clashes
for `P` is again a Restic clash for `P`. -/
theorem isResticClash_linear_comb {m : ℕ} {P : (ZMod 2)[X]} {A : Fin m → (ZMod 2)[X]}
    (hA : ∀ i : Fin m, IsResticClash P (A i)) (c : Fin m → ZMod 2) :
    IsResticClash P (∑ i : Fin m, C (c i) * A i) := by
  rw [isResticClash_iff_X_pow_dvd]
  by_cases hP : P = 0
  · subst hP
    have hA' : ∀ i : Fin m, X ^ resticZeroBits ∣ A i := fun i ↦ by
      simpa using (isResticClash_iff_X_pow_dvd 0 (A i)).mp (hA i)
    simp only [EuclideanDomain.mod_zero]
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hA' i) _
  · have hsplit : (∑ i : Fin m, C (c i) * A i) =
        P * (∑ i : Fin m, C (c i) * (A i / P)) + ∑ i : Fin m, C (c i) * (A i % P) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv := EuclideanDomain.div_add_mod (A i) P
      calc C (c i) * A i = C (c i) * (P * (A i / P) + A i % P) := by rw [hdiv]
        _ = P * (C (c i) * (A i / P)) + C (c i) * (A i % P) := by ring
    have hdeg_lt : (∑ i : Fin m, C (c i) * (A i % P)).degree < P.degree := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hP))]
      intro i _
      rcases zmod2_cases (c i) with h0 | h1
      · rw [h0, map_zero, zero_mul, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hP)
      · rw [h1, map_one, one_mul]
        exact Polynomial.degree_mod_lt (A i) hP
    rw [hsplit, poly_mul_add_mod hP hdeg_lt]
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_mul_of_dvd_right ((isResticClash_iff_X_pow_dvd P (A i)).mp (hA i)) _

/-- Existence of a low-degree combination in Attack 5 (`main.tex:368-371`): given `459` Restic
clashes `A_i` of degree `< 512`, there exists a nonzero vector `c : Fin 459 → ZMod 2` such that
`A' = ∑ i, C (c i) * A_i` cancels all `458` high-degree terms (`deg 54, ..., 511`), leaving
`A'.natDegree ≤ 53` and `IsResticClash P A'`. -/
theorem restic_attack5_exists_low_degree {P : (ZMod 2)[X]}
    (A : Fin 459 → (ZMod 2)[X])
    (hdeg : ∀ i : Fin 459, (A i).degree < (512 : ℕ))
    (hclash : ∀ i : Fin 459, IsResticClash P (A i)) :
    ∃ c : Fin 459 → ZMod 2, c ≠ 0 ∧
      (∑ i : Fin 459, C (c i) * A i).natDegree ≤ 53 ∧
      IsResticClash P (∑ i : Fin 459, C (c i) * A i) := by
  let L : (Fin 459 → ZMod 2) →ₗ[ZMod 2] (Fin 458 → ZMod 2) :=
    { toFun := fun c j ↦ (∑ i : Fin 459, C (c i) * A i).coeff (54 + j.val)
      map_add' := fun c₁ c₂ ↦ by
        ext j
        have hsum : (∑ i : Fin 459, C ((c₁ + c₂) i) * A i) =
            (∑ i : Fin 459, C (c₁ i) * A i) + (∑ i : Fin 459, C (c₂ i) * A i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.add_apply, map_add, add_mul]
        rw [hsum, Polynomial.coeff_add]
        rfl
      map_smul' := fun r c ↦ by
        ext j
        have hsum : (∑ i : Fin 459, C ((r • c) i) * A i) =
            C r * (∑ i : Fin 459, C (c i) * A i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        rw [hsum, Polynomial.coeff_C_mul]
        rfl }
  have hL_apply : ∀ (c : Fin 459 → ZMod 2) (j : Fin 458),
      L c j = (∑ i : Fin 459, C (c i) * A i).coeff (54 + j.val) :=
    fun _ _ ↦ rfl
  have hlt : Module.finrank (ZMod 2) (Fin 458 → ZMod 2) <
      Module.finrank (ZMod 2) (Fin 459 → ZMod 2) := by
    simp
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank (ZMod 2) (Fin 459 → ZMod 2) ≤
        Module.finrank (ZMod 2) (Fin 458 → ZMod 2) := by
      rw [← LinearMap.finrank_range_of_inj hinj]
      exact Submodule.finrank_le _
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨c, hc_ne, ?_, isResticClash_linear_comb hclash c⟩
  rw [LinearMap.mem_ker] at hc_mem
  have hdeg_lt : (∑ i : Fin 459, C (c i) * A i).degree < (512 : ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe 512)]
    intro i _
    refine lt_of_le_of_lt (Polynomial.degree_mul_le (C (c i)) (A i)) ?_
    have hC : (C (c i)).degree ≤ 0 := Polynomial.degree_C_le
    calc (C (c i)).degree + (A i).degree ≤ 0 + (A i).degree := add_le_add_left hC _
      _ = (A i).degree := zero_add _
      _ < (512 : ℕ) := hdeg i
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hk512 : k < 512
  · let j : Fin 458 := ⟨k - 54, by omega⟩
    have hj : 54 + j.val = k := by dsimp only [j]; omega
    have h0 := congrFun hc_mem j
    rw [hL_apply] at h0
    rwa [hj] at h0
  · exact (Polynomial.degree_lt_iff_coeff_zero _ 512).mp hdeg_lt k (by omega)

/-- Attack 5 Low-21-Bit Recovery (`\label{attack:restic-solve}`, `main.tex:372-373`):
if a clash combination `A'` has `natDegree = 53` (matching `P.natDegree = 53`), then the quotient
`A' / P` must equal `1`, so `A' = P + (A' % P)` and the lowest `21` coefficients of `P` coincide
exactly with those of `A'`. -/
theorem restic_attack5_recover_low_bits {P A' : (ZMod 2)[X]}
    (hPdeg : P.natDegree = 53) (hAdeg : A'.natDegree = 53) (hclash : IsResticClash P A') :
    A' / P = 1 ∧ ∀ j : ℕ, j < 21 → P.coeff j = A'.coeff j := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  have hA0 : A' ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hAdeg
    omega
  have hdiv : P * (A' / P) + A' % P = A' := EuclideanDomain.div_add_mod A' P
  have hRdeg : (A' % P).degree < P.degree := Polynomial.degree_mod_lt A' hP0
  have hQne : A' / P ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero, zero_add] at hdiv
    rw [hdiv, Polynomial.degree_eq_natDegree hA0, Polynomial.degree_eq_natDegree hP0,
      hAdeg, hPdeg] at hRdeg
    exact lt_irrefl _ hRdeg
  have hPQdeg : (P * (A' / P)).natDegree = 53 := by
    have hA_eq : A' = P * (A' / P) + A' % P := hdiv.symm
    have hRlt : (A' % P).degree < (P * (A' / P)).degree := by
      have hle : P.degree ≤ (P * (A' / P)).degree := by
        rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP0,
          Polynomial.degree_eq_natDegree hQne]
        exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      exact lt_of_lt_of_le hRdeg hle
    have hdeg_add := Polynomial.degree_add_eq_left_of_degree_lt hRlt
    rw [← hA_eq, Polynomial.degree_eq_natDegree hA0,
      Polynomial.degree_eq_natDegree (mul_ne_zero hP0 hQne)] at hdeg_add
    have hnat : (P * (A' / P)).natDegree = A'.natDegree := Nat.cast_injective hdeg_add.symm
    rw [hnat, hAdeg]
  have hQdeg : (A' / P).natDegree = 0 := by
    rw [Polynomial.natDegree_mul hP0 hQne, hPdeg] at hPQdeg
    omega
  have hQ_eq_one : A' / P = 1 := by
    have hmon := monic_of_ne_zero_zmod2 hQne
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
    have hlc : (A' / P).coeff 0 = 1 := by
      rw [← hQdeg]
      exact hmon
    rw [hlc, map_one]
  refine ⟨hQ_eq_one, fun j hj ↦ ?_⟩
  rw [hQ_eq_one, mul_one] at hdiv
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff j) hdiv
  rw [Polynomial.coeff_add, hclash j hj, add_zero] at hc
  exact hc

/-- Irreducibility constraints on Restic's degree-`53` modulus (`main.tex:356,374`):
any irreducible `P : (ZMod 2)[X]` of degree `53` is monic (`P.coeff 53 = 1`), has constant term
`P.coeff 0 = 1`, and satisfies `P.eval 1 = 1` (hence `∑_{j=0}^{52} P.coeff j = 0`, fixing the top
unknown bit `P.coeff 52` from `P.coeff 0, ..., P.coeff 51`). -/
theorem restic_irred_parity {P : (ZMod 2)[X]} (hP : Irreducible P) (hdeg : P.natDegree = 53) :
    P.coeff 53 = 1 ∧ P.coeff 0 = 1 ∧ P.eval 1 = 1 ∧
      (∑ j ∈ Finset.range 53, P.coeff j) = 0 := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hmon : P.Monic := monic_of_ne_zero_zmod2 hP0
  have hc53 : P.coeff 53 = 1 := by
    rw [← hdeg]
    exact hmon
  have heval_ne_zero : ∀ a : ZMod 2, P.eval a ≠ 0 := by
    intro a ha
    have hdvd : X - C a ∣ P := Polynomial.dvd_iff_isRoot.mpr ha
    have hirr_lin : Irreducible (X - C a) := Polynomial.irreducible_X_sub_C a
    rcases hP.dvd_iff.mp hdvd with hu | hassoc
    · exact hirr_lin.not_isUnit hu
    · have hdeg_eq : (X - C a).natDegree = P.natDegree := natDegree_eq_of_associated hassoc.symm
      rw [Polynomial.natDegree_X_sub_C, hdeg] at hdeg_eq
      omega
  have hc0 : P.coeff 0 = 1 := by
    have h0 := heval_ne_zero 0
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
    rcases zmod2_cases (P.coeff 0) with h | h
    · exact (h0 h).elim
    · exact h
  have he1 : P.eval 1 = 1 := by
    have h1 := heval_ne_zero 1
    rcases zmod2_cases (P.eval 1) with h | h
    · exact (h1 h).elim
    · exact h
  have hsum : (∑ j ∈ Finset.range 53, P.coeff j) = 0 := by
    have heval_sum : P.eval 1 = ∑ j ∈ Finset.range 54, P.coeff j := by
      rw [Polynomial.eval_eq_sum_range' (n := 54) (by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [Finset.sum_range_succ, hc53] at heval_sum
    rw [he1] at heval_sum
    have hadd : (∑ j ∈ Finset.range 53, P.coeff j) + (1 : ZMod 2) = 0 + 1 := by
      simpa only [zero_add] using heval_sum.symm
    exact add_right_cancel hadd
  exact ⟨hc53, hc0, he1, hsum⟩

/-- Attack 5 Remaining Search Space (`main.tex:374`): given the low `21` bits
`low : Fin 21 → ZMod 2` recovered from `A'`, every irreducible degree-`53` polynomial `P` matching
`low` is uniquely determined by its `31` middle coefficients `P.coeff 21, ..., P.coeff 51` (since
`P.coeff 52` is forced by `P.eval 1 = 1`), giving an exact finite search space of size `2³¹`. -/
theorem restic_attack5_remaining_candidates_card (low : Fin 21 → ZMod 2) :
    ∃ cand : Set (ZMod 2)[X], cand.Finite ∧ cand.ncard = 2 ^ 31 ∧
      ∀ P : (ZMod 2)[X], Irreducible P → P.natDegree = 53 →
        (∀ j : Fin 21, P.coeff j.val = low j) → P ∈ cand := by
  let mkPoly : (Fin 31 → ZMod 2) → (ZMod 2)[X] := fun mid ↦
    X ^ 53 +
      C ((∑ j : Fin 21, low j) + ∑ k : Fin 31, mid k) * X ^ 52 +
      (∑ j : Fin 21, C (low j) * X ^ j.val) +
      (∑ k : Fin 31, C (mid k) * X ^ (21 + k.val))
  have hmk_coeff : ∀ (mid : Fin 31 → ZMod 2) (k : Fin 31),
      (mkPoly mid).coeff (21 + k.val) = mid k := by
    intro mid k
    dsimp only [mkPoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
    have h1 : (if 21 + k.val = 53 then (1 : ZMod 2) else 0) = 0 := by
      have : 21 + k.val ≠ 53 := by omega
      simp [this]
    have h2 : (if 21 + k.val = 52 then ((∑ j : Fin 21, low j) + ∑ i : Fin 31, mid i) else 0) =
        0 := by
      have : 21 + k.val ≠ 52 := by omega
      simp [this]
    have h3 : (∑ j : Fin 21, C (low j) * X ^ j.val).coeff (21 + k.val) = 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have : 21 + k.val ≠ j.val := by omega
      simp [this]
    have h4 : (∑ i : Fin 31, C (mid i) * X ^ (21 + i.val)).coeff (21 + k.val) = mid k := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne
        have hne' : k.val ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hne']
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [h1, h2, h3, h4]
    simp
  have hinj : Function.Injective mkPoly := by
    intro m₁ m₂ h
    ext k
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (21 + k.val)) h
    rw [hmk_coeff, hmk_coeff] at hc
    exact hc
  refine ⟨Set.range mkPoly, Set.finite_range mkPoly, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  · intro P hP hdeg hlow
    refine ⟨fun k : Fin 31 ↦ P.coeff (21 + k.val), ?_⟩
    obtain ⟨hc53, _, _, hsum⟩ := restic_irred_parity hP hdeg
    have hsum_split : (∑ j ∈ Finset.range 53, P.coeff j) =
        (∑ j : Fin 21, low j) + (∑ k : Fin 31, P.coeff (21 + k.val)) + P.coeff 52 := by
      rw [Finset.sum_range_succ]
      have h52_eq : (∑ j ∈ Finset.range 52, P.coeff j) =
          (∑ j : Fin 21, low j) + ∑ k : Fin 31, P.coeff (21 + k.val) := by
        rw [show (52 : ℕ) = 21 + 31 by decide, Finset.sum_range_add]
        have hlow_sum : (∑ j ∈ Finset.range 21, P.coeff j) = ∑ j : Fin 21, low j := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff j)]
          exact Finset.sum_congr rfl fun j _ ↦ hlow j
        have hmid_sum : (∑ k ∈ Finset.range 31, P.coeff (21 + k)) =
            ∑ k : Fin 31, P.coeff (21 + k.val) :=
          (Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff (21 + k)) 31).symm
        rw [hlow_sum, hmid_sum]
      rw [h52_eq]
    have hc52 : P.coeff 52 = (∑ j : Fin 21, low j) + ∑ k : Fin 31, P.coeff (21 + k.val) := by
      rw [hsum_split] at hsum
      exact (CharTwo.add_eq_zero.mp hsum).symm
    ext n
    by_cases hn53 : n = 53
    · subst hn53
      dsimp only [mkPoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
        ↓reduceIte]
      have h2 : (if (53 : ℕ) = 52 then
          ((∑ j : Fin 21, low j) + ∑ k : Fin 31, P.coeff (21 + k.val)) else 0) = 0 := by
        simp only [show (53 : ℕ) ≠ 52 by omega, ↓reduceIte]
      have h3 : (∑ j : Fin 21, C (low j) * X ^ j.val).coeff 53 = 0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have : (53 : ℕ) ≠ j.val := by omega
        simp [this]
      have h4 : (∑ k : Fin 31, C (P.coeff (21 + k.val)) * X ^ (21 + k.val)).coeff 53 = 0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have : (53 : ℕ) ≠ 21 + k.val := by omega
        simp [this]
      rw [h2, h3, h4, hc53]
      simp
    · by_cases hn52 : n = 52
      · subst hn52
        dsimp only [mkPoly]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          ↓reduceIte]
        have h1 : (if (52 : ℕ) = 53 then (1 : ZMod 2) else 0) = 0 := by decide
        have h3 : (∑ j : Fin 21, C (low j) * X ^ j.val).coeff 52 = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          have : (52 : ℕ) ≠ j.val := by omega
          simp [this]
        have h4 : (∑ k : Fin 31, C (P.coeff (21 + k.val)) * X ^ (21 + k.val)).coeff 52 = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          have : (52 : ℕ) ≠ 21 + k.val := by omega
          simp [this]
        rw [h1, h3, h4, hc52]
        simp
      · by_cases hn21 : n < 21
        · dsimp only [mkPoly]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
            hn53, hn52, ↓reduceIte]
          have h3 : (∑ j : Fin 21, C (low j) * X ^ j.val).coeff n = low ⟨n, hn21⟩ := by
            rw [← Polynomial.lcoeff_apply, map_sum]
            simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_eq_single (⟨n, hn21⟩ : Fin 21)]
            · simp
            · intro j _ hne
              have : n ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
              simp [this]
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
          have h4 : (∑ k : Fin 31, C (P.coeff (21 + k.val)) * X ^ (21 + k.val)).coeff n = 0 := by
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            have : n ≠ 21 + k.val := by omega
            simp [this]
          rw [h3, h4, ← hlow ⟨n, hn21⟩]
          simp
        · by_cases hn52lt : n < 52
          · let k : Fin 31 := ⟨n - 21, by omega⟩
            have hk : 21 + k.val = n := by dsimp only [k]; omega
            rw [← hk, hmk_coeff]
          · have hPzero : P.coeff n = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (by omega)
            dsimp only [mkPoly]
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
              hn53, hn52, ↓reduceIte]
            have h3 : (∑ j : Fin 21, C (low j) * X ^ j.val).coeff n = 0 := by
              rw [← Polynomial.lcoeff_apply, map_sum]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
              have : n ≠ j.val := by omega
              simp [this]
            have h4 : (∑ k : Fin 31, C (P.coeff (21 + k.val)) * X ^ (21 + k.val)).coeff n = 0 :=
              by
                rw [← Polynomial.lcoeff_apply, map_sum]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
                have : n ≠ 21 + k.val := by omega
                simp [this]
            rw [h3, h4, hPzero]
            simp

/-! ### Attack 6: Guessing `R(X)`, `X^{2^d} + X` Factorization, and Irreducible Counting -/

/-- The set of all candidate Restic remainders `R(X) ∈ GF(2)[X]` of degree `< 53` whose
lowest `21` bits are `0` (`main.tex:388`). -/
def resticCandidateRemainders : Set (ZMod 2)[X] :=
  { R : (ZMod 2)[X] | R.degree < (53 : ℕ) ∧ X ^ 21 ∣ R }

/-- There are exactly `2³²` candidate remainders in Attack 6 (`main.tex:388`). -/
theorem ncard_resticCandidateRemainders :
    resticCandidateRemainders.Finite ∧ resticCandidateRemainders.ncard = 2 ^ 32 := by
  let f : (Fin 32 → ZMod 2) → (ZMod 2)[X] := fun r ↦ X ^ 21 * coeffPoly r
  have hinj : Function.Injective f := by
    intro r₁ r₂ h
    have hX : (X : (ZMod 2)[X]) ^ 21 ≠ 0 := pow_ne_zero 21 Polynomial.X_ne_zero
    exact coeffPoly_injective 32 (mul_left_cancel₀ hX h)
  have hrange : Set.range f = resticCandidateRemainders := by
    ext R
    simp only [Set.mem_range, resticCandidateRemainders, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      dsimp only [f]
      by_cases hr : coeffPoly r = 0
      · rw [hr, mul_zero, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe 53
      · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hr]
        have hlt := coeffPoly_natDegree_lt (by decide) r
        exact_mod_cast (show 21 + (coeffPoly r).natDegree < 53 by omega)
    · rintro ⟨hRdeg, ⟨Q, rfl⟩⟩
      have hQdeg : Q.degree < (32 : ℕ) := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe 32
        · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hQ0]
            at hRdeg
          have hnat : 21 + Q.natDegree < 53 := by exact_mod_cast hRdeg
          rw [Polynomial.degree_eq_natDegree hQ0]
          exact_mod_cast (show Q.natDegree < 32 by omega)
      refine ⟨fun i : Fin 32 ↦ Q.coeff i.val, ?_⟩
      dsimp only [f]
      rw [coeffPoly_of_degree_lt hQdeg]
  rw [← hrange]
  refine ⟨Set.finite_range f, ?_⟩
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- For any Restic clash `S` under a degree-`53` modulus `P`, its true remainder `S % P` lies in
`resticCandidateRemainders` (`main.tex:388`). -/
theorem mod_mem_resticCandidateRemainders {P S : (ZMod 2)[X]}
    (hPdeg : P.natDegree = 53) (hclash : IsResticClash P S) :
    S % P ∈ resticCandidateRemainders := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hPdeg; omega
  refine ⟨?_, (isResticClash_iff_X_pow_dvd P S).mp hclash⟩
  have hlt := Polynomial.degree_mod_lt S hP0
  rwa [Polynomial.degree_eq_natDegree hP0, hPdeg] at hlt

/-- Over `GF(2)`, `X^{2^d} + X = X^{2^d} - X` is separable (hence squarefree) for every `d ≥ 1`. -/
theorem separable_X_pow_two_pow_add_X {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.Separable ((X : (ZMod 2)[X]) ^ (2 ^ d) + X) := by
  unfold Polynomial.Separable
  have hderiv : Polynomial.derivative ((X : (ZMod 2)[X]) ^ (2 ^ d) + X) = 1 := by
    rw [map_add, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h2 : ((2 ^ d : ℕ) : ZMod 2) = 0 := by
      have hdvd : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      exact (ZMod.natCast_eq_zero_iff (2 ^ d) 2).mpr hdvd
    rw [h2, map_zero, zero_mul, zero_add]
  rw [hderiv]
  exact isCoprime_one_right

/-- Irreducible divisibility criterion for `X^{2^d} + X` over `GF(2)` (`main.tex:390` footnote):
an irreducible polynomial `P ∈ GF(2)[X]` divides `X^{2^d} + X` iff `P.natDegree ∣ d`. -/
theorem irreducible_dvd_X_pow_two_pow_add_X_iff {d : ℕ} {P : (ZMod 2)[X]} (hP : Irreducible P) :
    P ∣ (X : (ZMod 2)[X]) ^ (2 ^ d) + X ↔ P.natDegree ∣ d := by
  have heq : (X : (ZMod 2)[X]) ^ (2 ^ d) + X = X ^ (Nat.card (ZMod 2)) ^ d - X := by
    rw [Nat.card_eq_fintype_card, ZMod.card, poly_zmod2_sub_eq_add]
  rw [heq]
  exact hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm

/-- Attack 6 Completeness and Repeated-Squaring GCD Reduction (`\label{attack:restic-guessing}`,
`main.tex:383-395`):
1. For a Restic clash `S` under an irreducible degree-`53` polynomial `P`, the true remainder
   `R₀ = S % P` lies in the `2³²`-element candidate set `resticCandidateRemainders`, and `P`
   divides `gcd (S - R₀) (X^{2^{53}} + X)`.
2. Computing `gcd (S - R) (X^{2^{53}} + X)` via repeated squaring modulo `S - R` produces an
   associated polynomial (`P ∣ gcd (S - R₀) (X^{2^{53}} % (S - R₀) + X)`). -/
theorem restic_attack6_gcd_dvd {P S : (ZMod 2)[X]} (hP : Irreducible P)
    (hPdeg : P.natDegree = 53) (hclash : IsResticClash P S) :
    ∃ R ∈ resticCandidateRemainders,
      P ∣ EuclideanDomain.gcd (S - R) (X ^ (2 ^ 53) + X) ∧
      P ∣ EuclideanDomain.gcd (S - R) (X ^ (2 ^ 53) % (S - R) + X) := by
  have hdvd1 : P ∣ S - S % P := by
    have hdiv := EuclideanDomain.div_add_mod S P
    exact ⟨S / P, (eq_sub_of_add_eq hdiv).symm⟩
  have hdvd2 : P ∣ (X : (ZMod 2)[X]) ^ (2 ^ 53) + X :=
    (irreducible_dvd_X_pow_two_pow_add_X_iff hP).mpr (by rw [hPdeg])
  refine ⟨S % P, mod_mem_resticCandidateRemainders hPdeg hclash,
    EuclideanDomain.dvd_gcd hdvd1 hdvd2, ?_⟩
  have hdvd_mod : P ∣ (X : (ZMod 2)[X]) ^ (2 ^ 53) % (S - S % P) + X := by
    have hdiff : ((X : (ZMod 2)[X]) ^ (2 ^ 53) + X) - (X ^ (2 ^ 53) % (S - S % P) + X) =
        (S - S % P) * (X ^ (2 ^ 53) / (S - S % P)) := by
      rw [add_sub_add_right_eq_sub]
      exact (eq_sub_of_add_eq (EuclideanDomain.div_add_mod _ _)).symm
    have hdvd_diff : P ∣ ((X : (ZMod 2)[X]) ^ (2 ^ 53) + X) -
        (X ^ (2 ^ 53) % (S - S % P) + X) := by
      rw [hdiff]
      exact dvd_mul_of_dvd_left hdvd1 _
    have hsub := dvd_sub hdvd2 hdvd_diff
    rwa [sub_sub_cancel] at hsub
  exact EuclideanDomain.dvd_gcd hdvd1 hdvd_mod

/-- The set of all irreducible polynomials of degree `d` in `GF(2)[X]`. -/
def irredPolysZMod2 (d : ℕ) : Set (ZMod 2)[X] :=
  { f : (ZMod 2)[X] | Irreducible f ∧ f.natDegree = d }

/-- `irredPolysZMod2 d` is finite for every degree `d`. -/
theorem irredPolysZMod2_finite (d : ℕ) : (irredPolysZMod2 d).Finite := by
  refine (Set.finite_range (@coeffPoly (d + 1))).subset fun f hf ↦ ?_
  refine ⟨fun i : Fin (d + 1) ↦ f.coeff i.val, coeffPoly_of_degree_lt ?_⟩
  rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
  exact_mod_cast Nat.lt_succ_self d

/-- The set of irreducible degree-`d` polynomials over `GF(2)` dividing `f`. -/
def irredDivisors (d : ℕ) (f : (ZMod 2)[X]) : Set (ZMod 2)[X] :=
  { P ∈ irredPolysZMod2 d | P ∣ f }

/-- The set of degree-`< n` bit-vectors whose polynomial `coeffPoly c` is divisible by `P`. -/
def polyMultiples (n : ℕ) (P : (ZMod 2)[X]) : Set (Fin n → ZMod 2) :=
  { c : Fin n → ZMod 2 | P ∣ coeffPoly c }

/-- The set of 512-bit windows triggering a Restic clash under modulus `P`. -/
def resticClashWindows (P : (ZMod 2)[X]) : Set (Fin 512 → ZMod 2) :=
  { b : Fin 512 → ZMod 2 | IsResticClash P (bitsToPoly b) }

/-- Exact irreducible polynomial count for prime degree `d` over `GF(2)` (`main.tex:398`):
for every prime `d`, `d · (irredPolysZMod2 d).ncard + 2 = 2 ^ d` and
`(irredPolysZMod2 d).ncard = (2 ^ d - 2) / d`. -/
theorem ncard_irredPolysZMod2_prime {d : ℕ} (hd : d.Prime) :
    d * (irredPolysZMod2 d).ncard + 2 = 2 ^ d ∧
      (irredPolysZMod2 d).ncard = (2 ^ d - 2) / d := by
  let F : (ZMod 2)[X] := X ^ (2 ^ d) + X
  have hd1 : 1 ≤ d := hd.one_le
  have h2d_gt : 1 < 2 ^ d := Nat.one_lt_pow hd.ne_zero (by decide)
  have hFdeg : F.natDegree = 2 ^ d := by
    have heq : F = X ^ (2 ^ d) - X := (poly_zmod2_sub_eq_add _ _).symm
    rw [heq]
    exact Polynomial.natDegree_X_pow_sub_X h2d_gt
  have hFne : F ≠ 0 := by
    have heq : F = X ^ (2 ^ d) - X := (poly_zmod2_sub_eq_add _ _).symm
    rw [heq]
    exact Polynomial.X_pow_sub_X_ne_zero h2d_gt
  have hFsq : Squarefree F := (separable_X_pow_two_pow_add_X hd1).squarefree
  let M : Multiset (ZMod 2)[X] := UniqueFactorizationMonoid.normalizedFactors F
  have hnodup : M.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hFne).mp hFsq
  let S : Finset (ZMod 2)[X] := ⟨M, hnodup⟩
  have hmemS : ∀ p : (ZMod 2)[X], p ∈ S ↔ Irreducible p ∧ p.natDegree ∣ d := by
    intro p
    change p ∈ UniqueFactorizationMonoid.normalizedFactors F ↔ _
    rw [Polynomial.mem_normalizedFactors_iff hFne]
    constructor
    · intro ⟨hirr, _, hdvd⟩
      exact ⟨hirr, (irreducible_dvd_X_pow_two_pow_add_X_iff hirr).mp hdvd⟩
    · intro ⟨hirr, hdvd⟩
      exact ⟨hirr, monic_of_ne_zero_zmod2 hirr.ne_zero,
        (irreducible_dvd_X_pow_two_pow_add_X_iff hirr).mpr hdvd⟩
  have hprod_assoc : Associated (∏ p ∈ S, p) F := by
    simpa [S, Finset.prod_val] using UniqueFactorizationMonoid.prod_normalizedFactors hFne
  have hdeg_prod : (∏ p ∈ S, p).natDegree = 2 ^ d := by
    rw [natDegree_eq_of_associated hprod_assoc, hFdeg]
  have hdeg_sum : (∏ p ∈ S, p).natDegree = ∑ p ∈ S, p.natDegree :=
    Polynomial.natDegree_prod _ _ fun p hp ↦ ((hmemS p).mp hp).1.ne_zero
  have hX_irred : Irreducible (X : (ZMod 2)[X]) := Polynomial.irreducible_X
  have hX1_irred : Irreducible ((X : (ZMod 2)[X]) + 1) := by
    simpa [poly_zmod2_sub_eq_add] using Polynomial.irreducible_X_sub_C (1 : ZMod 2)
  have hX1_deg : ((X : (ZMod 2)[X]) + 1).natDegree = 1 := by
    rw [← map_one C, Polynomial.natDegree_X_add_C]
  have hX_ne_X1 : (X : (ZMod 2)[X]) ≠ X + 1 := by
    intro h
    have h0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) h
    simp at h0
  let I : Finset (ZMod 2)[X] := (irredPolysZMod2_finite d).toFinset
  have hI_card : I.card = (irredPolysZMod2 d).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (irredPolysZMod2_finite d)]
  have hS_eq : S = ({X, X + 1} : Finset (ZMod 2)[X]) ∪ I := by
    ext p
    rw [hmemS, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset]
    change (Irreducible p ∧ p.natDegree ∣ d) ↔
      (p = X ∨ p = X + 1) ∨ (Irreducible p ∧ p.natDegree = d)
    constructor
    · intro ⟨hirr, hdvd⟩
      rcases hd.eq_one_or_self_of_dvd _ hdvd with h1 | hd_eq
      · left
        have hmon := monic_of_ne_zero_zmod2 hirr.ne_zero
        have hlin : p = X + C (p.coeff 0) := by
          ext k
          by_cases hk0 : k = 0
          · subst hk0; simp
          · by_cases hk1 : k = 1
            · subst hk1
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
                add_zero]
              rw [← h1]
              exact hmon
            · have h1k : 1 ≠ k := Ne.symm hk1
              simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
                h1k, hk0, ↓reduceIte, add_zero]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by rw [h1]; omega)
        rcases zmod2_cases (p.coeff 0) with hc0 | hc1
        · left
          rw [hc0, map_zero, add_zero] at hlin
          exact hlin
        · right
          rw [hc1, map_one] at hlin
          exact hlin
      · right; exact ⟨hirr, hd_eq⟩
    · rintro ((rfl | rfl) | ⟨hirr, hdeg⟩)
      · exact ⟨hX_irred, by simp⟩
      · exact ⟨hX1_irred, by rw [hX1_deg]; exact one_dvd d⟩
      · exact ⟨hirr, by rw [hdeg]⟩
  have hdisj : Disjoint ({X, X + 1} : Finset (ZMod 2)[X]) I := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Set.Finite.mem_toFinset] at hp2
    have hgt : 1 < d := hd.one_lt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    rcases hp1 with rfl | rfl
    · have := hp2.2; simp at this; omega
    · have := hp2.2; rw [hX1_deg] at this; omega
  rw [hS_eq] at hdeg_prod hdeg_sum
  rw [Finset.sum_union hdisj, Finset.sum_pair hX_ne_X1, Polynomial.natDegree_X, hX1_deg] at hdeg_sum
  have hirr_sum : (∑ p ∈ I, p.natDegree) = d * I.card := by
    have hcongr : ∀ p ∈ I, p.natDegree = d := fun p hp ↦ (Set.Finite.mem_toFinset _ |>.mp hp).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hirr_sum, hI_card] at hdeg_sum
  have hmain : d * (irredPolysZMod2 d).ncard + 2 = 2 ^ d := by
    rw [← hdeg_prod, hdeg_sum]
    omega
  refine ⟨hmain, ?_⟩
  have hd_pos : 0 < d := hd.pos
  have hsub : 2 ^ d - 2 = d * (irredPolysZMod2 d).ncard := by omega
  rw [hsub, Nat.mul_div_cancel_left _ hd_pos]

/-- Exact Restic irreducible polynomial count at degree `53` (`main.tex:398`):
`(2⁵³ - 2) / 53 = 169947155749830`. -/
theorem ncard_irredPolysZMod2_53 :
    (irredPolysZMod2 53).ncard = 169947155749830 := by
  have h53 : Nat.Prime 53 := by decide
  rw [(ncard_irredPolysZMod2_prime h53).2]
  norm_num

/-- Formalization Note sharpness witness (`main.tex:398`): the simplified formula `(2^d - 2) / d`
stated in prose holds for *prime* degree `d` (including Restic's `d = 53`), but does not divide
evenly for composite `d = 4` (where `4 ∤ 2⁴ - 2 = 14`, while the true count of irreducible
degree-`4` polynomials over `GF(2)` is `(2⁴ - 2²) / 4 = 3`). -/
theorem not_dvd_irred_formula_four :
    ¬ (4 ∣ 2 ^ 4 - 2) ∧ (2 ^ 4 - 2 ^ 2) / 4 = 3 := by
  decide

/-! ### Exact Probabilistic Analysis of Attack 6 (`main.tex:398`) -/

/-- Exact count of polynomials of degree `< n` divisible by a nonzero polynomial `P` of degree
`d ≤ n`: there are exactly `2 ^ (n - d)` such polynomials. -/
theorem ncard_polyMultiples {n : ℕ} {P : (ZMod 2)[X]} (hP0 : P ≠ 0) (hle : P.natDegree ≤ n) :
    (polyMultiples n P).ncard = 2 ^ (n - P.natDegree) := by
  let mulP : (Fin (n - P.natDegree) → ZMod 2) → (Fin n → ZMod 2) :=
    fun q i ↦ (P * coeffPoly q).coeff i.val
  have hmulP_poly : ∀ q : Fin (n - P.natDegree) → ZMod 2,
      coeffPoly (mulP q) = P * coeffPoly q := by
    intro q
    apply coeffPoly_of_degree_lt
    by_cases hq : coeffPoly q = 0
    · rw [hq, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP0,
        Polynomial.degree_eq_natDegree hq]
      have hpos : 0 < n - P.natDegree := by
        by_contra h0
        have hzero : n - P.natDegree = 0 := by omega
        have hq0 : q = 0 := by
          ext i
          exact (Nat.not_lt_zero i.val (hzero ▸ i.isLt)).elim
        have : coeffPoly q = 0 := by rw [hq0]; unfold coeffPoly; simp
        exact hq this
      have hqlt : (coeffPoly q).natDegree < n - P.natDegree := coeffPoly_natDegree_lt hpos q
      exact_mod_cast (show P.natDegree + (coeffPoly q).natDegree < n by omega)
  have hinj : Function.Injective mulP := by
    intro q₁ q₂ h
    have heq := congrArg coeffPoly h
    rw [hmulP_poly, hmulP_poly] at heq
    exact coeffPoly_injective _ (mul_left_cancel₀ hP0 heq)
  have hrange : Set.range mulP = polyMultiples n P := by
    ext c
    simp only [Set.mem_range, polyMultiples, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, rfl⟩
      rw [hmulP_poly]
      exact dvd_mul_right P _
    · rintro ⟨Q, hQ⟩
      have hQdeg : Q.degree < (n - P.natDegree : ℕ) := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hclt : (coeffPoly c).degree < n := coeffPoly_degree_lt c
          rw [hQ, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP0,
            Polynomial.degree_eq_natDegree hQ0] at hclt
          have hnat : P.natDegree + Q.natDegree < n := by exact_mod_cast hclt
          rw [Polynomial.degree_eq_natDegree hQ0]
          exact_mod_cast (show Q.natDegree < n - P.natDegree by omega)
      refine ⟨fun i : Fin (n - P.natDegree) ↦ Q.coeff i.val, ?_⟩
      apply coeffPoly_injective n
      rw [hmulP_poly, coeffPoly_of_degree_lt hQdeg, ← hQ]
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- Expected number of irreducible degree-`d` divisors of a uniform random polynomial over `GF(2)`
of degree `< n` (for prime `d ≤ n`, `main.tex:398`):
`𝔼[#{P irred. of deg d | P ∣ F}] = (2^d - 2) / (d · 2^d)`. -/
theorem expected_irred_divisors_eq {d n : ℕ} (hd : d.Prime) (hdn : d ≤ n) :
    (∑ c : Fin n → ZMod 2, ((irredDivisors d (coeffPoly c)).ncard : ℝ)) / (2 ^ n : ℝ) =
      ((2 ^ d - 2 : ℕ) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ)) := by
  let I : Finset (ZMod 2)[X] := (irredPolysZMod2_finite d).toFinset
  have hswap : (∑ c : Fin n → ZMod 2, ((irredDivisors d (coeffPoly c)).ncard : ℝ)) =
      ∑ P ∈ I, ((polyMultiples n P).ncard : ℝ) := by
    have hnat : (∑ c : Fin n → ZMod 2, (irredDivisors d (coeffPoly c)).ncard) =
        ∑ P ∈ I, (polyMultiples n P).ncard := by
      have hL : ∀ c : Fin n → ZMod 2, (irredDivisors d (coeffPoly c)).ncard =
          ∑ P ∈ I, @ite _ (P ∣ coeffPoly c) (Classical.propDecidable _) 1 0 := by
        intro c
        have hsub : (irredDivisors d (coeffPoly c)).Finite :=
          (irredPolysZMod2_finite d).subset fun _ h ↦ h.1
        rw [Set.ncard_eq_toFinset_card _ hsub]
        let F' := @Finset.filter _ (fun P ↦ P ∣ coeffPoly c) (Classical.decPred _) I
        have heq : hsub.toFinset = F' := by
          ext P
          rw [Set.Finite.mem_toFinset, @Finset.mem_filter _ _ (Classical.decPred _)]
          simp [I, irredDivisors]
        rw [heq]
        exact @Finset.card_filter _ (fun P ↦ P ∣ coeffPoly c) (Classical.decPred _) I
      have hR : ∀ P ∈ I, (polyMultiples n P).ncard =
          ∑ c : Fin n → ZMod 2, @ite _ (P ∣ coeffPoly c) (Classical.propDecidable _) 1 0 := by
        intro P _
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        let F' := @Finset.filter (Fin n → ZMod 2) (fun c ↦ P ∣ coeffPoly c)
          (Classical.decPred _) Finset.univ
        have heq : (Set.toFinite (polyMultiples n P)).toFinset = F' := by
          ext c
          rw [Set.Finite.mem_toFinset, @Finset.mem_filter _ _ (Classical.decPred _)]
          simp [polyMultiples]
        rw [heq]
        exact @Finset.card_filter (Fin n → ZMod 2) (fun c ↦ P ∣ coeffPoly c)
          (Classical.decPred _) Finset.univ
      simp_rw [hL]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun P hP ↦ (hR P hP).symm
    exact_mod_cast hnat
  rw [hswap]
  have hterm : ∀ P ∈ I, ((polyMultiples n P).ncard : ℝ) = (2 ^ (n - d) : ℝ) := by
    intro P hP
    obtain ⟨hirr, hdeg⟩ := (Set.Finite.mem_toFinset (irredPolysZMod2_finite d)).mp hP
    rw [ncard_polyMultiples hirr.ne_zero (by omega), hdeg]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hI_card : I.card = (irredPolysZMod2 d).ncard :=
    (Set.ncard_eq_toFinset_card _ (irredPolysZMod2_finite d)).symm
  rw [hI_card]
  have hcount := (ncard_irredPolysZMod2_prime hd).1
  have hcountR : (d : ℝ) * ((irredPolysZMod2 d).ncard : ℝ) = ((2 ^ d - 2 : ℕ) : ℝ) := by
    have hsub : d * (irredPolysZMod2 d).ncard = 2 ^ d - 2 := by omega
    exact_mod_cast hsub
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - d) * (2 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdn]
  have hne1 : (2 : ℝ) ^ (n - d) ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ d ≠ 0 := by positivity
  rw [hpow]
  field_simp [hd_ne, hne1, hne2]
  linarith [hcountR]

private theorem isCoprime_of_irreducible_ne {P Q : (ZMod 2)[X]}
    (hP : Irreducible P) (hQ : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  let g := EuclideanDomain.gcd P Q
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  rcases hP.dvd_iff.mp hgP with hu | hassoc
  · rcases hu with ⟨u, hu_eq⟩
    refine ⟨EuclideanDomain.gcdA P Q * (u⁻¹ : (ZMod 2)[X]ˣ),
      EuclideanDomain.gcdB P Q * (u⁻¹ : (ZMod 2)[X]ˣ), ?_⟩
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    calc EuclideanDomain.gcdA P Q * (u⁻¹ : (ZMod 2)[X]ˣ) * P +
          EuclideanDomain.gcdB P Q * (u⁻¹ : (ZMod 2)[X]ˣ) * Q
        = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) *
            (u⁻¹ : (ZMod 2)[X]ˣ) := by ring
      _ = (u : (ZMod 2)[X]) * (u⁻¹ : (ZMod 2)[X]ˣ) := by rw [← hbez, ← hu_eq]
      _ = 1 := Units.mul_inv u
  · exfalso
    have hPQ_dvd : P ∣ Q := dvd_trans hassoc.dvd hgQ
    rcases hQ.dvd_iff.mp hPQ_dvd with hu | hassocPQ
    · exact hP.not_isUnit hu
    · exact hne (eq_of_associated_zmod2 hassocPQ.symm)

/-- Multi-factor probability bound (`main.tex:398`): for prime `d` with `2d ≤ n` (e.g. `d = 53,
n = 512`), the fraction of degree-`< n` polynomials over `GF(2)` having at least `2` distinct
irreducible degree-`d` divisors is strictly less than `1 / (2 d²)`. -/
theorem prob_two_irred_divisors_lt {d n : ℕ} (hd : d.Prime) (h2dn : 2 * d ≤ n) :
    (({ c : Fin n → ZMod 2 | 2 ≤ (irredDivisors d (coeffPoly c)).ncard }.ncard : ℝ)) /
      (2 ^ n : ℝ) < 1 / (2 * (d : ℝ) ^ 2) := by
  let I : Finset (ZMod 2)[X] := (irredPolysZMod2_finite d).toFinset
  let N := I.card
  have hN_eq : N = (irredPolysZMod2 d).ncard :=
    (Set.ncard_eq_toFinset_card _ (irredPolysZMod2_finite d)).symm
  have hpair_bound : ∀ c : Fin n → ZMod 2,
      (if 2 ≤ (irredDivisors d (coeffPoly c)).ncard then (2 : ℕ) else 0) ≤
        ∑ P ∈ I, ∑ Q ∈ I.erase P,
          @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0 := by
    intro c
    have hFfin : (irredDivisors d (coeffPoly c)).Finite :=
      (irredPolysZMod2_finite d).subset fun _ h ↦ h.1
    let F : Finset (ZMod 2)[X] := hFfin.toFinset
    have hFcard : (irredDivisors d (coeffPoly c)).ncard = F.card :=
      Set.ncard_eq_toFinset_card _ hFfin
    have hFsub : F ⊆ I := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP ⊢
      exact hP.1
    have hsum_eq : (∑ P ∈ I, ∑ Q ∈ I.erase P,
        @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0) = F.card * (F.card - 1) := by
      have h1 : ∀ P ∈ I, ∀ Q ∈ I.erase P, (P * Q ∣ coeffPoly c) ↔ (P ∈ F ∧ Q ∈ F) := by
        intro P hP Q hQ
        have hPQ : Q ≠ P := (Finset.mem_erase.mp hQ).1
        have hQ' : Q ∈ I := (Finset.mem_erase.mp hQ).2
        have hPirr := ((Set.Finite.mem_toFinset (irredPolysZMod2_finite d)).mp hP).1
        have hQirr := ((Set.Finite.mem_toFinset (irredPolysZMod2_finite d)).mp hQ').1
        have hcop : IsCoprime P Q := isCoprime_of_irreducible_ne hPirr hQirr hPQ.symm
        constructor
        · intro hmul
          rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
          exact ⟨⟨(Set.Finite.mem_toFinset _).mp hP, dvd_of_mul_right_dvd hmul⟩,
            ⟨(Set.Finite.mem_toFinset _).mp hQ', dvd_of_mul_left_dvd hmul⟩⟩
        · intro ⟨hPF, hQF⟩
          rw [Set.Finite.mem_toFinset] at hPF hQF
          exact hcop.mul_dvd hPF.2 hQF.2
      have hstep1 : (∑ P ∈ I, ∑ Q ∈ I.erase P,
          @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0) =
          ∑ P ∈ I, if P ∈ F then (F.erase P).card else 0 := by
        refine Finset.sum_congr rfl fun P hP ↦ ?_
        by_cases hPF : P ∈ F
        · simp only [hPF, ↓reduceIte]
          rw [← @Finset.card_filter _ (fun Q ↦ P * Q ∣ coeffPoly c) (Classical.decPred _)
            (I.erase P)]
          congr 1
          ext Q
          rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_erase, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hQP, hQd⟩, hmul⟩
            exact ⟨hQP, ((h1 P hP Q (Finset.mem_erase.mpr ⟨hQP, hQd⟩)).mp hmul).2⟩
          · rintro ⟨hQP, hQF⟩
            have hQd : Q ∈ I := hFsub hQF
            exact ⟨⟨hQP, hQd⟩, (h1 P hP Q (Finset.mem_erase.mpr ⟨hQP, hQd⟩)).mpr ⟨hPF, hQF⟩⟩
        · simp only [hPF, ↓reduceIte]
          refine Finset.sum_eq_zero fun Q hQ ↦ ?_
          have hnot : ¬ (P * Q ∣ coeffPoly c) := fun hmul ↦ hPF ((h1 P hP Q hQ).mp hmul).1
          simp [hnot]
      rw [hstep1, ← Finset.sum_filter]
      have hfilt : I.filter (fun P ↦ P ∈ F) = F := by
        ext P
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hFsub h, h⟩⟩
      rw [hfilt]
      have hcard : ∀ P ∈ F, (F.erase P).card = F.card - 1 := fun P hP ↦ Finset.card_erase_of_mem hP
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul]
    rw [hsum_eq, hFcard]
    split_ifs with h2
    · calc 2 = 2 * (2 - 1) := by decide
        _ ≤ F.card * (F.card - 1) := Nat.mul_le_mul h2 (Nat.sub_le_sub_right h2 1)
    · exact Nat.zero_le _
  let badSet : Set (Fin n → ZMod 2) := { c | 2 ≤ (irredDivisors d (coeffPoly c)).ncard }
  have hsum_ineq : 2 * badSet.ncard ≤ N * (N - 1) * 2 ^ (n - 2 * d) := by
    have hbad_card : badSet.ncard =
        ((Finset.univ : Finset (Fin n → ZMod 2)).filter
          fun c ↦ 2 ≤ (irredDivisors d (coeffPoly c)).ncard).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext c
      simp [badSet]
    have h1 : 2 * badSet.ncard =
        ∑ c : Fin n → ZMod 2, if 2 ≤ (irredDivisors d (coeffPoly c)).ncard then 2 else 0 := by
      rw [hbad_card, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [h1]
    refine le_trans (Finset.sum_le_sum fun c _ ↦ hpair_bound c) ?_
    rw [Finset.sum_comm]
    have hinner : ∀ P ∈ I,
        (∑ c : Fin n → ZMod 2, ∑ Q ∈ I.erase P,
          @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0) =
          (N - 1) * 2 ^ (n - 2 * d) := by
      intro P hP
      rw [Finset.sum_comm]
      have hQ : ∀ Q ∈ I.erase P,
          (∑ c : Fin n → ZMod 2, @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0) =
            2 ^ (n - 2 * d) := by
        intro Q hQ
        have hQ' := (Finset.mem_erase.mp hQ).2
        obtain ⟨hPirr, hPdeg⟩ := (Set.Finite.mem_toFinset (irredPolysZMod2_finite d)).mp hP
        obtain ⟨hQirr, hQdeg⟩ := (Set.Finite.mem_toFinset (irredPolysZMod2_finite d)).mp hQ'
        have hPQ0 : P * Q ≠ 0 := mul_ne_zero hPirr.ne_zero hQirr.ne_zero
        have hPQdeg : (P * Q).natDegree = 2 * d := by
          rw [Polynomial.natDegree_mul hPirr.ne_zero hQirr.ne_zero, hPdeg, hQdeg]
          omega
        have hcnt : (∑ c : Fin n → ZMod 2,
            @ite _ (P * Q ∣ coeffPoly c) (Classical.propDecidable _) 1 0) =
            (polyMultiples n (P * Q)).ncard := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          let F' := @Finset.filter (Fin n → ZMod 2) (fun c ↦ P * Q ∣ coeffPoly c)
            (Classical.decPred _) Finset.univ
          have heq : (Set.toFinite (polyMultiples n (P * Q))).toFinset = F' := by
            ext c
            rw [Set.Finite.mem_toFinset, @Finset.mem_filter _ _ (Classical.decPred _)]
            simp [polyMultiples]
          rw [heq]
          exact (@Finset.card_filter (Fin n → ZMod 2) (fun c ↦ P * Q ∣ coeffPoly c)
            (Classical.decPred _) Finset.univ).symm
        rw [hcnt, ncard_polyMultiples hPQ0 (by omega), hPQdeg]
      rw [Finset.sum_congr rfl hQ, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hP]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hN_lt : (d : ℝ) * (N : ℝ) < (2 : ℝ) ^ d := by
    have hcount := (ncard_irredPolysZMod2_prime hd).1
    rw [← hN_eq] at hcount
    have hR : (d : ℝ) * (N : ℝ) + 2 = (2 : ℝ) ^ d := by exact_mod_cast hcount
    linarith
  have hN_sq : (N : ℝ) * ((N - 1 : ℕ) : ℝ) < ((2 : ℝ) ^ d / (d : ℝ)) ^ 2 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
    have hN_le : (N : ℝ) < (2 : ℝ) ^ d / (d : ℝ) := (lt_div_iff₀ hd_pos).mpr (by linarith)
    have hN_sub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hRHS_pos : (0 : ℝ) < (2 : ℝ) ^ d / (d : ℝ) := by positivity
    calc (N : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN_sub hN_nonneg
      _ < ((2 : ℝ) ^ d / (d : ℝ)) * ((2 : ℝ) ^ d / (d : ℝ)) := by nlinarith
      _ = ((2 : ℝ) ^ d / (d : ℝ)) ^ 2 := (sq _).symm
  have hsum_R : 2 * (badSet.ncard : ℝ) ≤
      (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2 * d) := by
    exact_mod_cast hsum_ineq
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2 * d) * ((2 : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, ← pow_add, mul_comm d 2, Nat.sub_add_cancel h2dn]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2sub_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2 * d) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h2sub_ne : (2 : ℝ) ^ (n - 2 * d) ≠ 0 := by positivity
  change (badSet.ncard : ℝ) / (2 : ℝ) ^ n < 1 / (2 * (d : ℝ) ^ 2)
  rw [div_lt_div_iff₀ h2n_pos (by positivity)]
  calc (badSet.ncard : ℝ) * (2 * (d : ℝ) ^ 2)
      = (2 * (badSet.ncard : ℝ)) * (d : ℝ) ^ 2 := by ring
    _ ≤ ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2 * d)) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_R (by positivity)
    _ < (((2 : ℝ) ^ d / (d : ℝ)) ^ 2 * (2 : ℝ) ^ (n - 2 * d)) * (d : ℝ) ^ 2 := by
        have hstrict := mul_lt_mul_of_pos_right hN_sq h2sub_pos
        exact mul_lt_mul_of_pos_right hstrict (by positivity)
    _ = 1 * (2 : ℝ) ^ n := by
        rw [hpow]
        field_simp [hd_ne, h2d_ne, h2sub_ne]

/-- Exact False-Positive Probability on a Uniform 512-Bit Window (`main.tex:398`):
for any modulus `P : (ZMod 2)[X]` of degree `53`, the exact probability that a uniformly random
512-bit window `b : Fin 512 → ZMod 2` triggers `IsResticClash P (bitsToPoly b)` is `2⁻²¹`. -/
theorem restic_false_positive_prob {P : (ZMod 2)[X]} (hPdeg : P.natDegree = 53) :
    ((resticClashWindows P).ncard : ℝ) / (2 ^ 512 : ℝ) = 1 / (2 ^ 21 : ℝ) := by
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hPdeg; omega
  let encode : (Fin 459 → ZMod 2) × (Fin 32 → ZMod 2) → (Fin 512 → ZMod 2) :=
    fun qr i ↦ (P * coeffPoly qr.1 + X ^ 21 * coeffPoly qr.2).coeff (511 - i.val)
  have hencode_poly : ∀ qr : (Fin 459 → ZMod 2) × (Fin 32 → ZMod 2),
      bitsToPoly (encode qr) = P * coeffPoly qr.1 + X ^ 21 * coeffPoly qr.2 := by
    intro qr
    rw [bitsToPoly_eq_coeffPoly_rev]
    have hfun : encode qr ∘ Fin.rev =
        fun i : Fin 512 ↦ (P * coeffPoly qr.1 + X ^ 21 * coeffPoly qr.2).coeff i.val := by
      ext i
      simp only [Function.comp_apply, encode, Fin.val_rev]
      congr 1
      omega
    rw [hfun]
    apply coeffPoly_of_degree_lt
    have hdeg1 : (P * coeffPoly qr.1).degree < (512 : ℕ) := by
      by_cases hq : coeffPoly qr.1 = 0
      · rw [hq, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 512
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP0,
          Polynomial.degree_eq_natDegree hq, hPdeg]
        have hlt := coeffPoly_natDegree_lt (by omega) qr.1
        exact_mod_cast (show 53 + (coeffPoly qr.1).natDegree < 512 by omega)
    have hdeg2 : ((X : (ZMod 2)[X]) ^ 21 * coeffPoly qr.2).degree < (512 : ℕ) := by
      by_cases hr : coeffPoly qr.2 = 0
      · rw [hr, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 512
      · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hr]
        have hlt := coeffPoly_natDegree_lt (by omega) qr.2
        exact_mod_cast (show 21 + (coeffPoly qr.2).natDegree < 512 by omega)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hdeg1 hdeg2)
  have hRlt : ∀ r : Fin 32 → ZMod 2, ((X : (ZMod 2)[X]) ^ 21 * coeffPoly r).degree < P.degree := by
    intro r
    rw [Polynomial.degree_eq_natDegree hP0, hPdeg]
    by_cases hr : coeffPoly r = 0
    · rw [hr, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 53
    · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hr]
      have hlt := coeffPoly_natDegree_lt (by omega) r
      exact_mod_cast (show 21 + (coeffPoly r).natDegree < 53 by omega)
  have hinj : Function.Injective encode := by
    intro qr₁ qr₂ h
    have heq := congrArg bitsToPoly h
    rw [hencode_poly, hencode_poly] at heq
    have hmod := congrArg (· % P) heq
    rw [poly_mul_add_mod hP0 (hRlt qr₁.2), poly_mul_add_mod hP0 (hRlt qr₂.2)] at hmod
    have hr_eq : qr₁.2 = qr₂.2 :=
      coeffPoly_injective 32 (mul_left_cancel₀ (pow_ne_zero 21 Polynomial.X_ne_zero) hmod)
    rw [hr_eq] at heq
    have hq_eq : qr₁.1 = qr₂.1 :=
      coeffPoly_injective 459 (mul_left_cancel₀ hP0 (add_right_cancel heq))
    exact Prod.ext hq_eq hr_eq
  have hrange : Set.range encode = resticClashWindows P := by
    ext b
    simp only [Set.mem_range, resticClashWindows, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨qr, rfl⟩
      rw [hencode_poly, isResticClash_iff_X_pow_dvd, poly_mul_add_mod hP0 (hRlt qr.2)]
      exact dvd_mul_right _ _
    · intro hclash
      obtain ⟨R₀, hR₀⟩ := (isResticClash_iff_X_pow_dvd P (bitsToPoly b)).mp hclash
      rw [resticZeroBits] at hR₀
      have hdiv := EuclideanDomain.div_add_mod (bitsToPoly b) P
      have hsub_lt : ∀ (p q : (ZMod 2)[X]) (m : ℕ),
          p.degree < m → q.degree < m → (p - q).degree < m :=
        fun p q m hp hq ↦ lt_of_le_of_lt (Polynomial.degree_sub_le p q) (max_lt hp hq)
      have hQdeg : (bitsToPoly b / P).degree < (459 : ℕ) := by
        by_cases hq0 : bitsToPoly b / P = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 459
        · have hbdeg : (bitsToPoly b).degree < (512 : ℕ) := by
            rw [bitsToPoly_eq_coeffPoly_rev]
            exact coeffPoly_degree_lt _
          have hPQ_lt : (P * (bitsToPoly b / P)).degree < (512 : ℕ) := by
            have hrem_lt : (bitsToPoly b % P).degree < (512 : ℕ) := by
              refine lt_trans (Polynomial.degree_mod_lt _ hP0) ?_
              rw [Polynomial.degree_eq_natDegree hP0, hPdeg]
              exact_mod_cast (by omega : 53 < 512)
            have hsub : P * (bitsToPoly b / P) = bitsToPoly b - bitsToPoly b % P :=
              eq_sub_of_add_eq hdiv
            rw [hsub]
            exact hsub_lt (bitsToPoly b) (bitsToPoly b % P) 512 hbdeg hrem_lt
          rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hP0, hPdeg,
            Polynomial.degree_eq_natDegree hq0] at hPQ_lt
          have hnat : 53 + (bitsToPoly b / P).natDegree < 512 := by exact_mod_cast hPQ_lt
          rw [Polynomial.degree_eq_natDegree hq0]
          exact_mod_cast (show (bitsToPoly b / P).natDegree < 459 by omega)
      have hR₀deg : R₀.degree < (32 : ℕ) := by
        by_cases hr0 : R₀ = 0
        · rw [hr0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 32
        · have hlt := Polynomial.degree_mod_lt (bitsToPoly b) hP0
          rw [hR₀, Polynomial.degree_mul, Polynomial.degree_X_pow,
            Polynomial.degree_eq_natDegree hP0, hPdeg,
            Polynomial.degree_eq_natDegree hr0] at hlt
          have hnat : 21 + R₀.natDegree < 53 := by exact_mod_cast hlt
          rw [Polynomial.degree_eq_natDegree hr0]
          exact_mod_cast (show R₀.natDegree < 32 by omega)
      refine ⟨(fun i : Fin 459 ↦ (bitsToPoly b / P).coeff i.val,
        fun i : Fin 32 ↦ R₀.coeff i.val), ?_⟩
      have hpoly : bitsToPoly (encode (fun i : Fin 459 ↦ (bitsToPoly b / P).coeff i.val,
          fun i : Fin 32 ↦ R₀.coeff i.val)) = bitsToPoly b := by
        rw [hencode_poly, coeffPoly_of_degree_lt hQdeg, coeffPoly_of_degree_lt hR₀deg, ← hR₀, hdiv]
      have hpoly' : coeffPoly (encode (fun i : Fin 459 ↦ (bitsToPoly b / P).coeff i.val,
          fun i : Fin 32 ↦ R₀.coeff i.val) ∘ Fin.rev) = coeffPoly (b ∘ Fin.rev) := by
        rw [← bitsToPoly_eq_coeffPoly_rev, ← bitsToPoly_eq_coeffPoly_rev, hpoly]
      have hrev := coeffPoly_injective 512 hpoly'
      funext i
      have hi := congrFun hrev i.rev
      simp only [Function.comp_apply, Fin.rev_rev] at hi
      exact hi
  have hcard : (resticClashWindows P).ncard = 2 ^ 459 * 2 ^ 32 := by
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ 512 = ((2 : ℝ) ^ 459 * (2 : ℝ) ^ 32) * (2 : ℝ) ^ 21 := by
    rw [← pow_add, ← pow_add]
  have hne : ((2 : ℝ) ^ 459 * (2 : ℝ) ^ 32) ≠ 0 := by positivity
  rw [hpow]
  calc (2 : ℝ) ^ 459 * (2 : ℝ) ^ 32 / ((2 : ℝ) ^ 459 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 21)
      = ((2 : ℝ) ^ 459 * (2 : ℝ) ^ 32 * 1) /
          ((2 : ℝ) ^ 459 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 21) := by rw [mul_one]
    _ = 1 / (2 : ℝ) ^ 21 := mul_div_mul_left 1 ((2 : ℝ) ^ 21) hne

/-- Concrete non-vacuity witness for Restic Attacks 5 and 6 at the exact Restic degree `53`,
window `512` bits, and `21` zero tail bits: there exists an irreducible degree-`53` polynomial
`P ∈ GF(2)[X]` and a concrete degree-`53` clash `S = P + X²¹` satisfying both Attack 5 low-bit
recovery and Attack 6 GCD divisibility. -/
theorem restic_attacks_nonvacuity :
    ∃ (P S : (ZMod 2)[X]),
      Irreducible P ∧ P.natDegree = 53 ∧ S.natDegree = 53 ∧ IsResticClash P S ∧
      (∀ j < 21, P.coeff j = S.coeff j) ∧
      (∃ R ∈ resticCandidateRemainders,
        P ∣ EuclideanDomain.gcd (S - R) (X ^ (2 ^ 53) + X)) := by
  have hne : (irredPolysZMod2 53).Nonempty := by
    rw [← Set.ncard_pos (irredPolysZMod2_finite 53), ncard_irredPolysZMod2_53]
    omega
  obtain ⟨P, hP, hPdeg⟩ := hne
  let S : (ZMod 2)[X] := P + X ^ 21
  have hSdeg : S.natDegree = 53 := by
    have hlt : ((X : (ZMod 2)[X]) ^ 21).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_X_pow, hPdeg]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hPdeg]
  have hP0 : P ≠ 0 := hP.ne_zero
  have hSmod : S % P = X ^ 21 := by
    have hdiv : S = P * 1 + X ^ 21 := by simp [S]
    have hlt : ((X : (ZMod 2)[X]) ^ 21).degree < P.degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP0, hPdeg]
      exact_mod_cast (by omega : 21 < 53)
    rw [hdiv, poly_mul_add_mod hP0 hlt]
  have hclash : IsResticClash P S := by
    rw [isResticClash_iff_X_pow_dvd, hSmod]
    exact dvd_refl _
  obtain ⟨_, hlow⟩ := restic_attack5_recover_low_bits hPdeg hSdeg hclash
  obtain ⟨R, hRmem, hRdvd, _⟩ := restic_attack6_gcd_dvd hP hPdeg hclash
  exact ⟨P, S, hP, hPdeg, hSdeg, hclash, hlow, R, hRmem, hRdvd⟩

end Papers.arxiv_2504_02095
