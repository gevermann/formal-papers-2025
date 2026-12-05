module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

/-!
# Linear Recursive Sequences with Dominant Root Condition

This module formalizes the recursive sequence setup and structural lemmas for integer sequences
admitting a Binet-type exponential representation whose characteristic polynomial is irreducible
over the integers and possesses a unique real dominant root $\eta > 1$ (a Perron number).

## Main declarations

- `Papers.arxiv_2512_15501.HasDominantRootRepr`: Binet-type representation of a sequence
  of positive integers with an irreducible integer polynomial and a real dominant root $\eta > 1$.
- `Papers.arxiv_2512_15501.tupleGap`: maximum consecutive gap of a sorted tuple of
  natural numbers, together with permutation invariance and partition characterizations.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_exp_bounds`: two-sided exponential
  bounds $c \eta^k \le a_k \le C \eta^k$.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_sum_upper_bound`: upper bound on
  signed and unsigned sums in terms of the maximum index.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.sum_eq_zero_of_pow_sum_eq_zero`:
  every integer linear relation among powers of $\eta$ transfers to the sequence $a_k$.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_bounded_gap_dichotomy`:
  converse implication and quantitative non-cancellation bound under a bounded-gap hypothesis.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_sum_dichotomy`:
  unconditional zero-or-large dichotomy for signed sums of sufficiently large indices.
- `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_large_gap_split` and
  `Papers.arxiv_2512_15501.HasDominantRootRepr.exists_large_gap_split_partition`:
  splitting of zero-sum relations across large index gaps (monotone and partition forms).
- `Papers.arxiv_2512_15501.hasDominantRootRepr_fib`,
  `Papers.arxiv_2512_15501.hasDominantRootRepr_lucas`, and
  `Papers.arxiv_2512_15501.hasDominantRootRepr_geom`: concrete instantiations on
  Fibonacci, Lucas, and geometric sequences.

## Source correspondence

Formalizes Section 1.4 (`eq:a_n_recursive_binet_representation`, `eq:dominant_root_condition`, and
the Fibonacci, Lucas, and geometric examples) and Section 6 (`eq:fibo_exponential_bounds`,
`lem:fibo_sum_upper_bound`, `lem:fibo_relation_lambda_implies_relation_a_i`,
`lem:fibo_relation_a_i_implies_relation_lambda`, `lem:fibo_either_0_or_large_sum`,
`lem:fibo_gaps_both_zero`) of arXiv:2512.15501v1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators Polynomial

/-! ### Dominant-root Binet representation -/

/-- A sequence of positive integers `a` admits a dominant-root Binet representation of degree `d`
with irreducible integer polynomial `P`, roots `lam`, complex weights `c`, and dominant real root
`η > 1`. -/
def HasDominantRootRepr (a : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (P : ℤ[X])
    (lam c : Fin d → ℂ) (η : ℝ) : Prop :=
  (∀ k ≥ 1, 0 < a k) ∧ Irreducible P ∧ P.natDegree = d ∧
  (∀ j : Fin d, Polynomial.aeval (lam j) P = 0) ∧
  (∀ k ≥ 1, (a k : ℂ) = ∑ j : Fin d, c j * lam j ^ k) ∧
  1 < η ∧ lam ⟨0, hd⟩ = (η : ℂ) ∧ (∀ j : Fin d, j ≠ ⟨0, hd⟩ → ‖lam j‖ < η) ∧ c ⟨0, hd⟩ ≠ 0

/-- Equivalence characterization of `HasDominantRootRepr`. -/
lemma hasDominantRootRepr_def {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d} {P : ℤ[X]}
    {lam c : Fin d → ℂ} {η : ℝ} :
    HasDominantRootRepr a d hd P lam c η ↔
      (∀ k ≥ 1, 0 < a k) ∧ Irreducible P ∧ P.natDegree = d ∧
      (∀ j : Fin d, Polynomial.aeval (lam j) P = 0) ∧
      (∀ k ≥ 1, (a k : ℂ) = ∑ j : Fin d, c j * lam j ^ k) ∧
      1 < η ∧ lam ⟨0, hd⟩ = (η : ℂ) ∧ (∀ j : Fin d, j ≠ ⟨0, hd⟩ → ‖lam j‖ < η) ∧ c ⟨0, hd⟩ ≠ 0 :=
  Iff.rfl

namespace HasDominantRootRepr
section Basic
variable {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d} {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ}

/-- Every term `a k` (`k ≥ 1`) is strictly positive. -/
lemma pos (h : HasDominantRootRepr a d hd P lam c η) {k : ℕ} (hk : 1 ≤ k) : 0 < a k := h.1 k hk
/-- The characteristic polynomial `P` is irreducible over `ℤ`. -/
lemma irreducible (h : HasDominantRootRepr a d hd P lam c η) : Irreducible P := h.2.1
/-- The characteristic polynomial `P` has degree `d`. -/
lemma natDegree_eq (h : HasDominantRootRepr a d hd P lam c η) : P.natDegree = d := h.2.2.1
/-- Each `lam j` is a complex root of `P`. -/
lemma aeval_eq_zero (h : HasDominantRootRepr a d hd P lam c η) (j : Fin d) :
    Polynomial.aeval (lam j) P = 0 := h.2.2.2.1 j
/-- Binet exponential expansion of `a k` for `k ≥ 1`. -/
lemma repr (h : HasDominantRootRepr a d hd P lam c η) {k : ℕ} (hk : 1 ≤ k) :
    (a k : ℂ) = ∑ j : Fin d, c j * lam j ^ k := h.2.2.2.2.1 k hk
/-- The dominant root `η` is strictly greater than `1`. -/
lemma one_lt_eta (h : HasDominantRootRepr a d hd P lam c η) : 1 < η := h.2.2.2.2.2.1
/-- The dominant root `η` is strictly positive. -/
lemma eta_pos (h : HasDominantRootRepr a d hd P lam c η) : 0 < η :=
  lt_trans zero_lt_one h.one_lt_eta
/-- The distinguished root `lam ⟨0, hd⟩` equals `(η : ℂ)`. -/
lemma lam_zero (h : HasDominantRootRepr a d hd P lam c η) : lam ⟨0, hd⟩ = (η : ℂ) :=
  h.2.2.2.2.2.2.1
/-- Every other root `lam j` (`j ≠ 0`) has modulus strictly less than `η`. -/
lemma norm_lam_lt (h : HasDominantRootRepr a d hd P lam c η) {j : Fin d}
    (hj : j ≠ ⟨0, hd⟩) : ‖lam j‖ < η := h.2.2.2.2.2.2.2.1 j hj
/-- The dominant-root Binet coefficient `c ⟨0, hd⟩` is nonzero. -/
lemma c_zero_ne_zero (h : HasDominantRootRepr a d hd P lam c η) : c ⟨0, hd⟩ ≠ 0 :=
  h.2.2.2.2.2.2.2.2

/-- The polynomial `P` mapped to `ℚ[X]` is irreducible over `ℚ`. -/
lemma irreducible_map_rat (h : HasDominantRootRepr a d hd P lam c η) :
    Irreducible (P.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (h.irreducible.isPrimitive (h.natDegree_eq ▸ Nat.ne_of_gt hd))).mp h.irreducible

private lemma exists_subdominant_bound (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < η ∧ ∀ j : Fin d, j ≠ ⟨0, hd⟩ → ‖lam j‖ ≤ ρ := by
  classical
  let s : Finset (Fin d) := Finset.univ.erase ⟨0, hd⟩
  by_cases hs : s.Nonempty
  · let r0 : ℝ := s.sup' hs (fun j ↦ ‖lam j‖)
    have hr0_lt : r0 < η :=
      (Finset.sup'_lt_iff hs).mpr fun j hj ↦ h.norm_lam_lt (Finset.ne_of_mem_erase hj)
    have hr1_lt : max 1 r0 < η := max_lt h.one_lt_eta hr0_lt
    refine ⟨(max 1 r0 + η) / 2, by linarith [le_max_left (1 : ℝ) r0], by linarith, fun j hj ↦ ?_⟩
    have hle : ‖lam j‖ ≤ r0 := Finset.le_sup' (f := fun j ↦ ‖lam j‖)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    linarith [le_max_right (1 : ℝ) r0]
  · refine ⟨(1 + η) / 2, by linarith [h.one_lt_eta], by linarith [h.one_lt_eta], fun j hj ↦ ?_⟩
    exact False.elim (hs ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)

private lemma exists_pow_ge (h : HasDominantRootRepr a d hd P lam c η) (B : ℝ) :
    ∃ L : ℕ, B ≤ η ^ L :=
  (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt h.one_lt_eta) B).exists

private lemma norm_sub_norm_le_norm_add {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
  have h := norm_add_le (u + v) (-v); rw [add_neg_cancel_right, norm_neg] at h; linarith

/-- Two-sided exponential bounds `c_lo * η ^ k ≤ a k ≤ c_hi * η ^ k` for all `k ≥ 1`. -/
theorem exists_exp_bounds (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ k ≥ 1, c_lo * η ^ k ≤ (a k : ℝ) ∧ (a k : ℝ) ≤ c_hi * η ^ k := by
  classical
  obtain ⟨ρ, h1ρ, hρη, hlam_le⟩ := h.exists_subdominant_bound
  have hη_pos : 0 < η := h.eta_pos
  let S_c : ℝ := ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, ‖c j‖
  have hSc_nn : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc0_pos : 0 < ‖c ⟨0, hd⟩‖ := norm_pos_iff.mpr h.c_zero_ne_zero
  have h_upper : ∀ k ≥ 1, (a k : ℝ) ≤ (‖c ⟨0, hd⟩‖ + S_c) * η ^ k := fun k hk ↦ by
    rw [← Complex.norm_natCast (a k), h.repr hk]
    calc
      ‖∑ j : Fin d, c j * lam j ^ k‖ ≤ ∑ j : Fin d, ‖c j * lam j ^ k‖ := norm_sum_le _ _
      _ = ‖c ⟨0, hd⟩ * lam ⟨0, hd⟩ ^ k‖ + ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, ‖c j * lam j ^ k‖ :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d))).symm
      _ ≤ ‖c ⟨0, hd⟩‖ * η ^ k + ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, ‖c j‖ * η ^ k :=
            add_le_add (by rw [norm_mul, norm_pow, h.lam_zero, Complex.norm_real,
              Real.norm_of_nonneg hη_pos.le]) (Finset.sum_le_sum fun j hj ↦ by
              rw [norm_mul, norm_pow]; gcongr
              exact le_trans (hlam_le j (Finset.ne_of_mem_erase hj)) hρη.le)
      _ = (‖c ⟨0, hd⟩‖ + S_c) * η ^ k := by rw [← Finset.sum_mul, add_mul]
  have hratio_lt : ρ / η < 1 := (div_lt_one hη_pos).mpr hρη
  have hratio_nn : 0 ≤ ρ / η := div_nonneg (le_trans zero_le_one h1ρ.le) hη_pos.le
  have h_tendsto : Filter.Tendsto (fun k : ℕ ↦ S_c * (ρ / η) ^ k) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul S_c
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h_tendsto) (‖c ⟨0, hd⟩‖ / 2) (half_pos hc0_pos)
  let M : ℕ := max 1 K
  let c_lo : ℝ := min (‖c ⟨0, hd⟩‖ / 2) (1 / η ^ M)
  refine ⟨c_lo, ‖c ⟨0, hd⟩‖ + S_c,
    lt_min (half_pos hc0_pos) (one_div_pos.mpr (pow_pos hη_pos M)), by linarith,
    fun k hk ↦ ⟨?_, h_upper k hk⟩⟩
  by_cases hM : M ≤ k
  · have hsmall : S_c * (ρ / η) ^ k < ‖c ⟨0, hd⟩‖ / 2 := by
      have hdist := hK k (le_trans (le_max_right _ _) hM)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hSc_nn (pow_nonneg hratio_nn k))] at hdist
    have hrem : ‖∑ j ∈ Finset.univ.erase ⟨0, hd⟩, c j * lam j ^ k‖ ≤ S_c * ρ ^ k :=
      le_trans (norm_sum_le _ _) (le_of_le_of_eq (Finset.sum_le_sum fun j hj ↦ by
        rw [norm_mul, norm_pow]; gcongr; exact hlam_le j (Finset.ne_of_mem_erase hj))
        (Finset.sum_mul _ _ _).symm)
    have hlead : ‖c ⟨0, hd⟩ * lam ⟨0, hd⟩ ^ k‖ = ‖c ⟨0, hd⟩‖ * η ^ k := by
      rw [norm_mul, norm_pow, h.lam_zero, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
    have htri : ‖c ⟨0, hd⟩‖ * η ^ k - S_c * ρ ^ k ≤ (a k : ℝ) := by
      rw [← Complex.norm_natCast (a k), h.repr hk,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd⟩)]
      linarith [norm_sub_norm_le_norm_add (c ⟨0, hd⟩ * lam ⟨0, hd⟩ ^ k)
        (∑ j ∈ Finset.univ.erase ⟨0, hd⟩, c j * lam j ^ k)]
    have hmul : S_c * ρ ^ k ≤ (‖c ⟨0, hd⟩‖ / 2) * η ^ k := by
      have hρ_eq : S_c * ρ ^ k = (S_c * (ρ / η) ^ k) * η ^ k := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hη_pos.ne')]
      exact hρ_eq ▸ mul_le_mul_of_nonneg_right hsmall.le (pow_nonneg hη_pos.le k)
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hη_pos.le k))
      (by linarith)
  · have h1 : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast h.pos hk
    have hpow : η ^ k ≤ η ^ M := pow_le_pow_right₀ h.one_lt_eta.le (le_of_not_ge hM)
    have hle : c_lo * η ^ k ≤ (1 / η ^ M) * η ^ M :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hη_pos.le k))
        (mul_le_mul_of_nonneg_left hpow (one_div_nonneg.mpr (pow_nonneg hη_pos.le M)))
    rw [one_div_mul_cancel (pow_ne_zero M hη_pos.ne')] at hle
    exact le_trans hle h1

/-- Upper bound on sums of `m` terms of `a` in terms of the maximum index and a monotone shift
`L₁ : ℕ → ℕ`. -/
theorem exists_sum_upper_bound (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ L₁ : ℕ → ℕ, Monotone L₁ ∧
      ∀ (m : ℕ) (idx : Fin m → ℕ), (∀ r, 1 ≤ idx r) →
        (∑ r : Fin m, (a (idx r) : ℝ)) ≤ η ^ (Finset.univ.sup idx + L₁ m) := by
  obtain ⟨_, c_hi, _, hchi_pos, hbounds⟩ := h.exists_exp_bounds
  have h_exists : ∀ m : ℕ, ∃ L : ℕ, c_hi * (m : ℝ) ≤ η ^ L :=
    fun m ↦ h.exists_pow_ge (c_hi * (m : ℝ))
  let L₀ : ℕ → ℕ := fun m ↦ (h_exists m).choose
  let L₁ : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup L₀
  refine ⟨L₁, fun _ _ hm ↦ Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hm 1)),
    fun m idx hidx ↦ ?_⟩
  have hL_spec : c_hi * (m : ℝ) ≤ η ^ L₁ m :=
    le_trans (h_exists m).choose_spec (pow_le_pow_right₀ h.one_lt_eta.le
      (Finset.le_sup (f := L₀) (Finset.mem_range.mpr (Nat.lt_succ_self m))))
  calc
    ∑ r : Fin m, (a (idx r) : ℝ)
        ≤ ∑ r : Fin m, c_hi * η ^ idx r := Finset.sum_le_sum fun r _ ↦ (hbounds (idx r) (hidx r)).2
    _ ≤ ∑ _r : Fin m, c_hi * η ^ Finset.univ.sup idx :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h.one_lt_eta.le (Finset.le_sup (Finset.mem_univ r))) hchi_pos.le
    _ = c_hi * (m : ℝ) * η ^ Finset.univ.sup idx := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ η ^ L₁ m * η ^ Finset.univ.sup idx :=
          mul_le_mul_of_nonneg_right hL_spec (pow_nonneg h.eta_pos.le _)
    _ = η ^ (Finset.univ.sup idx + L₁ m) := by rw [pow_add, mul_comm]

/-- Signed corollary of `exists_sum_upper_bound`: for any signs `ε r ∈ {-1, 1}`, the absolute value
of the signed sum is bounded by `η ^ (sup idx + L₁ m)`. -/
lemma abs_signed_sum_le_of_sum_upper_bound {L₁ : ℕ → ℕ}
    (hL₁ : ∀ (m : ℕ) (idx : Fin m → ℕ), (∀ r, 1 ≤ idx r) →
      (∑ r : Fin m, (a (idx r) : ℝ)) ≤ η ^ (Finset.univ.sup idx + L₁ m))
    {m : ℕ} {ε : Fin m → ℤ} (hε : ∀ r, ε r = 1 ∨ ε r = -1)
    {idx : Fin m → ℕ} (hidx : ∀ r, 1 ≤ idx r) :
    |∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)| ≤ η ^ (Finset.univ.sup idx + L₁ m) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_of_eq_of_le (Finset.sum_congr rfl fun r _ ↦ ?_) (hL₁ m idx hidx))
  rw [abs_mul, abs_of_nonneg (a := (a (idx r) : ℝ)) (Nat.cast_nonneg _)]
  rcases hε r with hr | hr <;> simp [hr]

/-- Every integer linear relation among powers of the dominant root `η` implies the same linear
relation among the terms of the sequence `a`. -/
theorem sum_eq_zero_of_pow_sum_eq_zero (h : HasDominantRootRepr a d hd P lam c η)
    {m : ℕ} (ε : Fin m → ℤ) (idx : Fin m → ℕ) (hidx : ∀ r, 1 ≤ idx r)
    (hη : ∑ r : Fin m, (ε r : ℝ) * η ^ idx r = 0) :
    ∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 := by
  let Q : ℚ[X] := ∑ r : Fin m, Polynomial.C (ε r : ℚ) * Polynomial.X ^ idx r
  have hQ_eval : ∀ z : ℂ, Polynomial.aeval z Q = ∑ r : Fin m, (ε r : ℂ) * z ^ idx r := fun z ↦ by
    simp [Q, map_sum, map_mul, map_pow]
  have hQ_eta : Polynomial.aeval (η : ℂ) Q = 0 := by
    rw [hQ_eval]
    have hcast : (∑ r : Fin m, (ε r : ℂ) * (η : ℂ) ^ idx r) =
        ((∑ r : Fin m, (ε r : ℝ) * η ^ idx r : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hη, Complex.ofReal_zero]
  let Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPq_irr : Irreducible Pq := h.irreducible_map_rat
  have hPq_eval : ∀ j : Fin d, Polynomial.aeval (lam j) Pq = 0 := fun j ↦ by
    have hcomp : Polynomial.aeval (lam j) Pq = Polynomial.aeval (lam j) P := by
      simp only [Pq, Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1
    rw [hcomp, h.aeval_eq_zero j]
  have hPq_eta : Polynomial.aeval (η : ℂ) Pq = 0 := h.lam_zero ▸ hPq_eval ⟨0, hd⟩
  have hmin_not_unit : ¬ IsUnit (minpoly ℚ (η : ℂ)) :=
    (minpoly.irreducible ⟨Pq * Polynomial.C Pq.leadingCoeff⁻¹,
      Polynomial.monic_mul_leadingCoeff_inv hPq_irr.ne_zero, by
        simp [Polynomial.eval₂_eq_eval_map, hPq_eta]⟩).not_isUnit
  rcases minpoly.dvd ℚ (η : ℂ) hPq_eta with ⟨u, hu⟩
  obtain ⟨uUnit, huUnit⟩ : IsUnit u := (hPq_irr.isUnit_or_isUnit hu).resolve_left hmin_not_unit
  have hPq_dvd_Q : Pq ∣ Q := by
    rcases minpoly.dvd ℚ (η : ℂ) hQ_eta with ⟨q, hq⟩
    refine ⟨(uUnit⁻¹ : ℚ[X]ˣ) * q, ?_⟩
    rw [hq, hu, ← huUnit, mul_assoc, ← mul_assoc (uUnit : ℚ[X]), Units.mul_inv, one_mul]
  have hQ_lam : ∀ j : Fin d, ∑ r : Fin m, (ε r : ℂ) * lam j ^ idx r = 0 := fun j ↦ by
    rcases hPq_dvd_Q with ⟨q, hq⟩; rw [← hQ_eval (lam j), hq, map_mul, hPq_eval j, zero_mul]
  have hC_zero : ((∑ r : Fin m, ε r * (a (idx r) : ℤ) : ℤ) : ℂ) = 0 := by
    push_cast
    calc ∑ r : Fin m, (ε r : ℂ) * (a (idx r) : ℂ)
          = ∑ r : Fin m, (ε r : ℂ) * ∑ j : Fin d, c j * lam j ^ idx r :=
            Finset.sum_congr rfl fun r _ ↦ by rw [h.repr (hidx r)]
      _ = ∑ j : Fin d, c j * ∑ r : Fin m, (ε r : ℂ) * lam j ^ idx r := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ j : Fin d, c j * 0 := Finset.sum_congr rfl fun j _ ↦ by rw [hQ_lam j]
      _ = 0 := by simp
  exact_mod_cast hC_zero
end Basic
end HasDominantRootRepr

/-! ### Tuple gaps -/

/-- The sorted version of a tuple `idx : Fin m → ℕ`, defined via `Tuple.sort`. -/
def sortedTuple {m : ℕ} (idx : Fin m → ℕ) : Fin m → ℕ := idx ∘ Tuple.sort idx
lemma sortedTuple_def {m : ℕ} (idx : Fin m → ℕ) : sortedTuple idx = idx ∘ Tuple.sort idx := rfl
/-- The sorted tuple is monotone. -/
lemma monotone_sortedTuple {m : ℕ} (idx : Fin m → ℕ) : Monotone (sortedTuple idx) :=
  Tuple.monotone_sort idx
@[simp] lemma sortedTuple_of_monotone {m : ℕ} {idx : Fin m → ℕ} (h : Monotone idx) :
    sortedTuple idx = idx := by rw [sortedTuple_def, Tuple.sort_eq_refl_iff_monotone.mpr h]; rfl
@[simp] lemma sortedTuple_comp_perm {m : ℕ} (idx : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    sortedTuple (idx ∘ σ) = sortedTuple idx := Tuple.comp_perm_comp_sort_eq_comp_sort

/-- The maximum consecutive gap of the sorted entries of a tuple `idx : Fin m → ℕ`
(equal to `0` when `m ≤ 1`). -/
def tupleGap {m : ℕ} (idx : Fin m → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (m - 1))).sup fun r ↦
    sortedTuple idx ⟨r.1 + 1, by omega⟩ - sortedTuple idx ⟨r.1, by omega⟩
lemma tupleGap_def {m : ℕ} (idx : Fin m → ℕ) :
    tupleGap idx = (Finset.univ : Finset (Fin (m - 1))).sup fun r ↦
      sortedTuple idx ⟨r.1 + 1, by omega⟩ - sortedTuple idx ⟨r.1, by omega⟩ := rfl
@[simp] lemma tupleGap_comp_perm {m : ℕ} (idx : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    tupleGap (idx ∘ σ) = tupleGap idx := by simp [tupleGap_def, sortedTuple_comp_perm]

/-- For a monotone tuple, `tupleGap` is the supremum of adjacent differences `idx (r+1) - idx r`. -/
lemma tupleGap_of_monotone {m : ℕ} {idx : Fin m → ℕ} (h : Monotone idx) :
    tupleGap idx = (Finset.univ : Finset (Fin (m - 1))).sup fun r ↦
      idx ⟨r.1 + 1, by omega⟩ - idx ⟨r.1, by omega⟩ := by
  simp [tupleGap_def, sortedTuple_of_monotone h]

/-- `tupleGap idx ≤ ℓ` iff every consecutive gap of the sorted tuple is at most `ℓ`. -/
lemma tupleGap_le_iff {m : ℕ} (idx : Fin m → ℕ) (ℓ : ℕ) :
    tupleGap idx ≤ ℓ ↔ ∀ (r : ℕ) (hr : r + 1 < m),
      sortedTuple idx ⟨r + 1, hr⟩ - sortedTuple idx ⟨r, by omega⟩ ≤ ℓ := by
  rw [tupleGap_def, Finset.sup_le_iff]
  exact ⟨fun h r hr ↦ h ⟨r, by omega⟩ (Finset.mem_univ _), fun h r _ ↦ h r.1 (by omega)⟩

/-- For a monotone tuple, `tupleGap idx ≤ ℓ` iff every adjacent difference is at most `ℓ`. -/
lemma tupleGap_le_iff_of_monotone {m : ℕ} {idx : Fin m → ℕ} (hmono : Monotone idx) (ℓ : ℕ) :
    tupleGap idx ≤ ℓ ↔ ∀ (r : ℕ) (hr : r + 1 < m), idx ⟨r + 1, hr⟩ - idx ⟨r, by omega⟩ ≤ ℓ := by
  rw [tupleGap_le_iff, sortedTuple_of_monotone hmono]

/-- For a monotone tuple with `tupleGap idx ≤ ℓ`, every entry is within `r * ℓ` of the minimum. -/
lemma monotone_sub_le_mul_tupleGap {m : ℕ} {idx : Fin m → ℕ} (hmono : Monotone idx)
    {ℓ : ℕ} (hgap : tupleGap idx ≤ ℓ) (r : Fin m) :
    idx r ≤ idx ⟨0, Nat.pos_of_ne_zero (Fin.pos r).ne'⟩ + r.1 * ℓ := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hstep := (tupleGap_le_iff_of_monotone hmono ℓ).mp hgap k hk
    have hle : idx ⟨k, hk'⟩ ≤ idx ⟨k + 1, hk⟩ := hmono (Fin.mk_le_mk.mpr (Nat.le_succ k))
    have hih : idx ⟨k, hk'⟩ ≤ idx ⟨0, Nat.pos_of_ne_zero (Nat.ne_of_gt (by omega : 0 < m))⟩ +
        k * ℓ := ih hk'
    calc idx ⟨k + 1, hk⟩ = idx ⟨k, hk'⟩ + (idx ⟨k + 1, hk⟩ - idx ⟨k, hk'⟩) := by omega
      _ ≤ (idx ⟨0, _⟩ + k * ℓ) + ℓ := by omega
      _ = idx ⟨0, _⟩ + (k + 1) * ℓ := by ring

/-- If `tupleGap idx > ℓ`, there exists a nonempty disjoint partition `J₁ ∪ J₂ = univ` separated by
more than `ℓ`. -/
lemma exists_partition_of_lt_tupleGap {m : ℕ} (idx : Fin m → ℕ) {ℓ : ℕ} (h : ℓ < tupleGap idx) :
    ∃ J₁ J₂ : Finset (Fin m), J₁.Nonempty ∧ J₂.Nonempty ∧
      Disjoint J₁ J₂ ∧ J₁ ∪ J₂ = Finset.univ ∧ ∀ r₁ ∈ J₁, ∀ r₂ ∈ J₂, idx r₁ + ℓ < idx r₂ := by
  classical
  have hnot : ¬ tupleGap idx ≤ ℓ := not_le.mpr h
  rw [tupleGap_le_iff] at hnot; push Not at hnot; obtain ⟨r, hr, hdiff⟩ := hnot
  let σ : Equiv.Perm (Fin m) := Tuple.sort idx
  let J₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ (σ.symm i).1 ≤ r
  let J₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ r < (σ.symm i).1
  refine ⟨J₁, J₂, ⟨σ ⟨r, by omega⟩, by simp [J₁]⟩, ⟨σ ⟨r + 1, hr⟩, by simp [J₂]⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  · ext i
    simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt _ _
  · intro r₁ hr₁ r₂ hr₂
    simp only [J₁, J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have h1 : idx r₁ ≤ sortedTuple idx ⟨r, by omega⟩ := by
      have hle : σ.symm r₁ ≤ ⟨r, by omega⟩ := Fin.mk_le_mk.mpr hr₁
      simpa [sortedTuple_def, σ] using monotone_sortedTuple idx hle
    have h2 : sortedTuple idx ⟨r + 1, hr⟩ ≤ idx r₂ := by
      have hle : ⟨r + 1, hr⟩ ≤ σ.symm r₂ := Fin.mk_le_mk.mpr hr₂
      simpa [sortedTuple_def, σ] using monotone_sortedTuple idx hle
    omega

/-- Conversely, if `Finset.univ` admits a nonempty disjoint partition separated by more than `ℓ`,
then `ℓ < tupleGap idx`. -/
lemma lt_tupleGap_of_partition {m : ℕ} (idx : Fin m → ℕ) {ℓ : ℕ}
    {J₁ J₂ : Finset (Fin m)} (h1 : J₁.Nonempty) (h2 : J₂.Nonempty)
    (hdisj : Disjoint J₁ J₂) (huniv : J₁ ∪ J₂ = Finset.univ)
    (hsep : ∀ r₁ ∈ J₁, ∀ r₂ ∈ J₂, idx r₁ + ℓ < idx r₂) : ℓ < tupleGap idx := by
  classical
  let σ : Equiv.Perm (Fin m) := Tuple.sort idx
  have hmem : ∀ k : Fin m, σ k ∈ J₁ ∨ σ k ∈ J₂ := fun k ↦
    Finset.mem_union.mp (huniv ▸ Finset.mem_univ (σ k))
  have h1_lt_2 : ∀ k₁ k₂ : Fin m, σ k₁ ∈ J₁ → σ k₂ ∈ J₂ → k₁ < k₂ := fun k₁ k₂ hk₁ hk₂ ↦ by
    by_contra hge
    have hne : k₁ ≠ k₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hk₁ (heq ▸ hk₂)
    have hval : idx (σ k₂) ≤ idx (σ k₁) := monotone_sortedTuple idx (le_of_not_gt hge)
    have := hsep (σ k₁) hk₁ (σ k₂) hk₂; exact hne (by omega)
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  let S₁ : Finset (Fin m) := Finset.univ.filter fun k ↦ σ k ∈ J₁
  have hS₁ : S₁.Nonempty := ⟨σ.symm a, by simp [S₁, ha]⟩
  let r : Fin m := S₁.max' hS₁
  have hr_mem : σ r ∈ J₁ := (Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁)).2
  have hr_succ_lt : r.1 + 1 < m :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (h1_lt_2 r (σ.symm b) hr_mem (by simpa using hb)))
      (σ.symm b).2
  let r' : Fin m := ⟨r.1 + 1, hr_succ_lt⟩
  have hr'_J₂ : σ r' ∈ J₂ := (hmem r').resolve_left fun hJ₁ ↦
    Nat.not_succ_le_self r.1 (Finset.le_max' S₁ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ₁⟩))
  have hgap_r : idx (σ r) + ℓ < idx (σ r') := hsep (σ r) hr_mem (σ r') hr'_J₂
  by_contra hle
  have hstep := (tupleGap_le_iff idx ℓ).mp (not_lt.mp hle) r.1 hr_succ_lt
  simp only [sortedTuple_def, Function.comp_apply, Fin.eta] at hstep
  change idx (σ r') - idx (σ r) ≤ ℓ at hstep; omega

/-- Restriction of a bounded-gap tuple to any subset `B : Finset (Fin m)` has gap at most
`m * tupleGap idx`. -/
lemma tupleGap_subtype_le {m : ℕ} (idx : Fin m → ℕ) (B : Finset (Fin m)) :
    tupleGap (fun r : Fin B.card ↦ idx (B.orderEmbOfFin rfl r)) ≤ m * tupleGap idx := by
  classical
  let e : Fin B.card ↪o Fin m := B.orderEmbOfFin rfl
  by_contra hgt
  obtain ⟨J₁, J₂, ⟨a, ha⟩, ⟨b, hb⟩, _, _, hsep⟩ :=
    exists_partition_of_lt_tupleGap (fun r ↦ idx (e r)) (lt_of_not_ge hgt)
  have hfar : idx (e a) + m * tupleGap idx < idx (e b) := hsep a ha b hb
  let σ : Equiv.Perm (Fin m) := Tuple.sort idx
  have hmono : Monotone (sortedTuple idx) := monotone_sortedTuple idx
  have hgap_self : tupleGap (sortedTuple idx) ≤ tupleGap idx := by
    simp [tupleGap_def, sortedTuple_of_monotone hmono]
  have hm_pos : 0 < m := Fin.pos (e a)
  have hmin_le : sortedTuple idx ⟨0, hm_pos⟩ ≤ idx (e a) := by
    have h0 : (⟨0, hm_pos⟩ : Fin m) ≤ σ.symm (e a) := Fin.mk_le_mk.mpr (Nat.zero_le _)
    simpa [sortedTuple_def, σ] using hmono h0
  have hmax_ge : idx (e b) ≤ sortedTuple idx ⟨0, hm_pos⟩ + (σ.symm (e b)).1 * tupleGap idx := by
    simpa [sortedTuple_def, σ] using monotone_sub_le_mul_tupleGap hmono hgap_self (σ.symm (e b))
  have hmul_le : (σ.symm (e b)).1 * tupleGap idx ≤ m * tupleGap idx :=
    Nat.mul_le_mul_right _ (le_of_lt (σ.symm (e b)).2)
  omega

/-! ### Section 6 structural lemmas -/

private lemma sum_orderEmb {m : ℕ} (J : Finset (Fin m)) {G : Type} [AddCommMonoid G]
    (f : Fin m → G) : ∑ r ∈ J, f r = ∑ t : Fin J.card, f (J.orderEmbOfFin rfl t) := by
  rw [← Finset.sum_image (f := f) (g := J.orderEmbOfFin rfl)
    (fun x _ y _ hxy ↦ (J.orderEmbOfFin rfl).injective hxy)]
  congr 1; ext x; simp

private lemma split_fin_sum {G : Type} [AddCommMonoid G] {M j k : ℕ} (hjk : j + k = M + 1)
    (f : Fin (M + 1) → G) :
    ∑ t : Fin (M + 1), f t =
      (∑ t : Fin j, f ⟨t.1, by omega⟩) + (∑ t : Fin k, f ⟨j + t.1, by omega⟩) := by
  rw [← Equiv.sum_comp (finCongr hjk) f, Fin.sum_univ_add]; congr 1

namespace HasDominantRootRepr
section Section6
variable {a : ℕ → ℕ} {d : ℕ} {hd : 0 < d} {P : ℤ[X]} {lam c : Fin d → ℂ} {η : ℝ}

private lemma inf'_eq_sortedTuple_zero {m : ℕ} (hm : 0 < m) (idx : Fin m → ℕ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) idx = sortedTuple idx ⟨0, hm⟩ := by
  refine le_antisymm (Finset.inf'_le idx (Finset.mem_univ (Tuple.sort idx ⟨0, hm⟩))) ?_
  rw [Finset.le_inf'_iff]; intro r _
  have hle : (⟨0, hm⟩ : Fin m) ≤ (Tuple.sort idx).symm r := Fin.mk_le_mk.mpr (Nat.zero_le _)
  simpa [sortedTuple_def] using monotone_sortedTuple idx hle

/-- Bounded-gap dichotomy: for fixed `m ≥ 1` and `ℓ`, whenever all indices are at least `K₂` and
have `tupleGap idx ≤ ℓ`, a zero-sum relation in `a` implies the same relation in powers of `η`,
and any nonzero signed sum is at least `η ^ (min idx - L₂)`. -/
theorem exists_bounded_gap_dichotomy (h : HasDominantRootRepr a d hd P lam c η)
    {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    ∃ L₂ K₂ : ℕ, ∀ (ε : Fin m → ℤ) (idx : Fin m → ℕ),
      (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, 1 ≤ idx r) → (∀ r, K₂ ≤ idx r) → tupleGap idx ≤ ℓ →
      ((∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 → ∑ r : Fin m, (ε r : ℝ) * η ^ idx r = 0) ∧
       (∑ r : Fin m, ε r * (a (idx r) : ℤ) ≠ 0 →
          η ^ (((Finset.univ.inf'
            (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) idx : ℕ) : ℤ) - (L₂ : ℤ)) ≤
            |∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)|)) := by
  classical
  have hη_pos : 0 < η := h.eta_pos
  have hc0_pos : 0 < ‖c ⟨0, hd⟩‖ := norm_pos_iff.mpr h.c_zero_ne_zero
  let val : (Fin m → Bool) × (Fin m → Fin (m * ℓ + 1)) → ℝ :=
    fun p ↦ |∑ r : Fin m, (if p.1 r then (1 : ℝ) else -1) * η ^ (p.2 r).1|
  let S : Finset ℝ := (Finset.univ.image val).filter (fun x ↦ 0 < x)
  let c0 : ℝ := if hS : S.Nonempty then S.min' hS else 1
  have hc0_val_pos : 0 < c0 := by
    dsimp only [c0]; split_ifs with hS
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    · exact zero_lt_one
  have hc0_le : ∀ (s : Fin m → Bool) (δ : Fin m → Fin (m * ℓ + 1)),
      val (s, δ) ≠ 0 → c0 ≤ val (s, δ) := fun s δ hne ↦ by
    have hmem : val (s, δ) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(s, δ), Finset.mem_univ _, rfl⟩,
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)⟩
    dsimp only [c0]; split_ifs with hS
    · exact Finset.min'_le S _ hmem
    · exact False.elim (hS ⟨val (s, δ), hmem⟩)
  obtain ⟨ρ, h1ρ, hρη, hlam_le⟩ := h.exists_subdominant_bound
  let S_c : ℝ := ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, ‖c j‖
  let C'' : ℝ := S_c * (m : ℝ) * ρ ^ (m * ℓ)
  have hC''_nn : 0 ≤ C'' := by
    have : 0 ≤ S_c := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity
  have hratio_lt : ρ / η < 1 := (div_lt_one hη_pos).mpr hρη
  have hratio_nn : 0 ≤ ρ / η := div_nonneg (le_trans zero_le_one h1ρ.le) hη_pos.le
  have h_tendsto : Filter.Tendsto (fun k : ℕ ↦ C'' * (ρ / η) ^ k) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C''
  have hhalf_pos : 0 < (c0 * ‖c ⟨0, hd⟩‖) / 2 := by positivity
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp h_tendsto) ((c0 * ‖c ⟨0, hd⟩‖) / 2) hhalf_pos
  obtain ⟨L₂, hL₂⟩ := h.exists_pow_ge (2 / (c0 * ‖c ⟨0, hd⟩‖))
  have hL₂_le : η ^ (-(L₂ : ℤ)) ≤ (c0 * ‖c ⟨0, hd⟩‖) / 2 := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (pow_pos hη_pos L₂) hhalf_pos]
    simpa [div_eq_mul_inv] using hL₂
  refine ⟨L₂, K₂, fun ε idx hε hidx1 hidxK hgap ↦ ?_⟩
  let σ : Equiv.Perm (Fin m) := Tuple.sort idx
  let idx' : Fin m → ℕ := sortedTuple idx; let ε' : Fin m → ℤ := ε ∘ σ
  have hmono : Monotone idx' := monotone_sortedTuple idx
  have hgap' : tupleGap idx' ≤ ℓ := by simpa [idx', sortedTuple_def] using hgap
  have hε' : ∀ r, ε' r = 1 ∨ ε' r = -1 := fun r ↦ hε (σ r)
  have hidx1' : ∀ r, 1 ≤ idx' r := fun r ↦ hidx1 (σ r)
  have hidxK' : ∀ r, K₂ ≤ idx' r := fun r ↦ hidxK (σ r)
  have hsum_aR_eq : (∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)) =
      ∑ r : Fin m, (ε' r : ℝ) * (a (idx' r) : ℝ) :=
    (Equiv.sum_comp σ fun r ↦ (ε r : ℝ) * (a (idx r) : ℝ)).symm
  have hsum_eta_eq : (∑ r : Fin m, (ε r : ℝ) * η ^ idx r) = ∑ r : Fin m, (ε' r : ℝ) * η ^ idx' r :=
    (Equiv.sum_comp σ fun r ↦ (ε r : ℝ) * η ^ idx r).symm
  let i0 : ℕ := idx' ⟨0, hm⟩
  have hle_i0 : ∀ r : Fin m, i0 ≤ idx' r := fun r ↦ hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hdiff_lt : ∀ r : Fin m, idx' r - i0 < m * ℓ + 1 := fun r ↦ by
    have := monotone_sub_le_mul_tupleGap hmono hgap' r
    have := Nat.mul_le_mul_right ℓ (le_of_lt r.2); omega
  let s : Fin m → Bool := fun r ↦ decide (ε' r = 1)
  let δ : Fin m → Fin (m * ℓ + 1) := fun r ↦ ⟨idx' r - i0, hdiff_lt r⟩
  have hfactor : ∑ r : Fin m, (ε' r : ℝ) * η ^ idx' r =
      η ^ i0 * ∑ r : Fin m, (if s r then (1 : ℝ) else -1) * η ^ (δ r).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsign : (ε' r : ℝ) = if s r then (1 : ℝ) else -1 := by
      rcases hε' r with hr | hr <;> simp [s, hr]
    rw [hsign, show idx' r = i0 + (δ r).1 from (Nat.add_sub_of_le (hle_i0 r)).symm, pow_add]; ring
  have hquant : ∑ r : Fin m, (ε' r : ℝ) * η ^ idx' r ≠ 0 →
      η ^ ((i0 : ℤ) - (L₂ : ℤ)) ≤ |∑ r : Fin m, (ε' r : ℝ) * (a (idx' r) : ℝ)| := fun hne_eta ↦ by
    have hval_ne : val (s, δ) ≠ 0 := fun hzero ↦ hne_eta (by
      rw [hfactor, abs_eq_zero.mp hzero, mul_zero])
    have hprinc : c0 * ‖c ⟨0, hd⟩‖ * η ^ i0 ≤
        ‖c ⟨0, hd⟩ * ∑ r : Fin m, (ε' r : ℂ) * (η : ℂ) ^ idx' r‖ := by
      have hcast : (∑ r : Fin m, (ε' r : ℂ) * (η : ℂ) ^ idx' r) =
          ((∑ r : Fin m, (ε' r : ℝ) * η ^ idx' r : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, hfactor, abs_mul,
        abs_of_nonneg (pow_nonneg hη_pos.le i0)]
      calc c0 * ‖c ⟨0, hd⟩‖ * η ^ i0 = ‖c ⟨0, hd⟩‖ * (η ^ i0 * c0) := by ring
        _ ≤ ‖c ⟨0, hd⟩‖ * (η ^ i0 * val (s, δ)) := by gcongr; exact hc0_le s δ hval_ne
    have hrem : ‖∑ j ∈ Finset.univ.erase ⟨0, hd⟩,
          c j * ∑ r : Fin m, (ε' r : ℂ) * lam j ^ idx' r‖ ≤ C'' * ρ ^ i0 := by
      refine le_trans (norm_sum_le _ _) (le_of_le_of_eq (Finset.sum_le_sum
        (g := fun j ↦ ‖c j‖ * ((m : ℝ) * ρ ^ (i0 + m * ℓ))) fun j hj ↦ ?_) ?_)
      · rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine le_trans (norm_sum_le _ _) (le_of_le_of_eq
          (Finset.sum_le_sum (g := fun _ ↦ ρ ^ (i0 + m * ℓ)) fun r _ ↦ ?_) ?_)
        · rw [norm_mul, norm_pow]
          have hε_norm : ‖(ε' r : ℂ)‖ = 1 := by rcases hε' r with hr | hr <;> simp [hr]
          rw [hε_norm, one_mul]
          exact le_trans
            (pow_le_pow_left₀ (norm_nonneg _) (hlam_le j (Finset.ne_of_mem_erase hj)) _)
            (pow_le_pow_right₀ h1ρ.le (by have := hdiff_lt r; omega))
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · rw [← Finset.sum_mul, pow_add]; dsimp only [C'', S_c]; ring
    have hdecomp : (∑ r : Fin m, (ε' r : ℂ) * (a (idx' r) : ℂ)) =
        c ⟨0, hd⟩ * (∑ r : Fin m, (ε' r : ℂ) * (η : ℂ) ^ idx' r) +
        ∑ j ∈ Finset.univ.erase ⟨0, hd⟩, c j * (∑ r : Fin m, (ε' r : ℂ) * lam j ^ idx' r) := by
      calc ∑ r : Fin m, (ε' r : ℂ) * (a (idx' r) : ℂ)
            = ∑ r : Fin m, (ε' r : ℂ) * ∑ j : Fin d, c j * lam j ^ idx' r :=
              Finset.sum_congr rfl fun r _ ↦ by rw [h.repr (hidx1' r)]
        _ = ∑ j : Fin d, c j * ∑ r : Fin m, (ε' r : ℂ) * lam j ^ idx' r := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
        _ = _ := by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd⟩)]; simp_rw [h.lam_zero]
    have habs_eq : |∑ r : Fin m, (ε' r : ℝ) * (a (idx' r) : ℝ)| =
        ‖∑ r : Fin m, (ε' r : ℂ) * (a (idx' r) : ℂ)‖ := by
      have hcast : (∑ r : Fin m, (ε' r : ℂ) * (a (idx' r) : ℂ)) =
          ((∑ r : Fin m, (ε' r : ℝ) * (a (idx' r) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have htri := norm_sub_norm_le_norm_add
      (c ⟨0, hd⟩ * (∑ r : Fin m, (ε' r : ℂ) * (η : ℂ) ^ idx' r))
      (∑ j ∈ Finset.univ.erase ⟨0, hd⟩, c j * (∑ r : Fin m, (ε' r : ℂ) * lam j ^ idx' r))
    rw [← hdecomp] at htri
    have hsmall : C'' * (ρ / η) ^ i0 < (c0 * ‖c ⟨0, hd⟩‖) / 2 := by
      have hdist := hK₂ i0 (hidxK' ⟨0, hm⟩)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC''_nn (pow_nonneg hratio_nn i0))] at hdist
    have hrem_mul : C'' * ρ ^ i0 ≤ ((c0 * ‖c ⟨0, hd⟩‖) / 2) * η ^ i0 := by
      have h1 : (ρ / η) ^ i0 * η ^ i0 = ρ ^ i0 := by
        rw [div_pow, div_mul_cancel₀ (ρ ^ i0) (pow_ne_zero i0 hη_pos.ne')]
      have hρ_eq : C'' * ρ ^ i0 = (C'' * (ρ / η) ^ i0) * η ^ i0 := by
        rw [mul_assoc C'' ((ρ / η) ^ i0) (η ^ i0), h1]
      exact hρ_eq ▸ mul_le_mul_of_nonneg_right hsmall.le (pow_nonneg hη_pos.le i0)
    rw [habs_eq, sub_eq_add_neg, zpow_add₀ hη_pos.ne', zpow_natCast, mul_comm (η ^ (i0 : ℕ))]
    linarith [mul_le_mul_of_nonneg_right hL₂_le (pow_nonneg hη_pos.le i0)]
  refine ⟨fun hsum_zero ↦ ?_, fun hsum_ne ↦ ?_⟩
  · rw [hsum_eta_eq]; by_contra hne_eta
    have hge := hquant hne_eta
    have hcast : (∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)) =
        ((∑ r : Fin m, ε r * (a (idx r) : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [← hsum_aR_eq, hcast, hsum_zero, Int.cast_zero, abs_zero] at hge
    exact not_lt_of_ge hge (zpow_pos hη_pos _)
  · rw [inf'_eq_sortedTuple_zero hm idx, hsum_aR_eq]
    exact hquant fun heq ↦ hsum_ne (h.sum_eq_zero_of_pow_sum_eq_zero ε idx hidx1
      (hsum_eta_eq.trans heq))

private lemma exists_sum_dichotomy_up_to (h : HasDominantRootRepr a d hd P lam c η) (M : ℕ) :
    ∃ L K : ℕ, ∀ (m : ℕ) (hm : 1 ≤ m), m ≤ M → ∀ (ε : Fin m → ℤ) (idx : Fin m → ℕ),
      (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, K < idx r) →
      ((∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 ∧ ∑ r : Fin m, (ε r : ℝ) * η ^ idx r = 0) ∨
        η ^ (((Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) idx : ℕ) : ℤ) - (L : ℤ)) ≤
          |∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)|) := by
  classical
  have hη_pos : 0 < η := h.eta_pos; have hη1 : 1 < η := h.one_lt_eta
  obtain ⟨c_lo, _, hclo_pos, _, hbounds⟩ := h.exists_exp_bounds
  obtain ⟨L₁, hL₁_mono, hL₁⟩ := h.exists_sum_upper_bound
  obtain ⟨L_base, hL_base⟩ := h.exists_pow_ge (1 / c_lo)
  have hL_base_le : η ^ (-(L_base : ℤ)) ≤ c_lo := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (pow_pos hη_pos L_base) hclo_pos]
    simpa [one_div] using hL_base
  obtain ⟨L_gap, hL_gap⟩ := h.exists_pow_ge (1 / (η - 1))
  have hL_gap_le : η ^ (-(L_gap : ℤ)) ≤ η - 1 := by
    rw [zpow_neg, zpow_natCast, inv_le_comm₀ (pow_pos hη_pos L_gap) (sub_pos.mpr hη1)]
    simpa [one_div] using hL_gap
  induction M with
  | zero => exact ⟨0, 0, fun m hm hm0 ↦ by omega⟩
  | succ M ih =>
    obtain ⟨L', K', hIH⟩ := ih; let ℓ : ℕ := L₁ M + L'
    obtain ⟨L₂, K₂, hLem53⟩ := h.exists_bounded_gap_dichotomy (m := M + 1) (Nat.succ_pos M) ℓ
    let L_new : ℕ := max (max L' L_base) (max L₂ L_gap); let K_new : ℕ := max K' K₂
    refine ⟨L_new, K_new, fun m hm hmle ε idx hε hidxK ↦ ?_⟩
    by_cases hmM : m ≤ M
    · rcases hIH m hm hmM ε idx hε
          (fun r ↦ lt_of_le_of_lt (le_max_left _ _) (hidxK r)) with h0 | hbig
      · exact Or.inl h0
      · have hL' : L' ≤ L_new := le_trans (le_max_left _ _) (le_max_left _ _)
        exact Or.inr (le_trans (zpow_le_zpow_right₀ hη1.le (by omega)) hbig)
    · have hm_eq : m = M + 1 := by omega
      subst hm_eq
      by_cases hM0 : M = 0
      · subst hM0; right
        have h1 : 1 ≤ idx 0 := by have := hidxK 0; omega
        have hinf : Finset.univ.inf'
            (Finset.univ_nonempty_iff.mpr ⟨(⟨0, Nat.succ_pos 0⟩ : Fin 1)⟩) idx = idx 0 := by simp
        rw [hinf, Fin.sum_univ_one, abs_mul,
          abs_of_nonneg (a := (a (idx 0) : ℝ)) (Nat.cast_nonneg _)]
        have hε0 : |(ε 0 : ℝ)| = 1 := by rcases hε 0 with hr | hr <;> simp [hr]
        rw [hε0, one_mul]
        have hLbase : L_base ≤ L_new := le_trans (le_max_right _ _) (le_max_left _ _)
        have hexp0 : (idx 0 : ℤ) - L_new ≤ idx 0 - L_base := by omega
        refine le_trans (zpow_le_zpow_right₀ hη1.le hexp0) ?_
        rw [sub_eq_add_neg, zpow_add₀ hη_pos.ne', zpow_natCast, mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right hL_base_le (pow_nonneg hη_pos.le _))
          (hbounds (idx 0) h1).1
      · let σ : Equiv.Perm (Fin (M + 1)) := Tuple.sort idx
        let idx' : Fin (M + 1) → ℕ := sortedTuple idx; let ε' : Fin (M + 1) → ℤ := ε ∘ σ
        have hmono : Monotone idx' := monotone_sortedTuple idx
        have hε' : ∀ r, ε' r = 1 ∨ ε' r = -1 := fun r ↦ hε (σ r)
        have hidxK' : ∀ r, K_new < idx' r := fun r ↦ hidxK (σ r)
        have hidx1' : ∀ r, 1 ≤ idx' r := fun r ↦ by have := hidxK' r; omega
        rw [← Equiv.sum_comp σ fun r ↦ ε r * (a (idx r) : ℤ),
          ← Equiv.sum_comp σ fun r ↦ (ε r : ℝ) * (a (idx r) : ℝ),
          ← Equiv.sum_comp σ fun r ↦ (ε r : ℝ) * η ^ idx r,
          inf'_eq_sortedTuple_zero (Nat.succ_pos M) idx]
        change (∑ r, ε' r * (a (idx' r) : ℤ) = 0 ∧ ∑ r, (ε' r : ℝ) * η ^ idx' r = 0) ∨
          η ^ ((idx' ⟨0, Nat.succ_pos M⟩ : ℤ) - (L_new : ℤ)) ≤
            |∑ r, (ε' r : ℝ) * (a (idx' r) : ℝ)|
        by_cases hgap : tupleGap idx' ≤ ℓ
        · have h53 := hLem53 ε' idx' hε' hidx1'
            (fun r ↦ le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hidxK' r))) hgap
          by_cases h0 : ∑ r : Fin (M + 1), ε' r * (a (idx' r) : ℤ) = 0
          · exact Or.inl ⟨h0, h53.1 h0⟩
          · right; have hbig := h53.2 h0
            rw [inf'_eq_sortedTuple_zero (Nat.succ_pos M) idx', sortedTuple_of_monotone hmono]
              at hbig
            have hL2 : L₂ ≤ L_new := le_trans (le_max_left _ _) (le_max_right _ _)
            exact le_trans (zpow_le_zpow_right₀ hη1.le (by omega)) hbig
        · rw [tupleGap_le_iff_of_monotone hmono ℓ] at hgap; push Not at hgap
          obtain ⟨r, hr, hdiff⟩ := hgap
          let j : ℕ := r + 1; let k : ℕ := M + 1 - j
          have hjk : j + k = M + 1 := by omega
          have hj1 : 1 ≤ j := Nat.succ_pos r
          have hjM : j ≤ M := by omega
          have hk1 : 1 ≤ k := by omega
          have hkM : k ≤ M := by omega
          let ε_L : Fin j → ℤ := fun t ↦ ε' ⟨t.1, by omega⟩
          let idx_L : Fin j → ℕ := fun t ↦ idx' ⟨t.1, by omega⟩
          let ε_R : Fin k → ℤ := fun t ↦ ε' ⟨j + t.1, by omega⟩
          let idx_R : Fin k → ℕ := fun t ↦ idx' ⟨j + t.1, by omega⟩
          rcases hIH k hk1 hkM ε_R idx_R (fun t ↦ hε' ⟨j + t.1, by omega⟩)
              (fun t ↦ lt_of_le_of_lt (le_max_left _ _) (hidxK' ⟨j + t.1, by omega⟩)) with
            ⟨hRa0, hReta0⟩ | hRbig
          · have hL := hIH j hj1 hjM ε_L idx_L (fun t ↦ hε' ⟨t.1, by omega⟩)
              (fun t ↦ lt_of_le_of_lt (le_max_left _ _) (hidxK' ⟨t.1, by omega⟩))
            have hRaR0 : (∑ t : Fin k, (ε_R t : ℝ) * (a (idx_R t) : ℝ)) = 0 := by
              have hcast : (∑ t : Fin k, (ε_R t : ℝ) * (a (idx_R t) : ℝ)) =
                  ((∑ t : Fin k, ε_R t * (a (idx_R t) : ℤ) : ℤ) : ℝ) := by push_cast; rfl
              rw [hcast, hRa0, Int.cast_zero]
            rw [split_fin_sum hjk (fun t ↦ ε' t * (a (idx' t) : ℤ)),
              split_fin_sum hjk (fun t ↦ (ε' t : ℝ) * (a (idx' t) : ℝ)),
              split_fin_sum hjk (fun t ↦ (ε' t : ℝ) * η ^ idx' t)]
            change ((∑ t, ε_L t * (a (idx_L t) : ℤ)) + (∑ t, ε_R t * (a (idx_R t) : ℤ)) = 0 ∧
              (∑ t, (ε_L t : ℝ) * η ^ idx_L t) + (∑ t, (ε_R t : ℝ) * η ^ idx_R t) = 0) ∨
              η ^ ((idx' ⟨0, Nat.succ_pos M⟩ : ℤ) - (L_new : ℤ)) ≤
                |(∑ t, (ε_L t : ℝ) * (a (idx_L t) : ℝ)) + (∑ t, (ε_R t : ℝ) * (a (idx_R t) : ℝ))|
            rw [hRa0, hReta0, hRaR0, add_zero, add_zero, add_zero]
            rcases hL with hL0 | hLbig
            · exact Or.inl hL0
            · right
              have hmonoL : Monotone idx_L := fun _ _ hxy ↦ hmono (Fin.mk_le_mk.mpr hxy)
              rw [inf'_eq_sortedTuple_zero hj1 idx_L, sortedTuple_of_monotone hmonoL] at hLbig
              have hidx0 : idx_L ⟨0, hj1⟩ = idx' ⟨0, Nat.succ_pos M⟩ := rfl
              rw [hidx0] at hLbig
              have hL' : L' ≤ L_new := le_trans (le_max_left _ _) (le_max_left _ _)
              exact le_trans (zpow_le_zpow_right₀ hη1.le (by omega)) hLbig
          · right
            have hmonoR : Monotone idx_R := fun _ _ hxy ↦
              hmono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hxy j))
            rw [inf'_eq_sortedTuple_zero hk1 idx_R, sortedTuple_of_monotone hmonoR] at hRbig
            have hL_upper : |∑ t : Fin j, (ε_L t : ℝ) * (a (idx_L t) : ℝ)| ≤
                η ^ (idx' ⟨r, by omega⟩ + L₁ M) :=
              le_trans (abs_signed_sum_le_of_sum_upper_bound hL₁
                (fun t ↦ hε' ⟨t.1, by omega⟩) (fun t ↦ hidx1' ⟨t.1, by omega⟩))
                (pow_le_pow_right₀ hη1.le (Nat.add_le_add
                  (Finset.sup_le fun t _ ↦ hmono (Fin.mk_le_mk.mpr (by omega))) (hL₁_mono hjM)))
            have htri : |∑ t : Fin k, (ε_R t : ℝ) * (a (idx_R t) : ℝ)| -
                |∑ t : Fin j, (ε_L t : ℝ) * (a (idx_L t) : ℝ)| ≤
                |∑ t : Fin (M + 1), (ε' t : ℝ) * (a (idx' t) : ℝ)| := by
              rw [split_fin_sum hjk (fun t ↦ (ε' t : ℝ) * (a (idx' t) : ℝ)), add_comm]
              simpa [Real.norm_eq_abs] using norm_sub_norm_le_norm_add
                (∑ t : Fin k, (ε_R t : ℝ) * (a (idx_R t) : ℝ))
                (∑ t : Fin j, (ε_L t : ℝ) * (a (idx_L t) : ℝ))
            have hpow_ge : η ^ (idx' ⟨r, by omega⟩ + L₁ M) * η ≤
                η ^ ((idx_R ⟨0, hk1⟩ : ℤ) - (L' : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add_one₀ hη_pos.ne']; refine zpow_le_zpow_right₀ hη1.le ?_
              have : idx' ⟨r, by omega⟩ ≤ idx' ⟨j, by omega⟩ :=
                hmono (Fin.mk_le_mk.mpr (Nat.le_succ r))
              dsimp only [idx_R, j, ℓ] at hdiff ⊢; simp only [Nat.add_zero]; omega
            have hLgap : L_gap ≤ L_new := le_trans (le_max_right _ _) (le_max_right _ _)
            have hi0_le : idx' ⟨0, Nat.succ_pos M⟩ ≤ idx' ⟨r, by omega⟩ + L₁ M :=
              le_trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))) (Nat.le_add_right _ _)
            have hlow_ge : η ^ ((idx' ⟨0, Nat.succ_pos M⟩ : ℤ) - (L_new : ℤ)) ≤
                η ^ (idx' ⟨r, by omega⟩ + L₁ M) * (η - 1) := by
              have hexp1 : (idx' ⟨0, Nat.succ_pos M⟩ : ℤ) - L_new ≤
                  idx' ⟨0, Nat.succ_pos M⟩ - L_gap := by omega
              refine le_trans (zpow_le_zpow_right₀ hη1.le hexp1) ?_
              rw [sub_eq_add_neg, zpow_add₀ hη_pos.ne', zpow_natCast]
              exact mul_le_mul (pow_le_pow_right₀ hη1.le hi0_le) hL_gap_le
                (zpow_nonneg hη_pos.le _) (pow_nonneg hη_pos.le _)
            linarith

/-- Unconditional zero-or-large dichotomy: there exist monotone functions `L₃, K₃ : ℕ → ℕ` such
that for every `m ≥ 1`, signs `ε ∈ {-1, 1}^m`, and indices strictly greater than `K₃ m`, either
both sums vanish simultaneously or the signed sum of `a` has magnitude at least
`η ^ (min idx - L₃ m)`. -/
theorem exists_sum_dichotomy (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ L₃ K₃ : ℕ → ℕ, Monotone L₃ ∧ Monotone K₃ ∧
      ∀ (m : ℕ) (hm : 1 ≤ m) (ε : Fin m → ℤ) (idx : Fin m → ℕ),
        (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, K₃ m < idx r) →
        ((∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 ∧ ∑ r : Fin m, (ε r : ℝ) * η ^ idx r = 0) ∨
          η ^ (((Finset.univ.inf'
            (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm⟩ : Fin m)⟩) idx : ℕ) : ℤ) - (L₃ m : ℤ)) ≤
            |∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)|) := by
  let L₀ : ℕ → ℕ := fun m ↦ (h.exists_sum_dichotomy_up_to m).choose
  let K₀ : ℕ → ℕ := fun m ↦ (h.exists_sum_dichotomy_up_to m).choose_spec.choose
  let L₃ : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup L₀
  let K₃ : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup K₀
  refine ⟨L₃, K₃,
    fun _ _ hm ↦ Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hm 1)),
    fun _ _ hm ↦ Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hm 1)),
    fun m hm ε idx hε hidxK ↦ ?_⟩
  have hK0_le : K₀ m ≤ K₃ m := Finset.le_sup (f := K₀) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hL0_le : (h.exists_sum_dichotomy_up_to m).choose ≤ L₃ m :=
    Finset.le_sup (f := L₀) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rcases (h.exists_sum_dichotomy_up_to m).choose_spec.choose_spec m hm le_rfl ε idx hε
      (fun r ↦ lt_of_le_of_lt hK0_le (hidxK r)) with h0 | hbig
  · exact Or.inl h0
  · exact Or.inr (le_trans (zpow_le_zpow_right₀ h.one_lt_eta.le (by omega)) hbig)

/-- Large-gap splitting (partition form): there exists a monotone function `L₄ : ℕ → ℕ` such that
whenever a zero-sum relation of length `m` is partitioned into two sets `J₁, J₂` separated by more
than `L₄ m`, both partial sums vanish individually. -/
theorem exists_large_gap_split_partition (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ L₄ : ℕ → ℕ, Monotone L₄ ∧
      ∀ (m : ℕ) (ε : Fin m → ℤ) (idx : Fin m → ℕ),
        (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, 1 ≤ idx r) →
        ∀ (J₁ J₂ : Finset (Fin m)), Disjoint J₁ J₂ → J₁ ∪ J₂ = Finset.univ →
          (∀ r₁ ∈ J₁, ∀ r₂ ∈ J₂, idx r₁ + L₄ m < idx r₂) →
          ∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 →
          (∑ r ∈ J₁, ε r * (a (idx r) : ℤ) = 0 ∧ ∑ r ∈ J₂, ε r * (a (idx r) : ℤ) = 0) := by
  classical
  have hη1 : 1 < η := h.one_lt_eta
  obtain ⟨L₁, hL₁_mono, hL₁⟩ := h.exists_sum_upper_bound
  obtain ⟨L₃, K₃, hL₃_mono, hK₃_mono, hL₃⟩ := h.exists_sum_dichotomy
  let L₄ : ℕ → ℕ := fun m ↦ max (L₃ m + L₁ m) (K₃ m)
  refine ⟨L₄, fun _ _ hm ↦ max_le_max (Nat.add_le_add (hL₃_mono hm) (hL₁_mono hm)) (hK₃_mono hm),
    fun m ε idx hε hidx1 J₁ J₂ hdisj huniv hsep hsum0 ↦ ?_⟩
  have hsum_split : (∑ r : Fin m, ε r * (a (idx r) : ℤ)) =
      (∑ r ∈ J₁, ε r * (a (idx r) : ℤ)) + (∑ r ∈ J₂, ε r * (a (idx r) : ℤ)) := by
    rw [← Finset.sum_union hdisj, huniv]
  by_cases hJ₁ : J₁ = ∅
  · subst hJ₁; simp only [Finset.sum_empty, zero_add] at hsum_split
    exact ⟨Finset.sum_empty, hsum_split.symm.trans hsum0⟩
  by_cases hJ₂ : J₂ = ∅
  · subst hJ₂; simp only [Finset.sum_empty, add_zero] at hsum_split
    exact ⟨hsum_split.symm.trans hsum0, Finset.sum_empty⟩
  have hJ₁_ne : J₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ₁
  have hJ₂_ne : J₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ₂
  let e₁ : Fin J₁.card ↪o Fin m := J₁.orderEmbOfFin rfl
  let e₂ : Fin J₂.card ↪o Fin m := J₂.orderEmbOfFin rfl
  have hm₁ : 1 ≤ J₁.card := Finset.card_pos.mpr hJ₁_ne
  have hm₂ : 1 ≤ J₂.card := Finset.card_pos.mpr hJ₂_ne
  have hcard₁ : J₁.card ≤ m := le_trans (Finset.card_le_univ J₁) (by simp)
  have hcard₂ : J₂.card ≤ m := le_trans (Finset.card_le_univ J₂) (by simp)
  let ε₁ : Fin J₁.card → ℤ := fun t ↦ ε (e₁ t); let idx₁ : Fin J₁.card → ℕ := fun t ↦ idx (e₁ t)
  let ε₂ : Fin J₂.card → ℤ := fun t ↦ ε (e₂ t); let idx₂ : Fin J₂.card → ℕ := fun t ↦ idx (e₂ t)
  obtain ⟨r₁0, hr₁0⟩ := hJ₁_ne
  have hidx₂_gt : ∀ t : Fin J₂.card, K₃ J₂.card < idx₂ t := fun t ↦ by
    have h1 : idx r₁0 + L₄ m < idx₂ t := hsep r₁0 hr₁0 (e₂ t) (Finset.orderEmbOfFin_mem J₂ rfl t)
    have hKle : K₃ J₂.card ≤ L₄ m := le_trans (hK₃_mono hcard₂) (le_max_right _ _); omega
  rcases hL₃ J₂.card hm₂ ε₂ idx₂ (fun t ↦ hε (e₂ t)) hidx₂_gt with ⟨h2zero, _⟩ | h2big
  · rw [← sum_orderEmb J₂ (fun r ↦ ε r * (a (idx r) : ℤ))] at h2zero
    exact ⟨by linarith, h2zero⟩
  · exfalso
    have h1_upper : |∑ t : Fin J₁.card, (ε₁ t : ℝ) * (a (idx₁ t) : ℝ)| ≤
        η ^ (Finset.univ.sup idx₁ + L₁ m) :=
      le_trans (abs_signed_sum_le_of_sum_upper_bound hL₁ (fun t ↦ hε (e₁ t)) (fun t ↦ hidx1 (e₁ t)))
        (pow_le_pow_right₀ hη1.le (Nat.add_le_add_left (hL₁_mono hcard₁) _))
    have hsup_lt : Finset.univ.sup idx₁ + L₄ m <
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm₂⟩ : Fin J₂.card)⟩) idx₂ := by
      rw [Finset.lt_inf'_iff]; intro t₂ _
      obtain ⟨t₁, _, ht₁⟩ := Finset.exists_mem_eq_sup Finset.univ
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm₁⟩ : Fin J₁.card)⟩) idx₁
      exact ht₁ ▸ hsep (e₁ t₁) (Finset.orderEmbOfFin_mem J₁ rfl t₁)
        (e₂ t₂) (Finset.orderEmbOfFin_mem J₂ rfl t₂)
    have hstrict : η ^ (Finset.univ.sup idx₁ + L₁ m) <
        η ^ (((Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hm₂⟩ : Fin J₂.card)⟩) idx₂ : ℕ) : ℤ) -
            (L₃ J₂.card : ℤ)) := by
      rw [← zpow_natCast]; refine zpow_lt_zpow_right₀ hη1 ?_
      have hL31 : L₃ J₂.card + L₁ m ≤ L₄ m :=
        le_trans (Nat.add_le_add_right (hL₃_mono hcard₂) (L₁ m)) (le_max_left _ (K₃ m))
      omega
    have hsumR_zero : (∑ t : Fin J₁.card, (ε₁ t : ℝ) * (a (idx₁ t) : ℝ)) +
        (∑ t : Fin J₂.card, (ε₂ t : ℝ) * (a (idx₂ t) : ℝ)) = 0 := by
      change (∑ t : Fin J₁.card, (ε (e₁ t) : ℝ) * (a (idx (e₁ t)) : ℝ)) +
        (∑ t : Fin J₂.card, (ε (e₂ t) : ℝ) * (a (idx (e₂ t)) : ℝ)) = 0
      rw [← sum_orderEmb J₁ (fun r ↦ (ε r : ℝ) * (a (idx r) : ℝ)),
        ← sum_orderEmb J₂ (fun r ↦ (ε r : ℝ) * (a (idx r) : ℝ)), ← Finset.sum_union hdisj, huniv]
      have hcast : (∑ r : Fin m, (ε r : ℝ) * (a (idx r) : ℝ)) =
          ((∑ r : Fin m, ε r * (a (idx r) : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, hsum0, Int.cast_zero]
    rw [eq_neg_of_add_eq_zero_right hsumR_zero, abs_neg] at h2big
    linarith
/-- Large-gap splitting (monotone index form): if `idx` is monotone and has a gap strictly greater
than `L₄ m` between index `j - 1` and index `j`, then any zero-sum relation splits into two
zero-sum relations below and above the gap. -/
theorem exists_large_gap_split (h : HasDominantRootRepr a d hd P lam c η) :
    ∃ L₄ : ℕ → ℕ, Monotone L₄ ∧
      ∀ (m : ℕ) (ε : Fin m → ℤ) (idx : Fin m → ℕ),
        (∀ r, ε r = 1 ∨ ε r = -1) → (∀ r, 1 ≤ idx r) → Monotone idx →
        ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m),
          idx ⟨j - 1, lt_trans (Nat.sub_lt hj1 zero_lt_one) hjm⟩ + L₄ m < idx ⟨j, hjm⟩ →
          ∑ r : Fin m, ε r * (a (idx r) : ℤ) = 0 →
          (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r.1 < j), ε r * (a (idx r) : ℤ) = 0 ∧
           ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ j ≤ r.1), ε r * (a (idx r) : ℤ) = 0) := by
  classical
  obtain ⟨L₄, hL₄_mono, hsplit⟩ := h.exists_large_gap_split_partition
  refine ⟨L₄, hL₄_mono, fun m ε idx hε hidx1 hmono j hj1 hjm hgap hsum0 ↦
    hsplit m ε idx hε hidx1 _ _ ?_ ?_ ?_ hsum0⟩
  · rw [Finset.disjoint_left]; intro r hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂; omega
  · ext r; simp [lt_or_ge r.1 j]
  · intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    have h1 : idx r₁ ≤ idx ⟨j - 1, lt_trans (Nat.sub_lt hj1 zero_lt_one) hjm⟩ :=
      hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hr₁))
    have h2 : idx ⟨j, hjm⟩ ≤ idx r₂ := hmono (Fin.mk_le_mk.mpr hr₂)
    omega
end Section6
end HasDominantRootRepr

/-! ### Concrete examples: Fibonacci, Lucas, and geometric sequences -/

private lemma irreducible_fibPoly : Irreducible (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) := by
  let p : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - 1
  have hmonic : p.Monic := by
    have hdeg : (Polynomial.X + 1 : ℤ[X]).degree < (Polynomial.X ^ 2 : ℤ[X]).degree := by
      have hle : (Polynomial.X + 1 : ℤ[X]).natDegree ≤ 1 := by compute_degree!
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hle)
    have heq : p = Polynomial.X ^ 2 - (Polynomial.X + 1) := by dsimp only [p]; ring
    exact heq ▸ (Polynomial.monic_X_pow 2).sub_of_left hdeg
  have hdeg : (p.map (Int.castRingHom ℚ)).natDegree = 2 := by
    rw [hmonic.natDegree_map]; dsimp only [p]; compute_degree!
  refine (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mpr
    (Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx ↦ ?_)
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx
  have heval : x ^ 2 - x - 1 = 0 := by
    simpa [p, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using hx
  have hsq : (2 * (x : ℝ) - 1) ^ 2 = 5 := by
    have : ((x : ℝ) ^ 2 - (x : ℝ) - 1) = 0 := by exact_mod_cast heval
    linarith
  have hirr : Irrational (Real.sqrt 5) := irrational_sqrt_ofNat_iff.mpr fun ⟨k, hk⟩ ↦ by
    have hk3 : k ≤ 2 := by nlinarith
    interval_cases k <;> omega
  have habs : |2 * (x : ℝ) - 1| = Real.sqrt 5 := by rw [← Real.sqrt_sq_eq_abs, hsq]
  rcases abs_cases (2 * (x : ℝ) - 1) with ⟨hval, _⟩ | ⟨hval, _⟩
  · exact hirr ⟨2 * x - 1, by push_cast; linarith⟩
  · exact hirr ⟨-(2 * x - 1), by push_cast; linarith⟩

private lemma golden_roots_and_norm :
    (∀ j : Fin 2, Polynomial.aeval (![(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)] j)
      (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X]) = 0) ∧
    (∀ j : Fin 2, j ≠ ⟨0, by decide⟩ →
      ‖![(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)] j‖ < Real.goldenRatio) := by
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · fin_cases j
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      change ((Real.goldenRatio : ℂ) ^ 2 - (Real.goldenRatio : ℂ) - 1) = 0
      exact_mod_cast (by linarith [Real.goldenRatio_sq] :
        Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0)
    · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
      change ((Real.goldenConj : ℂ) ^ 2 - (Real.goldenConj : ℂ) - 1) = 0
      exact_mod_cast (by linarith [Real.goldenConj_sq] :
        Real.goldenConj ^ 2 - Real.goldenConj - 1 = 0)
  · fin_cases j
    · exact False.elim (hj rfl)
    · change ‖(Real.goldenConj : ℂ)‖ < Real.goldenRatio; rw [Complex.norm_real, Real.norm_eq_abs]
      exact lt_trans (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj,
        lt_trans Real.goldenConj_neg zero_lt_one⟩) Real.one_lt_goldenRatio

/-- The Fibonacci sequence `Nat.fib` satisfies the dominant-root Binet representation with
characteristic polynomial `X ^ 2 - X - 1` and dominant root `φ = (1 + √5) / 2`. -/
theorem hasDominantRootRepr_fib :
    HasDominantRootRepr Nat.fib 2 (by decide) (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X])
      ![(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)]
      ![((Real.sqrt 5 : ℝ) : ℂ)⁻¹, -((Real.sqrt 5 : ℝ) : ℂ)⁻¹] Real.goldenRatio := by
  refine ⟨fun k hk ↦ Nat.fib_pos.mpr hk, irreducible_fibPoly, by compute_degree!,
    golden_roots_and_norm.1, fun k _ ↦ ?_, Real.one_lt_goldenRatio, rfl,
    golden_roots_and_norm.2, ?_⟩
  · rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact_mod_cast (by rw [Real.coe_fib_eq]; ring : (Nat.fib k : ℝ) =
      (Real.sqrt 5)⁻¹ * Real.goldenRatio ^ k + -(Real.sqrt 5)⁻¹ * Real.goldenConj ^ k)
  · change (((Real.sqrt 5 : ℝ) : ℂ)⁻¹) ≠ 0
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- The Lucas sequence defined recursively by `lucas 0 = 2`, `lucas 1 = 1`, and
`lucas (k + 2) = lucas (k + 1) + lucas k`. -/
def lucas : ℕ → ℕ | 0 => 2 | 1 => 1 | k + 2 => lucas (k + 1) + lucas k
@[simp] lemma lucas_zero : lucas 0 = 2 := rfl
@[simp] lemma lucas_one : lucas 1 = 1 := rfl
@[simp] lemma lucas_add_two (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := rfl
/-- Binet formula for the Lucas numbers: `lucas k = φ ^ k + ψ ^ k`. -/
lemma coe_lucas_eq (k : ℕ) : (lucas k : ℝ) = Real.goldenRatio ^ k + Real.goldenConj ^ k := by
  induction k using Nat.strongRecOn with
  | ind k ih => match k with
    | 0 => norm_num [lucas_zero]
    | 1 => simp only [lucas_one, Nat.cast_one, pow_one, Real.goldenRatio_add_goldenConj]
    | n + 2 =>
      simp only [lucas_add_two, Nat.cast_add, ih (n + 1) (by omega), ih n (by omega)]
      rw [show Real.goldenRatio ^ (n + 2) = Real.goldenRatio ^ n * Real.goldenRatio ^ 2 by ring,
        Real.goldenRatio_sq,
        show Real.goldenConj ^ (n + 2) = Real.goldenConj ^ n * Real.goldenConj ^ 2 by ring,
        Real.goldenConj_sq]; ring
/-- The Lucas sequence satisfies the dominant-root Binet representation with characteristic
polynomial `X ^ 2 - X - 1` and dominant root `φ = (1 + √5) / 2`. -/
theorem hasDominantRootRepr_lucas :
    HasDominantRootRepr lucas 2 (by decide) (Polynomial.X ^ 2 - Polynomial.X - 1 : ℤ[X])
      ![(Real.goldenRatio : ℂ), (Real.goldenConj : ℂ)] ![(1 : ℂ), (1 : ℂ)] Real.goldenRatio := by
  have hpos : ∀ t, 0 < lucas t := fun t ↦ by
    induction t using Nat.strongRecOn with
    | ind t ih => match t with
      | 0 | 1 => decide
      | r + 2 => rw [lucas_add_two]; exact Nat.add_pos_left (ih (r + 1) (by omega)) _
  refine ⟨fun k _ ↦ hpos k, irreducible_fibPoly, by compute_degree!, golden_roots_and_norm.1,
    fun k _ ↦ ?_, Real.one_lt_goldenRatio, rfl, golden_roots_and_norm.2, by simp⟩
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  exact_mod_cast coe_lucas_eq k
/-- Any geometric sequence `a k = m * b ^ k` with `m ≥ 1` and `b ≥ 2` satisfies the dominant-root
Binet representation of degree `1` with characteristic polynomial `X - b` and dominant root `b`. -/
theorem hasDominantRootRepr_geom {m b : ℕ} (hm : 1 ≤ m) (hb : 2 ≤ b) :
    HasDominantRootRepr (fun k ↦ m * b ^ k) 1 (by decide)
      (Polynomial.X - Polynomial.C (b : ℤ) : ℤ[X]) ![(b : ℂ)] ![(m : ℂ)] (b : ℝ) := by
  have hirr : Irreducible (Polynomial.X - Polynomial.C (b : ℤ) : ℤ[X]) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (Polynomial.monic_X_sub_C _).isPrimitive).mpr
      (by simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
        Polynomial.irreducible_X_sub_C (b : ℚ))
  refine ⟨fun k _ ↦ Nat.mul_pos hm (Nat.pow_pos (by omega)), hirr,
    Polynomial.natDegree_X_sub_C (b : ℤ), fun j ↦ by fin_cases j; simp,
    fun k _ ↦ by rw [Fin.sum_univ_one]; simp, by exact_mod_cast (by omega : 1 < b), rfl,
    fun j hj ↦ False.elim (hj (Subsingleton.elim _ _)), ?_⟩
  change (m : ℂ) ≠ 0; exact Nat.cast_ne_zero.mpr (by omega)
end Papers.arxiv_2512_15501
