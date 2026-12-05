module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Y. Rubinstein, "Unbounded knapsack problem and double partitions", arXiv:2506.23499 (v1),
https://arxiv.org/abs/2506.23499v1. Original paper copyright (c) 2025 Boris Y. Rubinstein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2506_23499.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases

/-!
# Unbounded Knapsack Problem as Double Partition and Cayley Elimination

Formalization of Sections 1 and 2 of Boris Y. Rubinstein,
*"Unbounded knapsack problem and double partitions"* (`arXiv:2506.23499v1`, compiled source
`KnapsackV1.tex` lines 48–610 before `\end{document}`).

## Main declarations

- **Scalar and vector generating functions**:
  `Papers.arxiv_2506_23499.scalarPartitionCount_fin_eq_natCard`,
  `Papers.arxiv_2506_23499.scalarPartitionCount_fin_gf`,
  `Papers.arxiv_2506_23499.scalarPartitionCount_fin_sylvesterWaves`,
  `Papers.arxiv_2506_23499.vectorPartitionCount_fin_eq_natCard`,
  `Papers.arxiv_2506_23499.vectorPartitionCount_fin_gf`.
- **Unbounded knapsack problem as a double partition**:
  `Papers.arxiv_2506_23499.ukp_noncollinear_of_strictMono`,
  `Papers.arxiv_2506_23499.ukp_pos_values_and_noncollinear`,
  `Papers.arxiv_2506_23499.ukp_feasible_iff_slack`,
  `Papers.arxiv_2506_23499.ukp_feasible_iff_doublePartitionCount_pos`,
  `Papers.arxiv_2506_23499.ukp_doublePartitionCount_eq_vectorPartitionCount`,
  `Papers.arxiv_2506_23499.ukpOptValue_eq_sSup_doublePartitionCount_pos`,
  `Papers.arxiv_2506_23499.ukp_doublePartitionCount_zero_pos`.
- **Cayley variable-elimination reduction**:
  `Papers.arxiv_2506_23499.ukpCol_sum_eq`,
  `Papers.arxiv_2506_23499.ukpNormal_dot_ukpCol`,
  `Papers.arxiv_2506_23499.ukpNormal_cross_ukpCol`,
  `Papers.arxiv_2506_23499.ukpCol_exists_bezout`,
  `Papers.arxiv_2506_23499.ukp_elim_equation`,
  `Papers.arxiv_2506_23499.ukp_cayleyReduction`,
  `Papers.arxiv_2506_23499.ukp_neg_geom_relation`,
  `Papers.arxiv_2506_23499.ukp_gf_pos_only`,
  `Papers.arxiv_2506_23499.ukpCayleyTerm_eq_signed_shift`,
  `Papers.arxiv_2506_23499.ukp_positiveScalar_quasiPolynomial_bernoulli`.

## Source correspondence

- `KnapsackV1.tex` (`arXiv:2506.23499v1`, Sections 1–2):
  - `\label{Scalar}` (`\eqref{coin1}`, `\eqref{WGF}`, `\eqref{SylvWavesExpand}`, `[Rub04]`):
    `Papers.arxiv_2506_23499.scalarPartitionCount_fin_eq_natCard`,
    `Papers.arxiv_2506_23499.scalarPartitionCount_fin_gf`,
    `Papers.arxiv_2506_23499.scalarPartitionCount_fin_sylvesterWaves`.
  - `\label{Vector}` (`\eqref{WvectGF}`):
    `Papers.arxiv_2506_23499.vectorPartitionCount_fin_eq_natCard`,
    `Papers.arxiv_2506_23499.vectorPartitionCount_fin_gf`.
  - Section 1.4 (`\eqref{UKPorig}`, `\eqref{UKP2}`, `\eqref{nocollinear}`, $M(W)$ characterization):
    `Papers.arxiv_2506_23499.ukpWeights`, `Papers.arxiv_2506_23499.ukpValues`,
    `Papers.arxiv_2506_23499.ukpMatrix`, `Papers.arxiv_2506_23499.ukpRatio`,
    `Papers.arxiv_2506_23499.ukpOptValue` (defined in `Defs.lean`),
    `Papers.arxiv_2506_23499.ukp_noncollinear_of_strictMono`,
    `Papers.arxiv_2506_23499.ukp_pos_values_and_noncollinear`,
    `Papers.arxiv_2506_23499.ukp_feasible_iff_slack`,
    `Papers.arxiv_2506_23499.ukp_feasible_iff_doublePartitionCount_pos`,
    `Papers.arxiv_2506_23499.ukp_feasible_iff_vectorPartitionCount_pos`,
    `Papers.arxiv_2506_23499.ukp_doublePartitionCount_eq_vectorPartitionCount`,
    `Papers.arxiv_2506_23499.ukpOptValue_bddAbove`,
    `Papers.arxiv_2506_23499.ukpOptValue_mem`,
    `Papers.arxiv_2506_23499.ukpOptValue_le_of_feasible`,
    `Papers.arxiv_2506_23499.ukpOptValue_eq_sSup_doublePartitionCount_pos`,
    `Papers.arxiv_2506_23499.ukp_doublePartitionCount_zero_pos`.
  - Section 2 (`\label{Cayley}`, `\eqref{UKP2vect}`, `\eqref{n_j}`, `\eqref{elim_xj}`,
    `\eqref{CayleyRes}`, `\eqref{negd}`, `\eqref{GF_pos_only}`, `\eqref{scalar_evaluate}`):
    `Papers.arxiv_2506_23499.ukpCol`, `Papers.arxiv_2506_23499.ukpNormal`,
    `Papers.arxiv_2506_23499.ukpTarget`, `Papers.arxiv_2506_23499.ukpElimWeights`,
    `Papers.arxiv_2506_23499.ukpCayleyTerm` (defined in `Defs.lean`),
    `Papers.arxiv_2506_23499.ukpCol_sum_eq`,
    `Papers.arxiv_2506_23499.ukpNormal_dot_ukpCol`,
    `Papers.arxiv_2506_23499.ukpNormal_cross_ukpCol`,
    `Papers.arxiv_2506_23499.ukpCol_exists_bezout`,
    `Papers.arxiv_2506_23499.ukpTarget_eq_dotProduct`,
    `Papers.arxiv_2506_23499.ukpElimWeights_eq_dotProduct`,
    `Papers.arxiv_2506_23499.ukp_elim_equation`,
    `Papers.arxiv_2506_23499.ukp_cayleyReduction`,
    `Papers.arxiv_2506_23499.ukp_neg_geom_relation`,
    `Papers.arxiv_2506_23499.ukp_gf_pos_only`,
    `Papers.arxiv_2506_23499.ukpCayleyTerm_eq_signed_shift`,
    `Papers.arxiv_2506_23499.ukp_positiveScalar_quasiPolynomial_bernoulli`.

## Formalization Notes

- Line 341 (`\eqref{n_j}`): states `n_j × c_j = 1` for `n_j = (v_j, -w_j)`; the exact determinant
  is `n_j × c_j = v_j ^ 2 + w_j ^ 2` (`Papers.arxiv_2506_23499.ukpNormal_cross_ukpCol`), while a
  unit cross-product partner exists by Bézout's identity from `gcd(w_j, v_j) = 1`
  (`Papers.arxiv_2506_23499.ukpCol_exists_bezout`). See `README.md#formalization-notes`.
- Line 176 introduces vector partitions with `1 ≤ i ≤ m ≤ l`, whereas Section 1.4 (`l = 2`)
  applies them for arbitrary `m` (`l` and `m` unconstrained in
  `Papers.arxiv_2506_23499.vectorPartitionCount_fin_gf`).
-/

public section

namespace Papers.arxiv_2506_23499

open PaperLib PaperLib.Combinatorics Finset
open scoped Polynomial

section ScalarAndVectorGF

/-- For positive integer generators `d : Fin m → ℕ` and any `s : ℕ`, `scalarPartitionCount d s`
equals the cardinality of nonnegative tuples `x : Fin m → ℕ` solving `∑ i, x i * d i = s`. -/
theorem scalarPartitionCount_fin_eq_natCard {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) (s : ℕ) :
    scalarPartitionCount d (s : ℤ) = Nat.card {x : Fin m → ℕ // ∑ i : Fin m, x i * d i = s} := by
  rw [scalarPartitionCount_natCast hd s]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, by simpa [Finsupp.weight_eq_sum] using he⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm x, by
        simpa [Finsupp.weight_eq_sum] using hx⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun i ↦ by simp }

/-- Scalar partition generating-function identity (`\eqref{WGF}`) over any commutative ring `R`:
`G(t, d) = ∏ i, (1 - t ^ d_i)⁻¹ = ∑_{s ≥ 0} W(s, d) t^s` in `PowerSeries R`. -/
theorem scalarPartitionCount_fin_gf {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) :
    (PowerSeries.mk fun s : ℕ ↦ (scalarPartitionCount d (s : ℤ) : R)) =
        ∏ i : Fin m, PowerSeries.expand (d i) (hd i).ne' (PowerSeries.mk 1 : PowerSeries R) ∧
      (PowerSeries.mk fun s : ℕ ↦ (scalarPartitionCount d (s : ℤ) : R)) *
        ∏ i : Fin m, (1 - PowerSeries.X ^ d i) = 1 :=
  ⟨PowerSeries.mk_scalarPartitionCount_eq_prod_expand hd,
    PowerSeries.mk_scalarPartitionCount_mul_prod_one_sub_X_pow hd⟩

/-- Sylvester wave expansion (`\eqref{SylvWavesExpand}`), quasi-polynomiality, and Bernoulli-basis
representation for any nonempty finite family of positive scalar partition weights
`d : Fin m → ℕ` (`0 < m`). -/
theorem scalarPartitionCount_fin_sylvesterWaves {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) :
    (∀ s : ℕ, (scalarPartitionCount d (s : ℤ) : ℚ) =
        ∑ n ∈ divisorSupport d, sylvesterWave d n s) ∧
      IsQuasiPolynomialOfPeriod ℚ ((divisorSupport d).lcm id)
        (fun s : ℕ ↦ (scalarPartitionCount d (s : ℤ) : ℚ)) ∧
      (∀ (n : ℕ) (hn : n ∈ divisorSupport d), ∃ P : Fin n → ℚ[X],
        (∀ r : Fin n,
          P r ∈ Submodule.span ℚ (Polynomial.bernoulli '' Set.Iic (divisorMultiplicity d n - 1)) ∧
          P r = ∑ k ∈ range (divisorMultiplicity d n),
            (Polynomial.bernoulliBasis.repr (P r) k) • Polynomial.bernoulli k) ∧
        (∀ s : ℕ, sylvesterWave d n s =
          (P ⟨s % n, Nat.mod_lt s (pos_of_mem_divisorSupport hn)⟩).eval (s : ℚ))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨scalarPartitionCount_eq_sum_sylvesterWave hd,
    scalarPartitionCount_isQuasiPolynomialOfPeriod_lcm hd,
    fun n hn ↦ sylvesterWave_constituents_in_bernoulliBasis hd hn⟩

/-- For nonzero nonnegative generator columns `c : Fin m → Fin l → ℕ` and target
`s : Fin l → ℕ`, `vectorPartitionCount c (fun k ↦ (s k : ℤ))` equals the cardinality of
nonnegative tuples `x : Fin m → ℕ` solving `∑ i, x i * c i k = s k` for all `k : Fin l`. -/
theorem vectorPartitionCount_fin_eq_natCard {m l : ℕ} {c : Fin m → Fin l → ℕ}
    (hc : ∀ i, c i ≠ 0) (s : Fin l → ℕ) :
    vectorPartitionCount c (fun k ↦ (s k : ℤ)) =
      Nat.card {x : Fin m → ℕ // ∀ k : Fin l, ∑ i : Fin m, x i * c i k = s k} := by
  rw [vectorPartitionCount_natCast hc s]
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm x, fun k ↦ by simpa using hx k⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun i ↦ by simp }

/-- Multivariate vector partition generating-function identity (`\eqref{WvectGF}`) over any
commutative ring `R`, for arbitrary dimensions `m, l : ℕ` (generalizing `m ≤ l`) and nonzero
generator columns `c : Fin m → Fin l → ℕ`. -/
theorem vectorPartitionCount_fin_gf {R : Type*} [CommRing R] {m l : ℕ} {c : Fin m → Fin l → ℕ}
    (hc : ∀ i, c i ≠ 0) :
    MvPowerSeries.vectorPartitionSeries R c =
        ∏ i : Fin m, MvPowerSeries.rayGeomSeries R (Finsupp.equivFunOnFinite.symm (c i)) ∧
      MvPowerSeries.vectorPartitionSeries R c *
        ∏ i : Fin m,
          (1 - MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (c i)) (1 : R)) = 1 :=
  ⟨MvPowerSeries.vectorPartitionSeries_eq_prod_geom R hc,
    MvPowerSeries.vectorPartitionSeries_mul_prod_one_sub_monomial R hc⟩

end ScalarAndVectorGF

section UKPAndDoublePartition

/-- Strict ratio ordering `StrictMono (ukpRatio w v)` with positive weights `∀ i, 0 < w i` implies
positive item values `∀ i, 0 < v i`, positive slack-extended weights, strict cross-product ordering
`w_i v_j > v_i w_j` for `i < j`, and pairwise noncollinearity. -/
theorem ukp_noncollinear_of_strictMono {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) :
    (∀ i : Fin m, 0 < v i) ∧
      (∀ i : Fin (m + 1), 0 < ukpWeights w i) ∧
      (∀ i j : Fin (m + 1), i < j →
        (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) >
          (ukpValues v i : ℤ) * (ukpWeights w j : ℤ)) ∧
      (∀ i j : Fin (m + 1), i ≠ j →
        (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) ≠
          (ukpValues v i : ℤ) * (ukpWeights w j : ℤ)) := by
  have hw_ext : ∀ i : Fin (m + 1), 0 < ukpWeights w i := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp
    · simpa using hw i
  have hv_pos : ∀ i : Fin m, 0 < v i := fun i ↦ by
    have h0 : ukpRatio w v 0 < ukpRatio w v i.succ := hratio (Fin.succ_pos i)
    rw [ukpRatio_zero, ukpRatio_succ] at h0
    have hwi : (0 : ℚ) < (w i : ℚ) := Nat.cast_pos.mpr (hw i)
    have hvi : (0 : ℚ) < (v i : ℚ) := (div_pos_iff_of_pos_right hwi).mp h0
    exact Nat.cast_pos.mp hvi
  have hlt_cross : ∀ i j : Fin (m + 1), i < j →
      (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) >
        (ukpValues v i : ℤ) * (ukpWeights w j : ℤ) := by
    intro i j hij
    have hq : ukpRatio w v i < ukpRatio w v j := hratio hij
    rw [ukpRatio_def, ukpRatio_def] at hq
    have hwi : (0 : ℚ) < (ukpWeights w i : ℚ) := Nat.cast_pos.mpr (hw_ext i)
    have hwj : (0 : ℚ) < (ukpWeights w j : ℚ) := Nat.cast_pos.mpr (hw_ext j)
    have hmul : (ukpValues v i : ℚ) * (ukpWeights w j : ℚ) <
        (ukpValues v j : ℚ) * (ukpWeights w i : ℚ) := (div_lt_div_iff₀ hwi hwj).mp hq
    have hmulN : ukpValues v i * ukpWeights w j < ukpValues v j * ukpWeights w i := by
      exact_mod_cast hmul
    have hmulZ : (ukpValues v i : ℤ) * (ukpWeights w j : ℤ) <
        (ukpValues v j : ℤ) * (ukpWeights w i : ℤ) := by
      exact_mod_cast hmulN
    rw [mul_comm (ukpWeights w i : ℤ) (ukpValues v j : ℤ)]
    exact hmulZ
  have hnc : ∀ i j : Fin (m + 1), i ≠ j →
      (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) ≠
        (ukpValues v i : ℤ) * (ukpWeights w j : ℤ) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hlt_cross i j hlt).ne'
    · have h := hlt_cross j i hgt
      intro heq
      linarith
  exact ⟨hv_pos, hw_ext, hlt_cross, hnc⟩

/-- Standing UKP positivity, coprimality, and strict-ratio assumptions (`\eqref{nocollinear}`)
yield positive slack-extended weights, positive item values `v i > 0`, prime extended columns,
strict cross-product ordering `w_i v_j > v_i w_j` for `i < j`, and pairwise noncollinearity. -/
theorem ukp_pos_values_and_noncollinear {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i))
    (hratio : StrictMono (ukpRatio w v)) :
    (∀ i : Fin m, 0 < v i) ∧
      (∀ i : Fin (m + 1), 0 < ukpWeights w i) ∧
      (∀ i : Fin (m + 1), Nat.Coprime (ukpWeights w i) (ukpValues v i)) ∧
      (∀ i j : Fin (m + 1), i < j →
        (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) >
          (ukpValues v i : ℤ) * (ukpWeights w j : ℤ)) ∧
      (∀ i j : Fin (m + 1), i ≠ j →
        (ukpWeights w i : ℤ) * (ukpValues v j : ℤ) ≠
          (ukpValues v i : ℤ) * (ukpWeights w j : ℤ)) := by
  obtain ⟨hv_pos, hw_ext, hlt_cross, hnc⟩ := ukp_noncollinear_of_strictMono hw hratio
  have hcop_ext : ∀ i : Fin (m + 1), Nat.Coprime (ukpWeights w i) (ukpValues v i) := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp
    · simpa using hcop i
  exact ⟨hv_pos, hw_ext, hcop_ext, hlt_cross, hnc⟩

/-- Equivalence between UKP feasibility (`\eqref{UKPorig}`) and the slack-augmented double
Diophantine system (`\eqref{UKP2}`). -/
theorem ukp_feasible_iff_slack {m : ℕ} (w v : Fin m → ℕ) (W V : ℕ) :
    (∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧ ∑ i : Fin m, v i * x i = V) ↔
      ∃ y : Fin (m + 1) → ℕ,
        ∑ i : Fin (m + 1), ukpWeights w i * y i = W ∧
        ∑ i : Fin (m + 1), ukpValues v i * y i = V := by
  constructor
  · rintro ⟨x, hxW, hxV⟩
    refine ⟨Fin.cons (α := fun _ ↦ ℕ) (W - ∑ i : Fin m, w i * x i) x, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, ukpWeights_zero, Fin.cons_zero, one_mul]
      have hsum :
          ∑ i : Fin m,
              ukpWeights w i.succ * Fin.cons (α := fun _ ↦ ℕ) (W - ∑ j, w j * x j) x i.succ =
            ∑ i : Fin m, w i * x i :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hsum]
      exact Nat.sub_add_cancel hxW
    · rw [Fin.sum_univ_succ, ukpValues_zero, zero_mul, zero_add]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hxV
      simp
  · rintro ⟨y, hyW, hyV⟩
    refine ⟨fun i ↦ y i.succ, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, ukpWeights_zero, one_mul] at hyW
      have hsum : ∑ i : Fin m, w i * y i.succ = ∑ i : Fin m, ukpWeights w i.succ * y i.succ :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hsum]
      omega
    · rw [Fin.sum_univ_succ, ukpValues_zero, zero_mul, zero_add] at hyV
      refine Eq.trans ?_ hyV
      exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Identification of the UKP double partition count with the vector partition count of
`ukpMatrix w v` for all `W, V : ℤ`, provided `∀ i, 0 < w i`. -/
theorem ukp_doublePartitionCount_eq_vectorPartitionCount {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (W V : ℤ) :
    doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V =
      vectorPartitionCount (ukpMatrix w v) (![W, V] : Fin 2 → ℤ) := by
  have hw_ext : ∀ i : Fin (m + 1), 0 < ukpMatrix w v i 0 := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp
    · simpa using hw i
  have h1 := doublePartitionCount_eq_vectorPartitionCount hw_ext W V
  have heqw : (fun i : Fin (m + 1) ↦ ukpMatrix w v i 0) = ukpWeights w :=
    funext fun i ↦ rfl
  have heqv : (fun i : Fin (m + 1) ↦ (ukpMatrix w v i 1 : ℤ)) =
      fun i ↦ (ukpValues v i : ℤ) :=
    funext fun i ↦ rfl
  simpa [heqw, heqv] using h1

/-- Equivalence between UKP feasibility (`W, V : ℕ`) and positivity of `doublePartitionCount`. -/
theorem ukp_feasible_iff_doublePartitionCount_pos {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (W V : ℕ) :
    (∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧ ∑ i : Fin m, v i * x i = V) ↔
      0 < doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V := by
  have hw_ext : ∀ i : Fin (m + 1), 0 < ukpWeights w i := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp
    · simpa using hw i
  rw [ukp_feasible_iff_slack, doublePartitionCount_natCast hw_ext]
  rw [Nat.card_pos_iff]
  have hc_ne : ∀ i : Fin (m + 1), ukpMatrix w v i ≠ 0 := fun i hi ↦
    (hw_ext i).ne' (congrFun hi 0)
  have hset :
      {e : Fin (m + 1) →₀ ℕ |
        ∑ i, e i * ukpWeights w i = W ∧ ∑ i, (e i : ℤ) * (ukpValues v i : ℤ) = (V : ℤ)}.Finite :=
    (finite_vectorWeight_eq hc_ne ![W, V]).subset fun e he k ↦ by
      fin_cases k
      · simpa [mul_comm] using he.1
      · have hcast : ∑ i : Fin (m + 1), (e i : ℤ) * (ukpValues v i : ℤ) =
            ((∑ i : Fin (m + 1), e i * ukpValues v i : ℕ) : ℤ) := by
          push_cast; rfl
        have h2 := he.2
        rw [hcast] at h2
        have hnat : ∑ i : Fin (m + 1), e i * ukpValues v i = V := Int.ofNat.inj h2
        simpa [mul_comm] using hnat
  have hfin :
      Finite {e : Fin (m + 1) →₀ ℕ //
        ∑ i, e i * ukpWeights w i = W ∧ ∑ i, (e i : ℤ) * (ukpValues v i : ℤ) = (V : ℤ)} :=
    hset.to_subtype
  constructor
  · rintro ⟨y, hyW, hyV⟩
    refine ⟨⟨⟨Finsupp.equivFunOnFinite.symm y, ?_, ?_⟩⟩, hfin⟩
    · simpa [mul_comm] using hyW
    · have hcast : ∑ i : Fin (m + 1), ((Finsupp.equivFunOnFinite.symm y) i : ℤ) *
          (ukpValues v i : ℤ) =
          ((∑ i : Fin (m + 1), y i * ukpValues v i : ℕ) : ℤ) := by
        simp
      rw [hcast]
      congr 1
      simpa [mul_comm] using hyV
  · rintro ⟨⟨e, heW, heV⟩, _⟩
    refine ⟨e, ?_, ?_⟩
    · simpa [mul_comm] using heW
    · have hcast : ∑ i : Fin (m + 1), (e i : ℤ) * (ukpValues v i : ℤ) =
          ((∑ i : Fin (m + 1), ukpValues v i * e i : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hcast] at heV
      exact Int.ofNat.inj heV

/-- Equivalence between UKP feasibility (`W, V : ℕ`) and positivity of `vectorPartitionCount`. -/
theorem ukp_feasible_iff_vectorPartitionCount_pos {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (W V : ℕ) :
    (∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧ ∑ i : Fin m, v i * x i = V) ↔
      0 < vectorPartitionCount (ukpMatrix w v) (![W, V] : Fin 2 → ℤ) := by
  rw [← ukp_doublePartitionCount_eq_vectorPartitionCount hw]
  exact ukp_feasible_iff_doublePartitionCount_pos hw W V

/-- When `∀ i, 0 < w i`, the set of achievable UKP objective values for budget `W` is bounded
above by `∑ i, v i * W` (and in particular `BddAbove`). -/
theorem ukpOptValue_bddAbove {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i) (W : ℕ) :
    BddAbove {V : ℕ | ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧
      ∑ i : Fin m, v i * x i = V} := by
  refine ⟨∑ i : Fin m, v i * W, ?_⟩
  rintro V ⟨x, hxW, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine Nat.mul_le_mul_left (v i) ?_
  have hsingle : w i * x i ≤ ∑ j : Fin m, w j * x j :=
    Finset.single_le_sum (f := fun j ↦ w j * x j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have hle : x i ≤ w i * x i := Nat.le_mul_of_pos_left (x i) (hw i)
  omega

/-- The slack zero-item tuple `(W, 0, ..., 0)` always witnesses `(W, 0)` feasibility, so
`doublePartitionCount (ukpWeights w) ... W 0 > 0`. -/
theorem ukp_doublePartitionCount_zero_pos {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (W : ℕ) :
    0 < doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W 0 := by
  change 0 < doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) (W : ℤ)
    ((0 : ℕ) : ℤ)
  rw [← ukp_feasible_iff_doublePartitionCount_pos hw W 0]
  exact ⟨0, by simp, by simp⟩

/-- `ukpOptValue w v W` is achieved by a feasible UKP solution whenever `∀ i, 0 < w i`. -/
theorem ukpOptValue_mem {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i) (W : ℕ) :
    ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧
      ∑ i : Fin m, v i * x i = ukpOptValue w v W := by
  rw [ukpOptValue_def]
  let S : Set ℕ :=
    {V : ℕ | ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧ ∑ i : Fin m, v i * x i = V}
  have hne : S.Nonempty := ⟨0, ⟨0, by simp, by simp⟩⟩
  exact Nat.sSup_mem hne (ukpOptValue_bddAbove hw W)

/-- Any feasible UKP objective value satisfies `V ≤ ukpOptValue w v W` whenever `∀ i, 0 < w i`. -/
theorem ukpOptValue_le_of_feasible {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    {W V : ℕ} (hV : ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧
      ∑ i : Fin m, v i * x i = V) :
    V ≤ ukpOptValue w v W := by
  rw [ukpOptValue_def]
  exact le_csSup (ukpOptValue_bddAbove hw W) hV

/-- Double-partition characterization of `M(W)` (lines 297–298): for fixed `W : ℕ` and positive
weights `∀ i, 0 < w i`, `ukpOptValue w v W` is the largest `V : ℕ` for which
`doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V > 0` (and likewise for
`vectorPartitionCount (ukpMatrix w v) ![W, V] > 0`). -/
theorem ukpOptValue_eq_sSup_doublePartitionCount_pos {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (W : ℕ) :
    ukpOptValue w v W =
        sSup {V : ℕ | 0 < doublePartitionCount (ukpWeights w)
          (fun i ↦ (ukpValues v i : ℤ)) W V} ∧
      0 < doublePartitionCount (ukpWeights w)
        (fun i ↦ (ukpValues v i : ℤ)) W (ukpOptValue w v W) ∧
      (∀ V : ℕ, ukpOptValue w v W < V →
        doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V = 0) ∧
      (∀ V : ℕ, 0 < vectorPartitionCount (ukpMatrix w v) (![W, V] : Fin 2 → ℤ) →
        V ≤ ukpOptValue w v W) := by
  have heq : {V : ℕ | ∃ x : Fin m → ℕ, (∑ i : Fin m, w i * x i ≤ W) ∧
      ∑ i : Fin m, v i * x i = V} =
      {V : ℕ | 0 < doublePartitionCount (ukpWeights w)
        (fun i ↦ (ukpValues v i : ℤ)) W V} := by
    ext V
    exact ukp_feasible_iff_doublePartitionCount_pos hw W V
  refine ⟨by rw [ukpOptValue_def, heq], ?_, ?_, ?_⟩
  · rw [← ukp_feasible_iff_doublePartitionCount_pos hw W]
    exact ukpOptValue_mem hw W
  · intro V hlt
    by_contra hne
    have hpos : 0 < doublePartitionCount (ukpWeights w)
        (fun i ↦ (ukpValues v i : ℤ)) W V := Nat.pos_of_ne_zero hne
    rw [← ukp_feasible_iff_doublePartitionCount_pos hw W V] at hpos
    exact absurd (ukpOptValue_le_of_feasible hw hpos) (not_le_of_gt hlt)
  · intro V hpos
    rw [← ukp_feasible_iff_vectorPartitionCount_pos hw W V] at hpos
    exact ukpOptValue_le_of_feasible hw hpos

end UKPAndDoublePartition

section CayleySection

/-- Vector equation form of the slack-augmented UKP system (`\eqref{UKP2vect}`):
`s = ∑ i, x_i c_i` with `s = (W, V)^T`. -/
theorem ukpCol_sum_eq {m : ℕ} (w v : Fin m → ℕ) (W V : ℕ) (x : Fin (m + 1) → ℕ) :
    ((![(W : ℤ), (V : ℤ)] : Fin 2 → ℤ) =
        ∑ i : Fin (m + 1), (x i : ℤ) • ukpCol w v i) ↔
      (∑ i : Fin (m + 1), ukpWeights w i * x i = W ∧
        ∑ i : Fin (m + 1), ukpValues v i * x i = V) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ukpCol_zero, ukpCol_one] at h0 h1
    refine ⟨?_, ?_⟩
    · have h0' : ((∑ i : Fin (m + 1), ukpWeights w i * x i : ℕ) : ℤ) = (W : ℤ) := by
        push_cast
        rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, ← h0]
      exact Int.ofNat.inj h0'
    · have h1' : ((∑ i : Fin (m + 1), ukpValues v i * x i : ℕ) : ℤ) = (V : ℤ) := by
        push_cast
        rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, ← h1]
      exact Int.ofNat.inj h1'
  · rintro ⟨hW, hV⟩
    ext k
    fin_cases k
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (W : ℤ) = ∑ i : Fin (m + 1), (x i : ℤ) * ukpCol w v i 0
      rw [← hW]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (V : ℤ) = ∑ i : Fin (m + 1), (x i : ℤ) * ukpCol w v i 1
      rw [← hV]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Orthogonality relation `n_j · c_j = 0` (`\eqref{n_j}`). -/
theorem ukpNormal_dot_ukpCol {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    dotProduct (ukpNormal w v j) (ukpCol w v j) = 0 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Exact 2D cross product `n_j × c_j = v_j ^ 2 + w_j ^ 2` (repairing `n_j × c_j = 1` in
`\eqref{n_j}`, which holds only when `(w_j, v_j) = (1, 0)`). -/
theorem ukpNormal_cross_ukpCol {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1)) :
    ukpNormal w v j 0 * ukpCol w v j 1 - ukpNormal w v j 1 * ukpCol w v j 0 =
      (ukpValues v j : ℤ) ^ 2 + (ukpWeights w j : ℤ) ^ 2 := by
  simp only [ukpNormal_zero, ukpNormal_one, ukpCol_zero, ukpCol_one]
  ring

/-- Repaired Bézout partner for `\eqref{n_j}`: whenever `Nat.Coprime (ukpWeights w j)
(ukpValues v j)`, there exists `b : Fin 2 → ℤ` with unit determinant `b × c_j = 1`. -/
theorem ukpCol_exists_bezout {m : ℕ} {w v : Fin m → ℕ} {j : Fin (m + 1)}
    (hcop : Nat.Coprime (ukpWeights w j) (ukpValues v j)) :
    ∃ b : Fin 2 → ℤ, b 0 * ukpCol w v j 1 - b 1 * ukpCol w v j 0 = 1 := by
  have hgcd : Int.gcd (ukpWeights w j : ℤ) (ukpValues v j : ℤ) = 1 := by
    simpa [Int.gcd] using hcop
  have hbez := Int.gcd_eq_gcd_ab (ukpWeights w j : ℤ) (ukpValues v j : ℤ)
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨![Int.gcdB (ukpWeights w j : ℤ) (ukpValues v j : ℤ),
      -(Int.gcdA (ukpWeights w j : ℤ) (ukpValues v j : ℤ))], ?_⟩
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ukpCol_zero, ukpCol_one]
  linarith

/-- Dot-product formula `l_j = s · n_j = W v_j - V w_j` (`\eqref{elim_xj}`). -/
theorem ukpTarget_eq_dotProduct {m : ℕ} (w v : Fin m → ℕ) (W V : ℤ) (j : Fin (m + 1)) :
    ukpTarget w v W V j = dotProduct ![W, V] (ukpNormal w v j) := by
  rw [ukpTarget_def, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ukpNormal_zero, ukpNormal_one]
  ring

/-- Dot-product formula `d_{j,i} = c_i · n_j = w_i v_j - v_i w_j` (`\eqref{elim_xj}`). -/
theorem ukpElimWeights_eq_dotProduct {m : ℕ} (w v : Fin m → ℕ) (j : Fin (m + 1))
    (i : {i : Fin (m + 1) // i ≠ j}) :
    ukpElimWeights w v j i = dotProduct (ukpCol w v i.1) (ukpNormal w v j) := by
  rw [ukpElimWeights_def, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, ukpCol_zero, ukpCol_one, ukpNormal_zero, ukpNormal_one]
  ring

/-- Eliminating `x_j` from `\eqref{UKP2vect}` by taking the dot product with `n_j` yields
`\eqref{elim_xj}`: `l_j = ∑_{i ≠ j} d_{j,i} x_i`. -/
theorem ukp_elim_equation {m : ℕ} (w v : Fin m → ℕ) {W V : ℤ} {x : Fin (m + 1) → ℕ}
    (hx : (![W, V] : Fin 2 → ℤ) = ∑ i : Fin (m + 1), (x i : ℤ) • ukpCol w v i)
    (j : Fin (m + 1)) :
    ukpTarget w v W V j =
      ∑ i : {i : Fin (m + 1) // i ≠ j}, (x i.1 : ℤ) * ukpElimWeights w v j i := by
  rw [ukpTarget_eq_dotProduct, hx, sum_dotProduct]
  rw [← Finset.add_sum_erase (univ : Finset (Fin (m + 1)))
    (fun i ↦ dotProduct ((x i : ℤ) • ukpCol w v i) (ukpNormal w v j)) (mem_univ j)]
  have hj0 : dotProduct ((x j : ℤ) • ukpCol w v j) (ukpNormal w v j) = 0 := by
    rw [smul_dotProduct, dotProduct_comm, ukpNormal_dot_ukpCol, smul_zero]
  rw [hj0, zero_add]
  have hsub : ∑ i ∈ univ.erase j, dotProduct ((x i : ℤ) • ukpCol w v i) (ukpNormal w v j) =
      ∑ i ∈ univ.filter (fun i : Fin (m + 1) ↦ i ≠ j),
        dotProduct ((x i : ℤ) • ukpCol w v i) (ukpNormal w v j) := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [mem_erase, mem_filter]
  have hst :
      ∑ i ∈ univ.filter (fun i : Fin (m + 1) ↦ i ≠ j),
          dotProduct ((x i : ℤ) • ukpCol w v i) (ukpNormal w v j) =
        ∑ i : {i : Fin (m + 1) // i ≠ j},
          dotProduct ((x i.1 : ℤ) • ukpCol w v i.1) (ukpNormal w v j) :=
    Finset.sum_subtype (univ.filter fun i : Fin (m + 1) ↦ i ≠ j) (p := fun i ↦ i ≠ j)
      (fun i ↦ by simp) (fun i ↦ dotProduct ((x i : ℤ) • ukpCol w v i) (ukpNormal w v j))
  rw [hsub, hst]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, ukpElimWeights_eq_dotProduct]

/-- **Cayley's variable-elimination reduction for UKP** (`\eqref{CayleyRes}`): under positive
weights `∀ i, 0 < w i`, coprimality `∀ i, Nat.Coprime (w i) (v i)`, and strictly increasing ratios
`StrictMono (ukpRatio w v)`, for every `W ≥ 0` and `V : ℤ`,
`W((W, V), D) = ∑_{j=0}^m W_j(W, V)`. -/
theorem ukp_cayleyReduction {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hcop : ∀ i : Fin m, Nat.Coprime (w i) (v i)) (hratio : StrictMono (ukpRatio w v))
    {W : ℤ} (hW : 0 ≤ W) (V : ℤ) :
    (doublePartitionCount (ukpWeights w) (fun i ↦ (ukpValues v i : ℤ)) W V : ℤ) =
        ∑ j : Fin (m + 1), ukpCayleyTerm w v W V j ∧
      (vectorPartitionCount (ukpMatrix w v) (![W, V] : Fin 2 → ℤ) : ℤ) =
        ∑ j : Fin (m + 1), ukpCayleyTerm w v W V j := by
  obtain ⟨_, hw_ext, hcop_ext, _, hnc⟩ := ukp_pos_values_and_noncollinear hw hcop hratio
  have hred := doublePartitionCount_eq_sum_cayleyTerm hw_ext
    (fun i ↦ by simpa using hcop_ext i) hnc hW V
  simp_rw [ukpCayleyTerm_eq_cayleyTerm]
  refine ⟨hred, ?_⟩
  rw [← ukp_doublePartitionCount_eq_vectorPartitionCount hw W V]
  exact hred

/-- Negative-exponent generating-series relation (`\eqref{negd}`): in Laurent series
`HahnSeries ℤ R`, `PowerSeries.signedGeomSeries R (-a)` realizes `-t^a (1 - t^a)⁻¹`, which is
the inverse of `1 - t^{-a}`. -/
theorem ukp_neg_geom_relation {R : Type*} [CommRing R] {a : ℕ} (ha : a ≠ 0) :
    HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.signedGeomSeries R (-(a : ℤ)) (by omega)) =
      -(HahnSeries.single (a : ℤ) (1 : R) *
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.expand a ha (PowerSeries.mk 1 : PowerSeries R))) ∧
      (1 - HahnSeries.single (-(a : ℤ)) (1 : R) : HahnSeries ℤ R) *
        -(HahnSeries.single (a : ℤ) (1 : R) *
          HahnSeries.ofPowerSeries ℤ R
            (PowerSeries.expand a ha (PowerSeries.mk 1 : PowerSeries R))) = 1 := by
  have hneg : (-(a : ℤ)) < 0 := by omega
  have hne : (-(a : ℤ)) ≠ 0 := hneg.ne
  have hpow_eq : (-(a : ℤ)).natAbs = a := by simp
  have hsg : PowerSeries.signedGeomSeries R (-(a : ℤ)) hne =
      -(PowerSeries.X ^ a *
        PowerSeries.expand a ha (PowerSeries.mk 1 : PowerSeries R)) := by
    rw [PowerSeries.signedGeomSeries_of_neg R hneg]
    simp [hpow_eq]
  have hof : HahnSeries.ofPowerSeries ℤ R (PowerSeries.signedGeomSeries R (-(a : ℤ)) hne) =
      -(HahnSeries.single (a : ℤ) (1 : R) *
        HahnSeries.ofPowerSeries ℤ R
          (PowerSeries.expand a ha (PowerSeries.mk 1 : PowerSeries R))) := by
    rw [hsg, map_neg, map_mul, HahnSeries.ofPowerSeries_X_pow]
  refine ⟨hof, ?_⟩
  rw [← hof]
  exact HahnSeries.one_sub_single_mul_ofPowerSeries_signedGeomSeries (-(a : ℤ)) hne

/-- Signed-generator generating-function transformation (`\eqref{GF_pos_only}`): for any `j`,
letting `negs := univ.filter (fun i ↦ ukpElimWeights w v j i < 0)`, the product of signed
geometric series in `HahnSeries ℤ R` factors into `(-1)^(#negs) * ∏_{i ∈ negs} t^{|d_{j,i}|}`
times the positive-weight scalar partition series. -/
theorem ukp_gf_pos_only {R : Type*} [CommRing R] {m : ℕ} {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (j : Fin (m + 1)) :
    let d := ukpElimWeights w v j
    let hd : ∀ i, d i ≠ 0 := cayleyElimWeights_ne_zero_of_noncollinear
      (ukp_noncollinear_of_strictMono hw hratio).2.2.2 j
    let negs := univ.filter fun i : {i : Fin (m + 1) // i ≠ j} ↦ d i < 0
    (∏ i : {i : Fin (m + 1) // i ≠ j},
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.signedGeomSeries R (d i) (hd i))) =
      ((-1 : HahnSeries ℤ R) ^ (#negs) *
          ∏ i ∈ negs, HahnSeries.single ((d i).natAbs : ℤ) (1 : R)) *
        HahnSeries.ofPowerSeries ℤ R
          (PowerSeries.mk fun n : ℕ ↦ (scalarPartitionCount (fun i ↦ (d i).natAbs) n : R)) := by
  classical
  dsimp only
  set d := ukpElimWeights w v j
  have hd : ∀ i, d i ≠ 0 := by
    intro i
    dsimp only [d]
    rw [ukpElimWeights_def]
    exact sub_ne_zero.mpr ((ukp_noncollinear_of_strictMono hw hratio).2.2.2 i.1 j i.2)
  set negs := univ.filter fun i : {i : Fin (m + 1) // i ≠ j} ↦ d i < 0
  set absd : {i : Fin (m + 1) // i ≠ j} → ℕ := fun i ↦ (d i).natAbs
  have habs_pos : ∀ i, 0 < absd i := fun i ↦ Int.natAbs_pos.mpr (hd i)
  have hsplit : ∀ i : {i : Fin (m + 1) // i ≠ j},
      PowerSeries.signedGeomSeries R (d i) (hd i) =
        (if d i < 0 then (-PowerSeries.X ^ absd i : PowerSeries R) else 1) *
          PowerSeries.expand (absd i) (habs_pos i).ne' (PowerSeries.mk 1 : PowerSeries R) := by
    intro i
    by_cases hi : d i < 0
    · rw [PowerSeries.signedGeomSeries_of_neg R hi, ite_eq_left hi, neg_mul]
    · have hpos : 0 < d i := lt_of_le_of_ne (not_lt.mp hi) (hd i).symm
      rw [PowerSeries.signedGeomSeries_of_pos R hpos, ite_eq_right hi, one_mul]
  have hprod_ps :
      ∏ i : {i : Fin (m + 1) // i ≠ j}, PowerSeries.signedGeomSeries R (d i) (hd i) =
        ((-1 : PowerSeries R) ^ (#negs) * ∏ i ∈ negs, PowerSeries.X ^ absd i) *
          ∏ i : {i : Fin (m + 1) // i ≠ j},
            PowerSeries.expand (absd i) (habs_pos i).ne' (PowerSeries.mk 1 : PowerSeries R) := by
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := univ) (p := fun i ↦ d i < 0)]
    have hnot : ∏ i ∈ univ.filter (fun i ↦ ¬ d i < 0),
        (if d i < 0 then (-PowerSeries.X ^ absd i : PowerSeries R) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
    rw [hnot, mul_one]
    have hnegs : ∏ i ∈ negs,
        (if d i < 0 then (-PowerSeries.X ^ absd i : PowerSeries R) else 1) =
        ∏ i ∈ negs, ((-1 : PowerSeries R) * PowerSeries.X ^ absd i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_left (Finset.mem_filter.mp hi).2, neg_one_mul]
    rw [hnegs, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← map_prod, hprod_ps, map_mul, map_mul, map_pow, map_neg, map_one, map_prod]
  simp only [HahnSeries.ofPowerSeries_X_pow]
  rw [PowerSeries.mk_scalarPartitionCount_eq_prod_expand habs_pos]

/-- Exact sign-and-shift evaluation formula for `ukpCayleyTerm` (`\eqref{scalar_evaluate}`):
`W_j(s) = (-1)^(#negs) W(l_j + ∑_{i ∈ negs} d_{j,i}, |d_j|)`. -/
theorem ukpCayleyTerm_eq_signed_shift {m : ℕ} {w v : Fin m → ℕ} (hw : ∀ i : Fin m, 0 < w i)
    (hratio : StrictMono (ukpRatio w v)) (W V : ℤ) (j : Fin (m + 1)) :
    let d := ukpElimWeights w v j
    let negs := univ.filter fun i : {i : Fin (m + 1) // i ≠ j} ↦ d i < 0
    ukpCayleyTerm w v W V j =
      (-1 : ℤ) ^ (#negs) *
        (scalarPartitionCount (fun i ↦ (d i).natAbs)
          (ukpTarget w v W V j + ∑ i ∈ negs, d i) : ℤ) := by
  have hnc := (ukp_noncollinear_of_strictMono hw hratio).2.2.2
  have hd : ∀ i : {i : Fin (m + 1) // i ≠ j}, ukpElimWeights w v j i ≠ 0 := fun i ↦ by
    rw [ukpElimWeights_def]
    exact sub_ne_zero.mpr (hnc i.1 j i.2)
  rw [ukpCayleyTerm_def, signedScalarPartitionCount_eq_signed_shift hd]

/-- Sylvester wave quasi-polynomiality and Bernoulli-basis expansion (lines 302–305) for the
unsigned scalar partition counts `s ↦ W(s, |d_j|)` appearing in Cayley's UKP reduction,
whenever `0 < m`. -/
theorem ukp_positiveScalar_quasiPolynomial_bernoulli {m : ℕ} (hm : 0 < m) {w v : Fin m → ℕ}
    (hw : ∀ i : Fin m, 0 < w i) (hratio : StrictMono (ukpRatio w v)) (j : Fin (m + 1)) :
    let absd : {i : Fin (m + 1) // i ≠ j} → ℕ := fun i ↦ (ukpElimWeights w v j i).natAbs
    (∀ s : ℕ, (scalarPartitionCount absd (s : ℤ) : ℚ) =
        ∑ n ∈ divisorSupport absd, sylvesterWave absd n s) ∧
      IsQuasiPolynomialOfPeriod ℚ ((divisorSupport absd).lcm id)
        (fun s : ℕ ↦ (scalarPartitionCount absd (s : ℤ) : ℚ)) ∧
      (∀ (n : ℕ) (hn : n ∈ divisorSupport absd), ∃ P : Fin n → ℚ[X],
        (∀ r : Fin n,
          P r ∈ Submodule.span ℚ
            (Polynomial.bernoulli '' Set.Iic (divisorMultiplicity absd n - 1)) ∧
          P r = ∑ k ∈ range (divisorMultiplicity absd n),
            (Polynomial.bernoulliBasis.repr (P r) k) • Polynomial.bernoulli k) ∧
        (∀ s : ℕ, sylvesterWave absd n s =
          (P ⟨s % n, Nat.mod_lt s (pos_of_mem_divisorSupport hn)⟩).eval (s : ℚ))) := by
  have hnc := (ukp_noncollinear_of_strictMono hw hratio).2.2.2
  have habs_pos : ∀ i : {i : Fin (m + 1) // i ≠ j}, 0 < (ukpElimWeights w v j i).natAbs :=
    fun i ↦ Int.natAbs_pos.mpr (by
      rw [ukpElimWeights_def]
      exact sub_ne_zero.mpr (hnc i.1 j i.2))
  have : Nonempty {i : Fin (m + 1) // i ≠ j} := by
    by_cases hj : j = 0
    · exact ⟨⟨⟨1, by omega⟩, by intro h; simp [hj] at h⟩⟩
    · exact ⟨⟨0, Ne.symm hj⟩⟩
  exact ⟨scalarPartitionCount_eq_sum_sylvesterWave habs_pos,
    scalarPartitionCount_isQuasiPolynomialOfPeriod_lcm habs_pos,
    fun n hn ↦ sylvesterWave_constituents_in_bernoulliBasis habs_pos hn⟩

end CayleySection

end Papers.arxiv_2506_23499
