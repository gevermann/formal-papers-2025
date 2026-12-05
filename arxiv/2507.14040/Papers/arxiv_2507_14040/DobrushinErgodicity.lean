module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santos Gutierrez, Niccolo Zagli,
   Giulia Carigi, "Markov matrix perturbations to optimize dynamical and entropy functionals",
   arXiv:2507.14040, https://arxiv.org/abs/2507.14040. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2507_14040.MarkovPerturbation

import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Dobrushin Ergodicity Coefficient and Spectral-Perturbation Mixing Bounds

Formalization of Section 2 (`\label{sec:pert_markov}`, lines 273–416) of
`revised_arxiv.tex` (`arXiv:2507.14040v2`), proved under standard
Lean axioms:

1. Dobrushin ergodicity coefficient `ergCoeff` and zero-sum `ℓ¹` operator norm `ergOpCoeff`.
2. Equivalence `ergCoeff M = ergOpCoeff M` for unit-column-sum matrices, variational `sSup`
   formula `\eqref{eq:erg_con}`, exact contraction and attainment on zero-sum vectors, positive
   homogeneity, subadditivity `|ergCoeff (M + P) - ergCoeff M| ≤ ergOpCoeff P ≤ ‖P‖₁`, and the
   sharp Frobenius bound `ergOpCoeff P ≤ √(N / 2) ‖P‖_F`.
3. Seneta–Bauer non-unit eigenvalue bound `‖μ‖ ≤ ergCoeff M`, algebraic simplicity of `1` for
   unichain matrices, geometric `ℓ¹` convergence and uniqueness under `ergCoeff A < 1`,
   column-stochasticity and strict positivity preservation under `\eqref{eq:eps_M(P)}`, and
   Proposition 2.1 together with its irreducibility refinement
   and concrete `Fin 2` witness.

## Main declarations

* `ergCoeff`, `ergCoeff_def`, `ergCoeff_eq_one_sub_inf'`, `ergOpCoeff`, `ergOpCoeff_def`,
  `ergOpCoeff_nonneg`, `ergOpCoeff_add_le`, `abs_ergOpCoeff_sub_le`, `ergOpCoeff_smul_of_nonneg`,
  `ergOpCoeff_le_l1OpNorm`, `ergOpCoeff_le_sqrt_card_div_two_mul_frobenius`,
  `ergCoeff_eq_ergOpCoeff_of_colSum_eq_one`, `ergCoeff_eq_one_add_ergOpCoeff_of_colSum_eq_zero`,
  `ergOpCoeff_mulVec_le`, `exists_l1VecNorm_eq_ergOpCoeff`, `l1VecNorm_mulVec_le_ergCoeff`,
  `exists_l1VecNorm_mulVec_eq_ergCoeff`, `ergCoeff_eq_sSup`, `abs_ergCoeff_add_sub_le`
* `ergCoeff_nonneg`, `ergCoeff_le_one`, `norm_eigenvalue_le_ergCoeff_of_ne_one`,
  `rootMultiplicity_one_of_isUnichain_transpose`, `existsUnique_stationary_of_ergCoeff_lt_one`,
  `ergodicity_bound_of_l1OpNorm_lt`, `ergodicity_bound_pos_of_isIrreducible_of_l1OpNorm_lt`,
  `mem_colStochastic_add_smul_of_lt_div_abs`, `prop_ergodicity_bound`,
  `prop_ergodicity_bound_pos_of_isIrreducible`, `finTwoPropErgodicityBoundWitness`

## Source correspondence

Corresponds to `arXiv:2507.14040v2` (`revised_arxiv.tex`),
Section 2:
* Lines 273–320 (`\label{assum:markov}`, `\eqref{eq:erg_con}`, `\eqref{eq:exp_mix}`): Dobrushin
  ergodicity coefficient, variational operator norm equivalence on zero-sum vectors, exponential
  mixing, and Seneta–Bauer non-unit eigenvalue bound `‖μ‖ ≤ τ(M)`.
* Lines 362–416 (`\label{assum:perturb}`, `\eqref{eq:eps_M(P)}`, Proposition 2.1
  `\label{prop:ergodicity bound}`): Frobenius-normalized zero-column-sum perturbations,
  preservation of column-stochasticity and strict positivity, and mixing bound
  `τ(M + ε P) < (τ(M) + 1) / 2 < 1` for `0 ≤ ε < (1 - τ(M)) / √(2N)`.

## Implementation notes

* The proof of Proposition 2.1 in Eq. `\eqref{eq:tau_eps:2}` (`revised_arxiv.tex`, line 407)
  writes the intermediate inequality `‖P‖₁ ≤ √(N / 2) ‖P‖_F`, which fails for general matrices
  (the sharp bound for `‖P‖₁` is `√N ‖P‖_F`). The formalization proves the direct sharp bound
  `ergOpCoeff P ≤ √(N / 2) ‖P‖_F` (`ergOpCoeff_le_sqrt_card_div_two_mul_frobenius`), bypassing
  `‖P‖₁` and establishing the exact statement of Proposition 2.1 with its stated constant
  `1 / √(2N)`.
* The `‖P‖₁ < 1 - τ(M)` perturbation stability results (`ergodicity_bound_of_l1OpNorm_lt` and
  `ergodicity_bound_pos_of_isIrreducible_of_l1OpNorm_lt`) are retained alongside Proposition 2.1
  for downstream use in `LinearResponse.lean`.
-/

public section

open Filter ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2507_14040

section DobrushinAndProp21

variable {ι : Type*} [Fintype ι]

private lemma col_min_sum_eq (A : Matrix ι ι ℝ) (j k : ι) :
    2 * ∑ i : ι, min (A i j) (A i k) =
      (∑ i : ι, A i j) + (∑ i : ι, A i k) - ∑ i : ι, |A i j - A i k| := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (A i j) (A i k) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

variable [Nonempty ι]

/-- Dobrushin ergodicity coefficient of a column-stochastic matrix `M`. -/
noncomputable def ergCoeff (M : Matrix ι ι ℝ) : ℝ := (Matrix.transpose M).dobrushinCoeff

/-- Definitional equality for `ergCoeff`. -/
theorem ergCoeff_def (M : Matrix ι ι ℝ) :
    ergCoeff M = (Matrix.transpose M).dobrushinCoeff := by rfl

/-- Explicit column-minimum formula for `ergCoeff M`. -/
theorem ergCoeff_eq_one_sub_inf' (M : Matrix ι ι ℝ) :
    ergCoeff M = 1 - Finset.univ.inf' Finset.univ_nonempty
      (fun jk : ι × ι => ∑ i : ι, min (M i jk.1) (M i jk.2)) := by
  simp only [ergCoeff_def, Matrix.dobrushinCoeff_eq_sup', Matrix.transpose_apply]
  refine le_antisymm
    (Finset.sup'_le _ _ fun xy _ => sub_le_sub_left (Finset.inf'_le
      (fun jk : ι × ι => ∑ i, min (M i jk.1) (M i jk.2)) (Finset.mem_univ xy)) 1)
    (by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine Finset.le_inf' _ _ fun jk _ => ?_
      linarith [Finset.le_sup' (f := fun xy : ι × ι => 1 - ∑ z : ι, min (M z xy.1) (M z xy.2))
        (Finset.mem_univ jk)])

/-- Variational sum-zero `ℓ¹` operator norm `(1 / 2) * max_{j, k} ∑_i |A i j - A i k|`. -/
noncomputable def ergOpCoeff (A : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Finset.univ.sup' Finset.univ_nonempty (fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|)

/-- Definitional equality for `ergOpCoeff`. -/
theorem ergOpCoeff_def (A : Matrix ι ι ℝ) :
    ergOpCoeff A = (1 / 2 : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty (fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|) := by
  rfl

/-- `ergOpCoeff A` is always nonnegative. -/
theorem ergOpCoeff_nonneg (A : Matrix ι ι ℝ) : 0 ≤ ergOpCoeff A := by
  rw [ergOpCoeff_def]
  exact mul_nonneg (by norm_num) (Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary _))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

/-- Subadditivity of `ergOpCoeff`: `ergOpCoeff (A + B) ≤ ergOpCoeff A + ergOpCoeff B`. -/
theorem ergOpCoeff_add_le (A B : Matrix ι ι ℝ) :
    ergOpCoeff (A + B) ≤ ergOpCoeff A + ergOpCoeff B := by
  rw [ergOpCoeff_def, ergOpCoeff_def, ergOpCoeff_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun jk _ => ?_) (by norm_num)
  have hsum : ∑ i : ι, |(A + B) i jk.1 - (A + B) i jk.2| ≤
      (∑ i : ι, |A i jk.1 - A i jk.2|) + ∑ i : ι, |B i jk.1 - B i jk.2| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    calc |(A i jk.1 + B i jk.1) - (A i jk.2 + B i jk.2)|
        = |(A i jk.1 - A i jk.2) + (B i jk.1 - B i jk.2)| := by ring_nf
      _ ≤ |A i jk.1 - A i jk.2| + |B i jk.1 - B i jk.2| := abs_add_le _ _
  exact hsum.trans (add_le_add
    (Finset.le_sup' (f := fun jk : ι × ι => ∑ i, |A i jk.1 - A i jk.2|) (Finset.mem_univ jk))
    (Finset.le_sup' (f := fun jk : ι × ι => ∑ i, |B i jk.1 - B i jk.2|) (Finset.mem_univ jk)))

/-- Lipschitz perturbation bound for `ergOpCoeff`. -/
theorem abs_ergOpCoeff_sub_le (M P : Matrix ι ι ℝ) :
    |ergOpCoeff (M + P) - ergOpCoeff M| ≤ ergOpCoeff P := by
  have hneg : ergOpCoeff (-P) = ergOpCoeff P := by
    simp only [ergOpCoeff_def, Matrix.neg_apply]; congr 1
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun jk _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show -P i jk.1 - -P i jk.2 = -(P i jk.1 - P i jk.2) by ring, abs_neg]
  have h1 := ergOpCoeff_add_le M P
  have h2 : ergOpCoeff M ≤ ergOpCoeff (M + P) + ergOpCoeff P :=
    calc ergOpCoeff M = ergOpCoeff ((M + P) + (-P)) := by simp
      _ ≤ ergOpCoeff (M + P) + ergOpCoeff (-P) := ergOpCoeff_add_le (M + P) (-P)
      _ = ergOpCoeff (M + P) + ergOpCoeff P := by rw [hneg]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `ergOpCoeff P ≤ Matrix.l1OpNorm P` for every matrix `P`. -/
theorem ergOpCoeff_le_l1OpNorm (P : Matrix ι ι ℝ) : ergOpCoeff P ≤ Matrix.l1OpNorm P := by
  rw [ergOpCoeff_def, Matrix.l1OpNorm_eq_sup'_colSum]
  have hle : Finset.univ.sup' Finset.univ_nonempty
      (fun jk : ι × ι => ∑ i : ι, |P i jk.1 - P i jk.2|) ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : ι => ∑ i : ι, |P i j|) := by
    refine Finset.sup'_le _ _ fun jk _ => ?_
    calc ∑ i : ι, |P i jk.1 - P i jk.2|
        ≤ ∑ i : ι, (|P i jk.1| + |P i jk.2|) := Finset.sum_le_sum fun i _ => abs_sub _ _
      _ = (∑ i : ι, |P i jk.1|) + ∑ i : ι, |P i jk.2| := Finset.sum_add_distrib
      _ ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ i, |P i j|) := by
          have := Finset.le_sup' (f := fun j => ∑ i, |P i j|) (Finset.mem_univ jk.1)
          have := Finset.le_sup' (f := fun j => ∑ i, |P i j|) (Finset.mem_univ jk.2); linarith
  linarith

/-- Positive homogeneity of `ergOpCoeff`: `ergOpCoeff (ε • P) = ε * ergOpCoeff P` for `0 ≤ ε`. -/
theorem ergOpCoeff_smul_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) (P : Matrix ι ι ℝ) :
    ergOpCoeff (ε • P) = ε * ergOpCoeff P := by
  rw [ergOpCoeff_def, ergOpCoeff_def]
  have hcol (jk : ι × ι) :
      ∑ i : ι, |(ε • P) i jk.1 - (ε • P) i jk.2| = ε * ∑ i : ι, |P i jk.1 - P i jk.2| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hε]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun jk : ι × ι => ∑ i : ι, |(ε • P) i jk.1 - (ε • P) i jk.2|) =
      ε * Finset.univ.sup' Finset.univ_nonempty
        (fun jk : ι × ι => ∑ i : ι, |P i jk.1 - P i jk.2|) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun jk _ => ?_
      rw [hcol jk]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun p : ι × ι => ∑ i, |P i p.1 - P i p.2|) (Finset.mem_univ jk)) hε
    · obtain ⟨jk, _, hjk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun p : ι × ι => ∑ i : ι, |P i p.1 - P i p.2|)
      rw [hjk, ← hcol jk]
      exact Finset.le_sup'
        (f := fun p : ι × ι => ∑ i, |(ε • P) i p.1 - (ε • P) i p.2|) (Finset.mem_univ jk)
  rw [hsup]; ring

/-- Sharp Frobenius upper bound on the zero-sum `ℓ¹` operator norm:
`ergOpCoeff P ≤ √(N / 2) * ‖P‖_F`. -/
theorem ergOpCoeff_le_sqrt_card_div_two_mul_frobenius (P : Matrix ι ι ℝ) :
    ergOpCoeff P ≤
      Real.sqrt ((Fintype.card ι : ℝ) / 2) * Real.sqrt (∑ i : ι, ∑ j : ι, P i j ^ 2) := by
  classical
  rw [ergOpCoeff_def]
  have hF_nn : 0 ≤ ∑ i : ι, ∑ j : ι, P i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN_nn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun jk : ι × ι => ∑ i : ι, |P i jk.1 - P i jk.2|) ≤
      2 * (Real.sqrt ((Fintype.card ι : ℝ) / 2) *
        Real.sqrt (∑ i : ι, ∑ j : ι, P i j ^ 2)) := by
    refine Finset.sup'_le _ _ fun ⟨j, k⟩ _ => ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    · have hcs : (∑ i : ι, |P i j - P i k|) ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, (P i j - P i k) ^ 2 := by
        let f : ι → ℝ := fun i => |P i j - P i k|
        have hnn : 0 ≤ ∑ a : ι, ∑ b : ι, (f a - f b) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ a : ι, ∑ b : ι, (f a - f b) ^ 2 =
            2 * ((Fintype.card ι : ℝ) * ∑ i : ι, f i ^ 2 - (∑ i : ι, f i) ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          have h2 : ∑ a : ι, 2 * f a = 2 * ∑ a : ι, f a := (Finset.mul_sum ..).symm
          rw [h2]; ring
        have hfsq : ∑ i : ι, f i ^ 2 = ∑ i : ι, (P i j - P i k) ^ 2 := by simp [f]
        rw [hfsq] at hexp
        change (∑ i : ι, f i) ^ 2 ≤ _
        linarith
      have hpair : ∑ i : ι, (P i j - P i k) ^ 2 ≤ 2 * ∑ i : ι, ∑ l : ι, P i l ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsub : P i j ^ 2 + P i k ^ 2 ≤ ∑ l : ι, P i l ^ 2 := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({j, k} : Finset ι)) fun l _ _ => sq_nonneg (P i l)
          rwa [Finset.sum_pair hjk] at hle
        nlinarith [sq_nonneg (P i j + P i k)]
      have hsq : (∑ i : ι, |P i j - P i k|) ^ 2 ≤
          (2 * (Real.sqrt ((Fintype.card ι : ℝ) / 2) *
            Real.sqrt (∑ i : ι, ∑ l : ι, P i l ^ 2))) ^ 2 := by
        have hrhs : (2 * (Real.sqrt ((Fintype.card ι : ℝ) / 2) *
            Real.sqrt (∑ i : ι, ∑ l : ι, P i l ^ 2))) ^ 2 =
            (Fintype.card ι : ℝ) * (2 * ∑ i : ι, ∑ l : ι, P i l ^ 2) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hF_nn]; ring
        rw [hrhs]
        exact hcs.trans (mul_le_mul_of_nonneg_left hpair hN_nn)
      exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp hsq
  linarith

/-- When every column of `M` sums to `1`, `ergCoeff M = ergOpCoeff M`. -/
theorem ergCoeff_eq_ergOpCoeff_of_colSum_eq_one {M : Matrix ι ι ℝ}
    (hM : ∀ j : ι, ∑ i : ι, M i j = 1) : ergCoeff M = ergOpCoeff M := by
  rw [ergCoeff_eq_one_sub_inf', ergOpCoeff_def]
  have hcol (j k : ι) :
      ∑ i : ι, min (M i j) (M i k) = 1 - (1 / 2 : ℝ) * ∑ i : ι, |M i j - M i k| := by
    have hs := col_min_sum_eq M j k; rw [hM j, hM k] at hs; linarith
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine Finset.le_inf' _ _ fun jk _ => ?_; rw [hcol jk.1 jk.2]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p : ι × ι => ∑ i, |M i p.1 - M i p.2|) (Finset.mem_univ jk))
      (by norm_num)) 1
  · obtain ⟨jk, _, hjk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : ι × ι => ∑ i : ι, |M i p.1 - M i p.2|)
    have hinf := Finset.inf'_le (fun p : ι × ι => ∑ i : ι, min (M i p.1) (M i p.2))
      (Finset.mem_univ jk)
    rw [hcol jk.1 jk.2, ← hjk] at hinf; linarith

/-- When every column of `P` sums to `0`, `ergCoeff P = 1 + ergOpCoeff P`. -/
theorem ergCoeff_eq_one_add_ergOpCoeff_of_colSum_eq_zero {P : Matrix ι ι ℝ}
    (hP : ∀ j : ι, ∑ i : ι, P i j = 0) : ergCoeff P = 1 + ergOpCoeff P := by
  rw [ergCoeff_eq_one_sub_inf', ergOpCoeff_def]
  have hcol (j k : ι) :
      ∑ i : ι, min (P i j) (P i k) = -((1 / 2 : ℝ) * ∑ i : ι, |P i j - P i k|) := by
    have hs := col_min_sum_eq P j k; rw [hP j, hP k] at hs; linarith
  refine le_antisymm ?_ ?_
  · have hsup : -(1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun jk : ι × ι => ∑ i : ι, |P i jk.1 - P i jk.2|) ≤ Finset.univ.inf'
        Finset.univ_nonempty (fun jk : ι × ι => ∑ i : ι, min (P i jk.1) (P i jk.2)) := by
      refine Finset.le_inf' _ _ fun jk _ => ?_; rw [hcol jk.1 jk.2]
      have := Finset.le_sup' (f := fun p : ι × ι => ∑ i, |P i p.1 - P i p.2|) (Finset.mem_univ jk)
      linarith
    linarith
  · obtain ⟨jk, _, hjk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : ι × ι => ∑ i : ι, |P i p.1 - P i p.2|)
    have hinf := Finset.inf'_le (fun p : ι × ι => ∑ i : ι, min (P i p.1) (P i p.2))
      (Finset.mem_univ jk)
    rw [hcol jk.1 jk.2, ← hjk] at hinf; linarith

/-- Contraction on zero-sum vectors:
`Matrix.l1VecNorm (A *ᵥ x) ≤ ergOpCoeff A * Matrix.l1VecNorm x`. -/
theorem ergOpCoeff_mulVec_le (A : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∑ i : ι, x i = 0) :
    Matrix.l1VecNorm (A *ᵥ x) ≤ ergOpCoeff A * Matrix.l1VecNorm x := by
  let xp : ι → ℝ := fun j => max (x j) 0
  let xm : ι → ℝ := fun j => max (-x j) 0
  have hxp : ∀ j, 0 ≤ xp j := fun j => le_max_right _ _
  have hxm : ∀ j, 0 ≤ xm j := fun j => le_max_right _ _
  have hdec : ∀ j, x j = xp j - xm j := fun j => by
    rcases le_total 0 (x j) with h | h <;> simp [xp, xm, h]
  have habs : ∀ j, |x j| = xp j + xm j := fun j => by
    rcases le_total 0 (x j) with h | h <;> simp [xp, xm, abs_of_nonneg, abs_of_nonpos, h]
  let S : ℝ := ∑ j : ι, xp j
  have hSm : ∑ j : ι, xm j = S := by
    have h0 : ∑ j : ι, (xp j - xm j) = 0 := by simp_rw [← hdec]; exact hx
    rw [Finset.sum_sub_distrib] at h0; linarith
  have hl1x : Matrix.l1VecNorm x = 2 * S := by
    rw [Matrix.l1VecNorm_def]; simp_rw [habs, Finset.sum_add_distrib, hSm]; dsimp [S]; ring
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ => hxp j) with hS0 | hSpos
  · have hx0 : x = 0 := funext fun j => by
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hxp k).mp hS0.symm j
        (Finset.mem_univ j)
      have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hxm k).mp (hSm.trans hS0.symm) j
        (Finset.mem_univ j)
      simp [hdec j, hp0, hm0]
    simp [hx0, Matrix.l1VecNorm_def]
  · have hrow (i : ι) : S * (A *ᵥ x) i = ∑ j : ι, ∑ k : ι, xp j * xm k * (A i j - A i k) := by
      have hid : (A *ᵥ x) i = ∑ j : ι, A i j * xp j - ∑ k : ι, A i k * xm k := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [hdec j, mul_sub]
      have h1 : S * ∑ j : ι, A i j * xp j = ∑ j : ι, ∑ k : ι, xp j * xm k * A i j := by
        rw [← hSm, Finset.sum_mul, Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _,
          Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have h2 : S * ∑ k : ι, A i k * xm k = ∑ j : ι, ∑ k : ι, xp j * xm k * A i k := by
        dsimp [S]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hid, mul_sub, h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have hstep1 : S * Matrix.l1VecNorm (A *ᵥ x) ≤
        ∑ i : ι, ∑ j : ι, ∑ k : ι, xp j * xm k * |A i j - A i k| := by
      rw [Matrix.l1VecNorm_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← abs_of_pos (show 0 < S from hSpos), ← abs_mul, hrow i]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hxp j) (hxm k))]
    have hstep2 : (∑ i : ι, ∑ j : ι, ∑ k : ι, xp j * xm k * |A i j - A i k|) ≤
        S * (ergOpCoeff A * Matrix.l1VecNorm x) := by
      calc (∑ i : ι, ∑ j : ι, ∑ k : ι, xp j * xm k * |A i j - A i k|)
          = ∑ j : ι, ∑ k : ι, xp j * xm k * ∑ i : ι, |A i j - A i k| := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
        _ ≤ ∑ j : ι, ∑ k : ι, xp j * xm k * (2 * ergOpCoeff A) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hxp j) (hxm k))
            rw [ergOpCoeff_def]
            have hsup := Finset.le_sup' (f := fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|)
              (Finset.mem_univ (j, k))
            linarith
        _ = S * (ergOpCoeff A * Matrix.l1VecNorm x) := by
            rw [hl1x]; simp only [← Finset.sum_mul, ← Finset.mul_sum, hSm]; dsimp [S]; ring
    exact le_of_mul_le_mul_left (hstep1.trans hstep2) hSpos

/-- Attainment of `ergOpCoeff A` on `[Nontrivial ι]`. -/
theorem exists_l1VecNorm_eq_ergOpCoeff [Nontrivial ι] (A : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, Matrix.l1VecNorm x = 1 ∧ ∑ i : ι, x i = 0 ∧
      Matrix.l1VecNorm (A *ᵥ x) = ergOpCoeff A := by
  classical
  obtain ⟨⟨j₀, k₀⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|)
  obtain ⟨j₁, k₁, hne, hjk⟩ : ∃ j₁ k₁ : ι, j₁ ≠ k₁ ∧
      Finset.univ.sup' Finset.univ_nonempty (fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|) =
        ∑ i : ι, |A i j₁ - A i k₁| := by
    by_cases hjk0 : j₀ = k₀
    · obtain ⟨k', hk'⟩ := exists_ne j₀; refine ⟨j₀, k', hk'.symm, ?_⟩
      have hsup0 : Finset.univ.sup' Finset.univ_nonempty
          (fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|) = 0 := hmax.trans (by simp [hjk0])
      have hle0 := hsup0 ▸ Finset.le_sup' (f := fun jk : ι × ι => ∑ i : ι, |A i jk.1 - A i jk.2|)
        (Finset.mem_univ (j₀, k'))
      linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (A i j₀ - A i k')]
    · exact ⟨j₀, k₀, hjk0, hmax⟩
  let e1 : ι → ℝ := Pi.single j₁ (1 : ℝ)
  let e2 : ι → ℝ := Pi.single k₁ (1 : ℝ)
  let x : ι → ℝ := (1 / 2 : ℝ) • (e1 - e2)
  have hx_l1 : Matrix.l1VecNorm x = 1 := by
    rw [Matrix.l1VecNorm_def]
    have hsplit : ∑ i : ι, |x i| = (1 / 2 : ℝ) * ∑ i : ι, |e1 i - e2 i| := by
      simp only [x, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← Finset.mul_sum]
    have h2 : ∑ i : ι, |e1 i - e2 i| = (2 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase (Finset.univ.erase j₁) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase j₁).erase k₁, |e1 i - e2 i| = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [e1, e2, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
            (Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [e1, e2, Pi.single_apply, hne, hne.symm, ↓reduceIte, sub_zero, zero_sub, abs_one,
        abs_neg, add_zero]
      norm_num
    rw [hsplit, h2]; norm_num
  have hAx : Matrix.l1VecNorm (A *ᵥ x) = ergOpCoeff A := by
    rw [Matrix.l1VecNorm_def, ergOpCoeff_def, hjk]
    have hvec (i : ι) : (A *ᵥ x) i = (1 / 2 : ℝ) * (A i j₁ - A i k₁) := by
      simp [x, e1, e2, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_single, smul_eq_mul]
    simp_rw [hvec, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← Finset.mul_sum]
  exact ⟨x, hx_l1, by simp [x, e1, e2, ← Finset.mul_sum, Finset.sum_sub_distrib], hAx⟩

/-- Variational contraction bound for `ergCoeff` on zero-sum vectors when columns sum to `1`. -/
theorem l1VecNorm_mulVec_le_ergCoeff {M : Matrix ι ι ℝ} (hM : ∀ j : ι, ∑ i : ι, M i j = 1)
    {x : ι → ℝ} (hx : ∑ i : ι, x i = 0) :
    Matrix.l1VecNorm (M *ᵥ x) ≤ ergCoeff M * Matrix.l1VecNorm x := by
  rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one hM]; exact ergOpCoeff_mulVec_le M hx

/-- Attainment of the variational formula for `ergCoeff M` on `[Nontrivial ι]`. -/
theorem exists_l1VecNorm_mulVec_eq_ergCoeff [Nontrivial ι] {M : Matrix ι ι ℝ}
    (hM : ∀ j : ι, ∑ i : ι, M i j = 1) :
    ∃ x : ι → ℝ, Matrix.l1VecNorm x = 1 ∧ ∑ i : ι, x i = 0 ∧
      Matrix.l1VecNorm (M *ᵥ x) = ergCoeff M := by
  rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one hM]; exact exists_l1VecNorm_eq_ergOpCoeff M

/-- Variational `sSup` characterization of `ergCoeff M` on `[Nontrivial ι]`. -/
theorem ergCoeff_eq_sSup [Nontrivial ι] {M : Matrix ι ι ℝ} (hM : ∀ j : ι, ∑ i : ι, M i j = 1) :
    ergCoeff M = sSup {r : ℝ | ∃ x : ι → ℝ,
      Matrix.l1VecNorm x = 1 ∧ ∑ i : ι, x i = 0 ∧ r = Matrix.l1VecNorm (M *ᵥ x)} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx1, hx0, hxeq⟩ := exists_l1VecNorm_mulVec_eq_ergCoeff hM
    exact le_csSup ⟨ergCoeff M, fun _ ⟨y, hy1, hy0, hr⟩ => hr ▸ by
      simpa [hy1] using l1VecNorm_mulVec_le_ergCoeff hM hy0⟩ ⟨x, hx1, hx0, hxeq.symm⟩
  · refine Real.sSup_le (fun _ ⟨x, hx1, hx0, hr⟩ => hr ▸ by
      simpa [hx1] using l1VecNorm_mulVec_le_ergCoeff hM hx0) ?_
    rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one hM]; exact ergOpCoeff_nonneg M

/-- Subadditive perturbation bound for `ergCoeff`. -/
theorem abs_ergCoeff_add_sub_le {M P : Matrix ι ι ℝ}
    (hM : ∀ j : ι, ∑ i : ι, M i j = 1) (hP : ∀ j : ι, ∑ i : ι, P i j = 0) :
    |ergCoeff (M + P) - ergCoeff M| ≤ ergOpCoeff P ∧ ergOpCoeff P ≤ Matrix.l1OpNorm P := by
  have hMP : ∀ j : ι, ∑ i : ι, (M + P) i j = 1 := fun j => by
    simp [Finset.sum_add_distrib, hM j, hP j]
  rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one hMP, ergCoeff_eq_ergOpCoeff_of_colSum_eq_one hM]
  exact ⟨abs_ergOpCoeff_sub_le M P, ergOpCoeff_le_l1OpNorm P⟩

variable [DecidableEq ι]

/-- Nonnegativity of `ergCoeff M` for column-stochastic `M`. -/
theorem ergCoeff_nonneg {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) : 0 ≤ ergCoeff M :=
  Matrix.dobrushinCoeff_nonneg (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hM)

/-- Upper bound `ergCoeff M ≤ 1` for column-stochastic `M`. -/
theorem ergCoeff_le_one {M : Matrix ι ι ℝ} (hM : M ∈ Matrix.colStochastic ℝ ι) : ergCoeff M ≤ 1 :=
  Matrix.dobrushinCoeff_le_one (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hM)

private lemma l1VecNorm_pow_mulVec_le_of_sum_eq_zero {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) {w : ι → ℝ} (hw : ∑ i : ι, w i = 0) (t : ℕ) :
    Matrix.l1VecNorm (M ^ t *ᵥ w) ≤ (ergCoeff M) ^ t * Matrix.l1VecNorm w := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', mul_assoc]
    have hsum_t : ∑ i : ι, (M ^ t *ᵥ w) i = 0 := by
      rw [Matrix.sum_mulVec_of_mem_colStochastic (Submonoid.pow_mem _ hM t), hw]
    exact (l1VecNorm_mulVec_le_ergCoeff (Matrix.sum_col_of_mem_colStochastic hM) hsum_t).trans
      (mul_le_mul_of_nonneg_left ih (ergCoeff_nonneg hM))

/-- Seneta–Bauer bound: every non-unit complex eigenvalue `μ` of a column-stochastic matrix `M`
satisfies `‖μ‖ ≤ ergCoeff M`. -/
theorem norm_eigenvalue_le_ergCoeff_of_ne_one {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) {μ : ℂ} (hμ_ne : μ ≠ 1)
    (hμ : μ ∈ spectrum ℂ (M.map Complex.ofReal)) : ‖μ‖ ≤ ergCoeff M := by
  obtain ⟨z, hz_ne, hz_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hz_sum : ∑ i : ι, z i = 0 := by
    have h1M : (1 : ι → ℂ) ᵥ* (M.map Complex.ofReal) = 1 := by
      ext j; simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Matrix.map_apply]
      norm_cast; exact Matrix.sum_col_of_mem_colStochastic hM j
    have h1 : (1 : ι → ℂ) ⬝ᵥ z = (1 : ι → ℂ) ⬝ᵥ (μ • z) := by
      calc (1 : ι → ℂ) ⬝ᵥ z = ((1 : ι → ℂ) ᵥ* M.map Complex.ofReal) ⬝ᵥ z := by rw [h1M]
        _ = (1 : ι → ℂ) ⬝ᵥ (M.map Complex.ofReal *ᵥ z) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (1 : ι → ℂ) ⬝ᵥ (μ • z) := by rw [hz_eig]
    simp only [dotProduct, Pi.one_apply, one_mul, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (1 - μ) * ∑ i, z i = 0)).resolve_left
      (sub_ne_zero.mpr hμ_ne.symm)
  let x : ι → ℝ := fun i => (z i).re
  let y : ι → ℝ := fun i => (z i).im
  have hx_sum : ∑ i : ι, x i = 0 := by simpa [x] using congrArg Complex.re hz_sum
  have hy_sum : ∑ i : ι, y i = 0 := by simpa [y] using congrArg Complex.im hz_sum
  have hpow_eig : ∀ t : ℕ, ((M ^ t).map Complex.ofReal) *ᵥ z = μ ^ t • z := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have hmap : ((M ^ (t + 1)).map Complex.ofReal) =
          (M.map Complex.ofReal) * ((M ^ t).map Complex.ofReal) := by
        rw [pow_succ']; ext i j; simp [Matrix.mul_apply]
      rw [hmap, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz_eig, smul_smul, pow_succ',
        mul_comm]
  let S : ℝ := ∑ i : ι, ‖z i‖
  have hS_pos : 0 < S := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
    exact Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨i₀, Finset.mem_univ i₀, norm_pos_iff.mpr hi₀⟩
  have hre_im_bd : ∑ i : ι, (|(z i).re| + |(z i).im|) ≤ ∑ i : ι, (2 * ‖z i‖) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hre : |(z i).re| ≤ ‖z i‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith)
    have him : |(z i).im| ≤ ‖z i‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith)
    linarith
  have hkey : ∀ t : ℕ, ‖μ‖ ^ t ≤ 2 * (ergCoeff M) ^ t := fun t => by
    have hre : M ^ t *ᵥ x = fun i => (μ ^ t * z i).re := by
      ext i
      simpa [Matrix.mulVec, dotProduct, x] using congrArg Complex.re (congrFun (hpow_eig t) i)
    have him : M ^ t *ᵥ y = fun i => (μ ^ t * z i).im := by
      ext i
      simpa [Matrix.mulVec, dotProduct, y] using congrArg Complex.im (congrFun (hpow_eig t) i)
    have hbd_mul : ‖μ‖ ^ t * S ≤ 2 * (ergCoeff M) ^ t * S := by
      calc ‖μ‖ ^ t * S = ∑ i : ι, ‖μ ^ t * z i‖ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]
        _ ≤ ∑ i : ι, (|(μ ^ t * z i).re| + |(μ ^ t * z i).im|) :=
            Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im _
        _ = Matrix.l1VecNorm (M ^ t *ᵥ x) + Matrix.l1VecNorm (M ^ t *ᵥ y) := by
            rw [Finset.sum_add_distrib, Matrix.l1VecNorm_def, Matrix.l1VecNorm_def, hre, him]
        _ ≤ (ergCoeff M) ^ t * Matrix.l1VecNorm x + (ergCoeff M) ^ t * Matrix.l1VecNorm y :=
            add_le_add (l1VecNorm_pow_mulVec_le_of_sum_eq_zero hM hx_sum t)
              (l1VecNorm_pow_mulVec_le_of_sum_eq_zero hM hy_sum t)
        _ = (ergCoeff M) ^ t * ∑ i : ι, (|(z i).re| + |(z i).im|) := by
            rw [← mul_add, Matrix.l1VecNorm_def, Matrix.l1VecNorm_def, Finset.sum_add_distrib]
        _ ≤ (ergCoeff M) ^ t * ∑ i : ι, (2 * ‖z i‖) :=
            mul_le_mul_of_nonneg_left hre_im_bd (pow_nonneg (ergCoeff_nonneg hM) t)
        _ = 2 * (ergCoeff M) ^ t * S := by rw [← Finset.mul_sum]; ring
    exact le_of_mul_le_mul_right hbd_mul hS_pos
  by_contra hlt
  have hgt : ergCoeff M < ‖μ‖ := not_le.mp hlt
  rcases eq_or_lt_of_le (ergCoeff_nonneg hM) with h0 | hpos
  · have h1 := hkey 1; rw [← h0, pow_one, pow_one, mul_zero] at h1; linarith [norm_nonneg μ]
  · obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt
      ((one_lt_div hpos).mpr hgt)).eventually_gt_atTop 2 |>.exists
    have hkt := hkey t
    have hdiv : (‖μ‖ / ergCoeff M) ^ t ≤ 2 := by
      rw [div_pow, div_le_iff₀ (pow_pos hpos t)]; linarith
    linarith

/-- If `M ∈ Matrix.colStochastic ℝ ι` has `Mᵀ.IsUnichain`, then `1` is an algebraically simple
root of `(M.map Complex.ofReal).charpoly`. -/
theorem rootMultiplicity_one_of_isUnichain_transpose {M : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMT : Mᵀ.IsUnichain) :
    (M.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
  let u := hMT.stationary
  let V : Matrix ι ι ℝ := Matrix.of fun i (_ : ι) => u i
  have hVu : ∑ i : ι, u i = 1 := hMT.isProbDist_stationary.sum_eq_one
  have hVM : V * M = V := by
    ext i j; simp [V, Matrix.mul_apply, ← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hM j]
  have hVV : V * V = V := by ext i j; simp [V, Matrix.mul_apply, ← Finset.mul_sum, hVu]
  have hpoly_eq : Polynomial.X * M.charpoly = (Polynomial.X - 1) * (M - V).charpoly := by
    let pX : Polynomial ℝ := Polynomial.X
    have hmat : V.charmatrix * (M - V).charmatrix = Matrix.scalar ι pX * M.charmatrix := by
      have hV_comm : V.map Polynomial.C * Matrix.scalar ι pX =
          Matrix.scalar ι pX * V.map Polynomial.C := by
        ext i j; simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]; ring
      have hV_M : V.map Polynomial.C * M.map Polynomial.C = V.map Polynomial.C := by
        rw [← Matrix.map_mul]; exact congrArg (Matrix.map · Polynomial.C) hVM
      have hV_V : V.map Polynomial.C * V.map Polynomial.C = V.map Polynomial.C := by
        rw [← Matrix.map_mul]; exact congrArg (Matrix.map · Polynomial.C) hVV
      have hMV_sub : (M - V).map Polynomial.C = M.map Polynomial.C - V.map Polynomial.C := by
        ext i j; simp
      change (Matrix.scalar ι pX - V.map Polynomial.C) *
          (Matrix.scalar ι pX - (M - V).map Polynomial.C) =
        Matrix.scalar ι pX * (Matrix.scalar ι pX - M.map Polynomial.C)
      rw [hMV_sub]; simp only [Matrix.mul_sub, Matrix.sub_mul, hV_M, hV_V, hV_comm]
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul,
      show Matrix.scalar ι pX = Matrix.diagonal (fun _ => pX) from rfl,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hdet
    change V.charpoly * (M - V).charpoly = Polynomial.X ^ Fintype.card ι * M.charpoly at hdet
    have hn : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
    have hV_cp : V.charpoly = Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X - 1) := by
      rw [show V = Matrix.vecMulVec u 1 from by ext i j; simp [V], Matrix.charpoly_vecMulVec,
        show u ⬝ᵥ (1 : ι → ℝ) = 1 from by simpa [dotProduct] using hVu, one_smul]
      have hpow : Polynomial.X ^ Fintype.card ι =
          (Polynomial.X : Polynomial ℝ) ^ (Fintype.card ι - 1) * Polynomial.X := by
        conv_lhs => rw [← hn]
        rw [pow_succ]
      rw [hpow]; ring
    rw [hV_cp] at hdet
    have hdet' : Polynomial.X ^ (Fintype.card ι - 1) * ((Polynomial.X - 1) * (M - V).charpoly) =
        Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X * M.charpoly) := by
      calc Polynomial.X ^ (Fintype.card ι - 1) * ((Polynomial.X - 1) * (M - V).charpoly)
          = Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X - 1) * (M - V).charpoly := by ring
        _ = Polynomial.X ^ Fintype.card ι * M.charpoly := hdet
        _ = Polynomial.X ^ (Fintype.card ι - 1 + 1) * M.charpoly := by rw [hn]
        _ = Polynomial.X ^ (Fintype.card ι - 1) * (Polynomial.X * M.charpoly) := by
            rw [pow_succ']; ring
    exact ((Polynomial.isRegular_X_pow (R := ℝ) (Fintype.card ι - 1)).left.eq_iff.mp hdet').symm
  have hunitB : IsUnit (1 - M + V) := by
    have hT : (1 - M + V)ᵀ = 1 - Mᵀ + hMT.stationaryMatrix := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
        hMT.stationaryMatrix_def, Matrix.of_apply, V, u]
      rw [Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, hT, ← Matrix.isUnit_iff_isUnit_det]
    exact hMT.isUnit_one_sub_add_stationaryMatrix
  have hne1 : (M - V).charpoly.eval 1 ≠ 0 := by
    have hmat : ((M - V).charmatrix.map (Polynomial.evalRingHom (1 : ℝ))) = 1 - M + V := by
      ext i j
      simp only [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.diagonal_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      hmat]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunitB).ne_zero
  have hrm_real : M.charpoly.rootMultiplicity 1 = 1 := by
    have hcp_ne : M.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hsub_ne : (M - V).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hL : (Polynomial.X * M.charpoly).rootMultiplicity 1 = M.charpoly.rootMultiplicity 1 := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hcp_ne),
        Polynomial.rootMultiplicity_eq_zero (by simp), zero_add]
    have hR : ((Polynomial.X - 1) * (M - V).charpoly).rootMultiplicity 1 = 1 := by
      rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hsub_ne),
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_eq_zero hne1]
      simp
    rw [← hL, hpoly_eq, hR]
  have hcp_map : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
      RingHom.mapMatrix_apply]
    congr 1; ext i j
    simp only [Matrix.map_apply, Matrix.charmatrix_apply, Polynomial.coe_mapRingHom]
    by_cases hij : i = j <;> simp [hij]
  rw [hcp_map]
  exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective (1 : ℝ)).symm.trans
    (by simpa using hrm_real)

private lemma exists_stationary_of_ergCoeff_lt_one {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hτ : ergCoeff A < 1) :
    ∃ v : ι → ℝ, IsProbDist v ∧ A *ᵥ v = v := by
  let w₀ : ι → ℝ := Pi.single (Classical.arbitrary ι) (1 : ℝ)
  have hw₀ : IsProbDist w₀ := isProbDist_pi_single _
  let seq : ℕ → ι → ℝ := fun t => A ^ t *ᵥ w₀
  have hpow_col : ∀ t : ℕ, A ^ t ∈ Matrix.colStochastic ℝ ι := fun t => Submonoid.pow_mem _ hA t
  have hzero : ∑ i : ι, (A *ᵥ w₀ - w₀) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib,
      Matrix.sum_mulVec_of_mem_colStochastic hA, sub_self]
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (ergCoeff A) (Matrix.l1VecNorm (A *ᵥ w₀ - w₀)) hτ fun t => by
      rw [dist_eq_norm, norm_sub_rev]
      have hle : ‖seq (t + 1) - seq t‖ ≤ Matrix.l1VecNorm (seq (t + 1) - seq t) :=
        (pi_norm_le_iff_of_nonneg (Matrix.l1VecNorm_nonneg _)).mpr fun i => by
          rw [Real.norm_eq_abs, Matrix.l1VecNorm_def]
          exact Finset.single_le_sum (fun j _ => abs_nonneg ((seq (t + 1) - seq t) j))
            (Finset.mem_univ i)
      have hdiff : seq (t + 1) - seq t = A ^ t *ᵥ (A *ᵥ w₀ - w₀) := by
        dsimp [seq]; rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      exact hle.trans (hdiff ▸ (l1VecNorm_pow_mulVec_le_of_sum_eq_zero hA hzero t).trans_eq
        (mul_comm _ _))
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v, isProbDist_iff.mpr ⟨fun i =>
    ge_of_tendsto ((tendsto_pi_nhds.mp hv_lim) i) (Filter.Eventually.of_forall fun t =>
      Matrix.nonneg_mulVec_of_mem_colStochastic (hpow_col t) hw₀.nonneg i), ?_⟩, ?_⟩
  · have hsum_lim : Tendsto (fun t => ∑ i : ι, seq t i) atTop (𝓝 (∑ i : ι, v i)) :=
      tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.mp hv_lim) i
    have hconst : (fun t => ∑ i : ι, seq t i) = fun _ => 1 := funext fun t => by
      dsimp [seq]; rw [Matrix.sum_mulVec_of_mem_colStochastic (hpow_col t), hw₀.sum_eq_one]
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  · have hcont : Continuous (fun w : ι → ℝ => A *ᵥ w) := continuous_pi fun i =>
      continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
    have h2 : Tendsto (fun t => A *ᵥ seq t) atTop (𝓝 v) := by
      rw [show (fun t => A *ᵥ seq t) = fun t => seq (t + 1) from funext fun t => by
        dsimp [seq]; rw [Matrix.mulVec_mulVec, ← pow_succ']]
      exact hv_lim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hv_lim) h2

private lemma l1VecNorm_pow_sub_stationary_le {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {v : ι → ℝ} (hv_fix : A *ᵥ v = v)
    (hv_sum : ∑ i : ι, v i = 1) {w : ι → ℝ} (hw_sum : ∑ i : ι, w i = 1) (t : ℕ) :
    Matrix.l1VecNorm (A ^ t *ᵥ w - v) ≤ (ergCoeff A) ^ t * Matrix.l1VecNorm (w - v) := by
  have hpow_v : A ^ t *ᵥ v = v := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv_fix]
  rw [show A ^ t *ᵥ w - v = A ^ t *ᵥ (w - v) by rw [Matrix.mulVec_sub, hpow_v]]
  exact l1VecNorm_pow_mulVec_le_of_sum_eq_zero hA
    (by simp [Finset.sum_sub_distrib, hw_sum, hv_sum]) t

/-- If `A ∈ Matrix.colStochastic ℝ ι` satisfies `ergCoeff A < 1`, then `A` has a unique
invariant probability vector `v`, geometric `ℓ¹` contraction, `Aᵀ.IsUnichain` (aperiodic on its
unique closed class), and simple unit eigenvalue `1`. -/
theorem existsUnique_stationary_of_ergCoeff_lt_one {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hτ : ergCoeff A < 1) :
    (∃! v : ι → ℝ, IsProbDist v ∧ A *ᵥ v = v) ∧
      (∀ v : ι → ℝ, IsProbDist v → A *ᵥ v = v →
        ∀ w : ι → ℝ, ∑ i : ι, w i = 1 → ∀ t : ℕ,
          Matrix.l1VecNorm (A ^ t *ᵥ w - v) ≤ (ergCoeff A) ^ t * Matrix.l1VecNorm (w - v)) ∧
      (∃ hAT : Aᵀ.IsUnichain,
        (∀ x ∈ hAT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (Aᵀ ^ k) x x) ∧
          (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1) := by
  obtain ⟨v, hv_prob, hv_fix⟩ := exists_stationary_of_ergCoeff_lt_one hA hτ
  have hτ_nonneg : 0 ≤ ergCoeff A := ergCoeff_nonneg hA
  have hv_uniq : ∀ v' : ι → ℝ, IsProbDist v' ∧ A *ᵥ v' = v' → v' = v := by
    rintro v' ⟨hv'_prob, hv'_fix⟩
    have hbd : ∀ t : ℕ, Matrix.l1VecNorm (v' - v) ≤
        (ergCoeff A) ^ t * Matrix.l1VecNorm (v' - v) := fun t => by
      have hpow_v' : A ^ t *ᵥ v' = v' := by
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv'_fix]
      simpa [hpow_v'] using l1VecNorm_pow_sub_stationary_le hA hv_fix hv_prob.sum_eq_one
        hv'_prob.sum_eq_one t
    have hlim0 :
        Tendsto (fun t : ℕ => (ergCoeff A) ^ t * Matrix.l1VecNorm (v' - v)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_nonneg hτ).mul_const _
    have hl1_0 : Matrix.l1VecNorm (v' - v) = 0 :=
      le_antisymm (ge_of_tendsto hlim0 (Filter.Eventually.of_forall hbd))
        (Matrix.l1VecNorm_nonneg _)
    ext i
    exact sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => abs_nonneg (v' j - v j))).mp hl1_0 i (Finset.mem_univ i)))
  have hAT : Aᵀ.IsUnichain := by
    rw [Matrix.isUnichain_iff_existsUnique_stationary
      ((colStochastic_transpose_iff_isStochasticMatrix A).mp hA)]
    exact ⟨v, ⟨hv_prob, (mulVec_eq_iff_isStationaryMeasure_transpose A v).mp hv_fix⟩,
      fun v' ⟨h1, h2⟩ => hv_uniq v' ⟨h1, (mulVec_eq_iff_isStationaryMeasure_transpose A v').mpr h2⟩⟩
  have hv_eq_stat : v = hAT.stationary := by
    symm; exact hv_uniq hAT.stationary ⟨hAT.isProbDist_stationary,
      (mulVec_eq_iff_isStationaryMeasure_transpose A hAT.stationary).mpr
        hAT.isStationaryMeasure_stationary⟩
  have hAp : ∀ x ∈ hAT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (Aᵀ ^ k) x x := by
    intro x hx
    have hvx_pos : 0 < v x := hv_eq_stat ▸ (hAT.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx
    have hlim_l1 : Tendsto (fun k : ℕ => Matrix.l1VecNorm (A ^ k *ᵥ Pi.single x (1 : ℝ) - v))
        atTop (𝓝 0) :=
      squeeze_zero (fun k => Matrix.l1VecNorm_nonneg _)
        (fun k => l1VecNorm_pow_sub_stationary_le hA hv_fix hv_prob.sum_eq_one
          (isProbDist_pi_single x).sum_eq_one k)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ_nonneg hτ).mul_const _)
    have hcoord : Tendsto (fun k : ℕ => (A ^ k *ᵥ Pi.single x (1 : ℝ)) x - v x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun k => by
        rw [Real.norm_eq_abs, Matrix.l1VecNorm_def]
        exact Finset.single_le_sum (fun j _ =>
          abs_nonneg ((A ^ k *ᵥ Pi.single x (1 : ℝ) - v) j)) (Finset.mem_univ x)) hlim_l1)
    have hlim_x : Tendsto (fun k : ℕ => (A ^ k *ᵥ Pi.single x (1 : ℝ)) x) atTop (𝓝 (v x)) := by
      simpa using hcoord.add_const (v x)
    have hhe : ∀ k : ℕ, (Aᵀ ^ k) x x = (A ^ k *ᵥ Pi.single x (1 : ℝ)) x := fun k => by
      rw [← Matrix.transpose_pow, Matrix.transpose_apply, Matrix.mulVec_single]; simp
    simp_rw [hhe]
    exact eventually_atTop.mp (hlim_x.eventually (lt_mem_nhds hvx_pos))
  refine ⟨⟨v, ⟨hv_prob, hv_fix⟩, hv_uniq⟩,
    fun v₁ h1 h2 w hw t => l1VecNorm_pow_sub_stationary_le hA h2 h1.sum_eq_one hw t,
    hAT, hAp, rootMultiplicity_one_of_isUnichain_transpose hA hAT⟩

/-- Dobrushin perturbation-stability bound: `Matrix.l1OpNorm P < 1 - ergCoeff M` implies
`ergCoeff (M + P) < 1`, unique invariant probability vector `v`, geometric `ℓ¹` convergence,
`(M + P)ᵀ.IsUnichain`, and simple unit eigenvalue `1`. -/
theorem ergodicity_bound_of_l1OpNorm_lt {M P : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι)
    (hP : Matrix.l1OpNorm P < 1 - ergCoeff M) :
    ergCoeff M < 1 ∧ ergCoeff (M + P) < 1 ∧
      (∃! v : ι → ℝ, IsProbDist v ∧ (M + P) *ᵥ v = v) ∧
      (∀ v : ι → ℝ, IsProbDist v → (M + P) *ᵥ v = v →
        ∀ w : ι → ℝ, IsProbDist w → ∀ t : ℕ,
          Matrix.l1VecNorm ((M + P) ^ t *ᵥ w - v) ≤
            (ergCoeff (M + P)) ^ t * Matrix.l1VecNorm (w - v)) ∧
      (∃ hMPT : (M + P)ᵀ.IsUnichain,
        (∀ x ∈ hMPT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < ((M + P)ᵀ ^ k) x x) ∧
          ((M + P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1) := by
  have hM_lt : ergCoeff M < 1 := by have := Matrix.l1OpNorm_nonneg P; linarith
  have hsub := abs_ergCoeff_add_sub_le (Matrix.sum_col_of_mem_colStochastic hM)
    (sum_col_eq_zero_of_mem_colStochastic_add hM hMP)
  have hMP_lt : ergCoeff (M + P) < 1 := by have := (abs_le.mp hsub.1).2; linarith [hsub.2]
  obtain ⟨huniq, hgeom, hAT_bundle⟩ := existsUnique_stationary_of_ergCoeff_lt_one hMP hMP_lt
  exact ⟨hM_lt, hMP_lt, huniq, fun v hv_prob hv_fix w hw_prob t =>
    hgeom v hv_prob hv_fix w hw_prob.sum_eq_one t, hAT_bundle⟩

/-- Irreducibility refinement: when `M + P` is also irreducible, its unique stationary
probability vector `v` satisfies `∀ i, 0 < v i`. -/
theorem ergodicity_bound_pos_of_isIrreducible_of_l1OpNorm_lt {M P : Matrix ι ι ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι) (hMP : M + P ∈ Matrix.colStochastic ℝ ι)
    (hP : Matrix.l1OpNorm P < 1 - ergCoeff M) (hIrr : (M + P).IsIrreducible)
    {v : ι → ℝ} (hv_prob : IsProbDist v) (hv_fix : (M + P) *ᵥ v = v) (i : ι) :
    0 < v i := by
  obtain ⟨-, -, -, -, ⟨hMPT, -, -⟩⟩ := ergodicity_bound_of_l1OpNorm_lt hM hMP hP
  have hv_stat : v = hMPT.stationary :=
    hMPT.eq_stationary hv_prob ((mulVec_eq_iff_isStationaryMeasure_transpose (M + P) v).mp hv_fix)
  rw [hv_stat, hMPT.stationary_pos_iff_mem_uniqueClosedClass i,
    hIrr.transpose.uniqueClosedClass_eq_univ hMPT]
  exact Set.mem_univ i

omit [Nonempty ι] in
/-- For a column-stochastic matrix `M` and zero-column-sum perturbation `P` respecting the zero
pattern of `M`, any amplitude `0 ≤ ε` strictly below `M i j / |P i j|` whenever `P i j < 0`
preserves column-stochasticity and every strictly positive entry of `M`. -/
theorem mem_colStochastic_add_smul_of_lt_div_abs {M P : Matrix ι ι ℝ} {ε : ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι)
    (hC2 : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0)
    (hε_nonneg : 0 ≤ ε)
    (hε_lt : ∀ i j : ι, P i j < 0 → ε < M i j / |P i j|) :
    M + ε • P ∈ Matrix.colStochastic ℝ ι ∧ ∀ i j : ι, 0 < M i j → 0 < (M + ε • P) i j := by
  have hpos : ∀ i j : ι, 0 < M i j → 0 < (M + ε • P) i j := by
    intro i j hMpos
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases lt_or_ge (P i j) 0 with hPneg | hPnn
    · have hlt := hε_lt i j hPneg
      have habs : |P i j| = -P i j := abs_of_neg hPneg
      have habs_pos : 0 < -P i j := neg_pos.mpr hPneg
      rw [habs, lt_div_iff₀ habs_pos] at hlt
      linarith
    · nlinarith
  have hnn : ∀ i j : ι, 0 ≤ (M + ε • P) i j := by
    intro i j
    rcases eq_or_lt_of_le (Matrix.nonneg_of_mem_colStochastic (i := i) (j := j) hM) with h0 | hgt
    · simp [Matrix.add_apply, Matrix.smul_apply, ← h0, hC3 i j h0.symm]
    · exact (hpos i j hgt).le
  have hcol : ∀ j : ι, ∑ i : ι, (M + ε • P) i j = 1 := fun j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Matrix.sum_col_of_mem_colStochastic hM j, hC2 j, mul_zero, add_zero]
  exact ⟨Matrix.mem_colStochastic_iff_sum.mpr ⟨hnn, hcol⟩, hpos⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
private lemma isIrreducible_of_pos_imp {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hB_nonneg : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB_nonneg, fun i j => ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  have hmap : ∀ {a b : ι} (p : @Quiver.Path ι A.toQuiver a b),
      ∃ q : @Quiver.Path ι B.toQuiver a b,
        @Quiver.Path.length ι B.toQuiver a b q = @Quiver.Path.length ι A.toQuiver a b p := by
    intro a b p
    induction p with
    | nil => exact ⟨@Quiver.Path.nil ι B.toQuiver a, rfl⟩
    | cons _ e ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨@Quiver.Path.cons ι B.toQuiver _ _ _ q ⟨hpos _ _ e.down⟩,
        by simp [Quiver.Path.length, hq]⟩
  obtain ⟨q, hq⟩ := hmap p
  exact ⟨q, hq.symm ▸ hp⟩

/-- Ergodicity-coefficient perturbation bound for a Frobenius-normalized zero-column-sum
perturbation `P` preserving the zero pattern of `M`: for `0 ≤ ε < min_{P i j < 0} M i j / |P i j|`
and `ε < (1 - ergCoeff M) / √(2 N)`, the perturbed matrix `M + ε • P` is column-stochastic with
`ergCoeff (M + ε • P) < (ergCoeff M + 1) / 2 < 1`, unique invariant probability vector, geometric
`ℓ¹` convergence, unichain aperiodic transpose, and algebraically simple unit eigenvalue. -/
theorem prop_ergodicity_bound {M P : Matrix ι ι ℝ} {ε : ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι)
    (hτ : ergCoeff M < 1)
    (hC1 : ∑ i : ι, ∑ j : ι, P i j ^ 2 = 1)
    (hC2 : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0)
    (hε_nonneg : 0 ≤ ε)
    (hε_lt : ∀ i j : ι, P i j < 0 → ε < M i j / |P i j|)
    (hε_bound : ε < (1 - ergCoeff M) / Real.sqrt (2 * (Fintype.card ι : ℝ))) :
    M + ε • P ∈ Matrix.colStochastic ℝ ι ∧
      ergCoeff (M + ε • P) < (ergCoeff M + 1) / 2 ∧
      (ergCoeff M + 1) / 2 < 1 ∧
      (∃! v : ι → ℝ, IsProbDist v ∧ (M + ε • P) *ᵥ v = v) ∧
      (∀ v : ι → ℝ, IsProbDist v → (M + ε • P) *ᵥ v = v →
        ∀ w : ι → ℝ, IsProbDist w → ∀ t : ℕ,
          Matrix.l1VecNorm ((M + ε • P) ^ t *ᵥ w - v) ≤
            (ergCoeff (M + ε • P)) ^ t * Matrix.l1VecNorm (w - v)) ∧
      (∃ hMPT : (M + ε • P)ᵀ.IsUnichain,
        (∀ x ∈ hMPT.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
          0 < ((M + ε • P)ᵀ ^ k) x x) ∧
        ((M + ε • P).map Complex.ofReal).charpoly.rootMultiplicity 1 = 1) := by
  obtain ⟨hMP, -⟩ := mem_colStochastic_add_smul_of_lt_div_abs hM hC2 hC3 hε_nonneg hε_lt
  have hεP_col : ∀ j : ι, ∑ i : ι, (ε • P) i j = 0 := fun j => by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hC2 j, mul_zero]
  have hsub := abs_ergCoeff_add_sub_le (Matrix.sum_col_of_mem_colStochastic hM) hεP_col
  have htri : ergCoeff (M + ε • P) ≤ ergCoeff M + ε * ergOpCoeff P := by
    have h1 := (abs_le.mp hsub.1).2
    rw [ergOpCoeff_smul_of_nonneg hε_nonneg P] at h1
    linarith
  have hP_bd : ergOpCoeff P ≤ Real.sqrt ((Fintype.card ι : ℝ) / 2) := by
    have h := ergOpCoeff_le_sqrt_card_div_two_mul_frobenius P
    rw [hC1, Real.sqrt_one, mul_one] at h
    exact h
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrt : 2 * Real.sqrt ((Fintype.card ι : ℝ) / 2) =
      Real.sqrt (2 * (Fintype.card ι : ℝ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hε_mul : ε * Real.sqrt ((Fintype.card ι : ℝ) / 2) < (1 - ergCoeff M) / 2 := by
    have hpos : 0 < 2 * Real.sqrt ((Fintype.card ι : ℝ) / 2) := by positivity
    rw [← hrt, lt_div_iff₀ hpos] at hε_bound
    linarith
  have hMP_lt_half : ergCoeff (M + ε • P) < (ergCoeff M + 1) / 2 := by
    have hmul : ε * ergOpCoeff P ≤ ε * Real.sqrt ((Fintype.card ι : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hP_bd hε_nonneg
    linarith
  have hhalf_lt : (ergCoeff M + 1) / 2 < 1 := by linarith
  obtain ⟨huniq, hgeom, hAT_bundle⟩ :=
    existsUnique_stationary_of_ergCoeff_lt_one hMP (hMP_lt_half.trans hhalf_lt)
  exact ⟨hMP, hMP_lt_half, hhalf_lt, huniq,
    fun v hv_prob hv_fix w hw_prob t => hgeom v hv_prob hv_fix w hw_prob.sum_eq_one t, hAT_bundle⟩

/-- Irreducibility refinement: under the hypotheses of `prop_ergodicity_bound` together with
irreducibility of the unperturbed matrix `M`, the perturbed matrix `M + ε • P` remains irreducible
and its unique stationary probability vector `v` satisfies `∀ i, 0 < v i`. -/
theorem prop_ergodicity_bound_pos_of_isIrreducible {M P : Matrix ι ι ℝ} {ε : ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ ι)
    (hτ : ergCoeff M < 1)
    (hC1 : ∑ i : ι, ∑ j : ι, P i j ^ 2 = 1)
    (hC2 : ∀ j : ι, ∑ i : ι, P i j = 0)
    (hC3 : ∀ i j : ι, M i j = 0 → P i j = 0)
    (hε_nonneg : 0 ≤ ε)
    (hε_lt : ∀ i j : ι, P i j < 0 → ε < M i j / |P i j|)
    (hε_bound : ε < (1 - ergCoeff M) / Real.sqrt (2 * (Fintype.card ι : ℝ)))
    (hIrr : M.IsIrreducible)
    {v : ι → ℝ} (hv_prob : IsProbDist v) (hv_fix : (M + ε • P) *ᵥ v = v) (i : ι) :
    0 < v i := by
  obtain ⟨hMP, hpos⟩ := mem_colStochastic_add_smul_of_lt_div_abs hM hC2 hC3 hε_nonneg hε_lt
  have hIrr_MP : (M + ε • P).IsIrreducible :=
    isIrreducible_of_pos_imp hIrr (fun a b => Matrix.nonneg_of_mem_colStochastic hMP) hpos
  obtain ⟨-, -, -, -, -, ⟨hMPT, -, -⟩⟩ :=
    prop_ergodicity_bound hM hτ hC1 hC2 hC3 hε_nonneg hε_lt hε_bound
  have hv_stat : v = hMPT.stationary :=
    hMPT.eq_stationary hv_prob
      ((mulVec_eq_iff_isStationaryMeasure_transpose (M + ε • P) v).mp hv_fix)
  rw [hv_stat, hMPT.stationary_pos_iff_mem_uniqueClosedClass i,
    hIrr_MP.transpose.uniqueClosedClass_eq_univ hMPT]
  exact Set.mem_univ i

end DobrushinAndProp21

/-- Concrete non-degenerate `Fin 2` witness instantiating `prop_ergodicity_bound` with non-uniform
column-stochastic `M`, unit-Frobenius zero-column-sum perturbation `P`, and amplitude `ε = 1 / 4`.
-/
theorem finTwoPropErgodicityBoundWitness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ) / 4, 1 / 2; 1 / 4, 1 / 2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ) / 2, -(1 / 2); -(1 / 2), 1 / 2]
    let ε : ℝ := 1 / 4
    M ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      ergCoeff M = 1 / 4 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, P i j ^ 2 = 1) ∧
      (∀ j : Fin 2, ∑ i : Fin 2, P i j = 0) ∧
      (∀ i j : Fin 2, M i j = 0 → P i j = 0) ∧
      0 ≤ ε ∧
      (∀ i j : Fin 2, P i j < 0 → ε < M i j / |P i j|) ∧
      ε < (1 - ergCoeff M) / Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ)) ∧
      M + ε • P ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      ergCoeff (M + ε • P) < (ergCoeff M + 1) / 2 ∧
      (∃! v : Fin 2 → ℝ, IsProbDist v ∧ (M + ε • P) *ᵥ v = v) := by
  intro M P ε
  have hM : M ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp [M] <;> norm_num
    · fin_cases j <;> simp [M, Fin.sum_univ_two] <;> norm_num
  have hτ_eq : ergCoeff M = 1 / 4 := by
    rw [ergCoeff_eq_ergOpCoeff_of_colSum_eq_one (Matrix.sum_col_of_mem_colStochastic hM),
      ergOpCoeff_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |M i jk.1 - M i jk.2|) = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun ⟨j, k⟩ _ => ?_
        fin_cases j <;> fin_cases k <;> simp [M, Fin.sum_univ_two] <;> norm_num
      · have hle := Finset.le_sup'
          (f := fun jk : Fin 2 × Fin 2 => ∑ i : Fin 2, |M i jk.1 - M i jk.2|)
          (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
        have hval : ∑ i : Fin 2, |M i 0 - M i 1| = 1 / 2 := by
          simp [M, Fin.sum_univ_two]; norm_num
        linarith
    rw [hsup]; norm_num
  have hτ : ergCoeff M < 1 := by linarith
  have hC1 : ∑ i : Fin 2, ∑ j : Fin 2, P i j ^ 2 = 1 := by
    simp [P, Fin.sum_univ_two]; norm_num
  have hC2 : ∀ j : Fin 2, ∑ i : Fin 2, P i j = 0 := fun j => by
    fin_cases j <;> simp [P, Fin.sum_univ_two]
  have hC3 : ∀ i j : Fin 2, M i j = 0 → P i j = 0 := fun i j h0 => by
    fin_cases i <;> fin_cases j <;> dsimp [M] at h0 <;> norm_num at h0
  have hε_nn : 0 ≤ ε := by norm_num [ε]
  have hε_lt : ∀ i j : Fin 2, P i j < 0 → ε < M i j / |P i j| := fun i j _ => by
    fin_cases i <;> fin_cases j <;> dsimp [M, P, ε] <;> norm_num
  have hε_bd : ε < (1 - ergCoeff M) / Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ)) := by
    rw [hτ_eq, Fintype.card_fin]
    push_cast
    have h4 : Real.sqrt (2 * (2 : ℝ)) = 2 := by
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num [ε]
  obtain ⟨hMP, hMP_lt, -, huniq, -, -⟩ :=
    prop_ergodicity_bound hM hτ hC1 hC2 hC3 hε_nn hε_lt hε_bd
  exact ⟨hM, hτ_eq, hC1, hC2, hC3, hε_nn, hε_lt, hε_bd, hMP, hMP_lt, huniq⟩

end Papers.arxiv_2507_14040
