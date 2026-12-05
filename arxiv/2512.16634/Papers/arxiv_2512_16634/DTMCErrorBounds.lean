module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.ErrorBounds

/-!
# Wasserstein Error Bounds for Discrete-Time Markov Chain Aggregations

This module formalizes Section 3.2 of Fabian Michel, *"Wasserstein error bounds for aggregations of
continuous-time Markov chains"* (`arXiv:2512.16634`), establishing:

* Transient distributions `dtmcTransient` and `dtmcApproxTransient` for finite DTMCs and their
  disaggregated aggregations.
* Dual representation and row- and matrix-norm upper bounds for the one-step DTMC approximation
  error `W₁((π ᵥ* PBar) ᵥ* A, (π ᵥ* A) ᵥ* P)`.
* Ollivier one-step Wasserstein contraction via `minRicciCurvatureDTMC`.
* One-step error propagation (`\eqref{eq:dtmc_step_bound}`) and iterated geometric multi-step
  Wasserstein error bounds.

## Main declarations

* `Papers.«arxiv-2512.16634».dtmcTransient`, `Papers.«arxiv-2512.16634».dtmcApproxTransient`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_approx_eq`,
  `Papers.«arxiv-2512.16634».exists_isBoundedLipPot_wassersteinVec_dtmc_approx_eq`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_approx_le_rowWassersteinNorm`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_approx_le_wassersteinMatrixNorm`.
* `Papers.«arxiv-2512.16634».one_sub_minRicciCurvatureDTMC_nonneg`,
  `Papers.«arxiv-2512.16634».wassersteinVec_vecMul_le_of_minRicciCurvatureDTMC`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_step_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_step_le_matrixNorm`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_iterated_le`,
  `Papers.«arxiv-2512.16634».wassersteinVec_dtmc_iterated_le_geom`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 3.2):
* `\label{ssec:w_error_bounds_dtmc}`, `\eqref{eq:dtmc_step_bound}`:
  `wassersteinVec_dtmc_approx_eq`, `exists_isBoundedLipPot_wassersteinVec_dtmc_approx_eq`,
  `wassersteinVec_dtmc_approx_le_rowWassersteinNorm`,
  `wassersteinVec_dtmc_approx_le_wassersteinMatrixNorm`,
  `wassersteinVec_vecMul_le_of_minRicciCurvatureDTMC`, `wassersteinVec_dtmc_step_le`,
  `wassersteinVec_dtmc_step_le_matrixNorm`, `wassersteinVec_dtmc_iterated_le`,
  `wassersteinVec_dtmc_iterated_le_geom`.

-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2512_16634

section DTMCErrorBounds

section DTMCHelpers
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Transient distribution `p₀ ᵥ* P ^ k` of a DTMC after `k` steps. -/
noncomputable def dtmcTransient (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) : S → ℝ := p₀ ᵥ* P ^ k

theorem dtmcTransient_def (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) :
    dtmcTransient p₀ P k = p₀ ᵥ* P ^ k := rfl

@[simp, grind =] theorem dtmcTransient_apply (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) (s : S) :
    dtmcTransient p₀ P k s = (p₀ ᵥ* P ^ k) s := rfl

@[simp, grind =] theorem dtmcTransient_zero (p₀ : S → ℝ) (P : Matrix S S ℝ) :
    dtmcTransient p₀ P 0 = p₀ := by simp [dtmcTransient_def]

/-- One-step recurrence for `dtmcTransient`. -/
theorem dtmcTransient_succ (p₀ : S → ℝ) (P : Matrix S S ℝ) (k : ℕ) :
    dtmcTransient p₀ P (k + 1) = dtmcTransient p₀ P k ᵥ* P := by
  rw [dtmcTransient_def, dtmcTransient_def, pow_succ, Matrix.vecMul_vecMul]

/-- Every step of `dtmcTransient` preserves probability distributions. -/
theorem isProbDist_dtmcTransient {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (k : ℕ) : IsProbDist (dtmcTransient p₀ P k) :=
  dtmcTransient_def p₀ P k ▸ isProbDist_vecMul_pow hp₀ hP k

end DTMCHelpers

section DTMCApproxHelpers
variable {SBar S : Type*} [Fintype SBar] [DecidableEq SBar]

/-- Disaggregated approximate DTMC transient distribution `(π₀ ᵥ* PBar ^ k) ᵥ* A`. -/
noncomputable def dtmcApproxTransient (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (k : ℕ) : S → ℝ := (π₀ ᵥ* PBar ^ k) ᵥ* A

theorem dtmcApproxTransient_def (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ) (A : Matrix SBar S ℝ)
    (k : ℕ) : dtmcApproxTransient π₀ PBar A k = (π₀ ᵥ* PBar ^ k) ᵥ* A := rfl

@[simp, grind =] theorem dtmcApproxTransient_apply (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) (k : ℕ) (s : S) :
    dtmcApproxTransient π₀ PBar A k s = ((π₀ ᵥ* PBar ^ k) ᵥ* A) s := rfl

@[simp, grind =] theorem dtmcApproxTransient_zero (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ)
    (A : Matrix SBar S ℝ) : dtmcApproxTransient π₀ PBar A 0 = π₀ ᵥ* A := by
  simp [dtmcApproxTransient_def]

/-- One-step recurrence for `dtmcApproxTransient`. -/
theorem dtmcApproxTransient_succ (π₀ : SBar → ℝ) (PBar : Matrix SBar SBar ℝ) (A : Matrix SBar S ℝ)
    (k : ℕ) : dtmcApproxTransient π₀ PBar A (k + 1) = (dtmcTransient π₀ PBar k ᵥ* PBar) ᵥ* A := by
  rw [dtmcApproxTransient_def, ← dtmcTransient_def, dtmcTransient_succ]

/-- Every step of `dtmcApproxTransient` preserves probability distributions. -/
theorem isProbDist_dtmcApproxTransient [Fintype S] {π₀ : SBar → ℝ} (hπ₀ : IsProbDist π₀)
    {PBar : Matrix SBar SBar ℝ} (hPBar : IsStochasticMatrix PBar) {A : Matrix SBar S ℝ}
    (hA : IsStochasticMatrix A) (k : ℕ) : IsProbDist (dtmcApproxTransient π₀ PBar A k) :=
  dtmcApproxTransient_def π₀ PBar A k ▸
    isProbDist_vecMul_of_isStochasticMatrix (isProbDist_vecMul_pow hπ₀ hPBar k) hA

end DTMCApproxHelpers

section DTMCOneStep
variable {SBar S : Type*} [Fintype SBar] [Fintype S] [Nonempty S] [PseudoMetricSpace S]
  {π : SBar → ℝ} {PBar : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {P : Matrix S S ℝ}

/-- Dual representation of the one-step DTMC approximation error
`W₁((π ᵥ* PBar) ᵥ* A, (π ᵥ* A) ᵥ* P)`. -/
theorem wassersteinVec_dtmc_approx_eq (hπ : IsProbDist π) (hPBar : IsStochasticMatrix PBar)
    (hA : IsStochasticMatrix A) (hP : IsStochasticMatrix P) :
    wassersteinVec ((π ᵥ* PBar) ᵥ* A) ((π ᵥ* A) ᵥ* P) =
      sSup {r : ℝ | ∃ f : S → ℝ, IsBoundedLipPot f ∧ (π ᵥ* (PBar * A - A * P)) ⬝ᵥ f = r} := by
  have hp := isProbDist_vecMul_of_isStochasticMatrix (hPBar.vecMul_isProbDist hπ) hA
  have hq := hP.vecMul_isProbDist (isProbDist_vecMul_of_isStochasticMatrix hπ hA)
  rw [wassersteinVec_eq_sSup_isBoundedLipPot hp.nonneg hq.nonneg
      (hp.sum_eq_one.trans hq.sum_eq_one.symm)]
  have hsub : (π ᵥ* PBar) ᵥ* A - (π ᵥ* A) ᵥ* P = π ᵥ* (PBar * A - A * P) := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_sub]
  simp_rw [hsub]

/-- Attainment of the supremum in the one-step DTMC approximation error formula. -/
theorem exists_isBoundedLipPot_wassersteinVec_dtmc_approx_eq (hπ : IsProbDist π)
    (hPBar : IsStochasticMatrix PBar) (hA : IsStochasticMatrix A) (hP : IsStochasticMatrix P) :
    ∃ f : S → ℝ, IsBoundedLipPot f ∧
      (π ᵥ* (PBar * A - A * P)) ⬝ᵥ f = wassersteinVec ((π ᵥ* PBar) ᵥ* A) ((π ᵥ* A) ᵥ* P) := by
  have hp := isProbDist_vecMul_of_isStochasticMatrix (hPBar.vecMul_isProbDist hπ) hA
  have hq := hP.vecMul_isProbDist (isProbDist_vecMul_of_isStochasticMatrix hπ hA)
  obtain ⟨f, hf, hfeq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  have hsub : (π ᵥ* PBar) ᵥ* A - (π ᵥ* A) ᵥ* P = π ᵥ* (PBar * A - A * P) := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_sub]
  rw [hsub] at hfeq
  exact ⟨f, hf, hfeq⟩

/-- Row-wise Wasserstein norm upper bound on the one-step DTMC approximation error. -/
theorem wassersteinVec_dtmc_approx_le_rowWassersteinNorm (hπ : IsProbDist π)
    (hPBar : IsStochasticMatrix PBar) (hA : IsStochasticMatrix A) (hP : IsStochasticMatrix P) :
    wassersteinVec ((π ᵥ* PBar) ᵥ* A) ((π ᵥ* A) ᵥ* P) ≤
      π ⬝ᵥ rowWassersteinNorm (PBar * A - A * P) := by
  rw [wassersteinVec_dtmc_approx_eq hπ hPBar hA hP]
  refine csSup_le ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact vecMul_dotProduct_le_dotProduct_rowWassersteinNorm hπ.nonneg _ hf

/-- Matrix-norm upper bound on the one-step DTMC approximation error. -/
theorem wassersteinVec_dtmc_approx_le_wassersteinMatrixNorm [Nonempty SBar] (hπ : IsProbDist π)
    (hPBar : IsStochasticMatrix PBar) (hA : IsStochasticMatrix A) (hP : IsStochasticMatrix P) :
    wassersteinVec ((π ᵥ* PBar) ᵥ* A) ((π ᵥ* A) ᵥ* P) ≤
      (wassersteinMatrixNorm (PBar * A - A * P)).toReal :=
  (wassersteinVec_dtmc_approx_le_rowWassersteinNorm hπ hPBar hA hP).trans
    (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal hπ
      (sum_row_sub_mul_eq_zero_of_isStochasticMatrix hPBar hA hP))

end DTMCOneStep

section DTMCContractionAndMultiStep
variable {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S] [MetricSpace S]

/-- The contraction factor `1 - minRicciCurvatureDTMC P` is always nonnegative. -/
theorem one_sub_minRicciCurvatureDTMC_nonneg (P : Matrix S S ℝ) :
    0 ≤ 1 - minRicciCurvatureDTMC P := by
  obtain ⟨r, s, hrs⟩ := exists_pair_ne S
  have hle := minRicciCurvatureDTMC_le P hrs
  rw [ricciCurvatureDTMC_def] at hle
  have hdiv : 0 ≤ wassersteinVec (P r) (P s) / dist r s :=
    div_nonneg (wassersteinVec_nonneg _ _) dist_nonneg
  linarith

/-- Ollivier one-step Wasserstein contraction for a DTMC transition matrix `P`:
`W₁(p ᵥ* P, q ᵥ* P) ≤ (1 - minRicciCurvatureDTMC P) * W₁(p, q)`. -/
theorem wassersteinVec_vecMul_le_of_minRicciCurvatureDTMC {p q : S → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    wassersteinVec (p ᵥ* P) (q ᵥ* P) ≤ (1 - minRicciCurvatureDTMC P) * wassersteinVec p q := by
  obtain ⟨γ, hγ, hγ_eq⟩ := exists_isDiscreteCoupling_wassersteinVec_eq hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm)
  have hpP := hP.vecMul_isProbDist hp
  have hqP := hP.vecMul_isProbDist hq
  obtain ⟨f, hf_pot, hf_eq⟩ := exists_isBoundedLipPot_wassersteinVec_eq hpP.nonneg hqP.nonneg
    (hpP.sum_eq_one.trans hqP.sum_eq_one.symm)
  rw [← hf_eq, ← Matrix.sub_vecMul, ← Matrix.dotProduct_mulVec]
  have hp_sum : ∑ r, p r * (P *ᵥ f) r = ∑ r, ∑ s, γ r s * (P *ᵥ f) r :=
    Finset.sum_congr rfl fun r _ ↦ by rw [← hγ.sum_snd r, Finset.sum_mul]
  have hq_sum : ∑ s, q s * (P *ᵥ f) s = ∑ r, ∑ s, γ r s * (P *ᵥ f) s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← hγ.sum_fst s, Finset.sum_mul]
  have hdiff_sum : (p - q) ⬝ᵥ (P *ᵥ f) = ∑ r : S, ∑ s : S, γ r s * ((P r - P s) ⬝ᵥ f) := by
    rw [sub_dotProduct, dotProduct, dotProduct, hp_sum, hq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sub_dotProduct, ← mul_sub]; rfl
  rw [hdiff_sum]
  calc
    ∑ r : S, ∑ s : S, γ r s * ((P r - P s) ⬝ᵥ f)
        ≤ ∑ r : S, ∑ s : S, γ r s * ((1 - minRicciCurvatureDTMC P) * dist r s) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          have h1 := dotProduct_sub_le_wassersteinVec (hP.nonneg r) (hP.nonneg s)
            ((hP.row_sum r).trans (hP.row_sum s).symm) hf_pot.isLipOne
          exact mul_le_mul_of_nonneg_left
            (h1.trans (wassersteinVec_row_le_of_minRicciCurvatureDTMC hP r s)) (hγ.nonneg r s)
    _ = (1 - minRicciCurvatureDTMC P) * ∑ r : S, ∑ s : S, dist r s * γ r s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = (1 - minRicciCurvatureDTMC P) * wassersteinVec p q := by rw [hγ_eq]

section MultiStep
variable {SBar : Type*} [Fintype SBar] [DecidableEq SBar]
  {π₀ : SBar → ℝ} {PBar : Matrix SBar SBar ℝ} {A : Matrix SBar S ℝ} {p₀ : S → ℝ} {P : Matrix S S ℝ}

/-- Overall DTMC one-step error bound: `W₁(pTilde_{k+1}, p_{k+1}) ≤ π_k ⬝ᵥ rowWassersteinNorm
(PBar * A - A * P) + (1 - underline{κ}(P)) * W₁(pTilde_k, p_k)`. -/
theorem wassersteinVec_dtmc_step_le (hπ₀ : IsProbDist π₀) (hPBar : IsStochasticMatrix PBar)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hP : IsStochasticMatrix P) (k : ℕ) :
    wassersteinVec (dtmcApproxTransient π₀ PBar A (k + 1)) (dtmcTransient p₀ P (k + 1)) ≤
      dtmcTransient π₀ PBar k ⬝ᵥ rowWassersteinNorm (PBar * A - A * P) +
        (1 - minRicciCurvatureDTMC P) *
          wassersteinVec (dtmcApproxTransient π₀ PBar A k) (dtmcTransient p₀ P k) := by
  have hπk := isProbDist_dtmcTransient hπ₀ hPBar k
  have hpTilde_k := isProbDist_dtmcApproxTransient hπ₀ hPBar hA k
  have hpk := isProbDist_dtmcTransient hp₀ hP k
  have h1 := isProbDist_dtmcApproxTransient hπ₀ hPBar hA (k + 1)
  have h2 := hP.vecMul_isProbDist hpTilde_k
  have h3 := isProbDist_dtmcTransient hp₀ hP (k + 1)
  have htri := wassersteinVec_triangle h1.nonneg h2.nonneg h3.nonneg
    (h1.sum_eq_one.trans h2.sum_eq_one.symm) (h2.sum_eq_one.trans h3.sum_eq_one.symm)
  have h_approx := wassersteinVec_dtmc_approx_le_rowWassersteinNorm hπk hPBar hA hP
  have h_accum := wassersteinVec_vecMul_le_of_minRicciCurvatureDTMC hpTilde_k hpk hP
  have h_eq1 : wassersteinVec (dtmcApproxTransient π₀ PBar A (k + 1))
      (dtmcApproxTransient π₀ PBar A k ᵥ* P) =
      wassersteinVec ((dtmcTransient π₀ PBar k ᵥ* PBar) ᵥ* A)
        ((dtmcTransient π₀ PBar k ᵥ* A) ᵥ* P) := by
    rw [dtmcApproxTransient_succ, dtmcApproxTransient_def, dtmcTransient_def]
  have h_eq2 : wassersteinVec (dtmcApproxTransient π₀ PBar A k ᵥ* P)
      (dtmcTransient p₀ P (k + 1)) =
      wassersteinVec (dtmcApproxTransient π₀ PBar A k ᵥ* P) (dtmcTransient p₀ P k ᵥ* P) := by
    rw [dtmcTransient_succ]
  linarith

/-- Matrix-norm form of the DTMC one-step error bound. -/
theorem wassersteinVec_dtmc_step_le_matrixNorm [Nonempty SBar] (hπ₀ : IsProbDist π₀)
    (hPBar : IsStochasticMatrix PBar) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hP : IsStochasticMatrix P) (k : ℕ) :
    wassersteinVec (dtmcApproxTransient π₀ PBar A (k + 1)) (dtmcTransient p₀ P (k + 1)) ≤
      (wassersteinMatrixNorm (PBar * A - A * P)).toReal +
        (1 - minRicciCurvatureDTMC P) *
          wassersteinVec (dtmcApproxTransient π₀ PBar A k) (dtmcTransient p₀ P k) :=
  (wassersteinVec_dtmc_step_le hπ₀ hPBar hA hp₀ hP k).trans <| add_le_add
    (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal
      (isProbDist_dtmcTransient hπ₀ hPBar k)
      (sum_row_sub_mul_eq_zero_of_isStochasticMatrix hPBar hA hP)) le_rfl

/-- Multi-step iterated DTMC error bound in terms of the row-wise Wasserstein norm of
`PBar * A - A * P`. -/
theorem wassersteinVec_dtmc_iterated_le (hπ₀ : IsProbDist π₀) (hPBar : IsStochasticMatrix PBar)
    (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀) (hP : IsStochasticMatrix P) (k : ℕ) :
    wassersteinVec (dtmcApproxTransient π₀ PBar A k) (dtmcTransient p₀ P k) ≤
      (1 - minRicciCurvatureDTMC P) ^ k * wassersteinVec (π₀ ᵥ* A) p₀ +
        ∑ j ∈ Finset.range k, (1 - minRicciCurvatureDTMC P) ^ (k - 1 - j) *
          (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) := by
  let c : ℝ := 1 - minRicciCurvatureDTMC P
  have hc : 0 ≤ c := one_sub_minRicciCurvatureDTMC_nonneg P
  induction k with
  | zero => simp [pow_zero, Finset.range_zero]
  | succ k ih =>
    have hstep := wassersteinVec_dtmc_step_le hπ₀ hPBar hA hp₀ hP k
    have hmul := mul_le_mul_of_nonneg_left ih hc
    have hsum_eq :
        c * ∑ j ∈ Finset.range k,
            c ^ (k - 1 - j) *
              (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) +
          dtmcTransient π₀ PBar k ⬝ᵥ rowWassersteinNorm (PBar * A - A * P) =
        ∑ j ∈ Finset.range (k + 1), c ^ (k + 1 - 1 - j) *
          (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [← mul_assoc, show c * c ^ (k - 1 - j) = c ^ (k - 1 - j + 1) by rw [pow_succ'],
        show k - 1 - j + 1 = k - j by omega]
    calc
      wassersteinVec (dtmcApproxTransient π₀ PBar A (k + 1)) (dtmcTransient p₀ P (k + 1))
          ≤ dtmcTransient π₀ PBar k ⬝ᵥ rowWassersteinNorm (PBar * A - A * P) +
              c * wassersteinVec (dtmcApproxTransient π₀ PBar A k) (dtmcTransient p₀ P k) := hstep
      _ ≤ c ^ (k + 1) * wassersteinVec (π₀ ᵥ* A) p₀ +
            (c * ∑ j ∈ Finset.range k, c ^ (k - 1 - j) *
              (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) +
              dtmcTransient π₀ PBar k ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) := by
          rw [pow_succ', mul_add] at *; linarith
      _ = c ^ (k + 1) * wassersteinVec (π₀ ᵥ* A) p₀ +
            ∑ j ∈ Finset.range (k + 1), c ^ (k + 1 - 1 - j) *
              (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) := by rw [hsum_eq]

/-- Closed-form geometric multi-step DTMC error bound using
`wassersteinMatrixNorm (PBar * A - A * P)`. -/
theorem wassersteinVec_dtmc_iterated_le_geom [Nonempty SBar] (hπ₀ : IsProbDist π₀)
    (hPBar : IsStochasticMatrix PBar) (hA : IsStochasticMatrix A) (hp₀ : IsProbDist p₀)
    (hP : IsStochasticMatrix P) (k : ℕ) :
    wassersteinVec (dtmcApproxTransient π₀ PBar A k) (dtmcTransient p₀ P k) ≤
      if minRicciCurvatureDTMC P ≠ 0 then
        (1 - minRicciCurvatureDTMC P) ^ k * wassersteinVec (π₀ ᵥ* A) p₀ +
          (1 - (1 - minRicciCurvatureDTMC P) ^ k) / minRicciCurvatureDTMC P *
            (wassersteinMatrixNorm (PBar * A - A * P)).toReal
      else
        wassersteinVec (π₀ ᵥ* A) p₀ +
          (k : ℝ) * (wassersteinMatrixNorm (PBar * A - A * P)).toReal := by
  let c : ℝ := 1 - minRicciCurvatureDTMC P
  let ε : ℝ := (wassersteinMatrixNorm (PBar * A - A * P)).toReal
  have hc : 0 ≤ c := one_sub_minRicciCurvatureDTMC_nonneg P
  have h_sum_le : ∑ j ∈ Finset.range k,
        c ^ (k - 1 - j) * (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P)) ≤
      (∑ j ∈ Finset.range k, c ^ j) * ε := by
    calc
      ∑ j ∈ Finset.range k,
          c ^ (k - 1 - j) * (dtmcTransient π₀ PBar j ⬝ᵥ rowWassersteinNorm (PBar * A - A * P))
          ≤ ∑ j ∈ Finset.range k, c ^ (k - 1 - j) * ε :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (dotProduct_rowWassersteinNorm_le_wassersteinMatrixNorm_toReal
                (isProbDist_dtmcTransient hπ₀ hPBar j)
                (sum_row_sub_mul_eq_zero_of_isStochasticMatrix hPBar hA hP)) (pow_nonneg hc _)
      _ = (∑ j ∈ Finset.range k, c ^ (k - 1 - j)) * ε := (Finset.sum_mul ..).symm
      _ = (∑ j ∈ Finset.range k, c ^ j) * ε := by rw [Finset.sum_range_reflect (fun i ↦ c ^ i) k]
  have hiter := (wassersteinVec_dtmc_iterated_le hπ₀ hPBar hA hp₀ hP k).trans
    (add_le_add le_rfl h_sum_le)
  by_cases hκ : minRicciCurvatureDTMC P = 0
  · have hc1 : c = 1 := by dsimp only [c]; rw [hκ, sub_zero]
    rw [ite_eq_right (not_not.mpr hκ)]
    have hsum1 : ∑ j ∈ Finset.range k, c ^ j = (k : ℝ) := by simp [hc1]
    rw [hsum1, hκ, sub_zero, one_pow, one_mul] at hiter
    exact hiter
  · have hc_ne : c ≠ 1 := by dsimp only [c]; intro heq; exact hκ (by linarith)
    rw [ite_eq_left hκ]
    have hgeom : ∑ j ∈ Finset.range k, c ^ j = (1 - c ^ k) / minRicciCurvatureDTMC P := by
      rw [geom_sum_eq hc_ne, show c - 1 = -minRicciCurvatureDTMC P by dsimp only [c]; ring]
      field_simp; ring
    simpa only [c, ε, hgeom] using hiter

end MultiStep

end DTMCContractionAndMultiStep

end DTMCErrorBounds

end Papers.arxiv_2512_16634
