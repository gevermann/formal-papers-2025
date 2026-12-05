module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Giovannetti, Seth Lloyd, Lorenzo
   Maccone, "A quantum algorithm for estimating the determinant", arXiv:2504.11049,
   https://arxiv.org/abs/2504.11049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2504_11049.SpectralBounds

import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Error Budget for Ideal and Noisy Quantum Spectral Sampling Estimators

This module formalizes the complete statistical and systematic error budget from Appendix C
(`\labell{s:appvit2}`, `main.tex:513-719`), the main text (`main.tex:160-218`), and the binary
truncation skewness analysis from Appendix D (`main.tex:739-744`) of Vittorio Giovannetti,
Seth Lloyd, and Lorenzo Maccone, *"A quantum algorithm for estimating the determinant"*
(`arXiv:2504.11049`).

## Main definitions

- `pmfExpect`, `pmfMse`, `pmfRmse`, `pmfProb`: finite-PMF expectation, mean square error,
  root mean square error, and event probability.
- `idealStringPMF`, `idealSpectralEst`, `idealLogDetEst`: ideal i.i.d. uniform eigenvalue string
  `𝓢_N` and estimator `α_est` (Eqs. `\label{String1}`–`\label{EST1}`).
- `noisySamplePMF`, `noisyStringPMF`, `noisySpectralEst`, `noisyLogDetEst`: coupled noisy QPE
  channel `P(j, k) = P(k | j) / n`, i.i.d. noisy string `𝓢̃_N`, and noisy estimator `α̃_est`
  (Eqs. `\label{String2}`).

## Main results

- `pmfProb_abs_sub_ge_le_mse_div_sq`: Chebyshev/Markov inequality for arbitrary (including biased)
  finite-PMF estimators (`main.tex:544-546, 612`).
- `pmfRmse_le_add`: Minkowski/Cauchy–Schwarz triangle inequality `Δα_err ≤ Δα_qpe + Δα_mc`
  (Eq. `\label{Errore}`, `main.tex:623-636`).
- `idealLogDetEst_eq_sum_count`, `pmfExpect_idealLogDetEst`, `pmfRmse_idealLogDetEst`,
  `chebyshev_idealLogDetEst`, `relError_idealLogDetEst`: counting identity, unbiasedness, exact
  Monte Carlo RMSE `n Δ / √N`, Chebyshev bound, and relative error
  (Eqs. `\label{EST1}`–`\label{ll}`).
- `noisyLogDetEst_eq_sum_count`, `pmfExpect_noisyLogDetEst`: noisy counting identity and exact
  asymptotic bias `α̃ = ∑_{j,k} P(k | j) log λ_j^(k)` (Eqs. `\label{NEW}`).
- `abs_log_sub_log_le`, `abs_log_sub_log_le_rescaled`: logarithm perturbation inequality
  `|log λ_j^(k) - log λ_j| ≤ 2κ δλ / (1 - 2κ δλ)` (Eq. `\label{DEF122}`, `main.tex:643-657`).
- `abs_noisyLogDetEst_sub_idealLogDetEst_le`, `qpeRmse_logDet_le`, `totalRmse_logDet_le`,
  `relError_logDet_le`: exact Appendix C error bounds (Eqs. `\label{NEW1}`–`\label{DDF323}`).
- `relError_logDet_le_eps`, `chebyshev_relError_logDet_le_eps`: target relative accuracy `ε`
  under `N ≥ (2 Δ / (|μ| ε))^2` and `2^m ≥ 2κ (2 / (|μ| ε) + 1)` (`main.tex:692-705`).
- `noisyLogDetEst_le_idealLogDetEst_of_le`, `abs_logDet_le_abs_expect_noisyLogDetEst_of_le`:
  systematic bias direction under downward binary phase truncation (`main.tex:739-744`).
- `relError_logDet_le_linearized_of_ge`, `linearized_pri_counterexample`: one-sided upward
  validity and concrete two-sided counterexample for the linearized main-text inequality
  Eq. `\eqref{pri}` (`main.tex:185-188`), which Appendix C tightens to Eq. `\eqref{DDF323}`.
-/

public section

namespace Papers.arxiv_2504_11049

open scoped BigOperators Matrix
open Cslib.Probability.PMF

section FinitePMFMoments

variable {Ω : Type*} [Fintype Ω]

/-- Expectation `⟨X⟩ = ∑ ω, (p ω).toReal * X ω` of a real function under a finite `PMF`. -/
noncomputable def pmfExpect (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * X ω

/-- Mean square error `⟨(X - c)^2⟩` of `X` around `c` under a finite `PMF`. -/
noncomputable def pmfMse (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) : ℝ :=
  pmfExpect p fun ω ↦ (X ω - c) ^ 2

/-- Root mean square error `√⟨(X - c)^2⟩` of `X` around `c` under a finite `PMF`. -/
noncomputable def pmfRmse (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) : ℝ :=
  Real.sqrt (pmfMse p X c)

/-- Real-valued event probability `P(E) = (p.toOuterMeasure E).toReal` under a finite `PMF`. -/
noncomputable def pmfProb (p : PMF Ω) (P : Ω → Prop) : ℝ :=
  (p.toOuterMeasure {ω : Ω | P ω}).toReal

/-- Sum of real probability masses of a finite `PMF` equals `1`. -/
theorem sum_toReal_pmf (p : PMF Ω) :
    ∑ ω : Ω, (p ω).toReal = 1 := by
  have hne (ω : Ω) : p ω ≠ ⊤ := p.apply_ne_top ω
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hreal := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun ω _ ↦ hne ω), ENNReal.toReal_one] at hreal
  exact hreal

/-- Expansion of `pmfExpect` as a finite weighted sum. -/
theorem pmfExpect_eq_sum (p : PMF Ω) (X : Ω → ℝ) :
    pmfExpect p X = ∑ ω : Ω, (p ω).toReal * X ω := by
  rfl

/-- Expansion of `pmfMse` as `pmfExpect`. -/
theorem pmfMse_eq_expect (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    pmfMse p X c = pmfExpect p fun ω ↦ (X ω - c) ^ 2 := by
  rfl

/-- Expansion of `pmfRmse` as `Real.sqrt (pmfMse p X c)`. -/
theorem pmfRmse_eq_sqrt (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    pmfRmse p X c = Real.sqrt (pmfMse p X c) := by
  rfl

/-- Expectation of a constant is the constant. -/
theorem pmfExpect_const (p : PMF Ω) (c : ℝ) :
    pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect_eq_sum, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- Linearity of `pmfExpect` under addition. -/
theorem pmfExpect_add (p : PMF Ω) (X Y : Ω → ℝ) :
    pmfExpect p (fun ω ↦ X ω + Y ω) = pmfExpect p X + pmfExpect p Y := by
  simp only [pmfExpect_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` under subtraction. -/
theorem pmfExpect_sub (p : PMF Ω) (X Y : Ω → ℝ) :
    pmfExpect p (fun ω ↦ X ω - Y ω) = pmfExpect p X - pmfExpect p Y := by
  simp only [pmfExpect_eq_sum, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `pmfExpect` under scalar multiplication. -/
theorem pmfExpect_const_mul (p : PMF Ω) (c : ℝ) (X : Ω → ℝ) :
    pmfExpect p (fun ω ↦ c * X ω) = c * pmfExpect p X := by
  simp only [pmfExpect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Monotonicity of `pmfExpect` on the support of `p`. -/
theorem pmfExpect_mono_on_support {p : PMF Ω} {X Y : Ω → ℝ}
    (h : ∀ ω ∈ p.support, X ω ≤ Y ω) :
    pmfExpect p X ≤ pmfExpect p Y := by
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : p ω = 0
  · simp [hω]
  · exact mul_le_mul_of_nonneg_left (h ω ((PMF.mem_support_iff p ω).mpr hω)) ENNReal.toReal_nonneg

/-- Strict monotonicity of `pmfExpect` on the support of `p`. -/
theorem pmfExpect_lt_of_lt_on_support {p : PMF Ω} {X Y : Ω → ℝ}
    (h : ∀ ω ∈ p.support, X ω < Y ω) :
    pmfExpect p X < pmfExpect p Y := by
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  have hp0 : 0 < (p ω₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff p ω₀).mp hω₀) (p.apply_ne_top ω₀)
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  refine Finset.sum_lt_sum ?_ ⟨ω₀, Finset.mem_univ ω₀,
    mul_lt_mul_of_pos_left (h ω₀ hω₀) hp0⟩
  intro ω _
  by_cases hω : p ω = 0
  · simp [hω]
  · exact mul_le_mul_of_nonneg_left (h ω ((PMF.mem_support_iff p ω).mpr hω)).le
      ENNReal.toReal_nonneg

/-- Nonnegativity of `pmfMse`. -/
theorem pmfMse_nonneg (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    0 ≤ pmfMse p X c :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Nonnegativity of `pmfRmse`. -/
theorem pmfRmse_nonneg (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    0 ≤ pmfRmse p X c :=
  Real.sqrt_nonneg _

/-- `(pmfRmse p X c) ^ 2 = pmfMse p X c`. -/
theorem sq_pmfRmse (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    pmfRmse p X c ^ 2 = pmfMse p X c :=
  Real.sq_sqrt (pmfMse_nonneg p X c)

/-- Pushforward expectation identity for `PMF.map`. -/
theorem pmfExpect_map {Ω' : Type*} [Fintype Ω'] (p : PMF Ω) (f : Ω → Ω') (g : Ω' → ℝ) :
    pmfExpect (p.map f) g = pmfExpect p (fun ω ↦ g (f ω)) :=
  sum_map_mul p f g

/-- **Chebyshev / Markov inequality for general (possibly biased) finite-PMF estimators**
(`main.tex:544-546, 612`): for `γ > 0`,
`P(|X - c| ≥ γ) ≤ ⟨(X - c)^2⟩ / γ^2`. -/
theorem pmfProb_abs_sub_ge_le_mse_div_sq (p : PMF Ω) (X : Ω → ℝ) (c : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    pmfProb p (fun ω ↦ γ ≤ |X ω - c|) ≤ pmfMse p X c / γ ^ 2 := by
  classical
  have hprob : pmfProb p (fun ω ↦ γ ≤ |X ω - c|) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ γ ≤ |X ω - c|), (p ω).toReal := by
    unfold pmfProb
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : γ ≤ |X ω - c|
      · simp [Set.indicator_of_mem, hω]
      · simp [Set.indicator_of_notMem, hω]
    · intro ω _
      by_cases hω : γ ≤ |X ω - c|
      · simpa [Set.indicator_of_mem, hω] using p.apply_ne_top ω
      · simp [Set.indicator_of_notMem, hω]
  rw [hprob, le_div_iff₀ (pow_pos hγ 2)]
  calc (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ γ ≤ |X ω - c|), (p ω).toReal) * γ ^ 2
      = ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ γ ≤ |X ω - c|), (p ω).toReal * γ ^ 2 :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ γ ≤ |X ω - c|), (p ω).toReal * (X ω - c) ^ 2 := by
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hle : γ ≤ |X ω - c| := (Finset.mem_filter.mp hω).2
        have hsq : γ ^ 2 ≤ (X ω - c) ^ 2 := by
          rw [← sq_abs (X ω - c)]
          exact pow_le_pow_left₀ hγ.le hle 2
        exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    _ ≤ ∑ ω : Ω, (p ω).toReal * (X ω - c) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- **Minkowski / Cauchy–Schwarz MSE inequality** (Eq. `\label{Errore}`, `main.tex:623-636`):
`⟨(Y - c)^2⟩ ≤ (√⟨(Y - X)^2⟩ + √⟨(X - c)^2⟩)^2`. -/
theorem pmfMse_le_sq_add_rmse (p : PMF Ω) (X Y : Ω → ℝ) (c : ℝ) :
    pmfMse p Y c ≤ (pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c) ^ 2 := by
  have hexp :
      pmfMse p Y c =
        pmfMse p (fun ω ↦ Y ω - X ω) 0 + pmfMse p X c +
          2 * pmfExpect p (fun ω ↦ (Y ω - X ω) * (X ω - c)) := by
    simp only [pmfMse_eq_expect, pmfExpect_eq_sum, sub_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  have hcs :
      pmfExpect p (fun ω ↦ (Y ω - X ω) * (X ω - c)) ≤
        pmfRmse p (fun ω ↦ Y ω - X ω) 0 * pmfRmse p X c := by
    let f : Ω → ℝ := fun ω ↦ Real.sqrt (p ω).toReal * (Y ω - X ω)
    let g : Ω → ℝ := fun ω ↦ Real.sqrt (p ω).toReal * (X ω - c)
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) f g
    have hfg : ∑ ω : Ω, f ω * g ω = pmfExpect p (fun ω ↦ (Y ω - X ω) * (X ω - c)) := by
      rw [pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [f, g]
      have hmul : Real.sqrt (p ω).toReal * (Y ω - X ω) * (Real.sqrt (p ω).toReal * (X ω - c)) =
          (Real.sqrt (p ω).toReal * Real.sqrt (p ω).toReal) * ((Y ω - X ω) * (X ω - c)) := by ring
      rw [hmul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hf2 : ∑ ω : Ω, f ω ^ 2 = pmfMse p (fun ω ↦ Y ω - X ω) 0 := by
      rw [pmfMse_eq_expect, pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [f]
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sub_zero]
    have hg2 : ∑ ω : Ω, g ω ^ 2 = pmfMse p X c := by
      rw [pmfMse_eq_expect, pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hfg, hf2, hg2] at hsq
    have hrhs_sq :
        (pmfRmse p (fun ω ↦ Y ω - X ω) 0 * pmfRmse p X c) ^ 2 =
          pmfMse p (fun ω ↦ Y ω - X ω) 0 * pmfMse p X c := by
      rw [mul_pow, sq_pmfRmse, sq_pmfRmse]
    have hrhs_nn : 0 ≤ pmfRmse p (fun ω ↦ Y ω - X ω) 0 * pmfRmse p X c :=
      mul_nonneg (pmfRmse_nonneg _ _ _) (pmfRmse_nonneg _ _ _)
    nlinarith [sq_nonneg (pmfExpect p (fun ω ↦ (Y ω - X ω) * (X ω - c)) -
      pmfRmse p (fun ω ↦ Y ω - X ω) 0 * pmfRmse p X c)]
  have hsq_expand :
      (pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c) ^ 2 =
        pmfMse p (fun ω ↦ Y ω - X ω) 0 + pmfMse p X c +
          2 * (pmfRmse p (fun ω ↦ Y ω - X ω) 0 * pmfRmse p X c) := by
    have h1 := sq_pmfRmse p (fun ω ↦ Y ω - X ω) 0
    have h2 := sq_pmfRmse p X c
    nlinarith
  linarith

/-- **RMSE triangle inequality** (Eq. `\label{Errore}`, `main.tex:635`):
`√⟨(Y - c)^2⟩ ≤ √⟨(Y - X)^2⟩ + √⟨(X - c)^2⟩`. -/
theorem pmfRmse_le_add (p : PMF Ω) (X Y : Ω → ℝ) (c : ℝ) :
    pmfRmse p Y c ≤ pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c := by
  rw [pmfRmse_eq_sqrt]
  have hnn : 0 ≤ pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c :=
    add_nonneg (pmfRmse_nonneg _ _ _) (pmfRmse_nonneg _ _ _)
  calc Real.sqrt (pmfMse p Y c)
      ≤ Real.sqrt ((pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c) ^ 2) :=
        Real.sqrt_le_sqrt (pmfMse_le_sq_add_rmse p X Y c)
    _ = pmfRmse p (fun ω ↦ Y ω - X ω) 0 + pmfRmse p X c := Real.sqrt_sq hnn

/-- Pointwise bound on support implies RMSE bound. -/
theorem pmfRmse_zero_le_of_abs_le {p : PMF Ω} {X : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ω ∈ p.support, |X ω| ≤ B) :
    pmfRmse p X 0 ≤ B := by
  have hmse : pmfMse p X 0 ≤ B ^ 2 := by
    rw [pmfMse_eq_expect]
    calc pmfExpect p (fun ω ↦ (X ω - 0) ^ 2)
        ≤ pmfExpect p (fun _ ↦ B ^ 2) := by
          refine pmfExpect_mono_on_support fun ω hω ↦ ?_
          rw [sub_zero, ← sq_abs (X ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h ω hω) 2
      _ = B ^ 2 := pmfExpect_const p (B ^ 2)
  rw [pmfRmse_eq_sqrt]
  calc Real.sqrt (pmfMse p X 0)
      ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hmse
    _ = B := Real.sqrt_sq hB

end FinitePMFMoments

section IidSums

private lemma pi_eq_iid {α : Type*} [Finite α] (p : PMF α) (N : ℕ) :
    iid p N = pi (fun _ : Fin N ↦ p) := by
  rw [← piFin_const]
  ext ω
  rw [piFin_apply, pi_apply]

variable {α : Type*} [Fintype α]

/-- Expectation of a sum of `N` i.i.d. random variables. -/
theorem pmfExpect_iid_sum (p : PMF α) (N : ℕ) (g : α → ℝ) :
    pmfExpect (iid p N) (fun ω ↦ ∑ ℓ : Fin N, g (ω ℓ)) = (N : ℝ) * pmfExpect p g := by
  rw [pmfExpect_eq_sum, pi_eq_iid, sum_pi_mul_sum]
  simp only [pmfExpect_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Independence factorization for distinct coordinates under `iid p N`. -/
theorem pmfExpect_iid_mul_of_ne (p : PMF α) (N : ℕ) {ℓ₁ ℓ₂ : Fin N} (hne : ℓ₁ ≠ ℓ₂)
    (g h : α → ℝ) :
    pmfExpect (iid p N) (fun ω ↦ g (ω ℓ₁) * h (ω ℓ₂)) = pmfExpect p g * pmfExpect p h := by
  rw [pmfExpect_eq_sum, pi_eq_iid]
  have hcoord :
      (pi (fun _ : Fin N ↦ p)).map (fun ω ↦ (ω ℓ₁, ω ℓ₂)) =
        p.bind (fun a ↦ p.map (fun b ↦ (a, b))) := by
    have h1 := pi_bind_update (p := fun _ : Fin N ↦ p) ℓ₁
    rw [← h1]
    have hmb :
        (p.bind fun value ↦ pi (Function.update (fun _ : Fin N ↦ p) ℓ₁ (PMF.pure value))).map
            (fun ω ↦ (ω ℓ₁, ω ℓ₂)) =
          p.bind fun a ↦
            (pi (Function.update (fun _ : Fin N ↦ p) ℓ₁ (PMF.pure a))).map
              (fun ω ↦ (ω ℓ₁, ω ℓ₂)) := by
      simp only [PMF.map, PMF.bind_bind]
    rw [hmb]
    refine congrArg (p.bind ·) (funext fun a ↦ ?_)
    let q := pi (Function.update (fun _ : Fin N ↦ p) ℓ₁ (PMF.pure a))
    have hupd : q.map (fun ω ↦ (ω ℓ₁, ω ℓ₂)) = (q.map (fun ω ↦ ω ℓ₂)).map (fun b ↦ (a, b)) := by
      have hsupp : ∀ ω ∈ q.support, ω ℓ₁ = a := by
        intro ω hω
        have hmem := (mem_support_pi_iff _ ω).mp hω ℓ₁
        simpa [Function.update_self] using hmem
      rw [PMF.map_comp]
      ext z
      simp only [PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω : q ω = 0
      · simp [hω]
      · have hω1 : ω ℓ₁ = a := hsupp ω ((PMF.mem_support_iff q ω).mpr hω)
        simp only [Function.comp_apply]
        rw [hω1]
    rw [hupd, pi_map_eval, Function.update_of_ne hne.symm]
  have hmap := sum_map_mul (pi (fun _ : Fin N ↦ p)) (fun ω ↦ (ω ℓ₁, ω ℓ₂))
    (fun q : α × α ↦ g q.1 * h q.2)
  rw [← hmap, hcoord, sum_bind_mul]
  simp only [pmfExpect_eq_sum]
  calc ∑ a : α, (p a).toReal * ∑ q : α × α, (p.map (fun b ↦ (a, b)) q).toReal * (g q.1 * h q.2)
      = ∑ a : α, (p a).toReal * ∑ b : α, (p b).toReal * (g a * h b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        exact sum_map_mul p (fun b ↦ (a, b)) (fun q : α × α ↦ g q.1 * h q.2)
    _ = ∑ a : α, (p a).toReal * g a * ∑ b : α, (p b).toReal * h b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (∑ a : α, (p a).toReal * g a) * ∑ b : α, (p b).toReal * h b :=
        (Finset.sum_mul _ _ _).symm

/-- Exact variance of a sum of `N` i.i.d. random variables:
`⟨(∑_ℓ g(ω_ℓ) - N μ)^2⟩ = N ⟨(g - μ)^2⟩`. -/
theorem pmfMse_iid_sum_mean (p : PMF α) (N : ℕ) (g : α → ℝ) :
    pmfMse (iid p N) (fun ω ↦ ∑ ℓ : Fin N, g (ω ℓ)) ((N : ℝ) * pmfExpect p g) =
      (N : ℝ) * pmfMse p g (pmfExpect p g) := by
  let μ : ℝ := pmfExpect p g
  let d : α → ℝ := fun a ↦ g a - μ
  have hd_mean : pmfExpect p d = 0 := by
    change pmfExpect p (fun a ↦ g a - μ) = 0
    rw [pmfExpect_sub, pmfExpect_const, sub_self]
  have hshift (ω : Fin N → α) :
      ((∑ ℓ : Fin N, g (ω ℓ)) - (N : ℝ) * μ) ^ 2 =
        ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, d (ω ℓ₁) * d (ω ℓ₂) := by
    have h1 : (∑ ℓ : Fin N, g (ω ℓ)) - (N : ℝ) * μ = ∑ ℓ : Fin N, d (ω ℓ) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h1, sq, Finset.sum_mul_sum]
  rw [pmfMse_eq_expect]
  have hfn : (fun ω : Fin N → α ↦ ((∑ ℓ : Fin N, g (ω ℓ)) - (N : ℝ) * pmfExpect p g) ^ 2) =
      fun ω ↦ ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, d (ω ℓ₁) * d (ω ℓ₂) := funext hshift
  rw [hfn]
  have hswap :
      pmfExpect (iid p N) (fun ω ↦ ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, d (ω ℓ₁) * d (ω ℓ₂)) =
        ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, pmfExpect (iid p N) (fun ω ↦ d (ω ℓ₁) * d (ω ℓ₂)) := by
    simp only [pmfExpect_eq_sum]
    conv_lhs =>
      arg 2; ext ω
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    conv_lhs =>
      arg 2; ext ω
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hterm (ℓ₁ ℓ₂ : Fin N) :
      pmfExpect (iid p N) (fun ω ↦ d (ω ℓ₁) * d (ω ℓ₂)) =
        if ℓ₁ = ℓ₂ then pmfMse p g μ else 0 := by
    by_cases heq : ℓ₁ = ℓ₂
    · subst heq
      simp only [↓reduceIte, ← sq]
      rw [pmfExpect_eq_sum, pi_eq_iid,
        sum_pi_mul_eval (fun _ : Fin N ↦ p) ℓ₁ (fun a ↦ d a ^ 2)]
      rfl
    · simp only [heq, ↓reduceIte]
      rw [pmfExpect_iid_mul_of_ne p N heq d d, hd_mean, mul_zero]
  have hsum_eq :
      ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, pmfExpect (iid p N) (fun ω ↦ d (ω ℓ₁) * d (ω ℓ₂)) =
        ∑ ℓ₁ : Fin N, ∑ ℓ₂ : Fin N, if ℓ₁ = ℓ₂ then pmfMse p g μ else 0 :=
    Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ hterm ℓ₁ ℓ₂
  rw [hsum_eq]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end IidSums

section IdealMonteCarlo

/-- Uniform i.i.d. distribution over length-`N` eigenvalue-index strings `𝓢_N`
(Eq. `\label{String1}`, `main.tex:518`). -/
noncomputable def idealStringPMF (ι : Type*) [Fintype ι] [Nonempty ι] (N : ℕ) :
    PMF (Fin N → ι) :=
  iid (uniformOfFintype ι) N

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Ideal Monte Carlo estimator `F_est := (n / N) ∑_{ℓ=1}^N f(λ_{j_ℓ})` for a general spectral
observable `f`. -/
noncomputable def idealSpectralEst {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (N : ℕ) (s : Fin N → ι) : ℝ :=
  ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (hA.eigenvalues (s ℓ))

/-- Ideal log-determinant Monte Carlo estimator `α_est := (n / N) ∑_{ℓ=1}^N log λ_{j_ℓ}`
(Eq. `\label{EST1}`, `main.tex:175, 522`). -/
noncomputable def idealLogDetEst {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (N : ℕ) (s : Fin N → ι) : ℝ :=
  idealSpectralEst hA Real.log N s

/-- Expansion of `idealSpectralEst`. -/
theorem idealSpectralEst_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (N : ℕ) (s : Fin N → ι) :
    idealSpectralEst hA f N s =
      ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (hA.eigenvalues (s ℓ)) := by
  rfl

/-- Specialization `idealLogDetEst hA N s = idealSpectralEst hA Real.log N s`. -/
theorem idealLogDetEst_eq_idealSpectralEst {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (N : ℕ) (s : Fin N → ι) :
    idealLogDetEst hA N s = idealSpectralEst hA Real.log N s := by
  rfl

/-- Counting-multiplicity identity for `idealSpectralEst`:
`(n / N) ∑_ℓ f(λ_{j_ℓ}) = (n / N) ∑_j N_j f(λ_j)` (Eq. `\label{EST1}`, `main.tex:522-525`). -/
theorem idealSpectralEst_eq_sum_count {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (N : ℕ) (s : Fin N → ι) :
    idealSpectralEst hA f N s =
      ((Fintype.card ι : ℝ) / (N : ℝ)) *
        ∑ j : ι, ((Finset.univ.filter fun ℓ : Fin N ↦ s ℓ = j).card : ℝ) *
          f (hA.eigenvalues j) := by
  rw [idealSpectralEst_eq]
  congr 1
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset ι)) (g := s) (fun _ _ ↦ Finset.mem_univ _)
    (fun ℓ ↦ f (hA.eigenvalues (s ℓ)))
  rw [← hpart]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ s ℓ = j), f (hA.eigenvalues (s ℓ))
      = ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ s ℓ = j), f (hA.eigenvalues j) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
    _ = ((Finset.univ.filter fun ℓ : Fin N ↦ s ℓ = j).card : ℝ) * f (hA.eigenvalues j) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Counting-multiplicity identity for `idealLogDetEst` (Eq. `\label{EST1}`, `main.tex:522-525`). -/
theorem idealLogDetEst_eq_sum_count {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (N : ℕ) (s : Fin N → ι) :
    idealLogDetEst hA N s =
      ((Fintype.card ι : ℝ) / (N : ℝ)) *
        ∑ j : ι, ((Finset.univ.filter fun ℓ : Fin N ↦ s ℓ = j).card : ℝ) *
          Real.log (hA.eigenvalues j) :=
  idealSpectralEst_eq_sum_count hA Real.log N s

private lemma pmfExpect_uniform_eigenvalues [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    pmfExpect (uniformOfFintype ι) (fun j ↦ f (hA.eigenvalues j)) = spectralMean hA f := by
  rw [pmfExpect_eq_sum, spectralMean_eq_spectralSum_div, spectralSum_eq_sum, div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma pmfMse_uniform_eigenvalues [Nonempty ι] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    pmfMse (uniformOfFintype ι) (fun j ↦ f (hA.eigenvalues j)) (spectralMean hA f) =
      spectralVariance hA f := by
  rw [pmfMse_eq_expect, pmfExpect_eq_sum, spectralVariance_eq_sum_div, div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Unbiasedness of `idealSpectralEst`: `⟨F_est⟩ = F` (`main.tex:528-530`). -/
theorem pmfExpect_idealSpectralEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfExpect (idealStringPMF ι N) (idealSpectralEst hA f N) = spectralSum hA f := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have heq : idealSpectralEst hA f N =
      fun s ↦ ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (hA.eigenvalues (s ℓ)) :=
    funext (idealSpectralEst_eq hA f N)
  unfold idealStringPMF
  rw [heq, pmfExpect_const_mul,
    pmfExpect_iid_sum (uniformOfFintype ι) N (fun j ↦ f (hA.eigenvalues j)),
    pmfExpect_uniform_eigenvalues, spectralSum_eq_card_mul_spectralMean]
  field_simp [hN_ne]

/-- Unbiasedness of `idealLogDetEst`: `⟨α_est⟩ = α` (Eq. `\label{asympt1}`, `main.tex:528-530`). -/
theorem pmfExpect_idealLogDetEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {N : ℕ} (hN : N ≠ 0) :
    pmfExpect (idealStringPMF ι N) (idealLogDetEst hA N) = logDet hA := by
  rw [logDet_eq_spectralSum]
  exact pmfExpect_idealSpectralEst hA Real.log hN

/-- Exact Monte Carlo MSE for `idealSpectralEst`: `⟨(F_est - F)^2⟩ = n^2 Δ_f^2 / N`
(Eq. `\label{asympt}`, `main.tex:533-535`). -/
theorem pmfMse_idealSpectralEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfMse (idealStringPMF ι N) (idealSpectralEst hA f N) (spectralSum hA f) =
      (Fintype.card ι : ℝ) ^ 2 * spectralVariance hA f / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let c : ℝ := (Fintype.card ι : ℝ) / (N : ℝ)
  have hscale (s : Fin N → ι) :
      (idealSpectralEst hA f N s - spectralSum hA f) ^ 2 =
        c ^ 2 * ((∑ ℓ : Fin N, f (hA.eigenvalues (s ℓ))) -
          (N : ℝ) * pmfExpect (uniformOfFintype ι) (fun j ↦ f (hA.eigenvalues j))) ^ 2 := by
    rw [idealSpectralEst_eq, pmfExpect_uniform_eigenvalues, spectralSum_eq_card_mul_spectralMean]
    dsimp only [c]
    field_simp [hN_ne]
  rw [pmfMse_eq_expect]
  simp only [hscale]
  rw [pmfExpect_const_mul]
  change c ^ 2 * pmfMse (iid (uniformOfFintype ι) N)
    (fun ω ↦ ∑ ℓ : Fin N, f (hA.eigenvalues (ω ℓ)))
    ((N : ℝ) * pmfExpect (uniformOfFintype ι) (fun j ↦ f (hA.eigenvalues j))) = _
  rw [pmfMse_iid_sum_mean (uniformOfFintype ι) N (fun j ↦ f (hA.eigenvalues j)),
    pmfExpect_uniform_eigenvalues, pmfMse_uniform_eigenvalues]
  dsimp only [c]
  field_simp [hN_ne]

/-- Exact Monte Carlo RMSE `ΔF_mc = n Δ_f / √N`. -/
theorem pmfRmse_idealSpectralEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfRmse (idealStringPMF ι N) (idealSpectralEst hA f N) (spectralSum hA f) =
      (Fintype.card ι : ℝ) * spectralStdDev hA f / Real.sqrt (N : ℝ) := by
  rw [pmfRmse_eq_sqrt, pmfMse_idealSpectralEst hA f hN,
    Real.sqrt_div (mul_nonneg (sq_nonneg _) (spectralVariance_nonneg hA f)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), spectralStdDev_eq_sqrt]

/-- Exact Monte Carlo RMSE `Δα_mc = n Δ / √N` (Eq. `\label{asympt}`, `main.tex:177, 533-535`). -/
theorem pmfRmse_idealLogDetEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {N : ℕ} (hN : N ≠ 0) :
    pmfRmse (idealStringPMF ι N) (idealLogDetEst hA N) (logDet hA) =
      (Fintype.card ι : ℝ) * logSpecStdDev hA / Real.sqrt (N : ℝ) := by
  rw [logDet_eq_spectralSum, logSpecStdDev_eq_spectralStdDev]
  exact pmfRmse_idealSpectralEst hA Real.log hN

/-- Chebyshev concentration inequality for the ideal log-determinant estimator:
`P(|α_est - α| ≥ γ) ≤ n^2 Δ^2 / (N γ^2)` (Eq. `\label{errorrest10}`, `main.tex:544-546`). -/
theorem chebyshev_idealLogDetEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {N : ℕ} (hN : N ≠ 0) {γ : ℝ} (hγ : 0 < γ) :
    pmfProb (idealStringPMF ι N) (fun s ↦ γ ≤ |idealLogDetEst hA N s - logDet hA|) ≤
      (Fintype.card ι : ℝ) ^ 2 * logSpecVar hA / ((N : ℝ) * γ ^ 2) := by
  have h := pmfProb_abs_sub_ge_le_mse_div_sq (idealStringPMF ι N) (idealLogDetEst hA N)
    (logDet hA) hγ
  have hmse : pmfMse (idealStringPMF ι N) (idealLogDetEst hA N) (logDet hA) =
      (Fintype.card ι : ℝ) ^ 2 * logSpecVar hA / (N : ℝ) := by
    rw [logDet_eq_spectralSum, logSpecVar_eq_spectralVariance]
    exact pmfMse_idealSpectralEst hA Real.log hN
  rw [hmse, div_div] at h
  exact h

/-- Ideal Monte Carlo relative error `Δα_mc / |α| = Δ / (|μ| √N)`
(Eq. `\label{ll}`, `main.tex:549-551`). -/
theorem relError_idealLogDetEst [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {N : ℕ} (hN : N ≠ 0) :
    pmfRmse (idealStringPMF ι N) (idealLogDetEst hA N) (logDet hA) / |logDet hA| =
      logSpecStdDev hA / (|logSpecMean hA| * Real.sqrt (N : ℝ)) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pmfRmse_idealLogDetEst hA hN, abs_logDet_eq_card_mul_abs_logSpecMean]
  by_cases hμ : |logSpecMean hA| = 0
  · simp [hμ]
  · field_simp [hcard, hμ]

end IdealMonteCarlo

section NoisySampling

variable {ι κ 𝕜 : Type*}

/-- Single-sample coupled noisy distribution `P(j, k) = P(k | j) / n` on `ι × κ`
(`main.tex:577`). -/
noncomputable def noisySamplePMF [Fintype ι] [Nonempty ι] (K : ι → PMF κ) : PMF (ι × κ) :=
  (uniformOfFintype ι).bind fun j ↦ (K j).map fun k ↦ (j, k)

/-- Exact mass formula `(noisySamplePMF K (j, k)).toReal = (1 / n) * (K j k).toReal`
(`main.tex:577`). -/
theorem toReal_noisySamplePMF_apply [Fintype ι] [Nonempty ι] (K : ι → PMF κ) (j : ι) (k : κ) :
    (noisySamplePMF K (j, k)).toReal = (Fintype.card ι : ℝ)⁻¹ * (K j k).toReal := by
  classical
  unfold noisySamplePMF
  rw [PMF.bind_apply, tsum_eq_single j]
  · rw [uniformOfFintype_apply, PMF.map_apply, tsum_eq_single k]
    · simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro k' hk'
      simp [hk'.symm]
  · intro j' hj'
    rw [PMF.map_apply]
    simp [hj'.symm]

/-- First-coordinate marginal of `noisySamplePMF K` is uniform on `ι` (`main.tex:581-584`). -/
theorem map_fst_noisySamplePMF [Fintype ι] [Nonempty ι] (K : ι → PMF κ) :
    (noisySamplePMF K).map Prod.fst = uniformOfFintype ι := by
  unfold noisySamplePMF
  have hmb :
      ((uniformOfFintype ι).bind fun j ↦ (K j).map fun k ↦ (j, k)).map Prod.fst =
        (uniformOfFintype ι).bind fun j ↦ ((K j).map fun k ↦ (j, k)).map Prod.fst := by
    simp only [PMF.map, PMF.bind_bind]
  rw [hmb]
  have hconst (j : ι) : ((K j).map fun k ↦ (j, k)).map Prod.fst = PMF.pure j := by
    rw [PMF.map_comp]
    exact PMF.map_const (K j) j
  simp only [hconst, PMF.bind_pure]

/-- `N`-sample coupled noisy string distribution `𝓢̃_N` (`main.tex:575-584`). -/
noncomputable def noisyStringPMF [Fintype ι] [Nonempty ι] (K : ι → PMF κ) (N : ℕ) :
    PMF (Fin N → ι × κ) :=
  iid (noisySamplePMF K) N

/-- Support characterization for `noisyStringPMF K N`: every coordinate `(j_ℓ, k_ℓ)` satisfies
`k_ℓ ∈ (K j_ℓ).support`. -/
theorem mem_support_noisyStringPMF_snd [Fintype ι] [Nonempty ι] [Finite κ] {K : ι → PMF κ} {N : ℕ}
    {ω : Fin N → ι × κ} (hω : ω ∈ (noisyStringPMF K N).support) (ℓ : Fin N) :
    (ω ℓ).2 ∈ (K (ω ℓ).1).support := by
  unfold noisyStringPMF at hω
  rw [pi_eq_iid, mem_support_pi_iff] at hω
  have hℓ := hω ℓ
  rw [PMF.mem_support_iff] at hℓ ⊢
  intro hk
  apply hℓ
  have hreal := toReal_noisySamplePMF_apply K (ω ℓ).1 (ω ℓ).2
  rw [hk, ENNReal.toReal_zero, mul_zero] at hreal
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right
    ((noisySamplePMF K).apply_ne_top (ω ℓ))

/-- Marginal projection of `noisyStringPMF K N` onto index strings equals `idealStringPMF ι N`
(`main.tex:581-584`). -/
theorem map_fst_noisyStringPMF [Fintype ι] [Nonempty ι] [Finite κ] (K : ι → PMF κ) (N : ℕ) :
    (noisyStringPMF K N).map (fun ω ℓ ↦ (ω ℓ).1) = idealStringPMF ι N := by
  unfold noisyStringPMF idealStringPMF
  rw [pi_eq_iid, pi_eq_iid, ← pi_map]
  simp only [map_fst_noisySamplePMF]

/-- Noisy spectral-sum estimator `F̃_est := (n / N) ∑_{ℓ=1}^N f(λ_{j_ℓ}^{(k_ℓ)})`. -/
noncomputable def noisySpectralEst [Fintype ι] (f : ℝ → ℝ) (est : ι → κ → ℝ) (N : ℕ)
    (ω : Fin N → ι × κ) : ℝ :=
  ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (est (ω ℓ).1 (ω ℓ).2)

/-- Noisy log-determinant estimator `α̃_est := (n / N) ∑_{ℓ=1}^N log λ_{j_ℓ}^{(k_ℓ)}`
(Eq. `\label{NEW}`, `main.tex:590`). -/
noncomputable def noisyLogDetEst [Fintype ι] (est : ι → κ → ℝ) (N : ℕ)
    (ω : Fin N → ι × κ) : ℝ :=
  noisySpectralEst Real.log est N ω

/-- Expansion of `noisySpectralEst`. -/
theorem noisySpectralEst_eq [Fintype ι] (f : ℝ → ℝ) (est : ι → κ → ℝ) (N : ℕ)
    (ω : Fin N → ι × κ) :
    noisySpectralEst f est N ω =
      ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (est (ω ℓ).1 (ω ℓ).2) := by
  rfl

/-- Specialization `noisyLogDetEst est N ω = noisySpectralEst Real.log est N ω`. -/
theorem noisyLogDetEst_eq_noisySpectralEst [Fintype ι] (est : ι → κ → ℝ) (N : ℕ)
    (ω : Fin N → ι × κ) :
    noisyLogDetEst est N ω = noisySpectralEst Real.log est N ω := by
  rfl

/-- Counting-multiplicity identity for `noisySpectralEst`:
`(n / N) ∑_ℓ f(λ_{j_ℓ}^{(k_ℓ)}) = (n / N) ∑_j ∑_k N_{j,k} f(λ_j^{(k)})`
(Eq. `\label{NEW}`, `main.tex:590-594`). -/
theorem noisySpectralEst_eq_sum_count [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : ℝ → ℝ) (est : ι → κ → ℝ) (N : ℕ) (ω : Fin N → ι × κ) :
    noisySpectralEst f est N ω =
      ((Fintype.card ι : ℝ) / (N : ℝ)) *
        ∑ j : ι, ∑ k : κ,
          ((Finset.univ.filter fun ℓ : Fin N ↦ ω ℓ = (j, k)).card : ℝ) * f (est j k) := by
  rw [noisySpectralEst_eq]
  congr 1
  trans ∑ p : ι × κ, ((Finset.univ.filter fun ℓ : Fin N ↦ ω ℓ = p).card : ℝ) * f (est p.1 p.2)
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (ι × κ))) (g := ω) (fun _ _ ↦ Finset.mem_univ _)
      (fun ℓ ↦ f (est (ω ℓ).1 (ω ℓ).2))
    rw [← hpart]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ω ℓ = p), f (est (ω ℓ).1 (ω ℓ).2)
        = ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ ω ℓ = p), f (est p.1 p.2) :=
          Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
      _ = ((Finset.univ.filter fun ℓ : Fin N ↦ ω ℓ = p).card : ℝ) * f (est p.1 p.2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · exact Fintype.sum_prod_type _

/-- Counting-multiplicity identity for `noisyLogDetEst` (Eq. `\label{NEW}`, `main.tex:590-594`). -/
theorem noisyLogDetEst_eq_sum_count [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (est : ι → κ → ℝ) (N : ℕ) (ω : Fin N → ι × κ) :
    noisyLogDetEst est N ω =
      ((Fintype.card ι : ℝ) / (N : ℝ)) *
        ∑ j : ι, ∑ k : κ,
          ((Finset.univ.filter fun ℓ : Fin N ↦ ω ℓ = (j, k)).card : ℝ) * Real.log (est j k) :=
  noisySpectralEst_eq_sum_count Real.log est N ω

/-- Exact expectation (asymptotic limit) of `noisySpectralEst`:
`⟨F̃_est⟩ = ∑_j ∑_k P(k | j) f(λ_j^{(k)})` (Eq. `\label{asympt1new}`, `main.tex:598-602`). -/
theorem pmfExpect_noisySpectralEst [Fintype ι] [Nonempty ι] [Fintype κ]
    (K : ι → PMF κ) (f : ℝ → ℝ) (est : ι → κ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfExpect (noisyStringPMF K N) (noisySpectralEst f est N) =
      ∑ j : ι, ∑ k : κ, (K j k).toReal * f (est j k) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : noisySpectralEst f est N =
      fun ω ↦ ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ ℓ : Fin N, f (est (ω ℓ).1 (ω ℓ).2) :=
    funext (noisySpectralEst_eq f est N)
  unfold noisyStringPMF
  rw [heq, pmfExpect_const_mul,
    pmfExpect_iid_sum (noisySamplePMF K) N (fun p ↦ f (est p.1 p.2)),
    pmfExpect_eq_sum, Fintype.sum_prod_type]
  simp only [toReal_noisySamplePMF_apply]
  have hfactor :
      ∑ j : ι, ∑ k : κ, (Fintype.card ι : ℝ)⁻¹ * (K j k).toReal * f (est j k) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, ∑ k : κ, (K j k).toReal * f (est j k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor]
  field_simp [hN_ne, hcard_ne]

/-- Exact expectation (asymptotic bias) of `noisyLogDetEst`:
`⟨α̃_est⟩ = α̃ = ∑_j ∑_k P(k | j) log λ_j^{(k)}` (Eq. `\label{asympt1new}`, `main.tex:598-602`). -/
theorem pmfExpect_noisyLogDetEst [Fintype ι] [Nonempty ι] [Fintype κ]
    (K : ι → PMF κ) (est : ι → κ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfExpect (noisyStringPMF K N) (noisyLogDetEst est N) =
      ∑ j : ι, ∑ k : κ, (K j k).toReal * Real.log (est j k) :=
  pmfExpect_noisySpectralEst K Real.log est hN

/-- Coupled MSE decomposition for any spectral observable `f`:
`ΔF_err ≤ ΔF_qpe + n Δ_f / √N` (Eqs. `\label{QPEERROR}`–`\label{Errore}`, `main.tex:619-636`). -/
theorem noisySpectralRmse_le_qpe_add_mc [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (K : ι → PMF κ) (f : ℝ → ℝ) (est : ι → κ → ℝ) {N : ℕ} (hN : N ≠ 0) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) ≤
      pmfRmse (noisyStringPMF K N)
          (fun ω ↦ noisySpectralEst f est N ω - idealSpectralEst hA f N (fun ℓ ↦ (ω ℓ).1)) 0 +
        (Fintype.card ι : ℝ) * spectralStdDev hA f / Real.sqrt (N : ℝ) := by
  have htri := pmfRmse_le_add (noisyStringPMF K N)
    (fun ω ↦ idealSpectralEst hA f N (fun ℓ ↦ (ω ℓ).1))
    (noisySpectralEst f est N) (spectralSum hA f)
  have hmc_mse :
      pmfMse (noisyStringPMF K N) (fun ω ↦ idealSpectralEst hA f N (fun ℓ ↦ (ω ℓ).1))
          (spectralSum hA f) =
        pmfMse (idealStringPMF ι N) (idealSpectralEst hA f N) (spectralSum hA f) := by
    rw [pmfMse_eq_expect, pmfMse_eq_expect, ← map_fst_noisyStringPMF K N, pmfExpect_map]
  have hmc_rmse :
      pmfRmse (noisyStringPMF K N) (fun ω ↦ idealSpectralEst hA f N (fun ℓ ↦ (ω ℓ).1))
          (spectralSum hA f) =
        (Fintype.card ι : ℝ) * spectralStdDev hA f / Real.sqrt (N : ℝ) := by
    rw [pmfRmse_eq_sqrt, hmc_mse, ← pmfRmse_eq_sqrt, pmfRmse_idealSpectralEst hA f hN]
  rwa [hmc_rmse] at htri

/-- Pointwise QPE error bound for any `L`-Lipschitz-type perturbation bound on `f`:
if `|f(est j k) - f(λ_j)| ≤ E` on support, then
`ΔF_qpe ≤ n * E` and `ΔF_err ≤ n * (E + Δ_f / √N)`. -/
theorem totalRmse_spectral_le_of_pointwise [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ]
    [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (K : ι → PMF κ) (f : ℝ → ℝ) (est : ι → κ → ℝ) {N : ℕ} (hN : N ≠ 0)
    {E : ℝ} (hE : 0 ≤ E)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |f (est j k) - f (hA.eigenvalues j)| ≤ E) :
    pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f) ≤
      (Fintype.card ι : ℝ) * (E + spectralStdDev hA f / Real.sqrt (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hqpe :
      pmfRmse (noisyStringPMF K N)
          (fun ω ↦ noisySpectralEst f est N ω - idealSpectralEst hA f N (fun ℓ ↦ (ω ℓ).1)) 0 ≤
        (Fintype.card ι : ℝ) * E := by
    refine pmfRmse_zero_le_of_abs_le (mul_nonneg (Nat.cast_nonneg _) hE) fun ω hω ↦ ?_
    rw [noisySpectralEst_eq, idealSpectralEst_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
    calc ((Fintype.card ι : ℝ) / (N : ℝ)) *
          |∑ ℓ : Fin N, (f (est (ω ℓ).1 (ω ℓ).2) - f (hA.eigenvalues (ω ℓ).1))|
        ≤ ((Fintype.card ι : ℝ) / (N : ℝ)) *
            ∑ ℓ : Fin N, |f (est (ω ℓ).1 (ω ℓ).2) - f (hA.eigenvalues (ω ℓ).1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card ι : ℝ) / (N : ℝ)) * ∑ _ℓ : Fin N, E := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
          exact hpert (ω ℓ).1 (ω ℓ).2 (mem_support_noisyStringPMF_snd hω ℓ)
      _ = (Fintype.card ι : ℝ) * E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have htri := noisySpectralRmse_le_qpe_add_mc hA K f est hN
  calc pmfRmse (noisyStringPMF K N) (noisySpectralEst f est N) (spectralSum hA f)
      ≤ (Fintype.card ι : ℝ) * E +
          (Fintype.card ι : ℝ) * spectralStdDev hA f / Real.sqrt (N : ℝ) := by linarith
    _ = (Fintype.card ι : ℝ) * (E + spectralStdDev hA f / Real.sqrt (N : ℝ)) := by ring

end NoisySampling

section LogPerturbationAndErrorBudget

/-- **Logarithm perturbation inequality** (Eq. `\label{DEF122}`, `main.tex:643-657`):
for `0 ≤ δ < λ` and `|x - λ| ≤ δ`:
1. if `λ ≤ x`, then `|log x - log λ| ≤ δ / λ`;
2. in all cases, `|log x - log λ| ≤ δ / (λ - δ)`. -/
theorem abs_log_sub_log_le_of_ge {x lam δ : ℝ} (hlam : 0 < lam)
    (hge : lam ≤ x) (hle : x ≤ lam + δ) :
    |Real.log x - Real.log lam| ≤ δ / lam := by
  have hx : 0 < x := lt_of_lt_of_le hlam hge
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlam hge)), ← Real.log_div hx.ne' hlam.ne']
  calc Real.log (x / lam) ≤ x / lam - 1 := Real.log_le_sub_one_of_pos (div_pos hx hlam)
    _ = (x - lam) / lam := by field_simp [hlam.ne']
    _ ≤ δ / lam := div_le_div_of_nonneg_right (by linarith) hlam.le

/-- General two-sided logarithm perturbation bound `|log x - log λ| ≤ δ / (λ - δ)`
(Eq. `\label{DEF122}`, `main.tex:643-655`). -/
theorem abs_log_sub_log_le {x lam δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_lt : δ < lam)
    (habs : |x - lam| ≤ δ) :
    |Real.log x - Real.log lam| ≤ δ / (lam - δ) := by
  have hsub_pos : 0 < lam - δ := sub_pos.mpr hδ_lt
  have hlam_pos : 0 < lam := by linarith
  rcases le_or_gt lam x with hge | hlt
  · have h1 := abs_log_sub_log_le_of_ge (δ := δ) hlam_pos hge (by linarith [(abs_le.mp habs).2])
    exact le_trans h1 (div_le_div_of_nonneg_left hδ_nn hsub_pos (by linarith))
  · have hx_ge : lam - δ ≤ x := by linarith [(abs_le.mp habs).1]
    have hx_pos : 0 < x := lt_of_lt_of_le hsub_pos hx_ge
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx_pos hlt.le)), neg_sub,
      ← Real.log_div hlam_pos.ne' hx_pos.ne']
    calc Real.log (lam / x)
        ≤ Real.log (lam / (lam - δ)) :=
          Real.log_le_log (div_pos hlam_pos hx_pos)
            (div_le_div_of_nonneg_left hlam_pos.le hsub_pos hx_ge)
      _ ≤ lam / (lam - δ) - 1 := Real.log_le_sub_one_of_pos (div_pos hlam_pos hsub_pos)
      _ = δ / (lam - δ) := by field_simp [hsub_pos.ne']; ring

/-- Rescaled-spectrum logarithm perturbation bound
`|log x - log λ| ≤ 2κ δ / (1 - 2κ δ)` (Eq. `\label{DEF122}`, `main.tex:655-657`). -/
theorem abs_log_sub_log_le_rescaled {x lam κ δ : ℝ} (hκ : 1 ≤ κ) (hδ_nn : 0 ≤ δ)
    (hδ_lt : 2 * κ * δ < 1) (hlam : 1 / (2 * κ) ≤ lam) (habs : |x - lam| ≤ δ) :
    |Real.log x - Real.log lam| ≤ 2 * κ * δ / (1 - 2 * κ * δ) := by
  have hκ_pos : 0 < κ := by linarith
  have hδ_lt_min : δ < 1 / (2 * κ) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h1 := abs_log_sub_log_le hδ_nn (lt_of_lt_of_le hδ_lt_min hlam) habs
  have h2 : δ / (lam - δ) ≤ δ / (1 / (2 * κ) - δ) :=
    div_le_div_of_nonneg_left hδ_nn (sub_pos.mpr hδ_lt_min) (by linarith)
  have h3 : δ / (1 / (2 * κ) - δ) = 2 * κ * δ / (1 - 2 * κ * δ) := by
    have hden1 : 1 / (2 * κ) - δ ≠ 0 := (sub_pos.mpr hδ_lt_min).ne'
    have hden2 : 1 - 2 * κ * δ ≠ 0 := (sub_pos.mpr hδ_lt).ne'
    field_simp [hden1, hden2, hκ_pos.ne']
  linarith

variable {ι κ_out 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜]

/-- Pointwise QPE estimator deviation bound (Eq. `\label{NEW1}`, `main.tex:669-671`):
`|α̃_est - α_est| ≤ 2 n κ δ / (1 - 2 κ δ)`. -/
theorem abs_noisyLogDetEst_sub_idealLogDetEst_le [Finite κ_out] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian}
    {κ δ : ℝ} (hspec : HasRescaledSpectrum hA κ) (hδ_nn : 0 ≤ δ) (hδ_lt : 2 * κ * δ < 1)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ)
    {ω : Fin N → ι × κ_out} (hω : ω ∈ (noisyStringPMF K N).support) :
    |noisyLogDetEst est N ω - idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1)| ≤
      (Fintype.card ι : ℝ) * (2 * κ * δ / (1 - 2 * κ * δ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [noisyLogDetEst_eq_noisySpectralEst, idealLogDetEst_eq_idealSpectralEst,
    noisySpectralEst_eq, idealSpectralEst_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
  calc ((Fintype.card ι : ℝ) / (N : ℝ)) *
        |∑ ℓ : Fin N, (Real.log (est (ω ℓ).1 (ω ℓ).2) - Real.log (hA.eigenvalues (ω ℓ).1))|
      ≤ ((Fintype.card ι : ℝ) / (N : ℝ)) *
          ∑ ℓ : Fin N, |Real.log (est (ω ℓ).1 (ω ℓ).2) - Real.log (hA.eigenvalues (ω ℓ).1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((Fintype.card ι : ℝ) / (N : ℝ)) *
          ∑ _ℓ : Fin N, (2 * κ * δ / (1 - 2 * κ * δ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
        exact abs_log_sub_log_le_rescaled hspec.one_le_kappa hδ_nn hδ_lt
          (hspec.eigenvalues_mem_Icc (ω ℓ).1).1
          (hpert (ω ℓ).1 (ω ℓ).2 (mem_support_noisyStringPMF_snd hω ℓ))
    _ = (Fintype.card ι : ℝ) * (2 * κ * δ / (1 - 2 * κ * δ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- QPE RMSE bound `Δα_qpe ≤ 2 n κ δ / (1 - 2 κ δ)` (Eq. `\label{Errore1}`, `main.tex:675-677`). -/
theorem qpeRmse_logDet_le [Fintype κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ δ : ℝ} (hspec : HasRescaledSpectrum hA κ) (hδ_nn : 0 ≤ δ) (hδ_lt : 2 * κ * δ < 1)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ) :
    pmfRmse (noisyStringPMF K N)
        (fun ω ↦ noisyLogDetEst est N ω - idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1)) 0 ≤
      (Fintype.card ι : ℝ) * (2 * κ * δ / (1 - 2 * κ * δ)) := by
  have hκ_pos : 0 < κ := by linarith [hspec.one_le_kappa]
  have hB_nn : 0 ≤ (Fintype.card ι : ℝ) * (2 * κ * δ / (1 - 2 * κ * δ)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (sub_pos.mpr hδ_lt).le)
  exact pmfRmse_zero_le_of_abs_le hB_nn fun ω hω ↦
    abs_noisyLogDetEst_sub_idealLogDetEst_le hspec hδ_nn hδ_lt K est hN hpert hω

/-- Total RMSE bound `Δα_err ≤ n (2κ δ / (1 - 2κ δ) + Δ / √N)`
(Eq. `\label{Errore12}`, `main.tex:682`). -/
theorem totalRmse_logDet_le [Fintype κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ δ : ℝ} (hspec : HasRescaledSpectrum hA κ) (hδ_nn : 0 ≤ δ) (hδ_lt : 2 * κ * δ < 1)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ) :
    pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) ≤
      (Fintype.card ι : ℝ) *
        (2 * κ * δ / (1 - 2 * κ * δ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) := by
  have hκ_pos : 0 < κ := by linarith [hspec.one_le_kappa]
  rw [logDet_eq_spectralSum, logSpecStdDev_eq_spectralStdDev]
  exact totalRmse_spectral_le_of_pointwise hA K Real.log est hN
    (E := 2 * κ * δ / (1 - 2 * κ * δ))
    (div_nonneg (by positivity) (sub_pos.mpr hδ_lt).le) fun j k hk ↦
      abs_log_sub_log_le_rescaled hspec.one_le_kappa hδ_nn hδ_lt
        (hspec.eigenvalues_mem_Icc j).1 (hpert j k hk)

/-- **Relative RMSE bound for noisy log-determinant estimation**
(Eq. `\label{DDF323}`, `main.tex:686-689`):
`Δα_err / |α| ≤ (1 / |μ|) * (2κ δ / (1 - 2κ δ) + Δ / √N)`. -/
theorem relError_logDet_le [Fintype κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ δ : ℝ} (hspec : HasRescaledSpectrum hA κ) (hδ_nn : 0 ≤ δ) (hδ_lt : 2 * κ * δ < 1)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ δ) :
    pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / |logDet hA| ≤
      (2 * κ * δ / (1 - 2 * κ * δ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < |logSpecMean hA| := abs_logSpecMean_pos hspec
  rw [abs_logDet_eq_card_mul_abs_logSpecMean]
  calc pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) /
          ((Fintype.card ι : ℝ) * |logSpecMean hA|)
      ≤ ((Fintype.card ι : ℝ) *
            (2 * κ * δ / (1 - 2 * κ * δ) + logSpecStdDev hA / Real.sqrt (N : ℝ))) /
          ((Fintype.card ι : ℝ) * |logSpecMean hA|) :=
        div_le_div_of_nonneg_right (totalRmse_logDet_le hspec hδ_nn hδ_lt K est hN hpert)
          (mul_nonneg hcard_pos.le hμ_pos.le)
    _ = (2 * κ * δ / (1 - 2 * κ * δ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| :=
        mul_div_mul_left _ _ hcard_pos.ne'

/-- **Target relative-accuracy guarantee** (`main.tex:692-705`):
choosing `N ≥ (2 Δ / (|μ| ε))^2` (with `N ≥ 1`) and `2^m ≥ 2κ (2 / (|μ| ε) + 1)` automatically
ensures `2κ / 2^m < 1` and guarantees `Δα_err / |α| ≤ ε`. -/
theorem relError_logDet_le_eps [Fintype κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ ε : ℝ} (hspec : HasRescaledSpectrum hA κ) (hε : 0 < ε)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N m : ℕ} (hN : N ≠ 0)
    (hN_ge : (2 * logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2 ≤ (N : ℝ))
    (hm_ge : 2 * κ * (2 / (|logSpecMean hA| * ε) + 1) ≤ (2 ^ m : ℝ))
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ (2 ^ m : ℝ)⁻¹) :
    pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / |logDet hA| ≤ ε := by
  have hκ_pos : 0 < κ := by linarith [hspec.one_le_kappa]
  have hμ_pos : 0 < |logSpecMean hA| := abs_logSpecMean_pos hspec
  have hμε_pos : 0 < |logSpecMean hA| * ε := mul_pos hμ_pos hε
  have hM_pos : (0 : ℝ) < 2 ^ m := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hδ_lt : 2 * κ * (2 ^ m : ℝ)⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hM_pos, one_mul]
    have hgt : 2 * κ < 2 * κ * (2 / (|logSpecMean hA| * ε) + 1) := by
      have hpos : 0 < 2 / (|logSpecMean hA| * ε) := by positivity
      nlinarith
    linarith
  have hqpe_half :
      (2 * κ * (2 ^ m : ℝ)⁻¹ / (1 - 2 * κ * (2 ^ m : ℝ)⁻¹)) / |logSpecMean hA| ≤ ε / 2 := by
    have hden_pos : 0 < 1 - 2 * κ * (2 ^ m : ℝ)⁻¹ := sub_pos.mpr hδ_lt
    rw [div_le_iff₀ hμ_pos, div_le_iff₀ hden_pos]
    have h1 : 2 * κ * (2 + |logSpecMean hA| * ε) ≤ (2 ^ m : ℝ) * (|logSpecMean hA| * ε) := by
      have h2 := mul_le_mul_of_nonneg_right hm_ge hμε_pos.le
      have hlhs : 2 * κ * (2 / (|logSpecMean hA| * ε) + 1) * (|logSpecMean hA| * ε) =
          2 * κ * (2 + |logSpecMean hA| * ε) := by
        field_simp [hμε_pos.ne']
      linarith
    have h2 : 2 * κ * (2 ^ m : ℝ)⁻¹ * (2 + |logSpecMean hA| * ε) ≤ |logSpecMean hA| * ε := by
      have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
      have hl : (2 ^ m : ℝ)⁻¹ * (2 * κ * (2 + |logSpecMean hA| * ε)) =
          2 * κ * (2 ^ m : ℝ)⁻¹ * (2 + |logSpecMean hA| * ε) := by ring
      have hr : (2 ^ m : ℝ)⁻¹ * ((2 ^ m : ℝ) * (|logSpecMean hA| * ε)) =
          |logSpecMean hA| * ε := by field_simp [hM_pos.ne']
      linarith
    linarith
  have hmc_half : (logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| ≤ ε / 2 := by
    have hsqrt_ge : 2 * logSpecStdDev hA / (|logSpecMean hA| * ε) ≤ Real.sqrt (N : ℝ) := by
      calc 2 * logSpecStdDev hA / (|logSpecMean hA| * ε)
          = Real.sqrt ((2 * logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (logSpecStdDev_nonneg hA))
              hμε_pos.le)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN_ge
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    rw [div_le_iff₀ hμ_pos, div_le_iff₀ hsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_ge hμε_pos.le
    have hlhs : 2 * logSpecStdDev hA / (|logSpecMean hA| * ε) * (|logSpecMean hA| * ε) =
        2 * logSpecStdDev hA := by field_simp [hμε_pos.ne']
    linarith
  have hrel := relError_logDet_le hspec (by positivity) hδ_lt K est hN hpert
  rw [add_div] at hrel
  linarith

/-- End-to-end Chebyshev relative-error tail probability bound (`main.tex:612, 692-705`):
under the target-`ε` parameter choices, `P(|α̃_est - α| ≥ γ |α|) ≤ ε^2 / γ^2`. -/
theorem chebyshev_relError_logDet_le_eps [Finite κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ ε γ : ℝ} (hspec : HasRescaledSpectrum hA κ) (hε : 0 < ε) (hγ : 0 < γ)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N m : ℕ} (hN : N ≠ 0)
    (hN_ge : (2 * logSpecStdDev hA / (|logSpecMean hA| * ε)) ^ 2 ≤ (N : ℝ))
    (hm_ge : 2 * κ * (2 / (|logSpecMean hA| * ε) + 1) ≤ (2 ^ m : ℝ))
    (hpert : ∀ j : ι, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| ≤ (2 ^ m : ℝ)⁻¹) :
    pmfProb (noisyStringPMF K N)
        (fun ω ↦ γ * |logDet hA| ≤ |noisyLogDetEst est N ω - logDet hA|) ≤
      ε ^ 2 / γ ^ 2 := by
  have := Fintype.ofFinite κ_out
  have hα_pos : 0 < |logDet hA| := by
    rw [abs_logDet_eq_card_mul_abs_logSpecMean]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (abs_logSpecMean_pos hspec)
  have hrel := relError_logDet_le_eps hspec hε K est hN hN_ge hm_ge hpert
  have hrmse_le : pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) ≤
      ε * |logDet hA| := (div_le_iff₀ hα_pos).mp hrel
  have hmse_le : pmfMse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) ≤
      (ε * |logDet hA|) ^ 2 := by
    rw [← sq_pmfRmse]
    exact pow_le_pow_left₀ (pmfRmse_nonneg _ _ _) hrmse_le 2
  have hcheb := pmfProb_abs_sub_ge_le_mse_div_sq (noisyStringPMF K N) (noisyLogDetEst est N)
    (logDet hA) (mul_pos hγ hα_pos)
  calc pmfProb (noisyStringPMF K N)
          (fun ω ↦ γ * |logDet hA| ≤ |noisyLogDetEst est N ω - logDet hA|)
      ≤ pmfMse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / (γ * |logDet hA|) ^ 2 :=
        hcheb
    _ ≤ (ε * |logDet hA|) ^ 2 / (γ * |logDet hA|) ^ 2 :=
        div_le_div_of_nonneg_right hmse_le (sq_nonneg _)
    _ = ε ^ 2 / γ ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_div_mul_right _ _ (pow_ne_zero 2 hα_pos.ne')

end LogPerturbationAndErrorBudget

section TruncationAndLinearizedComparison

variable {ι κ_out 𝕜 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Downward binary-truncation bias direction** (Appendix D, `main.tex:739-744`):
when QPE truncates eigenvalues downward (`0 < λ_j^(k) ≤ λ_j ≤ 1 / 2`), the noisy estimator
satisfies `α̃_est ≤ α_est < 0` pointwise on support. -/
theorem noisyLogDetEst_le_idealLogDetEst_of_le [Finite κ_out] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian}
    {κ : ℝ} (hspec : HasRescaledSpectrum hA κ)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (htrunc : ∀ j : ι, ∀ k ∈ (K j).support, 0 < est j k ∧ est j k ≤ hA.eigenvalues j)
    {ω : Fin N → ι × κ_out} (hω : ω ∈ (noisyStringPMF K N).support) :
    noisyLogDetEst est N ω ≤ idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1) ∧
      idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1) < 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [noisyLogDetEst_eq_noisySpectralEst, idealLogDetEst_eq_idealSpectralEst,
    noisySpectralEst_eq, idealSpectralEst_eq]
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
    have hmem := mem_support_noisyStringPMF_snd hω ℓ
    exact Real.log_le_log (htrunc (ω ℓ).1 (ω ℓ).2 hmem).1 (htrunc (ω ℓ).1 (ω ℓ).2 hmem).2
  · refine mul_neg_of_pos_of_neg (div_pos hcard_pos hN_pos) ?_
    have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN⟩, Finset.mem_univ _⟩
    refine Finset.sum_neg (fun ℓ _ ↦ ?_) hfin_ne
    have hle : hA.eigenvalues (ω ℓ).1 ≤ 1 / 2 := (hspec.eigenvalues_mem_Icc (ω ℓ).1).2
    exact Real.log_neg (hspec.eigenvalues_pos (ω ℓ).1) (by linarith)

/-- Under downward binary truncation (`0 < λ_j^(k) ≤ λ_j ≤ 1 / 2`), the expected noisy estimate
satisfies `⟨α̃_est⟩ ≤ α < 0`, so the true magnitude satisfies `|α| ≤ |⟨α̃_est⟩|`
(`main.tex:739-744`). -/
theorem abs_logDet_le_abs_expect_noisyLogDetEst_of_le [Fintype κ_out] {A : Matrix ι ι 𝕜}
    {hA : A.IsHermitian} {κ : ℝ} (hspec : HasRescaledSpectrum hA κ)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N : ℕ} (hN : N ≠ 0)
    (htrunc : ∀ j : ι, ∀ k ∈ (K j).support, 0 < est j k ∧ est j k ≤ hA.eigenvalues j) :
    pmfExpect (noisyStringPMF K N) (noisyLogDetEst est N) ≤ logDet hA ∧
      |logDet hA| ≤ |pmfExpect (noisyStringPMF K N) (noisyLogDetEst est N)| := by
  have hexp_le :
      pmfExpect (noisyStringPMF K N) (noisyLogDetEst est N) ≤
        pmfExpect (noisyStringPMF K N) (fun ω ↦ idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1)) :=
    pmfExpect_mono_on_support fun ω hω ↦
      (noisyLogDetEst_le_idealLogDetEst_of_le hspec K est hN htrunc hω).1
  have hideal :
      pmfExpect (noisyStringPMF K N) (fun ω ↦ idealLogDetEst hA N (fun ℓ ↦ (ω ℓ).1)) =
        logDet hA := by
    rw [← pmfExpect_map, map_fst_noisyStringPMF, pmfExpect_idealLogDetEst hA hN]
  rw [hideal] at hexp_le
  have hneg : logDet hA < 0 := logDet_neg hspec
  refine ⟨hexp_le, ?_⟩
  rw [abs_of_neg hneg, abs_of_neg (lt_of_le_of_lt hexp_le hneg)]
  linarith

/-- **One-sided upward validity of main-text Eq. `\eqref{pri}`** (`main.tex:185-188`):
for upward perturbations `λ_j ≤ λ_j^(k) ≤ λ_j + 2^{-m}`, the linearized main-text bound holds
exactly without the `1 - 2κ 2^{-m}` denominator. -/
theorem relError_logDet_le_linearized_of_ge [Fintype κ_out] {A : Matrix ι ι 𝕜} {hA : A.IsHermitian}
    {κ : ℝ} (hspec : HasRescaledSpectrum hA κ)
    (K : ι → PMF κ_out) (est : ι → κ_out → ℝ) {N m : ℕ} (hN : N ≠ 0)
    (hup : ∀ j : ι, ∀ k ∈ (K j).support,
      hA.eigenvalues j ≤ est j k ∧ est j k ≤ hA.eigenvalues j + (2 ^ m : ℝ)⁻¹) :
    pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) / |logDet hA| ≤
      (2 * κ / (2 ^ m : ℝ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| := by
  have hκ_pos : 0 < κ := by linarith [hspec.one_le_kappa]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < |logSpecMean hA| := abs_logSpecMean_pos hspec
  have htot :
      pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) ≤
        (Fintype.card ι : ℝ) * (2 * κ / (2 ^ m : ℝ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) := by
    rw [logDet_eq_spectralSum, logSpecStdDev_eq_spectralStdDev]
    refine totalRmse_spectral_le_of_pointwise hA K Real.log est hN (E := 2 * κ / (2 ^ m : ℝ))
      (by positivity) fun j k hk ↦ ?_
    have h1 := abs_log_sub_log_le_of_ge (hspec.eigenvalues_pos j) (hup j k hk).1 (hup j k hk).2
    have h2 : (2 ^ m : ℝ)⁻¹ / hA.eigenvalues j ≤ (2 ^ m : ℝ)⁻¹ / (1 / (2 * κ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hspec.eigenvalues_mem_Icc j).1
    have h3 : (2 ^ m : ℝ)⁻¹ / (1 / (2 * κ)) = 2 * κ / (2 ^ m : ℝ) := by
      field_simp
    linarith
  rw [abs_logDet_eq_card_mul_abs_logSpecMean]
  calc pmfRmse (noisyStringPMF K N) (noisyLogDetEst est N) (logDet hA) /
          ((Fintype.card ι : ℝ) * |logSpecMean hA|)
      ≤ ((Fintype.card ι : ℝ) *
            (2 * κ / (2 ^ m : ℝ) + logSpecStdDev hA / Real.sqrt (N : ℝ))) /
          ((Fintype.card ι : ℝ) * |logSpecMean hA|) :=
        div_le_div_of_nonneg_right htot (mul_nonneg hcard_pos.le hμ_pos.le)
    _ = (2 * κ / (2 ^ m : ℝ) + logSpecStdDev hA / Real.sqrt (N : ℝ)) / |logSpecMean hA| :=
        mul_div_mul_left _ _ hcard_pos.ne'

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [RCLike 𝕜] in
/-- **Counterexample to the literal linearized main-text inequality Eq. `\eqref{pri}`
(`main.tex:185-188`) under general two-sided perturbations Eq. `\eqref{constraint}`**:
on the `2 × 2` positive definite matrix `A = (1 / 2) I₂` (`κ = 1`, `m = 2`, `δλ = 1 / 4 < λ_min`,
`N = 1`, deterministic estimate `17 / 64` with `|17 / 64 - 1 / 2| = 15 / 64 < 1 / 4`), all
standing hypotheses hold and the exact Appendix C bound Eq. `\eqref{DDF323}` holds, whereas the
linearized main-text bound Eq. `\eqref{pri}` is strictly violated. -/
theorem linearized_pri_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
      (K : Fin 2 → PMF Unit) (est : Fin 2 → Unit → ℝ),
      HasRescaledSpectrum hA 1 ∧
      (∀ j : Fin 2, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| < (2 ^ 2 : ℝ)⁻¹) ∧
      (2 * (1 : ℝ) / (2 ^ 2 : ℝ) + logSpecStdDev hA / Real.sqrt (1 : ℝ)) / |logSpecMean hA| <
        pmfRmse (noisyStringPMF K 1) (noisyLogDetEst est 1) (logDet hA) / |logDet hA| ∧
      pmfRmse (noisyStringPMF K 1) (noisyLogDetEst est 1) (logDet hA) / |logDet hA| ≤
        (2 * (1 : ℝ) * (2 ^ 2 : ℝ)⁻¹ / (1 - 2 * (1 : ℝ) * (2 ^ 2 : ℝ)⁻¹) +
          logSpecStdDev hA / Real.sqrt (1 : ℝ)) / |logSpecMean hA| := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun _ : Fin 2 ↦ ((1 / 2 : ℝ) : ℂ)
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have heig (j : Fin 2) : hA.eigenvalues j = 1 / 2 := by
    have hA_eq : A = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i k
      by_cases hik : i = k <;> simp [A, hik]
    let v : Fin 2 → ℂ := ⇑(hA.eigenvectorBasis j)
    have hv : A *ᵥ v = (hA.eigenvalues j) • v := hA.mulVec_eigenvectorBasis j
    have hmul : A *ᵥ v = ((1 / 2 : ℝ) : ℂ) • v := by
      rw [hA_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmul] at hv
    have hv_ne : v ≠ 0 := by
      intro h0
      have hn : ‖hA.eigenvectorBasis j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
      have hz : hA.eigenvectorBasis j = 0 := by ext i; exact congrFun h0 i
      rw [hz, norm_zero] at hn
      norm_num at hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    have hci := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hci
    have hceq : ((1 / 2 : ℝ) : ℂ) = (hA.eigenvalues j : ℂ) := mul_right_cancel₀ hi hci
    exact (Complex.ofReal_injective hceq).symm
  have hspec : HasRescaledSpectrum hA 1 :=
    ⟨le_rfl, fun j ↦ by rw [heig j]; norm_num⟩
  let K : Fin 2 → PMF Unit := fun _ ↦ PMF.pure ()
  let est : Fin 2 → Unit → ℝ := fun _ _ ↦ 17 / 64
  have hpert : ∀ j : Fin 2, ∀ k ∈ (K j).support, |est j k - hA.eigenvalues j| < (2 ^ 2 : ℝ)⁻¹ := by
    intro j _ _
    rw [heig j]
    norm_num [est]
  have hlogDet : logDet hA = -2 * Real.log 2 := by
    rw [logDet_eq_spectralSum, spectralSum_eq_sum, Fin.sum_univ_two, heig 0, heig 1, one_div,
      Real.log_inv]
    ring
  have hmean : logSpecMean hA = -Real.log 2 := by
    rw [logSpecMean_eq_logDet_div, hlogDet, Fintype.card_fin]
    norm_num
    ring
  have hstd : logSpecStdDev hA = 0 := by
    rw [logSpecStdDev_eq_sqrt, logSpecVar_eq_spectralVariance, spectralVariance_eq_sum_div,
      Fin.sum_univ_two, heig 0, heig 1, ← logSpecMean_eq_spectralMean, hmean, one_div,
      Real.log_inv]
    simp
  have hnoisy_const (ω : Fin 1 → Fin 2 × Unit) :
      noisyLogDetEst est 1 ω = 2 * Real.log (17 / 64) := by
    rw [noisyLogDetEst_eq_noisySpectralEst, noisySpectralEst_eq, Fintype.card_fin,
      Fin.sum_univ_one]
    simp [est]
  have hrmse : pmfRmse (noisyStringPMF K 1) (noisyLogDetEst est 1) (logDet hA) =
      2 * Real.log (32 / 17) := by
    rw [pmfRmse_eq_sqrt, pmfMse_eq_expect]
    have hconst : (fun ω : Fin 1 → Fin 2 × Unit ↦ (noisyLogDetEst est 1 ω - logDet hA) ^ 2) =
        fun _ ↦ (2 * Real.log (32 / 17)) ^ 2 := by
      ext ω
      rw [hnoisy_const ω, hlogDet]
      have hlog_eq : Real.log (17 / 64) + Real.log 2 = -Real.log (32 / 17) := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          show (17 / 64 : ℝ) * 2 = (32 / 17 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have hdiff : 2 * Real.log (17 / 64) - -2 * Real.log 2 = -(2 * Real.log (32 / 17)) := by
        linarith
      rw [hdiff, neg_sq]
    rw [hconst, pmfExpect_const, Real.sqrt_sq]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt_half : (1 / 2 : ℝ) < Real.log (32 / 17) := by
    have hexp_lt : Real.exp 1 < (32 / 17 : ℝ) ^ 2 := by
      have h1 := Real.exp_one_lt_d9
      norm_num at h1 ⊢
      linarith
    have hlog1 : (1 : ℝ) < Real.log ((32 / 17 : ℝ) ^ 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rw [Real.log_pow] at hlog1
    norm_num at hlog1
    linarith
  have hstrict :
      (2 * (1 : ℝ) / (2 ^ 2 : ℝ) + logSpecStdDev hA / Real.sqrt (1 : ℝ)) / |logSpecMean hA| <
        pmfRmse (noisyStringPMF K 1) (noisyLogDetEst est 1) (logDet hA) / |logDet hA| := by
    rw [hstd, hmean, hrmse, hlogDet, abs_neg, abs_of_pos hlog2_pos,
      show |-2 * Real.log 2| = 2 * Real.log 2 by
        rw [show (-2 : ℝ) * Real.log 2 = -(2 * Real.log 2) by ring, abs_neg,
          abs_of_pos (by linarith)]]
    have hlhs : (2 * (1 : ℝ) / (2 ^ 2 : ℝ) + 0 / Real.sqrt (1 : ℝ)) / Real.log 2 =
        (1 / 2 : ℝ) / Real.log 2 := by norm_num
    have hrhs : 2 * Real.log (32 / 17) / (2 * Real.log 2) = Real.log (32 / 17) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hlog_gt_half hlog2_pos
  have happC := relError_logDet_le hspec (δ := (2 ^ 2 : ℝ)⁻¹) (by positivity) (by norm_num) K est
    (N := 1) one_ne_zero fun j k hk ↦ (hpert j k hk).le
  exact ⟨A, hA, K, est, hspec, hpert, hstrict, by simpa using happC⟩

end TruncationAndLinearizedComparison

end Papers.arxiv_2504_11049

end
