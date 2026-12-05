module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_18439.SemicircleApprox

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Simplex Variational Optimization and Quantitative Quadratic Drop

This module formalizes the simplex optimization (`\label{eq:maxim1}`–`\label{eq: optvalue}`,
Section 4, `(iii) Optimization`) and the quantitative quadratic drop lemma outside an $\ell^\infty$
neighborhood of the optimizer (`\label{lem:open}`, Lemma 2 / Appendix A) of Banerjee and Jana
(`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.simplexObj`, `Papers.arxiv_2511_18439.simplexOptimizer`:
  normalized simplex variational objective
  $\mathcal{F}_K(r) = \beta(J + J^{-1}) r_0 + \beta \sum_{i=1}^K \tilde{\lambda}_i r_i +
  \log K + \frac{1}{K}\sum_{i=1}^K \log r_i$ and its exact finite-$K$ Lagrange-multiplier
  optimizer $\hat{r}$.
- `Papers.arxiv_2511_18439.simplexObj_sub_simplexOptimizer_eq`,
  `Papers.arxiv_2511_18439.simplexObj_le_simplexOptimizer`:
  exact KL-divergence identity on the simplex and global optimality of
  `simplexOptimizer`.
- `Papers.arxiv_2511_18439.freeEnergyLimit`,
  `Papers.arxiv_2511_18439.simplexObj_simplexOptimizer_sub_two_mul_limit_le`:
  $O(1/K)$ convergence of the optimal simplex objective to twice the limiting free energy
  (`Theorem 1`).
- `Papers.arxiv_2511_18439.dropConst`, `Papers.arxiv_2511_18439.simplexObj_sub_max_le`:
  quantitative quadratic drop
  $\mathcal{F}_K(r) \le \mathcal{F}_K(\hat{r}) - c_0 \tilde{\varepsilon}^2$
  outside $\{r \in S_K : \max_{0 \le j \le K} |r_j - \hat{r}_j| \le \tilde{\varepsilon}\}$
  (`\label{lem:open}`, Appendix A).

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 4 (`(iii) Optimization`, `\label{eq:maxim1}`–`\label{eq: optvalue}`, lines 274–303):
  `simplexObj`, `simplexOptimizer`, `simplexObj_sub_simplexOptimizer_eq`,
  `simplexObj_le_simplexOptimizer`, `freeEnergyLimit`,
  `simplexObj_simplexOptimizer_sub_two_mul_limit_le`.
- Section 4 & Appendix A (`\label{lem:open}`, lines 316–318 & 394–486):
  `dropConst`, `simplexObj_sub_max_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2511_18439

/-! ### 1. Normalized Simplex Objective and Exact Finite-`K` Optimizer -/

section SimplexOptimizer

/-- Normalized simplex objective per half-particle (`\label{eq:maxim1}`, line 276):
`F(r) / (n / 2) = β * (J + J⁻¹) * r 0 + β * ∑ i, lamTilde i * r (i + 1) + log K +
  (1 / K) * ∑ i, log (r (i + 1))`. -/
def simplexObj (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (r : Fin (K + 1) → ℝ) : ℝ :=
  β * (J + J⁻¹) * r 0 +
    β * ∑ i : Fin K, lamTilde i.castSucc * r i.succ +
    Real.log K +
    (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (r i.succ)

/-- Unfolding identity for `simplexObj`. -/
theorem simplexObj_def (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (r : Fin (K + 1) → ℝ) :
    simplexObj β J K lamTilde r =
      β * (J + J⁻¹) * r 0 +
        β * ∑ i : Fin K, lamTilde i.castSucc * r i.succ +
        Real.log K +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (r i.succ) := rfl

/-- Exact finite-`K` Lagrange-multiplier optimizer on the `K`-simplex (`\label{eq:partial}`,
lines 285–291):
`rHat (i + 1) = (K * β * ((J + J⁻¹) - lamTilde i))⁻¹` for `0 ≤ i < K` and
`rHat 0 = 1 - ∑ i, rHat (i + 1)`. -/
def simplexOptimizer (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.cases
    (1 - ∑ i : Fin K, ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc))⁻¹)
    (fun i : Fin K ↦ ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc))⁻¹)

@[simp]
theorem simplexOptimizer_zero (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) :
    simplexOptimizer β J K lamTilde 0 =
      1 - ∑ i : Fin K, ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc))⁻¹ := rfl

@[simp]
theorem simplexOptimizer_succ (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) (i : Fin K) :
    simplexOptimizer β J K lamTilde i.succ =
      ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc))⁻¹ := rfl

/-- The coordinates of `simplexOptimizer` sum to `1`. -/
theorem sum_simplexOptimizer (β J : ℝ) (K : ℕ) (lamTilde : Fin (K + 1) → ℝ) :
    ∑ j : Fin (K + 1), simplexOptimizer β J K lamTilde j = 1 := by
  rw [Fin.sum_univ_succ]
  simp

private theorem two_lt_add_inv {J : ℝ} (hJ : 1 < J) : 2 < J + J⁻¹ := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hid : J + J⁻¹ - 2 = (J - 1) ^ 2 / J := by field_simp [hJ0.ne']; ring
  have hpos : 0 < (J - 1) ^ 2 / J := div_pos (sq_pos_of_pos (sub_pos.mpr hJ)) hJ0
  linarith

/-- For `0 < β`, `1 < J`, and `IsSemicircleQuantileGrid K lamTilde`, every bulk coordinate
`simplexOptimizer β J K lamTilde i.succ` is strictly positive and bounded above by
`(K * β * (J + J⁻¹ - 2))⁻¹`. -/
theorem simplexOptimizer_succ_pos_and_le {β J : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde) (i : Fin K) :
    0 < simplexOptimizer β J K lamTilde i.succ ∧
      simplexOptimizer β J K lamTilde i.succ ≤ ((K : ℝ) * β * (J + J⁻¹ - 2))⁻¹ := by
  obtain ⟨hK, hanti, htop, _, _⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  have hle2 : lamTilde i.castSucc ≤ 2 := (hanti (Fin.zero_le _)).trans htop
  have hgap_pos : 0 < J + J⁻¹ - 2 := sub_pos.mpr h2
  have hgap : J + J⁻¹ - 2 ≤ (J + J⁻¹) - lamTilde i.castSucc := by linarith
  have hsub_pos : 0 < (J + J⁻¹) - lamTilde i.castSucc := by linarith
  simp only [simplexOptimizer_succ]
  refine ⟨inv_pos.mpr (by positivity), ?_⟩
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hgap (by positivity))

/-- Uniform `O(1 / K)` bound on `simplexOptimizer β J K lamTilde 0` around `1 - (β * J)⁻¹`. -/
theorem simplexOptimizer_zero_bounds {β J : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde) :
    1 - (β * J)⁻¹ - ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) ≤
        simplexOptimizer β J K lamTilde 0 ∧
      simplexOptimizer β J K lamTilde 0 ≤ 1 - (β * J)⁻¹ := by
  obtain ⟨hK, hanti, htop, hbot, hmass⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  have h_all : ∀ j : Fin (K + 1), lamTilde j ∈ Set.Icc (-2 : ℝ) 2 := fun j ↦
    ⟨hbot ▸ hanti (Fin.le_last j), (hanti (Fin.zero_le j)).trans htop⟩
  have hmono : Monotone (fun x : ℝ ↦
      if x ≤ 2 then ((J + J⁻¹) - x)⁻¹ else (J + J⁻¹ - 2)⁻¹) := by
    intro x y hxy
    dsimp only
    by_cases hy : y ≤ 2
    · have hx : x ≤ 2 := hxy.trans hy
      rw [ite_eq_left hx, ite_eq_left hy]
      exact inv_anti₀ (by linarith) (by linarith)
    · rw [ite_eq_right hy]
      split_ifs with hx
      · exact inv_anti₀ (by linarith) (by linarith)
      · exact le_rfl
  have hquad := semicircleQuantileGrid_sandwich_of_monotone ⟨hK, hanti, htop, hbot, hmass⟩ hmono
  have hae : ∀ᵐ x ∂semicircleLaw, x ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [semicircleLaw_def]
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hint_eq : ∫ x, (if x ≤ 2 then ((J + J⁻¹) - x)⁻¹ else (J + J⁻¹ - 2)⁻¹) ∂semicircleLaw =
      J⁻¹ := by
    have hfun : (fun x ↦ if x ≤ 2 then ((J + J⁻¹) - x)⁻¹ else (J + J⁻¹ - 2)⁻¹) =ᵐ[semicircleLaw]
        fun x ↦ ((J + J⁻¹) - x)⁻¹ := by
      filter_upwards [hae] with x hx
      rw [ite_eq_left hx.2]
    rw [integral_congr_ae hfun, integral_inv_spike_sub_semicircleLaw hJ]
  have hsum_eq : (1 / (K : ℝ)) *
      ∑ i : Fin K, (if lamTilde i.castSucc ≤ 2 then ((J + J⁻¹) - lamTilde i.castSucc)⁻¹
        else (J + J⁻¹ - 2)⁻¹) =
      β * ∑ i : Fin K, simplexOptimizer β J K lamTilde i.succ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (h_all i.castSucc).2, simplexOptimizer_succ]
    have hgap : (J + J⁻¹) - lamTilde i.castSucc ≠ 0 := by linarith [(h_all i.castSucc).2]
    field_simp [hK_ne, hβ.ne', hgap]
  rw [hint_eq, hsum_eq, ite_eq_left (h_all 0).2, ite_eq_left (h_all (Fin.last K)).2] at hquad
  have h_lo_sum : (β * J)⁻¹ ≤ ∑ i : Fin K, simplexOptimizer β J K lamTilde i.succ := by
    have hmul := mul_le_mul_of_nonneg_left hquad.1 (inv_nonneg.mpr hβ.le)
    rw [inv_mul_cancel_left₀ hβ.ne', ← mul_inv] at hmul
    exact hmul
  have h_hi_sum : ∑ i : Fin K, simplexOptimizer β J K lamTilde i.succ ≤
      (β * J)⁻¹ + ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) := by
    have h1 : ((J + J⁻¹) - lamTilde 0)⁻¹ ≤ (J + J⁻¹ - 2)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith [(h_all 0).2])
    have h2 : (J + J⁻¹ + 2)⁻¹ ≤ ((J + J⁻¹) - lamTilde (Fin.last K))⁻¹ :=
      inv_anti₀ (by linarith [(h_all (Fin.last K)).1]) (by linarith [(h_all (Fin.last K)).1])
    have hdiff : (((J + J⁻¹) - lamTilde 0)⁻¹ - ((J + J⁻¹) - lamTilde (Fin.last K))⁻¹) / (K : ℝ) ≤
        ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK_pos.le
    have hquad2 : β * ∑ i : Fin K, simplexOptimizer β J K lamTilde i.succ ≤
        J⁻¹ + ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (K : ℝ) := by linarith [hquad.2]
    have hmul := mul_le_mul_of_nonneg_left hquad2 (inv_nonneg.mpr hβ.le)
    rw [inv_mul_cancel_left₀ hβ.ne', mul_add, ← mul_inv] at hmul
    have hdiv_eq : β⁻¹ * (((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (K : ℝ)) =
        ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) := by
      field_simp [hβ.ne', hK_ne]
    linarith
  simp_rw [simplexOptimizer_succ] at h_lo_sum h_hi_sum
  simp only [simplexOptimizer_zero]
  exact ⟨by linarith, by linarith⟩

/-- For `1 < β * J` and `1 < J`, `simplexOptimizer β J K lamTilde 0 > 0` for all sufficiently
large `K` uniformly over all `K`-quantile grids `lamTilde`. -/
theorem exists_K₀_simplexOptimizer_zero_pos {β J : ℝ} (hJ : 1 < J) (hβJ : 1 < β * J) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ (K : ℕ) (_ : K₀ ≤ K) (lamTilde : Fin (K + 1) → ℝ),
      IsSemicircleQuantileGrid K lamTilde → 0 < simplexOptimizer β J K lamTilde 0 := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  have hgap : 0 < 1 - (β * J)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hβJ)
  let C : ℝ := ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / β
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (1 - (β * J)⁻¹))
  refine ⟨max N 1, by positivity, fun K hK lamTilde hgrid ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo := (simplexOptimizer_zero_bounds hβ hJ hgrid).1
  have hN_le : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hK)
  have hC_lt : C / (K : ℝ) < 1 - (β * J)⁻¹ := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : C < (N : ℝ) * (1 - (β * J)⁻¹) := (div_lt_iff₀ hgap).mp hN
    have h2' : (1 - (β * J)⁻¹) * (N : ℝ) ≤ (1 - (β * J)⁻¹) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hN_le hgap.le
    linarith
  have hdiv_eq : ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) = C / (K : ℝ) := by
    dsimp [C]
    rw [div_div]
  linarith

/-- Exact KL-divergence identity on the `K`-simplex (`\label{eq:fvalue1}`, line 412): for any
`r` with `∑ j, r j = 1` and `0 < r i.succ`,
`simplexObj β J K lamTilde r - simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) =
  (1 / K) * ∑ i, (log (r i.succ / rHat i.succ) - (r i.succ / rHat i.succ - 1))`. -/
theorem simplexObj_sub_simplexOptimizer_eq {β J : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    {r : Fin (K + 1) → ℝ} (hr_pos : ∀ i : Fin K, 0 < r i.succ)
    (hr_sum : ∑ j : Fin (K + 1), r j = 1) :
    let rHat := simplexOptimizer β J K lamTilde
    simplexObj β J K lamTilde r - simplexObj β J K lamTilde rHat =
      (1 / (K : ℝ)) * ∑ i : Fin K,
        (Real.log (r i.succ / rHat i.succ) - (r i.succ / rHat i.succ - 1)) := by
  intro rHat
  have hK : 0 < K := hgrid.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hrHat_pos : ∀ i : Fin K, 0 < rHat i.succ := fun i ↦
    (simplexOptimizer_succ_pos_and_le hβ hJ hgrid i).1
  have he_sum : (r 0 - rHat 0) + ∑ i : Fin K, (r i.succ - rHat i.succ) = 0 := by
    have h1 : r 0 + ∑ i : Fin K, r i.succ = 1 := by rwa [← Fin.sum_univ_succ]
    have h2 : rHat 0 + ∑ i : Fin K, rHat i.succ = 1 := by
      rw [← Fin.sum_univ_succ]
      exact sum_simplexOptimizer β J K lamTilde
    linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := fun i : Fin K ↦ r i.succ)
      (g := fun i : Fin K ↦ rHat i.succ)]
  have hstat : β * (J + J⁻¹) * (r 0 - rHat 0) +
      β * ∑ i : Fin K, lamTilde i.castSucc * (r i.succ - rHat i.succ) +
      (1 / (K : ℝ)) * ∑ i : Fin K, (r i.succ / rHat i.succ - 1) = 0 := by
    have hterm : ∀ i : Fin K,
        β * (lamTilde i.castSucc * (r i.succ - rHat i.succ)) +
          (1 / (K : ℝ)) * (r i.succ / rHat i.succ - 1) =
          β * (J + J⁻¹) * (r i.succ - rHat i.succ) := by
      intro i
      have hdiv : r i.succ / rHat i.succ - 1 = (r i.succ - rHat i.succ) / rHat i.succ := by
        field_simp [(hrHat_pos i).ne']
      have hrHat_val : rHat i.succ = ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc))⁻¹ :=
        simplexOptimizer_succ β J K lamTilde i
      rw [hdiv, hrHat_val, div_inv_eq_mul, one_div]
      calc β * (lamTilde i.castSucc * (r i.succ - rHat i.succ)) +
            (K : ℝ)⁻¹ * ((r i.succ - rHat i.succ) *
              ((K : ℝ) * β * ((J + J⁻¹) - lamTilde i.castSucc)))
          = ((K : ℝ) * (K : ℝ)⁻¹) *
              (β * ((J + J⁻¹) - lamTilde i.castSucc) * (r i.succ - rHat i.succ)) +
              β * lamTilde i.castSucc * (r i.succ - rHat i.succ) := by ring
        _ = 1 * (β * ((J + J⁻¹) - lamTilde i.castSucc) * (r i.succ - rHat i.succ)) +
              β * lamTilde i.castSucc * (r i.succ - rHat i.succ) := by
            rw [mul_inv_cancel₀ hK_ne]
        _ = β * (J + J⁻¹) * (r i.succ - rHat i.succ) := by ring
    rw [Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    have hfactor : β * (J + J⁻¹) * (r 0 - rHat 0) +
        β * (J + J⁻¹) * ∑ i : Fin K, (r i.succ - rHat i.succ) =
        β * (J + J⁻¹) * ((r 0 - rHat 0) + ∑ i : Fin K, (r i.succ - rHat i.succ)) := by ring
    rw [hfactor, he_sum, mul_zero]
  have hlog_diff : (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (r i.succ) -
      (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (rHat i.succ) =
      (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (r i.succ / rHat i.succ) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Real.log_div (hr_pos i).ne' (hrHat_pos i).ne').symm
  unfold simplexObj
  rw [Finset.mul_sum (a := β), Finset.mul_sum (a := β)]
  have hlin_sub :
      ∑ i : Fin K, β * (lamTilde i.castSucc * r i.succ) -
        ∑ i : Fin K, β * (lamTilde i.castSucc * rHat i.succ) =
      β * ∑ i : Fin K, lamTilde i.castSucc * (r i.succ - rHat i.succ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hkl_split :
      (1 / (K : ℝ)) * ∑ i : Fin K,
        (Real.log (r i.succ / rHat i.succ) - (r i.succ / rHat i.succ - 1)) =
      (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (r i.succ / rHat i.succ) -
        (1 / (K : ℝ)) * ∑ i : Fin K, (r i.succ / rHat i.succ - 1) := by
    rw [Finset.sum_sub_distrib, mul_sub]
  linarith

/-- Global upper bound of `simplexObj` by `simplexOptimizer` on the positive simplex. -/
theorem simplexObj_le_simplexOptimizer {β J : ℝ} (hβ : 0 < β) (hJ : 1 < J)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    {r : Fin (K + 1) → ℝ} (hr_pos : ∀ i : Fin K, 0 < r i.succ)
    (hr_sum : ∑ j : Fin (K + 1), r j = 1) :
    simplexObj β J K lamTilde r ≤
      simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) := by
  have heq := simplexObj_sub_simplexOptimizer_eq hβ hJ hgrid hr_pos hr_sum
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hgrid.1
  have hrHat_pos : ∀ i : Fin K, 0 < simplexOptimizer β J K lamTilde i.succ := fun i ↦
    (simplexOptimizer_succ_pos_and_le hβ hJ hgrid i).1
  have hnonpos : (1 / (K : ℝ)) * ∑ i : Fin K,
      (Real.log (r i.succ / simplexOptimizer β J K lamTilde i.succ) -
        (r i.succ / simplexOptimizer β J K lamTilde i.succ - 1)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun i _ ↦ ?_)
    linarith [Real.log_le_sub_one_of_pos (div_pos (hr_pos i) (hrHat_pos i))]
  linarith

/-- Limiting free energy per particle (`\label{thm:free}`, line 185):
`f_∞(β, J) = (β / 2) * (J + J⁻¹) * (1 - (β * J)⁻¹) + (1 / 2) * log ((β * J)⁻¹) +
  1 / (4 * J ^ 2)`. -/
def freeEnergyLimit (β J : ℝ) : ℝ :=
  (β / 2) * (J + J⁻¹) * (1 - (β * J)⁻¹) +
    (1 / 2) * Real.log ((β * J)⁻¹) +
    1 / (4 * J ^ 2)

/-- Uniform `O(1 / K)` convergence of the optimal simplex objective
`simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde)` to `2 * freeEnergyLimit β J`
(`\label{eq:optmv}`–`\label{eq: optvalue}`, lines 294–301). -/
theorem exists_const_simplexObj_optimizer_sub_limit_le {β J : ℝ} (hJ : 1 < J) (hβJ : 1 < β * J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (lamTilde : Fin (K + 1) → ℝ),
      IsSemicircleQuantileGrid K lamTilde →
        |simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
          2 * freeEnergyLimit β J| ≤ C / (K : ℝ) := by
  have hJ0 : 0 < J := zero_lt_one.trans hJ
  have hβ : 0 < β := pos_of_mul_pos_left (zero_lt_one.trans hβJ) hJ0.le
  have hu0 : 0 ≤ J⁻¹ := inv_nonneg.mpr hJ0.le
  have hu1 : J⁻¹ < 1 := inv_lt_one_of_one_lt₀ hJ
  let C₀ : ℝ := ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / β
  let C₁ : ℝ := Real.log ((1 + J⁻¹) / (1 - J⁻¹)) + 2 * J⁻¹ / (1 - J⁻¹) ^ 4
  let C : ℝ := (β * (J + J⁻¹) + β * J + 2 * β) * C₀ + 2 * C₁
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
    refine div_nonneg (sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))) hβ.le
  have hC₁_nonneg : 0 ≤ C₁ := by
    have hlog : 0 ≤ Real.log ((1 + J⁻¹) / (1 - J⁻¹)) := by
      refine Real.log_nonneg ?_
      rw [one_le_div (sub_pos.mpr hu1)]
      linarith
    have hden : 0 < (1 - J⁻¹) ^ 4 := pow_pos (sub_pos.mpr hu1) 4
    positivity
  refine ⟨C, by positivity, fun K lamTilde hgrid ↦ ?_⟩
  obtain ⟨hK, hanti, htop, hbot, hmass⟩ := hgrid
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  obtain ⟨v, hv_pos, hv_sum, hv_lo⟩ := exists_simplexSliceObj_ge_highTemp_bound hu0 hu1
    ⟨hK, hanti, htop, hbot, hmass⟩
  let rHat := simplexOptimizer β J K lamTilde
  let rStar : Fin (K + 1) → ℝ := Fin.cons (1 - (β * J)⁻¹) (fun i : Fin K ↦ (β * J)⁻¹ * v i)
  have hrStar_pos : ∀ i : Fin K, 0 < rStar i.succ := fun i ↦
    mul_pos (inv_pos.mpr (mul_pos hβ hJ0)) (hv_pos i)
  have hrStar_sum : ∑ j : Fin (K + 1), rStar j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [rStar, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hv_sum, mul_one]
    ring
  have h_le_opt := simplexObj_le_simplexOptimizer hβ hJ ⟨hK, hanti, htop, hbot, hmass⟩
    hrStar_pos hrStar_sum
  have hrStar_eq : simplexObj β J K lamTilde rStar =
      β * (J + J⁻¹) * (1 - (β * J)⁻¹) + Real.log ((β * J)⁻¹) +
        2 * simplexSliceObj J⁻¹ K lamTilde v := by
    unfold simplexObj
    rw [simplexSliceObj_def]
    simp only [rStar, Fin.cons_zero, Fin.cons_succ]
    have hsum1 : β * ∑ i : Fin K, lamTilde i.castSucc * ((β * J)⁻¹ * v i) =
        2 * ((J⁻¹ / 2) * ∑ i : Fin K, lamTilde i.castSucc * v i) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : β * (lamTilde i.castSucc * ((β * J)⁻¹ * v i)) =
          2 * ((J⁻¹ / 2) * (lamTilde i.castSucc * v i)) := by
        field_simp [hβ.ne', hJ0.ne']
      exact h1
    have hsum2 : (1 / (K : ℝ)) * ∑ i : Fin K, Real.log ((β * J)⁻¹ * v i) =
        Real.log ((β * J)⁻¹) + 2 * ((1 / (2 * (K : ℝ))) * ∑ i : Fin K, Real.log (v i)) := by
      have hlog_term : ∀ i : Fin K,
          Real.log ((β * J)⁻¹ * v i) = Real.log ((β * J)⁻¹) + Real.log (v i) := fun i ↦
        Real.log_mul (inv_ne_zero (mul_ne_zero hβ.ne' hJ0.ne')) (hv_pos i).ne'
      simp_rw [hlog_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    linarith
  have h_lower : 2 * freeEnergyLimit β J - C / (K : ℝ) ≤ simplexObj β J K lamTilde rHat := by
    have h1 : 2 * freeEnergyLimit β J - 2 * C₁ / (K : ℝ) ≤ simplexObj β J K lamTilde rStar := by
      rw [hrStar_eq]
      have hfl : 2 * freeEnergyLimit β J =
          β * (J + J⁻¹) * (1 - (β * J)⁻¹) + Real.log ((β * J)⁻¹) + 2 * (J⁻¹ ^ 2 / 4) := by
        unfold freeEnergyLimit; ring
      have hdiv_eq : 2 * (C₁ / (K : ℝ)) = 2 * C₁ / (K : ℝ) := by ring
      linarith
    have h2 : 2 * C₁ / (K : ℝ) ≤ C / (K : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hK_pos.le
      dsimp [C]
      have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
      have : 0 ≤ (β * (J + J⁻¹) + β * J + 2 * β) * C₀ := by positivity
      linarith
    linarith
  let S : ℝ := β * J * ∑ i : Fin K, rHat i.succ
  have hrHat_succ_pos : ∀ i : Fin K, 0 < rHat i.succ := fun i ↦
    (simplexOptimizer_succ_pos_and_le hβ hJ ⟨hK, hanti, htop, hbot, hmass⟩ i).1
  have hS_pos : 0 < S := mul_pos (mul_pos hβ hJ0)
    (Finset.sum_pos (fun i _ ↦ hrHat_succ_pos i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
  let w : Fin K → ℝ := fun i ↦ (β * J * rHat i.succ) / S
  have hw_pos : ∀ i : Fin K, 0 < w i := fun i ↦
    div_pos (mul_pos (mul_pos hβ hJ0) (hrHat_succ_pos i)) hS_pos
  have hw_sum : ∑ i : Fin K, w i = 1 := by
    dsimp [w, S]
    rw [← Finset.sum_div, ← Finset.mul_sum, div_self hS_pos.ne']
  have hw_up := simplexSliceObj_le_highTemp_bound hu0 hu1 ⟨hK, hanti, htop, hbot, hmass⟩
    hw_pos hw_sum
  have hS_bounds : 1 ≤ S ∧ S ≤ 1 + (β * J * C₀) / (K : ℝ) := by
    have h0 := simplexOptimizer_zero_bounds hβ hJ ⟨hK, hanti, htop, hbot, hmass⟩
    have hsum_eq : ∑ i : Fin K, rHat i.succ = 1 - rHat 0 := by
      dsimp [rHat, simplexOptimizer]
      ring
    have hdiv_eq : ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) = C₀ / (K : ℝ) := by
      dsimp [C₀]; rw [div_div]
    have hsum_lo : (β * J)⁻¹ ≤ ∑ i : Fin K, rHat i.succ := by linarith [h0.2]
    have hsum_hi : ∑ i : Fin K, rHat i.succ ≤ (β * J)⁻¹ + C₀ / (K : ℝ) := by linarith [h0.1]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hsum_lo (mul_pos hβ hJ0).le
      rwa [mul_inv_cancel₀ (mul_ne_zero hβ.ne' hJ0.ne')] at hmul
    · have hmul := mul_le_mul_of_nonneg_left hsum_hi (mul_pos hβ hJ0).le
      rw [mul_add, mul_inv_cancel₀ (mul_ne_zero hβ.ne' hJ0.ne')] at hmul
      have hC_eq : β * J * (C₀ / (K : ℝ)) = (β * J * C₀) / (K : ℝ) := by ring
      linarith
  have hrHat_0_bounds : 1 - (β * J)⁻¹ - C₀ / (K : ℝ) ≤ rHat 0 ∧ rHat 0 ≤ 1 - (β * J)⁻¹ := by
    have h0 := simplexOptimizer_zero_bounds hβ hJ ⟨hK, hanti, htop, hbot, hmass⟩
    have hdiv_eq : ((J + J⁻¹ - 2)⁻¹ - (J + J⁻¹ + 2)⁻¹) / (β * (K : ℝ)) = C₀ / (K : ℝ) := by
      dsimp [C₀]; rw [div_div]
    exact ⟨by linarith [h0.1], h0.2⟩
  have hS_le_two : S ≤ 1 + (β * J * C₀) / (K : ℝ) := hS_bounds.2
  have hlogS_le : Real.log S ≤ (β * J * C₀) / (K : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hS_pos]
  have hrHat_eq : simplexObj β J K lamTilde rHat =
      β * (J + J⁻¹) * rHat 0 + Real.log ((β * J)⁻¹) +
        S * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i) +
        Real.log K + (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (w i) + Real.log S := by
    unfold simplexObj
    have hsum1 : β * ∑ i : Fin K, lamTilde i.castSucc * rHat i.succ =
        S * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      field_simp [hβ.ne', hJ0.ne', hS_pos.ne']
    have hsum2 : (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (rHat i.succ) =
        Real.log ((β * J)⁻¹) + Real.log S + (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (w i) := by
      have hterm : ∀ i : Fin K,
          Real.log (rHat i.succ) = Real.log ((β * J)⁻¹) + Real.log S + Real.log (w i) := by
        intro i
        have heq : rHat i.succ = ((β * J)⁻¹ * S) * w i := by
          dsimp [w]
          field_simp [hβ.ne', hJ0.ne', hS_pos.ne']
        rw [heq, Real.log_mul (mul_ne_zero (inv_ne_zero (mul_ne_zero hβ.ne' hJ0.ne')) hS_pos.ne')
          (hw_pos i).ne', Real.log_mul (inv_ne_zero (mul_ne_zero hβ.ne' hJ0.ne')) hS_pos.ne']
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    linarith
  have hsum_w_abs : |J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i| ≤ 2 * J⁻¹ := by
    have hsum_le : |∑ i : Fin K, lamTilde i.castSucc * w i| ≤ 2 := by
      calc |∑ i : Fin K, lamTilde i.castSucc * w i|
          ≤ ∑ i : Fin K, |lamTilde i.castSucc * w i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin K, |lamTilde i.castSucc| * w i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (hw_pos i)]
        _ ≤ ∑ i : Fin K, 2 * w i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (hw_pos i).le
            exact ⟨hbot ▸ hanti (Fin.le_last _), (hanti (Fin.zero_le _)).trans htop⟩
        _ = 2 := by rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [abs_mul, abs_of_nonneg hu0]
    nlinarith
  have h_upper : simplexObj β J K lamTilde rHat ≤ 2 * freeEnergyLimit β J + C / (K : ℝ) := by
    rw [hrHat_eq]
    have hfl : 2 * freeEnergyLimit β J =
        β * (J + J⁻¹) * (1 - (β * J)⁻¹) + Real.log ((β * J)⁻¹) + 2 * (J⁻¹ ^ 2 / 4) := by
      unfold freeEnergyLimit; ring
    have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
    have hlead : β * (J + J⁻¹) * rHat 0 ≤ β * (J + J⁻¹) * (1 - (β * J)⁻¹) :=
      mul_le_mul_of_nonneg_left hrHat_0_bounds.2 (by positivity)
    have hS_lin : S * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i) ≤
        J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i +
          ((β * J * C₀) / (K : ℝ)) * (2 * J⁻¹) := by
      have hdiff : (S - 1) * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i) ≤
          ((β * J * C₀) / (K : ℝ)) * (2 * J⁻¹) := by
        calc (S - 1) * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i)
            ≤ |(S - 1) * (J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i)| := le_abs_self _
          _ = (S - 1) * |J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i| := by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hS_bounds.1)]
          _ ≤ ((β * J * C₀) / (K : ℝ)) * (2 * J⁻¹) :=
              mul_le_mul (by linarith [hS_bounds.2]) hsum_w_abs (abs_nonneg _)
                (div_nonneg (mul_nonneg (mul_nonneg hβ.le hJ0.le) hC₀_nonneg) hK_pos.le)
      linarith
    have hw_twice : J⁻¹ * ∑ i : Fin K, lamTilde i.castSucc * w i + Real.log K +
        (1 / (K : ℝ)) * ∑ i : Fin K, Real.log (w i) = 2 * simplexSliceObj J⁻¹ K lamTilde w := by
      rw [simplexSliceObj_def]
      field_simp [hK_ne]
    have hC_rel : ((β * J * C₀) / (K : ℝ)) * (2 * J⁻¹) + (β * J * C₀) / (K : ℝ) +
        2 * (Real.log ((1 + J⁻¹) / (1 - J⁻¹)) / (K : ℝ)) ≤ C / (K : ℝ) := by
      have h1 : ((β * J * C₀) / (K : ℝ)) * (2 * J⁻¹) = (2 * β * C₀) / (K : ℝ) := by
        field_simp [hJ0.ne', hK_ne]
      have h2' : 2 * β * C₀ + β * J * C₀ ≤ (β * (J + J⁻¹) + β * J + 2 * β) * C₀ := by
        have : 0 ≤ β * (J + J⁻¹) * C₀ := by positivity
        nlinarith
      have h3 : Real.log ((1 + J⁻¹) / (1 - J⁻¹)) ≤ C₁ := by
        dsimp [C₁]
        have : 0 ≤ 2 * J⁻¹ / (1 - J⁻¹) ^ 4 :=
          div_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu1.le) 4)
        linarith
      have h4 : 2 * (Real.log ((1 + J⁻¹) / (1 - J⁻¹)) / (K : ℝ)) =
          (2 * Real.log ((1 + J⁻¹) / (1 - J⁻¹))) / (K : ℝ) := by ring
      rw [h1, h4, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hK_pos.le
      dsimp [C]
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SimplexOptimizer

/-! ### 2. Quantitative Quadratic Drop Outside the Optimizer Ball (`Lemma \label{lem:open}`) -/

section QuantitativeQuadraticDrop

/-- Quadratic upper bound for `log t - (t - 1)` on `(0, 2]`:
`log t - (t - 1) ≤ -(t - 1) ^ 2 / 4`. -/
theorem log_sub_self_add_one_le_quad {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    Real.log t - (t - 1) ≤ -((t - 1) ^ 2 / 4) := by
  let g : ℝ → ℝ := fun x ↦ Real.log x - (x - 1) + (x - 1) ^ 2 / 4
  have hg_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g (x⁻¹ - 1 + (x - 1) / 2) x := by
    intro x hx
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h3 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 4) ((x - 1) / 2) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1) ^ 1 * 1) x :=
        ((hasDerivAt_id x).sub_const 1).pow 2
      convert hp.div_const 4 using 1
      ring
    exact (h1.sub h2).add h3
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hmono : MonotoneOn g (Set.Icc t 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) ?_ ?_ ?_
      · intro x hx
        exact (hg_deriv x (lt_of_lt_of_le ht0 hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x (lt_trans ht0 hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans ht0 hx.1
        have hx1 : x < 1 := hx.2
        have hx2 : x < 2 := by linarith
        rw [(hg_deriv x hx0).deriv]
        have hid : x⁻¹ - 1 + (x - 1) / 2 = (x - 1) * (x - 2) / (2 * x) := by
          field_simp [hx0.ne']; ring
        rw [hid]
        have hnum : 0 ≤ (x - 1) * (x - 2) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx1.le) (sub_nonpos.mpr hx2.le)
        exact div_nonneg hnum (by positivity)
    have hle := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    dsimp [g] at hle
    rw [Real.log_one] at hle
    linarith
  · simp
  · have hanti : AntitoneOn g (Set.Icc 1 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 t) ?_ ?_ ?_
      · intro x hx
        exact (hg_deriv x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hg_deriv x (lt_trans zero_lt_one hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : 1 < x := hx.1
        have hx0 : 0 < x := zero_lt_one.trans hx1
        have hx2 : x < 2 := lt_of_lt_of_le hx.2 ht2
        rw [(hg_deriv x hx0).deriv]
        have hid : x⁻¹ - 1 + (x - 1) / 2 = (x - 1) * (x - 2) / (2 * x) := by
          field_simp [hx0.ne']; ring
        rw [hid]
        have hnum : (x - 1) * (x - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1.le) (sub_nonpos.mpr hx2.le)
        exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
    have hle := hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    dsimp [g] at hle
    rw [Real.log_one] at hle
    linarith

/-- Linear upper bound for `log t - (t - 1)` on `[2, ∞)`:
`log t - (t - 1) ≤ -(t - 1) / 4`. -/
theorem log_sub_self_add_one_le_lin {t : ℝ} (ht2 : 2 ≤ t) :
    Real.log t - (t - 1) ≤ -((t - 1) / 4) := by
  let h : ℝ → ℝ := fun x ↦ Real.log x - (x - 1) + (x - 1) / 4
  have hh_deriv : ∀ x : ℝ, 0 < x → HasDerivAt h (x⁻¹ - 3 / 4) x := by
    intro x hx
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    have h2 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h3 : HasDerivAt (fun y : ℝ ↦ (y - 1) / 4) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).div_const 4
    convert (h1.sub h2).add h3 using 1
    ring
  have hh2 : h 2 ≤ 0 := by
    dsimp [h]
    have hlog2 : Real.log 2 ≤ 3 / 4 := by
      have hpow : (2 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 := by norm_num
      have h1 := Real.log_le_log two_pos hpow
      rw [Real.log_pow] at h1
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
      linarith
    linarith
  have hanti : AntitoneOn h (Set.Icc 2 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 2 t) ?_ ?_ ?_
    · intro x hx
      exact (hh_deriv x (lt_of_lt_of_le two_pos hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hh_deriv x (lt_trans two_pos hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx2 : 2 < x := hx.1
      rw [(hh_deriv x (two_pos.trans hx2)).deriv]
      have hinv : x⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hx2.le
      linarith
  have hle := hanti ⟨le_rfl, ht2⟩ ⟨ht2, le_rfl⟩ ht2
  dsimp [h] at hle hh2
  linarith

/-- Explicit positive quadratic-drop constant in Lemma `\label{lem:open}`, independent of `K` and
`n`. -/
def dropConst (β J : ℝ) : ℝ :=
  min ((β * (J + J⁻¹ - 2)) ^ 2 / 4) ((β * (J + J⁻¹ - 2)) / 16)

/-- `dropConst β J > 0` whenever `0 < β` and `1 < J`. -/
theorem dropConst_pos {β J : ℝ} (hβ : 0 < β) (hJ : 1 < J) : 0 < dropConst β J := by
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  have ha : 0 < β * (J + J⁻¹ - 2) := mul_pos hβ (sub_pos.mpr h2)
  unfold dropConst
  exact lt_min (by positivity) (by positivity)

private theorem simplexObj_sub_max_le_of_succ {β J epsTilde : ℝ}
    (hβ : 0 < β) (hJ : 1 < J) (hepsTilde : 0 < epsTilde)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0)
    {r : Fin (K + 1) → ℝ} (hr0 : 0 ≤ r 0) (hr_pos : ∀ i : Fin K, 0 < r i.succ)
    (hr_sum : ∑ j : Fin (K + 1), r j = 1)
    (i₀ : Fin K) (hj₀ : epsTilde < |r i₀.succ - simplexOptimizer β J K lamTilde i₀.succ|) :
    simplexObj β J K lamTilde r ≤
      simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
        dropConst β J * epsTilde ^ 2 := by
  have hK : 0 < K := hgrid.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let rHat := simplexOptimizer β J K lamTilde
  have hrHat_succ : ∀ i : Fin K,
      0 < rHat i.succ ∧ rHat i.succ ≤ ((K : ℝ) * β * (J + J⁻¹ - 2))⁻¹ := fun i ↦
    simplexOptimizer_succ_pos_and_le hβ hJ hgrid i
  have hr_le_one : r i₀.succ ≤ 1 := by
    have hsplit : r 0 + ∑ i : Fin K, r i.succ = 1 := by rwa [← Fin.sum_univ_succ]
    have hle_sum : r i₀.succ ≤ ∑ k : Fin K, r k.succ :=
      Finset.single_le_sum (fun k _ ↦ (hr_pos k).le) (Finset.mem_univ i₀)
    linarith
  have hrHat_le_one : rHat i₀.succ ≤ 1 := by
    have hsplit : rHat 0 + ∑ i : Fin K, rHat i.succ = 1 := by
      rw [← Fin.sum_univ_succ]; exact sum_simplexOptimizer β J K lamTilde
    have hle_sum : rHat i₀.succ ≤ ∑ k : Fin K, rHat k.succ :=
      Finset.single_le_sum (fun k _ ↦ (hrHat_succ k).1.le) (Finset.mem_univ i₀)
    linarith [hrHat0]
  have hepsTilde_lt_one : epsTilde < 1 := by
    have hdiff_le : |r i₀.succ - rHat i₀.succ| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hr_pos i₀).le], by linarith [(hrHat_succ i₀).1.le]⟩
    linarith
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  let a : ℝ := β * (J + J⁻¹ - 2)
  have ha_pos : 0 < a := mul_pos hβ (sub_pos.mpr h2)
  have ha_mul_rHat : a * rHat i₀.succ ≤ 1 / (K : ℝ) := by
    calc a * rHat i₀.succ ≤ a * ((K : ℝ) * a)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
          simpa [a, mul_assoc, mul_left_comm] using (hrHat_succ i₀).2
      _ = 1 / (K : ℝ) := by field_simp [a, ha_pos.ne', hK_ne]
  let t : Fin K → ℝ := fun i ↦ r i.succ / rHat i.succ
  have ht_pos : ∀ i : Fin K, 0 < t i := fun i ↦ div_pos (hr_pos i) (hrHat_succ i).1
  have hterm_nonneg : ∀ i : Fin K, 0 ≤ (t i - 1) - Real.log (t i) := fun i ↦ by
    linarith [Real.log_le_sub_one_of_pos (ht_pos i)]
  have heq := simplexObj_sub_simplexOptimizer_eq hβ hJ hgrid hr_pos hr_sum
  suffices hdrop : dropConst β J * epsTilde ^ 2 ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i)) by
    have hneg : (1 / (K : ℝ)) * ∑ i : Fin K,
        (Real.log (r i.succ / rHat i.succ) - (r i.succ / rHat i.succ - 1)) =
        -((1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i))) := by
      dsimp [t]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hneg' : -(1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i)) =
        -((1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i))) := by ring
    linarith
  have hsingle : (1 / (K : ℝ)) * ((t i₀ - 1) - Real.log (t i₀)) ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀)
  have hdiff_eq : rHat i₀.succ * |t i₀ - 1| = |r i₀.succ - rHat i₀.succ| := by
    have hid : rHat i₀.succ * (t i₀ - 1) = r i₀.succ - rHat i₀.succ := by
      dsimp [t]; field_simp [(hrHat_succ i₀).1.ne']
    rw [← hid, abs_mul, abs_of_pos (hrHat_succ i₀).1]
  by_cases hti₀ : t i₀ ≤ 2
  · have hq := log_sub_self_add_one_le_quad (ht_pos i₀) hti₀
    have h1 : (a ^ 2 / 4) * epsTilde ^ 2 ≤ (1 / (K : ℝ)) * ((t i₀ - 1) ^ 2 / 4) := by
      have hstep1 : a * epsTilde ≤ (1 / (K : ℝ)) * |t i₀ - 1| := by
        have hm1 := mul_le_mul_of_nonneg_left hj₀.le ha_pos.le
        have hm2 := mul_le_mul_of_nonneg_right ha_mul_rHat (abs_nonneg (t i₀ - 1))
        rw [← hdiff_eq] at hm1
        linarith
      have hstep2 : a ^ 2 * epsTilde ^ 2 ≤ (1 / (K : ℝ)) ^ 2 * (t i₀ - 1) ^ 2 := by
        have hp := pow_le_pow_left₀ (by positivity) hstep1 2
        simpa only [mul_pow, sq_abs] using hp
      have hK_le_sq : (1 / (K : ℝ)) ^ 2 ≤ 1 / (K : ℝ) := by
        have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hdiv1 : 1 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr h1K
        nlinarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
      nlinarith [sq_nonneg (t i₀ - 1)]
    have h2' : (1 / (K : ℝ)) * ((t i₀ - 1) ^ 2 / 4) ≤
        (1 / (K : ℝ)) * ((t i₀ - 1) - Real.log (t i₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdrop_const : dropConst β J ≤ a ^ 2 / 4 := min_le_left _ _
    have h3 := mul_le_mul_of_nonneg_right hdrop_const (sq_nonneg epsTilde)
    linarith
  · push Not at hti₀
    have hl := log_sub_self_add_one_le_lin hti₀.le
    have h1 : (a / 4) * epsTilde ≤ (1 / (K : ℝ)) * ((t i₀ - 1) / 4) := by
      have habs_eq : |t i₀ - 1| = t i₀ - 1 := abs_of_pos (by linarith)
      have hm1 := mul_le_mul_of_nonneg_left hj₀.le ha_pos.le
      have hm2 := mul_le_mul_of_nonneg_right ha_mul_rHat (by linarith : 0 ≤ t i₀ - 1)
      rw [← hdiff_eq, habs_eq] at hm1
      linarith
    have h2' : (1 / (K : ℝ)) * ((t i₀ - 1) / 4) ≤
        (1 / (K : ℝ)) * ((t i₀ - 1) - Real.log (t i₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdrop_const : dropConst β J ≤ a / 16 := min_le_right _ _
    have hε_sq_le : epsTilde ^ 2 ≤ epsTilde := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right hdrop_const (sq_nonneg epsTilde)
    have h4 : (a / 16) * epsTilde ^ 2 ≤ (a / 4) * epsTilde := by nlinarith
    linarith

private theorem simplexObj_sub_max_le_of_zero {β J epsTilde : ℝ}
    (hβ : 0 < β) (hJ : 1 < J) (hepsTilde : 0 < epsTilde)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0)
    {r : Fin (K + 1) → ℝ} (hr0 : 0 ≤ r 0) (hr_pos : ∀ i : Fin K, 0 < r i.succ)
    (hr_sum : ∑ j : Fin (K + 1), r j = 1)
    (hj₀ : epsTilde < |r 0 - simplexOptimizer β J K lamTilde 0|) :
    simplexObj β J K lamTilde r ≤
      simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
        dropConst β J * epsTilde ^ 2 := by
  have hK : 0 < K := hgrid.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  let rHat := simplexOptimizer β J K lamTilde
  have hrHat_succ : ∀ i : Fin K,
      0 < rHat i.succ ∧ rHat i.succ ≤ ((K : ℝ) * β * (J + J⁻¹ - 2))⁻¹ := fun i ↦
    simplexOptimizer_succ_pos_and_le hβ hJ hgrid i
  have hrHat_sum_split : rHat 0 + ∑ i : Fin K, rHat i.succ = 1 := by
    rw [← Fin.sum_univ_succ]; exact sum_simplexOptimizer β J K lamTilde
  have hrHat_sum_le : ∑ i : Fin K, rHat i.succ ≤ 1 := by linarith [hrHat0]
  have hr_sum_split : r 0 + ∑ i : Fin K, r i.succ = 1 := by rwa [← Fin.sum_univ_succ]
  have hepsTilde_lt_one : epsTilde < 1 := by
    have hnonneg : 0 ≤ ∑ i : Fin K, r i.succ := Finset.sum_nonneg fun i _ ↦ (hr_pos i).le
    have hnonnegHat : 0 ≤ ∑ i : Fin K, rHat i.succ :=
      Finset.sum_nonneg fun i _ ↦ (hrHat_succ i).1.le
    have hr0_le : r 0 ≤ 1 := by linarith
    have hrHat0_le : rHat 0 ≤ 1 := by linarith
    have hdiff_le : |r 0 - rHat 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h2 : 2 < J + J⁻¹ := two_lt_add_inv hJ
  let a : ℝ := β * (J + J⁻¹ - 2)
  have ha_pos : 0 < a := mul_pos hβ (sub_pos.mpr h2)
  have ha_mul_rHat : ∀ i : Fin K, a * rHat i.succ ≤ 1 / (K : ℝ) := fun i ↦ by
    calc a * rHat i.succ ≤ a * ((K : ℝ) * a)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
          simpa [a, mul_assoc, mul_left_comm] using (hrHat_succ i).2
      _ = 1 / (K : ℝ) := by field_simp [a, ha_pos.ne', hK_ne]
  let t : Fin K → ℝ := fun i ↦ r i.succ / rHat i.succ
  have ht_pos : ∀ i : Fin K, 0 < t i := fun i ↦ div_pos (hr_pos i) (hrHat_succ i).1
  have hterm_nonneg : ∀ i : Fin K, 0 ≤ (t i - 1) - Real.log (t i) := fun i ↦ by
    linarith [Real.log_le_sub_one_of_pos (ht_pos i)]
  have heq := simplexObj_sub_simplexOptimizer_eq hβ hJ hgrid hr_pos hr_sum
  suffices hdrop : dropConst β J * epsTilde ^ 2 ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i)) by
    have hneg : (1 / (K : ℝ)) * ∑ i : Fin K,
        (Real.log (r i.succ / rHat i.succ) - (r i.succ / rHat i.succ - 1)) =
        -((1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i))) := by
      dsimp [t]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hneg' : -(1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i)) =
        -((1 / (K : ℝ)) * ∑ i : Fin K, ((t i - 1) - Real.log (t i))) := by ring
    linarith
  have hsum_diff : ∑ i : Fin K, (r i.succ - rHat i.succ) = -(r 0 - rHat 0) := by
    linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := fun i : Fin K ↦ r i.succ)
      (g := fun i : Fin K ↦ rHat i.succ)]
  have hcs_all : epsTilde ^ 2 ≤ ∑ i : Fin K, rHat i.succ * (t i - 1) ^ 2 := by
    have h1 : epsTilde ^ 2 < (∑ i : Fin K, (r i.succ - rHat i.succ)) ^ 2 := by
      have habs : |∑ i : Fin K, (r i.succ - rHat i.succ)| = |r 0 - rHat 0| := by
        rw [hsum_diff, abs_neg]
      nlinarith [sq_abs (∑ i : Fin K, (r i.succ - rHat i.succ))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun i ↦ Real.sqrt (rHat i.succ))
      (fun i ↦ Real.sqrt (rHat i.succ) * (t i - 1))
    have hrew1 : ∑ i : Fin K, Real.sqrt (rHat i.succ) *
        (Real.sqrt (rHat i.succ) * (t i - 1)) =
        ∑ i : Fin K, (r i.succ - rHat i.succ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (rHat i.succ) * Real.sqrt (rHat i.succ) = rHat i.succ :=
        Real.mul_self_sqrt (hrHat_succ i).1.le
      have ht_mul : rHat i.succ * (t i - 1) = r i.succ - rHat i.succ := by
        dsimp [t]; field_simp [(hrHat_succ i).1.ne']
      calc Real.sqrt (rHat i.succ) * (Real.sqrt (rHat i.succ) * (t i - 1))
          = (Real.sqrt (rHat i.succ) * Real.sqrt (rHat i.succ)) * (t i - 1) := by ring
        _ = rHat i.succ * (t i - 1) := by rw [hsq]
        _ = r i.succ - rHat i.succ := ht_mul
    have hrew2 : ∑ i : Fin K, Real.sqrt (rHat i.succ) ^ 2 = ∑ i : Fin K, rHat i.succ :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hrHat_succ i).1.le
    have hrew3 : ∑ i : Fin K, (Real.sqrt (rHat i.succ) * (t i - 1)) ^ 2 =
        ∑ i : Fin K, rHat i.succ * (t i - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hrHat_succ i).1.le]
    rw [hrew1, hrew2, hrew3] at hcs
    have hnonneg3 : 0 ≤ ∑ i : Fin K, rHat i.succ * (t i - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hrHat_succ i).1.le (sq_nonneg _)
    have hmul_le : (∑ i : Fin K, rHat i.succ) * (∑ i : Fin K, rHat i.succ * (t i - 1) ^ 2) ≤
        1 * (∑ i : Fin K, rHat i.succ * (t i - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hrHat_sum_le hnonneg3
    linarith
  let S₁ : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ t i ≤ 2)
  let S₂ : Finset (Fin K) := Finset.univ.filter (fun i : Fin K ↦ ¬t i ≤ 2)
  have hsplit_sum : ∀ f : Fin K → ℝ,
      ∑ i : Fin K, f i = ∑ i ∈ S₁, f i + ∑ i ∈ S₂, f i := fun f ↦
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K ↦ t i ≤ 2) f).symm
  by_cases hS₁ : epsTilde ^ 2 / 2 ≤ ∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2
  · have hS₁_drop : (a / 4) * ∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2 ≤
        (1 / (K : ℝ)) * ∑ i ∈ S₁, ((t i - 1) - Real.log (t i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hti : t i ≤ 2 := (Finset.mem_filter.mp hi).2
      have hq := log_sub_self_add_one_le_quad (ht_pos i) hti
      have h1 : (a / 4) * (rHat i.succ * (t i - 1) ^ 2) ≤
          (1 / (K : ℝ)) * ((t i - 1) ^ 2 / 4) := by
        have := mul_le_mul_of_nonneg_right (ha_mul_rHat i) (sq_nonneg (t i - 1))
        linarith
      have h2' : (1 / (K : ℝ)) * ((t i - 1) ^ 2 / 4) ≤
          (1 / (K : ℝ)) * ((t i - 1) - Real.log (t i)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hS₂_nonneg : 0 ≤ (1 / (K : ℝ)) * ∑ i ∈ S₂, ((t i - 1) - Real.log (t i)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
    have hdrop_const : dropConst β J ≤ a / 8 := by
      unfold dropConst
      exact (min_le_right _ _).trans (by dsimp [a]; linarith)
    have hε_nonneg : 0 ≤ epsTilde ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hdrop_const hε_nonneg
    have h2' : (a / 8) * epsTilde ^ 2 ≤ (a / 4) * ∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2 := by
      nlinarith
    rw [hsplit_sum (fun i ↦ (t i - 1) - Real.log (t i)), mul_add]
    linarith
  · push Not at hS₁
    have hS₁_sum_le : ∑ i ∈ S₁, rHat i.succ ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hrHat_succ i).1.le).trans hrHat_sum_le
    have hcs₁ := Finset.sum_mul_sq_le_sq_mul_sq S₁
      (fun i ↦ Real.sqrt (rHat i.succ))
      (fun i ↦ Real.sqrt (rHat i.succ) * |t i - 1|)
    have hrew1 : ∑ i ∈ S₁, Real.sqrt (rHat i.succ) *
        (Real.sqrt (rHat i.succ) * |t i - 1|) =
        ∑ i ∈ S₁, |r i.succ - rHat i.succ| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (rHat i.succ) * Real.sqrt (rHat i.succ) = rHat i.succ :=
        Real.mul_self_sqrt (hrHat_succ i).1.le
      have ht_mul : rHat i.succ * |t i - 1| = |r i.succ - rHat i.succ| := by
        have hid : rHat i.succ * (t i - 1) = r i.succ - rHat i.succ := by
          dsimp [t]; field_simp [(hrHat_succ i).1.ne']
        rw [← hid, abs_mul, abs_of_pos (hrHat_succ i).1]
      calc Real.sqrt (rHat i.succ) * (Real.sqrt (rHat i.succ) * |t i - 1|)
          = (Real.sqrt (rHat i.succ) * Real.sqrt (rHat i.succ)) * |t i - 1| := by ring
        _ = rHat i.succ * |t i - 1| := by rw [hsq]
        _ = |r i.succ - rHat i.succ| := ht_mul
    have hrew2 : ∑ i ∈ S₁, Real.sqrt (rHat i.succ) ^ 2 = ∑ i ∈ S₁, rHat i.succ :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hrHat_succ i).1.le
    have hrew3 : ∑ i ∈ S₁, (Real.sqrt (rHat i.succ) * |t i - 1|) ^ 2 =
        ∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hrHat_succ i).1.le, sq_abs]
    rw [hrew1, hrew2, hrew3] at hcs₁
    have hnonneg3 : 0 ≤ ∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hrHat_succ i).1.le (sq_nonneg _)
    have hS₁_l1_sq : (∑ i ∈ S₁, |r i.succ - rHat i.succ|) ^ 2 ≤ ((3 / 4) * epsTilde) ^ 2 := by
      have hmul_le : (∑ i ∈ S₁, rHat i.succ) * (∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2) ≤
          1 * (∑ i ∈ S₁, rHat i.succ * (t i - 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hS₁_sum_le hnonneg3
      nlinarith [sq_pos_of_pos hepsTilde]
    have hS₁_l1 : ∑ i ∈ S₁, |r i.succ - rHat i.succ| ≤ (3 / 4) * epsTilde := by
      have hnonneg_l1 : 0 ≤ ∑ i ∈ S₁, |r i.succ - rHat i.succ| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith
    have h_tri : epsTilde ≤
        ∑ i ∈ S₁, |r i.succ - rHat i.succ| + ∑ i ∈ S₂, |r i.succ - rHat i.succ| := by
      have habs : epsTilde ≤ |∑ i : Fin K, (r i.succ - rHat i.succ)| := by
        rw [hsum_diff, abs_neg]; exact hj₀.le
      have hsum_abs := Finset.abs_sum_le_sum_abs (fun i : Fin K ↦ r i.succ - rHat i.succ)
        Finset.univ
      rw [hsplit_sum (fun i ↦ |r i.succ - rHat i.succ|)] at hsum_abs
      linarith
    have hS₂_l1 : (1 / 4) * epsTilde ≤ ∑ i ∈ S₂, rHat i.succ * (t i - 1) := by
      have heq_S₂ : ∑ i ∈ S₂, |r i.succ - rHat i.succ| = ∑ i ∈ S₂, rHat i.succ * (t i - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hti : 2 < t i := lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hid : r i.succ - rHat i.succ = rHat i.succ * (t i - 1) := by
          dsimp [t]; field_simp [(hrHat_succ i).1.ne']
        rw [hid, abs_of_pos (mul_pos (hrHat_succ i).1 (by linarith))]
      linarith
    have hS₂_drop : (a / 4) * ∑ i ∈ S₂, rHat i.succ * (t i - 1) ≤
        (1 / (K : ℝ)) * ∑ i ∈ S₂, ((t i - 1) - Real.log (t i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hti : 2 < t i := lt_of_not_ge (Finset.mem_filter.mp hi).2
      have hl := log_sub_self_add_one_le_lin hti.le
      have h1 : (a / 4) * (rHat i.succ * (t i - 1)) ≤ (1 / (K : ℝ)) * ((t i - 1) / 4) := by
        have := mul_le_mul_of_nonneg_right (ha_mul_rHat i) (by linarith : 0 ≤ t i - 1)
        linarith
      have h2' : (1 / (K : ℝ)) * ((t i - 1) / 4) ≤
          (1 / (K : ℝ)) * ((t i - 1) - Real.log (t i)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hS₁_nonneg : 0 ≤ (1 / (K : ℝ)) * ∑ i ∈ S₁, ((t i - 1) - Real.log (t i)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hterm_nonneg i)
    have hdrop_const : dropConst β J ≤ a / 16 := min_le_right _ _
    have hε_sq_le : epsTilde ^ 2 ≤ epsTilde := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hdrop_const (sq_nonneg epsTilde)
    have h2' : (a / 16) * epsTilde ^ 2 ≤ (a / 4) * ∑ i ∈ S₂, rHat i.succ * (t i - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hS₂_l1 (by positivity : 0 ≤ a / 4)
      have hlin : (a / 16) * epsTilde ^ 2 ≤ (a / 4) * ((1 / 4) * epsTilde) := by
        have hid : (a / 4) * ((1 / 4) * epsTilde) = (a / 16) * epsTilde := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
      linarith
    rw [hsplit_sum (fun i ↦ (t i - 1) - Real.log (t i)), mul_add]
    linarith

/-- **Quantitative quadratic drop outside the `ℓ^∞` optimizer neighborhood
(`Lemma \label{lem:open}`, Appendix A)**: if `r` lies in the `K`-simplex
(`0 ≤ r 0`, `0 < r i.succ`, `∑ j, r j = 1`) and `epsTilde < |r j₀ - rHat j₀|` for some
`j₀ : Fin (K + 1)`, then
`simplexObj β J K lamTilde r ≤ simplexObj β J K lamTilde rHat - dropConst β J * epsTilde ^ 2`. -/
theorem simplexObj_sub_max_le {β J epsTilde : ℝ}
    (hβ : 0 < β) (hJ : 1 < J) (hepsTilde : 0 < epsTilde)
    {K : ℕ} {lamTilde : Fin (K + 1) → ℝ} (hgrid : IsSemicircleQuantileGrid K lamTilde)
    (hrHat0 : 0 < simplexOptimizer β J K lamTilde 0)
    {r : Fin (K + 1) → ℝ} (hr0 : 0 ≤ r 0) (hr_pos : ∀ i : Fin K, 0 < r i.succ)
    (hr_sum : ∑ j : Fin (K + 1), r j = 1)
    (hout : ∃ j₀ : Fin (K + 1), epsTilde < |r j₀ - simplexOptimizer β J K lamTilde j₀|) :
    simplexObj β J K lamTilde r ≤
      simplexObj β J K lamTilde (simplexOptimizer β J K lamTilde) -
        dropConst β J * epsTilde ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := hout
  revert hj₀
  refine Fin.cases ?_ (fun i₀ ↦ ?_) j₀
  · exact simplexObj_sub_max_le_of_zero hβ hJ hepsTilde hgrid hrHat0 hr0 hr_pos hr_sum
  · exact simplexObj_sub_max_le_of_succ hβ hJ hepsTilde hgrid hrHat0 hr0 hr_pos hr_sum i₀

end QuantitativeQuadraticDrop

end Papers.arxiv_2511_18439
