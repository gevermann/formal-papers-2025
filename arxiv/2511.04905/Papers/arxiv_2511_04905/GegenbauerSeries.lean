module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Papers.arxiv_2511_04905.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gegenbauer Generating Series and Lemma 2.1 for Seasonal Fractional Increments

Section 2.4 of `arXiv:2511.04905` (L438–482): seasonal frequency sets $\mathcal{M}_j$ and
$\mathcal{M}$, generalized Gegenbauer coefficients $C_n^{(d)}(u)$ with their Pochhammer/Gamma
formulas and generating series, Lemma 2.1 (`frac_incr_2`) on fractional seasonal operator
factorization and convolution coefficients $G^+_{k^*}, G^-_{k^*}$, Definition `def_fract_Pryrist`
(`fmIncrement`), and disk $L^2([-\pi, \pi])$ Fourier/Parseval properties of the radial series.
Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix
open scoped ComplexOrder InnerProductSpace Nat ProbabilityTheory Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Seasonal Frequency Sets and Fractional Orders -/
section SeasonalFrequencies
variable {r : ℕ}

/-- Seasonal frequency set $\mathcal{M}_s = \{2\pi k / s : k = 0, \dots, \lfloor s/2 \rfloor\}$. -/
noncomputable def seasonalFreqSet (s : ℕ) : Finset ℝ :=
  (Finset.range (s / 2 + 1)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / (s : ℝ))
lemma seasonalFreqSet_def (s : ℕ) : seasonalFreqSet s =
    (Finset.range (s / 2 + 1)).image (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / (s : ℝ)) := by rfl
@[simp] lemma mem_seasonalFreqSet_iff (s : ℕ) (ν : ℝ) :
    ν ∈ seasonalFreqSet s ↔ ∃ k ≤ s / 2, 2 * Real.pi * (k : ℝ) / (s : ℝ) = ν := by
  simp [seasonalFreqSet_def]
lemma zero_mem_seasonalFreqSet (s : ℕ) : (0 : ℝ) ∈ seasonalFreqSet s :=
  (mem_seasonalFreqSet_iff s 0).mpr ⟨0, Nat.zero_le _, by simp⟩
lemma seasonalFreqSet_one : seasonalFreqSet 1 = {0} := by
  ext ν; simp [mem_seasonalFreqSet_iff, eq_comm]
lemma seasonalFreqSet_two : seasonalFreqSet 2 = {0, Real.pi} := by
  ext ν; simp only [mem_seasonalFreqSet_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨k, hk, h⟩ ↦ by
      have : k ≤ 1 := by omega
      interval_cases k <;> [left; right] <;> [simpa using h.symm; (rw [← h]; norm_num)],
    fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨0, by omega, by simp⟩;
      exact ⟨1, by omega, by norm_num⟩]⟩
lemma pi_mem_seasonalFreqSet_iff {s : ℕ} (hs : 0 < s) : Real.pi ∈ seasonalFreqSet s ↔ Even s := by
  rw [mem_seasonalFreqSet_iff]; refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have h1 := congrArg (· * (s : ℝ)) hk
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')] at h1
    have : 2 * k = s := by
      exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero (by linarith) : 2 * (k : ℝ) = s)
    exact ⟨k, by omega⟩
  · subst hm; have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact ⟨m, by omega, by push_cast; field_simp [hm0]; ring⟩
lemma mem_seasonalFreqSet_mem_Icc {s : ℕ} (hs : 0 < s) {ν : ℝ} (hν : ν ∈ seasonalFreqSet s) :
    ν ∈ Set.Icc (0 : ℝ) Real.pi := by
  obtain ⟨k, hk, rfl⟩ := (mem_seasonalFreqSet_iff s ν).mp hν
  have : 2 * (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 * k ≤ s by omega)
  exact ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr (by nlinarith [Real.pi_pos])⟩

/-- Union of seasonal frequency sets $\mathcal{M} = \bigcup_{j=0}^r \mathcal{M}_{s_j}$. -/
noncomputable def seasonalFreqUnion (s : Fin (r + 1) → ℕ) : Finset ℝ :=
  Finset.univ.biUnion (fun j : Fin (r + 1) ↦ seasonalFreqSet (s j))
lemma seasonalFreqUnion_def (s : Fin (r + 1) → ℕ) : seasonalFreqUnion s =
    Finset.univ.biUnion (fun j : Fin (r + 1) ↦ seasonalFreqSet (s j)) := by rfl
@[simp] lemma mem_seasonalFreqUnion_iff (s : Fin (r + 1) → ℕ) (ν : ℝ) :
    ν ∈ seasonalFreqUnion s ↔ ∃ j : Fin (r + 1), ν ∈ seasonalFreqSet (s j) := by
  simp [seasonalFreqUnion_def]
lemma zero_mem_seasonalFreqUnion (s : Fin (r + 1) → ℕ) : (0 : ℝ) ∈ seasonalFreqUnion s :=
  (mem_seasonalFreqUnion_iff s 0).mpr ⟨0, zero_mem_seasonalFreqSet (s 0)⟩
lemma mem_seasonalFreqUnion_mem_Icc {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    {ν : ℝ} (hν : ν ∈ seasonalFreqUnion s) : ν ∈ Set.Icc (0 : ℝ) Real.pi :=
  let ⟨j, hj⟩ := (mem_seasonalFreqUnion_iff s ν).mp hν; mem_seasonalFreqSet_mem_Icc (hs j) hj

/-- Combined fractional order $D_\nu = \sum_{j=0}^r D_j \mathbf{1}\{\nu \in \mathcal{M}_j\}$. -/
noncomputable def combinedFracOrder (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) : ℝ :=
  ∑ j : Fin (r + 1), if ν ∈ seasonalFreqSet (s j) then D j else 0
lemma combinedFracOrder_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) :
    combinedFracOrder s D ν = ∑ j, if ν ∈ seasonalFreqSet (s j) then D j else 0 := by rfl
lemma combinedFracOrder_zero (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    combinedFracOrder s D 0 = ∑ j : Fin (r + 1), D j :=
  Finset.sum_congr rfl fun _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (zero_mem_seasonalFreqSet _) h
lemma combinedFracOrder_neg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) :
    combinedFracOrder s (-D) ν = -combinedFracOrder s D ν := by
  rw [combinedFracOrder_def, combinedFracOrder_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
@[simp] lemma combinedFracOrder_zero_order (s : Fin (r + 1) → ℕ) (ν : ℝ) :
    combinedFracOrder s 0 ν = 0 := by simp [combinedFracOrder_def]

/-- Adjusted order $\widetilde{D}_\nu = D_\nu / 2$ for $\nu \in \{0, \pi\}$, else $D_\nu$. -/
noncomputable def adjustedFracOrder (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) : ℝ :=
  if ν = 0 ∨ ν = Real.pi then combinedFracOrder s D ν / 2 else combinedFracOrder s D ν
lemma adjustedFracOrder_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) :
    adjustedFracOrder s D ν =
      if ν = 0 ∨ ν = Real.pi then combinedFracOrder s D ν / 2 else combinedFracOrder s D ν := by rfl
@[simp] lemma adjustedFracOrder_zero_freq (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    adjustedFracOrder s D 0 = combinedFracOrder s D 0 / 2 := by simp [adjustedFracOrder_def]
@[simp] lemma adjustedFracOrder_pi_freq (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    adjustedFracOrder s D Real.pi = combinedFracOrder s D Real.pi / 2 := by
  simp [adjustedFracOrder_def]
lemma adjustedFracOrder_neg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ν : ℝ) :
    adjustedFracOrder s (-D) ν = -adjustedFracOrder s D ν := by
  rw [adjustedFracOrder_def, adjustedFracOrder_def, combinedFracOrder_neg]; split_ifs <;> ring
@[simp] lemma adjustedFracOrder_zero_order (s : Fin (r + 1) → ℕ) (ν : ℝ) :
    adjustedFracOrder s 0 ν = 0 := by simp [adjustedFracOrder_def]
end SeasonalFrequencies

/-! ### Section 2: Generalized Gegenbauer Coefficients and Generating Functions -/
section GegenbauerGenerating

/-- Generalized Gegenbauer coefficient $C_n^{(d)}(u)$ evaluated at $u \in \mathbb{R}$. -/
noncomputable def gegenbauerCoeff (d u : ℝ) (n : ℕ) : ℝ := (Polynomial.gegenbauerPoly ℝ d n).eval u
lemma gegenbauerCoeff_def (d u : ℝ) (n : ℕ) :
    gegenbauerCoeff d u n = (Polynomial.gegenbauerPoly ℝ d n).eval u := by rfl
@[simp] lemma gegenbauerCoeff_zero (d u : ℝ) : gegenbauerCoeff d u 0 = 1 := by
  simp [gegenbauerCoeff_def]
@[simp] lemma gegenbauerCoeff_one (d u : ℝ) : gegenbauerCoeff d u 1 = 2 * d * u := by
  simp [gegenbauerCoeff_def]
@[simp] lemma gegenbauerCoeff_zero_param_succ (u : ℝ) (n : ℕ) :
    gegenbauerCoeff 0 u (n + 1) = 0 := by
  simp [gegenbauerCoeff_def, Polynomial.gegenbauerPoly_zero_param_succ]
lemma gegenbauerCoeff_recurrence (d u : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * gegenbauerCoeff d u (n + 2) = 2 * ((n : ℝ) + 1 + d) * u *
      gegenbauerCoeff d u (n + 1) - ((n : ℝ) + 2 * d) * gegenbauerCoeff d u n := by
  have h := Polynomial.eval_gegenbauerPoly_recurrence ℝ d n u
  simp only [← gegenbauerCoeff_def] at h; linarith
lemma gegenbauerCoeff_eval_cos (d θ : ℝ) (n : ℕ) :
    gegenbauerCoeff d (Real.cos θ) n = ∑ k ∈ Finset.range (n + 1),
      Ring.choose ((k : ℝ) + d - 1) k * Ring.choose (((n - k : ℕ) : ℝ) + d - 1) (n - k) *
        Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ) := Polynomial.gegenbauerPoly_eval_cos_eq_sum d n θ
lemma gegenbauerCoeff_eval_one (d : ℝ) (n : ℕ) :
    gegenbauerCoeff d 1 n = Ring.choose ((n : ℝ) + 2 * d - 1) n :=
  Polynomial.eval_one_gegenbauerPoly ℝ d n
lemma abs_gegenbauerCoeff_cos_le {d : ℝ} (hd : 0 < d) (θ : ℝ) (n : ℕ) :
    |gegenbauerCoeff d (Real.cos θ) n| ≤ gegenbauerCoeff d 1 n :=
  Polynomial.abs_gegenbauerPoly_eval_cos_le hd n θ

/-- Explicit closed-form Pochhammer expansion of $C_n^{(d)}(u)$ for all $d, u \in \mathbb{R}$. -/
theorem gegenbauerCoeff_eq_sum_pochhammer (d u : ℝ) (n : ℕ) :
    gegenbauerCoeff d u n = ∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : ℝ) ^ k * (2 * u) ^ (n - 2 * k) * (ascPochhammer ℝ (n - k)).eval d /
        ((k ! : ℝ) * ((n - 2 * k)! : ℝ)) := by
  let T : ℕ → ℕ → ℝ := fun m k ↦ if 2 * k ≤ m then (-1 : ℝ) ^ k * (2 * u) ^ (m - 2 * k) *
    (ascPochhammer ℝ (m - k)).eval d / ((k ! : ℝ) * ((m - 2 * k)! : ℝ)) else 0
  have hterm : ∀ (m k : ℕ), ((m : ℝ) + 2) * T (m + 2) k +
      ((m : ℝ) + 2 * d) * (if k = 0 then 0 else T m (k - 1)) =
      2 * ((m : ℝ) + 1 + d) * u * T (m + 1) k := fun m k ↦ by
    by_cases hle : 2 * k ≤ m + 2
    · set p := m + 2 - 2 * k with hp_def
      set A := (-1 : ℝ) ^ k * (2 * u) ^ p * (ascPochhammer ℝ (m + 1 - k)).eval d /
        ((k ! : ℝ) * (p ! : ℝ))
      have ht2 : T (m + 2) k = (d + ((m + 1 - k : ℕ) : ℝ)) * A := by
        simp only [T, hle, ↓reduceIte, ← hp_def, show m + 2 - k = (m + 1 - k) + 1 by omega,
          ascPochhammer_succ_eval, A]; ring
      have ht1 : 2 * ((m : ℝ) + 1 + d) * u * T (m + 1) k = ((m : ℝ) + 1 + d) * (p : ℝ) * A := by
        rcases p with _ | p'; · simp [T, show ¬ 2 * k ≤ m + 1 by omega]
        · simp only [T, show 2 * k ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 2 * k = p' by omega,
            Nat.factorial_succ, Nat.cast_mul, pow_succ', A]
          field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
            Nat.cast_ne_zero.mpr p'.factorial_ne_zero]
      have ht0 : (if k = 0 then 0 else T m (k - 1)) = -(k : ℝ) * A := by
        rcases k with _ | k'; · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, T, show 2 * k' ≤ m by omega,
            show m - 2 * k' = p by omega, show m - k' = m + 1 - (k' + 1) by omega, pow_succ,
            Nat.factorial_succ, Nat.cast_mul, A]
          field_simp [Nat.cast_ne_zero.mpr k'.factorial_ne_zero,
            Nat.cast_ne_zero.mpr p.factorial_ne_zero]
      rw [ht2, ht1, ht0, show ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - (k : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, show (p : ℝ) = (m : ℝ) + 2 - 2 * (k : ℝ) by
        rw [hp_def, Nat.cast_sub hle]; push_cast; ring]; ring
    · rcases k with _ | k' <;> [omega;
        simp [T, hle, show ¬ 2 * (k' + 1) ≤ m + 1 by omega, show ¬ 2 * k' ≤ m by omega]]
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m / 2 + 1), T m k
  rw [show ∑ k ∈ Finset.range (n / 2 + 1), _ = S n from Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk; simp [T, show 2 * k ≤ n by omega]]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [S, T]
    | 1 => simp [S, T]; ring
    | m + 2 =>
      have hrec := gegenbauerCoeff_recurrence d u m
      rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
      apply mul_left_cancel₀ (by positivity : ((m : ℝ) + 2) ≠ 0); rw [hrec]
      set N := (m + 2) / 2 + 1
      have hpad : ∀ p ≤ m + 2, S p = ∑ k ∈ Finset.range N, T p k := fun p hp ↦
        Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
          rw [Finset.mem_range] at hk; simp [T, show ¬ 2 * k ≤ p by omega]
      have hsh : S m = ∑ k ∈ Finset.range N, if k = 0 then 0 else T m (k - 1) := by
        rw [show N = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ']; simp [S]
      rw [hpad (m + 2) le_rfl, hpad (m + 1) (by omega), hsh, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by linarith [hterm m k]

/-- Explicit Gamma-function formula for $C_n^{(d)}(u)$ for $d > 0$ (Sec. 2.4, L456). -/
theorem gegenbauerCoeff_eq_sum_gamma {d : ℝ} (hd : 0 < d) (u : ℝ) (n : ℕ) :
    gegenbauerCoeff d u n = ∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : ℝ) ^ k * (2 * u) ^ (n - 2 * k) * Real.Gamma (d - (k : ℝ) + (n : ℝ)) /
        ((k ! : ℝ) * ((n - 2 * k)! : ℝ) * Real.Gamma d) := by
  rw [gegenbauerCoeff_eq_sum_pochhammer]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [← Real.Gamma_add_nat_div_Gamma_eq d (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
    (n := n - k), Nat.cast_sub (by omega : k ≤ n),
    show d + ((n : ℝ) - (k : ℝ)) = d - (k : ℝ) + (n : ℝ) by ring]; ring

/-- Formal Gegenbauer generating series $\sum_{n=0}^{\infty} C_n^{(d)}(u) X^n \in \mathbb{R}⟦X⟧$. -/
noncomputable def gegenbauerSeries (d u : ℝ) : PowerSeries ℝ := PowerSeries.mk (gegenbauerCoeff d u)
lemma gegenbauerSeries_def (d u : ℝ) :
    gegenbauerSeries d u = PowerSeries.mk (gegenbauerCoeff d u) := by rfl
@[simp] lemma coeff_gegenbauerSeries (d u : ℝ) (n : ℕ) :
    PowerSeries.coeff n (gegenbauerSeries d u) = gegenbauerCoeff d u n := by
  simp [gegenbauerSeries_def]
lemma gegenbauerSeries_zero (u : ℝ) : gegenbauerSeries 0 u = 1 := by
  ext n; cases n <;> simp [PowerSeries.coeff_one]

private lemma coeff_ode_lhs_rhs (d u : ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.C (2 * u) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative f) = PowerSeries.coeff (n + 1) f * ((n : ℝ) + 1) -
        2 * u * (if n = 0 then 0 else PowerSeries.coeff n f * (n : ℝ)) +
        (if 2 ≤ n then PowerSeries.coeff (n - 1) f * ((n - 1 : ℕ) : ℝ) else 0) ∧
    PowerSeries.coeff n (PowerSeries.C (2 * d) * (PowerSeries.C u - PowerSeries.X) * f) =
      2 * d * (u * PowerSeries.coeff n f - if n = 0 then 0 else PowerSeries.coeff (n - 1) f) := by
  have hX : ∀ g : PowerSeries ℝ, PowerSeries.coeff n (PowerSeries.X * g) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) g := fun g ↦ by
    rw [mul_comm, ← pow_one (PowerSeries.X : PowerSeries ℝ), PowerSeries.coeff_mul_X_pow' (n := 1)]
    rcases n with _ | k <;> simp
  refine ⟨?_, by rw [mul_assoc (PowerSeries.C (2 * d)), PowerSeries.coeff_C_mul, sub_mul, map_sub,
    PowerSeries.coeff_C_mul, hX]⟩
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc (PowerSeries.C (2 * u)),
    PowerSeries.coeff_C_mul, hX, mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_derivative]
  rcases n with _ | _ | k <;> simp

/-- Formal ODE $(1 - 2u X + X^2) f'(X) = 2d(u - X) f(X)$ for $f(X) = \sum_n C_n^{(d)}(u) X^n$. -/
theorem gegenbauerSeries_ode (d u : ℝ) :
    (1 - PowerSeries.C (2 * u) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative (gegenbauerSeries d u) =
      PowerSeries.C (2 * d) * (PowerSeries.C u - PowerSeries.X) * gegenbauerSeries d u := by
  ext n; rw [(coeff_ode_lhs_rhs d u _ n).1, (coeff_ode_lhs_rhs d u _ n).2]
  simp only [coeff_gegenbauerSeries]; rcases n with _ | _ | k
  · simp
  · have := gegenbauerCoeff_recurrence d u 0; simp at this ⊢; linarith
  · have := gegenbauerCoeff_recurrence d u (k + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, show 2 ≤ k + 2 by omega,
      show k + 2 - 1 = k + 1 by omega]
    push_cast at this ⊢; linarith

/-- Addition formula:
$(\sum C_n^{(d_1)}(u) X^n)(\sum C_n^{(d_2)}(u) X^n) = \sum C_n^{(d_1+d_2)}(u) X^n$. -/
theorem gegenbauerSeries_mul_gegenbauerSeries (d₁ d₂ u : ℝ) :
    gegenbauerSeries d₁ u * gegenbauerSeries d₂ u = gegenbauerSeries (d₁ + d₂) u := by
  let h := gegenbauerSeries d₁ u * gegenbauerSeries d₂ u - gegenbauerSeries (d₁ + d₂) u
  have hode : (1 - PowerSeries.C (2 * u) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.derivative h =
      PowerSeries.C (2 * (d₁ + d₂)) * (PowerSeries.C u - PowerSeries.X) * h := by
    have hC : PowerSeries.C (2 * (d₁ + d₂)) = PowerSeries.C (2 * d₁) + PowerSeries.C (2 * d₂) := by
      rw [← map_add]; congr 1; ring
    dsimp only [h]; rw [map_sub, mul_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    linear_combination gegenbauerSeries d₂ u * gegenbauerSeries_ode d₁ u +
      gegenbauerSeries d₁ u * gegenbauerSeries_ode d₂ u - gegenbauerSeries_ode (d₁ + d₂) u -
      (PowerSeries.C u - PowerSeries.X) * (gegenbauerSeries d₁ u * gegenbauerSeries d₂ u) * hC
  refine sub_eq_zero.mp (PowerSeries.ext fun n ↦ ?_); rw [map_zero]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff]; simp
    · have heq := congrArg (PowerSeries.coeff m) hode
      rw [(coeff_ode_lhs_rhs (d₁ + d₂) u h m).1, (coeff_ode_lhs_rhs (d₁ + d₂) u h m).2,
        ih m (by omega)] at heq
      have h0 : (if m = 0 then (0 : ℝ) else 0 * (m : ℝ)) = 0 := by split_ifs <;> simp
      have h1 : (if 2 ≤ m then PowerSeries.coeff (m - 1) h * ((m - 1 : ℕ) : ℝ) else 0) = 0 := by
        split_ifs <;> [rw [ih _ (by omega), zero_mul]; rfl]
      have h2 : (if m = 0 then (0 : ℝ) else PowerSeries.coeff (m - 1) h) = 0 := by
        split_ifs <;> [rfl; exact ih _ (by omega)]
      rw [h0, h1, h2] at heq
      exact (mul_eq_zero.mp (show PowerSeries.coeff (m + 1) h * ((m : ℝ) + 1) = 0 by
        linarith)).resolve_right (by positivity)

/-- Formal inversion $(\sum C_n^{(d)}(u) X^n)(\sum C_n^{(-d)}(u) X^n) = 1$. -/
theorem gegenbauerSeries_mul_neg (d u : ℝ) :
    gegenbauerSeries d u * gegenbauerSeries (-d) u = 1 := by
  rw [gegenbauerSeries_mul_gegenbauerSeries, add_neg_cancel, gegenbauerSeries_zero]

private lemma one_sub_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
private lemma one_add_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + z).re := by
  simpa [sub_neg_eq_add] using one_sub_re_pos (w := -z) (by simpa using hz)
private lemma one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 :=
  fun h ↦ by have := one_sub_re_pos hw; simp [h] at this
private lemma norm_exp_I_mul_lt_one (ν : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.exp (Complex.I * (ν : ℂ)) * z‖ < 1 := by
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hz
lemma mul_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (c : ℂ) :
    (a * b) ^ c = a ^ c * b ^ c := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb0,
    Complex.log_mul ha0 hb0 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩,
    add_mul, Complex.exp_add]
private lemma cpow_sq_half {a : ℂ} (ha : 0 < a.re) (d : ℝ) :
    (a * a) ^ ((d / 2 : ℝ) : ℂ) = a ^ (d : ℂ) := by
  rw [mul_cpow_of_re_pos ha ha, ← Complex.cpow_add _ _ (fun h ↦ by simp [h] at ha),
    ← Complex.ofReal_add, add_halves]
lemma one_sub_two_cos_mul_add_sq_eq (ν : ℝ) (z : ℂ) :
    (1 - Complex.exp (Complex.I * (ν : ℂ)) * z) * (1 - Complex.exp (-Complex.I * (ν : ℂ)) * z) =
      1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2 := by
  have hcos : Complex.exp (Complex.I * (ν : ℂ)) + Complex.exp (-Complex.I * (ν : ℂ)) =
      2 * (Real.cos ν : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have hprod : Complex.exp (Complex.I * (ν : ℂ)) * Complex.exp (-Complex.I * (ν : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination -(z * hcos) + z ^ 2 * hprod
private lemma one_sub_two_cos_ne_zero (ν : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2 ≠ 0 := by
  rw [← one_sub_two_cos_mul_add_sq_eq]
  exact mul_ne_zero (one_sub_ne_zero (norm_exp_I_mul_lt_one ν hz))
    (one_sub_ne_zero (by simpa [mul_neg] using norm_exp_I_mul_lt_one (-ν) hz))

private lemma hasSum_one_sub_cpow_neg (d : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(Ring.choose ((n : ℝ) + d - 1) n : ℂ) * w ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (Ring.choose ((n : ℝ) + d - 1) n : ℂ) * w ^ n) ((1 - w) ^ (-d : ℂ)) := by
  have hfp := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (d : ℂ)
  have hball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hw
  have happ : ∀ n : ℕ, (FormalMultilinearSeries.ofScalars ℂ
      (fun k ↦ Ring.choose ((d : ℂ) + k - 1) k) n) (fun _ ↦ w) =
      (Ring.choose ((n : ℝ) + d - 1) n : ℂ) * w ^ n := fun n ↦ by
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    push_cast; rw [add_comm (d : ℂ)]
  have hs := hfp.hasSum hball; rw [zero_add, one_div, ← Complex.cpow_neg] at hs
  exact ⟨(FormalMultilinearSeries.summable_norm_apply _ (Metric.eball_subset_eball hfp.r_le
    hball)).congr fun n ↦ by rw [happ], hs.congr_fun fun n ↦ (happ n).symm⟩

private lemma sum_antidiag_choose_eq_gegenbauer (d ν : ℝ) (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1),
      ((Ring.choose ((k : ℝ) + d - 1) k : ℂ) * (Complex.exp (Complex.I * (ν : ℂ)) * z) ^ k) *
      ((Ring.choose (((n - k : ℕ) : ℝ) + d - 1) (n - k) : ℂ) *
        (Complex.exp (-Complex.I * (ν : ℂ)) * z) ^ (n - k)) =
      (gegenbauerCoeff d (Real.cos ν) n : ℂ) * z ^ n := by
  let a : ℕ → ℂ := fun k ↦ (Ring.choose ((k : ℝ) + d - 1) k : ℂ)
  let f : ℕ → ℂ := fun k ↦ a k * a (n - k) *
    Complex.exp (Complex.I * (ν : ℂ) * ((k : ℂ) - ((n - k : ℕ) : ℂ)))
  have hstep : ∑ k ∈ Finset.range (n + 1),
      (a k * (Complex.exp (Complex.I * (ν : ℂ)) * z) ^ k) *
      (a (n - k) * (Complex.exp (-Complex.I * (ν : ℂ)) * z) ^ (n - k)) =
      (∑ k ∈ Finset.range (n + 1), f k) * z ^ n := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he : Complex.exp ((k : ℂ) * (Complex.I * (ν : ℂ))) *
        Complex.exp (((n - k : ℕ) : ℂ) * (-Complex.I * (ν : ℂ))) =
        Complex.exp (Complex.I * (ν : ℂ) * ((k : ℂ) - ((n - k : ℕ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hp : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    dsimp only [f]; linear_combination a k * a (n - k) * (z ^ k * z ^ (n - k)) * he +
      a k * a (n - k) * Complex.exp (Complex.I * (ν : ℂ) * ((k : ℂ) - ((n - k : ℕ) : ℂ))) * hp
  change _ = _; rw [hstep]; congr 1; apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul]; conv_lhs => rhs; rw [← Finset.sum_range_reflect f (n + 1)]
  rw [← Finset.sum_add_distrib, gegenbauerCoeff_eval_cos, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have ha : ((n - k : ℕ) : ℂ) - (k : ℂ) = (((n : ℤ) - 2 * (k : ℤ)) : ℂ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcos : Complex.exp (Complex.I * (ν : ℂ) * ((k : ℂ) - ((n - k : ℕ) : ℂ))) +
      Complex.exp (Complex.I * (ν : ℂ) * (((n - k : ℕ) : ℂ) - (k : ℂ))) =
      2 * (Real.cos (((n : ℤ) - 2 * (k : ℤ)) * ν) : ℂ) := by
    rw [show (k : ℂ) - ((n - k : ℕ) : ℂ) = -(((n : ℤ) - 2 * (k : ℤ)) : ℂ) by rw [← ha]; ring, ha,
      Complex.ofReal_cos, Complex.cos, show Complex.I * (ν : ℂ) * (((n : ℤ) - 2 * (k : ℤ)) : ℂ) =
        ((((n : ℤ) - 2 * (k : ℤ)) * ν : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (ν : ℂ) * -(((n : ℤ) - 2 * (k : ℤ)) : ℂ) =
        -((((n : ℤ) - 2 * (k : ℤ)) * ν : ℝ) : ℂ) * Complex.I by push_cast; ring, add_comm]; ring_nf
  simp only [f, a, show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [mul_comm (a (n - k)) (a k), ← mul_add, hcos]; push_cast; ring

/-- Absolute convergence of $\sum C_n^{(d)}(\cos\nu) z^n$ on $\|z\| < 1$. -/
theorem summable_norm_gegenbauerCoeff_cos (d ν : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(gegenbauerCoeff d (Real.cos ν) n : ℂ) * z ^ n‖) :=
  (summable_norm_sum_mul_range_of_summable_norm (hasSum_one_sub_cpow_neg d
      (norm_exp_I_mul_lt_one ν hz)).1
    (hasSum_one_sub_cpow_neg d (by simpa [mul_neg] using norm_exp_I_mul_lt_one (-ν) hz)).1).congr
    fun n ↦ congrArg norm (sum_antidiag_choose_eq_gegenbauer d ν n z)

/-- Complex generating function
$\sum C_n^{(d)}(\cos\nu) z^n = (1 - 2\cos\nu\,z + z^2)^{-d}$ on $\|z\| < 1$. -/
theorem hasSum_gegenbauerCoeff_cos (d ν : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (gegenbauerCoeff d (Real.cos ν) n : ℂ) * z ^ n)
      ((1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (-d : ℂ)) := by
  have hw1 := norm_exp_I_mul_lt_one ν hz
  have hw2 : ‖Complex.exp (-Complex.I * (ν : ℂ)) * z‖ < 1 := by
    simpa [mul_neg] using norm_exp_I_mul_lt_one (-ν) hz
  have h1 := hasSum_one_sub_cpow_neg d hw1; have h2 := hasSum_one_sub_cpow_neg d hw2
  have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1.1 h2.1
  rw [h1.2.tsum_eq, h2.2.tsum_eq, ← mul_cpow_of_re_pos (one_sub_re_pos hw1) (one_sub_re_pos hw2),
    one_sub_two_cos_mul_add_sq_eq] at hc
  rw [← (tsum_congr fun n ↦ (sum_antidiag_choose_eq_gegenbauer d ν n z).symm).trans hc.symm]
  exact (summable_norm_gegenbauerCoeff_cos d ν hz).of_norm.hasSum

/-- Generating function identity for any $u \in [-1, 1]$ and $\|z\| < 1$. -/
theorem hasSum_gegenbauerCoeff_of_mem_Icc (d : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n : ℕ ↦ (gegenbauerCoeff d u n : ℂ) * z ^ n)
      ((1 - 2 * (u : ℂ) * z + z ^ 2) ^ (-d : ℂ)) := by
  simpa [Real.cos_arccos hu.1 hu.2] using hasSum_gegenbauerCoeff_cos d (Real.arccos u) hz
end GegenbauerGenerating

/-! ### Section 3: Fractional Convolution Coefficients and Lemma 2.1 (`frac_incr_2`) -/
section FractionalConvolutionAndFactorization
variable {r T : ℕ}

/-- Formal generating series $\sum_{m=0}^{\infty} G^+_{k^*}(m) X^m$. -/
noncomputable def fracGPlusSeries (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) : PowerSeries ℝ :=
  ∏ ν ∈ seasonalFreqUnion s, gegenbauerSeries (adjustedFracOrder s D ν) (Real.cos ν)
lemma fracGPlusSeries_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) : fracGPlusSeries s D =
    ∏ ν ∈ seasonalFreqUnion s, gegenbauerSeries (adjustedFracOrder s D ν) (Real.cos ν) := by rfl

/-- Formal generating series $\sum_{m=0}^{\infty} G^-_{k^*}(m) X^m$. -/
noncomputable def fracGMinusSeries (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) : PowerSeries ℝ :=
  ∏ ν ∈ seasonalFreqUnion s, gegenbauerSeries (-(adjustedFracOrder s D ν)) (Real.cos ν)
lemma fracGMinusSeries_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) : fracGMinusSeries s D =
    ∏ ν ∈ seasonalFreqUnion s, gegenbauerSeries (-(adjustedFracOrder s D ν)) (Real.cos ν) := by rfl
lemma fracGMinusSeries_eq_fracGPlusSeries_neg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    fracGMinusSeries s D = fracGPlusSeries s (-D) :=
  Finset.prod_congr rfl fun _ _ ↦ by rw [adjustedFracOrder_neg]

/-- Formal inversion $(\sum G^+_{k^*}(m) X^m)(\sum G^-_{k^*}(m) X^m) = 1$ (Lemma 2.1). -/
theorem fracGPlusSeries_mul_fracGMinusSeries (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    fracGPlusSeries s D * fracGMinusSeries s D = 1 := by
  rw [fracGPlusSeries_def, fracGMinusSeries_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ gegenbauerSeries_mul_neg _ _

/-- Convolution coefficients $G^+_{k^*}(m)$ (Sec. 2.4, eq. `Gegenbauer_GI+`, L475). -/
noncomputable def fracGPlus (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) : ℝ :=
  PowerSeries.coeff m (fracGPlusSeries s D)
lemma fracGPlus_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    fracGPlus s D m = PowerSeries.coeff m (fracGPlusSeries s D) := by rfl

/-- Inverse convolution coefficients $G^-_{k^*}(m)$ (Sec. 2.4, eq. `Gegenbauer_GI-`, L478). -/
noncomputable def fracGMinus (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) : ℝ :=
  PowerSeries.coeff m (fracGMinusSeries s D)
lemma fracGMinus_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    fracGMinus s D m = PowerSeries.coeff m (fracGMinusSeries s D) := by rfl
lemma fracGMinus_eq_fracGPlus_neg (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    fracGMinus s D m = fracGPlus s (-D) m := by
  rw [fracGMinus_def, fracGPlus_def, fracGMinusSeries_eq_fracGPlusSeries_neg]
@[simp] lemma fracGPlus_zero (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) : fracGPlus s D 0 = 1 := by
  rw [fracGPlus_def, PowerSeries.coeff_zero_eq_constantCoeff, fracGPlusSeries_def, map_prod]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_gegenbauerSeries, gegenbauerCoeff_zero]
@[simp] lemma fracGMinus_zero (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) :
    fracGMinus s D 0 = 1 := by rw [fracGMinus_eq_fracGPlus_neg, fracGPlus_zero]
lemma fracGPlus_zero_order (s : Fin (r + 1) → ℕ) (m : ℕ) :
    fracGPlus s 0 m = if m = 0 then 1 else 0 := by
  rw [fracGPlus_def, show fracGPlusSeries s 0 = 1 from Finset.prod_eq_one fun _ _ ↦ by
    rw [adjustedFracOrder_zero_order, gegenbauerSeries_zero], PowerSeries.coeff_one]
lemma fracGMinus_zero_order (s : Fin (r + 1) → ℕ) (m : ℕ) :
    fracGMinus s 0 m = if m = 0 then 1 else 0 := by
  rw [fracGMinus_eq_fracGPlus_neg, neg_zero, fracGPlus_zero_order]

/-- Discrete Cauchy convolution $\sum_{k=0}^m G^+_{k^*}(k) G^-_{k^*}(m - k) = \delta_{m,0}$. -/
theorem sum_fracGPlus_mul_fracGMinus (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), fracGPlus s D k * fracGMinus s D (m - k) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff m) (fracGPlusSeries_mul_fracGMinusSeries s D)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (fracGPlusSeries s D) *
      PowerSeries.coeff j (fracGMinusSeries s D))] at h
  simpa [fracGPlus_def, fracGMinus_def] using h

/-- Explicit multi-index convolution formula for $G^+_{k^*}(m)$ (eq. `Gegenbauer_GI+`, L475). -/
theorem fracGPlus_eq_sum_prod (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    fracGPlus s D m = ∑ n ∈ @Finset.finsuppAntidiag ℝ ℕ (Classical.decEq ℝ) _ _ _
        (seasonalFreqUnion s) m, ∏ ν ∈ seasonalFreqUnion s,
          gegenbauerCoeff (adjustedFracOrder s D ν) (Real.cos ν) (n ν) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  simpa [fracGPlus_def, fracGPlusSeries_def] using PowerSeries.coeff_prod
    (fun ν ↦ gegenbauerSeries (adjustedFracOrder s D ν) (Real.cos ν)) m (seasonalFreqUnion s)

/-- Explicit multi-index convolution formula for $G^-_{k^*}(m)$ (eq. `Gegenbauer_GI-`, L478). -/
theorem fracGMinus_eq_sum_prod (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (m : ℕ) :
    fracGMinus s D m = ∑ n ∈ @Finset.finsuppAntidiag ℝ ℕ (Classical.decEq ℝ) _ _ _
        (seasonalFreqUnion s) m, ∏ ν ∈ seasonalFreqUnion s,
          gegenbauerCoeff (-(adjustedFracOrder s D ν)) (Real.cos ν) (n ν) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  simpa [fracGMinus_def, fracGMinusSeries_def] using PowerSeries.coeff_prod
    (fun ν ↦ gegenbauerSeries (-(adjustedFracOrder s D ν)) (Real.cos ν)) m (seasonalFreqUnion s)

section Operators
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Fractional multiple (FM) increment $\chi_{\overline{1},\overline{s}}^{(R+D)}(\vec\xi(m))$
(Def. `def_fract_Pryrist`, L448). -/
noncomputable def fmIncrement (R s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (ξ : ℤ → Fin T → E) (m : ℤ) (p : Fin T) : E :=
  ∑' k : ℕ, (fracGMinus s D k : ℂ) • gmVecIncrement R s (fun _ ↦ 1) ξ (m - (k : ℤ)) p
lemma fmIncrement_def (R s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ξ : ℤ → Fin T → E) :
    fmIncrement R s D ξ = fun m p ↦
      ∑' k : ℕ, (fracGMinus s D k : ℂ) • gmVecIncrement R s (fun _ ↦ 1) ξ (m - (k : ℤ)) p := by rfl
@[simp] lemma fmIncrement_apply (R s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (ξ : ℤ → Fin T → E)
    (m : ℤ) (p : Fin T) : fmIncrement R s D ξ m p =
      ∑' k : ℕ, (fracGMinus s D k : ℂ) • gmVecIncrement R s (fun _ ↦ 1) ξ (m - (k : ℤ)) p := by rfl
/-- When the fractional order vector $D = 0$, the FM increment reduces to the integer GM
increment. -/
theorem fmIncrement_zero_order (R s : Fin (r + 1) → ℕ) (ξ : ℤ → Fin T → E) (m : ℤ) (p : Fin T) :
    fmIncrement R s 0 ξ m p = gmVecIncrement R s (fun _ ↦ 1) ξ m p := by
  rw [fmIncrement_apply, tsum_eq_single 0]; · simp
  · intro k hk; simp [fracGMinus_zero_order, hk]

/-- Causal moving-average filter $\sum_{k=0}^{\infty} G^+_{k^*}(k) Y(m - k)$. -/
noncomputable def fracCausalFilter (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (Y : ℤ → Fin T → E) (m : ℤ) (p : Fin T) : E :=
  ∑' k : ℕ, (fracGPlus s D k : ℂ) • Y (m - (k : ℤ)) p
lemma fracCausalFilter_def (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ) (Y : ℤ → Fin T → E) :
    fracCausalFilter s D Y = fun m p ↦ ∑' k : ℕ, (fracGPlus s D k : ℂ) • Y (m - (k : ℤ)) p := by rfl
@[simp] lemma fracCausalFilter_apply (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (Y : ℤ → Fin T → E) (m : ℤ) (p : Fin T) : fracCausalFilter s D Y m p =
      ∑' k : ℕ, (fracGPlus s D k : ℂ) • Y (m - (k : ℤ)) p := by rfl
end Operators

private lemma quad_zero (z : ℂ) : 1 - 2 * (Real.cos 0 : ℂ) * z + z ^ 2 = (1 - z) * (1 - z) := by
  simp; ring
private lemma quad_pi (z : ℂ) :
    1 - 2 * (Real.cos Real.pi : ℂ) * z + z ^ 2 = (1 + z) * (1 + z) := by
  simp [Real.cos_pi]; ring
private lemma exp_half_even {m : ℕ} (hm : 0 < m) :
    2 * (Real.pi : ℂ) * Complex.I * (((m + m) / 2 : ℕ) : ℂ) / ((m + m : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show (m + m) / 2 = m by omega]; push_cast; field_simp [hm0]; ring

private lemma root_exp_sub {s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k ≤ s) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s - k : ℕ) : ℂ) / (s : ℂ)) =
      Complex.exp (-Complex.I * ((2 * Real.pi * (k : ℝ) / (s : ℝ) : ℝ) : ℂ)) := by
  have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((s - k : ℕ) : ℂ) / (s : ℂ) =
    -Complex.I * ((2 * Real.pi * (k : ℝ) / (s : ℝ) : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I by
      rw [Nat.cast_sub hk]; push_cast; field_simp [hs0]; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma seasonalFreq_ne_zero_pi {s k : ℕ} (hs : 0 < s) (hk : k ∈ Finset.Ioo 0 ((s + 1) / 2)) :
    ¬ (2 * Real.pi * (k : ℝ) / (s : ℝ) = 0 ∨ 2 * Real.pi * (k : ℝ) / (s : ℝ) = Real.pi) := by
  rw [Finset.mem_Ioo] at hk; refine not_or.mpr ⟨div_ne_zero (mul_ne_zero (by positivity)
    (Nat.cast_ne_zero.mpr (by omega))) (Nat.cast_ne_zero.mpr hs.ne'), fun heq ↦ ?_⟩
  have h1 := congrArg (· * (s : ℝ)) heq
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')] at h1
  have : (2 * k : ℕ) = s := by
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero (by linarith) : 2 * (k : ℝ) = s)
  omega

private lemma prod_range_half_split {M : Type*} [CommMonoid M] (s : ℕ) (hs : 0 < s) (f : ℕ → M) :
    ∏ k ∈ Finset.range (s / 2 + 1), f k =
      f 0 * (if Even s then f (s / 2) else 1) * ∏ k ∈ Finset.Ioo 0 ((s + 1) / 2), f k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (s / 2 + 1))]
  rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr
        (by omega)⟩ : (m + m) / 2 ∈ _), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h),
      ← mul_assoc]; congr 1
    refine Finset.prod_congr
      (by ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega)
      fun _ _ ↦ rfl
  · rw [ite_eq_right_iff.mpr (fun ⟨t, ht⟩ ↦ by omega), mul_one]; congr 1
    refine Finset.prod_congr
      (by ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega)
      fun _ _ ↦ rfl

private lemma prod_range_pair_symm {M : Type*} [CommMonoid M] (s : ℕ) (hs : 0 < s) (f : ℕ → M) :
    ∏ k ∈ Finset.range s, f k = f 0 * (if Even s then f (s / 2) else 1) *
      ∏ k ∈ Finset.Ioo 0 ((s + 1) / 2), (f k * f (s - k)) := by
  let Shi := (Finset.Ioo 0 ((s + 1) / 2)).image (fun k ↦ s - k)
  have hpart : Finset.range s = Finset.range (s / 2 + 1) ∪ Shi := by
    ext k; simp only [Shi, Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_Ioo]
    refine ⟨fun hk ↦ if hle : k ≤ s / 2 then Or.inl (by omega) else Or.inr ⟨s - k, ⟨by omega, by
      rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> omega⟩, by omega⟩,
      by rintro (h | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega⟩
  have hd : Disjoint (Finset.range (s / 2 + 1)) Shi := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk2
    rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioo] at hj; omega
  rw [hpart, Finset.prod_union hd, prod_range_half_split s hs f,
    Finset.prod_image (fun a ha b hb _ ↦ by rw [Finset.mem_coe, Finset.mem_Ioo] at ha hb; omega),
    Finset.prod_mul_distrib, mul_assoc]

private lemma prod_seasonalFreqSet_eq {M : Type*} [CommMonoid M] {s : ℕ} (hs : 0 < s)
    (f : ℝ → M) : ∏ ν ∈ seasonalFreqSet s, f ν = f 0 * (if Even s then f Real.pi else 1) *
      ∏ k ∈ Finset.Ioo 0 ((s + 1) / 2), f (2 * Real.pi * (k : ℝ) / (s : ℝ)) := by
  have hinj : Set.InjOn (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) / (s : ℝ))
      (Finset.range (s / 2 + 1) : Set ℕ) := fun a _ b _ hab ↦ by
    have h := congrArg (· * (s : ℝ)) hab
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne'),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')] at h
    exact_mod_cast (mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h)
  rw [seasonalFreqSet_def, Finset.prod_image hinj, prod_range_half_split s hs]; congr 1
  congr 1; · simp
  · split_ifs with hev
    · rcases hev with ⟨m, rfl⟩; have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [show 2 * Real.pi * (((m + m) / 2 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ) = Real.pi by
        rw [show (m + m) / 2 = m by omega]; push_cast; field_simp [hm]; ring]
    · rfl

private lemma log_one_sub_pow_eq_sum_range {s : ℕ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log (1 - z ^ s) = ∑ k ∈ Finset.range s,
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ)) * z) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hζ : IsPrimitiveRoot ζ s := Complex.isPrimitiveRoot_exp s hs.ne'
  have hζk : ∀ k : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s : ℂ)) = ζ ^ k :=
    fun k ↦ by dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hζk]
  have hsum_k : ∀ n : ℕ, ∑ k ∈ Finset.range s, (ζ ^ k) ^ n =
      if s ∣ n then (s : ℂ) else 0 := fun n ↦ by
    simp_rw [← pow_mul, mul_comm _ n, pow_mul]
    by_cases hdvd : s ∣ n
    · obtain ⟨q, rfl⟩ := hdvd; simp [pow_mul, hζ.pow_eq_one]
    · simp only [hdvd, ↓reduceIte]
      rw [geom_sum_eq (fun h ↦ hdvd (hζ.dvd_of_pow_eq_one n h)),
        ← pow_mul, mul_comm n s, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  have hhs1 : HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range s, (ζ ^ k * z) ^ n) / (n : ℂ))
      (-(∑ k ∈ Finset.range s, Complex.log (1 - ζ ^ k * z))) := by
    simpa [Finset.sum_div, Finset.sum_neg_distrib] using hasSum_sum fun k (_ : k ∈ Finset.range s) ↦
      Complex.hasSum_taylorSeries_neg_log (by
        rw [← hζk, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s : ℂ) =
          Complex.I * ((2 * Real.pi * (k : ℝ) / (s : ℝ) : ℝ) : ℂ) by push_cast; ring]
        exact norm_exp_I_mul_lt_one _ hz)
  have hhs2 : HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range s, (ζ ^ k * z) ^ n) / (n : ℂ))
      (-Complex.log (1 - z ^ s)) := by
    refine (Function.Injective.hasSum_iff (g := fun q : ℕ ↦ s * q)
      (fun a b hab ↦ mul_left_cancel₀ hs.ne' hab) fun n hn ↦ by
        simp_rw [mul_pow, ← Finset.sum_mul, hsum_k]
        simp [show ¬ s ∣ n from fun ⟨q, hq⟩ ↦ hn ⟨q, hq.symm⟩]).mp
      ((Complex.hasSum_taylorSeries_neg_log (by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hs.ne')).congr_fun fun q ↦ ?_)
    dsimp only [Function.comp_apply]; simp_rw [mul_pow, ← Finset.sum_mul, hsum_k, pow_mul,
      Nat.cast_mul]; simp only [dvd_mul_right, ↓reduceIte]
    rcases q with _ | q <;> [simp; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hs.ne')]
  exact neg_inj.mp (hhs2.unique hhs1)

private lemma one_sub_pow_cpow_eq_prod_seasonalFreqSet {s : ℕ} (hs : 0 < s) (d : ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) : (1 - z ^ s) ^ (d : ℂ) = ∏ ν ∈ seasonalFreqSet s,
      (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^
        ((if ν = 0 ∨ ν = Real.pi then d / 2 else d : ℝ) : ℂ) := by
  have hnr : ∀ k : ℕ, ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ)) * z‖ < 1 :=
    fun k ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) / (s : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_lt_one _ hz
  have hnp : ‖z ^ s‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz hs.ne'
  have hpr : (1 - z ^ s) ^ (d : ℂ) = ∏ k ∈ Finset.range s,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ)) * z) ^ (d : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (one_sub_ne_zero hnp), log_one_sub_pow_eq_sum_range hs hz,
      Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ ↦
      (Complex.cpow_def_of_ne_zero (one_sub_ne_zero (hnr k)) (d : ℂ)).symm
  rw [hpr, prod_range_pair_symm s hs, prod_seasonalFreqSet_eq hs]; congr 1
  · congr 1
    · simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, true_or, ↓reduceIte]
      rw [quad_zero, cpow_sq_half (one_sub_re_pos hz)]
    · by_cases hev : Even s
      · simp only [hev, ↓reduceIte]; rcases hev with ⟨m, rfl⟩
        rw [exp_half_even (by omega), Complex.exp_pi_mul_I, show 1 - (-1 : ℂ) * z = 1 + z by ring,
          quad_pi]; simp only [or_true, ↓reduceIte]; exact (cpow_sq_half (one_add_re_pos hz) d).symm
      · simp [hev]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (seasonalFreq_ne_zero_pi hs hk)),
      ← mul_cpow_of_re_pos (one_sub_re_pos (hnr k)) (one_sub_re_pos (hnr (s - k))),
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (s : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) / (s : ℝ) : ℝ) : ℂ) by push_cast; ring,
      root_exp_sub hs (by rw [Finset.mem_Ioo] at hk; omega), one_sub_two_cos_mul_add_sq_eq]

/-- Exact trigonometric polynomial factorization of $1 - z^s$ for $s \ge 1$ (Lemma 2.1). -/
theorem one_sub_pow_eq_prod_cos {s : ℕ} (hs : 0 < s) (z : ℂ) :
    1 - z ^ s = (1 - z) * (if Even s then 1 + z else 1) *
      ∏ k ∈ Finset.Ioo 0 ((s + 1) / 2),
        (1 - 2 * (Real.cos (2 * Real.pi * (k : ℝ) / (s : ℝ)) : ℂ) * z + z ^ 2) := by
  let P : Polynomial ℂ := 1 - Polynomial.X ^ s
  let Q : Polynomial ℂ := (1 - Polynomial.X) * (if Even s then 1 + Polynomial.X else 1) *
    ∏ k ∈ Finset.Ioo 0 ((s + 1) / 2), (1 - Polynomial.C (2 *
      (Real.cos (2 * Real.pi * (k : ℝ) / (s : ℝ)) : ℂ)) * Polynomial.X + Polynomial.X ^ 2)
  have hev : ∀ w : ℂ, ‖w‖ < 1 → Polynomial.eval w P = Polynomial.eval w Q := fun w hw ↦ by
    have h1 := one_sub_pow_cpow_eq_prod_seasonalFreqSet hs 1 hw
    rw [Complex.ofReal_one, Complex.cpow_one, prod_seasonalFreqSet_eq hs] at h1
    simp only [true_or, or_true, ↓reduceIte, quad_zero, quad_pi,
      cpow_sq_half (one_sub_re_pos hw), cpow_sq_half (one_add_re_pos hw), Complex.ofReal_one,
      Complex.cpow_one] at h1
    simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_C, apply_ite (Polynomial.eval w)]
    rw [h1]; congr 1; exact Finset.prod_congr rfl fun k hk ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (seasonalFreq_ne_zero_pi hs hk)),
        Complex.ofReal_one, Complex.cpow_one]
  let seq : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q ((Set.infinite_range_of_injective
    (f := seq) fun a b hab ↦ by
      dsimp only [seq] at hab
      have : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ := Complex.ofReal_injective hab
      exact_mod_cast (by linarith [inv_injective this] : (a : ℝ) = (b : ℝ))).mono <| by
    rintro _ ⟨n, rfl⟩; refine hev (seq n) ?_; dsimp only [seq]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hz := congrArg (Polynomial.eval z) hPQ
  simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, apply_ite (Polynomial.eval z)] at hz
  exact hz

/-- **Lemma 2.1 (`frac_incr_2`) on $\|z\| < 1$**: fractional seasonal operator factorization. -/
theorem fracOperator_factorization_disk {s : Fin (r + 1) → ℕ} (hs : ∀ j, 0 < s j)
    (D : Fin (r + 1) → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∏ j : Fin (r + 1), (1 - z ^ s j) ^ (D j : ℂ)) =
      ∏ ν ∈ seasonalFreqUnion s,
        (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (adjustedFracOrder s D ν : ℂ) ∧
    (∏ ν ∈ seasonalFreqUnion s,
        (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (adjustedFracOrder s D ν : ℂ)) =
      (1 - z) ^ ((∑ j : Fin (r + 1), D j : ℝ) : ℂ) *
        (1 + z) ^ (combinedFracOrder s D Real.pi : ℂ) *
        ∏ ν ∈ (seasonalFreqUnion s).erase 0 |>.erase Real.pi,
          (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (combinedFracOrder s D ν : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hstep : ∀ j : Fin (r + 1), (1 - z ^ s j) ^ (D j : ℂ) = ∏ ν ∈ seasonalFreqUnion s,
        (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ ((if ν ∈ seasonalFreqSet (s j) then
          if ν = 0 ∨ ν = Real.pi then D j / 2 else D j else 0 : ℝ) : ℂ) := fun j ↦ by
      rw [one_sub_pow_cpow_eq_prod_seasonalFreqSet (hs j) (D j) hz]
      exact (Finset.prod_congr rfl fun _ hν ↦ by simp [hν]).trans (Finset.prod_subset
        (fun ν hν ↦ (mem_seasonalFreqUnion_iff s ν).mpr ⟨j, hν⟩) fun _ _ hnot ↦ by simp [hnot])
    simp_rw [hstep]; rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun ν _ ↦ ?_
    have hexp : ∀ (S : Finset (Fin (r + 1))) (e : Fin (r + 1) → ℝ),
        (∏ j ∈ S, (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (e j : ℂ)) =
          (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ ((∑ j ∈ S, e j : ℝ) : ℂ) := fun S e ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Complex.ofReal_add,
          Complex.cpow_add _ _ (one_sub_two_cos_ne_zero ν hz), ih]
    rw [hexp]; congr 2; rw [adjustedFracOrder_def, combinedFracOrder_def]
    split_ifs <;> [rw [Finset.sum_div]; skip] <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp
  · rw [← Finset.mul_prod_erase _ _ (zero_mem_seasonalFreqUnion s), quad_zero,
      adjustedFracOrder_zero_freq, combinedFracOrder_zero, cpow_sq_half (one_sub_re_pos hz)]
    by_cases hpi_mem : Real.pi ∈ seasonalFreqUnion s
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Real.pi_ne_zero, hpi_mem⟩), quad_pi,
        adjustedFracOrder_pi_freq, cpow_sq_half (one_add_re_pos hz), ← mul_assoc]
      congr 1; exact Finset.prod_congr rfl fun ν hν ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hν; simp [adjustedFracOrder_def, hν.1, hν.2.1]
    · have hpi0 : combinedFracOrder s D Real.pi = 0 := Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun hj ↦ absurd ((mem_seasonalFreqUnion_iff s _).mpr ⟨j, hj⟩) hpi_mem
      rw [Finset.erase_eq_of_notMem (fun h ↦ hpi_mem (Finset.mem_of_mem_erase h)),
        hpi0, Complex.ofReal_zero, Complex.cpow_zero, mul_one]
      congr 1; exact Finset.prod_congr rfl fun ν hν ↦ by
        rw [Finset.mem_erase] at hν
        simp [adjustedFracOrder_def, hν.1, show ν ≠ Real.pi from fun h ↦ hpi_mem (h ▸ hν.2)]

private lemma hasSum_finset_prod_gegenbauer {α : Type*} (S : Finset α)
    (d ν : α → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ ‖((PowerSeries.coeff m (∏ a ∈ S,
        gegenbauerSeries (d a) (Real.cos (ν a))) : ℝ) : ℂ) * z ^ m‖) ∧
      HasSum (fun m : ℕ ↦ ((PowerSeries.coeff m (∏ a ∈ S,
        gegenbauerSeries (d a) (Real.cos (ν a))) : ℝ) : ℂ) * z ^ m)
        (∏ a ∈ S, (1 - 2 * (Real.cos (ν a) : ℂ) * z + z ^ 2) ^ (-(d a) : ℂ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp [show m ≠ 0 from fun h ↦ hm (by simp [h]), PowerSeries.coeff_one], ?_⟩
    rw [Finset.prod_empty, Finset.prod_empty]
    exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ by
      rcases m with _ | m <;> simp [PowerSeries.coeff_one]
  | @insert a S ha ih =>
    have hs1 := summable_norm_gegenbauerCoeff_cos (d a) (ν a) hz
    have hcoeff : ∀ m : ℕ, ((PowerSeries.coeff m (∏ b ∈ insert a S,
        gegenbauerSeries (d b) (Real.cos (ν b))) : ℝ) : ℂ) * z ^ m =
        ∑ k ∈ Finset.range (m + 1), ((gegenbauerCoeff (d a) (Real.cos (ν a)) k : ℂ) * z ^ k) *
          (((PowerSeries.coeff (m - k) (∏ b ∈ S,
            gegenbauerSeries (d b) (Real.cos (ν b))) : ℝ) : ℂ) * z ^ (m - k)) := fun m ↦ by
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
          PowerSeries.coeff i (gegenbauerSeries (d a) (Real.cos (ν a))) *
            PowerSeries.coeff j (∏ b ∈ S, gegenbauerSeries (d b) (Real.cos (ν b)))),
        Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [coeff_gegenbauerSeries, Complex.ofReal_mul,
          show z ^ m = z ^ k * z ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]; ring
    have hsn := (summable_norm_sum_mul_range_of_summable_norm hs1 ih.1).congr fun m ↦
      congrArg norm (hcoeff m).symm
    have hc := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 ih.1
    rw [(hasSum_gegenbauerCoeff_cos (d a) (ν a) hz).tsum_eq, ih.2.tsum_eq] at hc
    have hsum : (∏ b ∈ insert a S, (1 - 2 * (Real.cos (ν b) : ℂ) * z + z ^ 2) ^ (-(d b) : ℂ)) =
        ∑' m : ℕ, ((PowerSeries.coeff m (∏ b ∈ insert a S,
          gegenbauerSeries (d b) (Real.cos (ν b))) : ℝ) : ℂ) * z ^ m := by
      rw [Finset.prod_insert ha, hc, ← tsum_congr hcoeff]
    exact ⟨hsn, hsum ▸ hsn.of_norm.hasSum⟩

/-- Absolute convergence of $\sum_{m=0}^\infty G^+_{k^*}(m) z^m$ on $\|z\| < 1$. -/
theorem summable_norm_fracGPlus_disk (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun m : ℕ ↦ ‖(fracGPlus s D m : ℂ) * z ^ m‖) :=
  (hasSum_finset_prod_gegenbauer (seasonalFreqUnion s) (adjustedFracOrder s D) id hz).1

/-- Analytic generating series $\sum_{m=0}^\infty G^+_{k^*}(m) z^m$ on $\|z\| < 1$ (Lemma 2.1). -/
theorem hasSum_fracGPlus_disk (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun m : ℕ ↦ (fracGPlus s D m : ℂ) * z ^ m)
      (∏ ν ∈ seasonalFreqUnion s,
        (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (-(adjustedFracOrder s D ν) : ℂ)) :=
  (hasSum_finset_prod_gegenbauer (seasonalFreqUnion s) (adjustedFracOrder s D) id hz).2

/-- Analytic generating series $\sum_{m=0}^\infty G^-_{k^*}(m) z^m$ on $\|z\| < 1$ (Lemma 2.1). -/
theorem hasSum_fracGMinus_disk (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun m : ℕ ↦ (fracGMinus s D m : ℂ) * z ^ m)
      (∏ ν ∈ seasonalFreqUnion s,
        (1 - 2 * (Real.cos ν : ℂ) * z + z ^ 2) ^ (adjustedFracOrder s D ν : ℂ)) := by
  simpa [fracGMinus_eq_fracGPlus_neg, adjustedFracOrder_neg] using hasSum_fracGPlus_disk s (-D) hz

/-- Analytic inversion $(\sum_m G^+_{k^*}(m) z^m)(\sum_m G^-_{k^*}(m) z^m) = 1$ on $\|z\| < 1$. -/
theorem tsum_fracGPlus_mul_tsum_fracGMinus_disk (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' m : ℕ, (fracGPlus s D m : ℂ) * z ^ m) * (∑' m : ℕ, (fracGMinus s D m : ℂ) * z ^ m) = 1 := by
  rw [(hasSum_fracGPlus_disk s D hz).tsum_eq, (hasSum_fracGMinus_disk s D hz).tsum_eq,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun ν _ ↦ by
    rw [← Complex.cpow_add _ _ (one_sub_two_cos_ne_zero ν hz), neg_add_cancel, Complex.cpow_zero]
end FractionalConvolutionAndFactorization

/-! ### Section 4: $L^2([-\pi, \pi])$ Fourier Modes and Radial Disk Series -/
section RadialL2Fourier

private lemma exp_neg_two_I_eq (lam : ℝ) :
    Complex.exp (-2 * Complex.I * (lam : ℂ)) = Complex.exp (-Complex.I * (lam : ℂ)) ^ 2 := by
  rw [sq, ← Complex.exp_add]; congr 1; ring

lemma norm_quad_exp_eq (ν lam : ℝ) :
    ‖1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ))‖ = 2 * |Real.cos lam - Real.cos ν| := by
  have h1 : 1 - 2 * (Real.cos ν : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) +
      Complex.exp (-2 * Complex.I * (lam : ℂ)) =
      Complex.exp (-Complex.I * (lam : ℂ)) * ((2 * (Real.cos lam - Real.cos ν) : ℝ) : ℂ) := by
    have hcos : Complex.exp (Complex.I * (lam : ℂ)) + Complex.exp (-Complex.I * (lam : ℂ)) =
        2 * (Real.cos lam : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hmul : Complex.exp (-Complex.I * (lam : ℂ)) * Complex.exp (Complex.I * (lam : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [exp_neg_two_I_eq, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    linear_combination -hmul + Complex.exp (-Complex.I * (lam : ℂ)) * hcos
  rw [h1, norm_mul, show -Complex.I * (lam : ℂ) = (-lam : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

lemma norm_one_sub_radial_exp_sq (ρ θ : ℝ) :
    ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - ρ) ^ 2 + 2 * ρ * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 1 - ρ * Real.cos θ := by
    simp [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = -(ρ * Real.sin θ) := by
    simp [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]; linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ

lemma norm_radial_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1

lemma quad_radial_eq (ν ρ lam : ℝ) :
    1 - 2 * (Real.cos ν : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) +
      ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ 2 =
      (1 - (ρ : ℂ) * Complex.exp (Complex.I * ((ν - lam : ℝ) : ℂ))) *
        (1 - (ρ : ℂ) * Complex.exp (Complex.I * ((-ν - lam : ℝ) : ℂ))) := by
  rw [← one_sub_two_cos_mul_add_sq_eq]; congr 1 <;> congr 1 <;>
    (rw [← mul_assoc, mul_comm _ (ρ : ℂ), mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

lemma abs_sin_ge_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    (2 / Real.pi) * |x| ≤ |Real.sin x| := by
  have habs : |Real.sin x| = Real.sin |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by linarith [abs_of_nonneg h]))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
        have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -x) (by linarith)
          (by linarith [abs_of_nonpos h])
        rw [Real.sin_neg] at hsn; linarith)]
  rw [habs]; exact Real.mul_le_sin (abs_nonneg x) hx

private lemma norm_exp_I_mul_real (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma integral_exp_int_orthog (k : ℤ) :
    ∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [sub_neg_eq_add]; ring
  · simp only [hk, ↓reduceIte]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk))]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (k : ℂ) * (Real.pi : ℂ) =
        Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hexp]

/-- Lebesgue measure restricted to the fundamental frequency interval $[-\pi, \pi]$. -/
noncomputable abbrev freqMeasure : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

lemma memLp2_freq {f : ℝ → ℂ} (hm : AEStronglyMeasurable f freqMeasure)
    (hi : IntegrableOn (fun lam ↦ ‖f lam‖ ^ 2) (Set.Icc (-Real.pi) Real.pi) volume) :
    MemLp f 2 freqMeasure := (memLp_two_iff_integrable_sq_norm hm).mpr hi

lemma memLp2_freq_cont {f : ℝ → ℂ} (hc : Continuous f) : MemLp f 2 freqMeasure :=
  memLp2_freq hc.aestronglyMeasurable
    ((intervalIntegrable_iff_integrableOn_Icc_of_le neg_pi_le_pi).mp
      (Continuous.intervalIntegrable (by fun_prop) _ _))

lemma l2_freq_inner_eq {f g : ℝ → ℂ} (hf : MemLp f 2 freqMeasure) (hg : MemLp g 2 freqMeasure) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ =
      ∫ lam in (-Real.pi)..Real.pi, starRingEnd ℂ (f lam) * g lam := by
  rw [L2.inner_def, intervalIntegral.integral_of_le neg_pi_le_pi, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ by
    dsimp only; rw [h1, h2, RCLike.inner_apply, mul_comm])

lemma l2_freq_norm_sq_eq {f : ℝ → ℂ} (hf : MemLp f 2 freqMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ lam in (-Real.pi)..Real.pi, ‖f lam‖ ^ 2 := by
  have h := congrArg Complex.re (l2_freq_inner_eq hf hf)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h
  rw [h]; simp_rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma memLp2_freq_mul_bdd {f w : ℝ → ℂ} {C : ℝ} (hf : MemLp f 2 freqMeasure)
    (hwm : AEStronglyMeasurable w freqMeasure) (hwb : ∀ᵐ lam ∂freqMeasure, ‖w lam‖ ≤ C) :
    MemLp (fun lam ↦ f lam * w lam) 2 freqMeasure :=
  memLp2_freq (hf.aestronglyMeasurable.mul hwm)
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf |>.const_mul (C ^ 2)).mono'
      ((hf.aestronglyMeasurable.mul hwm).norm.pow 2) (hwb.mono fun lam hbd ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm (C ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _)))

lemma norm_toLp_freq_mul_bdd_le {f w : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : MemLp f 2 freqMeasure)
    (hwm : AEStronglyMeasurable w freqMeasure) (hwb : ∀ᵐ lam ∂freqMeasure, ‖w lam‖ ≤ C) :
    ‖(memLp2_freq_mul_bdd hf hwm hwb).toLp (fun lam ↦ f lam * w lam)‖ ≤ C * ‖hf.toLp f‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, l2_freq_norm_sq_eq, l2_freq_norm_sq_eq, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le neg_pi_le_pi, intervalIntegral.integral_of_le neg_pi_le_pi,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable.mul hwm)).mp
      (memLp2_freq_mul_bdd hf hwm hwb))
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul (C ^ 2))
    (hwb.mono fun lam hbd ↦ by
      dsimp only; rw [norm_mul, mul_pow, mul_comm (C ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (sq_nonneg _))

lemma l2_freq_tendsto_of_int {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ N, MemLp (f N) 2 freqMeasure) (hg : MemLp g 2 freqMeasure)
    (hL2 : Tendsto (fun N ↦ (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ‖f N lam - g lam‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (hf N).toLp (f N)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N ↦ ‖(hf N).toLp (f N) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
    have := hL2.const_mul (2 * Real.pi); rw [mul_zero] at this
    refine this.congr fun N ↦ ?_
    rw [← (hf N).toLp_sub hg, l2_freq_norm_sq_eq ((hf N).sub hg), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]; rfl
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

lemma l2_freq_tendsto_mul_bdd {f : ℕ → ℝ → ℂ} {g w : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ N, MemLp (f N) 2 freqMeasure) (hg : MemLp g 2 freqMeasure)
    (hwm : AEStronglyMeasurable w freqMeasure) (hwb : ∀ᵐ lam ∂freqMeasure, ‖w lam‖ ≤ C)
    (hL2 : Tendsto (fun N ↦ (hf N).toLp (f N)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun N ↦ (memLp2_freq_mul_bdd (hf N) hwm hwb).toLp (fun lam ↦ f N lam * w lam))
      atTop (𝓝 ((memLp2_freq_mul_bdd hg hwm hwb).toLp (fun lam ↦ g lam * w lam))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hL2).const_mul C)
  have heq : (memLp2_freq_mul_bdd (hf N) hwm hwb).toLp (fun lam ↦ f N lam * w lam) -
      (memLp2_freq_mul_bdd hg hwm hwb).toLp (fun lam ↦ g lam * w lam) =
      (memLp2_freq_mul_bdd ((hf N).sub hg) hwm hwb).toLp (fun lam ↦ (f N - g) lam * w lam) := by
    rw [← MemLp.toLp_sub]; refine Lp.ext_iff.mpr ?_
    filter_upwards [((memLp2_freq_mul_bdd (hf N) hwm hwb).sub
      (memLp2_freq_mul_bdd hg hwm hwb)).coeFn_toLp,
      (memLp2_freq_mul_bdd ((hf N).sub hg) hwm hwb).coeFn_toLp] with lam h1 h2
    rw [h1, h2]; dsimp only [Pi.sub_apply]; ring
  rw [heq, ← (hf N).toLp_sub hg]
  exact norm_toLp_freq_mul_bdd_le hC ((hf N).sub hg) hwm hwb

/-- Causal Fourier mode $\lambda \mapsto e^{-i m \lambda}$ in $L^2([-\pi, \pi])$. -/
noncomputable def expMode (m : ℕ) : Lp ℂ 2 freqMeasure :=
  (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
    Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)))).toLp _
lemma expMode_def (m : ℕ) : expMode m =
    (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)))).toLp _ := by rfl

lemma toLp_exp_sum_mul (S : Finset ℕ) (c : ℕ → ℝ) {w : ℝ → ℂ} {C : ℝ}
    (hwm : AEStronglyMeasurable w freqMeasure) (hwb : ∀ᵐ lam ∂freqMeasure, ‖w lam‖ ≤ C) :
    (memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
      ∑ m ∈ S, (c m : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)))) hwm hwb).toLp _ =
      ∑ m ∈ S, (c m : ℂ) • (memLp2_freq_mul_bdd (memLp2_freq_cont
        (by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)))) hwm hwb).toLp _ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
      ∑ m ∈ (∅ : Finset ℕ), (c m : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))))
      hwm hwb).coeFn_toLp, Lp.coeFn_zero ℂ 2 freqMeasure] with lam h1 h2
    simp only [Finset.sum_empty, zero_mul] at h1 ⊢; rw [h1, h2]; rfl
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
        ∑ m ∈ insert a S, (c m : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))))
        hwm hwb).coeFn_toLp,
      (((memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * (lam : ℂ) * (a : ℂ)))) hwm hwb).const_smul (c a : ℂ)).add
        (memLp2_freq_mul_bdd (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦
          ∑ m ∈ S, (c m : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))))
          hwm hwb)).coeFn_toLp] with lam h1 h2
    rw [h1, h2]; dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [Finset.sum_insert ha, add_mul, smul_eq_mul, mul_assoc]

lemma toLp_exp_sum (S : Finset ℕ) (c : ℕ → ℝ) :
    (memLp2_freq_cont (by fun_prop : Continuous fun lam : ℝ ↦ ∑ m ∈ S, (c m : ℂ) *
      Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)))).toLp _ =
      ∑ m ∈ S, (c m : ℂ) • expMode m := by
  have h1 : ∀ {f : ℝ → ℂ} (hf : MemLp f 2 freqMeasure),
      (memLp2_freq_mul_bdd hf (w := fun _ ↦ (1 : ℂ)) (C := 1) aestronglyMeasurable_const
        (ae_of_all _ fun _ ↦ by simp)).toLp (fun lam ↦ f lam * 1) = hf.toLp f :=
    fun hf ↦ Lp.ext_iff.mpr (by
      filter_upwards [(memLp2_freq_mul_bdd hf (w := fun _ ↦ (1 : ℂ)) (C := 1)
        aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)).coeFn_toLp,
        hf.coeFn_toLp] with lam ha hb
      rw [ha, hb, mul_one])
  exact (h1 _).symm.trans ((toLp_exp_sum_mul S c (w := fun _ ↦ (1 : ℂ)) (C := 1)
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)).trans
      (Finset.sum_congr rfl fun _ _ ↦ congrArg _ (h1 _)))

lemma inner_expMode (m n : ℕ) :
    ⟪expMode m, expMode n⟫_ℂ = if m = n then 2 * (Real.pi : ℂ) else 0 := by
  rw [expMode, expMode, l2_freq_inner_eq]
  have he : ∀ lam : ℝ, starRingEnd ℂ (Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) *
      Complex.exp (-Complex.I * (lam : ℂ) * (n : ℂ)) =
      Complex.exp (Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (lam : ℂ)) := fun lam ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_neg]
    push_cast; ring
  simp_rw [he, integral_exp_int_orthog, sub_eq_zero, Int.natCast_inj]

lemma finset_parseval_exp (S : Finset ℕ) (c : ℕ → ℝ) :
    (2 * Real.pi : ℝ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      ‖∑ m ∈ S, (c m : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))‖ ^ 2 =
      ∑ m ∈ S, (c m) ^ 2 := by
  rw [← l2_freq_norm_sq_eq (memLp2_freq_cont (by fun_prop)), toLp_exp_sum]
  have h : ⟪∑ m ∈ S, (c m : ℂ) • expMode m, ∑ n ∈ S, (c n : ℂ) • expMode n⟫_ℂ =
      ((2 * Real.pi : ℝ) : ℂ) * ∑ m ∈ S, (((c m) ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [inner_sum, Finset.sum_eq_single m (fun n _ hnm ↦ by
      rw [inner_smul_left, inner_smul_right, inner_expMode]; simp [Ne.symm hnm])
      (fun h ↦ absurd hm h), inner_smul_left, inner_smul_right, inner_expMode]
    simp only [↓reduceIte, Complex.conj_ofReal]; push_cast; ring
  have hre := congrArg Complex.re h
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [hre, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Radial generating series $\sum_{m=0}^{\infty} G^+_{k^*}(m) (\rho e^{-i\lambda})^m$. -/
noncomputable def fracGPlusRadialSeries {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (ρ lam : ℝ) : ℂ :=
  ∑' m : ℕ, (fracGPlus s D m : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m
lemma fracGPlusRadialSeries_def {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    (ρ lam : ℝ) : fracGPlusRadialSeries s D ρ lam =
      ∑' m : ℕ, (fracGPlus s D m : ℂ) * ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m := by
  rfl

lemma summable_radial_abs_sq {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun m : ℕ ↦ |fracGPlus s D m| * ρ ^ m) ∧
    Summable (fun m : ℕ ↦ (fracGPlus s D m) ^ 2 * ρ ^ (2 * m)) ∧
    (∀ (m : ℕ) (lam : ℝ), ‖(fracGPlus s D m : ℂ) *
      ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m‖ ≤ |fracGPlus s D m| * ρ ^ m) := by
  have ha : Summable (fun m : ℕ ↦ |fracGPlus s D m| * ρ ^ m) :=
    (summable_norm_fracGPlus_disk s D (z := (ρ : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ0]; exact hρ1)).congr fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg hρ0]
  refine ⟨ha, (ha.mul_left (∑' k : ℕ, |fracGPlus s D k| * ρ ^ k)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_, fun m lam ↦ le_of_eq (by
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hρ0, show -Complex.I * (lam : ℂ) = Complex.I * ((-lam : ℝ) : ℂ) by
        push_cast; ring, norm_exp_I_mul_real, mul_one])⟩
  rw [show (fracGPlus s D m) ^ 2 * ρ ^ (2 * m) = (|fracGPlus s D m| * ρ ^ m) *
    (|fracGPlus s D m| * ρ ^ m) by rw [mul_mul_mul_comm, ← sq, sq_abs, ← pow_add, two_mul]]
  exact mul_le_mul_of_nonneg_right (ha.le_tsum m fun _ _ ↦ by positivity) (by positivity)

lemma continuous_fracGPlusRadialSeries {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Continuous (fracGPlusRadialSeries s D ρ) :=
  let ⟨ha, _, ht⟩ := summable_radial_abs_sq s D hρ0 hρ1; continuous_tsum (by fun_prop) ha ht

/-- Fourier coefficients and Parseval identity for `fracGPlusRadialSeries` at radius $\rho < 1$. -/
theorem fracGPlusRadialSeries_l2_props {r : ℕ} (s : Fin (r + 1) → ℕ) (D : Fin (r + 1) → ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ k : ℕ, ⟪expMode k, (memLp2_freq_cont (continuous_fracGPlusRadialSeries s D hρ0 hρ1)).toLp
        (fracGPlusRadialSeries s D ρ)⟫_ℂ =
        ((2 * Real.pi : ℝ) : ℂ) * (fracGPlus s D k : ℂ) * (ρ : ℂ) ^ k) ∧
    ‖(memLp2_freq_cont (continuous_fracGPlusRadialSeries s D hρ0 hρ1)).toLp
        (fracGPlusRadialSeries s D ρ)‖ ^ 2 =
      (2 * Real.pi) * ∑' m : ℕ, (fracGPlus s D m) ^ 2 * ρ ^ (2 * m) := by
  obtain ⟨ha, hsq, ht⟩ := summable_radial_abs_sq s D hρ0 hρ1
  let tail : ℕ → ℝ := fun N ↦ (∑' m : ℕ, |fracGPlus s D m| * ρ ^ m) -
    ∑ m ∈ Finset.range N, |fracGPlus s D m| * ρ ^ m
  have hS_l2 : Tendsto (fun N ↦ ∑ m ∈ Finset.range N,
      ((fracGPlus s D m * ρ ^ m : ℝ) : ℂ) • expMode m) atTop
      (𝓝 ((memLp2_freq_cont (continuous_fracGPlusRadialSeries s D hρ0 hρ1)).toLp
        (fracGPlusRadialSeries s D ρ))) := by
    simp_rw [← toLp_exp_sum]
    refine l2_freq_tendsto_of_int _ _ (squeeze_zero (fun _ ↦ mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg neg_pi_le_pi fun _ _ ↦ sq_nonneg _)) (fun N ↦ ?_) (by
        simpa [tail] using ((tendsto_const_nhds (x := ∑' m : ℕ, |fracGPlus s D m| * ρ ^ m)).sub
          ha.hasSum.tendsto_sum_nat).pow 2))
    have hpt : ∀ lam : ℝ, ‖(∑ m ∈ Finset.range N, ((fracGPlus s D m * ρ ^ m : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))) -
          fracGPlusRadialSeries s D ρ lam‖ ≤ tail N := by
      intro lam
      let f : ℕ → ℂ := fun m ↦ (fracGPlus s D m : ℂ) *
        ((ρ : ℂ) * Complex.exp (-Complex.I * (lam : ℂ))) ^ m
      have hfn : Summable (fun m ↦ ‖f m‖) := ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (ht · lam)
      have hsum_eq : ∑ m ∈ Finset.range N, ((fracGPlus s D m * ρ ^ m : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ)) = ∑ m ∈ Finset.range N, f m :=
        Finset.sum_congr rfl fun m _ ↦ by
          dsimp only [f]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [hsum_eq, norm_sub_rev, show fracGPlusRadialSeries s D ρ lam - ∑ m ∈ Finset.range N, f m =
          ∑' m : ℕ, f (m + N) from (eq_sub_of_add_eq' (hfn.of_norm.sum_add_tsum_nat_add N)).symm]
      refine (norm_tsum_le_tsum_norm (hfn.comp_injective (add_left_injective N))).trans ?_
      rw [show tail N = ∑' m : ℕ, |fracGPlus s D (m + N)| * ρ ^ (m + N) from
        (eq_sub_of_add_eq' (ha.sum_add_tsum_nat_add N)).symm]
      exact (hfn.comp_injective (add_left_injective N)).tsum_le_tsum (fun m ↦ ht (m + N) lam)
        (ha.comp_injective (add_left_injective N))
    have hle := intervalIntegral.integral_mono_on neg_pi_le_pi
      (Continuous.intervalIntegrable (((by fun_prop : Continuous fun lam : ℝ ↦
        ∑ m ∈ Finset.range N, ((fracGPlus s D m * ρ ^ m : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * (m : ℂ))).sub
            (continuous_fracGPlusRadialSeries s D hρ0 hρ1)).norm.pow 2) _ _)
      (intervalIntegrable_const (μ := volume)) fun lam _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hpt lam) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul])
  refine ⟨fun k ↦ tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℂ) hS_l2)
    (tendsto_const_nhds.congr' ?_), tendsto_nhds_unique (hS_l2.norm.pow 2)
      ((hsq.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)).congr fun N ↦ ?_)⟩
  · filter_upwards [Filter.eventually_gt_atTop k] with N hN
    rw [inner_sum, Finset.sum_eq_single k (fun m _ hmk ↦ by
      rw [inner_smul_right, inner_expMode]; simp [Ne.symm hmk])
      (fun h ↦ absurd (Finset.mem_range.mpr hN) h), inner_smul_right, inner_expMode]
    simp only [↓reduceIte]; push_cast; ring
  · rw [← toLp_exp_sum, l2_freq_norm_sq_eq]
    have hpar := congrArg ((2 * Real.pi) * ·)
      (finset_parseval_exp (Finset.range N) (fun m ↦ fracGPlus s D m * ρ ^ m))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hpar
    rw [hpar]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, ← pow_mul]; ring

end RadialL2Fourier

end Papers.arxiv_2511_04905
