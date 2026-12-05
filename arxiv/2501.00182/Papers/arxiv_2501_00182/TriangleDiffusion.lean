module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleSpectral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Two-Dimensional Gaussian Diffusion Limit on Triangle Tilings

This module formalizes Section 3 (Part 2b, lines 256–282, equation `(9)`) of
Irina L. Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase space*
(`arXiv:2501.00182v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_00182.tendsto_triPrincipalMatrix_pow_rescaled`:
  Diffusive scaling limit of the `n`-th power of the unitary-diagonalized quadratic principal-part
  matrix `triPrincipalMatrix (λ / √n)^n` to `(1/2) exp(-(5/4)‖λ‖²) J`.
- `Papers.arxiv_2501_00182.tendsto_fourierMatrixTri4_sum_rescaled`:
  Central Limit theorem for the full `2 × 2` Fourier transfer matrix `Ẽ(λ / √n)^n`
  (`Nizheq:8`, lines 265–277): the total density Fourier transform
  `ρ̃_n(λ / √n) = ρ̃_n⁽¹⁾ + ρ̃_n⁽²⁾` converges to `exp(-(5/4)‖λ‖²) (ρ₀₁ + ρ₀₂)` as `n → ∞`.
- `Papers.arxiv_2501_00182.inverseFourier_gaussian2D_tri`:
  Two-dimensional inverse Fourier transform yielding the normal Gaussian diffusion density
  `(1 / (5 π n)) exp(-‖x‖² / (5 n))`.

## Source correspondence

- Section 3 (`Nizheq:8`, lines 256–277): `tendsto_triPrincipalMatrix_pow_rescaled`,
  `tendsto_fourierMatrixTri4_sum_rescaled`.
- Section 3 (line 279): `inverseFourier_gaussian2D_tri`.

## Formalization Notes

- Because `Ẽ_{kj}(λ)` differs from `triPrincipalMatrix lam k j` by `O(‖λ‖³)` rather than `O(‖λ‖⁴)`
  (see `TriangleSpectral.lean`), `tendsto_fourierMatrixTri4_sum_rescaled` bounds the per-step error
  using `n ‖λ / √n‖³ = ‖λ‖³ / √n → 0`, yielding the exact same Gaussian limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators

private lemma ofReal_sqrt_two_sq' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)

private lemma ofReal_sqrt_two_ne_zero' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma tendsto_one_add_div_pow_exp' {a : ℂ} {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds a)) :
    Tendsto (fun n : ℕ ↦ (1 + u n / n) ^ n) atTop (nhds (Complex.exp a)) := by
  have hlog : Tendsto (fun w : ℂ ↦ Complex.log (1 + w) / w) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) 1 0 := by
      have hcomp := HasDerivAt.comp (0 : ℂ)
        (Complex.hasDerivAt_log (by simp : (1 + 0 : ℂ) ∈ Complex.slitPlane)) hd1
      simpa [Function.comp_def] using hcomp
    rw [hasDerivAt_iff_tendsto_slope] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [slope_def_field, div_eq_inv_mul]
  have hdiv0 : Tendsto (fun n : ℕ ↦ u n / (n : ℂ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hu ⊢
    obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((‖a‖ + 1) / ε)
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      positivity
    have hu_norm : ‖u n‖ ≤ ‖a‖ + 1 := by
      have h1 := norm_sub_norm_le (u n) a
      have h2 : ‖u n - a‖ < 1 := by simpa [dist_eq_norm] using hN₁ n hn1
      linarith
    rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hn_pos]
    have hN2' : (‖a‖ + 1) / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn2)
    rw [div_lt_iff₀ hε] at hN2'
    linarith
  have hprod : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (1 + u n / (n : ℂ))) atTop (nhds a) := by
    rw [Metric.tendsto_atTop] at hu hdiv0 ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hlog
    simp only [dist_eq_norm, sub_zero] at hu hdiv0 hlog ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hlog'⟩ := hlog (min (ε / (2 * (‖a‖ + 1))) 1)
      (lt_min (div_pos hε (by positivity)) zero_lt_one)
    obtain ⟨N₁, hN₁⟩ := hu (min (ε / 4) 1) (lt_min (by positivity) zero_lt_one)
    obtain ⟨N₂, hN₂⟩ := hdiv0 δ₁ hδ₁
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hun : u n = 0
    · simp only [hun, zero_div, add_zero, Complex.log_one, mul_zero, zero_sub, norm_neg]
      have ha1 : ‖a‖ < min (ε / 4) 1 := by simpa [hun] using hN₁ n hn1
      exact lt_of_lt_of_le ha1 (le_trans (min_le_left _ _) (by linarith))
    · have hw_ne : u n / (n : ℂ) ≠ 0 := div_ne_zero hun hn_ne
      have hq : ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ <
          min (ε / (2 * (‖a‖ + 1))) 1 := hlog' hw_ne (hN₂ n hn2)
      have hrew : (n : ℂ) * Complex.log (1 + u n / (n : ℂ)) =
          u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ))) := by
        field_simp [hn_ne, hun]
      rw [hrew]
      have hu_norm : ‖u n‖ ≤ ‖a‖ + 1 := by
        have h1 := norm_sub_norm_le (u n) a
        have h2 : ‖u n - a‖ < 1 := lt_of_lt_of_le (hN₁ n hn1) (min_le_right _ _)
        linarith
      have hq_bound : ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ <
          ε / (2 * (‖a‖ + 1)) := lt_of_lt_of_le hq (min_le_left _ _)
      have ha_bound : ‖u n - a‖ < ε / 2 :=
        lt_of_lt_of_le (hN₁ n hn1) (le_trans (min_le_left _ _) (by linarith))
      calc ‖u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ))) - a‖
          = ‖u n * (Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1) + (u n - a)‖ := by
            ring_nf
        _ ≤ ‖u n‖ * ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ + ‖u n - a‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ (‖a‖ + 1) * ‖Complex.log (1 + u n / (n : ℂ)) / (u n / (n : ℂ)) - 1‖ + ‖u n - a‖ := by
            gcongr
        _ < (‖a‖ + 1) * (ε / (2 * (‖a‖ + 1))) + ε / 2 := by
            have hmul := mul_lt_mul_of_pos_left hq_bound (by positivity : (0 : ℝ) < ‖a‖ + 1)
            linarith
        _ = ε := by field_simp [show (‖a‖ + 1) ≠ 0 by positivity]; ring
  have hexp := (Complex.continuous_exp.tendsto a).comp hprod
  refine hexp.congr' ?_
  rw [Metric.tendsto_atTop] at hdiv0
  obtain ⟨N, hN⟩ := hdiv0 (1 / 2) (by norm_num)
  refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop N) fun n hn ↦ ?_
  have hnorm : ‖u n / (n : ℂ)‖ < 1 / 2 := by simpa [dist_zero_right] using hN n hn
  have hne : 1 + u n / (n : ℂ) ≠ 0 := by
    intro h0
    have : ‖u n / (n : ℂ)‖ = 1 := by
      have : u n / (n : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
      simp [this]
    linarith
  dsimp [Function.comp_def]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

private lemma tendsto_const_div_nat_zero (c : ℂ) :
    Tendsto (fun n : ℕ ↦ c / (n : ℂ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (‖c‖ / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    positivity
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hn_pos]
  have hN' : ‖c‖ / ε < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn1)
  rw [div_lt_iff₀ hε] at hN'
  linarith

private lemma matrix_pow_conj_unitary (M D : Matrix (Fin 2) (Fin 2) ℂ)
    (hconj : triUnitaryU * M * triUnitaryU.conjTranspose = D) (n : ℕ) :
    M ^ n = triUnitaryU.conjTranspose * D ^ n * triUnitaryU := by
  have hM : M = triUnitaryU.conjTranspose * D * triUnitaryU := by
    calc M = (triUnitaryU.conjTranspose * triUnitaryU) * M *
            (triUnitaryU.conjTranspose * triUnitaryU) := by
          rw [triUnitaryU_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      _ = triUnitaryU.conjTranspose * (triUnitaryU * M * triUnitaryU.conjTranspose) *
            triUnitaryU := by
          simp only [Matrix.mul_assoc]
      _ = triUnitaryU.conjTranspose * D * triUnitaryU := by rw [hconj]
  induction n with
  | zero =>
    simp [triUnitaryU_conjTranspose_mul]
  | succ k ih =>
    calc M ^ (k + 1) = M ^ k * M := pow_succ M k
      _ = (triUnitaryU.conjTranspose * D ^ k * triUnitaryU) *
            (triUnitaryU.conjTranspose * D * triUnitaryU) := by rw [ih, hM]
      _ = triUnitaryU.conjTranspose * D ^ k * (triUnitaryU * triUnitaryU.conjTranspose) *
            D * triUnitaryU := by simp only [Matrix.mul_assoc]
      _ = triUnitaryU.conjTranspose * (D ^ k * D) * triUnitaryU := by
          rw [triUnitaryU_mul_conjTranspose, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = triUnitaryU.conjTranspose * D ^ (k + 1) * triUnitaryU := by rw [← pow_succ]

private lemma diagonal_two_pow (d₁ d₂ : ℂ) (n : ℕ) :
    (Matrix.diagonal ![d₁, d₂]) ^ n = Matrix.diagonal ![d₁ ^ n, d₂ ^ n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ]

/-- Diffusive scaling limit of the `n`-th power of `triPrincipalMatrix (λ / √n)`
(lines 256–264). -/
theorem tendsto_triPrincipalMatrix_pow_rescaled (lam : ℝ × ℝ) :
    Tendsto
      (fun n : ℕ ↦ (triPrincipalMatrix (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) ^ n)
      atTop
      (nhds ((1 / 2 : ℂ) •
        Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) •
        Matrix.of (fun _ _ ↦ (1 : ℂ)))) := by
  let q : ℂ := (lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2
  let a : ℂ := -(5 / 4 : ℂ) * q
  let d₁ : ℕ → ℂ := fun n ↦
    1 - (5 / 4 : ℂ) *
      (((lam.1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 + ((lam.2 / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2)
  let d₂ : ℕ → ℂ := fun n ↦
    (1 / 4 : ℂ) - (5 / 8 : ℂ) *
      (((lam.1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 + ((lam.2 / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2)
  have hd1 : Tendsto (fun n : ℕ ↦ (d₁ n) ^ n) atTop (nhds (Complex.exp a)) := by
    refine (tendsto_one_add_div_pow_exp' (tendsto_const_nhds (x := a))).congr' ?_
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 1) fun n hn ↦ ?_
    have hn1 : 1 ≤ n := hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsqn : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hn_pos)
    congr 1
    dsimp [d₁, a, q]
    rw [Complex.ofReal_div, Complex.ofReal_div, div_pow, div_pow, hsqn]
    field_simp [hn_ne]
    ring
  have hd2_lim : Tendsto d₂ atTop (nhds (1 / 4 : ℂ)) := by
    have heq : ∀ᶠ n : ℕ in atTop, d₂ n = (1 / 4 : ℂ) - ((5 / 8 : ℂ) * q) / (n : ℂ) := by
      refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 1) fun n hn ↦ ?_
      have hn1 : 1 ≤ n := hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsqn : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
        exact_mod_cast Real.sq_sqrt (le_of_lt hn_pos)
      dsimp [d₂, q]
      rw [Complex.ofReal_div, Complex.ofReal_div, div_pow, div_pow, hsqn]
      field_simp [hn_ne]
    refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
    simpa using tendsto_const_nhds.sub (tendsto_const_div_nat_zero ((5 / 8 : ℂ) * q))
  have hd2 : Tendsto (fun n : ℕ ↦ (d₂ n) ^ n) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hd2_lim ⊢
    obtain ⟨N₁, hN₁⟩ := hd2_lim (1 / 4) (by norm_num)
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hnorm : ‖d₂ n‖ ≤ 1 / 2 := by
      have h1 := norm_sub_norm_le (d₂ n) (1 / 4 : ℂ)
      have h2 : ‖d₂ n - (1 / 4 : ℂ)‖ < 1 / 4 := by simpa [dist_eq_norm] using hN₁ n hn1
      have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith
    rw [dist_zero_right, norm_pow]
    calc ‖d₂ n‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm n
      _ ≤ (1 / 2 : ℝ) ^ N₂ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn2
      _ < ε := hN₂
  have hpi : ∀ i j : Fin 2,
      Tendsto
        (fun n : ℕ ↦ ((triPrincipalMatrix (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) ^ n) i j)
        atTop
        (nhds (((1 / 2 : ℂ) •
          Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) •
          Matrix.of (fun _ _ ↦ (1 : ℂ))) i j)) := by
    intro i j
    have hpow : ∀ n : ℕ,
        ((triPrincipalMatrix (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) ^ n) i j =
          (triUnitaryU.conjTranspose * (Matrix.diagonal ![d₁ n, d₂ n]) ^ n * triUnitaryU) i j := by
      intro n
      have hmat := matrix_pow_conj_unitary
        (triPrincipalMatrix (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n))
        (Matrix.diagonal ![d₁ n, d₂ n])
        (triUnitaryU_conj_triPrincipalMatrix (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)) n
      exact congrFun (congrFun hmat i) j
    have hentry : ∀ n : ℕ,
        (triUnitaryU.conjTranspose * (Matrix.diagonal ![d₁ n, d₂ n]) ^ n * triUnitaryU) i j =
      (1 / 2 : ℂ) * ((d₁ n) ^ n +
        (if i = 1 ∧ j = 0 then -1 else 1) * (if j = 1 ∧ i = 0 then -1 else 1) * (d₂ n) ^ n) := by
      intro n
      rw [diagonal_two_pow]
      have hne := ofReal_sqrt_two_ne_zero'
      have hsq := ofReal_sqrt_two_sq'
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal] <;>
        field_simp [hne] <;>
        rw [hsq] <;>
        ring
    have hlim : Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℂ) • ((d₁ n) ^ n +
          ((if i = 1 ∧ j = 0 then (-1 : ℂ) else 1) *
            (if j = 1 ∧ i = 0 then (-1 : ℂ) else 1)) * (d₂ n) ^ n))
        atTop
        (nhds ((1 / 2 : ℂ) • (Complex.exp a +
          ((if i = 1 ∧ j = 0 then (-1 : ℂ) else 1) *
            (if j = 1 ∧ i = 0 then (-1 : ℂ) else 1)) * 0))) :=
      (tendsto_const_nhds (x := (1 / 2 : ℂ))).smul
        (hd1.add ((tendsto_const_nhds (x :=
          (if i = 1 ∧ j = 0 then (-1 : ℂ) else 1) *
            (if j = 1 ∧ i = 0 then (-1 : ℂ) else 1))).mul hd2))
    refine (hlim.congr' (Eventually.of_forall fun n ↦ ((hpow n).trans (hentry n)).symm)).trans ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, a, q]
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hpi i j

private lemma fourierMatrixTri4_rescaled_bounds (lam : ℝ × ℝ) :
    ∃ (B K : ℝ) (N₀ : ℕ), 0 < B ∧ 0 < K ∧ 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n →
        let A := triUnitaryU * fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) *
          triUnitaryU.conjTranspose
        ‖A 0 0 - (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖ ≤
          B / ((n : ℝ) * Real.sqrt (n : ℝ)) ∧
        ‖A 0 1‖ ≤ B / (n : ℝ) ∧
        ‖A 1 0‖ ≤ B / (n : ℝ) ∧
        ‖A 1 1‖ ≤ 1 / 3 := by
  obtain ⟨C₀₀, hC₀₀, h00⟩ := fourierKernelTri4_zero_zero_taylor
  obtain ⟨C₁₁, hC₁₁, h11⟩ := fourierKernelTri4_one_one_taylor
  obtain ⟨C₀₁, hC₀₁, h01⟩ := fourierKernelTri4_zero_one_taylor
  obtain ⟨C₁₀, hC₁₀, h10⟩ := fourierKernelTri4_one_zero_taylor
  let C : ℝ := C₀₀ + C₁₁ + C₀₁ + C₁₀
  let L : ℝ := ‖lam‖
  let K : ℝ := (5 / 4) * (lam.1 ^ 2 + lam.2 ^ 2) + 1
  let B : ℝ := 2 * C * L ^ 3 + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (L ^ 2 + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 * (2 * C * L ^ 3 + (5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) + 1)
  refine ⟨B, K, max (max N₁ N₂) 1, by positivity, by positivity, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hsqnC : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hsqn
  let μ : ℝ × ℝ := (lam.1 / Real.sqrt (n : ℝ), lam.2 / Real.sqrt (n : ℝ))
  have hμ_norm : ‖μ‖ = L / Real.sqrt (n : ℝ) := by
    dsimp [μ, L]
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact max_div_div_right (Real.sqrt_nonneg _) _ _
  have hμ_le1 : ‖μ‖ ≤ 1 := by
    rw [hμ_norm, div_le_one (Real.sqrt_pos.mpr hn_pos)]
    have hL2 : L ^ 2 ≤ (n : ℝ) := by
      have : L ^ 2 + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn1)
      linarith
    calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq (norm_nonneg lam)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hL2
  have hμ_cub : ‖μ‖ ^ 3 = L ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [hμ_norm]
    calc (L / Real.sqrt (n : ℝ)) ^ 3
        = L ^ 3 / (Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring
      _ = L ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsqn]
  have hns : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast this
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt this
  let qμ : ℂ := (μ.1 : ℂ) ^ 2 + (μ.2 : ℂ) ^ 2
  have hqμ : qμ = ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ) := by
    dsimp [qμ, μ]
    rw [Complex.ofReal_div, Complex.ofReal_div, div_pow, div_pow, hsqnC]
    field_simp [hn_ne]
  let d00 := fourierKernelTri4 0 0 μ - ((5 / 8 : ℂ) - (15 / 16 : ℂ) * qμ)
  let d11 := fourierKernelTri4 1 1 μ - ((5 / 8 : ℂ) - (15 / 16 : ℂ) * qμ)
  let d01 := fourierKernelTri4 0 1 μ - ((3 / 8 : ℂ) - (5 / 16 : ℂ) * qμ)
  let d10 := fourierKernelTri4 1 0 μ - ((3 / 8 : ℂ) - (5 / 16 : ℂ) * qμ)
  have hd_sum : ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ ≤ C * ‖μ‖ ^ 3 := by
    have b00 := h00 μ hμ_le1
    have b11 := h11 μ hμ_le1
    have b01 := h01 μ hμ_le1
    have b10 := h10 μ hμ_le1
    dsimp [d00, d11, d01, d10, qμ, C]
    linarith
  have hd_bound_sq :
      (1 / 2 : ℝ) * (‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖) ≤ B / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have : 0 ≤ C := by positivity
    calc (1 / 2 : ℝ) * (‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖)
        ≤ (1 / 2 : ℝ) * (C * (L ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
          rw [← hμ_cub]; gcongr
      _ = ((1 / 2) * C * L ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ B / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          have : 0 ≤ C * L ^ 3 := by positivity
          gcongr; dsimp [B]; linarith
  have hd_bound : (1 / 2 : ℝ) * (‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖) ≤ B / (n : ℝ) :=
    hd_bound_sq.trans (div_le_div_of_nonneg_left (by positivity) hn_pos
      (le_mul_of_one_le_right hn_pos.le hns))
  have hne2 := ofReal_sqrt_two_ne_zero'
  have hsq2 := ofReal_sqrt_two_sq'
  let A := triUnitaryU * fourierMatrixTri4 μ * triUnitaryU.conjTranspose
  have hA00 : A 0 0 - (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)) =
      (1 / 2 : ℂ) * (d00 + d01 + d10 + d11) := by
    have hsplit : A 0 0 =
        (triUnitaryU * triPrincipalMatrix μ * triUnitaryU.conjTranspose) 0 0 +
          (1 / 2 : ℂ) * (d00 + d01 + d10 + d11) := by
      dsimp [A, d00, d01, d10, d11, qμ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      field_simp [hne2]
      rw [hsq2]; ring
    rw [hsplit, triUnitaryU_conj_triPrincipalMatrix]
    have hdiag0 : Matrix.diagonal
        ![1 - (5 / 4 : ℂ) * ((μ.1 : ℂ) ^ 2 + (μ.2 : ℂ) ^ 2),
          (1 / 4 : ℂ) - (5 / 8 : ℂ) * ((μ.1 : ℂ) ^ 2 + (μ.2 : ℂ) ^ 2)] 0 0 =
        1 - (5 / 4 : ℂ) * qμ := by
      simp [Matrix.diagonal, qμ]
    rw [hdiag0, hqμ]; ring
  have hA01 : A 0 1 = (1 / 2 : ℂ) * (-d00 + d01 - d10 + d11) := by
    have hsplit : A 0 1 =
        (triUnitaryU * triPrincipalMatrix μ * triUnitaryU.conjTranspose) 0 1 +
          (1 / 2 : ℂ) * (-d00 + d01 - d10 + d11) := by
      dsimp [A, d00, d01, d10, d11, qμ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      field_simp [hne2]
      rw [hsq2]; ring
    rw [hsplit, triUnitaryU_conj_triPrincipalMatrix]
    simp
  have hA10 : A 1 0 = (1 / 2 : ℂ) * (-d00 - d01 + d10 + d11) := by
    have hsplit : A 1 0 =
        (triUnitaryU * triPrincipalMatrix μ * triUnitaryU.conjTranspose) 1 0 +
          (1 / 2 : ℂ) * (-d00 - d01 + d10 + d11) := by
      dsimp [A, d00, d01, d10, d11, qμ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      field_simp [hne2]
      rw [hsq2]; ring
    rw [hsplit, triUnitaryU_conj_triPrincipalMatrix]
    simp
  have hA11 : A 1 1 =
      ((1 / 4 : ℂ) - (5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)) +
        (1 / 2 : ℂ) * (d00 - d01 - d10 + d11) := by
    have hsplit : A 1 1 =
        (triUnitaryU * triPrincipalMatrix μ * triUnitaryU.conjTranspose) 1 1 +
          (1 / 2 : ℂ) * (d00 - d01 - d10 + d11) := by
      dsimp [A, d00, d01, d10, d11, qμ]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      field_simp [hne2]
      rw [hsq2]; ring
    rw [hsplit, triUnitaryU_conj_triPrincipalMatrix]
    have hdiag1 : Matrix.diagonal
        ![1 - (5 / 4 : ℂ) * ((μ.1 : ℂ) ^ 2 + (μ.2 : ℂ) ^ 2),
          (1 / 4 : ℂ) - (5 / 8 : ℂ) * ((μ.1 : ℂ) ^ 2 + (μ.2 : ℂ) ^ 2)] 1 1 =
        (1 / 4 : ℂ) - (5 / 8 : ℂ) * qμ := by
      simp [Matrix.diagonal, qμ]
    rw [hdiag1, hqμ]; ring
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have b_A00 : ‖A 0 0 - (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖ ≤
      B / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [hA00, norm_mul, hnorm_half]
    have htri : ‖d00 + d01 + d10 + d11‖ ≤ ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by
      calc ‖d00 + d01 + d10 + d11‖ ≤ ‖d00 + d01 + d10‖ + ‖d11‖ := norm_add_le _ _
        _ ≤ ‖d00 + d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖d00‖ + ‖d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_add_le _ _
        _ = ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by ring
    linarith
  have b_A01 : ‖A 0 1‖ ≤ B / (n : ℝ) := by
    rw [hA01, norm_mul, hnorm_half]
    have htri : ‖-d00 + d01 - d10 + d11‖ ≤ ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by
      calc ‖-d00 + d01 - d10 + d11‖ ≤ ‖-d00 + d01 - d10‖ + ‖d11‖ := norm_add_le _ _
        _ ≤ ‖-d00 + d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖-d00‖ + ‖d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_add_le _ _
        _ = ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by rw [norm_neg]; ring
    linarith
  have b_A10 : ‖A 1 0‖ ≤ B / (n : ℝ) := by
    rw [hA10, norm_mul, hnorm_half]
    have htri : ‖-d00 - d01 + d10 + d11‖ ≤ ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by
      calc ‖-d00 - d01 + d10 + d11‖ ≤ ‖-d00 - d01 + d10‖ + ‖d11‖ := norm_add_le _ _
        _ ≤ ‖-d00 - d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ‖-d00‖ + ‖d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by rw [norm_neg]; ring
    linarith
  have b_A11 : ‖A 1 1‖ ≤ 1 / 3 := by
    rw [hA11]
    have hq_norm : ‖(5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖ ≤
        ((5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) / (n : ℝ) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(5 / 8 : ℂ)‖ = 5 / 8 by norm_num]
      gcongr
      calc ‖(lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2‖
          ≤ ‖(lam.1 : ℂ) ^ 2‖ + ‖(lam.2 : ℂ) ^ 2‖ := norm_add_le _ _
        _ = lam.1 ^ 2 + lam.2 ^ 2 := by
            simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have htri : ‖d00 - d01 - d10 + d11‖ ≤ ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by
      calc ‖d00 - d01 - d10 + d11‖ ≤ ‖d00 - d01 - d10‖ + ‖d11‖ := norm_add_le _ _
        _ ≤ ‖d00 - d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖d00‖ + ‖d01‖ + ‖d10‖ + ‖d11‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖ := by ring
    have hrem_n : (1 / 2 : ℝ) * (‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖) ≤
        (2 * C * L ^ 3) / (n : ℝ) := by
      have : 0 ≤ C := by positivity
      have hnum : (1 / 2 : ℝ) * (C * L ^ 3) ≤ 2 * C * L ^ 3 := by
        have : 0 ≤ C * L ^ 3 := by positivity
        linarith
      calc (1 / 2 : ℝ) * (‖d00‖ + ‖d11‖ + ‖d01‖ + ‖d10‖)
          ≤ (1 / 2 : ℝ) * (C * (L ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by
            rw [← hμ_cub]; gcongr
        _ ≤ (1 / 2 : ℝ) * (C * (L ^ 3 / ((n : ℝ) * 1))) := by gcongr
        _ = ((1 / 2) * (C * L ^ 3)) / (n : ℝ) := by ring
        _ ≤ (2 * C * L ^ 3) / (n : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
    have hN2' : 12 * (2 * C * L ^ 3 + (5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) < (n : ℝ) := by
      have := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn2)
      linarith
    have hfrac : (2 * C * L ^ 3 + (5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) / (n : ℝ) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    calc ‖((1 / 4 : ℂ) - (5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)) +
          (1 / 2 : ℂ) * (d00 - d01 - d10 + d11)‖
        ≤ ‖(1 / 4 : ℂ) - (5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖ +
            ‖(1 / 2 : ℂ) * (d00 - d01 - d10 + d11)‖ := norm_add_le _ _
      _ ≤ (‖(1 / 4 : ℂ)‖ + ‖(5 / 8 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖) +
            (1 / 2 : ℝ) * ‖d00 - d01 - d10 + d11‖ := by
          rw [norm_mul (1 / 2 : ℂ), hnorm_half]
          gcongr
          exact norm_sub_le _ _
      _ ≤ 1 / 4 + ((5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) / (n : ℝ) +
            (2 * C * L ^ 3) / (n : ℝ) := by
          rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
          linarith
      _ = 1 / 4 + (2 * C * L ^ 3 + (5 / 8) * (lam.1 ^ 2 + lam.2 ^ 2)) / (n : ℝ) := by ring
      _ ≤ 1 / 4 + 1 / 12 := by linarith
      _ = 1 / 3 := by norm_num
  exact ⟨b_A00, b_A01, b_A10, b_A11⟩

private lemma two_by_two_iter_limit {α β γ δ : ℕ → ℂ} {L : ℂ} (B K : ℝ) (N₀ : ℕ)
    (hB : 0 < B) (hK : 0 < K) (hN₀ : 1 ≤ N₀)
    (hα : Tendsto (fun n : ℕ ↦ (α n) ^ n) atTop (nhds L))
    (hα_norm : ∀ n : ℕ, N₀ ≤ n → ‖α n‖ ≤ 1 + K / (n : ℝ))
    (hβ : ∀ n : ℕ, N₀ ≤ n → ‖β n‖ ≤ B / (n : ℝ))
    (hγ : ∀ n : ℕ, N₀ ≤ n → ‖γ n‖ ≤ B / (n : ℝ))
    (hδ : ∀ n : ℕ, N₀ ≤ n → ‖δ n‖ ≤ 1 / 3)
    (w₀ w₁ : ℂ) :
    Tendsto
      (fun n : ℕ ↦
        Matrix.mulVec
          ((Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then α n else β n) else (if j = 0 then γ n else δ n)) ^ n)
          ![w₀, w₁] 0)
      atTop (nhds (L * w₀)) := by
  let Mα : ℝ := Real.exp K
  have hMα1 : 1 ≤ Mα := Real.one_le_exp (le_of_lt hK)
  let R : ℝ := max ‖w₀‖ ‖w₁‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (12 * B * Mα + 4 * B ^ 2 * Mα + 4 * B + Mα + 1)
  let N : ℕ := max N₀ N₁
  have hα_pow : ∀ n : ℕ, N₀ ≤ n → ∀ m : ℕ, m ≤ n → ‖α n‖ ^ m ≤ Mα := by
    intro n hn0 m hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN₀ hn0
      positivity
    have h1 : ‖α n‖ ^ m ≤ (1 + K / (n : ℝ)) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (hα_norm n hn0) m
    have h2 : (1 + K / (n : ℝ)) ^ m ≤ (1 + K / (n : ℝ)) ^ n :=
      pow_le_pow_right₀ (by linarith [div_nonneg hK.le hn_pos.le]) hm
    have h3 : (1 + K / (n : ℝ)) ^ n ≤ Real.exp K := by
      have hexp1 : 1 + K / (n : ℝ) ≤ Real.exp (K / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (K / (n : ℝ))]
      calc (1 + K / (n : ℝ)) ^ n ≤ (Real.exp (K / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hexp1 n
        _ = Real.exp ((n : ℝ) * (K / (n : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp K := by
            congr 1; field_simp [ne_of_gt hn_pos]
    exact le_trans h1 (le_trans h2 h3)
  have hrow0 : ∀ n j : ℕ,
      let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i l : Fin 2 ↦
        if i = 0 then (if l = 0 then α n else β n) else (if l = 0 then γ n else δ n)
      Matrix.mulVec (A ^ j) ![w₀, w₁] 0 =
        (α n) ^ j * w₀ +
          ∑ r ∈ Finset.range j,
            (α n) ^ (j - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1) := by
    intro n j
    induction j with
    | zero => simp
    | succ r ihr =>
      let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i l : Fin 2 ↦
        if i = 0 then (if l = 0 then α n else β n) else (if l = 0 then γ n else δ n)
      have hstep0 : Matrix.mulVec (A ^ (r + 1)) ![w₀, w₁] 0 =
          α n * Matrix.mulVec (A ^ r) ![w₀, w₁] 0 + β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1 := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change Matrix.mulVec (A ^ (r + 1)) ![w₀, w₁] 0 = _
      rw [hstep0, ihr, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hpow_r : α n * ((α n) ^ r * w₀) = (α n) ^ (r + 1) * w₀ := by
        rw [← mul_assoc, ← pow_succ']
      rw [hpow_r, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hsum_eq :
          ∑ i ∈ Finset.range r, α n * ((α n) ^ (r - 1 - i) * (β n * (A ^ i).mulVec ![w₀, w₁] 1)) =
            ∑ i ∈ Finset.range r, (α n) ^ (r + 1 - 1 - i) * (β n * (A ^ i).mulVec ![w₀, w₁] 1) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_lt : s < r := Finset.mem_range.mp hs
        have hexp_eq : r + 1 - 1 - s = (r - 1 - s) + 1 := by omega
        rw [hexp_eq, pow_succ', mul_assoc]
      have hsum_eq2 :
          ∑ i ∈ Finset.range r,
              α n ^ (r + 1 - 1 - i) * (β n * (A ^ i).mulVec ![w₀, w₁] 1) =
            ∑ i ∈ Finset.range r,
              α n ^ (r - i) * (β n * (A ^ i).mulVec ![w₀, w₁] 1) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Nat.add_sub_cancel]
      rw [hsum_eq, hsum_eq2]
      simp only [A, add_assoc]
  have hstep : ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n →
      let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then α n else β n) else (if j = 0 then γ n else δ n)
      ‖Matrix.mulVec (A ^ k) ![w₀, w₁] 0‖ ≤ 2 * Mα * R ∧
        ‖Matrix.mulVec (A ^ k) ![w₀, w₁] 1‖ ≤
          (1 / 2 : ℝ) ^ k * R + (4 * B * Mα * R) / (n : ℝ) := by
    intro n hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN₀ hn0
      positivity
    have hN1' : 12 * B * Mα + 4 * B ^ 2 * Mα + 4 * B + Mα < (n : ℝ) := by
      have := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn1)
      linarith
    have hsmall : 2 * B + 4 * B ^ 2 * Mα ≤ (n : ℝ) := by
      have h1 : 0 ≤ 12 * B * Mα := by positivity
      have h2 : 0 ≤ 2 * B := by positivity
      linarith
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        simp only [pow_zero, Matrix.one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_mul]
        have hw0 : ‖w₀‖ ≤ R := by dsimp [R]; linarith [le_max_left ‖w₀‖ ‖w₁‖]
        have hw1 : ‖w₁‖ ≤ R := by dsimp [R]; linarith [le_max_right ‖w₀‖ ‖w₁‖]
        refine ⟨by nlinarith, ?_⟩
        have : 0 ≤ (4 * B * Mα * R) / (n : ℝ) := by positivity
        linarith
      | succ m =>
        obtain ⟨ih0, ih1⟩ := ih m (Nat.lt_succ_self m) (Nat.le_of_succ_le hk)
        let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then α n else β n) else (if j = 0 then γ n else δ n)
        have hvec : Matrix.mulVec (A ^ (m + 1)) ![w₀, w₁] =
            Matrix.mulVec A (Matrix.mulVec (A ^ m) ![w₀, w₁]) := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
        have hrow1 : Matrix.mulVec (A ^ (m + 1)) ![w₀, w₁] 1 =
            γ n * Matrix.mulVec (A ^ m) ![w₀, w₁] 0 + δ n * Matrix.mulVec (A ^ m) ![w₀, w₁] 1 := by
          rw [hvec]
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hb1 : ‖Matrix.mulVec (A ^ (m + 1)) ![w₀, w₁] 1‖ ≤
            (1 / 2 : ℝ) ^ (m + 1) * R + (4 * B * Mα * R) / (n : ℝ) := by
          rw [hrow1]
          have hγm := hγ n hn0
          have hδm := hδ n hn0
          calc ‖γ n * Matrix.mulVec (A ^ m) ![w₀, w₁] 0 +
                  δ n * Matrix.mulVec (A ^ m) ![w₀, w₁] 1‖
              ≤ ‖γ n‖ * ‖Matrix.mulVec (A ^ m) ![w₀, w₁] 0‖ +
                  ‖δ n‖ * ‖Matrix.mulVec (A ^ m) ![w₀, w₁] 1‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ (B / (n : ℝ)) * (2 * Mα * R) +
                  (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ m * R + (4 * B * Mα * R) / (n : ℝ)) := by
                gcongr
            _ = (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ m * R) + (10 / 3 : ℝ) * ((B * Mα * R) / (n : ℝ)) := by
                ring
            _ ≤ (1 / 2 : ℝ) ^ (m + 1) * R + (4 * B * Mα * R) / (n : ℝ) := by
                have hp1 : 0 ≤ (1 / 2 : ℝ) ^ m * R := by positivity
                have hp2 : 0 ≤ (B * Mα * R) / (n : ℝ) := by positivity
                have h1 : (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ m * R) ≤
                    (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * R) := by linarith
                have h2 : (10 / 3 : ℝ) * ((B * Mα * R) / (n : ℝ)) ≤
                    4 * ((B * Mα * R) / (n : ℝ)) := by linarith
                calc (1 / 3 : ℝ) * ((1 / 2 : ℝ) ^ m * R) + (10 / 3 : ℝ) * ((B * Mα * R) / (n : ℝ))
                    ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * R) + 4 * ((B * Mα * R) / (n : ℝ)) :=
                      add_le_add h1 h2
                  _ = (1 / 2 : ℝ) ^ (m + 1) * R + (4 * B * Mα * R) / (n : ℝ) := by
                      rw [pow_succ']
                      ring
        have hb0 : ‖Matrix.mulVec (A ^ (m + 1)) ![w₀, w₁] 0‖ ≤ 2 * Mα * R := by
          rw [hrow0 n (m + 1)]
          have hmain : ‖(α n) ^ (m + 1) * w₀‖ ≤ Mα * R := by
            rw [norm_mul, norm_pow]
            have hw0 : ‖w₀‖ ≤ R := by dsimp [R]; linarith [le_max_left ‖w₀‖ ‖w₁‖]
            exact mul_le_mul (hα_pow n hn0 (m + 1) hk) hw0 (norm_nonneg _) (by positivity)
          have htail : ‖∑ r ∈ Finset.range (m + 1),
              (α n) ^ (m + 1 - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖ ≤ Mα * R := by
            have hβn := hβ n hn0
            calc ‖∑ r ∈ Finset.range (m + 1),
                  (α n) ^ (m + 1 - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖
                ≤ ∑ r ∈ Finset.range (m + 1),
                    ‖(α n) ^ (m + 1 - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ r ∈ Finset.range (m + 1),
                    Mα * (B / (n : ℝ)) * ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ)) := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  have hr_lt : r < m + 1 := Finset.mem_range.mp hr
                  obtain ⟨_, hr1⟩ := ih r hr_lt (le_trans (Nat.le_of_lt hr_lt) hk)
                  rw [norm_mul, norm_mul, norm_pow]
                  have ha := hα_pow n hn0 (m + 1 - 1 - r) (by omega)
                  have hnonneg1 : 0 ≤ ‖β n‖ * ‖Matrix.mulVec (A ^ r) ![w₀, w₁] 1‖ := by positivity
                  calc ‖α n‖ ^ (m + 1 - 1 - r) * (‖β n‖ * ‖Matrix.mulVec (A ^ r) ![w₀, w₁] 1‖)
                      ≤ Mα * ((B / (n : ℝ)) * ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ))) :=
                        mul_le_mul ha (mul_le_mul hβn hr1 (norm_nonneg _) (by positivity))
                          hnonneg1 (by positivity)
                    _ = Mα * (B / (n : ℝ)) *
                        ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ)) := by
                        ring
              _ = Mα * (B / (n : ℝ)) *
                    ((∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r) * R +
                      ((m + 1 : ℕ) : ℝ) * ((4 * B * Mα * R) / (n : ℝ))) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
                    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ Mα * (B / (n : ℝ)) * (2 * R + (n : ℝ) * ((4 * B * Mα * R) / (n : ℝ))) := by
                  have hgeom : ∑ r ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
                    have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (m + 1)
                    rw [hg]
                    have : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
                    have hneg : ((1 / 2 : ℝ) ^ (m + 1) - 1) / ((1 / 2 : ℝ) - 1) =
                        2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
                    linarith
                  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
                  gcongr
              _ = (Mα * R) * ((2 * B + 4 * B ^ 2 * Mα) / (n : ℝ)) := by
                  field_simp [ne_of_gt hn_pos]
              _ ≤ (Mα * R) * 1 := by
                  gcongr
                  exact div_le_one_of_le₀ hsmall hn_pos.le
              _ = Mα * R := mul_one _
          have hsum_le_add := (norm_add_le _ _).trans (add_le_add hmain htail)
          have h2eq : Mα * R + Mα * R = 2 * Mα * R := by ring
          exact hsum_le_add.trans_eq h2eq
        exact ⟨hb0, hb1⟩
  have hdiff0 : Tendsto
      (fun n : ℕ ↦
        Matrix.mulVec
          ((Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then α n else β n) else (if j = 0 then γ n else δ n)) ^ n)
          ![w₀, w₁] 0 - (α n) ^ n * w₀)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Ctail : ℝ := Mα * B * (2 * R + 4 * B * Mα * R) + 1
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Ctail / ε)
    refine ⟨max N N₂, fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN₀ hn0
      positivity
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then α n else β n) else (if j = 0 then γ n else δ n)
    rw [dist_zero_right, hrow0 n n, add_sub_cancel_left]
    have hβn := hβ n hn0
    have hsum_le :
        ‖∑ r ∈ Finset.range n, (α n) ^ (n - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖ ≤
          Ctail / (n : ℝ) := by
      calc ‖∑ r ∈ Finset.range n,
              (α n) ^ (n - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖
          ≤ ∑ r ∈ Finset.range n,
              ‖(α n) ^ (n - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range n,
              Mα * (B / (n : ℝ)) * ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr_le : r ≤ n := Nat.le_of_lt (Finset.mem_range.mp hr)
            obtain ⟨_, hr1⟩ := hstep n hnN r hr_le
            rw [norm_mul, norm_mul, norm_pow]
            have ha := hα_pow n hn0 (n - 1 - r) (by omega)
            have hnn : 0 ≤ ‖β n‖ * ‖Matrix.mulVec (A ^ r) ![w₀, w₁] 1‖ := by positivity
            calc ‖α n‖ ^ (n - 1 - r) * (‖β n‖ * ‖Matrix.mulVec (A ^ r) ![w₀, w₁] 1‖)
                ≤ Mα * ((B / (n : ℝ)) * ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ))) :=
                  mul_le_mul ha (mul_le_mul hβn hr1 (norm_nonneg _) (by positivity))
                    hnn (by positivity)
              _ = Mα * (B / (n : ℝ)) * ((1 / 2 : ℝ) ^ r * R + (4 * B * Mα * R) / (n : ℝ)) := by
                  ring
        _ = Mα * (B / (n : ℝ)) *
              ((∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r) * R +
                (n : ℝ) * ((4 * B * Mα * R) / (n : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ Mα * (B / (n : ℝ)) * (2 * R + 4 * B * Mα * R) := by
            have hgeom : ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r ≤ 2 := by
              have hg := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
              rw [hg]
              have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
              have hneg : ((1 / 2 : ℝ) ^ n - 1) / ((1 / 2 : ℝ) - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ n := by ring
              linarith
            have hcancel : (n : ℝ) * ((4 * B * Mα * R) / (n : ℝ)) = 4 * B * Mα * R := by
              field_simp [ne_of_gt hn_pos]
            rw [hcancel]
            gcongr
        _ = (Mα * B * (2 * R + 4 * B * Mα * R)) / (n : ℝ) := by ring
        _ ≤ Ctail / (n : ℝ) := by
            gcongr; dsimp [Ctail]; linarith
    have hN2' : Ctail / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hn2)
    rw [div_lt_iff₀ hε] at hN2'
    have hsum_le' : ‖∑ r ∈ Finset.range n,
        (α n) ^ (n - 1 - r) * (β n * Matrix.mulVec (A ^ r) ![w₀, w₁] 1)‖ * (n : ℝ) ≤ Ctail :=
      (le_div_iff₀ hn_pos).mp hsum_le
    nlinarith
  have hlim := hdiff0.add (hα.mul_const w₀)
  simpa using hlim

/-- Central Limit theorem for the full `2 × 2` Fourier transfer matrix `Ẽ(λ / √n)^n`
(`Nizheq:8`, lines 265–277): the total density Fourier transform
`ρ̃_n(λ / √n) = ρ̃_n⁽¹⁾ + ρ̃_n⁽²⁾` converges to `exp(-(5/4)‖λ‖²) (ρ₀₁ + ρ₀₂)` as `n → ∞`. -/
theorem tendsto_fourierMatrixTri4_sum_rescaled (lam : ℝ × ℝ) (ρ₀₁ ρ₀₂ : ℂ) :
    Tendsto
      (fun n : ℕ ↦
        ∑ k : Fin 2,
          Matrix.mulVec
            (fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n) ![ρ₀₁, ρ₀₂] k)
      atTop
      (nhds (Complex.exp (-(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) * (ρ₀₁ + ρ₀₂))) := by
  obtain ⟨B, K, N₀, hB, hK, hN₀, hbounds⟩ := fourierMatrixTri4_rescaled_bounds lam
  let K' : ℝ := max K ((5 / 4) * (lam.1 ^ 2 + lam.2 ^ 2))
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun n ↦
    triUnitaryU * fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) *
      triUnitaryU.conjTranspose
  let a : ℂ := -(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
  let u : ℕ → ℂ := fun n ↦ (n : ℂ) * (A n 0 0 - 1)
  have hu : Tendsto u atTop (nhds a) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((B / ε) ^ 2)
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN₀ hn0
      positivity
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : u n - a =
        (n : ℂ) * (A n 0 0 -
          (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))) := by
      dsimp [u, a]
      field_simp [hn_ne]
      ring
    rw [dist_eq_norm, hrew, norm_mul, Complex.norm_natCast]
    obtain ⟨hA00, _, _, _⟩ := hbounds n hn0
    have hA00' : (n : ℝ) * ‖A n 0 0 -
        (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖ ≤
        B / Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hA00 hn_pos.le
      calc (n : ℝ) * ‖A n 0 0 -
            (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖
          ≤ (n : ℝ) * (B / ((n : ℝ) * Real.sqrt (n : ℝ))) := hmul
        _ = B / Real.sqrt (n : ℝ) := by
            field_simp [hn_pos.ne', hsq_pos.ne']
    have hN1' : B / ε < Real.sqrt (n : ℝ) := by
      have hlt : (B / ε) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hn1)
      exact (Real.lt_sqrt (by positivity)).mpr hlt
    have hB_lt : B / Real.sqrt (n : ℝ) < ε := by
      rw [div_lt_iff₀ hε] at hN1'
      rw [div_lt_iff₀ hsq_pos]
      linarith
    exact lt_of_le_of_lt hA00' hB_lt
  have hα : Tendsto (fun n : ℕ ↦ (A n 0 0) ^ n) atTop (nhds (Complex.exp a)) := by
    refine (tendsto_one_add_div_pow_exp' hu).congr' ?_
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop (max N₀ 1)) fun n hn ↦ ?_
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [u]
    congr 1
    field_simp [hn_ne]
    ring
  have hα_norm : ∀ n : ℕ, N₀ ≤ n → ‖A n 0 0‖ ≤ 1 + (K' + B) / (n : ℝ) := by
    intro n hn0
    obtain ⟨hA00, _, _, _⟩ := hbounds n hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN₀ hn0
      positivity
    have hns : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := le_trans hN₀ hn0
        exact_mod_cast this
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt this
    have hA00_n : ‖A n 0 0 -
        (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖ ≤ B / (n : ℝ) :=
      hA00.trans (div_le_div_of_nonneg_left hB.le hn_pos
        (le_mul_of_one_le_right hn_pos.le hns))
    have ha_norm : ‖(5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖ ≤
        K' / (n : ℝ) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, show ‖(5 / 4 : ℂ)‖ = 5 / 4 by norm_num]
      have hq_norm : ‖(lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2‖ ≤ lam.1 ^ 2 + lam.2 ^ 2 := by
        calc ‖(lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2‖
            ≤ ‖(lam.1 : ℂ) ^ 2‖ + ‖(lam.2 : ℂ) ^ 2‖ := norm_add_le _ _
          _ = lam.1 ^ 2 + lam.2 ^ 2 := by
              simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hK_eq : (5 / 4 : ℝ) * (lam.1 ^ 2 + lam.2 ^ 2) ≤ K' := le_max_right _ _
      calc (5 / 4 : ℝ) * ‖(lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2‖ / (n : ℝ)
          ≤ (5 / 4 : ℝ) * (lam.1 ^ 2 + lam.2 ^ 2) / (n : ℝ) := by gcongr
        _ ≤ K' / (n : ℝ) := div_le_div_of_nonneg_right hK_eq (le_of_lt hn_pos)
    have hsplit : A n 0 0 =
        (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)) +
          (A n 0 0 - (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))) := by
      ring
    calc ‖A n 0 0‖
        ≤ ‖1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖ +
            ‖A n 0 0 - (1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ))‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ (1 + K' / (n : ℝ)) + B / (n : ℝ) := by
          have h1sub : ‖1 - (5 / 4 : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) / (n : ℂ)‖ ≤
              1 + K' / (n : ℝ) :=
            (norm_sub_le _ _).trans (by simp only [norm_one]; exact add_le_add_right ha_norm 1)
          exact add_le_add h1sub hA00_n
      _ = 1 + (K' + B) / (n : ℝ) := by ring
  let w₀ : ℂ := Matrix.mulVec triUnitaryU ![ρ₀₁, ρ₀₂] 0
  let w₁ : ℂ := Matrix.mulVec triUnitaryU ![ρ₀₁, ρ₀₂] 1
  have h2x2 := two_by_two_iter_limit (α := fun n ↦ A n 0 0) (β := fun n ↦ A n 0 1)
    (γ := fun n ↦ A n 1 0) (δ := fun n ↦ A n 1 1) B (K' + B) N₀ hB (by positivity) hN₀
    hα hα_norm (fun n hn ↦ (hbounds n hn).2.1) (fun n hn ↦ (hbounds n hn).2.2.1)
    (fun n hn ↦ (hbounds n hn).2.2.2) w₀ w₁
  have hne2 := ofReal_sqrt_two_ne_zero'
  have hsum_rel : ∀ n : ℕ,
      ∑ k : Fin 2,
        Matrix.mulVec (fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n)
          ![ρ₀₁, ρ₀₂] k =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Matrix.mulVec
          ((Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then A n 0 0 else A n 0 1)
            else (if j = 0 then A n 1 0 else A n 1 1)) ^ n) ![w₀, w₁] 0 := by
    intro n
    have hA_eq :
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then A n 0 0 else A n 0 1)
          else (if j = 0 then A n 1 0 else A n 1 1)) = A n := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hw_eq : ![w₀, w₁] = Matrix.mulVec triUnitaryU ![ρ₀₁, ρ₀₂] := by
      ext i; fin_cases i <;> simp [w₀, w₁]
    have hconj_pow :
        Matrix.mulVec ((A n) ^ n) (Matrix.mulVec triUnitaryU ![ρ₀₁, ρ₀₂]) =
          Matrix.mulVec triUnitaryU
            (Matrix.mulVec (fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n)
              ![ρ₀₁, ρ₀₂]) := by
      have hMn :
          fourierMatrixTri4 (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n =
            triUnitaryU.conjTranspose * (A n) ^ n * triUnitaryU :=
        matrix_pow_conj_unitary _ (A n) rfl n
      rw [hMn]
      have hvec1 :
          (triUnitaryU.conjTranspose * A n ^ n * triUnitaryU).mulVec ![ρ₀₁, ρ₀₂] =
            (triUnitaryU.conjTranspose * A n ^ n).mulVec (triUnitaryU.mulVec ![ρ₀₁, ρ₀₂]) := by
        simp [Matrix.mulVec_mulVec]
      rw [hvec1]
      have hvec2 :
          triUnitaryU.mulVec
              ((triUnitaryU.conjTranspose * A n ^ n).mulVec (triUnitaryU.mulVec ![ρ₀₁, ρ₀₂])) =
            (triUnitaryU * (triUnitaryU.conjTranspose * A n ^ n)).mulVec
              (triUnitaryU.mulVec ![ρ₀₁, ρ₀₂]) := by
        rw [Matrix.mulVec_mulVec]
      rw [hvec2, ← Matrix.mul_assoc, triUnitaryU_mul_conjTranspose, Matrix.one_mul]
    rw [hA_eq, hw_eq, hconj_pow]
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, triUnitaryU_apply,
      zero_ne_one, false_and, ↓reduceIte, mul_one]
    field_simp [hne2]
  have hw₀_val : ((Real.sqrt 2 : ℝ) : ℂ) * w₀ = ρ₀₁ + ρ₀₂ := by
    dsimp [w₀]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hne2]
  have hfinal := (tendsto_const_nhds (x := ((Real.sqrt 2 : ℝ) : ℂ))).mul h2x2
  have hlim_eq : ((Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp a * w₀) =
      Complex.exp a * (ρ₀₁ + ρ₀₂) := by
    rw [← mul_assoc, mul_comm ((Real.sqrt 2 : ℝ) : ℂ) (Complex.exp a), mul_assoc, hw₀_val]
  rw [hlim_eq] at hfinal
  refine hfinal.congr' ?_
  filter_upwards with n
  exact (hsum_rel n).symm

/-! ### 4. Two-Dimensional Inverse Fourier Transform Gaussian Density -/

/-- Two-dimensional inverse Fourier transform of the diffusive Gaussian characteristic function
`exp(-(5/4) n ‖λ‖²)` (Section 3, line 279), yielding the normal diffusion density
`(1 / (5 π n)) exp(-‖x‖² / (5 n))`. -/
theorem inverseFourier_gaussian2D_tri (n : ℕ) (hn : 1 ≤ n) (x : ℝ × ℝ) :
    (1 / (4 * Real.pi ^ 2 : ℂ)) *
      ∫ lam1 : ℝ, ∫ lam2 : ℝ,
        Complex.exp (-Complex.I * ((lam1 : ℂ) * (x.1 : ℂ) + (lam2 : ℂ) * (x.2 : ℂ))) *
          Complex.exp (-(5 / 4 : ℂ) * (n : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2)) =
      (((1 / (5 * Real.pi * (n : ℝ))) *
        Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (5 * (n : ℝ))) : ℝ) : ℂ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  let b : ℝ := (5 / 4 : ℝ) * (n : ℝ)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have h1D : ∀ z : ℝ,
      (∫ t : ℝ, Complex.exp (Complex.I * (-(z : ℂ)) * (t : ℂ)) *
        Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)) =
      ((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((-(z : ℂ)) ^ 2) / (4 * (b : ℂ))) := by
    intro z
    simpa [Complex.ofReal_div] using
      (fourierIntegral_gaussian (by rw [Complex.ofReal_re]; exact hb_pos) (-(z : ℂ)))
  have hinner : ∀ lam1 : ℝ,
      (∫ lam2 : ℝ,
        Complex.exp (-Complex.I * ((lam1 : ℂ) * (x.1 : ℂ) + (lam2 : ℂ) * (x.2 : ℂ))) *
          Complex.exp (-(5 / 4 : ℂ) * (n : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2))) =
      (Complex.exp (-Complex.I * (lam1 : ℂ) * (x.1 : ℂ)) *
          Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2)) *
        (((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-((-(x.2 : ℂ)) ^ 2) / (4 * (b : ℂ)))) := by
    intro lam1
    have hcongr :
        (∫ lam2 : ℝ,
          Complex.exp (-Complex.I * ((lam1 : ℂ) * (x.1 : ℂ) + (lam2 : ℂ) * (x.2 : ℂ))) *
            Complex.exp (-(5 / 4 : ℂ) * (n : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2))) =
        ∫ lam2 : ℝ,
          (Complex.exp (-Complex.I * (lam1 : ℂ) * (x.1 : ℂ)) *
            Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2)) *
          (Complex.exp (Complex.I * (-(x.2 : ℂ)) * (lam2 : ℂ)) *
            Complex.exp (-(b : ℂ) * (lam2 : ℂ) ^ 2)) := by
      refine integral_congr_ae (Eventually.of_forall fun lam2 ↦ ?_)
      dsimp only
      have hexp_eq :
          -Complex.I * ((lam1 : ℂ) * (x.1 : ℂ) + (lam2 : ℂ) * (x.2 : ℂ)) +
            -(5 / 4 : ℂ) * (n : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2) =
          (-Complex.I * (lam1 : ℂ) * (x.1 : ℂ) + -(b : ℂ) * (lam1 : ℂ) ^ 2) +
            (Complex.I * (-(x.2 : ℂ)) * (lam2 : ℂ) + -(b : ℂ) * (lam2 : ℂ) ^ 2) := by
        dsimp [b]; push_cast; ring
      rw [← Complex.exp_add, hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    rw [hcongr, integral_const_mul, h1D x.2]
  simp_rw [hinner]
  rw [integral_mul_const]
  have houter :
      (∫ lam1 : ℝ,
        Complex.exp (-Complex.I * (lam1 : ℂ) * (x.1 : ℂ)) *
          Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2)) =
      ((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((-(x.1 : ℂ)) ^ 2) / (4 * (b : ℂ))) := by
    have hcongr :
        (∫ lam1 : ℝ,
          Complex.exp (-Complex.I * (lam1 : ℂ) * (x.1 : ℂ)) *
            Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2)) =
        ∫ lam1 : ℝ,
          Complex.exp (Complex.I * (-(x.1 : ℂ)) * (lam1 : ℂ)) *
            Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun lam1 ↦ ?_)
      dsimp only
      congr 2
      ring
    rw [hcongr, h1D x.1]
  rw [houter]
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hcpow_sq : (((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
      (((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((Real.pi / b : ℝ) : ℂ) := by
    rw [hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0 ≤ Real.pi / b)
  have hexp_comb :
      Complex.exp (-((-(x.1 : ℂ)) ^ 2) / (4 * (b : ℂ))) *
        Complex.exp (-((-(x.2 : ℂ)) ^ 2) / (4 * (b : ℂ))) =
      ((Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (5 * (n : ℝ))) : ℝ) : ℂ) := by
    have harg :
        (-((-(x.1 : ℂ)) ^ 2) / (4 * (b : ℂ))) + (-((-(x.2 : ℂ)) ^ 2) / (4 * (b : ℂ))) =
          ((-(x.1 ^ 2 + x.2 ^ 2) / (5 * (n : ℝ)) : ℝ) : ℂ) := by
      dsimp [b]
      push_cast
      field_simp [hb_ne, hn_ne]
      ring
    rw [← Complex.exp_add, harg, ← Complex.ofReal_exp]
  have hprod_rearr :
      (1 / (4 * Real.pi ^ 2 : ℂ)) *
        ((((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-((-(x.1 : ℂ)) ^ 2) / (4 * (b : ℂ)))) *
          (((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            Complex.exp (-((-(x.2 : ℂ)) ^ 2) / (4 * (b : ℂ))))) =
      ((1 / (4 * Real.pi ^ 2 : ℂ)) *
          ((((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            (((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ)))) *
        (Complex.exp (-((-(x.1 : ℂ)) ^ 2) / (4 * (b : ℂ))) *
          Complex.exp (-((-(x.2 : ℂ)) ^ 2) / (4 * (b : ℂ)))) := by
    ring
  rw [hprod_rearr, hcpow_sq, hexp_comb]
  have hpref_real : (1 / (4 * Real.pi ^ 2)) * (Real.pi / b) = 1 / (5 * Real.pi * (n : ℝ)) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [b]
    field_simp [hb_ne, hn_ne, hpi_ne]
  have hpref_cast : (1 / (4 * (Real.pi : ℂ) ^ 2)) * ((Real.pi / b : ℝ) : ℂ) =
      ((1 / (5 * Real.pi * (n : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hpref_real
  rw [hpref_cast]
  push_cast
  ring

end Papers.arxiv_2501_00182
