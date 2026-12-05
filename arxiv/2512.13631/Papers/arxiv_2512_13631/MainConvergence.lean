module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_13631.Convergence
public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.StabilityWitness
public import Papers.arxiv_2512_13631.TruncationError

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# End-to-End TTSM Convergence Theorems (Theorem 5.2 wired to Lemma 5.1)

This module combines the abstract convergence analysis of `Convergence.lean` with the concrete
algebraic and spectral truncation-error estimates of `TruncationError.lean` (Lemma 5.1) to produce
end-to-end statements of Theorem 5.2 from He, Li, and Ekici, *Torus Time-Spectral Method for
Quasi-Periodic Problems* (`arXiv:2512.13631v1`):

* Nonlinear local convergence and uniqueness in a grid-size-independent closed ball:
  * `theorem_5_2_algebraic_Cs_log`: sharp $C^s$ ($s \ge 2$) rate
    $O(n_1^{1-s} \log n_1 + n_2^{1-s} \log n_2)$.
  * `theorem_5_2_algebraic_Cs_succ`: exact Eq. `eq:convergence-algebraic` rate
    $O(n_1^{1-s} + n_2^{1-s})$ under $C^{s+1}$ regularity.
  * `theorem_5_2_spectral_half_rho`, `theorem_5_2_spectral_sub_half_rho`,
    `theorem_5_2_spectral_wider_strip`: sharp half-width $\rho / 2$ spectral convergence rates for
    strip-analytic torus solutions.
* Affine/linear global uniqueness and end-to-end convergence (`theorem_5_2_linear_algebraic_Cs_log`,
  `theorem_5_2_linear_algebraic_Cs_succ`, `theorem_5_2_linear_spectral_sub_half_rho`).
* Full joint non-vacuity of all end-to-end Theorem 5.2 hypotheses on a genuinely nonlinear,
  non-constant torus problem (`theorem_5_2_end_to_end_nonlinear_nonvacuous`).
* Rational independence of the large-frequency-ratio benchmark pair `(2π / 100, 1)` from Section 6.1
  (`rationallyIndependent_large_ratio`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Private asymptotic envelope helpers -/

private theorem theorem_5_2_asymptotic_from_ge {n : ℕ} {ω₁ ω₂ : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar)
    {C_t : ℝ} (hCt : 0 ≤ C_t) {E : ℕ → ℕ → ℝ}
    (hE : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C_t * E n₁ n₂)
    (hE_tendsto : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ → E n₁ n₂ ≤ ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ C * E n₁ n₂ := by
  let B : ℕ → ℕ → ℝ := fun n₁ n₂ ↦
    if 3 ≤ n₁ ∧ 3 ≤ n₂ then C_t * E n₁ n₂ else ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖
  have hB : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ B n₁ n₂ := by
    intro n₁ n₂ ho₁ ho₂
    dsimp only [B]
    split_ifs with h
    · exact hE n₁ n₂ ho₁ ho₂ h.1 h.2
    · exact le_rfl
  have hB_tendsto : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ → B n₁ n₂ ≤ ε := by
    intro ε hε
    obtain ⟨N_E, hNE⟩ := hE_tendsto (ε / (C_t + 1)) (div_pos hε (by linarith))
    refine ⟨max N_E 3, fun n₁ n₂ ho₁ ho₂ h1 h2 ↦ ?_⟩
    have h3 : 3 ≤ n₁ ∧ 3 ≤ n₂ := ⟨(le_max_right _ _).trans h1, (le_max_right _ _).trans h2⟩
    have hle := hNE n₁ n₂ ho₁ ho₂ ((le_max_left _ _).trans h1) ((le_max_left _ _).trans h2)
    simp only [B, h3, and_self, ite_true]
    have hC_le : C_t * (ε / (C_t + 1)) ≤ ε := by
      have hpos : 0 < C_t + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hle hCt).trans hC_le
  obtain ⟨δ, hδ, C₀, hC₀, N₀, hmain⟩ := theorem_5_2_asymptotic hstab hc1 hB hB_tendsto
  refine ⟨δ, hδ, C₀ * C_t, mul_nonneg hC₀ hCt, max N₀ 3, fun n₁ n₂ ho₁ ho₂ h1 h2 ↦ ?_⟩
  have h3 : 3 ≤ n₁ ∧ 3 ≤ n₂ := ⟨(le_max_right _ _).trans h1, (le_max_right _ _).trans h2⟩
  obtain ⟨huniq, hbd⟩ := hmain n₁ n₂ ho₁ ho₂
    ((le_max_left _ _).trans h1) ((le_max_left _ _).trans h2)
  refine ⟨huniq, fun qHat hmem hres ↦ ?_⟩
  have h := hbd qHat hmem hres
  simp only [B, h3, and_self, ite_true] at h
  simpa [mul_assoc] using h

private theorem log_div_le_two_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx_pos.le]; ring
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
  rw [hlog_sq, div_le_div_iff₀ hx_pos hsq_pos]
  have hsq_mul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  nlinarith [Real.sqrt_nonneg x]

private theorem tendsto_zpow_mul_log {s : ℕ} (hs : 2 ≤ s) :
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₁ ≤ n₁ → N₁ ≤ n₂ →
      (n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
        (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ) ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 / ε) ^ 2)
  refine ⟨max M 3, fun n₁ n₂ _ _ h1 h2 ↦ ?_⟩
  have hterm : ∀ N : ℕ, max M 3 ≤ N →
      (N : ℝ) ^ (1 - (s : ℤ)) * Real.log (N : ℝ) ≤ ε / 2 := by
    intro N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hexp_le : (N : ℝ) ^ (1 - (s : ℤ)) ≤ (N : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hN1 (by omega)
    have hstep1 : (N : ℝ) ^ (1 - (s : ℤ)) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) / (N : ℝ) := by
      calc (N : ℝ) ^ (1 - (s : ℤ)) * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ (-1 : ℤ) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le hlog_nn
        _ = Real.log (N : ℝ) / (N : ℝ) := by rw [zpow_neg_one, inv_mul_eq_div]
    have hgt : (4 / ε) ^ 2 < (N : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
    have hsqrt_gt : 4 / ε < Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hgt
    have hdiv_le : 2 / Real.sqrt (N : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hNpos) (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hsqrt_gt
      linarith
    exact hstep1.trans ((log_div_le_two_div_sqrt hN1).trans hdiv_le)
  linarith [hterm n₁ h1, hterm n₂ h2]

private theorem tendsto_zpow {s : ℕ} (hs : 2 ≤ s) :
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₁ ≤ n₁ → N₁ ≤ n₂ →
      (n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ)) ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  refine ⟨max M 3, fun n₁ n₂ _ _ h1 h2 ↦ ?_⟩
  have hterm : ∀ N : ℕ, max M 3 ≤ N → (N : ℝ) ^ (1 - (s : ℤ)) ≤ ε / 2 := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hexp_le : (N : ℝ) ^ (1 - (s : ℤ)) ≤ (N : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hN1 (by omega)
    have hgt : 2 / ε < (N : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
    have hinv : (N : ℝ) ^ (-1 : ℤ) ≤ ε / 2 := by
      rw [zpow_neg_one, ← one_div, div_le_div_iff₀ hNpos (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith
    exact hexp_le.trans hinv
  linarith [hterm n₁ h1, hterm n₂ h2]

private theorem tendsto_mul_exp {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₁ ≤ n₁ → N₁ ≤ n₂ →
      (n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
        (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ)) ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / (ρ ^ 2 * ε))
  refine ⟨max M 3, fun n₁ n₂ _ _ h1 h2 ↦ ?_⟩
  have hterm : ∀ N : ℕ, max M 3 ≤ N → (N : ℝ) * Real.exp (-(ρ / 2) * (N : ℝ)) ≤ ε / 2 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set x : ℝ := (ρ / 2) * (N : ℝ)
    have hx : 0 ≤ x := by positivity
    have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hgt : 16 / (ρ ^ 2 * ε) < (N : ℝ) :=
      lt_of_lt_of_le hM (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
    have hN_mul : 16 < ρ ^ 2 * ε * (N : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < ρ ^ 2 * ε)).mp hgt
      linarith
    have hbound : (N : ℝ) * Real.exp (-x) ≤ ε / 2 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
      have hstep : (N : ℝ) ≤ (ε / 2) * (x ^ 2 / 2) := by
        have hx2 : (ε / 2) * (x ^ 2 / 2) = (ρ ^ 2 * ε * (N : ℝ)) * (N : ℝ) / 16 := by
          dsimp only [x]; ring
        rw [hx2]
        nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
    simpa [x, neg_mul] using hbound
  linarith [hterm n₁ h1, hterm n₂ h2]

private theorem tendsto_exp_min {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₁ ≤ n₁ → N₁ ≤ n₂ →
      Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)) ≤ ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ρ' * ε))
  refine ⟨max M 3, fun n₁ n₂ _ _ h1 h2 ↦ ?_⟩
  have hmin_ge : max M 3 ≤ min n₁ n₂ := le_min h1 h2
  have hgt : 1 / (ρ' * ε) < ((min n₁ n₂ : ℕ) : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr ((le_max_left _ _).trans hmin_ge))
  have hmul : 1 < ε * (ρ' * ((min n₁ n₂ : ℕ) : ℝ)) := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < ρ' * ε)).mp hgt
    linarith
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  have hexp : ρ' * ((min n₁ n₂ : ℕ) : ℝ) ≤ Real.exp (ρ' * ((min n₁ n₂ : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (ρ' * ((min n₁ n₂ : ℕ) : ℝ))]
  exact hmul.le.trans ((mul_le_mul_of_nonneg_left hexp hε.le).trans_eq (mul_comm _ _))

/-! ### End-to-end Theorem 5.2 (Nonlinear local uniqueness and convergence rates) -/

/-- **Theorem 5.2 (end-to-end nonlinear convergence, sharp $C^s$ rate with $\log$)**:
combining Lemma 5.1 (`lemma_5_1_algebraic_Cs_log`) and Banach fixed-point convergence
(`theorem_5_2_asymptotic`), under uniform inf--sup stability of `𝓙⋆`, uniform `C¹` regularity of
`f` near `q⋆`, and `C^s` (`s ≥ 2`) slice regularity with bounded `s`-th derivatives, there exist
`δ > 0`, `C ≥ 0`, and `N₁` such that for all odd `n₁, n₂ ≥ N₁`, there is a unique discrete TTSM
solution `q̂ ∈ closedBall (sampleTorus n₁ n₂ q⋆) δ`, satisfying
`‖q̂ - v̂‖_∞ ≤ C (n₁^{1 - s} log n₁ + n₂^{1 - s} log n₂)`. -/
theorem theorem_5_2_algebraic_Cs_log {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ s (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ s (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M)
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
                C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
                     (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_algebraic_Cs_log hs hq h1 h2 hM1 hM2
  exact theorem_5_2_asymptotic_from_ge hstab hc1 hCt hE (tendsto_zpow_mul_log hs)

/-- **Theorem 5.2 (end-to-end nonlinear convergence, exact Eq. `eq:convergence-algebraic` rate on
$C^{s+1}$ data)**: under `C^{s+1}` (`s ≥ 2`) slice regularity, uniform inf--sup stability, and
uniform `C¹` forcing near `q⋆`, the locally unique discrete TTSM solution satisfies
`‖q̂ - v̂‖_∞ ≤ C (n₁^{1 - s} + n₂^{1 - s})` without a logarithmic factor. -/
theorem theorem_5_2_algebraic_Cs_succ {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M)
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
                C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ))) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_algebraic_Cs_succ hs hq h1 h2 hM1 hM2
  exact theorem_5_2_asymptotic_from_ge hstab hc1 hCt hE (tendsto_zpow hs)

/-- **Theorem 5.2 (end-to-end nonlinear spectral convergence at exact half-width rate `ρ / 2`)**:
for strip-analytic `q⋆` on `{|Im z| < ρ}`, uniform inf--sup stability, and uniform `C¹` forcing,
the locally unique discrete TTSM solution satisfies
`‖q̂ - v̂‖_∞ ≤ C (n₁ exp(-(ρ/2) n₁) + n₂ exp(-(ρ/2) n₂))`. -/
theorem theorem_5_2_spectral_half_rho {n : ℕ} {ω₁ ω₂ ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ))
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
                C * ((n₁ : ℝ) * Real.exp (-(ρ / 2) * (n₁ : ℝ)) +
                     (n₂ : ℝ) * Real.exp (-(ρ / 2) * (n₂ : ℝ))) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_spectral_half_rho hρ hM hq h1 h2
  exact theorem_5_2_asymptotic_from_ge hstab hc1 hCt hE (tendsto_mul_exp hρ)

/-- **Theorem 5.2 (end-to-end nonlinear spectral convergence at any sub-half-width rate
`0 < ρ' < ρ / 2`)**: sharp exponential repair of Eq. `eq:convergence-spectral`, giving
`‖q̂ - v̂‖_∞ ≤ C exp(-ρ' min(n₁, n₂))`. -/
theorem theorem_5_2_spectral_sub_half_rho {n : ℕ} {ω₁ ω₂ ρ M ρ' : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hρ'0 : 0 < ρ') (hρ' : ρ' < ρ / 2)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ))
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
                C * Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_spectral_sub_half_rho hρ hM hρ'0 hρ' hq h1 h2
  exact theorem_5_2_asymptotic_from_ge hstab hc1 hCt hE (tendsto_exp_min hρ'0)

/-- **Theorem 5.2 (end-to-end nonlinear spectral convergence on a strictly wider strip `ρ₀ > ρ`)**:
pure exponential decay `‖q̂ - v̂‖_∞ ≤ C exp(-(ρ / 2) min(n₁, n₂))`. -/
theorem theorem_5_2_spectral_wider_strip {n : ℕ} {ω₁ ω₂ ρ ρ₀ M : ℝ}
    (hρ : 0 < ρ) (hρ₀ : ρ < ρ₀) (hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    {df : (Fin n → ℝ) → ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ₀ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ₀ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ))
    (hstab : UniformInfSupStable ω₁ ω₂ df qStar)
    (hc1 : UniformC1NearTorus f df qStar) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      N₁ ≤ n₁ → N₁ ≤ n₂ →
        (∃! qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ ∧
            ttsmResidual ω₁ ω₂ f qHat = 0) ∧
        ∀ qHat : StackedVec n₁ n₂ n,
          qHat ∈ Metric.closedBall (sampleTorus n₁ n₂ qStar) δ →
            ttsmResidual ω₁ ω₂ f qHat = 0 →
              ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
                C * Real.exp (-(ρ / 2) * ((min n₁ n₂ : ℕ) : ℝ)) :=
  theorem_5_2_spectral_sub_half_rho (by linarith) hM (by linarith) (by linarith)
    hq h1 h2 hstab hc1

/-! ### End-to-end Theorem 5.2 (Affine / linear global uniqueness and convergence) -/

private theorem theorem_5_2_linear_from_ge {n : ℕ} {ω₁ ω₂ : ℝ}
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    (qStar : ℝ → ℝ → (Fin n → ℝ))
    (hstab : UniformInfSupStable ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar)
    {C_t : ℝ} (hCt : 0 ≤ C_t) {E : ℕ → ℕ → ℝ}
    (hE : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → 3 ≤ n₁ → 3 ≤ n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ C_t * E n₁ n₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
      (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
      ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
        ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤ C * E n₁ n₂ := by
  let B : ℕ → ℕ → ℝ := fun n₁ n₂ ↦
    if 3 ≤ n₁ ∧ 3 ≤ n₂ then C_t * E n₁ n₂ else ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖
  have hB : ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ →
      ‖nodalTruncationError n₁ n₂ ω₁ ω₂ f qStar‖ ≤ B n₁ n₂ := by
    intro n₁ n₂ ho₁ ho₂
    dsimp only [B]
    split_ifs with h
    · exact hE n₁ n₂ ho₁ ho₂ h.1 h.2
    · exact le_rfl
  obtain ⟨C₀, hC₀, N₀, hmain⟩ := theorem_5_2_linear_asymptotic hf qStar hstab hB
  refine ⟨C₀ * C_t, mul_nonneg hC₀ hCt, max N₀ 3, fun n₁ n₂ ho₁ ho₂ h1 h2 ↦ ?_⟩
  have h3 : 3 ≤ n₁ ∧ 3 ≤ n₂ := ⟨(le_max_right _ _).trans h1, (le_max_right _ _).trans h2⟩
  obtain ⟨huniq, hbd⟩ := hmain n₁ n₂ ho₁ ho₂
    ((le_max_left _ _).trans h1) ((le_max_left _ _).trans h2)
  refine ⟨huniq, fun qHat hres ↦ ?_⟩
  have h := hbd qHat hres
  simp only [B, h3, and_self, ite_true] at h
  simpa [mul_assoc] using h

/-- **Theorem 5.2 (affine/linear, global uniqueness, sharp $C^s$ rate with $\log$)**: -/
theorem theorem_5_2_linear_algebraic_Cs_log {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ s (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ s (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M)
    (hstab : UniformInfSupStable ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
      (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
      ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
        ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
          C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₁ : ℝ) +
               (n₂ : ℝ) ^ (1 - (s : ℤ)) * Real.log (n₂ : ℝ)) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_algebraic_Cs_log hs hq h1 h2 hM1 hM2
  exact theorem_5_2_linear_from_ge hf qStar hstab hCt hE

/-- **Theorem 5.2 (affine/linear, global uniqueness, exact $C^{s+1}$ rate without $\log$)**: -/
theorem theorem_5_2_linear_algebraic_Cs_succ {n s : ℕ} (hs : 2 ≤ s) {ω₁ ω₂ M : ℝ}
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₁ ↦ qStar θ₁ θ₂ a))
    (h2 : ∀ θ₁ a, ContDiff ℝ (s + 1 : ℕ) (fun θ₂ ↦ qStar θ₁ θ₂ a))
    (hM1 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ M)
    (hM2 : ∀ θ₁ θ₂ a, |iteratedDeriv (s + 1) (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ M)
    (hstab : UniformInfSupStable ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
      (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
      ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
        ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
          C * ((n₁ : ℝ) ^ (1 - (s : ℤ)) + (n₂ : ℝ) ^ (1 - (s : ℤ))) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_algebraic_Cs_succ hs hq h1 h2 hM1 hM2
  exact theorem_5_2_linear_from_ge hf qStar hstab hCt hE

/-- **Theorem 5.2 (affine/linear, global uniqueness, spectral sub-half-width rate)**: -/
theorem theorem_5_2_linear_spectral_sub_half_rho {n : ℕ} {ω₁ ω₂ ρ M ρ' : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hρ'0 : 0 < ρ') (hρ' : ρ' < ρ / 2)
    {A : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ} {b : ℝ → ℝ → (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ)}
    (hf : ∀ y θ₁ θ₂, f y θ₁ θ₂ = (A θ₁ θ₂).mulVec y + b θ₁ θ₂)
    {qStar : ℝ → ℝ → (Fin n → ℝ)}
    (hq : SolvesTorusInvariance ω₁ ω₂ f qStar)
    (h1 : ∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ))
    (h2 : ∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ M F ∧ ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ))
    (hstab : UniformInfSupStable ω₁ ω₂ (fun _ θ₁ θ₂ ↦ A θ₁ θ₂) qStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n₁ n₂ : ℕ, Odd n₁ → Odd n₂ → N₀ ≤ n₁ → N₀ ≤ n₂ →
      (∃! qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0) ∧
      ∀ qHat : StackedVec n₁ n₂ n, ttsmResidual ω₁ ω₂ f qHat = 0 →
        ‖qHat - sampleTorus n₁ n₂ qStar‖ ≤
          C * Real.exp (-ρ' * ((min n₁ n₂ : ℕ) : ℝ)) := by
  obtain ⟨C_t, hCt, hE⟩ := lemma_5_1_spectral_sub_half_rho hρ hM hρ'0 hρ' hq h1 h2
  exact theorem_5_2_linear_from_ge hf qStar hstab hCt hE

/-! ### Full end-to-end joint non-vacuity on a genuinely nonlinear torus problem -/

private theorem abs_iteratedDeriv_sin_le_one (k : ℕ) (θ : ℝ) :
    |iteratedDeriv k Real.sin θ| ≤ 1 := by
  have hgen : ∀ m : ℕ, (∀ t, iteratedDeriv m Real.sin t = Real.sin t) ∨
      (∀ t, iteratedDeriv m Real.sin t = Real.cos t) ∨
      (∀ t, iteratedDeriv m Real.sin t = -Real.sin t) ∨
      (∀ t, iteratedDeriv m Real.sin t = -Real.cos t) := by
    intro m
    induction m with
    | zero => exact Or.inl fun _ ↦ by simp
    | succ m ih =>
      rcases ih with h | h | h | h
      · exact Or.inr (Or.inl fun t ↦ by rw [iteratedDeriv_succ, funext h, Real.deriv_sin])
      · exact Or.inr (Or.inr (Or.inl fun t ↦ by rw [iteratedDeriv_succ, funext h, Real.deriv_cos]))
      · refine Or.inr (Or.inr (Or.inr fun t ↦ ?_))
        rw [iteratedDeriv_succ, funext h]
        exact ((Real.hasDerivAt_sin t).neg).deriv
      · refine Or.inl fun t ↦ ?_
        rw [iteratedDeriv_succ, funext h]
        exact (((Real.hasDerivAt_cos t).neg).deriv).trans (neg_neg _)
  rcases hgen k with h | h | h | h
  · rw [h]; exact Real.abs_sin_le_one θ
  · rw [h]; exact Real.abs_cos_le_one θ
  · rw [h, abs_neg]; exact Real.abs_sin_le_one θ
  · rw [h, abs_neg]; exact Real.abs_cos_le_one θ

private theorem norm_complex_sin_le_exp_of_im_le {ρ : ℝ} {z : ℂ} (hz : |z.im| ≤ ρ) :
    ‖Complex.sin z‖ ≤ Real.exp ρ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have hle1 : Real.exp z.im ≤ Real.exp ρ := Real.exp_le_exp.mpr ((le_abs_self _).trans hz)
  have hle2 : Real.exp (-z.im) ≤ Real.exp ρ := Real.exp_le_exp.mpr ((neg_le_abs _).trans hz)
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  calc ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp ρ + Real.exp ρ) / 2 := by linarith
    _ = Real.exp ρ := by ring

/-- Joint non-vacuity of all end-to-end Theorem 5.2 hypotheses (both `C^s`/`C^{s+1}` algebraic
and strip-analytic) on the genuinely nonlinear, non-constant torus problem
`q⋆(θ₁, θ₂) = sin θ₁`, `f(y, θ₁, θ₂) = -y + (y - sin θ₁)² + cos θ₁ + sin θ₁`, with
`ω₁ = 1`, `ω₂ = 0`. -/
theorem theorem_5_2_end_to_end_nonlinear_nonvacuous :
    let qStar : ℝ → ℝ → (Fin 1 → ℝ) := fun θ₁ _ _ ↦ Real.sin θ₁
    let f : (Fin 1 → ℝ) → ℝ → ℝ → (Fin 1 → ℝ) :=
      fun y θ₁ _ _ ↦ -(y 0) + (y 0 - Real.sin θ₁) ^ 2 + Real.cos θ₁ + Real.sin θ₁
    let df : (Fin 1 → ℝ) → ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun y θ₁ _ ↦ Matrix.of fun _ _ ↦ -1 + 2 * (y 0 - Real.sin θ₁)
    SolvesTorusInvariance 1 0 f qStar ∧
    UniformInfSupStable 1 0 df qStar ∧
    UniformC1NearTorus f df qStar ∧
    (∀ s : ℕ,
      (∀ θ₂ a, ContDiff ℝ s (fun θ₁ ↦ qStar θ₁ θ₂ a)) ∧
      (∀ θ₁ a, ContDiff ℝ s (fun θ₂ ↦ qStar θ₁ θ₂ a)) ∧
      (∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ θ₂ a) θ₁| ≤ 1) ∧
      (∀ θ₁ θ₂ a, |iteratedDeriv s (fun θ ↦ qStar θ₁ θ a) θ₂| ≤ 1)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      (∀ θ₂ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ (Real.exp ρ) F ∧
        ∀ θ₁ : ℝ, F θ₁ = (qStar θ₁ θ₂ a : ℂ)) ∧
      (∀ θ₁ a, ∃ F : ℂ → ℂ, IsStripAnalytic ρ (Real.exp ρ) F ∧
        ∀ θ₂ : ℝ, F θ₂ = (qStar θ₁ θ₂ a : ℂ))) ∧
    qStar (Real.pi / 2) 0 0 ≠ qStar 0 0 0 ∧
    df (fun _ ↦ 1) 0 0 ≠ df (fun _ ↦ 0) 0 0 := by
  intro qStar f df
  have hlin_eq : ∀ n₁ n₂ : ℕ,
      linearizedOp n₁ n₂ 1 0 df qStar =
        linearizedOp n₁ n₂ 1 0 (fun _ _ _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) qStar := by
    intro n₁ n₂
    rw [linearizedOp_def, linearizedOp_def]
    congr 1
    ext idx jdx
    rw [blockDiagJacobian_apply, blockDiagJacobian_apply]
    split_ifs
    · rcases idx with ⟨idx1, a⟩; rcases jdx with ⟨jdx1, b⟩
      fin_cases a; fin_cases b
      simp [df, qStar]
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [solvesTorusInvariance_iff, isDoublyPeriodic_iff]
    refine ⟨⟨fun _ θ₁ ↦ by ext _; simp [qStar, Real.sin_add_two_pi],
        fun _ _ ↦ rfl⟩, fun θ₁ θ₂ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · exact differentiableAt_pi.mpr fun _ ↦
        Real.differentiableAt_sin.comp (θ₁, θ₂) differentiableAt_fst
    · ext i; fin_cases i
      have hd1 : HasDerivAt (fun s : ℝ ↦ qStar s θ₂) (fun _ ↦ Real.cos θ₁) θ₁ :=
        hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_sin θ₁
      simp [f, qStar, hd1.deriv]
  · rw [uniformInfSupStable_iff]
    obtain ⟨c₀, hc₀, N₀, hinf⟩ := (uniformInfSupStable_iff).mp (inf_sup_D1_add_one qStar)
    refine ⟨c₀, hc₀, N₀, fun n₁ n₂ hn₁ hn₂ h1 h2 z ↦ ?_⟩
    rw [hlin_eq]
    exact hinf n₁ n₂ hn₁ hn₂ h1 h2 z
  · rw [uniformC1NearTorus_iff]
    refine ⟨⟨1, zero_lt_one, fun θ₁ θ₂ y _ ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · have hproj : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
      have hsq : HasFDerivAt (fun u : Fin 1 → ℝ ↦ (u 0 - Real.sin θ₁) ^ 2)
          ((2 * (y 0 - Real.sin θ₁)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y := by
        have hsub := hproj.sub_const (Real.sin θ₁)
        have hmul : HasFDerivAt
            (fun u : Fin 1 → ℝ ↦ (u 0 - Real.sin θ₁) * (u 0 - Real.sin θ₁))
            ((2 * (y 0 - Real.sin θ₁)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y := by
          refine (hsub.mul hsub).congr_fderiv ?_
          ext w; simp [ContinuousLinearMap.proj_apply]; ring
        exact hmul.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ sq (u 0 - Real.sin θ₁))
      have hcoord : HasFDerivAt
          (fun u : Fin 1 → ℝ ↦ -(u 0) + (u 0 - Real.sin θ₁) ^ 2 + Real.cos θ₁ + Real.sin θ₁)
          ((-1 + 2 * (y 0 - Real.sin θ₁)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) y := by
        have hsum := ((hproj.neg.add hsq).add_const (Real.cos θ₁)).add_const (Real.sin θ₁)
        refine hsum.congr_fderiv ?_
        ext w; simp [ContinuousLinearMap.proj_apply]; ring
      have hlin : (Matrix.toLin' (df y θ₁ θ₂)).toContinuousLinearMap =
          ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (-1 + 2 * (y 0 - Real.sin θ₁)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) := by
        ext w i; fin_cases i
        simp [df, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [hlin]
      exact hasFDerivAt_pi.mpr fun _ ↦ hcoord
    · refine ⟨ε / 2, half_pos hε, fun θ₁ θ₂ y hy w ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      have hy0 : |y 0 - Real.sin θ₁| ≤ ε / 2 := by
        have h := norm_le_pi_norm (y - qStar θ₁ θ₂) 0
        simpa [qStar, Real.norm_eq_abs] using h.trans hy
      have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w 0
      simp only [df, qStar, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.sub_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hrew : (-1 + 2 * (y 0 - Real.sin θ₁) - (-1 + 2 * (Real.sin θ₁ - Real.sin θ₁))) * w 0 =
          2 * (y 0 - Real.sin θ₁) * w 0 := by ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (y 0 - Real.sin θ₁), abs_nonneg (w 0)]
  · intro s
    refine ⟨fun _ _ ↦ Real.contDiff_sin.of_le le_top, fun _ _ ↦ contDiff_const,
      fun θ₁ _ _ ↦ abs_iteratedDeriv_sin_le_one s θ₁, fun θ₁ θ₂ _ ↦ ?_⟩
    cases s with
    | zero => simpa [qStar] using Real.abs_sin_le_one θ₁
    | succ k =>
      have h0 : iteratedDeriv (k + 1) (fun _ : ℝ ↦ Real.sin θ₁) θ₂ = 0 := by
        rw [iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ ↦ Real.sin θ₁) = (0 : ℝ → ℝ) :=
          funext fun _ ↦ deriv_const _ _
        rw [hd0, iteratedDeriv_const_zero]
      simp [qStar, h0]
  · intro ρ hρ
    refine ⟨fun _ _ ↦ ⟨Complex.sin, ?_, fun θ₁ ↦ by simp [qStar, Complex.ofReal_sin]⟩,
      fun θ₁ _ ↦ ⟨fun _ ↦ (Real.sin θ₁ : ℂ), ?_, fun _ ↦ rfl⟩⟩
    · rw [isStripAnalytic_iff]
      refine ⟨fun z ↦ Complex.sin_add_two_pi z,
        Complex.differentiable_sin.differentiableOn,
        fun z hz ↦ norm_complex_sin_le_exp_of_im_le hz.le⟩
    · rw [isStripAnalytic_iff]
      refine ⟨fun _ ↦ rfl, differentiableOn_const _, fun _ _ ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Real.abs_sin_le_one θ₁).trans (Real.one_le_exp hρ.le)
  · simp [qStar, Real.sin_pi_div_two, Real.sin_zero]
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [df, Real.sin_zero] at h00

/-! ### Section 6.1: Large-frequency-ratio benchmark rational independence -/

/-- Rational independence of the large-frequency-ratio benchmark pair `(2π / 100, 1)`
(Section 6.1, line 577). -/
theorem rationallyIndependent_large_ratio :
    RationallyIndependent ![(2 * Real.pi / 100 : ℝ), 1] := by
  rw [rationallyIndependent_iff]
  intro k hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hk
  have hk0 : k 0 = 0 := by
    by_contra h0
    have h0r : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
    have hpi : Real.pi = (((-50 * (k 1 : ℚ)) / (k 0 : ℚ) : ℚ) : ℝ) := by
      push_cast
      field_simp [h0r]
      linarith
    exact irrational_pi.ne_rat ((-50 * (k 1 : ℚ)) / (k 0 : ℚ)) hpi
  have hk1 : k 1 = 0 := by
    rw [hk0, Int.cast_zero, zero_mul, zero_add] at hk
    exact Int.cast_eq_zero.mp hk
  ext i
  fin_cases i <;> simp [hk0, hk1]

end

end

end Papers.arxiv_2512_13631
