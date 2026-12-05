module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, Tanay Wakhare, "A divisor generating $q$-series and
   cumulants arising from random graphs", arXiv:2501.15869, https://arxiv.org/abs/2501.15869.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Probability.Moments.ComplexMGF
public import Papers.arxiv_2501_15869.BellAndUchimura
public import Papers.arxiv_2501_15869.RandomAcyclicDigraph

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# General Cumulant Limit Theorem for Random Acyclic Digraphs

This module formalizes the general $t$-th cumulant limit theorem for the Simon--Crippa--Collenberg
random variable $\gamma_n^*(1)$ and its shifted counterpart $Z_n = n - \gamma_n^*(1)$ in
Agarwal--Bhoria--Eyyunni--Maji--Wakhare (`ABEMW1.tex`, `arXiv:2501.15869`):

1. **Exact $q$-Pochhammer representation of $Z_{n+1}$ and its complex MGF**:
   `Digraph.sccProb_sub_eq_qPochhammer`,
   `Digraph.complexMGF_shiftedGammaStar_eq_sum_qPochhammer`.
2. **Uniform and pointwise MGF convergence (`\eqref{mgf2}`, `\eqref{mgf3}`)**:
   `Digraph.tendstoUniformlyOn_complexMGF_shiftedGammaStar` on `Metric.ball 0 r` whenever
   $(1 - p) e^r < 1$, and pointwise `Digraph.tendsto_complexMGF_shiftedGammaStar` whenever
   $\lVert e^z (1 - p) \rVert < 1$.
3. **Complex CGF exponential identity (`\eqref{cgf1}`)**:
   `QSeries.exp_tsum_divisorGenSeries_eq_uchimuraComplexPGF` proving
   $\exp(\sum_{t=1}^\infty K_t(q) z^t / t!) = G(e^z, q)$ for $\lVert q \rVert < 1$ and
   $\lVert q \rVert e^{\lVert z \rVert} < 1$.
4. **Holomorphic derivative transfer and `logDeriv` convergence**:
   `Digraph.tendstoLocallyUniformlyOn_iteratedDeriv`,
   `Digraph.eventually_norm_complexMGF_shiftedGammaStar_ge`,
   `Digraph.tendstoLocallyUniformlyOn_logDeriv_complexMGF_shiftedGammaStar`, and
   `Digraph.tendsto_iteratedDeriv_logDeriv_complexMGF_shiftedGammaStar`.
5. **General cumulant limit theorems**:
   `Digraph.cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF`,
   `Digraph.tendsto_cumulant_shiftedGammaStar` ($\kappa_t(Z_{n+1}) \to K_t(1-p)$ for all $t \ge 1$),
   `Digraph.tendsto_cumulant_gammaStar` ($\kappa_t(\gamma_{n+1}^*(1)) \to (-1)^t K_t(1-p)$ for all
   $t > 1$), and the sixth-order witness `Digraph.tendsto_cumulant_gammaStar_one_half_six`.

## Main declarations

* `QSeries.exp_tsum_divisorGenSeries_eq_uchimuraComplexPGF`.
* `Digraph.sccProb_sub_eq_qPochhammer`, `Digraph.complexMGF_shiftedGammaStar_eq_sum_qPochhammer`.
* `Digraph.tendstoUniformlyOn_complexMGF_shiftedGammaStar`,
  `Digraph.tendsto_complexMGF_shiftedGammaStar`.
* `Digraph.tendstoLocallyUniformlyOn_iteratedDeriv`,
  `Digraph.eventually_norm_complexMGF_shiftedGammaStar_ge`,
  `Digraph.tendstoLocallyUniformlyOn_logDeriv_complexMGF_shiftedGammaStar`,
  `Digraph.tendsto_iteratedDeriv_logDeriv_complexMGF_shiftedGammaStar`.
* `Digraph.cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF`,
  `Digraph.tendsto_cumulant_shiftedGammaStar`, `Digraph.tendsto_cumulant_gammaStar`,
  `Digraph.tendsto_cumulant_gammaStar_one_half_six`.

## Source correspondence

* `ABEMW1.tex`:
  - Equation `\eqref{cgf1}` (lines 677--685):
    `QSeries.exp_tsum_divisorGenSeries_eq_uchimuraComplexPGF`.
  - Equations `\eqref{mgf2}` and `\eqref{mgf3}` (lines 692--727):
    `Digraph.sccProb_sub_eq_qPochhammer`, `Digraph.complexMGF_shiftedGammaStar_eq_sum_qPochhammer`,
    `Digraph.tendstoUniformlyOn_complexMGF_shiftedGammaStar`,
    `Digraph.tendsto_complexMGF_shiftedGammaStar`.
  - Theorem `\ref{Conjecture}` (lines 341--346), `\eqref{Conjecture in term of Y_n}` (line 636),
    and concluding cumulant formula (line 760) in Section `\label{general case}` (lines 623--729):
    `Digraph.tendsto_iteratedDeriv_logDeriv_complexMGF_shiftedGammaStar`,
    `Digraph.cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF`,
    `Digraph.tendsto_cumulant_shiftedGammaStar`, `Digraph.tendsto_cumulant_gammaStar`,
    `Digraph.tendsto_cumulant_gammaStar_one_half_six`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15869

open Filter MeasureTheory _root_.Papers.arxiv_2501_15869.ProbabilityTheory
open _root_.ProbabilityTheory QSeries
open scoped Topology unitInterval

/-! ### Part 1: Complex CGF exponential identity (`\eqref{cgf1}`) -/

namespace QSeries

private lemma one_sub_norm_le_norm_one_sub_pow_succ_complex {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by
  have hpow : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le k.succ_ne_zero
  calc 1 - ‖q‖ ≤ 1 - ‖q ^ (k + 1)‖ := sub_le_sub_left hpow 1
    _ = ‖(1 : ℂ)‖ - ‖q ^ (k + 1)‖ := by rw [norm_one]
    _ ≤ ‖1 - q ^ (k + 1)‖ := norm_sub_norm_le 1 (q ^ (k + 1))

private lemma hasSum_exp_succ_div_factorial {R : Type*} [NormedField R] [NormedAlgebra ℚ R]
    [CompleteSpace R] (w : R) :
    HasSum (fun t : ℕ ↦ w ^ (t + 1) / ((t + 1).factorial : R)) (NormedSpace.exp w - 1) := by
  have hs := NormedSpace.expSeries_div_summable w
  have h := (NormedSpace.expSeries_div_hasSum_exp w).tsum_eq
  rw [hs.tsum_eq_zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  have hs' : Summable fun t : ℕ ↦ w ^ (t + 1) / ((t + 1).factorial : R) := by
    simpa only [Function.comp_def, Nat.succ_eq_add_one] using hs.comp_injective Nat.succ_injective
  exact (eq_sub_of_add_eq' h) ▸ hs'.hasSum

private lemma summable_norm_pow_succ_div_nat {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w‖ * ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      ‖(w * q ^ (p.2 + 1)) ^ (p.1 + 1) / ((p.1 + 1 : ℕ) : ℂ)‖ := by
  have h1 : Summable fun k : ℕ ↦ (‖w‖ * ‖q‖) ^ (k + 1) :=
    (summable_geometric_of_lt_one (by positivity) hwq).comp_injective Nat.succ_injective
  have h2 : Summable fun ℓ : ℕ ↦ ‖q‖ ^ ℓ := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hk1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.1
  have hqℓp : (‖q‖ ^ p.2) ^ (p.1 + 1) ≤ ‖q‖ ^ p.2 :=
    pow_le_of_le_one (pow_nonneg (norm_nonneg q) p.2) (pow_le_one₀ (norm_nonneg q) hq.le)
      (Nat.succ_ne_zero p.1)
  rw [norm_div, Complex.norm_natCast, norm_pow, norm_mul, norm_pow]
  refine (div_le_self (by positivity) hk1).trans ?_
  rw [pow_succ' ‖q‖ p.2, ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left hqℓp (by positivity)

private lemma cexp_tsum_log_one_sub_mul_pow {w q : ℂ} (hq : ‖q‖ < 1) (hwq : ‖w‖ * ‖q‖ < 1) :
    Complex.exp (∑' ℓ : ℕ, Complex.log (1 - w * q ^ (ℓ + 1))) =
      TauCeti.qPochhammerInf (w * q) q := by
  have hne : ∀ ℓ : ℕ, 1 - w * q ^ (ℓ + 1) ≠ 0 := fun ℓ h ↦ by
    have hlt : ‖w * q ^ (ℓ + 1)‖ < 1 := by
      rw [norm_mul, norm_pow, pow_succ' ‖q‖ ℓ, ← mul_assoc]
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hwq
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hlog : Summable fun ℓ : ℕ ↦ Complex.log (1 - w * q ^ (ℓ + 1)) := by
    have hs : Summable fun ℓ : ℕ ↦ -(w * q ^ (ℓ + 1)) :=
      (((summable_geometric_of_norm_lt_one hq).mul_left (w * q)).congr
        fun ℓ ↦ by rw [pow_succ' q ℓ]; ring).neg
    simpa only [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs
  have hprod : (∏' ℓ : ℕ, (1 - w * q ^ (ℓ + 1))) = TauCeti.qPochhammerInf (w * q) q := by
    rw [TauCeti.qPochhammerInf_def]
    have hmult : Multipliable fun ℓ : ℕ ↦ 1 - w * q ^ (ℓ + 1 + 1) :=
      (TauCeti.multipliable_one_sub_pow_mul hq (w * q)).congr fun _ ↦ by ring
    rw [tprod_eq_zero_mul' (f := fun ℓ : ℕ ↦ 1 - w * q ^ (ℓ + 1)) hmult]
    exact congrArg₂ (· * ·) (by ring) (tprod_congr fun _ ↦ by ring)
  rw [Complex.cexp_tsum_eq_tprod hne hlog, hprod]

/-- **Complex CGF exponential identity**: for $\lVert q \rVert < 1$ and
$\lVert q \rVert e^{\lVert z \rVert} < 1$,
$\exp\!\left(\sum_{t=1}^{\infty} K_t(q) \frac{z^t}{t!}\right) = G(e^z, q)$. -/
theorem exp_tsum_divisorGenSeries_eq_uchimuraComplexPGF {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖q‖ * Real.exp ‖z‖ < 1) :
    Complex.exp
        (∑' t : ℕ, divisorGenSeries (t + 1) q * z ^ (t + 1) / ((t + 1).factorial : ℂ)) =
      uchimuraComplexPGF q z := by
  let F : ℕ → ℕ → ℂ := fun t k ↦
    (z ^ (t + 1) / ((t + 1).factorial : ℂ)) *
      (((k + 1 : ℕ) : ℂ) ^ t * q ^ (k + 1) / (1 - q ^ (k + 1)))
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hF_swap_norm : Summable fun p : ℕ × ℕ ↦ ‖F p.2 p.1‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun k ↦ ?_, ?_⟩
    · have hexp : Summable fun t : ℕ ↦
          (‖z‖ * ((k + 1 : ℕ) : ℝ)) ^ (t + 1) / ((t + 1).factorial : ℝ) := by
        simpa only [Function.comp_def, Nat.succ_eq_add_one] using
          (NormedSpace.expSeries_div_summable
            (‖z‖ * ((k + 1 : ℕ) : ℝ))).comp_injective Nat.succ_injective
      refine (hexp.mul_left (‖q ^ (k + 1) / (1 - q ^ (k + 1))‖ / ((k + 1 : ℕ) : ℝ))).congr
        fun t ↦ ?_
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [F]
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, mul_pow,
        pow_succ ((k + 1 : ℕ) : ℝ) t]
      field_simp [hkpos]
    · have hmaj : Summable fun k : ℕ ↦ (1 - ‖q‖)⁻¹ * (‖q‖ * Real.exp ‖z‖) ^ (k + 1) :=
        ((summable_geometric_of_lt_one (by positivity) hz).comp_injective
          Nat.succ_injective).mul_left (1 - ‖q‖)⁻¹
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) hmaj
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hrewrite : (fun t : ℕ ↦ ‖F t k‖) = fun t : ℕ ↦
          (‖q ^ (k + 1)‖ / (‖1 - q ^ (k + 1)‖ * ((k + 1 : ℕ) : ℝ))) *
            ((‖z‖ * ((k + 1 : ℕ) : ℝ)) ^ (t + 1) / ((t + 1).factorial : ℝ)) := by
        ext t
        dsimp only [F]
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, mul_pow,
          pow_succ ((k + 1 : ℕ) : ℝ) t]
        field_simp [hkpos.ne']
      have htsum_exp : (∑' t : ℕ, (‖z‖ * ((k + 1 : ℕ) : ℝ)) ^ (t + 1) /
          ((t + 1).factorial : ℝ)) ≤ Real.exp (‖z‖ * ((k + 1 : ℕ) : ℝ)) := by
        rw [(hasSum_exp_succ_div_factorial (‖z‖ * ((k + 1 : ℕ) : ℝ))).tsum_eq,
          ← Real.exp_eq_exp_ℝ]
        linarith
      have hden : ‖1 - q ^ (k + 1)‖⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
        inv_anti₀ h1q (one_sub_norm_le_norm_one_sub_pow_succ_complex hq k)
      have hinvk : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      rw [hrewrite, tsum_mul_left]
      calc (‖q ^ (k + 1)‖ / (‖1 - q ^ (k + 1)‖ * ((k + 1 : ℕ) : ℝ))) *
              ∑' t : ℕ, (‖z‖ * ((k + 1 : ℕ) : ℝ)) ^ (t + 1) / ((t + 1).factorial : ℝ)
          ≤ (‖q‖ ^ (k + 1) * (1 - ‖q‖)⁻¹ * 1) * Real.exp (‖z‖ * ((k + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul ?_ htsum_exp (tsum_nonneg fun _ ↦ by positivity) (by positivity)
            rw [norm_pow, div_eq_mul_inv, mul_inv, ← mul_assoc]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hden (pow_nonneg (norm_nonneg q) _))
              hinvk (by positivity) (by positivity)
        _ = (1 - ‖q‖)⁻¹ * (‖q‖ * Real.exp ‖z‖) ^ (k + 1) := by
            rw [mul_one, mul_pow, mul_comm ‖z‖, ← Real.exp_nat_mul]; ring
  have hF : Summable (Function.uncurry F) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mp (hF_swap_norm.congr fun ⟨_, _⟩ ↦ rfl)).of_norm
  have hrow_t : ∀ t : ℕ, HasSum (fun k : ℕ ↦ F t k)
      (divisorGenSeries (t + 1) q * z ^ (t + 1) / ((t + 1).factorial : ℂ)) := fun t ↦ by
    have hlam := (hasSum_divisorGenSeries_lambert (Nat.succ_pos t) hq).mul_left
      (z ^ (t + 1) / ((t + 1).factorial : ℂ))
    rw [Nat.succ_sub_one, mul_comm (z ^ (t + 1) / _), mul_div_assoc'] at hlam
    exact hlam.congr_fun fun k ↦ by dsimp only [F]
  have hsum_main : (∑' t : ℕ, divisorGenSeries (t + 1) q * z ^ (t + 1) / ((t + 1).factorial : ℂ)) =
      ∑' k : ℕ, (Complex.exp (((k + 1 : ℕ) : ℂ) * z) - 1) * q ^ (k + 1) /
        (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1))) := by
    calc (∑' t : ℕ, divisorGenSeries (t + 1) q * z ^ (t + 1) / ((t + 1).factorial : ℂ))
        = ∑' t : ℕ, ∑' k : ℕ, F t k := tsum_congr fun t ↦ (hrow_t t).tsum_eq.symm
      _ = ∑' k : ℕ, ∑' t : ℕ, F t k := hF.tsum_comm.symm
      _ = ∑' k : ℕ, (Complex.exp (((k + 1 : ℕ) : ℂ) * z) - 1) * q ^ (k + 1) /
            (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1))) := by
          refine tsum_congr fun k ↦ ?_
          have hkt : (fun t : ℕ ↦ F t k) = fun t : ℕ ↦
              (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
                (((((k + 1 : ℕ) : ℂ) * z) ^ (t + 1)) / ((t + 1).factorial : ℂ)) := by
            ext t
            have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            dsimp only [F]; rw [mul_pow, pow_succ ((k + 1 : ℕ) : ℂ) t]; field_simp [hk0]
          rw [hkt, tsum_mul_left,
            (hasSum_exp_succ_div_factorial (((k + 1 : ℕ) : ℂ) * z)).tsum_eq,
            ← Complex.exp_eq_exp_ℂ]
          ring
  have hexpz_norm : ‖Complex.exp z‖ * ‖q‖ < 1 := by
    have hexpz : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (Complex.re_le_norm z)
    exact (mul_le_mul_of_nonneg_right hexpz (norm_nonneg q)).trans_lt (by linarith)
  let A : ℕ × ℕ → ℂ := fun p ↦
    (Complex.exp z * q ^ (p.2 + 1)) ^ (p.1 + 1) / ((p.1 + 1 : ℕ) : ℂ)
  let B : ℕ × ℕ → ℂ := fun p ↦ (1 * q ^ (p.2 + 1)) ^ (p.1 + 1) / ((p.1 + 1 : ℕ) : ℂ)
  have hA : Summable A := (summable_norm_pow_succ_div_nat hq hexpz_norm).of_norm
  have hB : Summable B := (summable_norm_pow_succ_div_nat hq (by simpa using hq)).of_norm
  have hcol_k : ∀ k : ℕ, (Complex.exp (((k + 1 : ℕ) : ℂ) * z) - 1) * q ^ (k + 1) /
      (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1))) = ∑' ℓ : ℕ, (A (k, ℓ) - B (k, ℓ)) := fun k ↦ by
    have hqpow : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
    have hgeo := (hasSum_geometric_of_norm_lt_one hqpow).mul_left
      ((Complex.exp (((k + 1 : ℕ) : ℂ) * z) - 1) * q ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
    rw [← div_eq_mul_inv, div_div] at hgeo
    have heq : (∑' ℓ : ℕ, (Complex.exp (((k + 1 : ℕ) : ℂ) * z) - 1) * q ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) * (q ^ (k + 1)) ^ ℓ) =
        ∑' ℓ : ℕ, (A (k, ℓ) - B (k, ℓ)) := tsum_congr fun ℓ ↦ by
      dsimp only [A, B]
      have hpow : q ^ (k + 1) * q ^ ((k + 1) * ℓ) = q ^ ((k + 1) * (ℓ + 1)) := by
        rw [← pow_add, show (k + 1) + (k + 1) * ℓ = (k + 1) * (ℓ + 1) by ring]
      rw [one_mul, Complex.exp_nat_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm (ℓ + 1) (k + 1)]
      calc (Complex.exp z ^ (k + 1) - 1) * q ^ (k + 1) / ((k + 1 : ℕ) : ℂ) * q ^ ((k + 1) * ℓ)
          = (Complex.exp z ^ (k + 1) - 1) * (q ^ (k + 1) * q ^ ((k + 1) * ℓ)) /
              ((k + 1 : ℕ) : ℂ) := by ring
        _ = (Complex.exp z ^ (k + 1) - 1) * q ^ ((k + 1) * (ℓ + 1)) / ((k + 1 : ℕ) : ℂ) := by
              rw [hpow]
        _ = _ := by ring
    rw [← hgeo.tsum_eq, heq]
  have hA_ℓ : ∀ ℓ : ℕ, (∑' k : ℕ, A (k, ℓ)) = -Complex.log (1 - Complex.exp z * q ^ (ℓ + 1)) :=
    fun ℓ ↦ by
      have hw : ‖Complex.exp z * q ^ (ℓ + 1)‖ < 1 := by
        rw [norm_mul, norm_pow, pow_succ' ‖q‖ ℓ, ← mul_assoc]
        exact (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hexpz_norm
      refine (tsum_congr fun k ↦ ?_).trans (Complex.hasSum_taylorSeries_neg_log' hw).tsum_eq
      dsimp only [A]; rw [Nat.cast_add, Nat.cast_one]
  have hB_ℓ : ∀ ℓ : ℕ, (∑' k : ℕ, B (k, ℓ)) = -Complex.log (1 - q ^ (ℓ + 1)) := fun ℓ ↦ by
    have hql : ‖q ^ (ℓ + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ℓ.succ_ne_zero
    refine (tsum_congr fun k ↦ ?_).trans (Complex.hasSum_taylorSeries_neg_log' hql).tsum_eq
    dsimp only [B]; rw [one_mul, Nat.cast_add, Nat.cast_one]
  have hA_swap : (∑' k : ℕ, ∑' ℓ : ℕ, A (k, ℓ)) = ∑' ℓ : ℕ, ∑' k : ℕ, A (k, ℓ) := hA.tsum_comm.symm
  have hB_swap : (∑' k : ℕ, ∑' ℓ : ℕ, B (k, ℓ)) = ∑' ℓ : ℕ, ∑' k : ℕ, B (k, ℓ) := hB.tsum_comm.symm
  have hsum_AB : (∑' t : ℕ, divisorGenSeries (t + 1) q * z ^ (t + 1) / ((t + 1).factorial : ℂ)) =
      (∑' ℓ : ℕ, Complex.log (1 - q ^ (ℓ + 1))) -
        ∑' ℓ : ℕ, Complex.log (1 - Complex.exp z * q ^ (ℓ + 1)) := by
    rw [hsum_main, tsum_congr hcol_k, ← (hA.sub hB).tsum_prod, hA.tsum_sub hB,
      hA.tsum_prod, hB.tsum_prod, hA_swap, hB_swap, tsum_congr hA_ℓ, tsum_congr hB_ℓ,
      tsum_neg, tsum_neg]
    ring
  have hnum := cexp_tsum_log_one_sub_mul_pow (w := (1 : ℂ)) hq (by simpa using hq)
  simp only [one_mul] at hnum
  rw [hsum_AB, Complex.exp_sub, uchimuraComplexPGF_def, hnum,
    ← cexp_tsum_log_one_sub_mul_pow hq hexpz_norm]

end QSeries

/-! ### Part 2: Exact $q$-Pochhammer representation of `complexMGF (shiftedGammaStar (n + 1))` -/

namespace Digraph

section QPochhammerMGF

private lemma qPochhammer_ofReal_pow {q : ℝ} (m k : ℕ) :
    TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) k =
      ((TauCeti.qPochhammer (q ^ (m + 1)) q k : ℝ) : ℂ) := by
  have h := (TauCeti.map_qPochhammer Complex.ofRealHom (q ^ (m + 1)) q k).symm
  change TauCeti.qPochhammer ((q ^ (m + 1) : ℝ) : ℂ) (q : ℂ) k =
    ((TauCeti.qPochhammer (q ^ (m + 1)) q k : ℝ) : ℂ) at h
  rwa [Complex.ofReal_pow] at h

/-- **Simon--Crippa--Collenberg $q$-Pochhammer representation**: for all $m \le n$,
$\mathrm{sccProb}(n + 1, q, n + 1 - m) = q^m (q^{m+1}; q)_{n - m}$. -/
theorem sccProb_sub_eq_qPochhammer {m n : ℕ} (hm : m ≤ n) (q : ℝ) :
    sccProb (n + 1) q (n + 1 - m) = q ^ m * TauCeti.qPochhammer (q ^ (m + 1)) q (n - m) := by
  have h1 : 1 ≤ n + 1 - m := by omega
  have h2 : n + 1 - m ≤ n + 1 := by omega
  rw [sccProb_def]
  simp only [h1, h2, and_self, ↓reduceIte,
    show n + 1 - (n + 1 - m) = m by omega, show n + 1 - m - 1 = n - m by omega,
    TauCeti.qPochhammer_def]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ n - m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun k hk ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · simp only [Finset.mem_range] at hk
    exact ⟨n - m - k, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hj
    rw [← pow_add, show n + 1 - j = m + 1 + (n - m - j) by omega]

/-- **Exact finite $q$-Pochhammer sum for `complexMGF` of $Z_{n+1}$**: for every $n \in \mathbb{N}$,
$p \in [0, 1]$, and $z \in \mathbb{C}$, with $q = 1 - p$,
$\mathbb{E}[e^{z Z_{n+1}}] = \sum_{m=0}^{n} e^{m z} q^m (q^{m+1}; q)_{n-m}$. -/
theorem complexMGF_shiftedGammaStar_eq_sum_qPochhammer (n : ℕ) (p : unitInterval) (z : ℂ) :
    complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
        (acyclicBinomialDigraph (n + 1) p) z =
      ∑ m ∈ Finset.range (n + 1),
        Complex.exp ((m : ℂ) * z) * ((1 - (p : ℝ) : ℝ) : ℂ) ^ m *
          TauCeti.qPochhammer (((1 - (p : ℝ) : ℝ) : ℂ) ^ (m + 1))
            ((1 - (p : ℝ) : ℝ) : ℂ) (n - m) := by
  rw [complexMGF_shiftedGammaStar_eq_sum]
  refine Finset.sum_bij (fun h _ ↦ n + 1 - h) (fun h hh ↦ ?_) (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
    (fun m hm ↦ ?_) (fun h hh ↦ ?_)
  · simp only [Finset.mem_Icc] at hh; exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_Icc] at hh₁ hh₂; omega
  · simp only [Finset.mem_range] at hm
    exact ⟨n + 1 - m, Finset.mem_Icc.mpr (by omega), by omega⟩
  · simp only [Finset.mem_Icc] at hh
    have hm : n + 1 - h ≤ n := by omega
    have hsub_cast : ((n + 1 : ℕ) : ℂ) - (h : ℂ) = ((n + 1 - h : ℕ) : ℂ) := by
      rw [← Nat.cast_sub hh.2]
    rw [hsub_cast, mul_comm z, show h = n + 1 - (n + 1 - h) by omega,
      sccProb_sub_eq_qPochhammer hm (1 - (p : ℝ)), Nat.sub_sub_self hh.2,
      Complex.ofReal_mul, Complex.ofReal_pow, ← qPochhammer_ofReal_pow (n + 1 - h) _, mul_assoc]

end QPochhammerMGF

/-! ### Part 3: Uniform and pointwise convergence of `complexMGF (Z_{n+1})` (`\eqref{mgf2}`) -/

section MGFConvergence

private lemma qPochhammer_nonneg_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ TauCeti.qPochhammer a q k ∧ TauCeti.qPochhammer a q k ≤ 1 := by
  rw [TauCeti.qPochhammer_def]
  refine ⟨Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ?_,
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr ?_) fun j _ ↦ ?_⟩
  · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans ha1
  · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans ha1
  · exact sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hq0 j))

private lemma norm_qPochhammer_pow_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m k : ℕ) :
    ‖TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) k‖ ≤ 1 := by
  have hle := qPochhammer_nonneg_le_one (pow_nonneg hq0 (m + 1)) (pow_le_one₀ hq0 hq1.le)
    hq0 hq1.le k
  rw [qPochhammer_ofReal_pow m k, Complex.norm_real, Real.norm_of_nonneg hle.1]
  exact hle.2

private lemma qPochhammerInf_ofReal_pow_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ‖TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖ ≤ 1 ∧
      0 ≤ TauCeti.qPochhammerInf (q ^ (m + 1)) q ∧
      TauCeti.qPochhammerInf (q ^ (m + 1)) q ≤ 1 ∧
      TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ) =
        ((TauCeti.qPochhammerInf (q ^ (m + 1)) q : ℝ) : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have ha0 : 0 ≤ q ^ (m + 1) := pow_nonneg hq0 _
  have ha1 : q ^ (m + 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hinf_nonneg : 0 ≤ TauCeti.qPochhammerInf (q ^ (m + 1)) q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hqnorm (q ^ (m + 1)))
      (Filter.Eventually.of_forall fun j ↦ (qPochhammer_nonneg_le_one ha0 ha1 hq0 hq1.le j).1)
  have hinf_le_one : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≤ 1 :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hqnorm (q ^ (m + 1)))
      (Filter.Eventually.of_forall fun j ↦ (qPochhammer_nonneg_le_one ha0 ha1 hq0 hq1.le j).2)
  have hcast_inf : TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ) =
      ((TauCeti.qPochhammerInf (q ^ (m + 1)) q : ℝ) : ℂ) := by
    refine tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hqc ((q : ℂ) ^ (m + 1))) ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (TauCeti.tendsto_qPochhammer hqnorm (q ^ (m + 1)))).congr
      fun j ↦ (qPochhammer_ofReal_pow m j).symm
  refine ⟨?_, hinf_nonneg, hinf_le_one, hcast_inf⟩
  rw [hcast_inf, Complex.norm_real, Real.norm_of_nonneg hinf_nonneg]
  exact hinf_le_one

private lemma norm_qPochhammer_sub_qPochhammerInf_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (m k : ℕ) :
    ‖TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) k -
        TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖ ≤ 1 := by
  have hfin := qPochhammer_nonneg_le_one (pow_nonneg hq0 (m + 1)) (pow_le_one₀ hq0 hq1.le)
    hq0 hq1.le k
  obtain ⟨_, hinf_nonneg, hinf_le_one, hcast_inf⟩ := qPochhammerInf_ofReal_pow_bounds hq0 hq1 m
  rw [qPochhammer_ofReal_pow m k, hcast_inf, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma complexMGF_shiftedGammaStar_eq_tsum (n : ℕ) (p : unitInterval) (z : ℂ) :
    complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
        (acyclicBinomialDigraph (n + 1) p) z =
      ∑' m : ℕ,
        if m ≤ n then
          Complex.exp ((m : ℂ) * z) * ((1 - (p : ℝ) : ℝ) : ℂ) ^ m *
            TauCeti.qPochhammer (((1 - (p : ℝ) : ℝ) : ℂ) ^ (m + 1))
              ((1 - (p : ℝ) : ℝ) : ℂ) (n - m)
        else 0 := by
  rw [complexMGF_shiftedGammaStar_eq_sum_qPochhammer,
    tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) h]

/-- **Uniform convergence of `complexMGF (Z_{n+1})`**: for $p \in (0, 1]$, $q = 1 - p$, and
$r \in \mathbb{R}$ with $q e^r < 1$, the complex MGF of $Z_{n+1} = (n + 1) - \gamma_{n+1}^*(1)$
converges uniformly on `Metric.ball 0 r` to Uchimura's complex PGF
`QSeries.uchimuraComplexPGF (q : ℂ)`. -/
theorem tendstoUniformlyOn_complexMGF_shiftedGammaStar {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {r : ℝ} (hqr : (1 - (p : ℝ)) * Real.exp r < 1) :
    TendstoUniformlyOn
      (fun n : ℕ ↦
        complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p))
      (uchimuraComplexPGF ((1 - (p : ℝ) : ℝ) : ℂ)) Filter.atTop (Metric.ball (0 : ℂ) r) := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  let err : ℕ → ℕ → ℝ := fun n m ↦
    (q * Real.exp r) ^ m *
      (if m ≤ n then
        ‖TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) (n - m) -
          TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖
      else ‖TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖)
  have herr_bound : ∀ n m : ℕ, ‖err n m‖ ≤ (q * Real.exp r) ^ m := fun n m ↦ by
    have hnonneg : 0 ≤ err n m := by dsimp only [err]; split_ifs <;> positivity
    rw [Real.norm_of_nonneg hnonneg]
    dsimp only [err]
    split_ifs
    · exact mul_le_of_le_one_right (by positivity)
        (norm_qPochhammer_sub_qPochhammerInf_le_one hq0 hq1 m (n - m))
    · exact mul_le_of_le_one_right (by positivity)
        (qPochhammerInf_ofReal_pow_bounds hq0 hq1 m).1
  have hbound_sum : Summable fun m : ℕ ↦ (q * Real.exp r) ^ m :=
    summable_geometric_of_lt_one (by positivity) hqr
  have herr_lim : ∀ m : ℕ, Filter.Tendsto (fun n : ℕ ↦ err n m) Filter.atTop (nhds 0) := by
    intro m
    have hsub : Filter.Tendsto (fun n : ℕ ↦ n - m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m, fun n hn ↦ by omega⟩
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ ‖TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) (n - m) -
          TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (((TauCeti.tendsto_qPochhammer hqc ((q : ℂ) ^ (m + 1))).comp hsub).sub_const
          (TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ))).norm
    have h0m : Filter.Tendsto
        (fun n : ℕ ↦ (q * Real.exp r) ^ m *
          ‖TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) (n - m) -
            TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)‖) Filter.atTop (nhds 0) := by
      simpa using h0.const_mul ((q * Real.exp r) ^ m)
    refine h0m.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    dsimp only [err]; simp only [hn, ↓reduceIte]
  have htsum_zero : Filter.Tendsto (fun n : ℕ ↦ ∑' m : ℕ, err n m) Filter.atTop (nhds 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum herr_lim
      (Filter.Eventually.of_forall herr_bound)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [htsum_zero.eventually (gt_mem_nhds hε)] with n hn z hz
  have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hzq : ‖Complex.exp z * (q : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hq0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((Complex.re_le_norm z).trans_lt hz_norm).le) hq0).trans_lt hqr
  have hexpz_le : ∀ m : ℕ, ‖Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m‖ ≤ (q * Real.exp r) ^ m := by
    intro m
    rw [Complex.exp_nat_mul, ← mul_pow, norm_pow, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg hq0, mul_comm (Real.exp z.re)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans_lt hz_norm).le) hq0) m
  let termN : ℕ → ℂ := fun m ↦
    if m ≤ n then
      Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m *
        TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) (n - m)
    else 0
  let termInf : ℕ → ℂ := fun m ↦
    Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m * TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)
  have hsumN : Summable termN :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hsumInf : Summable termInf := by
    simpa [termInf, Complex.exp_nat_mul] using summable_uchimuraPGFTerm hqc hzq
  have hterm_le : ∀ m : ℕ, ‖termN m - termInf m‖ ≤ err n m := fun m ↦ by
    dsimp only [termN, termInf, err]
    by_cases hm : m ≤ n
    · simp only [hm, ↓reduceIte, ← mul_sub]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hexpz_le m) (norm_nonneg _)
    · simp only [hm, ↓reduceIte, zero_sub, norm_neg]; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hexpz_le m) (norm_nonneg _)
  have hsum_err : Summable (err n) := hbound_sum.of_nonneg_of_le
    (fun _ ↦ by dsimp only [err]; split_ifs <;> positivity) fun m ↦ by
      have h := herr_bound n m
      rwa [Real.norm_of_nonneg (by dsimp only [err]; split_ifs <;> positivity)] at h
  rw [dist_comm, dist_eq_norm, complexMGF_shiftedGammaStar_eq_tsum,
    uchimuraComplexPGF_def, ← tsum_uchimura_pgf hqc hzq]
  have hterm_inf_eq :
      (∑' m : ℕ, Complex.exp z ^ m * (q : ℂ) ^ m *
          TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)) =
        ∑' m : ℕ, termInf m :=
    tsum_congr fun m ↦ by simp only [termInf, Complex.exp_nat_mul]
  rw [hterm_inf_eq]
  change ‖(∑' m : ℕ, termN m) - ∑' m : ℕ, termInf m‖ < ε
  rw [← hsumN.tsum_sub hsumInf]
  exact ((norm_tsum_le_tsum_norm (hsumN.sub hsumInf).norm).trans
    ((hsumN.sub hsumInf).norm.tsum_le_tsum hterm_le hsum_err)).trans_lt hn

/-- **Pointwise convergence of `complexMGF (Z_{n+1})`**: for $p \in (0, 1]$ and $z \in \mathbb{C}$
with $\lVert e^z (1 - p) \rVert < 1$,
$\mathbb{E}[e^{z Z_{n+1}}] \to G(e^z, 1 - p)$ as $n \to \infty$. -/
theorem tendsto_complexMGF_shiftedGammaStar {p : unitInterval} (hp0 : 0 < (p : ℝ)) {z : ℂ}
    (hz : ‖Complex.exp z * ((1 - (p : ℝ) : ℝ) : ℂ)‖ < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p) z)
      Filter.atTop (nhds (uchimuraComplexPGF ((1 - (p : ℝ) : ℝ) : ℂ) z)) := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hq1 : q < 1 := sub_lt_self 1 hp0
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  let F : ℕ → ℕ → ℂ := fun n m ↦
    if m ≤ n then
      Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m *
        TauCeti.qPochhammer ((q : ℂ) ^ (m + 1)) (q : ℂ) (n - m)
    else 0
  let g : ℕ → ℂ := fun m ↦
    Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m * TauCeti.qPochhammerInf ((q : ℂ) ^ (m + 1)) (q : ℂ)
  have hbound_sum : Summable fun m : ℕ ↦ ‖Complex.exp z * (q : ℂ)‖ ^ m :=
    summable_geometric_of_lt_one (norm_nonneg _) hz
  have hbound : ∀ n m : ℕ, ‖F n m‖ ≤ ‖Complex.exp z * (q : ℂ)‖ ^ m := fun n m ↦ by
    dsimp only [F]
    split_ifs
    · rw [norm_mul, Complex.exp_nat_mul, ← mul_pow, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) m)
        (norm_qPochhammer_pow_le_one hq0 hq1 m (n - m))
    · rw [norm_zero]; positivity
  have hab : ∀ m : ℕ, Filter.Tendsto (fun n : ℕ ↦ F n m) Filter.atTop (nhds (g m)) := fun m ↦ by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ n - m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m, fun n hn ↦ by omega⟩
    have hlim := ((TauCeti.tendsto_qPochhammer hqc ((q : ℂ) ^ (m + 1))).comp hsub).const_mul
      (Complex.exp ((m : ℂ) * z) * (q : ℂ) ^ m)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    dsimp only [F, Function.comp_apply]; simp only [hn, ↓reduceIte]
  have hlim :=
    tendsto_tsum_of_dominated_convergence hbound_sum hab (Filter.Eventually.of_forall hbound)
  have hg_eq : (∑' m : ℕ, g m) = uchimuraComplexPGF (q : ℂ) z := by
    rw [uchimuraComplexPGF_def, ← tsum_uchimura_pgf hqc hz]
    exact tsum_congr fun m ↦ by simp only [g, Complex.exp_nat_mul]
  rw [hg_eq] at hlim
  simpa only [F, q, complexMGF_shiftedGammaStar_eq_tsum] using hlim

end MGFConvergence

/-! ### Part 4: Iterated derivatives of holomorphic limits and `logDeriv` convergence -/

section HolomorphicLimits

open scoped _root_.Papers.arxiv_2501_15869.Digraph

/-- Locally uniform convergence of holomorphic functions on an open set `U ⊆ ℂ` transfers to
every iterated derivative `iteratedDeriv k`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : Filter ι} {F : ι → ℂ → E} {f : ℂ → E}
    {U : Set ℂ} (hU : IsOpen U) (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (F n) U)
    (hf : TendstoLocallyUniformlyOn F f φ U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n)) (iteratedDeriv k f) φ U := by
  have hmain : ∀ m : ℕ,
      (∀ᶠ n in φ, DifferentiableOn ℂ (iteratedDeriv m (F n)) U) ∧
        TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv m (F n)) (iteratedDeriv m f) φ U := by
    intro m
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using ⟨hF, hf⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · filter_upwards [ih.1] with n hn
        rw [iteratedDeriv_succ]; exact hn.deriv hU
      · rw [show (fun n ↦ iteratedDeriv (m + 1) (F n)) = deriv ∘ fun n ↦ iteratedDeriv m (F n)
            from funext fun _ ↦ iteratedDeriv_succ,
          show iteratedDeriv (m + 1) f = deriv (iteratedDeriv m f) from iteratedDeriv_succ]
        exact ih.2.deriv ih.1 hU
  exact (hmain k).2

private lemma exists_pos_mul_exp_lt_one {q : ℝ} (hq1 : q < 1) :
    ∃ r : ℝ, 0 < r ∧ q * Real.exp r < 1 := by
  have htend : Filter.Tendsto (fun r : ℝ ↦ q * Real.exp r) (𝓝 0) (𝓝 q) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0)
  rcases Metric.nhds_basis_ball.eventually_iff.mp (htend.eventually (gt_mem_nhds hq1)) with
    ⟨δ, hδ0, hδ⟩
  refine ⟨δ / 2, half_pos hδ0, hδ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ0).le]
  exact half_lt_self hδ0

private lemma differentiableOn_complexMGF_shiftedGammaStar (n : ℕ) (p : unitInterval) :
    DifferentiableOn ℂ
      (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p))
      Set.univ := by
  refine differentiableOn_complexMGF.mono fun z _ ↦ ?_
  rw [Set.mem_ofPred_eq, integrableExpSet_shiftedGammaStar_eq_univ, interior_univ]
  exact Set.mem_univ _

/-- **Uniform lower bound for `complexMGF (Z_{n+1})` on `Metric.ball 0 (r / 2)`**: whenever
$p \in (0, 1]$, $r > 0$, and $(1 - p) e^r < 1$, there exists $\delta > 0$ such that eventually in
$n$, $\delta / 2 \le \lVert \mathbb{E}[e^{z Z_{n+1}}] \rVert$ uniformly on $B(0, r / 2)$. -/
theorem eventually_norm_complexMGF_shiftedGammaStar_ge {p : unitInterval} (hp0 : 0 < (p : ℝ))
    {r : ℝ} (hr : 0 < r) (hqr : (1 - (p : ℝ)) * Real.exp r < 1) :
    ∃ δ > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z ∈ Metric.ball (0 : ℂ) (r / 2),
      δ / 2 ≤ ‖complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
        (acyclicBinomialDigraph (n + 1) p) z‖ := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hqc : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact sub_lt_self 1 hp0
  have hqcr : ‖(q : ℂ)‖ * Real.exp r < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  have hsub : Metric.closedBall (0 : ℂ) (r / 2) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖uchimuraComplexPGF (q : ℂ) z‖)
      (Metric.closedBall (0 : ℂ) (r / 2)) :=
    ((differentiableOn_uchimuraComplexPGF hqc hqcr).continuousOn.mono hsub).norm
  have hne : (Metric.closedBall (0 : ℂ) (r / 2)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (half_pos hr).le⟩
  obtain ⟨z₀, hz₀, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_isMinOn hne hcont
  let δ : ℝ := ‖uchimuraComplexPGF (q : ℂ) z₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (uchimuraComplexPGF_ne_zero hqc hqcr (hsub hz₀))
  refine ⟨δ, hδ, ?_⟩
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_complexMGF_shiftedGammaStar hp0 hqr) (δ / 2) (half_pos hδ)
  filter_upwards [hunif] with n hn z hz
  have hdist : ‖uchimuraComplexPGF (q : ℂ) z -
      complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
        (acyclicBinomialDigraph (n + 1) p) z‖ < δ / 2 := by
    simpa [dist_eq_norm, q] using hn z (hsub (Metric.ball_subset_closedBall hz))
  have hmin : δ ≤ ‖uchimuraComplexPGF (q : ℂ) z‖ := hz₀_min (Metric.ball_subset_closedBall hz)
  have htri := norm_sub_norm_le (uchimuraComplexPGF (q : ℂ) z)
    (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p) z)
  linarith

/-- **Eventually holomorphic and locally uniformly convergent `logDeriv` of `complexMGF (Z_{n+1})`**
on `Metric.ball 0 (r / 2)` whenever $p \in (0, 1]$, $r > 0$, and $(1 - p) e^r < 1$. -/
theorem tendstoLocallyUniformlyOn_logDeriv_complexMGF_shiftedGammaStar {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) {r : ℝ} (hr : 0 < r) (hqr : (1 - (p : ℝ)) * Real.exp r < 1) :
    (∀ᶠ n : ℕ in Filter.atTop,
      DifferentiableOn ℂ
        (logDeriv (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
          (acyclicBinomialDigraph (n + 1) p)))
        (Metric.ball (0 : ℂ) (r / 2))) ∧
    TendstoLocallyUniformlyOn
      (fun n : ℕ ↦
        logDeriv (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
          (acyclicBinomialDigraph (n + 1) p)))
      (logDeriv (uchimuraComplexPGF ((1 - (p : ℝ) : ℝ) : ℂ)))
      Filter.atTop (Metric.ball (0 : ℂ) (r / 2)) := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hqc : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact sub_lt_self 1 hp0
  have hqcr : ‖(q : ℂ)‖ * Real.exp r < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  let F : ℕ → ℂ → ℂ := fun n ↦
    complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p)
  let f : ℂ → ℂ := uchimuraComplexPGF (q : ℂ)
  have hsub : Metric.ball (0 : ℂ) (r / 2) ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball (half_lt_self hr).le
  have hF_diff : ∀ᶠ n : ℕ in Filter.atTop, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) (r / 2)) :=
    Filter.Eventually.of_forall fun n ↦
      (differentiableOn_complexMGF_shiftedGammaStar n p).mono (Set.subset_univ _)
  have hF_loc : TendstoLocallyUniformlyOn F f Filter.atTop (Metric.ball (0 : ℂ) (r / 2)) :=
    (tendstoUniformlyOn_complexMGF_shiftedGammaStar hp0 hqr).tendstoLocallyUniformlyOn.mono hsub
  have hF'_loc : TendstoLocallyUniformlyOn (fun n ↦ deriv (F n)) (deriv f) Filter.atTop
      (Metric.ball (0 : ℂ) (r / 2)) :=
    hF_loc.deriv hF_diff Metric.isOpen_ball
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (r / 2)) :=
    (differentiableOn_uchimuraComplexPGF hqc hqcr).mono hsub
  have hf'_diff : DifferentiableOn ℂ (deriv f) (Metric.ball (0 : ℂ) (r / 2)) :=
    hf_diff.deriv Metric.isOpen_ball
  obtain ⟨δ, hδ, hge⟩ := eventually_norm_complexMGF_shiftedGammaStar_ge hp0 hr hqr
  refine ⟨?_, ?_⟩
  · filter_upwards [hge] with n hn
    rw [show logDeriv (F n) = fun z ↦ deriv (F n) z / F n z from funext (logDeriv_apply (F n))]
    have hFn : DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) (r / 2)) :=
      (differentiableOn_complexMGF_shiftedGammaStar n p).mono (Set.subset_univ _)
    exact (hFn.deriv Metric.isOpen_ball).div hFn fun z hz ↦
      norm_pos_iff.mp ((half_pos hδ).trans_le (hn z hz))
  · exact hF'_loc.fun_div₀ hF_loc hf'_diff.continuousOn hf_diff.continuousOn
      fun z hz ↦ uchimuraComplexPGF_ne_zero hqc hqcr (hsub hz)

/-- **Convergence of iterated derivatives of `logDeriv (complexMGF (Z_{n+1}))` at `0`**:
for every $p \in (0, 1]$ and $t \ge 1$,
$(\log \mathbb{E}[e^{z Z_{n+1}}])^{(t)}(0) \to K_t(1 - p)$ as $n \to \infty$. -/
theorem tendsto_iteratedDeriv_logDeriv_complexMGF_shiftedGammaStar {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ ↦
        iteratedDeriv (t - 1)
          (logDeriv
            (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
              (acyclicBinomialDigraph (n + 1) p)))
          0)
      Filter.atTop (nhds (divisorGenSeries t ((1 - (p : ℝ) : ℝ) : ℂ))) := by
  let q : ℝ := 1 - (p : ℝ)
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hqc : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0]; exact sub_lt_self 1 hp0
  obtain ⟨r, hr, hqr⟩ := exists_pos_mul_exp_lt_one (sub_lt_self 1 hp0)
  have hqcr : ‖(q : ℂ)‖ * Real.exp r < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  obtain ⟨hdiff, hloc⟩ := tendstoLocallyUniformlyOn_logDeriv_complexMGF_shiftedGammaStar hp0 hr hqr
  have hiter := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hdiff hloc
    (t - 1)).tendsto_at (Metric.mem_ball_self (half_pos hr))
  rwa [iteratedDeriv_logDeriv_uchimuraComplexPGF hqc hr hqcr ht] at hiter

end HolomorphicLimits

/-! ### Part 5: Cumulant bridge and general cumulant limit theorems -/

section GeneralCumulantLimit

open scoped _root_.Papers.arxiv_2501_15869.Digraph

private lemma iteratedDeriv_comp_ofReal_re {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) r)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Metric.ball (0 : ℝ) r →
      iteratedDeriv n (fun s : ℝ ↦ (f (s : ℂ)).re) t = (iteratedDeriv n f (t : ℂ)).re
  | 0, _, _ => rfl
  | n + 1, t, ht => by
    have hev : iteratedDeriv n (fun s : ℝ ↦ (f (s : ℂ)).re) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (iteratedDeriv n f (s : ℂ)).re :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun _ hs ↦
        iteratedDeriv_comp_ofReal_re hf n hs
    have hd_n : DifferentiableOn ℂ (iteratedDeriv n f) (Metric.ball (0 : ℂ) r) := by
      rw [iteratedDeriv_eq_iterate]; clear hev ht t
      induction n with
      | zero => exact hf
      | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.deriv Metric.isOpen_ball
    rw [iteratedDeriv_succ, hev.deriv_eq, (show HasDerivAt (iteratedDeriv n f)
      (iteratedDeriv (n + 1) f (t : ℂ)) (t : ℂ) from by
        rw [iteratedDeriv_succ]
        exact (hd_n.differentiableAt (Metric.isOpen_ball.mem_nhds
          (by simpa using ht))).hasDerivAt).real_of_complex.deriv]

/-- **Complex logarithmic-derivative bridge for classical cumulants**: whenever
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and `complexMGF X μ` does not vanish on a complex
neighborhood of $0$, $\kappa_{k+1}(X; \mu) =
\mathrm{Re}\!\left(\left.\frac{d^k}{dz^k}
\frac{M_{X,\mu}'(z)}{M_{X,\mu}(z)}\right|_{z=0}\right)$. -/
theorem cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : Ω → ℝ} {μ : Measure Ω} (hX : 0 ∈ interior (integrableExpSet X μ))
    (hne : ∀ᶠ z : ℂ in 𝓝 0, complexMGF X μ z ≠ 0) (k : ℕ) :
    cumulant X (k + 1) μ = (iteratedDeriv k (logDeriv (complexMGF X μ)) 0).re := by
  have hstrip : {z : ℂ | z.re ∈ interior (integrableExpSet X μ)} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_interior.preimage Complex.continuous_re).mem_nhds (by simpa using hX)
  rcases Metric.nhds_basis_ball.eventually_iff.mp (Filter.inter_mem hstrip hne) with
    ⟨r, hr, hr_sub⟩
  have hdiff_c : DifferentiableOn ℂ (complexMGF X μ) (Metric.ball (0 : ℂ) r) :=
    differentiableOn_complexMGF.mono fun z hz ↦ (hr_sub hz).1
  have hne_ball : ∀ z ∈ Metric.ball (0 : ℂ) r, complexMGF X μ z ≠ 0 :=
    fun z hz ↦ (hr_sub hz).2
  have hdiff_log : DifferentiableOn ℂ (logDeriv (complexMGF X μ)) (Metric.ball (0 : ℂ) r) := by
    rw [show logDeriv (complexMGF X μ) = fun z ↦ deriv (complexMGF X μ) z / complexMGF X μ z from
      funext (logDeriv_apply _)]
    exact (hdiff_c.deriv Metric.isOpen_ball).div hdiff_c hne_ball
  have hev_dcgf : deriv (cgf X μ) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ (logDeriv (complexMGF X μ) (s : ℂ)).re := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun s hs ↦ ?_
    have hsc : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa using hs
    have hs_mem : s ∈ interior (integrableExpSet X μ) := by simpa using (hr_sub hsc).1
    have hmgf_ne : mgf X μ s ≠ 0 := by
      intro h0
      have hcz := hne_ball (s : ℂ) hsc
      rw [complexMGF_ofReal, h0, Complex.ofReal_zero] at hcz
      exact hcz rfl
    have hderiv_mgf : deriv (mgf X μ) s = (deriv (complexMGF X μ) (s : ℂ)).re := by
      rw [← re_complexMGF_ofReal']
      exact ((hdiff_c.differentiableAt (Metric.isOpen_ball.mem_nhds hsc)).hasDerivAt
        |>.real_of_complex).deriv
    rw [show cgf X μ = fun u ↦ Real.log (mgf X μ u) from rfl,
      deriv.log (differentiableAt_mgf hs_mem) hmgf_ne, hderiv_mgf]
    dsimp only
    rw [logDeriv_apply, complexMGF_ofReal, Complex.div_ofReal_re]
  rw [cumulant_def, iteratedDeriv_succ', hev_dcgf.iteratedDeriv_eq k,
    iteratedDeriv_comp_ofReal_re hdiff_log k (Metric.mem_ball_self hr), Complex.ofReal_zero]

/-- **General cumulant limit for the shifted statistic $Z_{n+1}$**: for every $p \in (0, 1]$ and
$t \ge 1$, $\lim_{n \to \infty} \kappa_t(Z_{n+1}) = K_t(1 - p)$. -/
theorem tendsto_cumulant_shiftedGammaStar {p : unitInterval} (hp0 : 0 < (p : ℝ)) {t : ℕ}
    (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ ↦
        cumulant (shiftedGammaStar (n + 1) (Nat.succ_pos n)) t
          (acyclicBinomialDigraph (n + 1) p))
      Filter.atTop (nhds (divisorGenSeriesReal t (1 - (p : ℝ)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hcongr : (fun n : ℕ ↦
      cumulant (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (k + 1)
        (acyclicBinomialDigraph (n + 1) p)) =
      fun n : ℕ ↦
        (iteratedDeriv k
          (logDeriv
            (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n))
              (acyclicBinomialDigraph (n + 1) p)))
          0).re := by
    ext n
    refine cumulant_eq_re_iteratedDeriv_logDeriv_complexMGF
      (zero_mem_interior_integrableExpSet_shiftedGammaStar (n + 1) (Nat.succ_pos n) _) ?_ k
    have hcont : ContinuousAt
        (complexMGF (shiftedGammaStar (n + 1) (Nat.succ_pos n)) (acyclicBinomialDigraph (n + 1) p))
        0 :=
      (differentiableOn_complexMGF_shiftedGammaStar n p).continuousOn.continuousAt
        Filter.univ_mem
    refine hcont.eventually_ne ?_
    rw [← Complex.ofReal_zero, complexMGF_ofReal, mgf_zero, Complex.ofReal_one]
    exact one_ne_zero
  rw [hcongr]
  have htend := (Complex.continuous_re.tendsto _).comp
    (tendsto_iteratedDeriv_logDeriv_complexMGF_shiftedGammaStar hp0 ht)
  simpa only [Function.comp_def, Nat.succ_sub_one, divisorGenSeries_ofReal, Complex.ofReal_re]
    using htend

/-- **General cumulant limit theorem for $\gamma_n^*(1)$**: for every $p \in (0, 1]$ and every
$t > 1$, $\lim_{n \to \infty} \kappa_t(\gamma_{n+1}^*(1)) = (-1)^t K_t(1 - p)$. -/
theorem tendsto_cumulant_gammaStar {p : unitInterval} (hp0 : 0 < (p : ℝ)) {t : ℕ}
    (ht : 1 < t) :
    Filter.Tendsto
      (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) t (acyclicBinomialDigraph (n + 1) p))
      Filter.atTop (nhds ((-1 : ℝ) ^ t * divisorGenSeriesReal t (1 - (p : ℝ)))) := by
  have heq : (fun n : ℕ ↦
      cumulant (gammaStar (n + 1) (Nat.succ_pos n)) t (acyclicBinomialDigraph (n + 1) p)) =
      fun n : ℕ ↦
        (-1 : ℝ) ^ t *
          cumulant (shiftedGammaStar (n + 1) (Nat.succ_pos n)) t
            (acyclicBinomialDigraph (n + 1) p) := by
    ext n
    rw [cumulant_shiftedGammaStar_of_two_le (n + 1) (Nat.succ_pos n)
      (acyclicBinomialDigraph (n + 1) p) (by omega : 2 ≤ t), ← mul_assoc, ← mul_pow]
    simp
  rw [heq]
  exact tendsto_const_nhds.mul (tendsto_cumulant_shiftedGammaStar hp0 (by omega : 1 ≤ t))

/-- Concrete higher-order non-vacuity witness at $t = 6$ and $p = 1 / 2$:
$\lim_{n \to \infty} \kappa_6(\gamma_{n+1}^*(1)) = K_6(1 / 2)$. -/
theorem tendsto_cumulant_gammaStar_one_half_six :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    Filter.Tendsto
      (fun n : ℕ ↦
        cumulant (gammaStar (n + 1) (Nat.succ_pos n)) 6 (acyclicBinomialDigraph (n + 1) p))
      Filter.atTop (nhds (divisorGenSeriesReal 6 (1 / 2))) := by
  intro p
  have h := tendsto_cumulant_gammaStar (p := p) (by norm_num) (t := 6) (by decide)
  have hq : (1 - (p : ℝ)) = 1 / 2 := by simp [p]; norm_num
  rw [hq] at h
  simpa [p, show (-1 : ℝ) ^ 6 = 1 by norm_num] using h

end GeneralCumulantLimit

end Digraph

end Papers.arxiv_2501_15869
