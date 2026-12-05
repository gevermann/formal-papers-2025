module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.GeneralizedNormalExample
public import Papers.arxiv_2510_07250.NonGaussianLocation
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Concrete Non-Gaussian Location Examples (`arXiv:2510.07250`, Section 2.2)

Formalization of Corollary `example:bounded-psi` (`cor_bounded_psi`, with the repaired sharp
envelope bound `envBound ψ n R ≤ 2 * M`) and Example `examples:nongaussian` (`ex_nongaussian`):
Student's $t$ ($\nu \ge 1$), hyperbolic secant, and logistic distributions via
`TauCeti.Probability`.

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-1.tex`

## Implementation notes

In `concrete-reduction.tex:257`, `example:bounded-psi` asserts `M(ψ, n, R) = 2M`, whereas
`proof-thm-1.tex:391` establishes `M(ψ, n, R) ≤ 2M` (and strict inequality holds, e.g., for the
logistic target at `n = 1, R = 2πe`). We formalize the repaired inequality `envBound ψ n R ≤ 2 * M`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Corollary `example:bounded-psi` (globally analytic negative log-densities) -/

/-- Membership characterization for `globallyAnalyticClass R`. -/
theorem mem_globallyAnalyticClass_iff {ψ : ℝ → ℝ} {R : ℝ} :
    ψ ∈ globallyAnalyticClass R ↔ ContDiff ℝ ⊤ ψ ∧
      ∀ x : ℝ, (Summable fun j : ℕ ↦
          |iteratedDeriv (j + 1) ψ x| / (R ^ (j + 1) * ((j + 1)! : ℝ))) ∧
        (∑' j : ℕ, |iteratedDeriv (j + 1) ψ x| / (R ^ (j + 1) * ((j + 1)! : ℝ))) ≤ 1 := Iff.rfl

private lemma sum_Icc_iteratedDeriv_le_one {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R) (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ x| / (R ^ j * (j ! : ℝ)) ≤ 1 := by
  obtain ⟨hsumm, htsum⟩ := (mem_globallyAnalyticClass_iff.mp hψ).2 x
  rw [show Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ from by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, _, rfl⟩; omega⟩,
    Finset.sum_map]
  exact (hsumm.sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)).trans htsum

/-- Verification of `LogDensityAssumptions ψ 0 R` for `ψ ∈ globallyAnalyticClass R`. -/
theorem logDensityAssumptions_of_mem_globallyAnalyticClass {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R) (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1)
    (hint2 : Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume) :
    LogDensityAssumptions ψ 0 R := by
  have hsmooth := (mem_globallyAnalyticClass_iff.mp hψ).1
  have hpt : ∀ (n k : ℕ) (t : ℝ), Real.exp (-ψ t) * (∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ))) ^ k ≤ Real.exp (-ψ t) := fun n k t ↦
    mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_Icc_iteratedDeriv_le_one hR hψ n t))
  have hint_k : ∀ n k : ℕ, Integrable (fun t : ℝ ↦ Real.exp (-ψ t) * (∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ))) ^ k) volume := fun n k ↦ by
    have : ∀ j : ℕ, Continuous fun t ↦ |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ)) := fun j ↦
      ((hsmooth.continuous_iteratedDeriv j (by simp)).abs).div_const _
    exact hint.mono' ((Real.continuous_exp.comp hsmooth.continuous.neg).mul ((by fun_prop :
      Continuous fun t ↦ ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| /
        (R ^ j * (j ! : ℝ))).pow k)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt n k t)
  exact ⟨hR, hint, hone, hint2, hsmooth, fun n k _ _ _ ↦ hint_k n k,
    fun n k _ _ _ ↦ by simpa using (integral_mono (hint_k n k) hint (hpt n k)).trans_eq hone⟩

/-- Vanishing of `truncErr ψ n R = 0` for `ψ ∈ globallyAnalyticClass R` (`R > 0`). -/
theorem truncErr_eq_zero_of_mem_globallyAnalyticClass {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R) (n : ℕ) : truncErr ψ n R = 0 := by
  rw [truncErr_eq, show goodSet ψ n R = Set.univ from by
    ext t; simp [mem_goodSet, sum_Icc_iteratedDeriv_le_one hR hψ n t],
    Set.compl_univ, Measure.restrict_empty, integral_zero_measure, zero_add]
  exact le_antisymm (Real.sSup_le (by rintro _ ⟨k, _, rfl⟩; simp) le_rfl)
    (Real.sSup_nonneg (by rintro _ ⟨k, _, rfl⟩; simp))

private lemma one_le_sSup_exp_neg_add_half {ψ : ℝ → ℝ}
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) :
    1 ≤ sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) := by
  simpa using le_csSup hbdd ⟨0, Set.mem_univ 0, rfl⟩

private lemma env_pointwise_le_two_mul {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) (n k : ℕ) (t : ℝ) :
    Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ))) ^ k) ≤
      2 * sSup ((fun s : ℝ ↦ Real.exp (-ψ s + ψ (s / 2))) '' Set.univ) := by
  have hpow : (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (R ^ j * (j ! : ℝ))) ^ k ≤ 1 :=
    pow_le_one₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_Icc_iteratedDeriv_le_one hR hψ n t)
  refine (mul_le_mul (le_csSup hbdd ⟨t, Set.mem_univ t, rfl⟩) (add_le_add_right hpow 1)
    (by positivity) (by linarith [one_le_sSup_exp_neg_add_half hbdd])).trans_eq ?_; ring

/-- Upper boundedness of the defining set of `envBound ψ n R` (`R > 0`). -/
theorem bddAbove_envBound_of_mem_globallyAnalyticClass {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) (n : ℕ) :
    BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (R ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 n ×ˢ Set.univ)) :=
  ⟨2 * sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ),
    fun _ ⟨p, _, hr⟩ ↦ hr ▸ env_pointwise_le_two_mul hR hψ hbdd n p.1 p.2⟩

/-- Repaired Corollary `example:bounded-psi` envelope bound: `envBound ψ n R ≤ 2 * M`. -/
theorem envBound_le_two_mul_of_mem_globallyAnalyticClass {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) (n : ℕ) :
    envBound ψ n R ≤ 2 * sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) :=
  envBound_le_of_forall (by linarith [one_le_sSup_exp_neg_add_half hbdd]) fun k _ t ↦
    env_pointwise_le_two_mul hR hψ hbdd n k t

private def boundedPsiC : ℝ := max (max (3 * constCB 0) (Real.exp (constCB 0)))
  (8 * Real.exp 1 * (4 * (Real.exp 1) ^ 2 + 1))

private lemma one_lt_boundedPsiC : 1 < boundedPsiC :=
  lt_of_lt_of_le (by linarith [three_lt_constCB 0]) ((le_max_left _ _).trans (le_max_left _ _))

private lemma cor_bounded_psi_tv {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ψ ∈ globallyAnalyticClass R) (hLog : LogDensityAssumptions ψ 0 R)
    (hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)) :
    let M : ℝ := sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)
    ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ →
      boundedPsiC * R * σ * (Real.log (boundedPsiC / ε)) ^ 2 ≤ τ →
      ∃ N : ℕ, 1 ≤ N ∧ let Titer := Nat.ceil (4 * (2 * M) * Real.log (3 / ε))
        ∀ y₀ : ℝ, sSup ((fun θ : ℝ ↦ probTvDist ((gaussianSourceMeasure σ θ).bind
          (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
            (truncSignedKernel N σ (locationTargetDensity ψ τ))
            (4 * envBound ψ (2 * N) R) y₀ Titer))
          (locationTargetMeasure ψ τ θ)) '' Set.univ) ≤ ε := by
  intro M ε σ τ hε0 hε1 hσ hτ_ge
  let B₀ := constCB 0; let k₀ := 4 * (Real.exp 1) ^ 2 + 1; let L := Real.log (boundedPsiC / ε)
  have hB3 : 3 < B₀ := three_lt_constCB 0
  have hL_B0 : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
    (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_div_self (zero_lt_one.trans one_lt_boundedPsiC).le hε0 hε1.le))
  have hL1 : 1 ≤ L := by linarith
  let N := Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2)
  have he2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr (by positivity)
  have hN_ge : constCB 0 ≤ 2 * (N : ℝ) + 1 := by
    change B₀ ≤ 2 * (N : ℝ) + 1; have := le_self_pow₀ hL1 (by decide : 2 ≠ 0); nlinarith
  have hN_eps : (2 * Real.exp 1 * Real.log (3 * constCB 0 / ε)) ^ (2 * (1 + 0)) ≤
      2 * (N : ℝ) + 1 := by
    have hlog0 : 0 < Real.log (3 * B₀ / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hsq : (Real.log (3 * B₀ / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog0.le
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)) 2
    rw [show (2 * Real.exp 1 * Real.log (3 * constCB 0 / ε)) ^ (2 * (1 + 0)) =
      4 * (Real.exp 1) ^ 2 * (Real.log (3 * B₀ / ε)) ^ 2 by ring]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hτ_thm : 8 * Real.exp 1 * σ * max R (R * (N : ℝ)) ≤ τ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2)
    have hN_ub : (N : ℝ) ≤ k₀ * L ^ 2 := by dsimp [k₀]; nlinarith [one_le_pow₀ hL1 (n := 2)]
    rw [max_eq_right (le_mul_of_one_le_right hR.le (by exact_mod_cast hN1))]
    calc 8 * Real.exp 1 * σ * (R * (N : ℝ)) ≤ 8 * Real.exp 1 * σ * (R * (k₀ * L ^ 2)) := by gcongr
      _ = (8 * Real.exp 1 * k₀) * R * σ * L ^ 2 := by ring
      _ ≤ τ := le_trans (by gcongr; exact le_max_right _ _) hτ_ge
  have hbdd_env := bddAbove_envBound_of_mem_globallyAnalyticClass hR hψ hbdd (2 * N)
  have henv_le := envBound_le_two_mul_of_mem_globallyAnalyticClass hR hψ hbdd (2 * N)
  have henv1 := one_le_envBound (by omega) hR.le hbdd_env
  refine ⟨N, hN1, fun y₀ ↦ ?_⟩
  let Titer := Nat.ceil (4 * (2 * M) * Real.log (3 / ε))
  have hthm := thm_non_gaussian_part2 hLog hσ hR hε0 hε1 hN_ge hN_eps hτ_thm hbdd_env y₀ Titer
  have hlog3 : 0 < Real.log (3 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hexp_T : Real.exp (-(Titer : ℝ) / (4 * envBound ψ (2 * N) R)) ≤ ε / 3 :=
    (Real.exp_le_exp.mpr (show -(Titer : ℝ) / (4 * envBound ψ (2 * N) R) ≤ -Real.log (3 / ε) by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      nlinarith [Nat.le_ceil (4 * (2 * M) * Real.log (3 / ε))])).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hε0.ne'])
  rw [truncErr_eq_zero_of_mem_globallyAnalyticClass hR hψ (2 * N)] at hthm; linarith

/-- **Corollary `example:bounded-psi`**: globally analytic `ψ ∈ globallyAnalyticClass R` (`R > 0`)
satisfies `LogDensityAssumptions ψ 0 R`, `truncErr ψ n R = 0`, repaired `envBound ψ n R ≤ 2 * M`
(`BddAbove`), and the `ε ∈ (0, 1)` rejection-sampling TV guarantee for `τ ≥ cTilde * R * σ *
log²(cTilde / ε)`. -/
theorem cor_bounded_psi :
    ∃ cTilde : ℝ, 0 < cTilde ∧
      ∀ {ψ : ℝ → ℝ} {R : ℝ}, 0 < R → ψ ∈ globallyAnalyticClass R →
        Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume →
        (∫ t : ℝ, Real.exp (-ψ t)) = 1 →
        Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume →
        BddAbove ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ) →
        let M : ℝ := sSup ((fun t : ℝ ↦ Real.exp (-ψ t + ψ (t / 2))) '' Set.univ)
        LogDensityAssumptions ψ 0 R ∧
        (∀ n : ℕ, truncErr ψ n R = 0 ∧ envBound ψ n R ≤ 2 * M ∧
          BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
            (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (R ^ j * (j ! : ℝ))) ^ p.1)) ''
            (Set.Icc 1 n ×ˢ Set.univ))) ∧
        ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ →
          cTilde * R * σ * (Real.log (cTilde / ε)) ^ 2 ≤ τ →
          ∃ N : ℕ, 1 ≤ N ∧ let Titer := Nat.ceil (4 * (2 * M) * Real.log (3 / ε))
            ∀ y₀ : ℝ, sSup ((fun θ : ℝ ↦ probTvDist ((gaussianSourceMeasure σ θ).bind
              (rejKernel (locationProposalKernel ψ τ) (locationTargetDensity ψ (2 * τ))
                (truncSignedKernel N σ (locationTargetDensity ψ τ))
                (4 * envBound ψ (2 * N) R) y₀ Titer))
              (locationTargetMeasure ψ τ θ)) '' Set.univ) ≤ ε :=
  ⟨boundedPsiC, zero_lt_one.trans one_lt_boundedPsiC, fun {_ _} hR hψ hint hone hint2 hbdd ↦
    let hLog := logDensityAssumptions_of_mem_globallyAnalyticClass hR hψ hint hone hint2
    ⟨hLog, fun n ↦ ⟨truncErr_eq_zero_of_mem_globallyAnalyticClass hR hψ n,
      envBound_le_two_mul_of_mem_globallyAnalyticClass hR hψ hbdd n,
      bddAbove_envBound_of_mem_globallyAnalyticClass hR hψ hbdd n⟩,
      cor_bounded_psi_tv hR hψ hLog hbdd⟩⟩

/-! ### Complex-extension derivative bridge and Cauchy estimate on `Real.sigmoid` -/

private lemma contDiff_of_complex_eq {U : Set ℂ} (hU : IsOpen U) (hR : ∀ x : ℝ, (x : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) {f : ℝ → ℝ} (hf : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) :
    ContDiff ℝ ⊤ f := contDiff_iff_contDiffAt.mpr fun x ↦
  (funext fun y ↦ by rw [← hf y, Complex.ofReal_re] : (fun y : ℝ ↦ (F (y : ℂ)).re) = f) ▸
    ((hF.contDiffOn hU).contDiffAt (hU.mem_nhds (hR x))).real_of_complex

private lemma iteratedDeriv_ofReal_eq_complex {U : Set ℂ} (hU : IsOpen U)
    (hR : ∀ x : ℝ, (x : ℂ) ∈ U) : ∀ (n : ℕ) {F : ℂ → ℂ} {f : ℝ → ℝ},
    DifferentiableOn ℂ F U → (∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) →
    ∀ x : ℝ, ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n F (x : ℂ)
  | 0, _, _, _, hf, x => by simp [hf x]
  | n + 1, F, f, hF, hf, x => by
    have hderiv_eq : ∀ y : ℝ, ((deriv f y : ℝ) : ℂ) = deriv F (y : ℂ) := fun y ↦ by
      have h1 := ((contDiff_of_complex_eq hU hR hF hf).differentiable (by simp) y).hasDerivAt
        |>.ofReal_comp
      rw [(funext hf : (fun z : ℝ ↦ (f z : ℂ)) = fun z : ℝ ↦ F (z : ℂ))] at h1
      exact h1.unique (((hF.differentiableAt (hU.mem_nhds (hR y))).hasDerivAt).comp_ofReal)
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact iteratedDeriv_ofReal_eq_complex hU hR n (hF.deriv hU) hderiv_eq x

private lemma abs_iteratedDeriv_sigmoid_le (k : ℕ) (u : ℝ) :
    |iteratedDeriv k Real.sigmoid u| ≤ (k ! : ℝ) / (Real.pi / 2) ^ k := by
  let U : Set ℂ := {z : ℂ | |z.im| < Real.pi}; let S : ℂ → ℂ := fun z ↦ (1 + Complex.exp (-z))⁻¹
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hR : ∀ x : ℝ, (x : ℂ) ∈ U := fun x ↦ by simpa [U] using Real.pi_pos
  have hne : ∀ z ∈ U, 1 + Complex.exp (-z) ≠ 0 := fun z hz h0 ↦ by
    have hexp : Complex.exp (-z) = -1 := eq_neg_of_add_eq_zero_right h0
    have hsin : Real.sin z.im = 0 := by
      simpa [Complex.exp_im, Real.exp_ne_zero] using congrArg Complex.im hexp
    have hz0 : z.im = 0 := by_contra fun hne0 ↦ by
      have : Real.sin |z.im| = 0 := by rcases abs_choice z.im with ha | ha <;> simp [ha, hsin]
      linarith [Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr hne0) (hz : |z.im| < Real.pi)]
    linarith [Real.exp_pos (-z.re),
      (by simpa [Complex.exp_re, hz0] using congrArg Complex.re hexp : Real.exp (-z.re) = -1)]
  have hS : DifferentiableOn ℂ S U := ((differentiableOn_const 1).add
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn).inv hne
  have him_le : ∀ z : ℂ, |z.im| ≤ ‖z - (u : ℂ)‖ := fun z ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - (u : ℂ))
  have hsub : Metric.closedBall (u : ℂ) (Real.pi / 2) ⊆ U := fun z hz ↦
    show |z.im| < Real.pi by linarith [him_le z, mem_closedBall_iff_norm.mp hz, Real.pi_pos]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, iteratedDeriv_ofReal_eq_complex hU hR k hS
    (fun x ↦ by simp [S, Real.sigmoid_def, Complex.ofReal_exp]) u]
  refine (?_ : ‖iteratedDeriv k S (u : ℂ)‖ ≤ (k ! : ℝ) * 1 / (Real.pi / 2) ^ k).trans_eq (by ring)
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity)
    ⟨hS.mono (Metric.ball_subset_closedBall.trans hsub),
      hS.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩ fun z hz ↦ ?_
  have him : |(-z).im| ≤ Real.pi / 2 := by
    rw [Complex.neg_im, abs_neg]
    exact (him_le z).trans (mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hz))
  have hre1 : 1 ≤ (1 + Complex.exp (-z)).re := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp him)))
  simpa [S, norm_inv] using inv_le_one_of_one_le₀ (hre1.trans (Complex.re_le_norm _))

private lemma mem_globallyAnalyticClass_of_half_pow {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsmooth : ContDiff ℝ ⊤ ψ) (hterm : ∀ (x : ℝ) (k : ℕ),
      |iteratedDeriv (k + 1) ψ x| / (R ^ (k + 1) * ((k + 1)! : ℝ)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ψ ∈ globallyAnalyticClass R := by
  refine mem_globallyAnalyticClass_iff.mpr ⟨hsmooth, fun x ↦ ?_⟩
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun _ ↦ by simp [one_div]
  have hsumm := hgeom.of_nonneg_of_le (fun _ ↦ by positivity) (hterm x)
  exact ⟨hsumm, (hsumm.tsum_le_tsum (hterm x) hgeom).trans_eq (by
    rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2) from
      funext fun k ↦ pow_succ _ _, tsum_mul_right, tsum_geometric_two]; norm_num)⟩

private lemma bdd_sSup_le_of_forall {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ t, f t ≤ B) :
    BddAbove (f '' Set.univ) ∧ sSup (f '' Set.univ) ≤ B :=
  ⟨⟨B, fun _ ⟨t, _, hr⟩ ↦ hr ▸ h t⟩, Real.sSup_le (fun _ ⟨t, _, hr⟩ ↦ hr ▸ h t) hB⟩

/-! ### Example `examples:nongaussian` (1): Student's $t$ ($\nu \ge 1$) -/

/-- Negative log-density of Student's $t$ distribution with $\nu$ degrees of freedom. -/
def psiStudentT (ν t : ℝ) : ℝ := (ν + 1) / 2 * Real.log (1 + t ^ 2 / ν) -
  Real.log (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)))

/-- Definitional unfolding of `psiStudentT`. -/
theorem psiStudentT_eq (ν t : ℝ) :
    psiStudentT ν t = (ν + 1) / 2 * Real.log (1 + t ^ 2 / ν) -
      Real.log (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) := rfl

/-- Exact identity `exp (-psiStudentT ν t) = TauCeti.Probability.studentTPDFReal ν t` (`ν > 0`). -/
theorem exp_neg_psiStudentT_eq {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    Real.exp (-psiStudentT ν t) = TauCeti.Probability.studentTPDFReal ν t := by
  have h1 : 0 < 1 + t ^ 2 / ν := by positivity
  rw [psiStudentT_eq, neg_sub, Real.exp_sub,
    Real.exp_log (TauCeti.Probability.studentT_const_pos hν),
    mul_comm ((ν + 1) / 2), Real.exp_mul, Real.exp_log h1,
    TauCeti.Probability.studentTPDFReal_of_pos hν, div_eq_mul_inv, ← Real.rpow_neg h1.le]

/-- Match between `locationTargetDensity (psiStudentT ν)` and `studentTPDFReal`. -/
theorem locationTargetDensity_studentT_eq {ν τ : ℝ} (hν : 0 < ν) (_ : 0 < τ) (y θ : ℝ) :
    locationTargetDensity (psiStudentT ν) τ y θ =
      TauCeti.Probability.studentTPDFReal ν ((y - θ) / τ) / τ := by
  rw [locationTargetDensity_eq, exp_neg_psiStudentT_eq hν, inv_mul_eq_div]

/-- At `θ = 0, τ = 1`, `locationTargetMeasure (psiStudentT ν) 1 0 = studentTMeasure ν`. -/
theorem locationTargetMeasure_studentT_one_zero {ν : ℝ} (hν : 0 < ν) :
    locationTargetMeasure (psiStudentT ν) 1 0 = TauCeti.Probability.studentTMeasure ν := by
  rw [locationTargetMeasure_eq_withDensity, TauCeti.Probability.studentTMeasure_def]
  congr 1; funext y; rw [locationTargetDensity_studentT_eq hν one_pos, sub_zero, div_one, div_one,
    TauCeti.Probability.studentTPDF_eq_ofReal]

/-- Globally analytic membership `psiStudentT ν ∈ globallyAnalyticClass (6 * exp 1 * (ν + 1))`. -/
theorem psiStudentT_mem_globallyAnalyticClass {ν : ℝ} (hν : 1 ≤ ν) :
    psiStudentT ν ∈ globallyAnalyticClass (6 * Real.exp 1 * (ν + 1)) := by
  have hν_pos : 0 < ν := by linarith
  have hsmooth : ContDiff ℝ ⊤ (psiStudentT ν) := (contDiff_const.mul (contDiff_iff_contDiffAt.mpr
    fun t ↦ (Real.contDiffAt_log.mpr (by positivity)).comp t ((contDiff_const.add
      ((contDiff_id.pow 2).div_const ν)).contDiffAt))).sub contDiff_const
  let a := Real.sqrt ν; let U : Set ℂ := {z : ℂ | |z.im| < a}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hR_sub : ∀ x : ℝ, (x : ℂ) ∈ U := fun x ↦ by simpa [U, a] using hν_pos
  let F : ℝ → ℂ → ℂ := fun s z ↦ (1 * z + Complex.I * (s : ℂ))⁻¹
  have hne : ∀ s : ℝ, |s| = a → ∀ z ∈ U, 1 * z + Complex.I * (s : ℂ) ≠ 0 := fun s hs z hz h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [one_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.zero_im] at him
    exact absurd (by rw [← hs, show s = -z.im by linarith, abs_neg] : |z.im| = a) (ne_of_lt hz)
  have hFd : ∀ s : ℝ, |s| = a → DifferentiableOn ℂ (F s) U := fun s hs ↦
    ((differentiableOn_const 1).mul differentiableOn_id |>.add (differentiableOn_const _)).inv
      (hne s hs)
  have ha_pos : |a| = a := abs_of_nonneg (Real.sqrt_nonneg ν)
  let g : ℝ → ℝ := fun x ↦ 2 * x / (x ^ 2 + ν)
  have hg_eq : ∀ x : ℝ, (g x : ℂ) = F (-a) (x : ℂ) + F a (x : ℂ) := fun x ↦ by
    have hx1 : (x : ℂ) - Complex.I * a ≠ 0 := by
      simpa [sub_eq_add_neg] using hne (-a) (by rwa [abs_neg]) _ (hR_sub x)
    have hx2 : (x : ℂ) + Complex.I * a ≠ 0 := by simpa using hne a ha_pos _ (hR_sub x)
    have hfac : (x : ℂ) ^ 2 + (ν : ℂ) =
        ((x : ℂ) - Complex.I * a) * ((x : ℂ) + Complex.I * a) := by
      rw [← (by exact_mod_cast Real.sq_sqrt hν_pos.le : (a : ℂ) ^ 2 = (ν : ℂ))]
      ring_nf; rw [Complex.I_sq]; ring
    dsimp [g, F]; push_cast; rw [one_mul, mul_neg, ← sub_eq_add_neg, hfac]
    field_simp [hx1, hx2]; ring
  have hderiv_psi : deriv (psiStudentT ν) = fun x : ℝ ↦ ((ν + 1) / 2) * g x := funext fun x ↦ by
    have hd : HasDerivAt (psiStudentT ν) (((ν + 1) / 2) * ((2 * x / ν) / (1 + x ^ 2 / ν))) x :=
      (((((hasDerivAt_pow 2 x).div_const ν).const_add 1).congr_deriv (by simp)).log
        (by positivity)).const_mul ((ν + 1) / 2) |>.sub_const _
    rw [hd.deriv]; dsimp [g]; congr 1; field_simp [hν_pos.ne']; ring
  have hnorm_inv : ∀ s : ℝ, |s| = a → ∀ (k : ℕ) (x : ℝ),
      ‖iteratedDeriv k (F s) (x : ℂ)‖ ≤ (k ! : ℝ) := fun s hs k x ↦ by
    dsimp [F]; rw [iteratedDeriv_eq_iterate, iter_deriv_inv_linear k 1 (Complex.I * (s : ℂ))]
    simp only [one_pow, one_mul, mul_one, norm_mul, norm_pow, norm_neg, norm_one,
      Complex.norm_natCast, show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg,
      zpow_natCast, norm_inv]
    have hge1 : 1 ≤ ‖(x : ℂ) + Complex.I * s‖ := by
      rw [show ‖(x : ℂ) + Complex.I * s‖ = Real.sqrt (x ^ 2 + s ^ 2) by
          simpa [mul_comm Complex.I (s : ℂ)] using Complex.norm_add_mul_I x s,
        Real.one_le_sqrt, ← sq_abs s, hs, Real.sq_sqrt hν_pos.le]; nlinarith [sq_nonneg x]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hge1))
  let R := 6 * Real.exp 1 * (ν + 1)
  refine mem_globallyAnalyticClass_of_half_pow (by positivity) hsmooth fun x k ↦ ?_
  have hgn : |iteratedDeriv k g x| ≤ 2 * (k ! : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, iteratedDeriv_ofReal_eq_complex hU hR_sub k
        ((hFd (-a) (by rwa [abs_neg])).add (hFd a ha_pos)) hg_eq x,
      show F (-a) + F a = fun z ↦ F (-a) z + F a z from rfl, iteratedDeriv_fun_add
        (((hFd (-a) (by rwa [abs_neg])).contDiffOn hU).contDiffAt (hU.mem_nhds (hR_sub x)))
        (((hFd a ha_pos).contDiffOn hU).contDiffAt (hU.mem_nhds (hR_sub x)))]
    exact ((norm_add_le _ _).trans (add_le_add (hnorm_inv _ (by rwa [abs_neg]) k x)
      (hnorm_inv _ ha_pos k x))).trans_eq (two_mul _).symm
  have hderiv_bd : |iteratedDeriv (k + 1) (psiStudentT ν) x| ≤ (ν + 1) * (k ! : ℝ) := by
    rw [iteratedDeriv_succ', hderiv_psi, iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (ν + 1) / 2)]
    exact (mul_le_mul_of_nonneg_left hgn (by positivity)).trans_eq (by ring)
  have h := mul_le_mul (le_self_pow₀ (by linarith : 1 ≤ ν + 1) (Nat.succ_ne_zero k))
    (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ 6 * Real.exp 1) (k + 1))
    (by positivity) (by positivity)
  rw [← mul_pow, show (ν + 1) * (6 * Real.exp 1) = R by dsimp [R]; ring] at h
  refine (div_le_div_of_nonneg_right hderiv_bd (by positivity)).trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, show ((ν + 1) * (k ! : ℝ)) /
      (R ^ (k + 1) * (((k : ℝ) + 1) * (k ! : ℝ))) = (ν + 1) / (R ^ (k + 1) * ((k : ℝ) + 1)) by
        field_simp [(by positivity : (k ! : ℝ) ≠ 0)],
    one_div, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact h.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos k))

/-- Student's $t$ envelope constant bound: `M ≤ 1`. -/
theorem studentT_M_le_one {ν : ℝ} (hν : 0 < ν) :
    BddAbove ((fun t : ℝ ↦ Real.exp (-psiStudentT ν t + psiStudentT ν (t / 2))) '' Set.univ) ∧
      sSup ((fun t : ℝ ↦ Real.exp (-psiStudentT ν t + psiStudentT ν (t / 2))) '' Set.univ) ≤ 1 :=
  bdd_sSup_le_of_forall zero_le_one fun t ↦ by
    rw [psiStudentT_eq, psiStudentT_eq, show -((ν + 1) / 2 * Real.log (1 + t ^ 2 / ν) - _) +
      ((ν + 1) / 2 * Real.log (1 + (t / 2) ^ 2 / ν) - _) = -((ν + 1) / 2 *
      (Real.log (1 + t ^ 2 / ν) - Real.log (1 + (t / 2) ^ 2 / ν))) by ring,
      Real.exp_le_one_iff, neg_nonpos]
    have hle : (t / 2) ^ 2 ≤ t ^ 2 := by rw [div_pow]; linarith [sq_nonneg t]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by linarith [div_le_div_of_nonneg_right hle hν.le])))

/-! ### Shared log-sum-exp analyticity & envelope helpers for sech and logistic -/

private lemma logExpSum_log_form (c a t : ℝ) :
    c * Real.log (Real.exp (a * t / 2) + Real.exp (-(a * t / 2))) =
      -(c * a * t / 2) + c * Real.log (1 + Real.exp (a * t)) := by
  have heq : Real.exp (a * t / 2) + Real.exp (-(a * t / 2)) =
      Real.exp (-(a * t / 2)) * (1 + Real.exp (a * t)) := by
    rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
  rw [heq, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring

private lemma logExpSum_mem_globallyAnalyticClass {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (ha_pi : a ≤ Real.pi) (hca_pi : c * a ≤ Real.pi) :
    (fun t : ℝ ↦ c * Real.log (Real.exp (a * t / 2) + Real.exp (-(a * t / 2)))) ∈
      globallyAnalyticClass (2 * Real.pi * Real.exp 1) := by
  let f : ℝ → ℝ := fun t ↦ c * Real.log (Real.exp (a * t / 2) + Real.exp (-(a * t / 2)))
  have hsm : ContDiff ℝ ⊤ fun u : ℝ ↦ Real.log (1 + Real.exp u) :=
    contDiff_iff_contDiffAt.mpr fun u ↦ (Real.contDiffAt_log.mpr (by positivity)).comp u
      (contDiff_const.add Real.contDiff_exp).contDiffAt
  have hf : f = fun t ↦ -(c * a * t / 2) + c * Real.log (1 + Real.exp (a * t)) :=
    funext (logExpSum_log_form c a)
  have hsmooth : ContDiff ℝ ⊤ f := hf ▸ ((contDiff_const.mul contDiff_id).div_const 2).neg.add
    (contDiff_const.mul (hsm.comp (contDiff_const.mul contDiff_id)))
  let R := 2 * Real.pi * Real.exp 1
  refine mem_globallyAnalyticClass_of_half_pow (by positivity) hsmooth fun x k ↦ ?_
  cases k with
  | zero =>
    have hd : HasDerivAt f (-(c * a / 2) + c * a * Real.sigmoid (a * x)) x := by
      rw [hf]; exact ((((hasDerivAt_id x).const_mul (c * a)).div_const 2).neg.add
        (((Real.hasDerivAt_log_one_add_exp (a * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul a)).const_mul c)).congr_deriv (by ring)
    rw [iteratedDeriv_one, hd.deriv, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
    have hpi : |-(c * a / 2) + c * a * Real.sigmoid (a * x)| ≤ Real.pi / 2 := abs_le.mpr
      ⟨by nlinarith [Real.sigmoid_pos (a * x), mul_nonneg hc ha.le],
       by nlinarith [Real.sigmoid_lt_one (a * x), mul_nonneg hc ha.le]⟩
    refine (div_le_div_of_nonneg_right hpi (by positivity : 0 ≤ R)).trans ?_
    dsimp [R]; rw [div_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, Real.add_one_le_exp (1 : ℝ)]
  | succ m =>
    have haff : iteratedDeriv (m + 2) (fun t : ℝ ↦ -(c * a * t / 2)) x = 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ',
        show deriv (fun t : ℝ ↦ -(c * a * t / 2)) = fun _ ↦ -(c * a / 2) from by ext; simp]; simp
    have hsm1 : ContDiffAt ℝ (m + 2) (fun t : ℝ ↦ -(c * a * t / 2)) x :=
      ((contDiff_const.mul contDiff_id).div_const 2).neg.contDiffAt.of_le le_top
    have hsm2 : ContDiffAt ℝ (m + 2) (fun t : ℝ ↦ c * Real.log (1 + Real.exp (a * t))) x :=
      (contDiff_const.mul (hsm.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le le_top
    have hf_eq : iteratedDeriv (m + 2) f x =
        c * a ^ (m + 2) * iteratedDeriv (m + 1) Real.sigmoid (a * x) := by
      rw [hf, iteratedDeriv_fun_add hsm1 hsm2, haff, zero_add, iteratedDeriv_const_mul_field,
        iteratedDeriv_comp_const_mul (hsm.of_le le_top) a,
        Real.iteratedDeriv_succ_log_one_add_exp, mul_assoc]
    rw [hf_eq, abs_mul, abs_of_nonneg (mul_nonneg hc (pow_nonneg ha.le _))]
    have hca : c * a ^ (m + 2) ≤ Real.pi ^ (m + 2) := by
      rw [pow_succ' a, ← mul_assoc, pow_succ' Real.pi]
      exact mul_le_mul hca_pi (pow_le_pow_left₀ ha.le ha_pi _) (by positivity) Real.pi_pos.le
    calc _ ≤ Real.pi ^ (m + 2) * (((m + 1)! : ℝ) / (Real.pi / 2) ^ (m + 1)) /
            (R ^ (m + 2) * (((m : ℝ) + 2) * ((m + 1)! : ℝ))) := by
          rw [Nat.factorial_succ, Nat.cast_mul, show ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 by
            push_cast; ring]
          exact div_le_div_of_nonneg_right (mul_le_mul hca (abs_iteratedDeriv_sigmoid_le (m + 1)
            (a * x)) (abs_nonneg _) (by positivity)) (by positivity)
      _ = (2 * Real.pi ^ (m + 1) * (Real.exp 1) ^ (m + 2) * ((m : ℝ) + 2))⁻¹ := by
          dsimp [R]; rw [mul_pow, mul_pow, div_pow, pow_succ Real.pi (m + 1), pow_succ 2 (m + 1)]
          field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne', (by positivity : ((m + 1)! : ℝ) ≠ 0)]
      _ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
          rw [one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
          have h1 : (1 : ℝ) ≤ Real.pi ^ (m + 1) := one_le_pow₀ (by linarith [Real.pi_gt_three])
          have h3 : (1 : ℝ) ≤ 2 * Real.pi ^ (m + 1) * ((m : ℝ) + 2) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
            (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) (m + 2)
          exact (one_mul _).symm.trans_le ((mul_le_mul h3 hp (by positivity)
            (by positivity)).trans_eq (by ring))

private lemma logExpSum_M_le_pow (c : ℕ) (a t : ℝ) :
    Real.exp (-(c : ℝ) * Real.log (Real.exp (a * t / 2) + Real.exp (-(a * t / 2))) +
      (c : ℝ) * Real.log (Real.exp (a * (t / 2) / 2) + Real.exp (-(a * (t / 2) / 2)))) ≤
      (2 : ℝ) ^ c := by
  rw [Real.exp_add, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by positivity), Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity),
    ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ c
  rcases le_total 0 (a * t) with ht | ht
  · linarith [Real.exp_pos (-(a * t / 2)), Real.exp_le_exp.mpr (by linarith :
      a * (t / 2) / 2 ≤ a * t / 2), Real.exp_le_exp.mpr (by linarith :
      -(a * (t / 2) / 2) ≤ a * t / 2)]
  · linarith [Real.exp_pos (a * t / 2), Real.exp_le_exp.mpr (by linarith :
      a * (t / 2) / 2 ≤ -(a * t / 2)), Real.exp_le_exp.mpr (by linarith :
      -(a * (t / 2) / 2) ≤ -(a * t / 2))]

private lemma integrable_exp_neg_two_mul {ψ : ℝ → ℝ} {B : ℝ} (hcont : Continuous ψ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hle : ∀ t : ℝ, Real.exp (-ψ t) ≤ B) :
    Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume := by
  refine (hint.const_mul B).mono' (Real.continuous_exp.comp
    (continuous_const.mul hcont)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show -2 * ψ t = -ψ t + -ψ t by ring,
    Real.exp_add]; exact mul_le_mul_of_nonneg_right (hle t) (Real.exp_pos _).le

/-! ### Example `examples:nongaussian` (2): Hyperbolic secant -/

/-- Negative log-density of the hyperbolic secant distribution. -/
def psiSech (t : ℝ) : ℝ :=
  Real.log (Real.exp (Real.pi * t / 2) + Real.exp (-(Real.pi * t / 2)))

/-- Definitional unfolding of `psiSech`. -/
theorem psiSech_eq (t : ℝ) :
    psiSech t = Real.log (Real.exp (Real.pi * t / 2) + Real.exp (-(Real.pi * t / 2))) := rfl

/-- Globally analytic membership `psiSech ∈ globallyAnalyticClass (2 * Real.pi * Real.exp 1)`. -/
theorem psiSech_mem_globallyAnalyticClass :
    psiSech ∈ globallyAnalyticClass (2 * Real.pi * Real.exp 1) := by
  have h : (fun t : ℝ ↦ 1 * Real.log (Real.exp (Real.pi * t / 2) +
      Real.exp (-(Real.pi * t / 2)))) = psiSech := funext fun t ↦ one_mul _
  exact h ▸ logExpSum_mem_globallyAnalyticClass zero_le_one Real.pi_pos le_rfl (by rw [one_mul])

/-- Integrability, unit integral, and square-integrability of `exp (-psiSech t)`. -/
theorem psiSech_density_props :
    Integrable (fun t : ℝ ↦ Real.exp (-psiSech t)) volume ∧
      (∫ t : ℝ, Real.exp (-psiSech t)) = 1 ∧
      Integrable (fun t : ℝ ↦ Real.exp (-2 * psiSech t)) volume := by
  have hexp_eq : ∀ t : ℝ, Real.exp (-psiSech t) =
      (Real.exp (Real.pi * t / 2) + Real.exp (-(Real.pi * t / 2)))⁻¹ := fun t ↦ by
    rw [psiSech_eq, Real.exp_neg, Real.exp_log (by positivity)]
  have hle_abs : ∀ t : ℝ, Real.exp (-psiSech t) ≤ Real.exp (-(Real.pi / 2 * |t|)) := fun t ↦ by
    rw [hexp_eq, Real.exp_neg (Real.pi / 2 * |t|), inv_le_inv₀ (by positivity) (Real.exp_pos _)]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, show Real.pi / 2 * t = Real.pi * t / 2 by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos ht, show Real.pi / 2 * (-t) = -(Real.pi * t / 2) by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hcont := (mem_globallyAnalyticClass_iff.mp psiSech_mem_globallyAnalyticClass).1.continuous
  have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-psiSech t)) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < Real.pi / 2)).mono'
      (Real.continuous_exp.comp hcont.neg).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle_abs t)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ (2 / Real.pi) *
      Real.arctan (Real.exp (Real.pi / 2 * x))) (Real.exp (-psiSech t)) t := fun t ↦ by
    have hd : HasDerivAt (fun x ↦ Real.pi / 2 * x) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    refine (((Real.hasDerivAt_arctan _).comp t hd.exp).const_mul (2 / Real.pi)).congr_deriv ?_
    rw [hexp_eq, show Real.pi * t / 2 = Real.pi / 2 * t by ring, Real.exp_neg]
    field_simp [Real.pi_pos.ne', (Real.exp_pos _).ne']; ring
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hbot : Tendsto (fun x ↦ (2 / Real.pi) * Real.arctan (Real.exp (Real.pi / 2 * x)))
      atBot (𝓝 0) := by
    simpa [Real.arctan_zero] using (Real.continuous_arctan.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hpi2))).const_mul (2 / Real.pi)
  have htop : Tendsto (fun x ↦ (2 / Real.pi) * Real.arctan (Real.exp (Real.pi / 2 * x)))
      atTop (𝓝 1) := by
    simpa [mul_div_cancel₀ _ Real.pi_pos.ne'] using
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpi2))).const_mul (2 / Real.pi)
  refine ⟨hint1, (integral_of_hasDerivAt_of_tendsto hderiv hint1 hbot htop).trans (sub_zero 1),
    integrable_exp_neg_two_mul (B := 1) hcont hint1 fun t ↦
      (hle_abs t).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩

/-- Hyperbolic secant envelope constant bound: `M ≤ 2`. -/
theorem sech_M_le_two :
    BddAbove ((fun t : ℝ ↦ Real.exp (-psiSech t + psiSech (t / 2))) '' Set.univ) ∧
      sSup ((fun t : ℝ ↦ Real.exp (-psiSech t + psiSech (t / 2))) '' Set.univ) ≤ 2 :=
  bdd_sSup_le_of_forall zero_le_two fun t ↦ by
    simpa only [psiSech, Nat.cast_one, neg_mul, one_mul, pow_one] using
      logExpSum_M_le_pow 1 Real.pi t

/-! ### Example `examples:nongaussian` (3): Logistic distribution -/

/-- Negative log-density of the logistic distribution. -/
def psiLogistic (t : ℝ) : ℝ := 2 * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2)))

/-- Definitional unfolding of `psiLogistic`. -/
theorem psiLogistic_eq (t : ℝ) :
    psiLogistic t = 2 * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2))) := rfl

/-- Exact identity `exp (-psiLogistic t) = TauCeti.Probability.logisticPDFReal 0 1 t`. -/
theorem exp_neg_psiLogistic_eq (t : ℝ) :
    Real.exp (-psiLogistic t) = TauCeti.Probability.logisticPDFReal 0 1 t := by
  rw [psiLogistic_eq, show -(2 * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2)))) =
      -(((2 : ℕ) : ℝ) * Real.log (Real.exp (t / 2) + Real.exp (-(t / 2)))) by push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),
    TauCeti.Probability.logisticPDFReal_of_pos one_pos, sub_zero, div_one, one_mul,
    show Real.exp (t / 2) + Real.exp (-(t / 2)) = Real.exp (t / 2) * (1 + Real.exp (-t)) by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf, mul_pow, ← Real.exp_nat_mul]
  rw [show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero t]

/-- Exact match between `locationTargetDensity psiLogistic τ y θ` and `logisticPDFReal`. -/
theorem locationTargetDensity_logistic_eq {τ : ℝ} (hτ : 0 < τ) (y θ : ℝ) :
    locationTargetDensity psiLogistic τ y θ = TauCeti.Probability.logisticPDFReal θ τ y ∧
      locationTargetDensity psiLogistic τ y θ =
        TauCeti.Probability.logisticPDFReal 0 1 ((y - θ) / τ) / τ := by
  rw [locationTargetDensity_eq, exp_neg_psiLogistic_eq, inv_mul_eq_div]
  refine ⟨?_, rfl⟩
  rw [TauCeti.Probability.logisticPDFReal_of_pos hτ,
    TauCeti.Probability.logisticPDFReal_of_pos one_pos, sub_zero, div_one, one_mul]
  field_simp [hτ.ne']

/-- Measure equality `locationTargetMeasure psiLogistic τ θ = logisticMeasure θ τ` (`τ > 0`). -/
theorem locationTargetMeasure_logistic_eq {τ : ℝ} (hτ : 0 < τ) (θ : ℝ) :
    locationTargetMeasure psiLogistic τ θ = TauCeti.Probability.logisticMeasure θ τ := by
  rw [locationTargetMeasure_eq_withDensity, TauCeti.Probability.logisticMeasure_eq_withDensity]
  congr 1; funext y
  rw [(locationTargetDensity_logistic_eq hτ y θ).1, TauCeti.Probability.logisticPDF_eq_ofReal]

/-- Globally analytic membership `psiLogistic ∈ globallyAnalyticClass (2 * π * e)`. -/
theorem psiLogistic_mem_globallyAnalyticClass :
    psiLogistic ∈ globallyAnalyticClass (2 * Real.pi * Real.exp 1) := by
  have h : (fun t : ℝ ↦ (2 : ℝ) * Real.log (Real.exp (1 * t / 2) +
      Real.exp (-(1 * t / 2)))) = psiLogistic := funext fun t ↦ by simp [psiLogistic]
  exact h ▸ logExpSum_mem_globallyAnalyticClass zero_le_two one_pos
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- Integrability, unit integral, and square-integrability of `exp (-psiLogistic t)`. -/
theorem psiLogistic_density_props :
    Integrable (fun t : ℝ ↦ Real.exp (-psiLogistic t)) volume ∧
      (∫ t : ℝ, Real.exp (-psiLogistic t)) = 1 ∧
      Integrable (fun t : ℝ ↦ Real.exp (-2 * psiLogistic t)) volume := by
  have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-psiLogistic t)) volume := by
    simp_rw [exp_neg_psiLogistic_eq]; exact TauCeti.Probability.integrable_logisticPDFReal 0 1
  refine ⟨hint1, by simp_rw [exp_neg_psiLogistic_eq]; exact (integral_of_hasDerivAt_of_tendsto
      (TauCeti.Probability.hasDerivAt_sigmoid_logisticPDFReal one_pos 0)
      (TauCeti.Probability.integrable_logisticPDFReal 0 1)
      (by simpa using Real.tendsto_sigmoid_atBot)
      (by simpa using Real.tendsto_sigmoid_atTop)).trans (sub_zero 1),
    integrable_exp_neg_two_mul (B := 1) (mem_globallyAnalyticClass_iff.mp
      psiLogistic_mem_globallyAnalyticClass).1.continuous hint1 fun t ↦ by
        rw [exp_neg_psiLogistic_eq, TauCeti.Probability.logisticPDFReal_eq_sigmoid one_pos,
          sub_zero, div_one, div_one]; nlinarith [Real.sigmoid_pos t, Real.sigmoid_lt_one t]⟩

/-- Logistic envelope constant bound: `M ≤ 4`. -/
theorem logistic_M_le_four :
    BddAbove ((fun t : ℝ ↦ Real.exp (-psiLogistic t + psiLogistic (t / 2))) '' Set.univ) ∧
      sSup ((fun t : ℝ ↦ Real.exp (-psiLogistic t + psiLogistic (t / 2))) '' Set.univ) ≤ 4 :=
  bdd_sSup_le_of_forall (by norm_num) fun t ↦ by
    simpa only [psiLogistic, Nat.cast_ofNat, neg_mul, one_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      using logExpSum_M_le_pow 2 1 t

/-! ### Unified Example `examples:nongaussian` -/

/-- **Example `examples:nongaussian`**: Student's $t$ ($\nu \ge 1$), hyperbolic secant, and
logistic distributions all belong to `globallyAnalyticClass`, satisfy `LogDensityAssumptions` with
$C_\psi = 0$ and the explicit envelope bounds $M \le 1$, $M \le 2$, $M \le 4$, and inherit the
`cor_bounded_psi` rejection-sampling TV guarantees. -/
theorem ex_nongaussian :
    ∃ cTilde : ℝ, 0 < cTilde ∧
      (∀ {ν : ℝ}, 1 ≤ ν →
        let R := 6 * Real.exp 1 * (ν + 1)
        let M := sSup
          ((fun t : ℝ ↦ Real.exp (-psiStudentT ν t + psiStudentT ν (t / 2))) '' Set.univ)
        psiStudentT ν ∈ globallyAnalyticClass R ∧ LogDensityAssumptions (psiStudentT ν) 0 R ∧
          M ≤ 1 ∧ (∀ {τ : ℝ}, 0 < τ → ∀ y θ : ℝ, locationTargetDensity (psiStudentT ν) τ y θ =
            TauCeti.Probability.studentTPDFReal ν ((y - θ) / τ) / τ) ∧
          ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ → cTilde * R * σ * (Real.log (cTilde / ε)) ^ 2 ≤ τ →
            ∃ N : ℕ, 1 ≤ N ∧ ∀ y₀ : ℝ, sSup ((fun θ : ℝ ↦ probTvDist
              ((gaussianSourceMeasure σ θ).bind (rejKernel
                (locationProposalKernel (psiStudentT ν) τ)
                (locationTargetDensity (psiStudentT ν) (2 * τ))
                (truncSignedKernel N σ (locationTargetDensity (psiStudentT ν) τ))
                (4 * envBound (psiStudentT ν) (2 * N) R) y₀
                (Nat.ceil (4 * (2 * M) * Real.log (3 / ε)))))
              (locationTargetMeasure (psiStudentT ν) τ θ)) '' Set.univ) ≤ ε) ∧
      (let R := 2 * Real.pi * Real.exp 1
       let M := sSup ((fun t : ℝ ↦ Real.exp (-psiSech t + psiSech (t / 2))) '' Set.univ)
       psiSech ∈ globallyAnalyticClass R ∧ LogDensityAssumptions psiSech 0 R ∧ M ≤ 2 ∧
         ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ → cTilde * R * σ * (Real.log (cTilde / ε)) ^ 2 ≤ τ →
           ∃ N : ℕ, 1 ≤ N ∧ ∀ y₀ : ℝ, sSup ((fun θ : ℝ ↦ probTvDist
             ((gaussianSourceMeasure σ θ).bind (rejKernel (locationProposalKernel psiSech τ)
               (locationTargetDensity psiSech (2 * τ)) (truncSignedKernel N σ
               (locationTargetDensity psiSech τ)) (4 * envBound psiSech (2 * N) R) y₀
               (Nat.ceil (4 * (2 * M) * Real.log (3 / ε)))))
             (locationTargetMeasure psiSech τ θ)) '' Set.univ) ≤ ε) ∧
      (let R := 2 * Real.pi * Real.exp 1
       let M := sSup ((fun t : ℝ ↦ Real.exp (-psiLogistic t + psiLogistic (t / 2))) '' Set.univ)
       psiLogistic ∈ globallyAnalyticClass R ∧ LogDensityAssumptions psiLogistic 0 R ∧ M ≤ 4 ∧
         (∀ {τ : ℝ}, 0 < τ → ∀ y θ : ℝ,
           locationTargetDensity psiLogistic τ y θ = TauCeti.Probability.logisticPDFReal θ τ y) ∧
         ∀ {ε σ τ : ℝ}, 0 < ε → ε < 1 → 0 < σ → cTilde * R * σ * (Real.log (cTilde / ε)) ^ 2 ≤ τ →
           ∃ N : ℕ, 1 ≤ N ∧ ∀ y₀ : ℝ, sSup ((fun θ : ℝ ↦ probTvDist
             ((gaussianSourceMeasure σ θ).bind (rejKernel (locationProposalKernel psiLogistic τ)
               (locationTargetDensity psiLogistic (2 * τ)) (truncSignedKernel N σ
               (locationTargetDensity psiLogistic τ)) (4 * envBound psiLogistic (2 * N) R) y₀
               (Nat.ceil (4 * (2 * M) * Real.log (3 / ε)))))
             (TauCeti.Probability.logisticMeasure θ τ)) '' Set.univ) ≤ ε) := by
  refine ⟨boundedPsiC, zero_lt_one.trans one_lt_boundedPsiC, ?_, ?_, ?_⟩
  · intro ν hν R M; have hνpos : 0 < ν := by linarith
    have hga := psiStudentT_mem_globallyAnalyticClass hν
    have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-psiStudentT ν t)) volume :=
      (funext (exp_neg_psiStudentT_eq hνpos)).symm ▸
        TauCeti.Probability.integrable_studentTPDFReal ν
    have hLog := logDensityAssumptions_of_mem_globallyAnalyticClass (by positivity) hga hint1
      ((funext (exp_neg_psiStudentT_eq hνpos)).symm ▸
        TauCeti.Probability.integral_studentTPDFReal hνpos)
      (integrable_exp_neg_two_mul (mem_globallyAnalyticClass_iff.mp hga).1.continuous hint1
        fun t ↦ by
          rw [exp_neg_psiStudentT_eq hνpos, TauCeti.Probability.studentTPDFReal_of_pos hνpos]
          exact mul_le_of_le_one_right (TauCeti.Probability.studentT_const_pos hνpos).le
            (Real.rpow_le_one_of_one_le_of_nonpos
              (by linarith [div_nonneg (sq_nonneg t) hνpos.le]) (by linarith)))
    exact ⟨hga, hLog, (studentT_M_le_one hνpos).2,
      fun hτ y θ ↦ locationTargetDensity_studentT_eq hνpos hτ y θ,
      cor_bounded_psi_tv (by positivity) hga hLog (studentT_M_le_one hνpos).1⟩
  · have hLog := logDensityAssumptions_of_mem_globallyAnalyticClass (by positivity)
      psiSech_mem_globallyAnalyticClass psiSech_density_props.1 psiSech_density_props.2.1
      psiSech_density_props.2.2
    exact ⟨psiSech_mem_globallyAnalyticClass, hLog, sech_M_le_two.2,
      cor_bounded_psi_tv (by positivity) psiSech_mem_globallyAnalyticClass hLog sech_M_le_two.1⟩
  · have hLog := logDensityAssumptions_of_mem_globallyAnalyticClass (by positivity)
      psiLogistic_mem_globallyAnalyticClass psiLogistic_density_props.1
      psiLogistic_density_props.2.1 psiLogistic_density_props.2.2
    refine ⟨psiLogistic_mem_globallyAnalyticClass, hLog, logistic_M_le_four.2,
      fun hτ y θ ↦ (locationTargetDensity_logistic_eq hτ y θ).1, fun {ε σ τ} hε0 hε1 hσ hτ_ge ↦ ?_⟩
    have hτ_pos : 0 < τ := lt_of_lt_of_le (mul_pos (by have := one_lt_boundedPsiC; positivity)
      (sq_pos_of_pos (Real.log_pos (by rw [one_lt_div hε0]; linarith [one_lt_boundedPsiC])))) hτ_ge
    obtain ⟨N, hN1, hN_tv⟩ := cor_bounded_psi_tv (by positivity)
      psiLogistic_mem_globallyAnalyticClass hLog logistic_M_le_four.1 hε0 hε1 hσ hτ_ge
    exact ⟨N, hN1, fun y₀ ↦ by simp_rw [← locationTargetMeasure_logistic_eq hτ_pos]; exact hN_tv y₀⟩

end Papers.arxiv_2510_07250
