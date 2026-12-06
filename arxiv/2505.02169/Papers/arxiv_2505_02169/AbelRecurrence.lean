module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02169.AbelSecondSolution
public import Papers.arxiv_2505_02169.JostSPPS

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Abel Recurrent Integration Procedure for Schrödinger and ZS SPPS Coefficients

This module formalizes the Abel recurrent integration procedure `(494)–(520)` from Section 3.2 of
Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and inverse
scattering problems* (`arXiv:2505.02169v1`), under standard Lean axioms:

- Recursive integral definitions `sppsRightJ1`, `sppsRightJ2`, `sppsLeftI1`, `sppsLeftI2`
  matching `(501)–(520)`;
- Abel recurrence theorems `schrRightSPPSCoeff_eq_abel_recurrence` `(494)` and
  `schrLeftSPPSCoeff_eq_abel_recurrence` `(496)` via Cayley-disk power-series matching and spatial
  reflection;
- Unconditional Zakharov-Shabat specializations `zsRightSPPSCoeff_eq_abel_recurrence` and
  `zsLeftSPPSCoeff_eq_abel_recurrence` where nonvanishing at `ρ = i/2` holds automatically.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex
open scoped ENNReal Topology

/-! ### 1. Definitions `(501)–(520)` of the Abel recurrent integrals -/

/-- First right Abel recurrent integral sequence `J_{1,n}(x)` defined in `(501)` and `(520)`. -/
@[nolint defsWithUnderscore]
noncomputable def sppsRightJ1 (Q : ℝ → ℂ) (x : ℝ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => sppsRightJ1 Q x n -
      Complex.exp (-(x : ℂ) / 2) * ODE.jostRight Q (Complex.I / 2) x * schrRightSPPSCoeff Q x n -
      ∫ t in Ioi x,
        deriv (fun s ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)) t *
          schrRightSPPSCoeff Q t n
theorem sppsRightJ1_def : sppsRightJ1 = fun Q x ↦ Nat.rec 0 fun n prev ↦
    prev - Complex.exp (-(x : ℂ) / 2) * ODE.jostRight Q (Complex.I / 2) x *
      schrRightSPPSCoeff Q x n - ∫ t in Ioi x,
      deriv (fun s ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)) t *
        schrRightSPPSCoeff Q t n := by
  ext Q x n; induction n with | zero => rfl | succ n ih => simp only [sppsRightJ1, ih]
@[simp] theorem sppsRightJ1_zero (Q : ℝ → ℂ) (x : ℝ) : sppsRightJ1 Q x 0 = 0 := by rfl
@[simp] theorem sppsRightJ1_succ (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsRightJ1 Q x (n + 1) = sppsRightJ1 Q x n -
      Complex.exp (-(x : ℂ) / 2) * ODE.jostRight Q (Complex.I / 2) x * schrRightSPPSCoeff Q x n -
      ∫ t in Ioi x,
        deriv (fun s ↦ ODE.jostRight Q (Complex.I / 2) s * Complex.exp (-(s : ℂ) / 2)) t *
          schrRightSPPSCoeff Q t n := by rfl

/-- Second right Abel recurrent integral sequence `J_{2,n}(x)` defined in `(506)` and `(520)`. -/
@[nolint defsWithUnderscore]
noncomputable def sppsRightJ2 (Q : ℝ → ℂ) (x : ℝ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => sppsRightJ2 Q x n -
      Complex.exp (-(x : ℂ) / 2) * abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x *
        schrRightSPPSCoeff Q x n -
      ∫ t in Ioi x, deriv (fun s ↦
        abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s * Complex.exp (-(s : ℂ) / 2)) t *
          schrRightSPPSCoeff Q t n
theorem sppsRightJ2_def : sppsRightJ2 = fun Q x ↦ Nat.rec 0 fun n prev ↦
    prev - Complex.exp (-(x : ℂ) / 2) * abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x *
      schrRightSPPSCoeff Q x n - ∫ t in Ioi x, deriv (fun s ↦
        abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s * Complex.exp (-(s : ℂ) / 2)) t *
          schrRightSPPSCoeff Q t n := by
  ext Q x n; induction n with | zero => rfl | succ n ih => simp only [sppsRightJ2, ih]
@[simp] theorem sppsRightJ2_zero (Q : ℝ → ℂ) (x : ℝ) : sppsRightJ2 Q x 0 = 0 := by rfl
@[simp] theorem sppsRightJ2_succ (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsRightJ2 Q x (n + 1) = sppsRightJ2 Q x n -
      Complex.exp (-(x : ℂ) / 2) * abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x *
        schrRightSPPSCoeff Q x n -
      ∫ t in Ioi x, deriv (fun s ↦
        abelSecondRight (ODE.jostRight Q (Complex.I / 2)) s * Complex.exp (-(s : ℂ) / 2)) t *
          schrRightSPPSCoeff Q t n := by rfl

/-- First left Abel recurrent integral sequence `I_{1,n}(x)` defined in `(511)` and `(520)`. -/
@[nolint defsWithUnderscore]
noncomputable def sppsLeftI1 (Q : ℝ → ℂ) (x : ℝ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => sppsLeftI1 Q x n +
      Complex.exp ((x : ℂ) / 2) * ODE.jostLeft Q (Complex.I / 2) x * schrLeftSPPSCoeff Q x n -
      ∫ t in Iio x,
        deriv (fun s ↦ ODE.jostLeft Q (Complex.I / 2) s * Complex.exp ((s : ℂ) / 2)) t *
          schrLeftSPPSCoeff Q t n
theorem sppsLeftI1_def : sppsLeftI1 = fun Q x ↦ Nat.rec 0 fun n prev ↦
    prev + Complex.exp ((x : ℂ) / 2) * ODE.jostLeft Q (Complex.I / 2) x *
      schrLeftSPPSCoeff Q x n - ∫ t in Iio x,
      deriv (fun s ↦ ODE.jostLeft Q (Complex.I / 2) s * Complex.exp ((s : ℂ) / 2)) t *
        schrLeftSPPSCoeff Q t n := by
  ext Q x n; induction n with | zero => rfl | succ n ih => simp only [sppsLeftI1, ih]
@[simp] theorem sppsLeftI1_zero (Q : ℝ → ℂ) (x : ℝ) : sppsLeftI1 Q x 0 = 0 := by rfl
@[simp] theorem sppsLeftI1_succ (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsLeftI1 Q x (n + 1) = sppsLeftI1 Q x n +
      Complex.exp ((x : ℂ) / 2) * ODE.jostLeft Q (Complex.I / 2) x * schrLeftSPPSCoeff Q x n -
      ∫ t in Iio x,
        deriv (fun s ↦ ODE.jostLeft Q (Complex.I / 2) s * Complex.exp ((s : ℂ) / 2)) t *
          schrLeftSPPSCoeff Q t n := by rfl

/-- Second left Abel recurrent integral sequence `I_{2,n}(x)` defined in `(517)` and `(520)`. -/
@[nolint defsWithUnderscore]
noncomputable def sppsLeftI2 (Q : ℝ → ℂ) (x : ℝ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => sppsLeftI2 Q x n +
      Complex.exp ((x : ℂ) / 2) * abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) x *
        schrLeftSPPSCoeff Q x n -
      ∫ t in Iio x, deriv (fun s ↦
        abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) s * Complex.exp ((s : ℂ) / 2)) t *
          schrLeftSPPSCoeff Q t n
theorem sppsLeftI2_def : sppsLeftI2 = fun Q x ↦ Nat.rec 0 fun n prev ↦
    prev + Complex.exp ((x : ℂ) / 2) * abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) x *
      schrLeftSPPSCoeff Q x n - ∫ t in Iio x, deriv (fun s ↦
        abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) s * Complex.exp ((s : ℂ) / 2)) t *
          schrLeftSPPSCoeff Q t n := by
  ext Q x n; induction n with | zero => rfl | succ n ih => simp only [sppsLeftI2, ih]
@[simp] theorem sppsLeftI2_zero (Q : ℝ → ℂ) (x : ℝ) : sppsLeftI2 Q x 0 = 0 := by rfl
@[simp] theorem sppsLeftI2_succ (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsLeftI2 Q x (n + 1) = sppsLeftI2 Q x n +
      Complex.exp ((x : ℂ) / 2) * abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) x *
        schrLeftSPPSCoeff Q x n -
      ∫ t in Iio x, deriv (fun s ↦
        abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) s * Complex.exp ((s : ℂ) / 2)) t *
          schrLeftSPPSCoeff Q t n := by rfl

/-! ### 2. Coefficient bounds, power-series identity, and right Abel recurrence `(494)` -/

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  simpa [mul_comm] using (by simpa using Complex.ofRealCLM.hasDerivAt.const_mul c :
    HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t).cexp

private lemma hasDerivAt_cexp_neg_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2))
      (-(1 / 2 : ℂ) * Complex.exp (-(t : ℂ) / 2)) t := by
  rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ) / 2)) =
      fun s : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (s : ℂ)) from funext fun s ↦ by ring_nf]
  exact (hasDerivAt_cexp_mul (-(1 / 2 : ℂ)) t).congr_deriv (by ring_nf)

private lemma tendsto_cexp_neg_atTop :
    Tendsto (fun b : ℝ ↦ Complex.exp (-(b : ℂ))) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| (Real.tendsto_exp_atBot.comp
    tendsto_neg_atTop_atBot).congr fun b ↦ by simp [Complex.norm_exp]

private lemma jostRight_diff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    Differentiable ℝ (ODE.jostRight Q ρ) :=
  (ODE.isSchrodingerSol_iff.mp (hQ.isSchrodingerSol_jostRight hρ)).1

private lemma measurePreserving_shiftAdd (x : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ x + u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Ioi x)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ x + u) volume volume :=
    ⟨measurable_const.add measurable_id, map_add_left_eq_self volume x⟩
  have hpre : (fun u : ℝ ↦ x + u) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext u; simp
  rw [← hpre]; exact hmp.restrict_preimage_emb (Homeomorph.addLeft x).measurableEmbedding (Ioi x)

private lemma continuous_schrRightSPPSCoeff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (n : ℕ) : Continuous (fun t : ℝ ↦ schrRightSPPSCoeff Q t n) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let R : ℝ := t₀ - 1; let B : ℝ := Real.exp (ODE.faddeevMomentRight Q R)
  have hbound_int : IntegrableOn (fun u : ℝ ↦
      B * ((1 / 2) * ODE.faddeevTailRight Q ((R + (R + u)) / 2))) (Ioi (0 : ℝ)) volume :=
    (((measurePreserving_shiftAdd R).integrable_comp_emb
      (Homeomorph.addLeft R).measurableEmbedding).mpr
      (hQ.integrableOn_half_tail_avg_Ioi R).1).const_mul B |>.congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hcont_fn : ContinuousAt (fun t ↦ ∫ u in Ioi (0 : ℝ),
      ODE.levinKernelRight Q t (t + u) * (Polynomial.laguerreExpFun n u : ℂ)) t₀ := by
    refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
        with t _
      exact ((hQ.continuousOn_levinKernelRight.comp
        (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
        fun u hu ↦ by simp [(mem_Ioi.mp hu).le]).mul (Complex.continuous_ofReal.comp
          (Polynomial.continuous_laguerreExpFun n)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
        with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖ODE.levinKernelRight Q t (t + u)‖ * |Polynomial.laguerreExpFun n u|
          ≤ ‖ODE.levinKernelRight Q t (t + u)‖ * 1 := mul_le_mul_of_nonneg_left
            (Polynomial.abs_laguerreExpFun_le_one n (mem_Ioi.mp hu).le) (norm_nonneg _)
        _ ≤ (1 / 2) * ODE.faddeevTailRight Q ((t + (t + u)) / 2) *
              Real.exp (ODE.faddeevMomentRight Q t) := by
            simpa using hQ.norm_levinKernelRight_le (x := t) (t := t + u)
              (by linarith [mem_Ioi.mp hu])
        _ ≤ B * ((1 / 2) * ODE.faddeevTailRight Q ((R + (R + u)) / 2)) :=
            (mul_le_mul (mul_le_mul_of_nonneg_left (hQ.antitone_faddeevTailRight
              (by linarith [(mem_Ioo.mp ht).1] : (R + (R + u)) / 2 ≤ (t + (t + u)) / 2))
              (by positivity)) (Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight
                (mem_Ioo.mp ht).1.le)) (Real.exp_pos _).le (mul_nonneg (by positivity)
                (ODE.faddeevTailRight_nonneg _ _))).trans_eq (by dsimp [B, R]; ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hopen : {p : ℝ × ℝ | p.1 ≤ p.2} ∈ 𝓝 (t₀, t₀ + u) :=
        mem_of_superset ((isOpen_lt continuous_fst continuous_snd).mem_nhds
          (by dsimp; linarith [mem_Ioi.mp hu])) fun _ h ↦ le_of_lt h
      exact ((hQ.continuousOn_levinKernelRight.continuousAt hopen).comp
        (f := fun t : ℝ ↦ (t, t + u))
        ((by fun_prop : Continuous fun t : ℝ ↦ (t, t + u)).continuousAt (x := t₀))).mul
        continuousAt_const
  simpa [schrRightSPPSCoeff_def, Polynomial.laguerreExpCoeff_apply] using hcont_fn

private lemma exists_bound_norm_schrRightSPPSCoeff {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ x, ∀ n : ℕ, ‖schrRightSPPSCoeff Q t n‖ ≤ C := by
  let A : ℝ := (1 / 2) * ODE.faddeevTailRight Q x * Real.exp (ODE.faddeevMomentRight Q x)
  let B : ℝ := Real.exp (ODE.faddeevMomentRight Q x)
  refine ⟨Real.sqrt (A * B * ODE.faddeevMomentRight Q x), Real.sqrt_nonneg _, fun t htx n ↦ ?_⟩
  have hmem : MemLp (fun u ↦ ODE.levinKernelRight Q t (t + u)) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hQ.memLp_two_levinKernelRight_Ioi t).comp_measurePreserving (measurePreserving_shiftAdd t)
  have hle_sum : ‖schrRightSPPSCoeff Q t n‖ ^ 2 ≤
      ∑' k : ℕ, ‖Polynomial.laguerreExpCoeff (fun u ↦ ODE.levinKernelRight Q t (t + u)) k‖ ^ 2 := by
    simpa [schrRightSPPSCoeff_apply] using
      (Polynomial.summable_norm_laguerreExpCoeff_sq hmem).le_tsum n fun k _ ↦ sq_nonneg _
  have h_avg := hQ.integrableOn_half_tail_avg_Ioi x
  have h_avg_0 : IntegrableOn (fun u : ℝ ↦ (1 / 2) * ODE.faddeevTailRight Q ((x + (x + u)) / 2))
      (Ioi (0 : ℝ)) volume ∧ (∫ u in Ioi (0 : ℝ),
      (1 / 2) * ODE.faddeevTailRight Q ((x + (x + u)) / 2)) = ODE.faddeevMomentRight Q x :=
    ⟨((measurePreserving_shiftAdd x).integrable_comp_emb
      (Homeomorph.addLeft x).measurableEmbedding).mpr h_avg.1, by
      rw [← h_avg.2, ← (measurePreserving_shiftAdd x).integral_comp
        (Homeomorph.addLeft x).measurableEmbedding
        (fun s : ℝ ↦ (1 / 2) * ODE.faddeevTailRight Q ((x + s) / 2))]⟩
  have hint_sq : (∫ u in Ioi (0 : ℝ), ‖ODE.levinKernelRight Q t (t + u)‖ ^ 2) ≤
      A * B * ODE.faddeevMomentRight Q x := by
    refine (setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp
      hmem) (h_avg_0.1.const_mul (A * B)) measurableSet_Ioi fun u hu ↦ ?_).trans_eq
      (by rw [MeasureTheory.integral_const_mul, h_avg_0.2])
    have hK_le := hQ.norm_levinKernelRight_le (x := t) (t := t + u)
      (by linarith [(mem_Ioi.mp hu).le])
    have h1 : ‖ODE.levinKernelRight Q t (t + u)‖ ≤ A :=
      hK_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hQ.antitone_faddeevTailRight
        (by linarith [(mem_Ioi.mp hu).le])) (by positivity))
        (Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight htx))
        (Real.exp_pos _).le (mul_nonneg (by positivity) (ODE.faddeevTailRight_nonneg _ _)))
    have h2 : ‖ODE.levinKernelRight Q t (t + u)‖ ≤
        B * ((1 / 2) * ODE.faddeevTailRight Q ((x + (x + u)) / 2)) :=
      hK_le.trans_eq (by ring) |>.trans (mul_le_mul (Real.exp_le_exp.mpr
        (hQ.antitone_faddeevMomentRight htx)) (mul_le_mul_of_nonneg_left
        (hQ.antitone_faddeevTailRight (by linarith [(mem_Ioi.mp hu).le])) (by positivity))
        (mul_nonneg (by positivity) (ODE.faddeevTailRight_nonneg _ _)) (by positivity))
    rw [sq]; exact (mul_le_mul h1 h2 (norm_nonneg _) (by
      exact mul_nonneg (mul_nonneg (by positivity) (ODE.faddeevTailRight_nonneg _ _))
        (Real.exp_pos _).le)).trans_eq (by ring)
  exact Real.le_sqrt_of_sq_le
    (hle_sum.trans ((Polynomial.tsum_norm_laguerreExpCoeff_sq hmem).trans_le hint_sq))

private lemma summable_mul_pow_of_norm_le {c : ℕ → ℂ} {B : ℝ} (hc : ∀ k, ‖c k‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable fun k : ℕ ↦ c k * z ^ k :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left B)
    fun k ↦ by rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hc k) (by positivity)

private lemma summable_cayley_mul_of_norm_le {c : ℕ → ℂ} {B : ℝ} (hc : ∀ k, ‖c k‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * z ^ k * c k :=
  (summable_mul_pow_of_norm_le (c := fun k ↦ (-1 : ℂ) ^ k * c k)
    (fun k ↦ by simpa using hc k) hz).congr fun k ↦ by ring

private lemma continuous_deriv_mul_cexp_neg_div_two {Q : ℝ → ℂ} {f : ℝ → ℂ}
    (hf : ODE.IsSchrodingerSol Q (Complex.I / 2) f) :
    Continuous (deriv fun t : ℝ ↦ f t * Complex.exp (-(t : ℂ) / 2)) := by
  obtain ⟨hf1, hf2, _⟩ := ODE.isSchrodingerSol_iff.mp hf
  rw [show deriv (fun t : ℝ ↦ f t * Complex.exp (-(t : ℂ) / 2)) = fun t : ℝ ↦
      (deriv f t - (1 / 2 : ℂ) * f t) * Complex.exp (-(t : ℂ) / 2) from funext fun t ↦
    (((hf1 t).hasDerivAt.mul (hasDerivAt_cexp_neg_div_two t)).congr_deriv (by ring)).deriv]
  exact (hf2.sub (continuous_const.mul hf1.continuous)).mul (by fun_prop)

private lemma eq_of_tsum_pow_eq_on_ball {c₁ c₂ : ℕ → ℂ} {B : ℝ}
    (hc₁ : ∀ n : ℕ, ‖c₁ n‖ ≤ B) (hc₂ : ∀ n : ℕ, ‖c₂ n‖ ≤ B)
    (heq : ∀ z : ℂ, ‖z‖ < 1 / 2 → (∑' n : ℕ, c₁ n * z ^ n) = ∑' n : ℕ, c₂ n * z ^ n)
    (n : ℕ) : c₁ n = c₂ n := by
  let d : ℕ → ℂ := fun k ↦ c₁ k - c₂ k
  have hd_bd : ∀ k : ℕ, ‖d k‖ ≤ 2 * B := fun k ↦
    (norm_sub_le (c₁ k) (c₂ k)).trans (by linarith [hc₁ k, hc₂ k])
  have hB0 : 0 ≤ B := (norm_nonneg (c₁ 0)).trans (hc₁ 0)
  have hd_zero : ∀ z : ℂ, ‖z‖ < 1 / 2 → (∑' k : ℕ, d k * z ^ k) = 0 := fun z hz ↦ by
    rw [show (fun k : ℕ ↦ d k * z ^ k) = fun k ↦ c₁ k * z ^ k - c₂ k * z ^ k from
        funext fun k ↦ by dsimp [d]; ring,
      (summable_mul_pow_of_norm_le hc₁ (by linarith)).tsum_sub
        (summable_mul_pow_of_norm_le hc₂ (by linarith)), heq z hz, sub_self]
  have hd_all : ∀ m : ℕ, d m = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_contra hm; have hm_pos : 0 < ‖d m‖ := norm_pos_iff.mpr hm
      let r : ℝ := min (1 / 4) (‖d m‖ / (8 * B + 1))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hm_pos (by linarith))
      have hr_le : r ≤ 1 / 4 := min_le_left _ _
      let z : ℂ := (r : ℂ)
      have hz_norm : ‖z‖ = r := by simp [z, abs_of_pos hr_pos]
      have hz_lt : ‖z‖ < 1 / 2 := by rw [hz_norm]; linarith
      have hsum_bd : ∀ j : ℕ, Summable (fun k : ℕ ↦ d (k + j) * z ^ k) := fun j ↦
        summable_mul_pow_of_norm_le (fun k ↦ hd_bd (k + j)) (by linarith)
      have hsplit := (hsum_bd 0).sum_add_tsum_nat_add m
      rw [show (∑' k : ℕ, d (k + 0) * z ^ k) = ∑' k : ℕ, d k * z ^ k by simp, hd_zero z hz_lt,
        Finset.sum_eq_zero fun k hk ↦ by rw [add_zero, ih k (Finset.mem_range.mp hk), zero_mul],
        zero_add] at hsplit
      have hmul_eq : z ^ m * ∑' k : ℕ, d (k + m) * z ^ k = 0 := by
        rw [← (hsum_bd m).tsum_mul_left]
        exact (tsum_congr fun k ↦ by rw [add_zero, pow_add]; ring).trans hsplit
      have hsplit1 := (hsum_bd m).sum_add_tsum_nat_add 1
      rw [(mul_eq_zero.mp hmul_eq).resolve_left
          (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr_pos.ne')),
        Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, mul_one] at hsplit1
      have hsum_t : Summable (fun k : ℕ ↦ (2 * B) * r ^ (k + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le (by linarith)).mul_left (2 * B * r)).congr
          fun k ↦ by rw [pow_succ']; ring
      have hbd : ∀ k : ℕ, ‖d (k + 1 + m) * z ^ (k + 1)‖ ≤ (2 * B) * r ^ (k + 1) := fun k ↦ by
        rw [norm_mul, norm_pow, hz_norm]; exact mul_le_mul_of_nonneg_right (hd_bd _) (by positivity)
      have hsum_n : Summable (fun k : ℕ ↦ ‖d (k + 1 + m) * z ^ (k + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_t
      have hle_tail : ‖d m‖ ≤ (2 * B * r) * (1 - r)⁻¹ := by
        rw [eq_neg_of_add_eq_zero_left hsplit1, norm_neg]
        refine (norm_tsum_le_tsum_norm hsum_n).trans
          ((hsum_n.tsum_le_tsum hbd hsum_t).trans_eq ?_)
        simpa [← tsum_mul_left, pow_succ', mul_assoc] using
          congrArg ((2 * B * r) * ·) (tsum_geometric_of_lt_one hr_pos.le (by linarith : r < 1))
      have h4 : (1 - r)⁻¹ ≤ (4 / 3 : ℝ) := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
      exact lt_irrefl _ <| calc ‖d m‖ ≤ (2 * B * r) * (1 - r)⁻¹ := hle_tail
        _ ≤ (2 * B * r) * (4 / 3 : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ (8 * B / 3) * (‖d m‖ / (8 * B + 1)) := by
            nlinarith [min_le_right (1 / 4) (‖d m‖ / (8 * B + 1))]
        _ = (8 * B / (3 * (8 * B + 1))) * ‖d m‖ := by field_simp
        _ < 1 * ‖d m‖ := mul_lt_mul_of_pos_right
            (by rw [div_lt_one (by linarith)]; linarith) hm_pos
        _ = ‖d m‖ := one_mul _
  exact sub_eq_zero.mp (hd_all n)

private lemma tsum_one_add_mul_cayley {a : ℕ → ℂ} {B : ℝ} (ha : ∀ k, ‖a k‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (z + 1) * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k * a k =
      a 0 + ∑' k : ℕ, (-1 : ℂ) ^ k * (a k - a (k + 1)) * z ^ (k + 1) := by
  have hsum := summable_cayley_mul_of_norm_le ha hz
  have htail : (∑' k : ℕ, (-1 : ℂ) ^ k * (a k - a (k + 1)) * z ^ (k + 1)) =
      (∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (k + 1) * a k) +
        ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * z ^ (k + 1) * a (k + 1) := by
    rw [← (hsum.mul_left z |>.congr fun k ↦ by rw [pow_succ]; ring).tsum_add
      ((summable_nat_add_iff 1).mpr hsum)]
    exact tsum_congr fun k ↦ by rw [pow_succ (-1 : ℂ)]; ring
  have hsplit := (hsum.sum_add_tsum_nat_add 1).symm
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hsplit
  have hmul_z : z * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k * a k =
      ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ (k + 1) * a k :=
    tsum_mul_left.symm.trans (tsum_congr fun k ↦ by rw [pow_succ]; ring)
  rw [htail, ← hmul_z]; linear_combination hsplit

private lemma jostRight_mul_exp_sub_one_eq_tsum {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    ODE.jostRight Q (Complex.cayleyDiskToUpper z) t *
        Complex.exp (-Complex.I * Complex.cayleyDiskToUpper z * (t : ℂ)) - 1 =
      (z + 1) * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k * schrRightSPPSCoeff Q t k := by
  have hz_ne1 : z ≠ -1 := fun h ↦ by have := congrArg norm h; simp at this; linarith
  have hj := jostRight_eq_cayley_tsum hQ (Complex.im_cayleyDiskToUpper_pos hz) t
  rw [Complex.cayleyUpperToDisk_cayleyDiskToUpper hz_ne1] at hj
  have hexp_c : Complex.exp (Complex.I * Complex.cayleyDiskToUpper z * (t : ℂ)) *
      Complex.exp (-Complex.I * Complex.cayleyDiskToUpper z * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hj, mul_assoc]
  linear_combination (1 + (z + 1) * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k * schrRightSPPSCoeff Q t k) *
    hexp_c

private lemma integral_deriv_mul_jostRight_sub_one {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {x Cx : ℝ} (hCx : ∀ t ≥ x, ∀ n : ℕ, ‖schrRightSPPSCoeff Q t n‖ ≤ Cx)
    {z : ℂ} (hz : ‖z‖ < 1) {φ : ℝ → ℂ} (hφ_int : IntegrableOn (deriv φ) (Ioi x) volume)
    (hφ_dcont : Continuous (deriv φ)) :
    let m : ℝ → ℂ := fun t ↦ ODE.jostRight Q (Complex.cayleyDiskToUpper z) t *
      Complex.exp (-Complex.I * Complex.cayleyDiskToUpper z * (t : ℂ))
    φ x * (m x - 1) + ∫ t in Ioi x, deriv φ t * (m t - 1) =
      (z + 1) * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k *
        (φ x * schrRightSPPSCoeff Q x k +
          ∫ t in Ioi x, deriv φ t * schrRightSPPSCoeff Q t k) := by
  dsimp only; have hm_series := jostRight_mul_exp_sub_one_eq_tsum hQ hz
  let F : ℕ → ℝ → ℂ := fun k t ↦ deriv φ t * ((-1 : ℂ) ^ k * z ^ k * schrRightSPPSCoeff Q t k)
  have hF_bd : ∀ k : ℕ, ∀ t ∈ Ioi x, ‖F k t‖ ≤ (Cx * ‖z‖ ^ k) * ‖deriv φ t‖ := fun k t ht ↦ by
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hCx t (mem_Ioi.mp ht).le k) (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi x)) := fun k ↦
    (hφ_int.norm.const_mul (Cx * ‖z‖ ^ k)).mono'
      (hφ_dcont.mul (continuous_const.mul
        (continuous_schrRightSPPSCoeff hQ k))).aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono (hF_bd k))
  have hF_sum : Summable (fun k : ℕ ↦ ∫ t in Ioi x, ‖F k t‖) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left
      (Cx * ∫ t in Ioi x, ‖deriv φ t‖)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
      (setIntegral_mono_on (hF_int k).norm (hφ_int.norm.const_mul (Cx * ‖z‖ ^ k))
        measurableSet_Ioi (hF_bd k)).trans_eq (by rw [MeasureTheory.integral_const_mul]; ring)
  have hint_eq : (∫ t in Ioi x, deriv φ t * (ODE.jostRight Q (Complex.cayleyDiskToUpper z) t *
      Complex.exp (-Complex.I * Complex.cayleyDiskToUpper z * (t : ℂ)) - 1)) =
      (z + 1) * ∫ t in Ioi x, ∑' k : ℕ, F k t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hm_series t, show (∑' k : ℕ, F k t) =
      deriv φ t * ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k * schrRightSPPSCoeff Q t k from tsum_mul_left]
    ring
  rw [hint_eq, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    hm_series x, ← mul_assoc, mul_comm (φ x) (z + 1), mul_assoc (z + 1), ← mul_add, ← tsum_mul_left,
    ← ((summable_cayley_mul_of_norm_le (hCx x le_rfl) hz).mul_left (φ x)).tsum_add
      (hF_sum.of_norm_bounded fun k ↦ MeasureTheory.norm_integral_le_integral_norm _)]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [mul_add, ← MeasureTheory.integral_const_mul]; congr 1
  · ring
  · congr 1; ext t; dsimp [F]; ring

private lemma integral_I_bound {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {x Cx : ℝ} (hCx : ∀ t ≥ x, ∀ n : ℕ, ‖schrRightSPPSCoeff Q t n‖ ≤ Cx)
    {φ : ℝ → ℂ} (hφ_int : IntegrableOn (deriv φ) (Ioi x) volume)
    (hφ_dc : Continuous (deriv φ)) :
    ∃ B : ℝ, ∀ j : ℕ, ‖φ x * schrRightSPPSCoeff Q x j +
      ∫ t in Ioi x, deriv φ t * schrRightSPPSCoeff Q t j‖ ≤ B := by
  refine ⟨(‖φ x‖ + ∫ t in Ioi x, ‖deriv φ t‖) * Cx, fun j ↦ ?_⟩
  have hint : IntegrableOn (fun t ↦ deriv φ t * schrRightSPPSCoeff Q t j) (Ioi x) volume :=
    (hφ_int.norm.const_mul Cx).mono' (hφ_dc.aestronglyMeasurable.restrict.mul
      (continuous_schrRightSPPSCoeff hQ j).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [norm_mul, mul_comm Cx]
        exact mul_le_mul_of_nonneg_left (hCx t (mem_Ioi.mp ht).le j) (norm_nonneg _))
  have hnorm : ‖∫ t in Ioi x, deriv φ t * schrRightSPPSCoeff Q t j‖ ≤
      (∫ t in Ioi x, ‖deriv φ t‖) * Cx :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans <| by
      rw [← MeasureTheory.integral_mul_const]
      exact setIntegral_mono_on hint.norm (hφ_int.norm.mul_const Cx) measurableSet_Ioi
        fun t ht ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hCx t (mem_Ioi.mp ht).le j) (norm_nonneg _)
  have hx_le : ‖φ x * schrRightSPPSCoeff Q x j‖ ≤ ‖φ x‖ * Cx := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hCx x le_rfl j) (norm_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add hx_le hnorm)).trans_eq (by ring)

private lemma schrRightSPPSCoeff_eq_abel_recurrence_step
    {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (x : ℝ) (k : ℕ) :
    schrRightSPPSCoeff Q x (k + 1) - schrRightSPPSCoeff Q x k =
      -2 * Complex.exp ((x : ℂ) / 2) *
        (abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x *
          (sppsRightJ1 Q x (k + 1) - sppsRightJ1 Q x k) -
          ODE.jostRight Q (Complex.I / 2) x *
          (sppsRightJ2 Q x (k + 1) - sppsRightJ2 Q x k)) := by
  let e₀ := ODE.jostRight Q (Complex.I / 2); let η := abelSecondRight e₀
  let φ₁ : ℝ → ℂ := fun t ↦ e₀ t * Complex.exp (-(t : ℂ) / 2)
  let φ₂ : ℝ → ℂ := fun t ↦ η t * Complex.exp (-(t : ℂ) / 2)
  have he₀_sol := hQ.isSchrodingerSol_jostRight (ρ := Complex.I / 2) (by simp)
  have hη_sol := isSchrodingerSol_abelSecondRight hQ h0
  have hφ₁_lim : Tendsto φ₁ atTop (𝓝 0) := tendsto_jostRight_mul_exp_neg_half hQ
  have hφ₂_lim : Tendsto φ₂ atTop (𝓝 1) := tendsto_abelSecondRight_mul_exp_neg hQ h0
  have hφ₁'_int := integrableOn_deriv_jostRight_mul_exp_neg hQ
  have hφ₂'_int := integrableOn_deriv_abelSecondRight_mul_exp_neg hQ h0
  obtain ⟨Cx, hCx0, hCx⟩ := exists_bound_norm_schrRightSPPSCoeff hQ x
  let I₁ : ℕ → ℂ := fun j ↦
    φ₁ x * schrRightSPPSCoeff Q x j + ∫ t in Ioi x, deriv φ₁ t * schrRightSPPSCoeff Q t j
  let I₂ : ℕ → ℂ := fun j ↦
    φ₂ x * schrRightSPPSCoeff Q x j + ∫ t in Ioi x, deriv φ₂ t * schrRightSPPSCoeff Q t j
  obtain ⟨B₁, hB₁⟩ :=
    integral_I_bound hQ hCx (hφ₁'_int x) (continuous_deriv_mul_cexp_neg_div_two he₀_sol)
  obtain ⟨B₂, hB₂⟩ :=
    integral_I_bound hQ hCx (hφ₂'_int x) (continuous_deriv_mul_cexp_neg_div_two hη_sol)
  have hps : ∀ z : ℂ, ‖z‖ < 1 / 2 →
      (z + 1) * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * schrRightSPPSCoeff Q x j =
        schrRightSPPSCoeff Q x 0 - 2 * Complex.exp ((x : ℂ) / 2) * z *
          (η x * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₁ j -
            e₀ x * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₂ j) := fun z hz_half ↦ by
    have hz : ‖z‖ < 1 := by linarith
    have hz_add1 : z + 1 ≠ 0 := fun h ↦ by
      have := congrArg norm (eq_neg_of_add_eq_zero_left h); simp at this; linarith
    let ρ := Complex.cayleyDiskToUpper z
    have hρ : 0 < ρ.im := Complex.im_cayleyDiskToUpper_pos hz
    let y := ODE.jostRight Q ρ
    let m : ℝ → ℂ := fun t ↦ y t * Complex.exp (-Complex.I * ρ * (t : ℂ))
    let w : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) / 2) * m t
    have hm_lim : Tendsto m atTop (𝓝 1) := by
      simpa [m, neg_mul] using hQ.tendsto_jostRight_mul_exp_atTop hρ.le
    have hm_deriv : ∀ t : ℝ, HasDerivAt m
        ((deriv y t - Complex.I * ρ * y t) * Complex.exp (-Complex.I * ρ * (t : ℂ))) t := fun t ↦
      ((jostRight_diff hQ hρ.le t).hasDerivAt.mul
        (hasDerivAt_cexp_mul (-Complex.I * ρ) t)).congr_deriv (by ring)
    have hdm_lim : Tendsto (deriv m) atTop (𝓝 0) := by
      have hsub := (hQ.tendsto_deriv_jostRight_mul_exp_atTop hρ.le).sub
        (hm_lim.const_mul (Complex.I * ρ))
      rw [mul_one, sub_self] at hsub
      exact hsub.congr fun t ↦ by rw [(hm_deriv t).deriv]; dsimp [m]; rw [neg_mul]; ring
    have hw_deriv_b : ∀ t : ℝ, deriv w t =
        Complex.exp (-(t : ℂ) / 2) * (deriv m t - (1 / 2 : ℂ) * m t) := fun t ↦
      (((hasDerivAt_cexp_neg_div_two t).mul (hm_deriv t)).congr_deriv
        (by rw [(hm_deriv t).deriv]; ring)).deriv
    have hB₁_lim : Tendsto (fun b : ℝ ↦ e₀ b * deriv w b - deriv e₀ b * w b) atTop (𝓝 0) := by
      rw [show (fun b : ℝ ↦ e₀ b * deriv w b - deriv e₀ b * w b) = fun b : ℝ ↦
          Complex.exp (-(b : ℂ)) *
            ((e₀ b * Complex.exp (-Complex.I * (Complex.I / 2) * (b : ℂ))) *
              (deriv m b - (1 / 2 : ℂ) * m b) -
            (deriv e₀ b * Complex.exp (-Complex.I * (Complex.I / 2) * (b : ℂ))) * m b) from
        funext fun b ↦ by
          rw [hw_deriv_b b]
          have h1 : Complex.exp (-(b : ℂ)) *
              Complex.exp (-Complex.I * (Complex.I / 2) * (b : ℂ)) =
              Complex.exp (-(b : ℂ) / 2) := by
            rw [← Complex.exp_add]; congr 1; ring_nf; simp only [Complex.I_sq]; ring
          dsimp [w]
          linear_combination
            (e₀ b * (deriv m b - (1 / 2 : ℂ) * m b) - deriv e₀ b * m b) * h1.symm]
      simpa [neg_mul] using tendsto_cexp_neg_atTop.mul
        (((hQ.tendsto_jostRight_mul_exp_atTop (ρ := Complex.I / 2) (by simp)).mul
          (hdm_lim.sub (hm_lim.const_mul _))).sub
          ((hQ.tendsto_deriv_jostRight_mul_exp_atTop (ρ := Complex.I / 2) (by simp)).mul hm_lim))
    have hB₂_lim : Tendsto (fun b : ℝ ↦ η b * deriv w b - deriv η b * w b) atTop (𝓝 (-1)) := by
      have hsub := ((tendsto_abelSecondRight_mul_exp_neg hQ h0).mul
        (hdm_lim.sub (hm_lim.const_mul (1 / 2 : ℂ)))).sub
        ((tendsto_deriv_abelSecondRight_mul_exp_neg hQ h0).mul hm_lim)
      rw [show (1 : ℂ) * (0 - (1 / 2 : ℂ) * 1) - (1 / 2 : ℂ) * 1 = -1 by ring] at hsub
      exact hsub.congr fun b ↦ by rw [hw_deriv_b b]; dsimp [w]; ring
    have hw_x : w x = e₀ x - (2 * z / (z + 1)) *
        (η x * (φ₁ x * (m x - 1) + ∫ t in Ioi x, deriv φ₁ t * (m t - 1)) -
          e₀ x * (φ₂ x * (m x - 1) + ∫ t in Ioi x, deriv φ₂ t * (m t - 1))) := by
      have hw1 := wronskian_factor_eq_integral hQ hz he₀_sol hφ₁_lim hφ₁'_int hB₁_lim x
      have hw2 := wronskian_factor_eq_integral hQ hz hη_sol hφ₂_lim hφ₂'_int hB₂_lim x
      have hlin : η x * (0 - (e₀ x * deriv w x - deriv e₀ x * w x)) -
          e₀ x * (-1 - (η x * deriv w x - deriv η x * w x)) =
          e₀ x - (e₀ x * deriv η x - deriv e₀ x * η x) * w x := by ring
      rw [wronskian_jostRight_abelSecondRight hQ h0 x, one_mul] at hlin
      linear_combination -(congrArg (η x * ·) hw1 - congrArg (e₀ x * ·) hw2) + hlin
    rw [← jostRight_mul_exp_sub_one_eq_tsum hQ hz x]
    change m x - 1 = _
    rw [show m x = Complex.exp ((x : ℂ) / 2) * w x by
      dsimp [w]; rw [← mul_assoc, ← Complex.exp_add, show (x : ℂ) / 2 + -(x : ℂ) / 2 = 0 by ring,
        Complex.exp_zero, one_mul], hw_x,
      integral_deriv_mul_jostRight_sub_one hQ hCx hz (hφ₁'_int x)
        (continuous_deriv_mul_cexp_neg_div_two he₀_sol),
      integral_deriv_mul_jostRight_sub_one hQ hCx hz (hφ₂'_int x)
        (continuous_deriv_mul_cexp_neg_div_two hη_sol)]
    change Complex.exp ((x : ℂ) / 2) * (e₀ x - (2 * z / (z + 1)) *
        (η x * ((z + 1) * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₁ j) -
          e₀ x * ((z + 1) * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₂ j))) - 1 = _
    rw [mul_sub, show Complex.exp ((x : ℂ) / 2) * e₀ x = schrRightSPPSCoeff Q x 0 + 1 by
        linear_combination -(schrRightSPPSCoeff_zero hQ x),
      show (2 * z / (z + 1)) * (η x * ((z + 1) * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₁ j) -
          e₀ x * ((z + 1) * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₂ j)) =
          2 * z * (η x * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₁ j -
            e₀ x * ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ j * I₂ j) by field_simp [hz_add1]]
    ring
  let d₁ : ℕ → ℂ := fun j ↦ match j with
    | 0 => schrRightSPPSCoeff Q x 0
    | j + 1 => (-1 : ℂ) ^ j * (schrRightSPPSCoeff Q x j - schrRightSPPSCoeff Q x (j + 1))
  let d₂ : ℕ → ℂ := fun j ↦ match j with
    | 0 => schrRightSPPSCoeff Q x 0
    | j + 1 => -2 * Complex.exp ((x : ℂ) / 2) * (-1 : ℂ) ^ j * (η x * I₁ j - e₀ x * I₂ j)
  have hd₁_bd : ∀ j : ℕ, ‖d₁ j‖ ≤ 2 * Cx := fun j ↦ by
    cases j with
    | zero => simpa [d₁] using (hCx x le_rfl 0).trans (by linarith)
    | succ j =>
      dsimp [d₁]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (norm_sub_le _ _).trans (by linarith [hCx x le_rfl j, hCx x le_rfl (j + 1)])
  have hd₂_bd : ∀ j : ℕ, ‖d₂ j‖ ≤
      Cx + 2 * ‖Complex.exp ((x : ℂ) / 2)‖ * (‖η x‖ * B₁ + ‖e₀ x‖ * B₂) := fun j ↦ by
    cases j with
    | zero =>
      have _ := (norm_nonneg (I₁ 0)).trans (hB₁ 0); have _ := (norm_nonneg (I₂ 0)).trans (hB₂ 0)
      exact (hCx x le_rfl 0).trans (le_add_of_nonneg_right (by positivity))
    | succ j =>
      simp only [d₂, norm_mul, norm_neg, norm_ofNat, norm_pow, norm_one, one_pow, mul_one]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hB₁ j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hB₂ j) (norm_nonneg _)))) (by positivity)).trans
        (le_add_of_nonneg_left hCx0)
  have hd_eq_sum : ∀ z : ℂ, ‖z‖ < 1 / 2 →
      (∑' j : ℕ, d₁ j * z ^ j) = ∑' j : ℕ, d₂ j * z ^ j := fun z hz ↦ by
    have hI₁ := summable_cayley_mul_of_norm_le hB₁ (by linarith : ‖z‖ < 1)
    have hI₂ := summable_cayley_mul_of_norm_le hB₂ (by linarith : ‖z‖ < 1)
    rw [← (summable_mul_pow_of_norm_le hd₁_bd (by linarith)).sum_add_tsum_nat_add 1,
      Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      show (∑' i : ℕ, d₁ (i + 1) * z ^ (i + 1)) =
        ∑' i : ℕ, (-1 : ℂ) ^ i * (schrRightSPPSCoeff Q x i -
          schrRightSPPSCoeff Q x (i + 1)) * z ^ (i + 1) from rfl,
      show d₁ 0 = schrRightSPPSCoeff Q x 0 from rfl,
      ← tsum_one_add_mul_cayley (hCx x le_rfl) (by linarith : ‖z‖ < 1), hps z hz,
      ← (summable_mul_pow_of_norm_le hd₂_bd (by linarith)).sum_add_tsum_nat_add 1,
      Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, ← hI₁.tsum_mul_left,
      ← hI₂.tsum_mul_left, ← (hI₁.mul_left (η x)).tsum_sub (hI₂.mul_left (e₀ x)), sub_eq_add_neg,
      ← neg_mul, ← ((hI₁.mul_left (η x)).sub (hI₂.mul_left (e₀ x))).tsum_mul_left]
    exact (congrArg (schrRightSPPSCoeff Q x 0 + ·) (tsum_congr fun j ↦ by
      dsimp only [d₂]; rw [pow_succ]; ring)).symm
  have heq := eq_of_tsum_pow_eq_on_ball (fun m ↦ (hd₁_bd m).trans (le_max_left _ _))
    (fun m ↦ (hd₂_bd m).trans (le_max_right _ _)) hd_eq_sum (k + 1)
  dsimp [d₁, d₂] at heq
  have hcoeff : schrRightSPPSCoeff Q x k - schrRightSPPSCoeff Q x (k + 1) =
      -2 * Complex.exp ((x : ℂ) / 2) * (η x * I₁ k - e₀ x * I₂ k) :=
    mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)) (by linear_combination heq)
  rw [show sppsRightJ1 Q x (k + 1) - sppsRightJ1 Q x k = -I₁ k by
      rw [sppsRightJ1_succ]; dsimp [I₁, φ₁, e₀]; ring,
    show sppsRightJ2 Q x (k + 1) - sppsRightJ2 Q x k = -I₂ k by
      rw [sppsRightJ2_succ]; dsimp [I₂, φ₂, η, e₀]; ring]
  linear_combination -hcoeff

/-- **Right Abel recurrence theorem `(494)`**: for `Q ∈ L_{1,1}(ℝ)` with nonvanishing `e(i/2, ·)`,
every Fourier-Laguerre coefficient `a_n(x) = schrRightSPPSCoeff Q x n` satisfies
`a_n(x) = a₀(x) - 2 e^{x/2} (η(x) J_{1,n}(x) - e(i/2, x) J_{2,n}(x))`. -/
theorem schrRightSPPSCoeff_eq_abel_recurrence {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostRight Q (Complex.I / 2) t ≠ 0) (x : ℝ) (n : ℕ) :
    schrRightSPPSCoeff Q x n = schrRightSPPSCoeff Q x 0 -
      2 * Complex.exp ((x : ℂ) / 2) *
        (abelSecondRight (ODE.jostRight Q (Complex.I / 2)) x * sppsRightJ1 Q x n -
          ODE.jostRight Q (Complex.I / 2) x * sppsRightJ2 Q x n) := by
  induction n with
  | zero => simp
  | succ k ih => linear_combination ih + schrRightSPPSCoeff_eq_abel_recurrence_step hQ h0 x k

/-! ### 3. Spatial reflection `(496)` for the left SPPS coefficients -/

private lemma schrLeftSPPSCoeff_eq_schrRightSPPSCoeff_neg (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    schrLeftSPPSCoeff Q x n = schrRightSPPSCoeff (fun s ↦ Q (-s)) (-x) n := by
  simp only [schrLeftSPPSCoeff_apply, schrRightSPPSCoeff_apply]
  congr 1; ext u; rw [ODE.levinKernelLeft_def]; congr 1; ring

private lemma integral_Iio_deriv_comp_neg (Q : ℝ → ℂ) (F : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    (∫ t in Iio x, deriv (fun s ↦ F (-s)) t * schrLeftSPPSCoeff Q t n) =
      -∫ u in Ioi (-x), deriv F u * schrRightSPPSCoeff (fun s ↦ Q (-s)) u n := by
  rw [show (fun t ↦ deriv (fun s ↦ F (-s)) t * schrLeftSPPSCoeff Q t n) =
      fun t ↦ -(deriv F (-t) * schrRightSPPSCoeff (fun s ↦ Q (-s)) (-t) n) from
      funext fun t ↦ by
        rw [deriv_comp_neg F t, schrLeftSPPSCoeff_eq_schrRightSPPSCoeff_neg]; ring,
    setIntegral_congr_set Iio_ae_eq_Iic, MeasureTheory.integral_neg,
    integral_comp_neg_Iic x (fun u ↦ deriv F u * schrRightSPPSCoeff (fun s ↦ Q (-s)) u n)]

private lemma sppsLeft_step_eq_neg_right (Q : ℝ → ℂ) (f g : ℝ → ℂ)
    (hfg : ∀ s, g s = f (-s)) (x : ℝ) (n : ℕ) :
    Complex.exp ((x : ℂ) / 2) * g x * schrLeftSPPSCoeff Q x n -
      ∫ t in Iio x, deriv (fun s ↦ g s * Complex.exp ((s : ℂ) / 2)) t * schrLeftSPPSCoeff Q t n =
      -(-Complex.exp (-((-x : ℝ) : ℂ) / 2) * f (-x) *
        schrRightSPPSCoeff (fun s ↦ Q (-s)) (-x) n - ∫ t in Ioi (-x),
          deriv (fun s ↦ f s * Complex.exp (-(s : ℂ) / 2)) t *
            schrRightSPPSCoeff (fun s ↦ Q (-s)) t n) := by
  let F : ℝ → ℂ := fun s ↦ f s * Complex.exp (-(s : ℂ) / 2)
  have hF : (fun s ↦ g s * Complex.exp ((s : ℂ) / 2)) = fun s ↦ F (-s) := funext fun s ↦ by
    dsimp [F]; rw [hfg s, Complex.ofReal_neg]; ring_nf
  rw [hF, integral_Iio_deriv_comp_neg Q F x n, hfg x, schrLeftSPPSCoeff_eq_schrRightSPPSCoeff_neg,
    Complex.ofReal_neg]
  dsimp [F]; simp; ring

/-- Reflection identity `I_{1,n}(Q, x) = -J_{1,n}(Q(-·), -x)` linking `(511)` and `(501)`. -/
theorem sppsLeftI1_eq_neg_sppsRightJ1_neg (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsLeftI1 Q x n = -sppsRightJ1 (fun s ↦ Q (-s)) (-x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sppsLeftI1_succ, sppsRightJ1_succ, ih]
    have hst := sppsLeft_step_eq_neg_right Q
      (ODE.jostRight (fun s ↦ Q (-s)) (Complex.I / 2)) (ODE.jostLeft Q (Complex.I / 2))
      (ODE.jostLeft_apply Q (Complex.I / 2)) x n
    linear_combination hst

/-- Reflection identity `I_{2,n}(Q, x) = -J_{2,n}(Q(-·), -x)` linking `(517)` and `(506)`. -/
theorem sppsLeftI2_eq_neg_sppsRightJ2_neg (Q : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    sppsLeftI2 Q x n = -sppsRightJ2 (fun s ↦ Q (-s)) (-x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sppsLeftI2_succ, sppsRightJ2_succ, ih]
    have hj : ODE.jostLeft Q (Complex.I / 2) =
        fun s ↦ ODE.jostRight (fun r ↦ Q (-r)) (Complex.I / 2) (-s) :=
      funext (ODE.jostLeft_apply Q (Complex.I / 2))
    have hst := sppsLeft_step_eq_neg_right Q
      (abelSecondRight (ODE.jostRight (fun s ↦ Q (-s)) (Complex.I / 2)))
      (abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)))
      (fun s ↦ by rw [hj, abelSecondLeft_eq_abelSecondRight_neg]) x n
    linear_combination hst

/-- **Left Abel recurrence theorem `(496)`**: for `Q ∈ L_{1,1}(ℝ)` with nonvanishing `g(i/2, ·)`,
every Fourier-Laguerre coefficient `b_n(x) = schrLeftSPPSCoeff Q x n` satisfies
`b_n(x) = b₀(x) + 2 e^{-x/2} (ξ(x) I_{1,n}(x) - g(i/2, x) I_{2,n}(x))`. -/
theorem schrLeftSPPSCoeff_eq_abel_recurrence {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    (h0 : ∀ t : ℝ, ODE.jostLeft Q (Complex.I / 2) t ≠ 0) (x : ℝ) (n : ℕ) :
    schrLeftSPPSCoeff Q x n = schrLeftSPPSCoeff Q x 0 +
      2 * Complex.exp (-(x : ℂ) / 2) *
        (abelSecondLeft (ODE.jostLeft Q (Complex.I / 2)) x * sppsLeftI1 Q x n -
          ODE.jostLeft Q (Complex.I / 2) x * sppsLeftI2 Q x n) := by
  have h0_rev : ∀ t : ℝ, ODE.jostRight (fun s ↦ Q (-s)) (Complex.I / 2) t ≠ 0 := fun t ↦ by
    simpa [ODE.jostLeft_apply] using h0 (-t)
  have hrec := schrRightSPPSCoeff_eq_abel_recurrence hQ.comp_neg h0_rev (-x) n
  have hj : ODE.jostLeft Q (Complex.I / 2) =
      fun s ↦ ODE.jostRight (fun r ↦ Q (-r)) (Complex.I / 2) (-s) :=
    funext (ODE.jostLeft_apply Q (Complex.I / 2))
  rw [schrLeftSPPSCoeff_eq_schrRightSPPSCoeff_neg Q x n,
    schrLeftSPPSCoeff_eq_schrRightSPPSCoeff_neg Q x 0,
    sppsLeftI1_eq_neg_sppsRightJ1_neg, sppsLeftI2_eq_neg_sppsRightJ2_neg,
    hj, abelSecondLeft_eq_abelSecondRight_neg]
  dsimp only; rw [hrec, Complex.ofReal_neg]; ring

/-! ### 4. Unconditional Zakharov-Shabat Abel recurrence theorems -/

/-- **Unconditional right ZS Abel recurrence theorem `(494)`**: for any piecewise-`C¹` real
potential `q` with `q², q' ∈ L_{1,1}(ℝ)`, `u_R(i/2, ·)` never vanishes on `ℝ`, so every right
Zakharov-Shabat SPPS coefficient satisfies the Abel recurrence unconditionally. -/
theorem zsRightSPPSCoeff_eq_abel_recurrence {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (n : ℕ) :
    zsRightSPPSCoeff q x n = zsRightSPPSCoeff q x 0 -
      2 * Complex.exp ((x : ℂ) / 2) *
        (abelSecondRight (zsU_R q (Complex.I / 2)) x * sppsRightJ1 (zsPot1 q) x n -
          zsU_R q (Complex.I / 2) x * sppsRightJ2 (zsPot1 q) x n) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have huR := zsU_R_eq_jostRight hq_pc1 hq_int hQ1 (by simp : 0 ≤ (Complex.I / 2).im)
  have h0 : ∀ t : ℝ, ODE.jostRight (zsPot1 q) (Complex.I / 2) t ≠ 0 := fun t ↦ by
    rw [← huR]; exact zsU_R_half_I_ne_zero hq_pc1.continuous hq_int t
  simpa only [zsRightSPPSCoeff_apply, huR] using
    schrRightSPPSCoeff_eq_abel_recurrence hQ1 h0 x n

/-- **Unconditional left ZS Abel recurrence theorem `(496)`**: for any piecewise-`C¹` real
potential `q` with `q², q' ∈ L_{1,1}(ℝ)`, `u_L(i/2, ·)` never vanishes on `ℝ`, so every left
Zakharov-Shabat SPPS coefficient satisfies the Abel recurrence unconditionally. -/
theorem zsLeftSPPSCoeff_eq_abel_recurrence {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (n : ℕ) :
    zsLeftSPPSCoeff q x n = zsLeftSPPSCoeff q x 0 +
      2 * Complex.exp (-(x : ℂ) / 2) *
        (abelSecondLeft (zsU_L q (Complex.I / 2)) x * sppsLeftI1 (zsPot1 q) x n -
          zsU_L q (Complex.I / 2) x * sppsLeftI2 (zsPot1 q) x n) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have huL := zsU_L_eq_jostLeft hq_pc1 hq_int hQ1 (by simp : 0 ≤ (Complex.I / 2).im)
  have h0 : ∀ t : ℝ, ODE.jostLeft (zsPot1 q) (Complex.I / 2) t ≠ 0 := fun t ↦ by
    rw [← huL]; exact zsU_L_half_I_ne_zero hq_pc1.continuous hq_int t
  simpa only [zsLeftSPPSCoeff_apply, huL] using
    schrLeftSPPSCoeff_eq_abel_recurrence hQ1 h0 x n

end Papers.arxiv_2505_02169
