module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Papers.arxiv_2506_02982.StructuralAndDomination
public import Papers.arxiv_2506_02982.PeriodicWalks
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Unbounded Bridges: Saddle-Point Asymptotics and Periodic Sector Folding

This module formalizes the unbounded bridge enumeration results of Pierre Nicodème,
*Bounded Discrete Bridges* (`arXiv:2506.02982v3`):

1. Exact Fourier/Cauchy integral formula for `V_n = [u^0] P(u)^n` (`eq:unboun0`),
   `DirectedWalk.unboundedBridgeCount_eq_integral`.
2. Periodic sector folding across the `p = W.fundamentalPeriod` saddle points
   (`sec:unboundper`, Section 5.2, `eq:Sell`),
   `DirectedWalk.unboundedBridgeCount_mul_period_eq_integral`.
3. Unified saddle-point asymptotic theorem for all directed walks (periodic or aperiodic),
   `unboundedBridgeCount_periodic_asymptotic`, proved by elementary local expansion around
   the structural constant `τ`, compactness via `lemma_Pchi_repaired`, dominated convergence,
   and the real Gaussian integral (`integral_gaussian`).
4. Leading-order Theorem 1 (`theo:BaFlaaperunb`, Banderier–Flajolet 2002 Theorem 3) for aperiodic
   walks, `theorem_BaFlaaperunb_leading` (full all-orders `theorem_BaFlaaperunb` is in
   `Theorem1Expansion.lean`), together with explicit corollaries for Motzkin and Dyck walks.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2506_02982

public section

/-! ### Section 1: Exact Fourier Integral Formula (`eq:unboun0`) -/

private lemma prod_zpow_complex {ι : Type*} (s : Finset ι) (f : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ i ∈ s, u ^ (f i) = u ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

private lemma evalP_pow_eq_sum_walks (W : DirectedWalk) (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    (W.evalP u) ^ n =
      ∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℂ) * u ^ (partialSum s (Fin.last n)) := by
  rw [W.evalP_def]
  have hpow : (∑ j ∈ W.jumpRange, (W.weight j : ℂ) * u ^ j) ^ n =
      ∏ _i : Fin n, ∑ j : W.jumpRange, (W.weight j.1 : ℂ) * u ^ j.1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact (Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℂ) * u ^ j)).symm
  rw [hpow, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, W.walkWeight_def, Rat.cast_prod, partialSum_last,
    prod_zpow_complex Finset.univ (fun i : Fin n => (s i).1) hu]

private lemma intervalIntegral_exp_I_int_mul (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hk, ↓reduceIte]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c, Complex.ofReal_neg]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
      (intervalIntegrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Exact Fourier/Cauchy integral formula (`eq:unboun0`) for the weighted count `V_n` of
unbounded bridges of length `n`, valid on any circle `|u| = r > 0`. -/
theorem DirectedWalk.unboundedBridgeCount_eq_integral (W : DirectedWalk) (n : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (W.unboundedBridgeCount n : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-Real.pi)..Real.pi, (W.evalP ((r : ℂ) * Complex.exp (Complex.I * t))) ^ n := by
  classical
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexpand : ∀ t : ℝ,
      (W.evalP ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) ^ n =
        ∑ s : Fin n → W.jumpRange,
          ((W.walkWeight s : ℂ) * (r : ℂ) ^ (partialSum s (Fin.last n))) *
            Complex.exp (Complex.I * ((partialSum s (Fin.last n) : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    have hu : (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 :=
      mul_ne_zero hr_ne (Complex.exp_ne_zero _)
    rw [evalP_pow_eq_sum_walks W n hu]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_zpow, ← Complex.exp_int_mul]
    have harg : (partialSum s (Fin.last n) : ℂ) * (Complex.I * (t : ℂ)) =
        Complex.I * (partialSum s (Fin.last n) : ℂ) * (t : ℂ) := by ring
    rw [harg, ← mul_assoc]
  have hint_sum :
      ∫ t in (-Real.pi)..Real.pi, (W.evalP ((r : ℂ) * Complex.exp (Complex.I * t))) ^ n =
        ∑ s : Fin n → W.jumpRange,
          ((W.walkWeight s : ℂ) * (r : ℂ) ^ (partialSum s (Fin.last n))) *
            ∫ t in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * ((partialSum s (Fin.last n) : ℤ) : ℂ) * (t : ℂ)) := by
    simp_rw [hexpand]
    rw [intervalIntegral_finset_sum_aux]
    · refine Finset.sum_congr rfl fun s _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro s _
      exact (continuous_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  rw [hint_sum, Finset.mul_sum, W.unboundedBridgeCount_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [intervalIntegral_exp_I_int_mul]
  by_cases hbr : IsBridge s
  · have hps : partialSum s (Fin.last n) = 0 := isBridge_iff.mp hbr
    simp only [hbr, ↓reduceIte, hps, zpow_zero, mul_one]
    field_simp [hpi_ne]
  · have hps : partialSum s (Fin.last n) ≠ 0 := fun h => hbr (isBridge_iff.mpr h)
    simp [hbr, hps]

/-! ### Section 2: Periodic Sector Folding (`sec:unboundper`, `eq:Sell`) -/

private lemma continuous_evalP_circle (W : DirectedWalk) (r : ℝ) :
    Continuous (fun t : ℝ => W.evalP ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
  have hdef : (fun t : ℝ => W.evalP ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) =
      fun t : ℝ => ∑ j ∈ W.jumpRange,
        ((W.weight j : ℂ) * (r : ℂ) ^ j) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
    ext t
    rw [W.evalP_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_zpow, ← Complex.exp_int_mul]
    have harg : (j : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (j : ℂ) * (t : ℂ) := by ring
    rw [harg, ← mul_assoc]
  rw [hdef]
  exact continuous_finset_sum_aux _ _ fun j _ =>
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))

private lemma periodic_evalP_pow_mul_period (W : DirectedWalk) (m : ℕ) (r : ℝ) :
    Function.Periodic
      (fun t : ℝ =>
        (W.evalP ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) ^ (m * W.fundamentalPeriod))
      (2 * Real.pi / (W.fundamentalPeriod : ℝ)) := by
  intro t
  set p : ℕ := W.fundamentalPeriod
  have hp_pos : 0 < p := W.fundamentalPeriod_pos
  have hp_ne : p ≠ 0 := Nat.ne_of_gt hp_pos
  have hshift :
      (r : ℂ) * Complex.exp (Complex.I * ((t + 2 * Real.pi / (p : ℝ) : ℝ) : ℂ)) =
        periodRoot p 1 * ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by
    rw [periodRoot_def]
    have harg : Complex.I * ((t + 2 * Real.pi / (p : ℝ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / (p : ℂ) +
          Complex.I * (t : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  dsimp only
  rw [hshift, W.evalP_mul_periodRoot W.admitsPeriod_fundamentalPeriod 1, mul_pow]
  have hroot_one : ((periodRoot p 1) ^ (-(W.c : ℤ))) ^ (m * p) = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    have hexp : -(W.c : ℤ) * ((m * p : ℕ) : ℤ) = (p : ℤ) * (-(W.c : ℤ) * (m : ℤ)) := by
      push_cast
      ring
    rw [hexp, zpow_mul, zpow_natCast, periodRoot_pow_p hp_ne 1, one_zpow]
  rw [hroot_one, one_mul]

private lemma intervalIntegral_periodic_nat_mul {g : ℝ → ℂ} {T : ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g T) (a : ℝ) (k : ℕ) :
    ∫ t in a..(a + (k : ℝ) * T), g t = (k : ℂ) * ∫ t in a..(a + T), g t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : a + ((k + 1 : ℕ) : ℝ) * T = (a + (k : ℝ) * T) + T := by
      push_cast
      ring
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable a (a + (k : ℝ) * T))
      (hg_cont.intervalIntegrable (a + (k : ℝ) * T) ((a + (k : ℝ) * T) + T)),
      ih, hg_per.intervalIntegral_add_eq (a + (k : ℝ) * T) a]
    push_cast
    ring

/-- Periodic sector folding (`sec:unboundper`, `eq:Sell`): for any directed walk `W` with
fundamental period `p = W.fundamentalPeriod`, the integral over `[-π, π]` for length `m * p`
folds into `p` identical copies of the fundamental sector `[-π/p, π/p]`. -/
theorem DirectedWalk.unboundedBridgeCount_mul_period_eq_integral (W : DirectedWalk) (m : ℕ)
    {r : ℝ} (hr : 0 < r) :
    (W.unboundedBridgeCount (m * W.fundamentalPeriod) : ℂ) =
      (W.fundamentalPeriod : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-(Real.pi / (W.fundamentalPeriod : ℝ)))..(Real.pi / (W.fundamentalPeriod : ℝ)),
          (W.evalP ((r : ℂ) * Complex.exp (Complex.I * t))) ^ (m * W.fundamentalPeriod)) := by
  set p : ℕ := W.fundamentalPeriod
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt W.fundamentalPeriod_pos)
  set g : ℝ → ℂ := fun t =>
    (W.evalP ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) ^ (m * p)
  have hg_cont : Continuous g := (continuous_evalP_circle W r).pow (m * p)
  have hg_per : Function.Periodic g (2 * Real.pi / (p : ℝ)) :=
    periodic_evalP_pow_mul_period W m r
  have hg_2pi : Function.Periodic g (2 * Real.pi) := by
    have h := hg_per.nat_mul p
    have hT : (p : ℝ) * (2 * Real.pi / (p : ℝ)) = 2 * Real.pi := mul_div_cancel₀ _ hpR
    simpa [hT] using h
  have hshift_2pi :
      ∫ t in (-Real.pi)..Real.pi, g t =
        ∫ t in (-(Real.pi / (p : ℝ)))..(-(Real.pi / (p : ℝ)) + 2 * Real.pi), g t := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hg_2pi.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / (p : ℝ)))
  have hfold :
      ∫ t in (-(Real.pi / (p : ℝ)))..(-(Real.pi / (p : ℝ)) + 2 * Real.pi), g t =
        (p : ℂ) * ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), g t := by
    have hpT : (p : ℝ) * (2 * Real.pi / (p : ℝ)) = 2 * Real.pi := mul_div_cancel₀ _ hpR
    have hadd : -(Real.pi / (p : ℝ)) + 2 * Real.pi / (p : ℝ) = Real.pi / (p : ℝ) := by ring
    have h := intervalIntegral_periodic_nat_mul hg_cont hg_per (-(Real.pi / (p : ℝ))) p
    rwa [hpT, hadd] at h
  rw [W.unboundedBridgeCount_eq_integral (m * p) hr]
  change (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-Real.pi)..Real.pi, g t =
    (p : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), g t)
  rw [hshift_2pi, hfold]
  ring

/-! ### Section 3: Saddle-Point Asymptotics for Periodic and Aperiodic Walks -/

/-- Leading saddle-point constant `λ₀ = τ⁻¹ √(P(τ) / P''(τ))` appearing in Theorem 1
(`theo:BaFlaaperunb`). -/
noncomputable def DirectedWalk.bridgeAsymptoticConst (W : DirectedWalk) : ℝ :=
  (1 / W.structuralConst) *
    Real.sqrt (W.evalPReal W.structuralConst / W.deriv2PReal W.structuralConst)

/-- Definitional expansion of `DirectedWalk.bridgeAsymptoticConst`. -/
lemma DirectedWalk.bridgeAsymptoticConst_def (W : DirectedWalk) :
    W.bridgeAsymptoticConst =
      (1 / W.structuralConst) *
        Real.sqrt (W.evalPReal W.structuralConst / W.deriv2PReal W.structuralConst) := by rfl

/-- Positivity of the saddle-point constant `λ₀ > 0`. -/
theorem DirectedWalk.bridgeAsymptoticConst_pos (W : DirectedWalk) :
    0 < W.bridgeAsymptoticConst := by
  rw [W.bridgeAsymptoticConst_def]
  have hτ : 0 < W.structuralConst := W.structuralConst_pos
  exact mul_pos (one_div_pos.mpr hτ)
    (Real.sqrt_pos.mpr (div_pos (W.evalPReal_pos hτ) (W.deriv2PReal_pos hτ)))

private lemma norm_exp_I_sub_quad_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2)‖ ≤
      |x| ^ 3 := by
  have hg0 : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ ≤ |y| := by
    intro y
    have hderiv : ∀ t ∈ Set.uIcc 0 y,
        HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
          (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      exact h1.cexp
    have hbound : ∀ t ∈ Set.uIcc 0 y,
        ‖Complex.exp (Complex.I * (t : ℂ)) * Complex.I‖ ≤ 1 := by
      intro t _
      rw [norm_mul, Complex.norm_I, mul_one,
        show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    have hmvt := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using hmvt
  have hg1 : ∀ y : ℝ,
      ‖Complex.exp (Complex.I * (y : ℂ)) - 1 - Complex.I * (y : ℂ)‖ ≤ |y| ^ 2 := by
    intro y
    have hderiv : ∀ t ∈ Set.uIcc 0 y,
        HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ))
          (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      have h2 := (h1.cexp.sub_const 1).sub h1
      convert h2 using 1
      ring
    have hbound : ∀ t ∈ Set.uIcc 0 y,
        ‖Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1)‖ ≤ |y| := by
      intro t ht
      rw [norm_mul, Complex.norm_I, one_mul]
      refine le_trans (hg0 t) ?_
      rcases le_total 0 y with hy | hy
      · rw [Set.uIcc_of_le hy] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hy]
        exact ht.2
      · rw [Set.uIcc_of_ge hy] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hy]
        linarith [ht.1]
    have hmvt := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs, pow_two] using hmvt
  have hderiv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt
        (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) -
          (1 + Complex.I * (u : ℂ) - (u : ℂ) ^ 2 / 2))
        (Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    have hsq : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 / 2) (t : ℂ) t := by
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul
        (Complex.ofRealCLM.hasDerivAt (x := t))).div_const (2 : ℂ)
      convert h using 1
      · ext u
        simp [pow_two]
      · simp
    have hcomb := h1.cexp.sub (((hasDerivAt_const t (1 : ℂ)).add h1).sub hsq)
    convert hcomb using 1
    ring_nf
    simp [Complex.I_sq]
  have hbound : ∀ t ∈ Set.uIcc 0 x,
      ‖Complex.I * (Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ))‖ ≤ |x| ^ 2 := by
    intro t ht
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans (hg1 t) ?_
    have habs : |t| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [Set.uIcc_of_le hx] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hx]
        exact ht.2
      · rw [Set.uIcc_of_ge hx] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hx]
        linarith [ht.1]
    exact pow_le_pow_left₀ (abs_nonneg t) habs 2
  have hmvt := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hzero : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) -
      (1 + Complex.I * ((0 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) ^ 2 / 2) = 0 := by simp
  simpa [hzero, Real.norm_eq_abs, pow_succ] using hmvt

private lemma norm_log_one_add_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hslit : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, 1 + w ∈ Complex.slitPlane := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    left
    have hre : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖,
      HasDerivAt (fun u : ℂ => Complex.log (1 + u) - u) ((1 + w)⁻¹ - 1) w := by
    intro w hw
    have h1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := (hasDerivAt_id w).const_add 1
    have h2 : HasDerivAt (fun u : ℂ => Complex.log (1 + u)) ((1 + w)⁻¹) w := by
      have hc := (Complex.hasDerivAt_log (hslit w hw)).comp w h1
      rw [mul_one] at hc
      exact hc
    exact h2.sub (hasDerivAt_id w)
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, ‖(1 + w)⁻¹ - 1‖ ≤ 2 * ‖z‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have h1w_norm : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
      have htri : (1 : ℝ) ≤ ‖1 + w‖ + ‖w‖ := by
        have h := norm_add_le (1 + w) (-w)
        simpa [add_neg_cancel_right] using h
      linarith
    have h1w_ne : (1 : ℂ) + w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1w_norm
      linarith
    have heq : (1 + w)⁻¹ - 1 = -w / (1 + w) := by
      field_simp [h1w_ne]
      ring
    rw [heq, norm_div, norm_neg]
    calc
      ‖w‖ / ‖1 + w‖ ≤ ‖z‖ / (1 / 2) :=
        div_le_div₀ (norm_nonneg z) hw (by norm_num) h1w_norm
      _ = 2 * ‖z‖ := by ring
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) ‖z‖ := by simp [Metric.mem_closedBall]
  have hmvt := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hderiv w hw).hasDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg z)) hz_mem
  have h0 : Complex.log (1 + (0 : ℂ)) - 0 = 0 := by simp
  simpa [h0, pow_two, mul_assoc] using hmvt

private lemma tendsto_one_add_pow_exp_seq {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) {w : ℕ → ℂ} {z : ℂ}
    (hw : Filter.Tendsto (fun m : ℕ => (k m : ℂ) * w m) Filter.atTop (nhds z)) :
    Filter.Tendsto (fun m : ℕ => (1 + w m) ^ (k m)) Filter.atTop (nhds (Complex.exp z)) := by
  have hw_zero : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ => ((k m : ℂ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk) |>.ofReal.congr fun m => by simp
    have hmul := hw.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with m hm
    have hkm : (k m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hkm]
  have hw_norm : Filter.Tendsto (fun m : ℕ => ‖w m‖) Filter.atTop (nhds 0) := by
    simpa [norm_zero] using hw_zero.norm
  have hev_half : ∀ᶠ m in Filter.atTop, ‖w m‖ ≤ 1 / 2 :=
    (hw_norm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h =>
      le_of_lt h
  have hlog : Filter.Tendsto (fun m : ℕ => (k m : ℂ) * Complex.log (1 + w m))
      Filter.atTop (nhds z) := by
    have hdiff : Filter.Tendsto
        (fun m : ℕ => (k m : ℂ) * Complex.log (1 + w m) - (k m : ℂ) * w m)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by
        have h := ((hw.norm.const_mul (2 : ℝ)).mul hw_zero.norm)
        simpa using h)
      filter_upwards [hev_half] with m hm
      rw [← mul_sub, norm_mul]
      calc
        ‖(k m : ℂ)‖ * ‖Complex.log (1 + w m) - w m‖
            ≤ ‖(k m : ℂ)‖ * (2 * ‖w m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_log_one_add_sub_le hm) (norm_nonneg _)
        _ = 2 * ((k m : ℝ) * ‖w m‖) * ‖w m‖ := by
          rw [Complex.norm_natCast, pow_two]; ring
    simpa using hdiff.add hw
  refine (Complex.continuous_exp.tendsto z).comp hlog |>.congr' ?_
  filter_upwards [hev_half] with m hm
  have hne : 1 + w m ≠ 0 := by
    intro h0
    have h1 : ‖w m‖ = 1 := by
      have : w m = -1 := eq_neg_of_add_eq_zero_right h0
      simp [this]
    linarith
  dsimp only [Function.comp_apply]
  rw [Complex.exp_nat_mul, Complex.exp_log hne]

private lemma tendsto_sqrt_mul_pow_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {p : ℕ} (hp : 0 < p) :
    Filter.Tendsto (fun m : ℕ => Real.sqrt ((m * p : ℕ) : ℝ) * θ ^ (m * p))
      Filter.atTop (nhds 0) := by
  have hk : Filter.Tendsto (fun m : ℕ => m * p) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
      le_trans hm (Nat.le_mul_of_pos_right m hp)⟩
  have hlin : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 : ℕ) * θ ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 1 hθ0 hθ1
  refine squeeze_zero (fun m => mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hθ0 _))
    (fun m => ?_) (hlin.comp hk)
  have hsq : Real.sqrt ((m * p : ℕ) : ℝ) ≤ ((m * p : ℕ) : ℝ) ^ (1 : ℕ) := by
    rw [pow_one]
    by_cases h0 : m * p = 0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ ((m * p : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hθ0 _)

/-- Unified saddle-point asymptotic theorem (`theo:BaFlaaperunb` and `sec:unboundper`): for every
directed walk `W` with fundamental period `p = W.fundamentalPeriod` and structural constant
`τ = W.structuralConst`,
`V_{mp} * √(2πmp) / P(τ)^{mp} → p * λ₀` as `m → ∞`. -/
theorem unboundedBridgeCount_periodic_asymptotic (W : DirectedWalk) :
    Filter.Tendsto
      (fun m : ℕ =>
        (W.unboundedBridgeCount (m * W.fundamentalPeriod) : ℝ) *
          Real.sqrt (2 * Real.pi * ((m * W.fundamentalPeriod : ℕ) : ℝ)) /
          (W.evalPReal W.structuralConst) ^ (m * W.fundamentalPeriod))
      Filter.atTop
      (nhds ((W.fundamentalPeriod : ℝ) * W.bridgeAsymptoticConst)) := by
  set τ : ℝ := W.structuralConst
  have hτ : 0 < τ := W.structuralConst_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  set Pτ : ℝ := W.evalPReal τ
  have hPτ : 0 < Pτ := W.evalPReal_pos hτ
  have hPτ_ne : Pτ ≠ 0 := ne_of_gt hPτ
  set P''τ : ℝ := W.deriv2PReal τ
  have hP''τ : 0 < P''τ := W.deriv2PReal_pos hτ
  set p : ℕ := W.fundamentalPeriod
  have hp : 0 < p := W.fundamentalPeriod_pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set a : ℝ := τ ^ 2 * P''τ / (2 * Pτ)
  have ha : 0 < a := div_pos (mul_pos (sq_pos_of_pos hτ) hP''τ) (by linarith)
  let c : ℤ → ℝ := fun j => (W.weight j : ℝ) * τ ^ j / Pτ
  let f : ℝ → ℂ := fun t => W.evalP ((τ : ℂ) * Complex.exp (Complex.I * (t : ℂ))) / (Pτ : ℂ)
  have hc_nonneg : ∀ j : ℤ, 0 ≤ c j := fun j =>
    div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (zpow_nonneg (le_of_lt hτ) j))
      (le_of_lt hPτ)
  have hc_sum : ∑ j ∈ W.jumpRange, c j = 1 := by
    simp only [c, ← Finset.sum_div, ← W.evalPReal_def τ]
    exact div_self hPτ_ne
  have hc_first : ∑ j ∈ W.jumpRange, (j : ℝ) * c j = 0 := by
    have h : ∑ j ∈ W.jumpRange, (j : ℝ) * c j = (τ / Pτ) * W.derivPReal τ := by
      rw [W.derivPReal_def τ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c]
      have hz : τ * τ ^ (j - 1) = τ ^ j := by
        rw [← zpow_one_add₀ hτ_ne]
        congr 1
        omega
      calc
        (j : ℝ) * ((W.weight j : ℝ) * τ ^ j / Pτ)
            = (j : ℝ) * ((W.weight j : ℝ) * (τ * τ ^ (j - 1)) / Pτ) := by rw [hz]
        _ = τ / Pτ * ((W.weight j : ℝ) * (j : ℝ) * τ ^ (j - 1)) := by ring
    rw [h, W.derivPReal_structuralConst, mul_zero]
  have hc_second : ∑ j ∈ W.jumpRange, (j : ℝ) ^ 2 * c j = 2 * a := by
    have h : ∑ j ∈ W.jumpRange, (j : ℝ) ^ 2 * c j =
        (τ ^ 2 / Pτ) * W.deriv2PReal τ + (τ / Pτ) * W.derivPReal τ := by
      rw [W.deriv2PReal_def τ, W.derivPReal_def τ, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c]
      have hz1 : τ * τ ^ (j - 1) = τ ^ j := by
        rw [← zpow_one_add₀ hτ_ne]; congr 1; omega
      have hz2 : τ ^ 2 * τ ^ (j - 2) = τ ^ j := by
        rw [← zpow_natCast τ 2, ← zpow_add₀ hτ_ne]; congr 1; omega
      calc
        (j : ℝ) ^ 2 * ((W.weight j : ℝ) * τ ^ j / Pτ)
            = (j : ℝ) * ((j : ℝ) - 1) * ((W.weight j : ℝ) * (τ ^ 2 * τ ^ (j - 2)) / Pτ) +
                (j : ℝ) * ((W.weight j : ℝ) * (τ * τ ^ (j - 1)) / Pτ) := by
          rw [hz1, hz2]; ring
        _ = τ ^ 2 / Pτ * ((W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * τ ^ (j - 2)) +
              τ / Pτ * ((W.weight j : ℝ) * (j : ℝ) * τ ^ (j - 1)) := by ring
    rw [h, W.derivPReal_structuralConst, mul_zero, add_zero]
    simp only [a, P''τ]
    ring
  have hf_eq : ∀ t : ℝ,
      f t = ∑ j ∈ W.jumpRange, (c j : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
    intro t
    simp only [f, W.evalP_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_zpow, ← Complex.exp_int_mul]
    have harg : (j : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (j : ℂ) * (t : ℂ) := by ring
    simp only [c, harg]
    push_cast
    ring
  have hf_cont : Continuous f := (continuous_evalP_circle W τ).div_const (Pτ : ℂ)
  set M : ℝ := ∑ j ∈ W.jumpRange, c j * |(j : ℝ)| ^ 3
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc_nonneg j) (pow_nonneg (abs_nonneg _) 3)
  have hf_taylor : ∀ t : ℝ, ‖f t - (1 - (a : ℂ) * (t : ℂ) ^ 2)‖ ≤ M * |t| ^ 3 := by
    intro t
    have hsub : f t - (1 - (a : ℂ) * (t : ℂ) ^ 2) =
        ∑ j ∈ W.jumpRange, (c j : ℂ) *
          (Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) -
            (1 + Complex.I * (((j : ℝ) * t : ℝ) : ℂ) -
              (((j : ℝ) * t : ℝ) : ℂ) ^ 2 / 2)) := by
      rw [hf_eq t]
      have hlin : ∑ j ∈ W.jumpRange, (c j : ℂ) *
          (1 + Complex.I * (((j : ℝ) * t : ℝ) : ℂ) - (((j : ℝ) * t : ℝ) : ℂ) ^ 2 / 2) =
          1 - (a : ℂ) * (t : ℂ) ^ 2 := by
        have h1 : (∑ j ∈ W.jumpRange, (c j : ℂ)) = 1 := by exact_mod_cast hc_sum
        have h2 : (∑ j ∈ W.jumpRange, ((j : ℝ) * c j : ℂ)) = 0 := by exact_mod_cast hc_first
        have h3 : (∑ j ∈ W.jumpRange, ((j : ℝ) ^ 2 * c j : ℂ)) = 2 * (a : ℂ) := by
          exact_mod_cast hc_second
        have hexp : ∑ j ∈ W.jumpRange, (c j : ℂ) *
            (1 + Complex.I * (((j : ℝ) * t : ℝ) : ℂ) - (((j : ℝ) * t : ℝ) : ℂ) ^ 2 / 2) =
            (∑ j ∈ W.jumpRange, (c j : ℂ)) +
              Complex.I * (t : ℂ) * (∑ j ∈ W.jumpRange, ((j : ℝ) * c j : ℂ)) -
              (t : ℂ) ^ 2 / 2 * (∑ j ∈ W.jumpRange, ((j : ℝ) ^ 2 * c j : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          ring
        rw [hexp, h1, h2, h3]
        ring
      rw [← hlin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub]
      congr 1
      congr 1
      congr 1
      push_cast
      ring
    rw [hsub]
    calc
      ‖∑ j ∈ W.jumpRange, (c j : ℂ) *
          (Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) -
            (1 + Complex.I * (((j : ℝ) * t : ℝ) : ℂ) -
              (((j : ℝ) * t : ℝ) : ℂ) ^ 2 / 2))‖
          ≤ ∑ j ∈ W.jumpRange, ‖(c j : ℂ) *
            (Complex.exp (Complex.I * (((j : ℝ) * t : ℝ) : ℂ)) -
              (1 + Complex.I * (((j : ℝ) * t : ℝ) : ℂ) -
                (((j : ℝ) * t : ℝ) : ℂ) ^ 2 / 2))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ W.jumpRange, c j * (|(j : ℝ) * t| ^ 3) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_of_nonneg (hc_nonneg j)]
        exact mul_le_mul_of_nonneg_left (norm_exp_I_sub_quad_le ((j : ℝ) * t)) (hc_nonneg j)
      _ = M * |t| ^ 3 := by
        simp only [M, Finset.sum_mul, abs_mul, mul_pow, mul_assoc]
  -- Choose `δ ∈ (0, π / p)` small enough for the Gaussian upper envelope.
  set δ : ℝ := min (Real.pi / (2 * (p : ℝ))) (min (1 / (2 * (a + 1))) (a / (2 * (M + 1))))
  have hδ_pos : 0 < δ := by
    refine lt_min (div_pos Real.pi_pos (by positivity))
      (lt_min (div_pos one_pos (by linarith)) (div_pos ha (by linarith)))
  have hδ_lt : δ < Real.pi / (p : ℝ) := by
    calc
      δ ≤ Real.pi / (2 * (p : ℝ)) := min_le_left _ _
      _ < Real.pi / (p : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hpR]
        nlinarith [Real.pi_pos]
  have hδ_quad : a * δ ^ 2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (a + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : δ ≤ 1 := le_trans h1 (by
      rw [div_le_one (by linarith)]
      linarith)
    have h3 : a * δ ≤ 1 / 2 := by
      have ha_le : a ≤ a + 1 := by linarith
      calc
        a * δ ≤ (a + 1) * (1 / (2 * (a + 1))) :=
          mul_le_mul ha_le h1 (le_of_lt hδ_pos) (by linarith)
        _ = 1 / 2 := by field_simp [show a + 1 ≠ 0 by linarith]
    nlinarith
  have hδ_cubic : M * δ ≤ a / 2 := by
    have h1 : δ ≤ a / (2 * (M + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc
      M * δ ≤ (M + 1) * (a / (2 * (M + 1))) :=
        mul_le_mul (by linarith) h1 (le_of_lt hδ_pos) (by linarith)
      _ = a / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  have hf_inner_bound : ∀ t : ℝ, |t| ≤ δ → ‖f t‖ ≤ Real.exp (-(a / 2) * t ^ 2) := by
    intro t ht
    have h1sub : 0 ≤ 1 - a * t ^ 2 := by
      have hsq : t ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs t, ← sq_abs δ]
        exact pow_le_pow_left₀ (abs_nonneg t) (by rwa [abs_of_pos hδ_pos]) 2
      nlinarith
    have hnorm_main : ‖(1 - (a : ℂ) * (t : ℂ) ^ 2)‖ = 1 - a * t ^ 2 := by
      have hcast : (1 - (a : ℂ) * (t : ℂ) ^ 2) = ((1 - a * t ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_of_nonneg h1sub]
    have hcub : M * |t| ^ 3 ≤ (a / 2) * t ^ 2 := by
      calc
        M * |t| ^ 3 = (M * |t|) * |t| ^ 2 := by ring
        _ ≤ (M * δ) * |t| ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hM_nonneg) (sq_nonneg _)
        _ ≤ (a / 2) * |t| ^ 2 := mul_le_mul_of_nonneg_right hδ_cubic (sq_nonneg _)
        _ = (a / 2) * t ^ 2 := by rw [sq_abs]
    calc
      ‖f t‖ = ‖(1 - (a : ℂ) * (t : ℂ) ^ 2) + (f t - (1 - (a : ℂ) * (t : ℂ) ^ 2))‖ := by
        ring_nf
      _ ≤ ‖1 - (a : ℂ) * (t : ℂ) ^ 2‖ + ‖f t - (1 - (a : ℂ) * (t : ℂ) ^ 2)‖ := norm_add_le _ _
      _ ≤ (1 - a * t ^ 2) + M * |t| ^ 3 := by
        rw [hnorm_main]
        linarith [hf_taylor t]
      _ ≤ (1 - a * t ^ 2) + (a / 2) * t ^ 2 := by linarith
      _ = -(a / 2) * t ^ 2 + 1 := by ring
      _ ≤ Real.exp (-(a / 2) * t ^ 2) := Real.add_one_le_exp _
  -- Step 1: Outer sector bound via compactness and `lemma_Pchi_repaired`.
  set K : Set ℝ := Set.Icc (-(Real.pi / (p : ℝ))) (-δ) ∪ Set.Icc δ (Real.pi / (p : ℝ))
  have hK_compact : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨δ, Or.inr ⟨le_refl δ, le_of_lt hδ_lt⟩⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hK_compact.exists_isMaxOn hK_nonempty hf_cont.norm.continuousOn
  set θ : ℝ := ‖f t₀‖
  have hθ_nonneg : 0 ≤ θ := norm_nonneg _
  have hθ_lt : θ < 1 := by
    set u₀ : ℝ := t₀ * (p : ℝ) / (2 * Real.pi)
    have hu₀_not_int : ∀ k : ℤ, u₀ ≠ (k : ℝ) := by
      have habs_pos : 0 < |t₀| := by
        rcases ht₀_mem with ⟨_, hle⟩ | ⟨hle, _⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have habs_le : |t₀| ≤ Real.pi / (p : ℝ) := by
        rcases ht₀_mem with ⟨hle, hle2⟩ | ⟨hle, hle2⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hle2
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hu₀_pos : 0 < |u₀| := by
        simp only [u₀, abs_div, abs_mul, abs_of_pos hpR, abs_of_pos h2pi_pos]
        exact div_pos (mul_pos habs_pos hpR) h2pi_pos
      have hu₀_le : |u₀| ≤ 1 / 2 := by
        simp only [u₀, abs_div, abs_mul, abs_of_pos hpR, abs_of_pos h2pi_pos]
        rw [div_le_iff₀ h2pi_pos]
        have hmul : |t₀| * (p : ℝ) ≤ Real.pi := (le_div_iff₀ hpR).mp habs_le
        linarith
      intro k hk
      have hk_abs_pos : (0 : ℝ) < |(k : ℝ)| := by rwa [← hk]
      have hk_abs_le : |(k : ℝ)| ≤ 1 / 2 := by rwa [← hk]
      have hk_ne : k ≠ 0 := by
        intro h0
        simp [h0] at hk_abs_pos
      have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
        exact_mod_cast h1
      linarith
    have hlt := lemma_Pchi_repaired W hτ hu₀_not_int
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ) / (p : ℂ) = Complex.I * (t₀ : ℂ) := by
      simp only [u₀]
      push_cast
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
      field_simp [hpi_ne, hp_c]
    rw [harg] at hlt
    simp only [θ, f, norm_div, Complex.norm_of_nonneg (le_of_lt hPτ)]
    exact (div_lt_one hPτ).mpr hlt
  have houter_left : Filter.Tendsto
      (fun m : ℕ => ((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
        ∫ t in (-(Real.pi / (p : ℝ)))..(-δ), (f t) ^ (m * p))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto
        (fun m : ℕ => (Real.pi / (p : ℝ) - δ) * (Real.sqrt ((m * p : ℕ) : ℝ) * θ ^ (m * p)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_sqrt_mul_pow_zero hθ_nonneg hθ_lt hp).const_mul (Real.pi / (p : ℝ) - δ)
    refine squeeze_zero_norm (fun m => ?_) hlim
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle : -(Real.pi / (p : ℝ)) ≤ -δ := by linarith
    have hint_le : ‖∫ t in (-(Real.pi / (p : ℝ)))..(-δ), (f t) ^ (m * p)‖ ≤
        θ ^ (m * p) * |-δ - -(Real.pi / (p : ℝ))| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hle] at ht
      have htK : t ∈ K := Or.inl ⟨le_of_lt ht.1, ht.2⟩
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht₀_max htK) _
    have habs : |-δ - -(Real.pi / (p : ℝ))| = Real.pi / (p : ℝ) - δ := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [habs] at hint_le
    calc
      Real.sqrt ((m * p : ℕ) : ℝ) * ‖∫ t in (-(Real.pi / (p : ℝ)))..(-δ), (f t) ^ (m * p)‖
          ≤ Real.sqrt ((m * p : ℕ) : ℝ) * (θ ^ (m * p) * (Real.pi / (p : ℝ) - δ)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
      _ = (Real.pi / (p : ℝ) - δ) * (Real.sqrt ((m * p : ℕ) : ℝ) * θ ^ (m * p)) := by ring
  have houter_right : Filter.Tendsto
      (fun m : ℕ => ((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
        ∫ t in δ..(Real.pi / (p : ℝ)), (f t) ^ (m * p))
      Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto
        (fun m : ℕ => (Real.pi / (p : ℝ) - δ) * (Real.sqrt ((m * p : ℕ) : ℝ) * θ ^ (m * p)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_sqrt_mul_pow_zero hθ_nonneg hθ_lt hp).const_mul (Real.pi / (p : ℝ) - δ)
    refine squeeze_zero_norm (fun m => ?_) hlim
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hle : δ ≤ Real.pi / (p : ℝ) := le_of_lt hδ_lt
    have hint_le : ‖∫ t in δ..(Real.pi / (p : ℝ)), (f t) ^ (m * p)‖ ≤
        θ ^ (m * p) * |Real.pi / (p : ℝ) - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hle] at ht
      have htK : t ∈ K := Or.inr ⟨le_of_lt ht.1, ht.2⟩
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht₀_max htK) _
    rw [abs_of_nonneg (by linarith)] at hint_le
    calc
      Real.sqrt ((m * p : ℕ) : ℝ) * ‖∫ t in δ..(Real.pi / (p : ℝ)), (f t) ^ (m * p)‖
          ≤ Real.sqrt ((m * p : ℕ) : ℝ) * (θ ^ (m * p) * (Real.pi / (p : ℝ) - δ)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
      _ = (Real.pi / (p : ℝ) - δ) * (Real.sqrt ((m * p : ℕ) : ℝ) * θ ^ (m * p)) := by ring
  -- Step 2: Inner sector convergence via change of variables and dominated convergence.
  let F : ℕ → ℝ → ℂ := fun m s =>
    Set.indicator (Set.Ioc (-(δ * Real.sqrt ((m * p : ℕ) : ℝ)))
      (δ * Real.sqrt ((m * p : ℕ) : ℝ)))
      (fun u => (f (u / Real.sqrt ((m * p : ℕ) : ℝ))) ^ (m * p)) s
  have hinner_eq : ∀ m : ℕ, 1 ≤ m →
      ((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) * ∫ t in (-δ)..δ, (f t) ^ (m * p) =
        ∫ s : ℝ, F m s := by
    intro m hm
    have hN_pos : (0 : ℝ) < ((m * p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hp)
    have hsq_pos : 0 < Real.sqrt ((m * p : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsq_ne : Real.sqrt ((m * p : ℕ) : ℝ) ≠ 0 := ne_of_gt hsq_pos
    set L : ℝ := δ * Real.sqrt ((m * p : ℕ) : ℝ)
    have hL_nonneg : 0 ≤ L := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hsq_pos)
    have hsubst := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => (f t) ^ (m * p)) (a := -L) (b := L) hsq_ne
    have hL_div : L / Real.sqrt ((m * p : ℕ) : ℝ) = δ := mul_div_cancel_right₀ δ hsq_ne
    have hnegL_div : (-L) / Real.sqrt ((m * p : ℕ) : ℝ) = -δ := by
      rw [neg_div, hL_div]
    rw [hnegL_div, hL_div, Complex.real_smul] at hsubst
    rw [← hsubst, intervalIntegral.integral_of_le (by linarith : -L ≤ L),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hF_meas : ∀ m : ℕ, MeasureTheory.AEStronglyMeasurable (F m) MeasureTheory.volume := by
    intro m
    exact ((hf_cont.comp (continuous_id.div_const _)).pow (m * p)).aestronglyMeasurable.indicator
      measurableSet_Ioc
  have hF_bound : ∀ m : ℕ, ∀ᵐ s ∂MeasureTheory.volume,
      ‖F m s‖ ≤ Real.exp (-(a / 2) * s ^ 2) := by
    intro m
    refine Filter.Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Set.Ioc (-(δ * Real.sqrt ((m * p : ℕ) : ℝ)))
        (δ * Real.sqrt ((m * p : ℕ) : ℝ))
    · simp only [F, Set.indicator_of_mem hs]
      have hsq_pos : 0 < Real.sqrt ((m * p : ℕ) : ℝ) := by
        by_contra hle
        have hzero : Real.sqrt ((m * p : ℕ) : ℝ) = 0 :=
          le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
        simp only [hzero, mul_zero, neg_zero, Set.mem_Ioc] at hs
        linarith
      have hN_nonneg : (0 : ℝ) ≤ ((m * p : ℕ) : ℝ) := Nat.cast_nonneg _
      have habs_s : |s| ≤ δ * Real.sqrt ((m * p : ℕ) : ℝ) :=
        abs_le.mpr ⟨le_of_lt hs.1, hs.2⟩
      have habs_div : |s / Real.sqrt ((m * p : ℕ) : ℝ)| ≤ δ := by
        rw [abs_div, abs_of_pos hsq_pos]
        exact (div_le_iff₀ hsq_pos).mpr habs_s
      rw [norm_pow]
      calc
        ‖f (s / Real.sqrt ((m * p : ℕ) : ℝ))‖ ^ (m * p)
            ≤ (Real.exp (-(a / 2) * (s / Real.sqrt ((m * p : ℕ) : ℝ)) ^ 2)) ^ (m * p) :=
          pow_le_pow_left₀ (norm_nonneg _) (hf_inner_bound _ habs_div) (m * p)
        _ = Real.exp (((m * p : ℕ) : ℝ) * (-(a / 2) * (s / Real.sqrt ((m * p : ℕ) : ℝ)) ^ 2)) :=
          (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(a / 2) * s ^ 2) := by
          congr 1
          rw [div_pow, Real.sq_sqrt hN_nonneg]
          have hN_ne : ((m * p : ℕ) : ℝ) ≠ 0 := by
            intro h0
            rw [h0, Real.sqrt_zero] at hsq_pos
            exact lt_irrefl 0 hsq_pos
          field_simp [hN_ne]
    · simp only [F, Set.indicator_of_notMem hs, norm_zero]
      exact le_of_lt (Real.exp_pos _)
  have hF_lim : ∀ᵐ s ∂MeasureTheory.volume,
      Filter.Tendsto (fun m : ℕ => F m s) Filter.atTop
        (nhds ((Real.exp (-a * s ^ 2) : ℝ) : ℂ)) := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hk : Filter.Tendsto (fun m : ℕ => m * p) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
        le_trans hm (Nat.le_mul_of_pos_right m hp)⟩
    have hsqrt_top : Filter.Tendsto (fun m : ℕ => Real.sqrt ((m * p : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk)
    have hL_top : Filter.Tendsto (fun m : ℕ => δ * Real.sqrt ((m * p : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hδ_pos hsqrt_top
    have hw : Filter.Tendsto
        (fun m : ℕ => ((m * p : ℕ) : ℂ) * (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) - 1))
        Filter.atTop (nhds (-(a : ℂ) * (s : ℂ) ^ 2)) := by
      have hrem : Filter.Tendsto
          (fun m : ℕ =>
            ((m * p : ℕ) : ℂ) * (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) - 1) -
              (-(a : ℂ) * (s : ℂ) ^ 2))
          Filter.atTop (nhds 0) := by
        have hzero : Filter.Tendsto
            (fun m : ℕ => (M * |s| ^ 3) * (Real.sqrt ((m * p : ℕ) : ℝ))⁻¹)
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (M * |s| ^ 3)
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with m hm
        have hN_pos : (0 : ℝ) < ((m * p : ℕ) : ℝ) := Nat.cast_pos.mpr hm
        have hsq_pos : 0 < Real.sqrt ((m * p : ℕ) : ℝ) := Real.sqrt_pos.mpr hN_pos
        have hsq_ne : Real.sqrt ((m * p : ℕ) : ℝ) ≠ 0 := ne_of_gt hsq_pos
        have hN_eq : ((m * p : ℕ) : ℂ) * ((s / Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 =
            (s : ℂ) ^ 2 := by
          have hsq_c : (Real.sqrt ((m * p : ℕ) : ℝ) : ℂ) ^ 2 = ((m * p : ℕ) : ℂ) := by
            exact_mod_cast Real.sq_sqrt (le_of_lt hN_pos)
          have hN_c_ne : ((m * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Complex.ofReal_div, div_pow, hsq_c]
          field_simp [hN_c_ne]
        have hdiff_eq :
            ((m * p : ℕ) : ℂ) * (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) - 1) -
              (-(a : ℂ) * (s : ℂ) ^ 2) =
            ((m * p : ℕ) : ℂ) *
              (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) -
                (1 - (a : ℂ) * ((s / Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2)) := by
          calc
            ((m * p : ℕ) : ℂ) * (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) - 1) -
                (-(a : ℂ) * (s : ℂ) ^ 2)
                = ((m * p : ℕ) : ℂ) * f (s / Real.sqrt ((m * p : ℕ) : ℝ)) -
                    ((m * p : ℕ) : ℂ) + (a : ℂ) * (s : ℂ) ^ 2 := by ring
            _ = ((m * p : ℕ) : ℂ) * f (s / Real.sqrt ((m * p : ℕ) : ℝ)) -
                    ((m * p : ℕ) : ℂ) +
                    (a : ℂ) * (((m * p : ℕ) : ℂ) *
                      ((s / Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2) := by rw [hN_eq]
            _ = ((m * p : ℕ) : ℂ) *
                  (f (s / Real.sqrt ((m * p : ℕ) : ℝ)) -
                    (1 - (a : ℂ) *
                      ((s / Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2)) := by ring
        rw [hdiff_eq, norm_mul, Complex.norm_natCast]
        calc
          ((m * p : ℕ) : ℝ) *
              ‖f (s / Real.sqrt ((m * p : ℕ) : ℝ)) -
                (1 - (a : ℂ) * ((s / Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) ^ 2)‖
              ≤ ((m * p : ℕ) : ℝ) * (M * |s / Real.sqrt ((m * p : ℕ) : ℝ)| ^ 3) :=
            mul_le_mul_of_nonneg_left (hf_taylor _) (le_of_lt hN_pos)
          _ = (M * |s| ^ 3) * (Real.sqrt ((m * p : ℕ) : ℝ))⁻¹ := by
            rw [abs_div, abs_of_pos hsq_pos, div_pow,
              show Real.sqrt ((m * p : ℕ) : ℝ) ^ 3 =
                ((m * p : ℕ) : ℝ) * Real.sqrt ((m * p : ℕ) : ℝ) by
                rw [pow_succ, Real.sq_sqrt (le_of_lt hN_pos)]]
            field_simp [ne_of_gt hN_pos, hsq_ne]
      have h := hrem.add_const (-(a : ℂ) * (s : ℂ) ^ 2)
      rw [zero_add] at h
      exact h.congr fun m => by ring
    have hpow := tendsto_one_add_pow_exp_seq hk hw
    have hexp_eq : Complex.exp (-(a : ℂ) * (s : ℂ) ^ 2) = ((Real.exp (-a * s ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp_eq] at hpow
    refine hpow.congr' ?_
    filter_upwards [hL_top.eventually (Filter.eventually_gt_atTop |s|)] with m hm
    have hs_mem : s ∈ Set.Ioc (-(δ * Real.sqrt ((m * p : ℕ) : ℝ)))
        (δ * Real.sqrt ((m * p : ℕ) : ℝ)) := by
      have habs := abs_lt.mp hm
      exact ⟨habs.1, le_of_lt habs.2⟩
    simp only [F, Set.indicator_of_mem hs_mem, add_sub_cancel]
  have hinner_tendsto : Filter.Tendsto
      (fun m : ℕ => ((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
        ∫ t in (-δ)..δ, (f t) ^ (m * p))
      Filter.atTop (nhds ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) := by
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun s : ℝ => Real.exp (-(a / 2) * s ^ 2))
      hF_meas (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)) hF_bound hF_lim
    have hgauss : ∫ s : ℝ, ((Real.exp (-a * s ^ 2) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq ha)).trans (by
        rw [Complex.ofRealCLM_apply, integral_gaussian a])
    rw [hgauss] at hdct
    refine hdct.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (hinner_eq m hm).symm
  -- Step 3: Combine inner and outer sectors and simplify the leading constant.
  have htotal : Filter.Tendsto
      (fun m : ℕ => ((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
        ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p))
      Filter.atTop (nhds ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) := by
    have hsum := (houter_left.add hinner_tendsto).add houter_right
    simp only [zero_add, add_zero] at hsum
    refine hsum.congr fun m => ?_
    have hint1 : IntervalIntegrable (fun t : ℝ => (f t) ^ (m * p))
        MeasureTheory.volume (-(Real.pi / (p : ℝ))) (-δ) :=
      (hf_cont.pow _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ => (f t) ^ (m * p))
        MeasureTheory.volume (-δ) δ :=
      (hf_cont.pow _).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun t : ℝ => (f t) ^ (m * p))
        MeasureTheory.volume δ (Real.pi / (p : ℝ)) :=
      (hf_cont.pow _).intervalIntegrable _ _
    have hint12 : IntervalIntegrable (fun t : ℝ => (f t) ^ (m * p))
        MeasureTheory.volume (-(Real.pi / (p : ℝ))) δ :=
      (hf_cont.pow _).intervalIntegrable _ _
    rw [← mul_add, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals hint12 hint3]
  have hre : Filter.Tendsto
      (fun m : ℕ =>
        ((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) *
          (((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
            ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p)).re)
      Filter.atTop
      (nhds (((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / a))) := by
    have h := (Complex.continuous_re.tendsto _).comp htotal
    simpa only [Function.comp_apply, Complex.ofReal_re, mul_assoc] using
      h.const_mul (((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi))
  have hconst_eq :
      ((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / a) =
        (p : ℝ) * W.bridgeAsymptoticConst := by
    rw [W.bridgeAsymptoticConst_def]
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have hmul_sqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / a) =
        Real.pi * Real.sqrt (2 / a) := by
      rw [← Real.sqrt_mul h2pi_nonneg,
        show 2 * Real.pi * (Real.pi / a) = Real.pi ^ 2 * (2 / a) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt Real.pi_pos)]
    have hhalf_sqrt : (1 / 2 : ℝ) * Real.sqrt (2 / a) =
        (1 / τ) * Real.sqrt (Pτ / P''τ) := by
      have h2a : 2 / a = (2 / τ) ^ 2 * (Pτ / P''τ) := by
        simp only [a]
        field_simp [hτ_ne, hPτ_ne, ne_of_gt hP''τ]
      rw [h2a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 / τ)]
      ring
    calc
      ((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / a)
          = ((p : ℝ) / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / a)) := by
        ring
      _ = ((p : ℝ) / (2 * Real.pi)) * (Real.pi * Real.sqrt (2 / a)) := by rw [hmul_sqrt]
      _ = (p : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (2 / a)) := by
        field_simp [Real.pi_ne_zero]
      _ = (p : ℝ) * ((1 / τ) * Real.sqrt (Pτ / P''τ)) := by rw [hhalf_sqrt]
  rw [hconst_eq] at hre
  refine hre.congr fun m => ?_
  have hfold :
      (W.unboundedBridgeCount (m * p) : ℂ) =
        (p : ℂ) * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)),
            (W.evalP ((τ : ℂ) * Complex.exp (Complex.I * t))) ^ (m * p)) :=
    W.unboundedBridgeCount_mul_period_eq_integral m hτ
  have hdiv :
      ((W.unboundedBridgeCount (m * p) : ℂ) / (Pτ : ℂ) ^ (m * p)) =
        ((p : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p) := by
    have hpow_ne : (Pτ : ℂ) ^ (m * p) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hPτ_ne)
    rw [hfold]
    have hf_pow : ∀ t : ℝ,
        (f t) ^ (m * p) =
          ((Pτ : ℂ) ^ (m * p))⁻¹ *
            (W.evalP ((τ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) ^ (m * p) := by
      intro t
      simp only [f, div_pow]
      ring
    simp_rw [hf_pow]
    rw [intervalIntegral.integral_const_mul]
    field_simp [hpow_ne]
  have hmul_c :
      (((W.unboundedBridgeCount (m * p) : ℝ) *
          Real.sqrt (2 * Real.pi * ((m * p : ℕ) : ℝ)) / Pτ ^ (m * p) : ℝ) : ℂ) =
        (((((p : ℝ) / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) : ℝ)) : ℂ) *
          (((Real.sqrt ((m * p : ℕ) : ℝ) : ℝ) : ℂ) *
            ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p)) := by
    have hsq : Real.sqrt (2 * Real.pi * ((m * p : ℕ) : ℝ)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt ((m * p : ℕ) : ℝ) :=
      Real.sqrt_mul (by positivity) _
    rw [hsq]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ratCast, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    calc
      (W.unboundedBridgeCount (m * p) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt ((m * p : ℕ) : ℝ) : ℂ)) /
          (Pτ : ℂ) ^ (m * p)
          = ((W.unboundedBridgeCount (m * p) : ℂ) / (Pτ : ℂ) ^ (m * p)) *
              (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt ((m * p : ℕ) : ℝ) : ℂ) := by ring
      _ = (((p : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p)) *
            (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt ((m * p : ℕ) : ℝ) : ℂ) := by rw [hdiv]
      _ = ((p : ℂ) / (2 * (Real.pi : ℂ)) * (Real.sqrt (2 * Real.pi) : ℂ)) *
            ((Real.sqrt ((m * p : ℕ) : ℝ) : ℂ) *
              ∫ t in (-(Real.pi / (p : ℝ)))..(Real.pi / (p : ℝ)), (f t) ^ (m * p)) := by ring
  have hre_eq := congrArg Complex.re hmul_c
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre_eq
  exact hre_eq.symm

/-! ### Section 4: Leading-Order Theorem 1 (`theo:BaFlaaperunb`) and Corollaries -/

/-- Leading-order Theorem 1 (`theo:BaFlaaperunb`, Banderier–Flajolet 2002 Theorem 3): for every
aperiodic directed walk `W`, `V_n * √(2πn) / P(τ)^n → λ₀ = τ⁻¹ √(P(τ) / P''(τ))` as `n → ∞`.
The full all-orders expansion `theorem_BaFlaaperunb` is proved in `Theorem1Expansion.lean`. -/
theorem theorem_BaFlaaperunb_leading (W : DirectedWalk) (haper : W.IsAperiodic) :
    Filter.Tendsto
      (fun n : ℕ =>
        (W.unboundedBridgeCount n : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (W.evalPReal W.structuralConst) ^ n)
      Filter.atTop
      (nhds W.bridgeAsymptoticConst) := by
  have hp : W.fundamentalPeriod = 1 := W.isAperiodic_iff.mp haper
  simpa [hp] using unboundedBridgeCount_periodic_asymptotic W

/-- Saddle-point constant for the unweighted Motzkin walk (`P(u) = u + 1 + u⁻¹`): `λ₀ = √(3/2)`. -/
theorem motzkinWalk_bridgeAsymptoticConst :
    motzkinWalk.bridgeAsymptoticConst = Real.sqrt (3 / 2) := by
  rw [motzkinWalk.bridgeAsymptoticConst_def, motzkinWalk_structuralConst, motzkinWalk_evalPReal]
  have hd2 : motzkinWalk.deriv2PReal 1 = 2 := by
    have h := motzkinWalk_deriv2P (1 : ℂ)
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, motzkinWalk.deriv2P_ofReal] at h
    norm_num at h
    exact_mod_cast h
  rw [hd2]
  norm_num

/-- Unbounded Motzkin bridges satisfy `V_n * √(2πn) / 3^n → √(3/2)` as `n → ∞`. -/
theorem motzkinWalk_unboundedBridgeCount_asymptotic :
    Filter.Tendsto
      (fun n : ℕ =>
        (motzkinWalk.unboundedBridgeCount n : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (3 : ℝ) ^ n)
      Filter.atTop
      (nhds (Real.sqrt (3 / 2))) := by
  have h := theorem_BaFlaaperunb_leading motzkinWalk motzkinWalk_standing_hypotheses.2.1
  rw [motzkinWalk_structuralConst, motzkinWalk_evalPReal, motzkinWalk_bridgeAsymptoticConst] at h
  have hval : (1 : ℝ)⁻¹ + 1 + 1 = 3 := by norm_num
  rw [hval] at h
  exact h

/-- Saddle-point constant for the unweighted Dyck walk (`P(u) = u + u⁻¹`): `λ₀ = 1`. -/
theorem dyckWalk_bridgeAsymptoticConst :
    dyckWalk.bridgeAsymptoticConst = 1 := by
  rw [dyckWalk.bridgeAsymptoticConst_def, dyckWalk_structuralConst, dyckWalk_evalPReal]
  have hd2 : dyckWalk.deriv2PReal 1 = 2 := by
    have h := dyckWalk_deriv2P (1 : ℂ)
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, dyckWalk.deriv2P_ofReal] at h
    norm_num at h
    exact_mod_cast h
  rw [hd2]
  norm_num

/-- Unbounded Dyck bridges of even length `2m` satisfy `V_{2m} * √(4πm) / 2^{2m} → 2` as
`m → ∞`. -/
theorem dyckWalk_unboundedBridgeCount_asymptotic :
    Filter.Tendsto
      (fun m : ℕ =>
        (dyckWalk.unboundedBridgeCount (2 * m) : ℝ) * Real.sqrt (4 * Real.pi * (m : ℝ)) /
          (2 : ℝ) ^ (2 * m))
      Filter.atTop
      (nhds (2 : ℝ)) := by
  have h := unboundedBridgeCount_periodic_asymptotic dyckWalk
  have hp : dyckWalk.fundamentalPeriod = 2 := dyckWalk_standing_hypotheses.2.1
  rw [hp, dyckWalk_structuralConst, dyckWalk_evalPReal, dyckWalk_bridgeAsymptoticConst] at h
  have hval : (1 : ℝ)⁻¹ + 1 = 2 := by norm_num
  rw [hval] at h
  have h' : Filter.Tendsto
      (fun m : ℕ =>
        (dyckWalk.unboundedBridgeCount (m * 2) : ℝ) *
          Real.sqrt (2 * Real.pi * ((m * 2 : ℕ) : ℝ)) / (2 : ℝ) ^ (m * 2))
      Filter.atTop (nhds (2 : ℝ)) := by
    simpa using h
  refine h'.congr fun m => ?_
  have hm : m * 2 = 2 * m := mul_comm m 2
  rw [hm]
  congr 2
  push_cast
  ring

end

end Papers.arxiv_2506_02982
