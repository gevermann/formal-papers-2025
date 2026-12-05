module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.RungeKuttaSolver
public import Papers.arxiv_2511_08021.ControlVariateOptimization
public import PaperLib.Probability.BrownianMotion.Parabolic.Conditioning
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Primary and Secondary SDE Discretization Schemes

Formalizes Sections 3.1 (`L256–337`), 3.3 (`L398–514`), 4.1 (`L944–989`), and Appendix A
(`L1568–1844`) of Garnier and Mertz (`arXiv:2511.08021v1`) under standard Lean axioms: primary
Euler–Maruyama and SRA1 schemes, secondary Milstein, derivative-free Milstein, and parabolic RK
schemes, conditioning `(i)`/`(ii)` law invariance, Wiener-space coupling, Appendix A cell bridges,
and compiled-source discrepancy counterexamples and repairs for Section 3.3 Eq. `(12)` and App.
A.2.1.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology BigOperators Matrix

namespace Papers.arxiv_2511_08021
local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "ΩW" => ℕ → C(unitInterval, ℝ)

private lemma sqrt12_eq : √12 = 2 * √3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
private lemma single0_eval (a : ℝ) : (EuclideanSpace.single (0 : Fin 1) a : Euc[1]) 0 = a := by simp
private lemma sum_range_lin (n : ℕ) : ∑ j ∈ range n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
private lemma sqrt_mul_stdInc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {M : ℕ} (hM : 0 < M) (m : ℕ) (ω : Ω) :
    √(1 / (M : ℝ)) * parabolicStdInc W 1 M m ω =
      W (parabolicGridPt 1 M (m + 1)) ω - W (parabolicGridPt 1 M m) ω := by
  have hsq : √((1 : ℝ) / M) ≠ 0 := by positivity
  rw [congrFun (parabolicStdInc_def W 1 M m) ω, NNReal.coe_one, mul_div_cancel₀ _ hsq]
private lemma meas_add {α : Type*} [MeasurableSpace α] {d : ℕ} {u v : α → Euc[d]}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x ↦ u x + v x :=
  continuous_add.measurable.comp (hu.prodMk hv)
private lemma meas_smul {α : Type*} [MeasurableSpace α] {d : ℕ} {c : α → ℝ} {v : α → Euc[d]}
    (hc : Measurable c) (hv : Measurable v) : Measurable fun x ↦ c x • v x :=
  continuous_smul.measurable.comp (hc.prodMk hv)
private lemma meas_finRec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {d M : ℕ}
    (ξ : Euc[d]) {step : β → Euc[d] → Euc[d]} (hstep : Measurable fun p : β × Euc[d] ↦ step p.1 p.2)
    {c : Fin M → α → β} (hc : ∀ i, Measurable (c i)) (k : ℕ) : Measurable fun a : α ↦
      (Nat.rec ξ fun m x ↦ if hm : m < M then step (c ⟨m, hm⟩ a) x else x : ℕ → Euc[d]) k := by
  induction k with | zero => exact measurable_const | succ m ih =>
    by_cases hm : m < M
    · simp only [dite_eq_left_of_eq_true (eq_true hm)]; exact hstep.comp ((hc ⟨m, hm⟩).prodMk ih)
    · simp only [dite_eq_right_of_eq_false (eq_false hm)]; exact ih
private lemma norm_taylor_one_half_le {d : ℕ} {f : Euc[d] → Euc[d]} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (hf'' : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M) (x v : Euc[d]) :
    ‖f (x + v) - f x - fderiv ℝ f x v‖ ≤ (1 / 2 : ℝ) * M * ‖v‖ ^ 2 := by
  let g (t : ℝ) : Euc[d] := f (x + t • v) - t • fderiv ℝ f x v
  have hg_d (t : ℝ) : HasDerivAt g ((fderiv ℝ f (x + t • v) - fderiv ℝ f x) v) t :=
    ((hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x v))
  have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_d t)
    ((((hf.continuous_fderiv (by decide)).comp (by fun_prop)).sub continuous_const).clm_apply
      continuous_const |>.intervalIntegrable 0 1)).symm
  rw [show g 1 = f (x + v) - fderiv ℝ f x v by simp [g], show g 0 = f x by simp [g]] at hftc
  have hdiff := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hbd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖(fderiv ℝ f (x + t • v) - fderiv ℝ f x) v‖ ≤ 0 + M * ‖v‖ ^ 2 * t := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hdiff y)
      (fun y _ ↦ hf'' y) (mem_univ x) (mem_univ (x + t • v))
    rw [show x + t • v - x = t • v by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hmv
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hmv (norm_nonneg v)).trans_eq (by ring))
  have hlin := rkI1_parabDrive 0 (M * ‖v‖ ^ 2); rw [rkI1_def] at hlin
  simp only [parabDrive_apply] at hlin
  rw [(by abel : f (x + v) - f x - fderiv ℝ f x v = f (x + v) - fderiv ℝ f x v - f x), hftc]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hbd)
    ((Continuous.intervalIntegrable (by fun_prop)) 0 1)).trans (by linarith)

section PrimarySchemes
variable {d : ℕ}
/-- Multivariate Euler–Maruyama step `x + h' • b x + (√h' * g) • σ x` on `ℝ^d`. -/
def paperEulerStep (b σ : Euc[d] → Euc[d]) (h' g : ℝ) (x : Euc[d]) : Euc[d] :=
  x + h' • b x + (√h' * g) • σ x
theorem paperEulerStep_def (b σ : Euc[d] → Euc[d]) :
    paperEulerStep b σ = fun h' g x ↦ x + h' • b x + (√h' * g) • σ x := by rfl
@[simp, grind =] theorem paperEulerStep_apply (b σ : Euc[d] → Euc[d]) (h' g : ℝ) (x : Euc[d]) :
    paperEulerStep b σ h' g x = x + h' • b x + (√h' * g) • σ x := by rfl
/-- Multivariate Euler–Maruyama grid on `[0, 1]` with step `h' = 1 / N'` driven by `g`. -/
def paperEulerGrid (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N' : ℕ) (g : Fin N' → ℝ) : ℕ → Euc[d] :=
  Nat.rec ξ fun k x ↦ if hk : k < N' then paperEulerStep b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) x else x
theorem paperEulerGrid_def (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N' : ℕ) (g : Fin N' → ℝ) :
    paperEulerGrid b σ ξ N' g = Nat.rec ξ fun k x ↦
      if hk : k < N' then paperEulerStep b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) x else x := by rfl
@[simp, grind =] theorem paperEulerGrid_zero (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N' : ℕ)
    (g : Fin N' → ℝ) : paperEulerGrid b σ ξ N' g 0 = ξ := by rfl
@[simp, grind =] theorem paperEulerGrid_succ (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N' : ℕ)
    (g : Fin N' → ℝ) (k : ℕ) : paperEulerGrid b σ ξ N' g (k + 1) = if hk : k < N' then
      paperEulerStep b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) (paperEulerGrid b σ ξ N' g k)
    else paperEulerGrid b σ ξ N' g k := by rfl
/-- One-dimensional bridge between `paperEulerGrid` and `eulerMaruyamaGrid` (`k ≤ N'`, `0 < N'`). -/
theorem paperEulerGrid_one_dim_eq_eulerMaruyamaGrid {Ω : Type*} (b₁ σ₁ : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ξ₀ : ℝ) {N' : ℕ} (hN' : 0 < N') {k : ℕ} (hk : k ≤ N') (ω : Ω) :
    paperEulerGrid (fun x : Euc[1] ↦ EuclideanSpace.single 0 (b₁ (x 0)))
      (fun x : Euc[1] ↦ EuclideanSpace.single 0 (σ₁ (x 0))) (EuclideanSpace.single 0 ξ₀) N'
      (fun i' ↦ parabolicStdInc W 1 N' i' ω) k 0 =
      eulerMaruyamaGrid b₁ σ₁ (parabolicGridPt 1 N') W (fun _ ↦ ξ₀) k ω := by
  induction k with | zero => simp | succ m ih =>
    have hm := Nat.lt_of_succ_le hk
    rw [paperEulerGrid_succ, dite_eq_left_of_eq_true (eq_true hm), eulerMaruyamaGrid_succ,
      eulerMaruyamaStep_apply, show (parabolicGridPt 1 N' (m + 1) : ℝ) - parabolicGridPt 1 N' m =
        1 / (N' : ℝ) by simpa using coe_parabolicGridPt_sub 1 hN'.ne' m, paperEulerStep_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, single0_eval, smul_eq_mul, ih hm.le,
      sqrt_mul_stdInc W hN' m ω]; ring
/-- Primary increments `parabolicStdInc W 1 N'` on `Fin N'` are i.i.d. `gaussianReal 0 1`. -/
theorem iIndepFun_parabolicStdInc_unit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {N' : ℕ} (hN' : 0 < N') :
    iIndepFun (fun i' : Fin N' ↦ parabolicStdInc W 1 N' i') P ∧
      ∀ i' : Fin N', HasLaw (parabolicStdInc W 1 N' i') (gaussianReal 0 1) P := by
  have h := hW.iIndepFun_parabolicStdCoeffs (T := 1) zero_lt_one hN'
  exact ⟨(by exact h.1.precomp fun _ _ hab ↦ (Prod.mk.inj hab).1 : iIndepFun (fun i' : Fin N' ↦
    (fun p : Fin N' × Bool ↦ if p.2 then parabolicStdInc W 1 N' p.1
      else parabolicStdTilt W 1 N' p.1) (i', true)) P), fun i' ↦ by simpa using h.2 (i', true)⟩
/-- Supporting stage `θ` for the two-stage stochastic Runge–Kutta scheme SRA1. -/
def sra1Stage (b : Euc[d] → Euc[d]) (σ : Euc[d]) (h' g f : ℝ) (x : Euc[d]) : Euc[d] :=
  h' • b x + (√h' * (g + f / √3)) • σ
theorem sra1Stage_def (b : Euc[d] → Euc[d]) (σ : Euc[d]) :
    sra1Stage b σ = fun h' g f x ↦ h' • b x + (√h' * (g + f / √3)) • σ := by rfl
@[simp, grind =] theorem sra1Stage_apply (b : Euc[d] → Euc[d]) (σ : Euc[d]) (h' g f : ℝ)
    (x : Euc[d]) : sra1Stage b σ h' g f x = h' • b x + (√h' * (g + f / √3)) • σ := by rfl
/-- One-step SRA1 update for additive-noise SDEs on `ℝ^d`. -/
def sra1Step (b : Euc[d] → Euc[d]) (σ : Euc[d]) (h' g f : ℝ) (x : Euc[d]) : Euc[d] := x + h' •
    ((1 / 3 : ℝ) • b x + (2 / 3 : ℝ) • b (x + (3 / 4 : ℝ) • sra1Stage b σ h' g f x)) + (√h' * g) • σ
theorem sra1Step_def (b : Euc[d] → Euc[d]) (σ : Euc[d]) : sra1Step b σ = fun h' g f x ↦ x + h' •
    ((1 / 3 : ℝ) • b x + (2 / 3 : ℝ) • b (x + (3 / 4 : ℝ) • sra1Stage b σ h' g f x)) +
    (√h' * g) • σ := by rfl
@[simp, grind =] theorem sra1Step_apply (b : Euc[d] → Euc[d]) (σ : Euc[d]) (h' g f : ℝ)
    (x : Euc[d]) : sra1Step b σ h' g f x = x + h' • ((1 / 3 : ℝ) • b x +
      (2 / 3 : ℝ) • b (x + (3 / 4 : ℝ) • sra1Stage b σ h' g f x)) + (√h' * g) • σ := by rfl
/-- Multi-step SRA1 grid on `[0, 1]` with step `h' = 1 / N'` driven by `(g, f)`. -/
def sra1Grid (b : Euc[d] → Euc[d]) (σ ξ : Euc[d]) (N' : ℕ) (g f : Fin N' → ℝ) : ℕ → Euc[d] :=
  Nat.rec ξ fun k x ↦
    if hk : k < N' then sra1Step b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) (f ⟨k, hk⟩) x else x
theorem sra1Grid_def (b : Euc[d] → Euc[d]) (σ ξ : Euc[d]) (N' : ℕ) (g f : Fin N' → ℝ) :
    sra1Grid b σ ξ N' g f = Nat.rec ξ fun k x ↦
      if hk : k < N' then sra1Step b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) (f ⟨k, hk⟩) x else x := by rfl
@[simp, grind =] theorem sra1Grid_zero (b : Euc[d] → Euc[d]) (σ ξ : Euc[d]) (N' : ℕ)
    (g f : Fin N' → ℝ) : sra1Grid b σ ξ N' g f 0 = ξ := by rfl
@[simp, grind =] theorem sra1Grid_succ (b : Euc[d] → Euc[d]) (σ ξ : Euc[d]) (N' : ℕ)
    (g f : Fin N' → ℝ) (k : ℕ) : sra1Grid b σ ξ N' g f (k + 1) = if hk : k < N' then
      sra1Step b σ (1 / (N' : ℝ)) (g ⟨k, hk⟩) (f ⟨k, hk⟩) (sra1Grid b σ ξ N' g f k)
    else sra1Grid b σ ξ N' g f k := by rfl
/-- Normalized fine Brownian time-integral variable `f_{i'}^p` for SRA1 on `[i'/N', (i'+1)/N']`. -/
def sra1FineTilt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (N' i' : ℕ) (ω : Ω) : ℝ :=
  (√3 / √(1 / (N' : ℝ))) * ((2 / (1 / (N' : ℝ))) * (∫ u in (i' : ℝ) / N'..((i' + 1 : ℕ) : ℝ) / N',
    (W u.toNNReal ω - W (parabolicGridPt 1 N' i') ω)) -
    (W (parabolicGridPt 1 N' (i' + 1)) ω - W (parabolicGridPt 1 N' i') ω))
theorem sra1FineTilt_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (N' i' : ℕ) : sra1FineTilt W N' i' =
    fun ω ↦ (√3 / √(1 / (N' : ℝ))) * ((2 / (1 / (N' : ℝ))) * (∫ u in (i' : ℝ) / N'..
      ((i' + 1 : ℕ) : ℝ) / N', (W u.toNNReal ω - W (parabolicGridPt 1 N' i') ω)) -
      (W (parabolicGridPt 1 N' (i' + 1)) ω - W (parabolicGridPt 1 N' i') ω)) := by rfl
@[simp, grind =] theorem sra1FineTilt_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (N' i' : ℕ) (ω : Ω) :
    sra1FineTilt W N' i' ω = (√3 / √(1 / (N' : ℝ))) * ((2 / (1 / (N' : ℝ))) *
      (∫ u in (i' : ℝ) / N'..((i' + 1 : ℕ) : ℝ) / N',
        (W u.toNNReal ω - W (parabolicGridPt 1 N' i') ω)) -
      (W (parabolicGridPt 1 N' (i' + 1)) ω - W (parabolicGridPt 1 N' i') ω)) := by rfl
/-- Exact pathwise identity between `sra1FineTilt W N' i'` and `parabolicStdTilt W 1 N' i'`. -/
theorem sra1FineTilt_eq_parabolicStdTilt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {N' : ℕ} (hN' : 0 < N')
    (i' : ℕ) (ω : Ω) : sra1FineTilt W N' i' ω = parabolicStdTilt W 1 N' i' ω := by
  have hh' : (1 : ℝ) / N' ≠ 0 := (by positivity); have hsq : √(1 / (N' : ℝ)) ≠ 0 := by positivity
  rw [sra1FineTilt_apply, congrFun (parabolicStdTilt_def W 1 N' i') ω, parabolicTilt_apply,
    show (parabolicGridPt 1 N' (i' + 1) : ℝ) - parabolicGridPt 1 N' i' = 1 / (N' : ℝ) by
      simpa using coe_parabolicGridPt_sub 1 hN'.ne' i',
    ← show (parabolicGridPt 1 N' i' : ℝ) = (i' : ℝ) / N' by simp [coe_parabolicGridPt],
    ← show (parabolicGridPt 1 N' (i' + 1) : ℝ) = ((i' + 1 : ℕ) : ℝ) / N' by
      simp [coe_parabolicGridPt], sqrt12_eq]; simp only [NNReal.coe_one]
  field_simp [hh', hsq]; ring
/-- Joint independence and `gaussianReal 0 1` law of `(parabolicStdInc, sra1FineTilt)`. -/
theorem iIndepFun_parabolicStdInc_sra1FineTilt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {N' : ℕ} (hN' : 0 < N') :
    iIndepFun (fun p : Fin N' × Bool ↦ if p.2 then parabolicStdInc W 1 N' p.1
      else sra1FineTilt W N' p.1) P ∧ ∀ p : Fin N' × Bool, HasLaw (if p.2 then
        parabolicStdInc W 1 N' p.1 else sra1FineTilt W N' p.1) (gaussianReal 0 1) P := by
  have heq (p : Fin N' × Bool) : (if p.2 then parabolicStdInc W 1 N' p.1 else sra1FineTilt W N' p.1)
      = if p.2 then parabolicStdInc W 1 N' p.1 else parabolicStdTilt W 1 N' p.1 := by
    rcases p with ⟨i', false | true⟩ <;>
      [exact funext (sra1FineTilt_eq_parabolicStdTilt W hN' i'); rfl]
  simpa only [heq] using hW.iIndepFun_parabolicStdCoeffs (T := 1) zero_lt_one hN'
/-- Exact second-order Ralston Taylor agreement of `sra1Step` at `σ = 0` for affine `b`. -/
theorem sra1Step_zero_diffusion_affine (A : Euc[d] →L[ℝ] Euc[d]) (c : Euc[d]) (h' g f : ℝ)
    (x : Euc[d]) : sra1Step (fun y ↦ A y + c) 0 h' g f x =
      x + h' • (A x + c) + (h' ^ 2 / 2) • fderiv ℝ (fun y ↦ A y + c) x (A x + c) := by
  rw [(A.hasFDerivAt.add_const c).fderiv, sra1Step_apply, sra1Stage_apply]
  simp only [smul_zero, add_zero, map_add, map_smul, smul_add, smul_smul]; match_scalars <;> ring
/-- Third-order local Taylor agreement of `sra1Step b 0` for `C²` bounded-Hessian drift `b`. -/
theorem norm_sra1Step_zero_diffusion_sub_taylor_le {b : Euc[d] → Euc[d]} {M : ℝ}
    (hb : ContDiff ℝ 2 b) (hb'' : ∀ y, ‖fderiv ℝ (fderiv ℝ b) y‖ ≤ M) (h' g f : ℝ) (x : Euc[d]) :
    ‖sra1Step b 0 h' g f x - (x + h' • b x + (h' ^ 2 / 2) • fderiv ℝ b x (b x))‖ ≤
      (3 / 16 : ℝ) * M * ‖b x‖ ^ 2 * |h'| ^ 3 := by
  let v : Euc[d] := ((3 / 4 : ℝ) * h') • b x
  rw [show sra1Step b 0 h' g f x - (x + h' • b x + (h' ^ 2 / 2) • fderiv ℝ b x (b x)) =
      ((2 / 3 : ℝ) * h') • (b (x + v) - b x - fderiv ℝ b x v) by
    rw [sra1Step_apply, sra1Stage_apply]; simp only [v, smul_zero, add_zero, map_smul, smul_add,
      smul_sub, smul_smul]; match_scalars <;> ring,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  refine (mul_le_mul_of_nonneg_left (norm_taylor_one_half_le hb hb'' x v)
    (by positivity)).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; ring
end PrimarySchemes

section SecondarySchemes
variable {d : ℕ}
/-- Multivariate Milstein step on `ℝ^d` with drift `b`, diffusion `σ`, and step `h`. -/
def paperMilsteinStep (b σ : Euc[d] → Euc[d]) (h g : ℝ) (x : Euc[d]) : Euc[d] :=
  x + h • b x + ((1 / 2 : ℝ) * h * (g ^ 2 - 1)) • (fderiv ℝ σ x) (σ x) + (√h * g) • σ x
theorem paperMilsteinStep_def (b σ : Euc[d] → Euc[d]) : paperMilsteinStep b σ = fun h g x ↦
    x + h • b x + ((1 / 2 : ℝ) * h * (g ^ 2 - 1)) • (fderiv ℝ σ x) (σ x) + (√h * g) • σ x := by rfl
@[simp, grind =] theorem paperMilsteinStep_apply (b σ : Euc[d] → Euc[d]) (h g : ℝ) (x : Euc[d]) :
    paperMilsteinStep b σ h g x = x + h • b x +
      ((1 / 2 : ℝ) * h * (g ^ 2 - 1)) • (fderiv ℝ σ x) (σ x) + (√h * g) • σ x := by rfl
/-- Multivariate Milstein grid on `[0, 1]` with step `h = 1 / N` driven by `g : Fin N → ℝ`. -/
def paperMilsteinGrid (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ) (g : Fin N → ℝ) : ℕ → Euc[d] :=
  Nat.rec ξ fun k x ↦ if hk : k < N then paperMilsteinStep b σ (1 / (N : ℝ)) (g ⟨k, hk⟩) x else x
theorem paperMilsteinGrid_def (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ) (g : Fin N → ℝ) :
    paperMilsteinGrid b σ ξ N g = Nat.rec ξ fun k x ↦
      if hk : k < N then paperMilsteinStep b σ (1 / (N : ℝ)) (g ⟨k, hk⟩) x else x := by rfl
@[simp, grind =] theorem paperMilsteinGrid_zero (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ)
    (g : Fin N → ℝ) : paperMilsteinGrid b σ ξ N g 0 = ξ := by rfl
@[simp, grind =] theorem paperMilsteinGrid_succ (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ)
    (g : Fin N → ℝ) (k : ℕ) : paperMilsteinGrid b σ ξ N g (k + 1) = if hk : k < N then
      paperMilsteinStep b σ (1 / (N : ℝ)) (g ⟨k, hk⟩) (paperMilsteinGrid b σ ξ N g k)
    else paperMilsteinGrid b σ ξ N g k := by rfl
/-- One-dimensional bridge between `paperMilsteinGrid` and `milsteinGrid b₁ σ₁ (deriv σ₁)`. -/
theorem paperMilsteinGrid_one_dim_eq_milsteinGrid {Ω : Type*} (b₁ : ℝ → ℝ) {σ₁ : ℝ → ℝ}
    (hσ₁ : Differentiable ℝ σ₁) (W : ℝ≥0 → Ω → ℝ) (ξ₀ : ℝ) {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : k ≤ N) (ω : Ω) : paperMilsteinGrid (fun x : Euc[1] ↦ EuclideanSpace.single 0 (b₁ (x 0)))
      (fun x : Euc[1] ↦ EuclideanSpace.single 0 (σ₁ (x 0))) (EuclideanSpace.single 0 ξ₀) N
      (fun i ↦ parabolicStdInc W 1 N i ω) k 0 =
      milsteinGrid b₁ σ₁ (deriv σ₁) (parabolicGridPt 1 N) W (fun _ ↦ ξ₀) k ω := by
  let σVec : Euc[1] → Euc[1] := fun x ↦ EuclideanSpace.single 0 (σ₁ (x 0))
  have hfderiv (x : Euc[1]) : (fderiv ℝ σVec x) (σVec x) 0 = σ₁ (x 0) * deriv σ₁ (x 0) := by
    let proj0 : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hsmul := ((hσ₁ (x 0)).hasDerivAt.comp_hasFDerivAt x proj0.hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [show σVec = fun y ↦ (σ₁ ∘ proj0) y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
      ext y i; fin_cases i; simp [σVec, proj0], hsmul.fderiv]; simp [proj0, mul_comm]
  induction k with | zero => simp | succ m ih =>
    have hm := Nat.lt_of_succ_le hk; have hpos : 0 < (1 : ℝ) / N := div_pos one_pos (by positivity)
    have hito : (1 / 2 : ℝ) * (1 / (N : ℝ)) * ((parabolicStdInc W 1 N m ω) ^ 2 - 1) = (1 / 2 : ℝ) *
        ((W (parabolicGridPt 1 N (m + 1)) ω - W (parabolicGridPt 1 N m) ω) ^ 2 - 1 / (N : ℝ)) := by
      rw [congrFun (parabolicStdInc_def W 1 N m) ω, NNReal.coe_one, div_pow,
        Real.sq_sqrt hpos.le]; field_simp [hpos.ne']
    rw [paperMilsteinGrid_succ, dite_eq_left_of_eq_true (eq_true hm), milsteinGrid_succ,
      milsteinStep_apply, eulerMaruyamaStep_apply, doubleItoIncrement_apply,
      show (parabolicGridPt 1 N (m + 1) : ℝ) - parabolicGridPt 1 N m = 1 / (N : ℝ) by
        simpa using coe_parabolicGridPt_sub 1 hN.ne' m, paperMilsteinStep_apply, PiLp.add_apply,
      PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, hfderiv]
    simp only [single0_eval, smul_eq_mul, ih hm.le, sqrt_mul_stdInc W hN m ω, hito]; ring
/-- Block-summed coarse increments `parabolicCondInc N q gp` are i.i.d. `gaussianReal 0 1`. -/
theorem iIndepFun_parabolicCondInc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N q : ℕ} (hq : 0 < q) {gp : Fin (N * q) → Ω → ℝ}
    (hind : iIndepFun gp P) (hgp : ∀ m, HasLaw (gp m) (gaussianReal 0 1) P) :
    iIndepFun (fun i : Fin N ↦ parabolicCondInc N q gp i) P ∧
      ∀ i : Fin N, HasLaw (parabolicCondInc N q gp i) (gaussianReal 0 1) P := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let L : (Fin (N * q) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    ⟨⟨fun x i ↦ (∑ j : Fin q, x ⟨i.1 * q + j.1, parabolicFineBlock_lt i j⟩) / √q,
      fun _ _ ↦ by ext; simp [sum_add_distrib, add_div]⟩,
      fun _ _ ↦ by ext; simp [← mul_sum, mul_div_assoc]⟩
  have hG : HasGaussianLaw (fun ω (i : Fin N) ↦ parabolicCondInc N q gp i ω) P := by
    convert (hind.hasGaussianLaw fun m ↦ (hgp m).hasGaussianLaw).map L.toContinuousLinearMap
      using 1; ext ω i; simp [L]
  have hm (m) : MemLp (gp m) 2 P := by simpa using (hgp m).memLp (memLp_id_gaussianReal 2)
  have hcov (i₁ i₂ : Fin N) : cov[parabolicCondInc N q gp i₁, parabolicCondInc N q gp i₂; P] =
      if i₁ = i₂ then 1 else 0 := by
    simp only [parabolicCondInc_def]; rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sum_fun_sum (fun _ ↦ hm _) (fun _ ↦ hm _)]
    have hblk (j₁ j₂ : Fin q) : cov[gp ⟨i₁.1 * q + j₁.1, parabolicFineBlock_lt i₁ j₁⟩,
        gp ⟨i₂.1 * q + j₂.1, parabolicFineBlock_lt i₂ j₂⟩; P] =
        if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
      by_cases hij : i₁ = i₂ ∧ j₁ = j₂
      · rcases hij with ⟨rfl, rfl⟩; simp [covariance_self (hgp _).aemeasurable,
          (hgp _).variance_eq, variance_id_gaussianReal]
      · have hne : (⟨i₁.1 * q + j₁.1, parabolicFineBlock_lt i₁ j₁⟩ : Fin (N * q)) ≠
            ⟨i₂.1 * q + j₂.1, parabolicFineBlock_lt i₂ j₂⟩ := fun h ↦ hij <| by
            have hv : i₁.1 * q + j₁.1 = i₂.1 * q + j₂.1 := Fin.ext_iff.mp h
            have hi : i₁.1 = i₂.1 := by
              simpa [mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt j₁.2,
                Nat.div_eq_of_lt j₂.2] using congrArg (· / q) hv
            exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; exact Nat.add_left_cancel hv)⟩
        simp [hij, (hind.indepFun hne).covariance_eq_zero (hm _) (hm _)]
    simp_rw [hblk]; by_cases hi : i₁ = i₂
    · subst hi; simp only [true_and, ↓reduceIte, sum_ite_eq, Finset.mem_univ, sum_const, card_fin,
        nsmul_eq_mul, mul_one]; rw [div_div, Real.mul_self_sqrt hq_pos.le, div_self hq_pos.ne']
    · simp [hi]
  refine ⟨hG.iIndepFun_of_covariance_eq_zero fun i₁ i₂ hne ↦ by simpa [hne] using hcov i₁ i₂,
    fun i ↦ ⟨(hG.eval i).aemeasurable, ?_⟩⟩
  rw [(hG.eval i).map_eq_gaussianReal, ← covariance_self (hG.eval i).aemeasurable,
    show cov[parabolicCondInc N q gp i, parabolicCondInc N q gp i; P] = 1 by simpa using hcov i i,
    Real.toNNReal_one, parabolicCondInc_def, integral_div,
    integral_finsetSum _ fun _ _ ↦ (hm _).integrable one_le_two]; simp [(hgp _).integral_eq]
/-- Law invariance (`IdentDistrib`) between conditioned and unconditioned `paperMilsteinGrid`. -/
theorem identDistrib_paperMilsteinGrid_cond {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {N q : ℕ} (hq : 0 < q) {b σ : Euc[d] → Euc[d]} (hb : Measurable b)
    (hσ' : Measurable fun x ↦ (fderiv ℝ σ x) (σ x)) (hσ : Measurable σ) (ξ : Euc[d])
    {gp : Fin (N * q) → Ω → ℝ} {gs : Fin N → Ω' → ℝ} (hind : iIndepFun gp P)
    (hgp : ∀ m, HasLaw (gp m) (gaussianReal 0 1) P) (hind_s : iIndepFun gs P')
    (hgs : ∀ i, HasLaw (gs i) (gaussianReal 0 1) P') (k : ℕ) :
    IdentDistrib (fun ω ↦ paperMilsteinGrid b σ ξ N (fun i ↦ parabolicCondInc N q gp i ω) k)
      (fun ω' ↦ paperMilsteinGrid b σ ξ N (fun i ↦ gs i ω') k) P P' := by
  have hc := iIndepFun_parabolicCondInc hq hind hgp
  have hstep : Measurable fun p : ℝ × Euc[d] ↦ paperMilsteinStep b σ (1 / (N : ℝ)) p.1 p.2 := by
    simp only [paperMilsteinStep_apply]; exact meas_add (meas_add (meas_add measurable_snd
      (meas_smul measurable_const (hb.comp measurable_snd))) (meas_smul
      (((measurable_fst.pow_const 2).sub measurable_const).const_mul _) (hσ'.comp measurable_snd)))
      (meas_smul (measurable_fst.const_mul _) (hσ.comp measurable_snd))
  simpa only [Function.comp_def, ← paperMilsteinGrid_def] using
    ((hc.1.hasLaw_pi hc.2).identDistrib (hind_s.hasLaw_pi hgs)).comp
      (meas_finRec (c := fun (i : Fin N) (f : Fin N → ℝ) ↦ f i) ξ hstep measurable_pi_apply k)
/-- Pathwise equality of conditioned and unconditioned `paperMilsteinGrid` on any trajectory `W`. -/
theorem paperMilsteinGrid_parabolicCondInc_eq {Ω : Type*} (b σ : Euc[d] → Euc[d]) (ξ : Euc[d])
    (W : ℝ≥0 → Ω → ℝ) {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (k : ℕ) (ω : Ω) : paperMilsteinGrid b σ
      ξ N (fun i ↦ parabolicCondInc N q (fun m ω' ↦ parabolicStdInc W 1 (N * q) m ω') i ω) k =
      paperMilsteinGrid b σ ξ N (fun i ↦ parabolicStdInc W 1 N i ω) k := by
  congr 1; ext i; exact parabolicCondInc_parabolicStdInc W zero_lt_one hN hq i ω
/-- Derivative-free Milstein step replacing `(σ · ∇)σ(x) h (g² - 1)` by a forward difference. -/
def paperMilsteinFDStep (b σ : Euc[d] → Euc[d]) (h g : ℝ) (x : Euc[d]) : Euc[d] :=
  x + h • b x + (1 / 2 : ℝ) • (σ (x + (h * (g ^ 2 - 1)) • σ x) - σ x) + (√h * g) • σ x
theorem paperMilsteinFDStep_def (b σ : Euc[d] → Euc[d]) : paperMilsteinFDStep b σ = fun h g x ↦
    x + h • b x + (1 / 2 : ℝ) • (σ (x + (h * (g ^ 2 - 1)) • σ x) - σ x) + (√h * g) • σ x := by rfl
@[simp, grind =] theorem paperMilsteinFDStep_apply (b σ : Euc[d] → Euc[d]) (h g : ℝ) (x : Euc[d]) :
    paperMilsteinFDStep b σ h g x = x + h • b x +
      (1 / 2 : ℝ) • (σ (x + (h * (g ^ 2 - 1)) • σ x) - σ x) + (√h * g) • σ x := by rfl
/-- Sharp Taylor error bound between `paperMilsteinFDStep` and `paperMilsteinStep` for `C²` `σ`. -/
theorem norm_paperMilsteinFDStep_sub_paperMilsteinStep_le (b : Euc[d] → Euc[d])
    {σ : Euc[d] → Euc[d]} {M_σ'' : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hσ'' : ∀ y, ‖fderiv ℝ (fderiv ℝ σ) y‖ ≤ M_σ'') (h g : ℝ) (x : Euc[d]) :
    ‖paperMilsteinFDStep b σ h g x - paperMilsteinStep b σ h g x‖ ≤
      (1 / 4 : ℝ) * M_σ'' * ‖σ x‖ ^ 2 * h ^ 2 * (g ^ 2 - 1) ^ 2 := by
  let v : Euc[d] := (h * (g ^ 2 - 1)) • σ x
  rw [show paperMilsteinFDStep b σ h g x - paperMilsteinStep b σ h g x =
      (1 / 2 : ℝ) • (σ (x + v) - σ x - fderiv ℝ σ x v) by
    rw [paperMilsteinFDStep_apply, paperMilsteinStep_apply]
    simp only [v, map_smul, smul_sub, smul_smul]; match_scalars <;> ring,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (norm_taylor_one_half_le hσ hσ'' x v) (by norm_num)).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]; ring
/-- Constant term `A = g + √3 * g'` of the affine parabolic ODE driver on a rescaled cell. -/
def parabDriverA (g g' : ℝ) : ℝ := g + √3 * g'
theorem parabDriverA_def : parabDriverA = fun g g' ↦ g + √3 * g' := by rfl
@[simp, grind =] theorem parabDriverA_apply (g g' : ℝ) : parabDriverA g g' = g + √3 * g' := by rfl
/-- Linear slope `B = -√12 * g'` of the affine parabolic ODE driver on a rescaled cell. -/
def parabDriverB (g' : ℝ) : ℝ := -√12 * g'
theorem parabDriverB_def : parabDriverB = fun g' ↦ -√12 * g' := by rfl
@[simp, grind =] theorem parabDriverB_apply (g' : ℝ) : parabDriverB g' = -√12 * g' := by rfl
/-- Unit-cell integral of `parabDrive (parabDriverA g g') (parabDriverB g')` equals `g`. -/
theorem rkI1_parabDrive_parabDriver (g g' : ℝ) :
    rkI1 (parabDrive (parabDriverA g g') (parabDriverB g')) = g := by
  rw [rkI1_parabDrive, parabDriverA_apply, parabDriverB_apply, sqrt12_eq]; ring
/-- Rescaled cell derivative of `parabolicInterp` on `[i * h, (i + 1) * h]` (`h = 1 / N`). -/
theorem hasDerivAt_parabolicInterp_rescaled {N : ℕ} (hN : 0 < N) (i : ℕ) (y₀ g g' v : ℝ) :
    let h : ℝ := 1 / (N : ℝ)
    HasDerivAt (fun w : ℝ ↦ parabolicInterp ((i : ℝ) * h) (((i : ℝ) + 1) * h) y₀
      (y₀ + √h * g) (√h / √12 * g') ((i : ℝ) * h + w * h))
      (√h * parabDrive (parabDriverA g g') (parabDriverB g') v) v := by
  intro h; have hh : h ≠ 0 := (div_pos one_pos (Nat.cast_pos.mpr hN)).ne'; clear_value h
  have hs3 : √3 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun w : ℝ ↦ (i : ℝ) * h + w * h) h v := by
    simpa using ((hasDerivAt_id v).mul_const h).const_add ((i : ℝ) * h)
  refine ((hasDerivAt_parabolicInterp ((i : ℝ) * h) (((i : ℝ) + 1) * h) y₀ (y₀ + √h * g)
    (√h / √12 * g') ((i : ℝ) * h + v * h)).comp v hlin).congr_deriv ?_
  rw [parabDrive_apply, parabDriverA_apply, parabDriverB_apply, sqrt12_eq,
    show ((i : ℝ) + 1) * h - (i : ℝ) * h = h by ring,
    show ((i : ℝ) + 1) * h + (i : ℝ) * h - 2 * ((i : ℝ) * h + v * h) = h * (1 - 2 * v) by ring]
  field_simp [hh, hs3]
  linear_combination -2 * √h * (1 - 2 * v) * g' * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
/-- `deriv` form of `hasDerivAt_parabolicInterp_rescaled` for `i < N`. -/
theorem deriv_parabolicInterp_rescaled {N i : ℕ} (hi : i < N) (y₀ g g' v : ℝ) :
    let h : ℝ := 1 / (N : ℝ)
    deriv (fun w : ℝ ↦ parabolicInterp ((i : ℝ) * h) (((i : ℝ) + 1) * h) y₀
      (y₀ + √h * g) (√h / √12 * g') ((i : ℝ) * h + w * h)) v =
      √h * parabDrive (parabDriverA g g') (parabDriverB g') v :=
  (hasDerivAt_parabolicInterp_rescaled (Nat.zero_lt_of_lt hi) i y₀ g g' v).deriv
/-- Multi-step coarse parabolic Runge–Kutta secondary grid iterating `sec41RepairedApprox`. -/
def parabRKSecondaryGrid (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ) (g g' : Fin N → ℝ) :
    ℕ → Euc[d] := Nat.rec ξ fun k z ↦ if hk : k < N then sec41RepairedApprox b σ z
      (parabDriverA (g ⟨k, hk⟩) (g' ⟨k, hk⟩)) (parabDriverB (g' ⟨k, hk⟩)) (1 / (N : ℝ)) else z
theorem parabRKSecondaryGrid_def (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ) (g g' : Fin N → ℝ) :
    parabRKSecondaryGrid b σ ξ N g g' = Nat.rec ξ fun k z ↦ if hk : k < N then sec41RepairedApprox
      b σ z (parabDriverA (g ⟨k, hk⟩) (g' ⟨k, hk⟩)) (parabDriverB (g' ⟨k, hk⟩)) (1 / (N : ℝ))
      else z := by rfl
@[simp, grind =] theorem parabRKSecondaryGrid_zero (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ)
    (g g' : Fin N → ℝ) : parabRKSecondaryGrid b σ ξ N g g' 0 = ξ := by rfl
@[simp, grind =] theorem parabRKSecondaryGrid_succ (b σ : Euc[d] → Euc[d]) (ξ : Euc[d]) (N : ℕ)
    (g g' : Fin N → ℝ) (k : ℕ) : parabRKSecondaryGrid b σ ξ N g g' (k + 1) = if hk : k < N then
      sec41RepairedApprox b σ (parabRKSecondaryGrid b σ ξ N g g' k)
        (parabDriverA (g ⟨k, hk⟩) (g' ⟨k, hk⟩)) (parabDriverB (g' ⟨k, hk⟩)) (1 / (N : ℝ))
    else parabRKSecondaryGrid b σ ξ N g g' k := by rfl
private lemma measurable_parabRKSecondaryGrid {b σ : Euc[d] → Euc[d]}
    (hb : Continuous (stratonovichDrift b σ)) (hσ : Continuous σ) (ξ : Euc[d]) (N k : ℕ) :
    Measurable fun x : (Fin N × Bool) → ℝ ↦
      parabRKSecondaryGrid b σ ξ N (fun i ↦ x (i, true)) (fun i ↦ x (i, false)) k := by
  let stepRK (qv : ℝ × ℝ) (z : Euc[d]) :=
    sec41RepairedApprox b σ z (parabDriverA qv.1 qv.2) (parabDriverB qv.2) (1 / (N : ℝ))
  have hcont : Continuous fun p : (ℝ × ℝ) × Euc[d] ↦ stepRK p.1 p.2 := by
    simp only [stepRK, sec41RepairedApprox_def, rkParabolaApprox_def, fun A B ↦ rkI2_eq
      (continuous_parabDrive A B), rkI1_parabDrive, rkI3_parabDrive, rkI4_parabDrive,
      parabDriverA_apply, parabDriverB_apply]; fun_prop
  simp_rw [parabRKSecondaryGrid_def]; exact meas_finRec
    (c := fun (i : Fin N) (x : (Fin N × Bool) → ℝ) ↦ (x (i, true), x (i, false))) ξ
    hcont.measurable (fun _ ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _)) k
/-- **Conditioning (i) law invariance** for `parabRKSecondaryGrid` under `parabolicCondTilt`. -/
theorem identDistrib_parabRKSecondaryGrid_cond {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {N q : ℕ} (hq : 0 < q) {b σ : Euc[d] → Euc[d]} (hb : Continuous (stratonovichDrift b σ))
    (hσ : Continuous σ) (ξ : Euc[d]) {gp : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ}
    {g₀ g₀' : Fin N → Ω' → ℝ} (hind : iIndepFun (Sum.elim gp gHat) P)
    (hgp : ∀ m, HasLaw (gp m) (gaussianReal 0 1) P)
    (hgHat : ∀ i, HasLaw (gHat i) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') (k : ℕ) :
    IdentDistrib (fun ω ↦ parabRKSecondaryGrid b σ ξ N
      (fun i ↦ parabolicCondInc N q gp i ω) (fun i ↦ parabolicCondTilt N q gp gHat i ω) k)
      (fun ω' ↦ parabRKSecondaryGrid b σ ξ N (fun i ↦ g₀ i ω') (fun i ↦ g₀' i ω') k) P P' := by
  simpa only [Function.comp_def, ↓reduceIte, Bool.false_eq_true] using
    (identDistrib_parabolicCondCoeffs hq hind hgp hgHat hind₀ hg₀ hg₀').comp
      (measurable_parabRKSecondaryGrid hb hσ ξ N k)
/-- **Conditioning (ii) law invariance** for `parabRKSecondaryGrid` (`parabolicCondTiltFull`). -/
theorem identDistrib_parabRKSecondaryGrid_condFull {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {N q : ℕ} (hq : 0 < q) {b σ : Euc[d] → Euc[d]} (hb : Continuous (stratonovichDrift b σ))
    (hσ : Continuous σ) (ξ : Euc[d]) {gp fp : Fin (N * q) → Ω → ℝ} {g₀ g₀' : Fin N → Ω' → ℝ}
    (hind : iIndepFun (Sum.elim gp fp) P) (hgp : ∀ m, HasLaw (gp m) (gaussianReal 0 1) P)
    (hfp : ∀ m, HasLaw (fp m) (gaussianReal 0 1) P)
    (hind₀ : iIndepFun (fun p : Fin N × Bool ↦ if p.2 then g₀ p.1 else g₀' p.1) P')
    (hg₀ : ∀ i, HasLaw (g₀ i) (gaussianReal 0 1) P')
    (hg₀' : ∀ i, HasLaw (g₀' i) (gaussianReal 0 1) P') (k : ℕ) :
    IdentDistrib (fun ω ↦ parabRKSecondaryGrid b σ ξ N
      (fun i ↦ parabolicCondInc N q gp i ω) (fun i ↦ parabolicCondTiltFull N q gp fp i ω) k)
      (fun ω' ↦ parabRKSecondaryGrid b σ ξ N (fun i ↦ g₀ i ω') (fun i ↦ g₀' i ω') k) P P' := by
  simpa only [Function.comp_def, ↓reduceIte, Bool.false_eq_true] using
    (identDistrib_parabolicCondFullCoeffs hq hind hgp hfp hind₀ hg₀ hg₀').comp
      (measurable_parabRKSecondaryGrid hb hσ ξ N k)
/-- End-to-end Wiener-space coupling on `stdWienerInfinitePi` (`gluedWienerProcess`). -/
theorem gluedWiener_cv_discretization_identDistrib {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    {b σ : Euc[d] → Euc[d]} (hb : Continuous b) (hb_tilde : Continuous (stratonovichDrift b σ))
    (hσ : Continuous σ) (σ₀ ξ : Euc[d]) {F : Euc[d] → ℝ} (hF : Measurable F) {C_F : ℝ}
    (hF_bd : ∀ x, |F x| ≤ C_F) {X : ΩW → Euc[d]}
    (hFX : Integrable (fun ω ↦ F (X ω)) stdWienerInfinitePi) :
    let W := gluedWienerProcess; let M := N * q
    let gp (m : Fin M) := parabolicStdInc W 1 M m; let fp (m : Fin M) := sra1FineTilt W M m
    let gHat (i : Fin N) (ω : ΩW) := (∑ j : Fin q, parabolicStdTilt W 1 M (i.1 * q + j.1) ω) / √q
    let Xp_em (ω : ΩW) := paperEulerGrid b σ ξ M (gp · ω) M
    let Xp_sra1 (ω : ΩW) := sra1Grid b σ₀ ξ M (gp · ω) (fp · ω) M
    let Xhat₁ (ω : ΩW) := parabRKSecondaryGrid b σ ξ N
      (parabolicCondInc N q gp · ω) (parabolicCondTilt N q gp gHat · ω) N
    let Xhat₂ (ω : ΩW) := parabRKSecondaryGrid b σ ξ N
      (parabolicCondInc N q gp · ω) (parabolicCondTiltFull N q gp fp · ω) N
    let Xcheck (ω : ΩW) := parabRKSecondaryGrid b σ ξ N
      (fun i ↦ parabolicStdInc W 1 N i ω) (fun i ↦ parabolicStdTilt W 1 N i ω) N
    IdentDistrib Xhat₁ Xcheck stdWienerInfinitePi stdWienerInfinitePi ∧
      IdentDistrib Xhat₂ Xcheck stdWienerInfinitePi stdWienerInfinitePi ∧
      (Xhat₁ =ᵐ[stdWienerInfinitePi] Xcheck) ∧ (Xhat₂ =ᵐ[stdWienerInfinitePi] Xcheck) ∧
      estimatorBias (fun ω ↦ cvEstimator 1 1 (fun _ ↦ F (Xcheck ω)) (fun _ ↦ F (Xp_em ω))
        (fun _ ↦ F (Xhat₁ ω))) (∫ ω, F (X ω) ∂stdWienerInfinitePi) stdWienerInfinitePi =
        ∫ ω, (F (Xp_em ω) - F (X ω)) ∂stdWienerInfinitePi ∧
      estimatorBias (fun ω ↦ cvEstimator 1 1 (fun _ ↦ F (Xcheck ω)) (fun _ ↦ F (Xp_sra1 ω))
        (fun _ ↦ F (Xhat₂ ω))) (∫ ω, F (X ω) ∂stdWienerInfinitePi) stdWienerInfinitePi =
        ∫ ω, (F (Xp_sra1 ω) - F (X ω)) ∂stdWienerInfinitePi := by
  intro W M gp fp gHat Xp_em Xp_sra1 Xhat₁ Xhat₂ Xcheck
  have hB := isBrownianReal_gluedWienerProcess; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hM := Nat.mul_pos hN hq; have hdec := hB.iIndepFun_parabolicStdInc_hatTilt zero_lt_one hN hq
  have hsra := iIndepFun_parabolicStdInc_sra1FineTilt hB hM
  have h0 := hB.iIndepFun_parabolicStdCoeffs zero_lt_one hN
  have hid₁ := identDistrib_parabRKSecondaryGrid_cond hq hb_tilde hσ ξ hdec.1 hdec.2.1 hdec.2.2
    h0.1 (fun i ↦ h0.2 (i, true)) (fun i ↦ h0.2 (i, false)) N
  have hid₂ := identDistrib_parabRKSecondaryGrid_condFull hq hb_tilde hσ ξ
    ((iIndepFun_sumElim_iff_prod_bool gp fp).mpr hsra.1) (fun m ↦ hsra.2 (m, true))
    (fun m ↦ hsra.2 (m, false)) h0.1 (fun i ↦ h0.2 (i, true)) (fun i ↦ h0.2 (i, false)) N
  have hae₁ : Xhat₁ =ᵐ[stdWienerInfinitePi] Xcheck := hB.cont.mono fun ω hc ↦ by
    dsimp only [Xhat₁, Xcheck]; congr 1 <;> ext i <;>
      [exact parabolicCondInc_parabolicStdInc W zero_lt_one hN hq i ω;
       exact parabolicCondTilt_parabolicStdCoeffs zero_lt_one hN hq i hc]
  have hae₂ : Xhat₂ =ᵐ[stdWienerInfinitePi] Xcheck := hB.cont.mono fun ω hc ↦ by
    dsimp only [Xhat₂, Xcheck]; congr 1 <;> ext i
    · exact parabolicCondInc_parabolicStdInc W zero_lt_one hN hq i ω
    · rw [show fp = fun (m : Fin M) ω' ↦ parabolicStdTilt W 1 M m ω' from
        funext₂ fun m ω' ↦ sra1FineTilt_eq_parabolicStdTilt W hM m ω']
      exact parabolicCondTiltFull_parabolicStdCoeffs zero_lt_one hN hq i hc
  have hgp_m : AEMeasurable (fun ω m ↦ gp m ω) stdWienerInfinitePi :=
    aemeasurable_pi_iff.mpr fun m ↦ (hdec.2.1 m).aemeasurable
  have hfp_m : AEMeasurable (fun ω m ↦ fp m ω) stdWienerInfinitePi :=
    aemeasurable_pi_iff.mpr fun m ↦ by simpa using (hsra.2 (m, false)).aemeasurable
  have hm_em : AEMeasurable Xp_em stdWienerInfinitePi := by
    have hc : Continuous fun p : ℝ × Euc[d] ↦ paperEulerStep b σ (1 / (M : ℝ)) p.1 p.2 := by
      simp only [paperEulerStep_apply]; fun_prop
    simpa only [Xp_em, Function.comp_def, ← paperEulerGrid_def] using (meas_finRec (c :=
      fun (m : Fin M) (f : Fin M → ℝ) ↦ f m) ξ hc.measurable measurable_pi_apply
      M).comp_aemeasurable hgp_m
  have hm_sra1 : AEMeasurable Xp_sra1 stdWienerInfinitePi := by
    have hc : Continuous fun p : (ℝ × ℝ) × Euc[d] ↦ sra1Step b σ₀ (1 / (M : ℝ)) p.1.1 p.1.2 p.2 :=
      by simp only [sra1Step_apply, sra1Stage_apply]; fun_prop
    simpa only [Xp_sra1, Function.comp_def, ← sra1Grid_def] using (meas_finRec
      (step := fun (qv : ℝ × ℝ) (z : Euc[d]) ↦ sra1Step b σ₀ (1 / (M : ℝ)) qv.1 qv.2 z)
      (c := fun (m : Fin M) (p : (Fin M → ℝ) × (Fin M → ℝ)) ↦ (p.1 m, p.2 m)) ξ hc.measurable
      (fun m ↦ ((measurable_pi_apply m).comp measurable_fst).prodMk
        ((measurable_pi_apply m).comp measurable_snd)) M).comp_aemeasurable (hgp_m.prodMk hfp_m)
  have hbias {Xp Xhat : ΩW → Euc[d]} (hm : AEMeasurable Xp stdWienerInfinitePi)
      (hid : IdentDistrib Xhat Xcheck stdWienerInfinitePi stdWienerInfinitePi) :
      estimatorBias (fun ω ↦ cvEstimator 1 1 (fun _ ↦ F (Xcheck ω)) (fun _ ↦ F (Xp ω))
        (fun _ ↦ F (Xhat ω))) (∫ ω, F (X ω) ∂stdWienerInfinitePi) stdWienerInfinitePi =
        ∫ ω, (F (Xp ω) - F (X ω)) ∂stdWienerInfinitePi := by
    have hint {Y : ΩW → Euc[d]} (hY : AEMeasurable Y stdWienerInfinitePi) :=
      Integrable.of_bound (hF.comp_aemeasurable hY).aestronglyMeasurable C_F
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bd (Y ω))
    exact estimatorBias_cvEstimator_eq_of_identDistrib le_rfl le_rfl hF
      (hint hid.aemeasurable_snd) (hint hm) (hint hid.aemeasurable_fst) hFX
      (fun _ _ ↦ IdentDistrib.refl hid.aemeasurable_snd) (fun _ _ ↦ IdentDistrib.refl hm)
      (fun _ _ ↦ IdentDistrib.refl hid.aemeasurable_fst) hid
  exact ⟨hid₁, hid₂, hae₁, hae₂, hbias hm_em hid₁, hbias hm_sra1 hid₂⟩
end SecondarySchemes

section ErrataAndBridges
/-- Literal Section 3.3 Eq. `(12)` path omitting `√(1 / N)` on the prefix sum `∑_{j < i} g j`. -/
def printedPiecewiseParabolic (N : ℕ) (g g' : ℕ → ℝ) (u : ℝ≥0) : ℝ := if N = 0 then 0 else
  let i := parabolicCellIdx 1 N u; let h : ℝ := 1 / (N : ℝ); let u' : ℝ := min (u : ℝ) 1
  (∑ j ∈ range i, g j) + (u' - (i : ℝ) * h) / √h * g i +
    √3 * (u' - (i : ℝ) * h) * (((i + 1 : ℕ) : ℝ) * h - u') / h ^ (3 / 2 : ℝ) * g' i
theorem printedPiecewiseParabolic_def (N : ℕ) (g g' : ℕ → ℝ) : printedPiecewiseParabolic N g g' =
    fun u ↦ if N = 0 then 0 else let i := parabolicCellIdx 1 N u; let h : ℝ := 1 / (N : ℝ)
      let u' : ℝ := min (u : ℝ) 1; (∑ j ∈ range i, g j) + (u' - (i : ℝ) * h) / √h * g i +
        √3 * (u' - (i : ℝ) * h) * (((i + 1 : ℕ) : ℝ) * h - u') / h ^ (3 / 2 : ℝ) * g' i := by rfl
@[simp, grind =] theorem printedPiecewiseParabolic_apply (N : ℕ) (g g' : ℕ → ℝ) (u : ℝ≥0) :
    printedPiecewiseParabolic N g g' u = if N = 0 then 0 else let i := parabolicCellIdx 1 N u
      let h : ℝ := 1 / (N : ℝ); let u' : ℝ := min (u : ℝ) 1
      (∑ j ∈ range i, g j) + (u' - (i : ℝ) * h) / √h * g i +
        √3 * (u' - (i : ℝ) * h) * (((i + 1 : ℕ) : ℝ) * h - u') / h ^ (3 / 2 : ℝ) * g' i := by rfl
private lemma printedPiecewiseParabolic_two_half (g g' : ℕ → ℝ) :
    printedPiecewiseParabolic 2 g g' (1 / 2 : ℝ≥0) = g 0 := by
  have hg1 : parabolicGridPt 1 2 1 = (1 / 2 : ℝ≥0) := by norm_num [parabolicGridPt_def]
  have hidx := parabolicCellIdx_eq_of_mem_Ico zero_lt_one (by decide : 1 < 2) (by simp [hg1])
    (by rw [parabolicGridPt_self 1 (by decide)]; norm_num : (1 / 2 : ℝ≥0) < parabolicGridPt 1 2 2)
  rw [printedPiecewiseParabolic_apply]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hidx,
    sum_range_one]; norm_num
/-- Jump discontinuity of `printedPiecewiseParabolic 2 g g'` at `u = 1 / 2` whenever `g 0 ≠ 0`. -/
theorem not_continuousAt_printedPiecewiseParabolic_half {g g' : ℕ → ℝ} (hg0 : g 0 ≠ 0) :
    ¬ ContinuousAt (printedPiecewiseParabolic 2 g g') (1 / 2 : ℝ≥0) := by
  intro hcont; let f₁ (x : ℝ) := printedPiecewiseParabolic 2 g g' x.toNNReal
  let P (x : ℝ) := x / √(1 / 2) * g 0 + √3 * x * (1 / 2 - x) / (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * g' 0
  have hhalf : (1 / 2 : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by ext; simp
  have hev : P =ᶠ[𝓝[<] (1 / 2 : ℝ)] f₁ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with x hx0 hxh
    have hx0' : 0 ≤ x := le_of_lt hx0; have hxh' : x < 1 / 2 := hxh
    have hidx := parabolicCellIdx_eq_of_mem_Ico zero_lt_one (by decide : 0 < 2)
      (by simp [parabolicGridPt_zero]) (by rwa [show parabolicGridPt 1 2 1 = (1 / 2 : ℝ≥0) by
        norm_num [parabolicGridPt_def], ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx0',
        NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat])
    dsimp only [f₁, P]; rw [printedPiecewiseParabolic_apply]; simp only [OfNat.ofNat_ne_zero,
      ↓reduceIte, hidx, Real.coe_toNNReal x hx0', min_eq_left (by linarith : x ≤ 1)]; norm_num
  have hcP : Continuous P := by fun_prop
  have heq : f₁ (1 / 2) = P (1 / 2) := tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds
    (((hhalf ▸ hcont).comp continuous_real_toNNReal.continuousAt).tendsto))
    ((tendsto_nhdsWithin_of_tendsto_nhds hcP.continuousAt.tendsto).congr' hev)
  dsimp only [f₁, P] at heq; rw [hhalf, printedPiecewiseParabolic_two_half] at heq
  simp only [sub_self, mul_zero, zero_div, zero_mul, add_zero] at heq
  have hne1 : (1 / 2 : ℝ) / √(1 / 2) ≠ 1 := fun h1 ↦ by
    have hs := congrArg (· ^ 2) h1; rw [div_pow, Real.sq_sqrt (by norm_num)] at hs; norm_num at hs
  exact hg0 ((mul_eq_zero.mp (by linarith : ((1 / 2 : ℝ) / √(1 / 2) - 1) * g 0 = 0)).resolve_left
    (sub_ne_zero.mpr hne1))
/-- **Erratum A (Sec. 3.3 Eq. `(12)`)**: variance `1 ≠ 1 / 2` and discontinuity at `u = 1 / 2`. -/
theorem errata_sec33_printedPiecewiseParabolic {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    let Wp : ℝ≥0 → Ω → ℝ := fun u ω ↦ printedPiecewiseParabolic 2
      (fun j ↦ parabolicStdInc B 1 2 j ω) (fun j ↦ parabolicStdTilt B 1 2 j ω) u
    Var[Wp (1 / 2); P] = 1 ∧ Var[B (1 / 2); P] = 1 / 2 ∧ ¬ (Wp (1 / 2) =ᵐ[P] B (1 / 2)) ∧
      (∀ᵐ ω ∂P, ¬ ContinuousAt (fun u ↦ Wp u ω) (1 / 2 : ℝ≥0)) := by
  intro Wp; have hg0 : HasLaw (parabolicStdInc B 1 2 0) (gaussianReal 0 1) P := by
    simpa using (iIndepFun_parabolicStdInc_unit hB (by decide : 0 < 2)).2 0
  have hvar_Wp : Var[Wp (1 / 2); P] = 1 := by
    rw [show Wp (1 / 2) = parabolicStdInc B 1 2 0 from funext fun _ ↦
      printedPiecewiseParabolic_two_half _ _, hg0.variance_eq, variance_id_gaussianReal]; norm_num
  have hvar_B : Var[B (1 / 2); P] = 1 / 2 := by
    rw [(hB.toIsPreBrownianReal.hasLaw_eval (1 / 2 : ℝ≥0)).variance_eq,
      variance_id_gaussianReal]; norm_num
  have hae_ne : ∀ᵐ ω ∂P, parabolicStdInc B 1 2 0 ω ≠ 0 := by
    rw [ae_iff, show {ω | ¬ parabolicStdInc B 1 2 0 ω ≠ 0} = (parabolicStdInc B 1 2 0) ⁻¹' {0} by
      ext; simp, ← Measure.map_apply_of_aemeasurable hg0.aemeasurable (measurableSet_singleton 0),
      hg0.map_eq]; have := nullSingletonClass_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero
    exact measure_singleton 0
  exact ⟨hvar_Wp, hvar_B, fun hae ↦ by linarith [variance_congr hae],
    hae_ne.mono fun _ hne ↦ not_continuousAt_printedPiecewiseParabolic_half hne⟩
/-- Concrete instantiation of `errata_sec33_printedPiecewiseParabolic` on `gluedWienerProcess`. -/
theorem errata_sec33_printedPiecewiseParabolic_gluedWiener :
    let Wp : ℝ≥0 → ΩW → ℝ := fun u ω ↦ printedPiecewiseParabolic 2
      (parabolicStdInc gluedWienerProcess 1 2 · ω) (parabolicStdTilt gluedWienerProcess 1 2 · ω) u
    Var[Wp (1 / 2); stdWienerInfinitePi] = 1 ∧
      Var[gluedWienerProcess (1 / 2); stdWienerInfinitePi] = 1 / 2 ∧
      ¬ (Wp (1 / 2) =ᵐ[stdWienerInfinitePi] gluedWienerProcess (1 / 2)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, ¬ ContinuousAt (fun u ↦ Wp u ω) (1 / 2 : ℝ≥0)) :=
  errata_sec33_printedPiecewiseParabolic isBrownianReal_gluedWienerProcess
/-- **Repair for Section 3.3 Eq. `(12)`**: `piecewiseParabolic B 1 N` is continuous and exact. -/
theorem repaired_piecewiseParabolic_properties {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {N : ℕ} (hN : 0 < N)
    (ω : Ω) : Continuous (fun u : ℝ≥0 ↦ piecewiseParabolic B 1 N u ω) ∧
      ∀ j ≤ N, piecewiseParabolic B 1 N (parabolicGridPt 1 N j) ω = B (parabolicGridPt 1 N j) ω :=
  ⟨continuous_piecewiseParabolic B 1 N ω,
    fun _ hj ↦ piecewiseParabolic_gridPt B zero_lt_one hN hj ω⟩
/-- Appendix A.2.1 printed covariance matrix with entry `h'² * ((j + 1) + 1 / 2 - q)`. -/
def printedCellCov (T : ℝ≥0) (N q : ℕ) : Matrix (Fin 2 ⊕ Fin q) (Fin 2 ⊕ Fin q) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl 1, Sum.inr j | Sum.inr j, Sum.inl 1 =>
        ((T : ℝ) / (N * q)) ^ 2 * (((j : ℝ) + 1) + 1 / 2 - q)
    | a, b => parabolicCellCov T N q a b
theorem printedCellCov_def (T : ℝ≥0) (N q : ℕ) : printedCellCov T N q = Matrix.of fun a b ↦
    match a, b with
    | Sum.inl 1, Sum.inr j | Sum.inr j, Sum.inl 1 =>
        ((T : ℝ) / (N * q)) ^ 2 * (((j : ℝ) + 1) + 1 / 2 - q)
    | a, b => parabolicCellCov T N q a b := by rfl
@[simp, grind =] theorem printedCellCov_apply (T : ℝ≥0) (N q : ℕ) (a b : Fin 2 ⊕ Fin q) :
    printedCellCov T N q a b = match a, b with
      | Sum.inl 1, Sum.inr j | Sum.inr j, Sum.inl 1 =>
          ((T : ℝ) / (N * q)) ^ 2 * (((j : ℝ) + 1) + 1 / 2 - q)
      | a, b => parabolicCellCov T N q a b := by rfl
/-- Sharpness of `q ≥ 2`: at `q = 1`, `printedCellCov` coincides with `parabolicCellCov`. -/
theorem printedCellCov_one_eq_parabolicCellCov (T : ℝ≥0) (N : ℕ) :
    printedCellCov T N 1 = parabolicCellCov T N 1 := by
  ext (a | j) (b | k) <;> [fin_cases a <;> fin_cases b <;> simp;
    (fin_cases k; fin_cases a <;> simp [parabolicCellCov_inl_1_inr]);
    (fin_cases j; fin_cases b <;> simp [parabolicCellCov_inr_inl_1]);
    (fin_cases j; fin_cases k; simp)]
/-- **Erratum B (part 1, A.2.1)**: true `j = 0` covariance is `> 0`, printed entry is `< 0`. -/
theorem covariance_parabolicFineInc_ne_printedCellCov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T)
    {N q : ℕ} (hN : 0 < N) (hq : 2 ≤ q) (i : ℕ) :
    0 < cov[parabolicFineInc B T N q i 0, parabolicCoarseInt B T N i; P] ∧
      printedCellCov T N q (Sum.inl 1) (Sum.inr ⟨0, by omega⟩) < 0 ∧
      cov[parabolicFineInc B T N q i 0, parabolicCoarseInt B T N i; P] ≠
        printedCellCov T N q (Sum.inl 1) (Sum.inr ⟨0, by omega⟩) := by
  have hq0 : 0 < q := (by omega); have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hh'2 : 0 < ((T : ℝ) / (N * q)) ^ 2 := sq_pos_of_pos (div_pos (NNReal.coe_pos.mpr hT)
    (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hq0)))
  have hpos : 0 < cov[parabolicFineInc B T N q i 0, parabolicCoarseInt B T N i; P] :=
    (hB.covariance_parabolicFineInc_parabolicCoarseInt hT hN hq0 i hq0).symm ▸
      mul_pos hh'2 (by push_cast; linarith)
  have hneg : printedCellCov T N q (Sum.inl 1) (Sum.inr ⟨0, by omega⟩) < 0 := by
    rw [printedCellCov_apply]; exact mul_neg_of_pos_of_neg hh'2 (by simp; linarith)
  exact ⟨hpos, hneg, (hneg.trans hpos).ne'⟩
/-- **Erratum B (part 2, A.2.1)**: `printedCellCov` fails `PosSemidef` for `q ≥ 2`. -/
theorem not_posSemidef_printedCellCov {T : ℝ≥0} (hT : 0 < T) {N q : ℕ} (hN : 0 < N) (hq : 2 ≤ q) :
    (∃ v : Fin 2 ⊕ Fin q → ℝ, star v ⬝ᵥ (printedCellCov T N q *ᵥ v) < 0) ∧
      ¬ (printedCellCov T N q).PosSemidef ∧ (parabolicCellCov T N q).PosSemidef := by
  have hq0 : 0 < q := (by omega); have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hN_ne : (N : ℝ) ≠ 0 := (by positivity); have hq_ne : (q : ℝ) ≠ 0 := by positivity
  let h : ℝ := (T : ℝ) / N; let h' : ℝ := (T : ℝ) / (N * q)
  have hh' : 0 < h' := div_pos (NNReal.coe_pos.mpr hT) (by positivity)
  have hh_eq : h = (q : ℝ) * h' := by dsimp [h, h']; field_simp [hN_ne, hq_ne]
  let A : ℝ := h' ^ 2 * (q : ℝ) * ((q : ℝ) - 1); let D : ℝ := h ^ 3 / 3
  have hA_pos : 0 < A := mul_pos (mul_pos (sq_pos_of_pos hh') (Nat.cast_pos.mpr hq0)) (by linarith)
  have hD_pos : 0 < D := by dsimp [D]; rw [hh_eq]; positivity
  let c : ℝ := -A / D; let v : Fin 2 ⊕ Fin q → ℝ := Sum.elim (fun k ↦ if k = 0 then 1 else c) (-1)
  have hsum : ∑ j : Fin q, h' ^ 2 * (((j : ℝ) + 1) + 1 / 2 - q) = h ^ 2 / 2 - A := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j : ℝ) + 1) + 1 / 2 - q)]
    simp_rw [show ∀ j : ℕ, ((j : ℝ) + 1) + 1 / 2 - (q : ℝ) = (j : ℝ) + (3 / 2 - (q : ℝ)) from
      fun _ ↦ by ring, sum_add_distrib, sum_range_lin, sum_const, card_range, nsmul_eq_mul]
    dsimp [A]; rw [hh_eq]; ring
  have hquad : star v ⬝ᵥ (printedCellCov T N q *ᵥ v) = -A ^ 2 / D := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
      Pi.star_apply, star_trivial, v, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.one_apply,
      ↓reduceIte, one_ne_zero, printedCellCov_apply, parabolicCellCov_inl_0_0,
      parabolicCellCov_inl_0_1, parabolicCellCov_inl_1_0, parabolicCellCov_inl_1_1,
      parabolicCellCov_inl_0_inr, parabolicCellCov_inr_inl_0, parabolicCellCov_inr_inr, ite_mul,
      sum_ite_eq, Finset.mem_univ, mul_one, one_mul, mul_neg, neg_one_mul, sum_neg_distrib,
      sum_const, card_fin, nsmul_eq_mul]
    change h + h ^ 2 / 2 * c + -((q : ℝ) * h') + c * (h ^ 2 / 2 + D * c +
      -(∑ j : Fin q, h' ^ 2 * (((j : ℝ) + 1) + 1 / 2 - q))) +
      -(∑ k : Fin q, (h' + h' ^ 2 * (((k : ℝ) + 1) + 1 / 2 - q) * c + -h')) = -A ^ 2 / D
    simp_rw [show ∀ k : Fin q, h' + h' ^ 2 * (((k : ℝ) + 1) + 1 / 2 - q) * c + -h' =
      (h' ^ 2 * (((k : ℝ) + 1) + 1 / 2 - q)) * c from fun _ ↦ by ring, ← sum_mul, hsum]
    dsimp [c]; rw [hh_eq]; field_simp [hD_pos.ne']; ring
  have hlt : star v ⬝ᵥ (printedCellCov T N q *ᵥ v) < 0 :=
    hquad ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hA_pos)) hD_pos
  exact ⟨⟨v, hlt⟩, fun hpsd ↦ hlt.not_ge (hpsd.dotProduct_mulVec_nonneg v),
    posSemidef_parabolicCellCov hT hN hq0⟩
/-- **Appendix A.2.1 pathwise cell integral decomposition** on continuous paths with `W 0 ω = 0`. -/
theorem integral_cell_eq_coarsePrefix_add_fine_add_hatG {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {N q : ℕ}
    (hN : 0 < N) (hq : 0 < q) (i : ℕ) {ω : Ω} (hcont : Continuous fun u ↦ W u ω)
    (hW0 : W 0 ω = 0) :
    let h' : ℝ := 1 / ((N : ℝ) * q)
    let G : ℕ → ℝ := fun r ↦ ∑ j ∈ range q, parabolicStdInc W 1 (N * q) (r * q + j) ω
    let hatG : ℝ := (∑ j ∈ range q, parabolicStdTilt W 1 (N * q) (i * q + j) ω) / √q
    (∫ u in (parabolicGridPt 1 N i : ℝ)..(parabolicGridPt 1 N (i + 1) : ℝ), W u.toNNReal ω) =
      h' ^ (3 / 2 : ℝ) * ((q : ℝ) * ∑ r ∈ range i, G r +
        ∑ j ∈ range q, ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicStdInc W 1 (N * q) (i * q + j) ω
        + (√q / (2 * √3)) * hatG) := by
  intro h' G hatG; have hN_ne : (N : ℝ) ≠ 0 := (by positivity)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hh'_pos : 0 < h' := div_pos one_pos (by positivity); have hs3 : √3 ≠ 0 := by positivity
  have hsq_q : √q ≠ 0 := (by positivity); have hsq_h' : √h' ≠ 0 := by positivity
  let t₀ := parabolicGridPt 1 N i; let t₁ := parabolicGridPt 1 N (i + 1)
  have hint : IntervalIntegrable (fun u : ℝ ↦ W u.toNNReal ω - W t₀ ω) volume (t₀ : ℝ) (t₁ : ℝ) :=
    ((hcont.comp continuous_real_toNNReal).sub continuous_const).intervalIntegrable _ _
  have hsplit : (∫ u in (t₀ : ℝ)..(t₁ : ℝ), W u.toNNReal ω) =
      parabolicCoarseInt W 1 N i ω + ((t₁ : ℝ) - t₀) * W t₀ ω := by
    rw [show (fun u : ℝ ↦ W u.toNNReal ω) = fun u ↦ (W u.toNNReal ω - W t₀ ω) + W t₀ ω from
      funext fun _ ↦ by ring, intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, parabolicCoarseInt_apply]
  have htele : W t₀ ω = √h' * ∑ r ∈ range i, G r := by
    rw [← sub_zero (W t₀ ω), ← hW0, ← parabolicGridPt_zero 1 N,
      ← sum_range_sub (fun r ↦ W (parabolicGridPt 1 N r) ω) i, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [coarseIncrement_eq_sum_fineIncrement W 1 hq.ne' r ω, mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      simpa [h', Nat.cast_mul] using (sqrt_mul_stdInc W (Nat.mul_pos hN hq) (r * q + j) ω).symm
  have hcoarse := parabolicCoarseInt_eq_sum_fine_of_continuous zero_lt_one hN.ne' hq.ne' i hcont
  have hterm (j : ℕ) : parabolicTilt W (parabolicGridPt 1 (N * q) (i * q + j))
        (parabolicGridPt 1 (N * q) (i * q + j + 1)) ω +
      ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicFineInc W 1 N q i j ω =
      √h' * (parabolicStdTilt W 1 (N * q) (i * q + j) ω / (2 * √3) +
        ((q : ℝ) + 1 / 2 - ((j : ℝ) + 1)) * parabolicStdInc W 1 (N * q) (i * q + j) ω) := by
    rw [congrFun (parabolicStdTilt_def W 1 (N * q) (i * q + j)) ω,
      congrFun (parabolicStdInc_def W 1 (N * q) (i * q + j)) ω, parabolicFineInc_apply, sqrt12_eq]
    simp only [NNReal.coe_one, Nat.cast_mul, add_assoc]
    dsimp [h'] at hsq_h' ⊢; field_simp [hsq_h', hs3]
  have hdt : (t₁ : ℝ) - t₀ = (q : ℝ) * h' := by dsimp [h']; rw [show (t₁ : ℝ) - t₀ = 1 / (N : ℝ) by
    simpa using coe_parabolicGridPt_sub 1 hN.ne' i]; field_simp [hN_ne, hq_pos.ne']
  rw [hsplit, hcoarse, hdt, htele]; simp only [NNReal.coe_one]; change h' * _ + _ = _
  simp_rw [hterm, ← Fin.sum_univ_eq_sum_range, ← mul_sum, sum_add_distrib, ← sum_div]
  rw [show (√q / (2 * √3)) * hatG = (∑ j : Fin q, parabolicStdTilt W 1 (N * q) (i * q + j.1) ω) /
    (2 * √3) by dsimp [hatG]; rw [← Fin.sum_univ_eq_sum_range]; field_simp [hsq_q, hs3],
    ← rkMulSqrtEqRpow hh'_pos]; ring
/-- **Appendix A.2.3 conditioned cell pair law (`app:parab3`)** matching increment and tilt. -/
theorem identDistrib_condCellWH_parabolicTilt {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    {g : Fin (N * q) → Ω → ℝ} {gHat : Fin N → Ω → ℝ} (hind : iIndepFun (Sum.elim g gHat) P)
    (hg : ∀ m, HasLaw (g m) (gaussianReal 0 1) P)
    (hgHat : ∀ k, HasLaw (gHat k) (gaussianReal 0 1) P) (i : Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    IdentDistrib (fun ω ↦ (√h * parabolicCondInc N q g i ω,
        (√h / (2 * √3)) * parabolicCondTilt N q g gHat i ω))
      (fun ω' ↦ (B (parabolicGridPt 1 N (i.1 + 1)) ω' - B (parabolicGridPt 1 N i.1) ω',
        parabolicTilt B (parabolicGridPt 1 N i.1) (parabolicGridPt 1 N (i.1 + 1)) ω')) P P' := by
  intro h; have hB_std := hB.iIndepFun_parabolicStdCoeffs (T := 1) zero_lt_one hN
  have hsq : √((1 : ℝ) / N) ≠ 0 := (by positivity); have hs3 : √3 ≠ 0 := by positivity
  have hid := identDistrib_parabolicCondCoeffs hq hind hg hgHat hB_std.1
    (fun k ↦ by simpa using hB_std.2 (k, true)) (fun k ↦ by simpa using hB_std.2 (k, false))
  let ψ (x : (Fin N × Bool) → ℝ) : ℝ × ℝ := (√h * x (i, true), (√h / (2 * √3)) * x (i, false))
  have hrhs : (ψ ∘ fun ω' (p : Fin N × Bool) ↦
        if p.2 then parabolicStdInc B 1 N p.1 ω' else parabolicStdTilt B 1 N p.1 ω') =
      fun ω' ↦ (B (parabolicGridPt 1 N (i.1 + 1)) ω' - B (parabolicGridPt 1 N i.1) ω',
        parabolicTilt B (parabolicGridPt 1 N i.1) (parabolicGridPt 1 N (i.1 + 1)) ω') := by
    ext ω' : 1; refine Prod.ext (sqrt_mul_stdInc B hN i.1 ω') ?_
    simp only [ψ, Function.comp_apply, Bool.false_eq_true, ↓reduceIte]
    rw [congrFun (parabolicStdTilt_def B 1 N i.1) ω', NNReal.coe_one, sqrt12_eq]; dsimp [h]
    field_simp [hsq, hs3]
  exact hrhs ▸ (hid.comp (((measurable_pi_apply (i, true)).const_mul _).prodMk
    ((measurable_pi_apply (i, false)).const_mul _)))
end ErrataAndBridges

end Papers.arxiv_2511_08021
end
