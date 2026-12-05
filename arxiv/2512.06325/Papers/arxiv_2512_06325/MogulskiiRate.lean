module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_06325.CadlagSpace

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Mogulskii–Poisson Rate Functional and Goodness on `CadlagUnitInterval`

This module defines the Poisson relative-entropy (Kullback–Leibler) integrand `poissonDiv`,
Mogulskii's sample-path rate functional `mogulskiiPoissonRate` on `CadlagUnitInterval`, its finite
mesh approximations `gridPoissonRate` and piecewise-linear interpolants `linOfGrid`, its vanishing
at the linear drift `driftCadlag`, the supremum-over-meshes representation
`mogulskiiPoissonRate_eq_iSup_grid`, and goodness (`isGoodRateFunction_mogulskiiPoissonRate`).

## Main declarations

- `Papers.«arxiv-2512.06325».poissonDiv`: Poisson relative-entropy integrand
  `u * log (u / r) - u + r` (`u > 0`) and `r` (`u ≤ 0`), with `poissonDiv_nonneg`,
  `poissonDiv_self`, `affine_le_poissonDiv`, and `poissonDiv_eq_iSup_affine`.
- `Papers.«arxiv-2512.06325».mogulskiiPoissonRate`, `Papers.«arxiv-2512.06325».driftCadlag`,
  `Papers.«arxiv-2512.06325».mogulskiiPoissonRate_drift_eq_zero`: Mogulskii rate functional on
  `CadlagUnitInterval` (`\label{l.3}`, `wr1.tex` lines 960–966) and its zero at `t ↦ r * t`.
- `Papers.«arxiv-2512.06325».gridPt`, `Papers.«arxiv-2512.06325».gridPoissonRate`,
  `Papers.«arxiv-2512.06325».linOfGrid`, `Papers.«arxiv-2512.06325».dist_linOfGrid_le`,
  `Papers.«arxiv-2512.06325».mogulskiiPoissonRate_eq_iSup_grid`: dyadic/uniform mesh discretizations
  and piecewise-linear interpolants.
- `Papers.«arxiv-2512.06325».isGoodRateFunction_mogulskiiPoissonRate`: goodness of
  `mogulskiiPoissonRate r` on `(CadlagUnitInterval, ρ)` for `0 < r`.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Lemma `\label{l.3}` (lines 957–966): `mogulskiiPoissonRate`,
    `mogulskiiPoissonRate_drift_eq_zero`, `isGoodRateFunction_mogulskiiPoissonRate`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Poisson Relative-Entropy Integrand and Legendre Transform -/

/-- The Poisson relative-entropy (Kullback–Leibler divergence) integrand
`u * log (u / r) - u + r` for `u > 0` and `r` for `u ≤ 0`. -/
@[expose] noncomputable def poissonDiv (r : ℝ≥0) (u : ℝ) : ℝ :=
  if 0 < u then u * Real.log (u / (r : ℝ)) - u + (r : ℝ) else (r : ℝ)

lemma poissonDiv_def (r : ℝ≥0) (u : ℝ) :
    poissonDiv r u = if 0 < u then u * Real.log (u / (r : ℝ)) - u + (r : ℝ) else (r : ℝ) := by rfl

lemma poissonDiv_nonneg {r : ℝ≥0} (hr : 0 < r) (u : ℝ) : 0 ≤ poissonDiv r u := by
  have hrR : (0 : ℝ) < r := hr; unfold poissonDiv
  split_ifs with hpos
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hrR hpos)
    rw [Real.log_div hrR.ne' hpos.ne', ← neg_sub (Real.log u) (Real.log r),
      ← Real.log_div hpos.ne' hrR.ne'] at hlog
    have h1 : 1 - (r : ℝ) / u ≤ Real.log (u / (r : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    have hcalc : u * (1 - (r : ℝ) / u) = u - (r : ℝ) := by field_simp [hpos.ne']
    linarith
  · exact r.coe_nonneg

@[simp, grind =]
lemma poissonDiv_self {r : ℝ≥0} (hr : 0 < r) : poissonDiv r (r : ℝ) = 0 := by
  have hrR : (0 : ℝ) < r := hr; simp [poissonDiv, hrR, div_self hrR.ne']

lemma affine_le_poissonDiv {r : ℝ≥0} (hr : 0 < r) (θ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    θ * u - (r : ℝ) * (Real.exp θ - 1) ≤ poissonDiv r u := by
  have hrR : (0 : ℝ) < r := hr; unfold poissonDiv
  split_ifs with hpos
  · set θ₀ := Real.log (u / (r : ℝ))
    have hexp0 : (r : ℝ) * Real.exp θ₀ = u := by
      rw [Real.exp_log (div_pos hpos hrR), mul_div_cancel₀ _ hrR.ne']
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ - θ₀)) hpos.le
    have hexp_eq : u * Real.exp (θ - θ₀) = (r : ℝ) * Real.exp θ := by
      rw [Real.exp_sub, mul_div, ← hexp0]; field_simp [(Real.exp_pos θ₀).ne']
    linarith
  · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu; subst hu0
    have hpos_exp : 0 ≤ (r : ℝ) * Real.exp θ := by positivity
    linarith

lemma poissonDiv_eq_iSup_affine {r : ℝ≥0} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (poissonDiv r u) =
      ⨆ θ : ℝ, ENNReal.ofReal (θ * u - (r : ℝ) * (Real.exp θ - 1)) := by
  have hrR : (0 : ℝ) < r := hr
  refine le_antisymm ?_ (iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal (affine_le_poissonDiv hr θ hu))
  rcases lt_or_eq_of_le hu with hpos | rfl
  · refine le_iSup_of_le (Real.log (u / (r : ℝ))) (ENNReal.ofReal_le_ofReal ?_)
    have hexp : (r : ℝ) * Real.exp (Real.log (u / (r : ℝ))) = u := by
      rw [Real.exp_log (div_pos hpos hrR), mul_div_cancel₀ _ hrR.ne']
    simp only [poissonDiv, hpos, ↓reduceIte]; linarith
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεR : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    let θ := Real.log (min ((ε : ℝ) / 2) ((r : ℝ) / 2) / (r : ℝ))
    have hmin_pos : 0 < min ((ε : ℝ) / 2) ((r : ℝ) / 2) := lt_min (half_pos hεR) (half_pos hrR)
    have hexp : (r : ℝ) * Real.exp θ = min ((ε : ℝ) / 2) ((r : ℝ) / 2) := by
      rw [Real.exp_log (div_pos hmin_pos hrR), mul_div_cancel₀ _ hrR.ne']
    have hle_ε : (r : ℝ) * Real.exp θ ≤ (ε : ℝ) :=
      hexp.le.trans ((min_le_left _ _).trans (by linarith))
    calc ENNReal.ofReal (poissonDiv r 0)
      _ = ENNReal.ofReal (r : ℝ) := by simp [poissonDiv]
      _ ≤ ENNReal.ofReal ((θ * 0 - (r : ℝ) * (Real.exp θ - 1)) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (θ * 0 - (r : ℝ) * (Real.exp θ - 1)) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add_left (le_iSup (fun θ : ℝ ↦
          ENNReal.ofReal (θ * 0 - (r : ℝ) * (Real.exp θ - 1))) θ) _

/-! ### Mogulskii–Poisson Rate Functional and Mesh Discretizations -/

/-- Mogulskii's sample-path rate functional for a homogeneous Poisson process of rate `r`
(`\label{l.3}`, `wr1.tex` lines 960–966). -/
@[expose] noncomputable def mogulskiiPoissonRate (r : ℝ≥0) (f : CadlagUnitInterval) : ℝ≥0∞ :=
  @ite _ (f 0 = 0 ∧ Monotone f.toFun) (Classical.propDecidable _)
    (⨅ (g : ℝ → ℝ)
      (_ : (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ g t) ∧
        IntegrableOn g (Set.Icc (0 : ℝ) 1) volume ∧
        ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s),
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (g t)))
    ⊤

lemma mogulskiiPoissonRate_of_cond (r : ℝ≥0) {f : CadlagUnitInterval}
    (hf : f 0 = 0 ∧ Monotone f.toFun) :
    mogulskiiPoissonRate r f =
      ⨅ (g : ℝ → ℝ)
        (_ : (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), 0 ≤ g t) ∧
          IntegrableOn g (Set.Icc (0 : ℝ) 1) volume ∧
          ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..t.1, g s),
        ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (g t)) := by
  unfold mogulskiiPoissonRate; split_ifs; rfl

lemma mogulskiiPoissonRate_of_not_cond (r : ℝ≥0) {f : CadlagUnitInterval}
    (hf : ¬(f 0 = 0 ∧ Monotone f.toFun)) :
    mogulskiiPoissonRate r f = ⊤ := by
  unfold mogulskiiPoissonRate; split_ifs; rfl

/-- The linear drift trajectory `t ↦ r * t` in `CadlagUnitInterval`. -/
noncomputable def driftCadlag (r : ℝ≥0) : CadlagUnitInterval :=
  CadlagUnitInterval.ofContinuous
    ⟨fun t : unitInterval ↦ (r : ℝ) * t.1, continuous_const.mul continuous_subtype_val⟩

@[simp, grind =]
lemma driftCadlag_apply (r : ℝ≥0) (t : unitInterval) :
    driftCadlag r t = (r : ℝ) * t.1 := by rfl

/-- The Mogulskii–Poisson rate functional vanishes at the linear drift `t ↦ r * t`. -/
theorem mogulskiiPoissonRate_drift_eq_zero {r : ℝ≥0} (hr : 0 < r) :
    mogulskiiPoissonRate r (driftCadlag r) = 0 := by
  classical
  have hcond : driftCadlag r 0 = 0 ∧ Monotone (driftCadlag r).toFun :=
    ⟨by simp, fun _ _ h ↦ mul_le_mul_of_nonneg_left h r.coe_nonneg⟩
  rw [mogulskiiPoissonRate_of_cond r hcond, ← nonpos_iff_eq_zero]
  refine iInf₂_le_of_le (fun _ ↦ (r : ℝ)) ⟨Eventually.of_forall fun _ ↦ r.coe_nonneg,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun t ↦ by simp [driftCadlag_apply, mul_comm]⟩ ?_
  simp [poissonDiv_self hr]

private lemma jensen_poissonDiv_interval {r : ℝ≥0} (hr : 0 < r) {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Ioc a b) volume) :
    ENNReal.ofReal ((b - a) * poissonDiv r ((b - a)⁻¹ * ∫ t in a..b, g t)) ≤
      ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (poissonDiv r (g t)) := by
  let μab : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hμab_univ : μab Set.univ = ENNReal.ofReal (b - a) := by simp [μab, Real.volume_Ioc]
  have hfin : IsFiniteMeasure μab := ⟨by rw [hμab_univ]; exact ENNReal.ofReal_lt_top⟩
  set u : ℝ := (b - a)⁻¹ * ∫ t in a..b, g t
  have hu_nn : 0 ≤ u := mul_nonneg (inv_nonneg.mpr hba.le)
    (by rw [intervalIntegral.integral_of_le hab.le]; exact integral_nonneg_of_ae hg_nn)
  rw [ENNReal.ofReal_mul hba.le, poissonDiv_eq_iSup_affine hr hu_nn, ENNReal.mul_iSup]
  refine iSup_le fun θ ↦ ?_; rw [← ENNReal.ofReal_mul hba.le]
  let h : ℝ → ℝ := fun t ↦ θ * g t - (r : ℝ) * (Real.exp θ - 1)
  have hh_int : Integrable h μab := (hg_int.const_mul θ).sub (integrable_const _)
  have hh_eq : (b - a) * (θ * u - (r : ℝ) * (Real.exp θ - 1)) = ∫ t, h t ∂μab := by
    rw [integral_sub (hg_int.const_mul θ) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul]
    have hμr : μab.real Set.univ = b - a := by
      simp [Measure.real, hμab_univ, ENNReal.toReal_ofReal hba.le]
    have hgu : ∫ t, g t ∂μab = (b - a) * u := by
      dsimp only [u]; rw [intervalIntegral.integral_of_le hab.le, ← mul_assoc,
        mul_inv_cancel₀ hba.ne', one_mul]
    rw [hμr, hgu]; ring
  rw [hh_eq]
  calc ENNReal.ofReal (∫ t, h t ∂μab)
    _ ≤ ENNReal.ofReal (∫ t, max (h t) 0 ∂μab) := ENNReal.ofReal_le_ofReal
        (integral_mono hh_int (hh_int.sup (integrable_const 0)) fun t ↦ le_max_left _ _)
    _ = ∫⁻ t, ENNReal.ofReal (max (h t) 0) ∂μab :=
        ofReal_integral_eq_lintegral_ofReal (hh_int.sup (integrable_const 0))
          (Eventually.of_forall fun _ ↦ le_max_right _ _)
    _ = ∫⁻ t, ENNReal.ofReal (h t) ∂μab := lintegral_congr fun t ↦ by
        rcases le_total (h t) 0 with ht | ht
        · simp [max_eq_right ht, ENNReal.ofReal_of_nonpos ht]
        · simp [max_eq_left ht]
    _ ≤ ∫⁻ t, ENNReal.ofReal (poissonDiv r (g t)) ∂μab :=
        lintegral_mono_ae (hg_nn.mono fun t ht ↦
          ENNReal.ofReal_le_ofReal (affine_le_poissonDiv hr θ ht))

/-- Uniform `(m + 1)`-mesh point `clampUnit (k / (m + 1))` in `unitInterval`. -/
@[expose] noncomputable def gridPt (m k : ℕ) : unitInterval :=
  clampUnit ((k : ℝ) / ((m : ℝ) + 1))

lemma gridPt_def (m k : ℕ) : gridPt m k = clampUnit ((k : ℝ) / ((m : ℝ) + 1)) := by rfl

lemma gridPt_coe {m k : ℕ} (hk : k ≤ m + 1) :
    (gridPt m k : ℝ) = (k : ℝ) / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [gridPt, clampUnit_of_mem ⟨by positivity, (div_le_one hm).mpr (by exact_mod_cast hk)⟩]

/-- Discrete `(m + 1)`-mesh approximation to `mogulskiiPoissonRate r`. -/
noncomputable def gridPoissonRate (r : ℝ≥0) (m : ℕ) (f : CadlagUnitInterval) : ℝ≥0∞ :=
  @ite _ (f 0 = 0 ∧ Monotone f.toFun) (Classical.propDecidable _)
    (∑ k ∈ Finset.range (m + 1),
      ENNReal.ofReal (((m : ℝ) + 1)⁻¹ *
        poissonDiv r (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)))))
    ⊤

lemma gridPoissonRate_of_cond (r : ℝ≥0) (m : ℕ) {f : CadlagUnitInterval}
    (hf : f 0 = 0 ∧ Monotone f.toFun) :
    gridPoissonRate r m f = ∑ k ∈ Finset.range (m + 1),
      ENNReal.ofReal (((m : ℝ) + 1)⁻¹ *
        poissonDiv r (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)))) := by
  unfold gridPoissonRate; split_ifs; rfl

lemma gridPoissonRate_of_not_cond (r : ℝ≥0) (m : ℕ) {f : CadlagUnitInterval}
    (hf : ¬(f 0 = 0 ∧ Monotone f.toFun)) :
    gridPoissonRate r m f = ⊤ := by
  unfold gridPoissonRate; split_ifs; rfl

lemma lowerSemicontinuous_gridPoissonRate {r : ℝ≥0} (hr : 0 < r) (m : ℕ) :
    LowerSemicontinuous (gridPoissonRate r m) := by
  classical
  have heval_cont (t : unitInterval) : Continuous (fun f : CadlagUnitInterval ↦ f t) :=
    (LipschitzWith.mk_one fun f g ↦ by
      simpa [Real.dist_eq] using CadlagUnitInterval.abs_sub_le_dist f g t).continuous
  let S : Set CadlagUnitInterval :=
    {f | f 0 = 0} ∩ ⋂ (s : unitInterval) (t : unitInterval) (_ : s ≤ t), {f | f s ≤ f t}
  have hS_iff (f : CadlagUnitInterval) : f ∈ S ↔ f 0 = 0 ∧ Monotone f.toFun := by
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  have hS_closed : IsClosed S :=
    (isClosed_eq (heval_cont 0) continuous_const).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_le (heval_cont s) (heval_cont t))
  let φ : CadlagUnitInterval → ℝ := fun f ↦ ∑ k ∈ Finset.range (m + 1), ((m : ℝ) + 1)⁻¹ *
    ((r : ℝ) * (((((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) / (r : ℝ)) *
      Real.log ((((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) / (r : ℝ))) -
      ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)) + (r : ℝ))
  have hφ_cont : Continuous φ := by
    have hterm (k : ℕ) : Continuous (fun f : CadlagUnitInterval ↦ ((m : ℝ) + 1)⁻¹ *
        ((r : ℝ) * (((((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) / (r : ℝ)) *
          Real.log ((((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) / (r : ℝ))) -
          ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)) + (r : ℝ))) := by
      have hd : Continuous (fun f : CadlagUnitInterval ↦
          (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) / (r : ℝ)) :=
        (continuous_const.mul ((heval_cont _).sub (heval_cont _))).div_const _
      exact continuous_const.mul (((continuous_const.mul (Real.continuous_mul_log.comp hd)).sub
        (continuous_const.mul ((heval_cont _).sub (heval_cont _)))).add continuous_const)
    change Continuous (fun f ↦ ∑ k ∈ Finset.range (m + 1), _)
    refine Finset.induction_on (Finset.range (m + 1)) continuous_const fun k s _ ih ↦ ?_
    simp_rw [Finset.sum_insert ‹k ∉ s›]; exact (hterm k).add ih
  have hval_of_mem {g : CadlagUnitInterval} (hg : g ∈ S) :
      gridPoissonRate r m g = ENNReal.ofReal (φ g) := by
    have hg' := (hS_iff g).mp hg
    rw [gridPoissonRate_of_cond r m hg', ← ENNReal.ofReal_sum_of_nonneg]
    · refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun k _ ↦ ?_)
      have hunn : 0 ≤ ((m : ℝ) + 1) * (g (gridPt m (k + 1)) - g (gridPt m k)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (hg'.2 (monotone_clampUnit (by
          gcongr; exact Nat.le_succ k))))
      have hrR : (0 : ℝ) < r := hr; unfold poissonDiv; split_ifs with hpos
      · congr 1; field_simp [hrR.ne']
      · have hu0 : ((m : ℝ) + 1) * (g (gridPt m (k + 1)) - g (gridPt m k)) = 0 :=
          le_antisymm (not_lt.mp hpos) hunn
        simp [hu0]
    · intro k _; exact mul_nonneg (by positivity) (poissonDiv_nonneg hr _)
  intro f a ha
  by_cases hfS : f ∈ S
  · rw [hval_of_mem hfS] at ha
    have hopen : IsOpen {g : CadlagUnitInterval | a < ENNReal.ofReal (φ g)} :=
      isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp hφ_cont)
    filter_upwards [hopen.mem_nhds ha] with g hg
    by_cases hgS : g ∈ S
    · rwa [hval_of_mem hgS]
    · rw [gridPoissonRate_of_not_cond r m (fun h ↦ hgS ((hS_iff g).mpr h))]
      exact lt_top_iff_ne_top.mpr (ne_top_of_lt hg)
  · filter_upwards [hS_closed.isOpen_compl.mem_nhds hfS] with g hg
    rw [gridPoissonRate_of_not_cond r m (fun h ↦ hg ((hS_iff g).mpr h))]
    exact lt_top_iff_ne_top.mpr (ne_top_of_lt ha)

lemma ioc_grid_partition (m : ℕ) :
    PairwiseDisjoint (Finset.range (m + 1) : Set ℕ)
        (fun k ↦ Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))) ∧
      (⋃ k ∈ Finset.range (m + 1),
        Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))) =
          Set.Ioc (0 : ℝ) 1 := by
  refine ⟨fun i _ j _ hij ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ not_lt_of_ge hxi.2 (lt_of_le_of_lt ?_ hxj.1)
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ not_lt_of_ge hxj.2 (lt_of_le_of_lt ?_ hxi.1)
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
  · ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨fun ⟨k, hk, hx1, hx2⟩ ↦ ⟨lt_of_le_of_lt (by positivity) hx1,
      hx2.trans ((div_le_one hm).mpr (by exact_mod_cast hk))⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    let k := ⌈((m : ℝ) + 1) * x⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈((m : ℝ) + 1) * x⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hm hx0)).ne'
    have hceil_le : ⌈((m : ℝ) + 1) * x⌉₊ ≤ m + 1 := Nat.ceil_le.mpr (by push_cast; nlinarith)
    refine ⟨k, by omega, ?_, ?_⟩
    · rw [div_lt_iff₀ hm, mul_comm]
      have := Nat.ceil_lt_add_one (mul_pos hm hx0).le
      have hcast : (⌈((m : ℝ) + 1) * x⌉₊ : ℝ) = (k : ℝ) + 1 := by
        have : ⌈((m : ℝ) + 1) * x⌉₊ = k + 1 := by omega
        exact_mod_cast this
      linarith
    · rw [le_div_iff₀ hm, mul_comm]
      have hcast : ((k : ℝ) + 1) = (⌈((m : ℝ) + 1) * x⌉₊ : ℝ) := by
        have : k + 1 = ⌈((m : ℝ) + 1) * x⌉₊ := by omega
        exact_mod_cast this
      rw [hcast]; exact Nat.le_ceil _

lemma gridPoissonRate_le_mogulskiiPoissonRate {r : ℝ≥0} (hr : 0 < r) (m : ℕ)
    (f : CadlagUnitInterval) : gridPoissonRate r m f ≤ mogulskiiPoissonRate r f := by
  classical
  by_cases hf : f 0 = 0 ∧ Monotone f.toFun
  · rw [gridPoissonRate_of_cond r m hf, mogulskiiPoissonRate_of_cond r hf]
    refine le_iInf₂ fun g ⟨hg_nn, hg_int, hg_eq⟩ ↦ ?_
    obtain ⟨hdisj, hunion⟩ := ioc_grid_partition m
    let J (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))
    calc ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (((m : ℝ) + 1)⁻¹ *
          poissonDiv r (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))))
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∫⁻ t in J k, ENNReal.ofReal (poissonDiv r (g t)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hab : (k : ℝ) / ((m : ℝ) + 1) < ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
            rw [div_lt_div_iff₀ hm hm]; nlinarith
          have hsub_eq : ((k : ℝ) + 1) / ((m : ℝ) + 1) - (k : ℝ) / ((m : ℝ) + 1) =
              ((m : ℝ) + 1)⁻¹ := by field_simp [hm.ne']; ring
          have hJ_sub : J k ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
            ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) / ((m : ℝ) + 1)).trans hx.1.le,
              hx.2.trans ((div_le_one hm).mpr (by exact_mod_cast hk))⟩
          have hint_J : IntegrableOn g (J k) volume := hg_int.mono_set hJ_sub
          have hint_eq : ∫ t in ((k : ℝ) / ((m : ℝ) + 1))..(((k : ℝ) + 1) / ((m : ℝ) + 1)), g t =
              f (gridPt m (k + 1)) - f (gridPt m k) := by
            have hk_le0 : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
              (div_le_one hm).mpr (by exact_mod_cast hk.le)
            have hi2 := hg_int.mono_set (Set.Ioc_subset_Icc_self.trans fun x hx ↦
              ⟨hx.1, hx.2.trans hk_le0⟩)
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr hi2)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hint_J)
            have hf1 : f (gridPt m (k + 1)) =
                ∫ s in (0 : ℝ)..((k : ℝ) + 1) / ((m : ℝ) + 1), g s := by
              rw [hg_eq, gridPt_coe hk]; push_cast; rfl
            have hf0 : f (gridPt m k) = ∫ s in (0 : ℝ)..(k : ℝ) / ((m : ℝ) + 1), g s := by
              rw [hg_eq, gridPt_coe (Nat.le_of_lt hk)]
            linarith
          have hj := jensen_poissonDiv_interval hr hab
            (ae_mono (Measure.restrict_mono hJ_sub le_rfl) hg_nn) hint_J
          rwa [hsub_eq, inv_inv, hint_eq] at hj
      _ = ∫⁻ t in ⋃ k ∈ Finset.range (m + 1), J k, ENNReal.ofReal (poissonDiv r (g t)) :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (g t)) := by
          rw [hunion]; exact setLIntegral_congr Ioc_ae_eq_Icc
  · rw [gridPoissonRate_of_not_cond r m hf, mogulskiiPoissonRate_of_not_cond r hf]

lemma sum_grid_sub_le_of_gridPoissonRate_le {r : ℝ≥0} (hr : 0 < r) {m : ℕ}
    {f : CadlagUnitInterval} (hf : f 0 = 0 ∧ Monotone f.toFun) {C : ℝ} (hC : 0 ≤ C)
    (hgrid : gridPoissonRate r m f ≤ ENNReal.ofReal C) {M : ℝ} (hM : 0 < M)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (m + 1)) :
    ∑ k ∈ S, (f (gridPt m (k + 1)) - f (gridPt m k)) ≤
      (C + (S.card : ℝ) * ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M - 1)) / M := by
  classical
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hterm_nn (k : ℕ) : 0 ≤ ((m : ℝ) + 1)⁻¹ *
      poissonDiv r (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) :=
    mul_nonneg (by positivity) (poissonDiv_nonneg hr _)
  rw [gridPoissonRate_of_cond r m hf,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hterm_nn k), ENNReal.ofReal_le_ofReal_iff hC] at hgrid
  have haff : ∑ k ∈ S, (M * (f (gridPt m (k + 1)) - f (gridPt m k)) -
      ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M - 1)) ≤ C := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hS fun k _ _ ↦ hterm_nn k).trans hgrid)
    have hu : 0 ≤ ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hf.2 (monotone_clampUnit (by
        gcongr; exact Nat.le_succ k))))
    have ha := mul_le_mul_of_nonneg_left (affine_le_poissonDiv hr M hu) (inv_nonneg.mpr hm.le)
    have hcalc : ((m : ℝ) + 1)⁻¹ * (M * (((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) -
        (r : ℝ) * (Real.exp M - 1)) = M * (f (gridPt m (k + 1)) - f (gridPt m k)) -
        ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M - 1) := by field_simp [hm.ne']
    rwa [hcalc] at ha
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at haff
  rw [le_div_iff₀ hM, mul_comm _ M]; linarith

lemma sublevel_modulus_of_forall_grid_le {r : ℝ≥0} (hr : 0 < r) {f : CadlagUnitInterval}
    (hf : f 0 = 0 ∧ Monotone f.toFun) {C : ℝ} (hC : 0 ≤ C)
    (hgrid : ∀ m : ℕ, gridPoissonRate r m f ≤ ENNReal.ofReal C)
    {M : ℝ} (hM : 0 < M) {s t : unitInterval} (hst : s ≤ t) :
    f t - f s ≤ (C + ((t : ℝ) - (s : ℝ)) * (r : ℝ) * (Real.exp M - 1)) / M := by
  let k_idx (m : ℕ) (x : unitInterval) : ℕ := min (m + 1) (⌊((m : ℝ) + 1) * (x : ℝ)⌋₊ + 1)
  have hk_le (m : ℕ) (x : unitInterval) : k_idx m x ≤ m + 1 := Nat.min_le_left _ _
  have hr_eq (m : ℕ) (x : unitInterval) : rightGridPt m (x : ℝ) = gridPt m (k_idx m x) := by
    ext; have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [rightGridPt_def, gridPt_def, k_idx, clampUnit_coe]; push_cast
    rw [← min_div_div_right hm.le, div_self hm.ne']; congr 1; simp
  have hlim_x (x : unitInterval) :
      Tendsto (fun m : ℕ ↦ (rightGridPt m (x : ℝ) : ℝ)) atTop (𝓝 (x : ℝ)) := by
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := x)) with rfl | hx1
    · have heq : ∀ m : ℕ, (rightGridPt m ((1 : unitInterval) : ℝ) : ℝ) = 1 := fun m ↦ by
        rw [hr_eq, gridPt_coe (hk_le m 1), div_eq_one_iff_eq (by positivity)]
        have hfl : m + 1 ≤ ⌊((m : ℝ) + 1) * ((1 : unitInterval) : ℝ)⌋₊ :=
          Nat.le_floor (by norm_cast; linarith)
        have hmin : k_idx m 1 = m + 1 := Nat.min_eq_left (by omega)
        simp [hmin]
      simp_rw [heq]; exact tendsto_const_nhds
    · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹; refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
      obtain ⟨_, hgt, hle⟩ := rightGridPt_spec x.2.1 (unitInterval.coe_lt_one.mpr hx1)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      have hinv : ((m : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (lt_of_lt_of_le hN (by
        have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith))
      linarith
  have hlim_f (x : unitInterval) :
      Tendsto (fun m : ℕ ↦ f (rightGridPt m (x : ℝ))) atTop (𝓝 (f x)) := by
    simpa [clampUnit_of_mem x.2] using tendsto_apply_rightGridPt f x.2
  refine le_of_tendsto_of_tendsto ((hlim_f t).sub (hlim_f s))
    (((tendsto_const_nhds.add ((((hlim_x t).sub (hlim_x s)).mul tendsto_const_nhds).mul
      tendsto_const_nhds)).div_const M)) (Eventually.of_forall fun m ↦ ?_)
  have hk_st : k_idx m s ≤ k_idx m t :=
    le_min (Nat.min_le_left _ _) ((Nat.min_le_right _ _).trans (Nat.add_le_add_right
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hst) (by positivity))) 1))
  have hbound := sum_grid_sub_le_of_gridPoissonRate_le hr hf hC (hgrid m) hM
    (Finset.Ico (k_idx m s) (k_idx m t)) fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; have := hk_le m t; omega
  rw [Finset.sum_Ico_sub (fun k ↦ f (gridPt m k)) hk_st, ← hr_eq m t, ← hr_eq m s,
    Nat.card_Ico, Nat.cast_sub hk_st] at hbound
  have hcard_eq : ((k_idx m t : ℝ) - (k_idx m s : ℝ)) * ((m : ℝ) + 1)⁻¹ =
      (rightGridPt m (t : ℝ) : ℝ) - (rightGridPt m (s : ℝ) : ℝ) := by
    rw [hr_eq m t, hr_eq m s, gridPt_coe (hk_le m t), gridPt_coe (hk_le m s)]; ring
  rwa [hcard_eq] at hbound

/-- Piecewise-linear tent ramp weight on `[(j)/(m+1), (j+1)/(m+1)]`. -/
@[expose] noncomputable def tentWeight (m j : ℕ) (t : unitInterval) : ℝ :=
  max 0 (min 1 (((m : ℝ) + 1) * (t : ℝ) - (j : ℝ)))

theorem tentWeight_def (m j : ℕ) (t : unitInterval) :
    tentWeight m j t = max 0 (min 1 (((m : ℝ) + 1) * (t : ℝ) - (j : ℝ))) := rfl

/-- Piecewise-linear trajectory in `CadlagUnitInterval` interpolating `(m + 2)` grid values `y`. -/
@[expose] noncomputable def linOfGrid (m : ℕ) (y : Fin (m + 2) → ℝ) : CadlagUnitInterval :=
  CadlagUnitInterval.ofContinuous
    ⟨fun t : unitInterval ↦ y ⟨0, Nat.zero_lt_succ _⟩ +
      ∑ j : Fin (m + 1), (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) * tentWeight m j.1 t, by
      unfold tentWeight; fun_prop⟩

lemma linOfGrid_apply (m : ℕ) (y : Fin (m + 2) → ℝ) (t : unitInterval) :
    linOfGrid m y t = y ⟨0, Nat.zero_lt_succ _⟩ +
      ∑ j : Fin (m + 1), (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) * tentWeight m j.1 t := by rfl

lemma linOfGrid_gridPt (m : ℕ) (y : Fin (m + 2) → ℝ) {k : ℕ} (hk : k ≤ m + 1) :
    linOfGrid m y (gridPt m k) = y ⟨k, by omega⟩ := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have harg (j : ℕ) : ((m : ℝ) + 1) * (gridPt m k : ℝ) - (j : ℝ) = (k : ℝ) - (j : ℝ) := by
    rw [gridPt_coe hk]; field_simp [hm.ne']
  have hw_lt {j : ℕ} (hj : j < k) : tentWeight m j (gridPt m k) = 1 := by
    simp only [tentWeight, harg]
    have h1 : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
      have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
      linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hw_ge {j : ℕ} (hj : k ≤ j) : tentWeight m j (gridPt m k) = 0 := by
    simp only [tentWeight, harg]
    have h0 : (k : ℝ) - (j : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hj)
    rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  let g_ext (i : ℕ) : ℝ := if hi : i ≤ m + 1 then y ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  let term (j : ℕ) : ℝ := (g_ext (j + 1) - g_ext j) * tentWeight m j (gridPt m k)
  have hsum : ∑ j : Fin (m + 1),
      (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) * tentWeight m j.1 (gridPt m k) =
      ∑ j ∈ Finset.range (m + 1), term j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj0 : j.1 ≤ m + 1 := by omega
    have hjm : j.1 ≤ m := by omega
    simp [term, g_ext, hj0, hjm]
  change y ⟨0, _⟩ + ∑ j : Fin (m + 1),
    (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) * tentWeight m j.1 (gridPt m k) = y ⟨k, by omega⟩
  rw [hsum, ← Finset.sum_range_add_sum_Ico _ hk]
  have hs1 : ∑ j ∈ Finset.range k, term j = y ⟨k, by omega⟩ - y ⟨0, by omega⟩ := by
    have hcongr : ∑ j ∈ Finset.range k, term j =
        ∑ j ∈ Finset.range k, (g_ext (j + 1) - g_ext j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [term, hw_lt hj]
    rw [hcongr, Finset.sum_range_sub]; simp [g_ext, hk]
  have hs2 : ∑ j ∈ Finset.Ico k (m + 1), term j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_Ico] at hj; simp [term, hw_ge hj.1]
  linarith

lemma dist_linOfGrid_le {m : ℕ} {f : CadlagUnitInterval} (hf : Monotone f.toFun)
    {y : Fin (m + 2) → ℝ} {δ η : ℝ}
    (hinc : ∀ j : Fin (m + 1), f (gridPt m (j.1 + 1)) - f (gridPt m j.1) ≤ δ)
    (herr : ∀ k : Fin (m + 2), |f (gridPt m k.1) - y k| ≤ η) :
    dist f (linOfGrid m y) ≤ 2 * δ + 3 * η := by
  refine CadlagUnitInterval.dist_le_of_forall_abs_sub_le fun t ↦ ?_
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let j := min m ⌊((m : ℝ) + 1) * (t : ℝ)⌋₊
  have hj_le : j ≤ m := Nat.min_le_left _ _
  have hjt_lo : (j : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
    dsimp only [j]
    by_cases hle : ⌊((m : ℝ) + 1) * (t : ℝ)⌋₊ ≤ m
    · rw [Nat.min_eq_right hle]; exact Nat.floor_le (mul_nonneg hm.le t.2.1)
    · rw [Nat.min_eq_left (by omega)]
      exact (Nat.cast_le.mpr (by omega : m ≤ ⌊((m : ℝ) + 1) * (t : ℝ)⌋₊)).trans
        (Nat.floor_le (mul_nonneg hm.le t.2.1))
  have hjt_hi : ((m : ℝ) + 1) * (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    dsimp only [j]
    by_cases hle : ⌊((m : ℝ) + 1) * (t : ℝ)⌋₊ ≤ m
    · rw [Nat.min_eq_right hle]; push_cast; exact (Nat.lt_floor_add_one _).le
    · rw [Nat.min_eq_left (by omega)]; push_cast; have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith
  have ht_ge : gridPt m j ≤ t := by
    rw [← Subtype.coe_le_coe, gridPt_coe (by omega), div_le_iff₀ hm, mul_comm]; exact hjt_lo
  have ht_le : t ≤ gridPt m (j + 1) := by
    rw [← Subtype.coe_le_coe, gridPt_coe (by omega), le_div_iff₀ hm, mul_comm]; exact hjt_hi
  have hw_lt {i : ℕ} (hi : i < j) : tentWeight m i t = 1 := by
    simp only [tentWeight]
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) - (i : ℝ) := by
      have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
      linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hw_gt {i : ℕ} (hi : j < i) : tentWeight m i t = 0 := by
    simp only [tentWeight]
    have h0 : ((m : ℝ) + 1) * (t : ℝ) - (i : ℝ) ≤ 0 := by
      have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j + 1 ≤ i by omega)
      have hhi : ((m : ℝ) + 1) * (t : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hjt_hi
      linarith
    rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
  let g_ext (i : ℕ) : ℝ := if hi : i ≤ m + 1 then y ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  let term (i : ℕ) : ℝ := (g_ext (i + 1) - g_ext i) * tentWeight m i t
  have hsum : ∑ i : Fin (m + 1),
      (y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩) * tentWeight m i.1 t =
      ∑ i ∈ Finset.range (m + 1), term i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi0 : i.1 ≤ m + 1 := by omega
    have him : i.1 ≤ m := by omega
    simp [term, g_ext, hi0, him]
  have hlin_val : linOfGrid m y t =
      y ⟨j, by omega⟩ + (y ⟨j + 1, by omega⟩ - y ⟨j, by omega⟩) * tentWeight m j t := by
    change y ⟨0, _⟩ + ∑ i : Fin (m + 1),
      (y ⟨i.1 + 1, by omega⟩ - y ⟨i.1, by omega⟩) * tentWeight m i.1 t = _
    rw [hsum, ← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ m + 1 by omega),
      Finset.sum_range_succ]
    have hs1 : ∑ i ∈ Finset.range j, term i = y ⟨j, by omega⟩ - y ⟨0, by omega⟩ := by
      have hcongr : ∑ i ∈ Finset.range j, term i =
          ∑ i ∈ Finset.range j, (g_ext (i + 1) - g_ext i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; simp [term, hw_lt hi]
      rw [hcongr, Finset.sum_range_sub]; simp [g_ext, (show j ≤ m + 1 by omega)]
    have hs2 : ∑ i ∈ Finset.Ico (j + 1) (m + 1), term i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        have hgt : j < i := by omega
        simp [term, hw_gt hgt]
    have hj_term : term j = (y ⟨j + 1, by omega⟩ - y ⟨j, by omega⟩) * tentWeight m j t := by
      have hj0 : j ≤ m + 1 := by omega
      simp [term, g_ext, hj0, hj_le]
    linarith
  have hw_nn : 0 ≤ tentWeight m j t := le_max_left _ _
  have hw_le1 : tentWeight m j t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h1 : |f t - f (gridPt m j)| ≤ δ := by
    have hft_ge : f (gridPt m j) ≤ f t := hf ht_ge
    have hft_le : f t ≤ f (gridPt m (j + 1)) := hf ht_le
    rw [abs_of_nonneg (sub_nonneg.mpr hft_ge)]
    exact (sub_le_sub_right hft_le _).trans (hinc ⟨j, by omega⟩)
  have h2 : |f (gridPt m j) - y ⟨j, by omega⟩| ≤ η := herr ⟨j, by omega⟩
  have h3 : |f (gridPt m (j + 1)) - y ⟨j + 1, by omega⟩| ≤ η := herr ⟨j + 1, by omega⟩
  have hmono_j : 0 ≤ f (gridPt m (j + 1)) - f (gridPt m j) :=
    sub_nonneg.mpr (hf (monotone_clampUnit (by gcongr; exact Nat.le_succ j)))
  have h4 : |y ⟨j + 1, by omega⟩ - y ⟨j, by omega⟩| ≤ δ + 2 * η := by
    have ha := abs_sub_le (y ⟨j + 1, by omega⟩) (f (gridPt m (j + 1))) (f (gridPt m j))
    have hb := abs_sub_le (y ⟨j + 1, by omega⟩) (f (gridPt m j)) (y ⟨j, by omega⟩)
    rw [abs_sub_comm (y ⟨j + 1, by omega⟩) (f (gridPt m (j + 1))),
      abs_of_nonneg hmono_j] at ha
    linarith [hinc ⟨j, by omega⟩]
  have h5 : |y ⟨j, by omega⟩ - linOfGrid m y t| ≤ δ + 2 * η := by
    rw [hlin_val, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hw_nn]
    have hmul : |y ⟨j + 1, by omega⟩ - y ⟨j, by omega⟩| * tentWeight m j t ≤ (δ + 2 * η) * 1 :=
      mul_le_mul h4 hw_le1 hw_nn ((abs_nonneg _).trans h4)
    linarith
  linarith [abs_sub_le (f t) (f (gridPt m j)) (linOfGrid m y t),
    abs_sub_le (f (gridPt m j)) (y ⟨j, by omega⟩) (linOfGrid m y t)]

theorem mogulskiiPoissonRate_eq_iSup_grid {r : ℝ≥0} (hr : 0 < r) (f : CadlagUnitInterval) :
    mogulskiiPoissonRate r f = ⨆ m : ℕ, gridPoissonRate r m f := by
  classical
  refine le_antisymm ?_ (iSup_le fun m ↦ gridPoissonRate_le_mogulskiiPoissonRate hr m f)
  rcases eq_top_or_lt_top (⨆ m : ℕ, gridPoissonRate r m f) with htop | hlt
  · rw [htop]; exact le_top
  set C : ℝ := (⨆ m : ℕ, gridPoissonRate r m f).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hgrid (m : ℕ) : gridPoissonRate r m f ≤ ENNReal.ofReal C :=
    (le_iSup (gridPoissonRate r · f) m).trans_eq (ENNReal.ofReal_toReal (ne_top_of_lt hlt)).symm
  have hf : f 0 = 0 ∧ Monotone f.toFun := by
    by_contra hnot; have h0 := hgrid 0
    rw [gridPoissonRate_of_not_cond r 0 hnot] at h0
    exact not_lt_of_ge h0 ENNReal.ofReal_lt_top
  rw [mogulskiiPoissonRate_of_cond r hf]
  let F : ℝ → ℝ := fun x ↦ f (clampUnit x)
  have hF_mono : Monotone F := hf.2.comp monotone_clampUnit
  have hclamp_lip (x y : ℝ) : |(clampUnit y : ℝ) - (clampUnit x : ℝ)| ≤ |y - x| := by
    have haux {a b : ℝ} (hab : a ≤ b) : (clampUnit b : ℝ) - (clampUnit a : ℝ) ≤ b - a := by
      simp only [clampUnit_coe]
      have h1 : min 1 b ≤ min 1 a + (b - a) := by
        cases le_total 1 a with
        | inl h1a => rw [min_eq_left h1a, min_eq_left (h1a.trans hab)]; linarith
        | inr ha1 => rw [min_eq_right ha1]; linarith [min_le_right (1 : ℝ) b]
      cases le_total 0 (min 1 b) with
      | inl h0b => rw [max_eq_right h0b]; linarith [le_max_right (0 : ℝ) (min 1 a)]
      | inr hb0 =>
        rw [max_eq_left hb0, max_eq_left ((min_le_min le_rfl hab).trans hb0)]; linarith
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (monotone_clampUnit hxy))),
        abs_of_nonneg (sub_nonneg.mpr hxy)]; exact haux hxy
    · rw [abs_sub_comm (clampUnit y : ℝ), abs_sub_comm y x,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (monotone_clampUnit hyx))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]; exact haux hyx
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]; intro x ε hε
    let M : ℝ := max 2 (2 * C / ε + 1)
    have hM : 0 < M := by positivity
    have hCM : C / M ≤ ε / 2 := by
      rw [div_le_iff₀ hM]
      have hle_M : 2 * C / ε ≤ M :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right (2 : ℝ) (2 * C / ε + 1))
      have := (div_le_iff₀ hε).mp hle_M
      linarith
    let K : ℝ := (r : ℝ) * (Real.exp M - 1) + 1
    have hK : 0 < K := by have := Real.one_le_exp hM.le; positivity
    refine ⟨ε / (2 * K), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hpair {a b : ℝ} (hab : a ≤ b) (hd : b - a < ε / (2 * K)) : F b - F a < ε := by
      have hb := sublevel_modulus_of_forall_grid_le hr hf hC hgrid hM (monotone_clampUnit hab)
      have hcl_nn : 0 ≤ (clampUnit b : ℝ) - (clampUnit a : ℝ) :=
        sub_nonneg.mpr (Subtype.coe_le_coe.mpr (monotone_clampUnit hab))
      have hcd : (clampUnit b : ℝ) - (clampUnit a : ℝ) ≤ b - a := by
        have := hclamp_lip a b
        rwa [abs_of_nonneg hcl_nn, abs_of_nonneg (sub_nonneg.mpr hab)] at this
      have hpos_r : 0 ≤ (r : ℝ) * (Real.exp M - 1) := by
        have := Real.one_le_exp hM.le; positivity
      have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) (2 * C / ε + 1)]
      have hnum_nn : 0 ≤ ((clampUnit b : ℝ) - (clampUnit a : ℝ)) * ((r : ℝ) * (Real.exp M - 1)) :=
        mul_nonneg hcl_nn hpos_r
      have hdiv : (C + ((clampUnit b : ℝ) - (clampUnit a : ℝ)) * (r : ℝ) * (Real.exp M - 1)) / M ≤
          C / M + (b - a) * ((r : ℝ) * (Real.exp M - 1)) := by
        rw [add_div, mul_assoc]
        refine add_le_add le_rfl ((div_le_self hnum_nn hM1).trans ?_)
        exact mul_le_mul_of_nonneg_right hcd hpos_r
      have hlt := mul_lt_mul_of_pos_right hd (by positivity : 0 < 2 * K)
      rw [div_mul_cancel₀ _ (by positivity)] at hlt
      nlinarith
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
      exact hpair hxy (by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hF_mono hyx))]
      exact hpair hyx (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy)
  let sf : StieltjesFunction ℝ := ⟨F, hF_mono, fun x ↦ hF_cont.continuousWithinAt⟩
  let μf : Measure ℝ := sf.measure
  have hμf_compl : μf (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have heq : (Set.Ioc (0 : ℝ) 1)ᶜ =
        (⋃ n : ℕ, Set.Ioc (-((n : ℝ) + 1)) 0) ∪ (⋃ n : ℕ, Set.Ioc 1 (1 + ((n : ℝ) + 1))) := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
        Set.mem_union, Set.mem_iUnion]
      refine ⟨fun h ↦ h.imp (fun hx0 ↦ ?_) (fun hx1 ↦ ?_), fun h ↦ h.elim
        (fun ⟨n, _, hx0⟩ ↦ Or.inl hx0) (fun ⟨n, hx1, _⟩ ↦ Or.inr hx1)⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith, hx0⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (x - 1); exact ⟨n, hx1, by linarith⟩
    rw [heq]
    refine measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
    · have hcl : clampUnit (-((n : ℝ) + 1)) = 0 := by
        ext; simp only [clampUnit_coe, Icc.coe_zero, max_eq_left_iff]
        exact min_le_iff.mpr (Or.inr (by linarith))
      rw [sf.measure_Ioc, ENNReal.ofReal_eq_zero]
      have : F 0 - F (-((n : ℝ) + 1)) = 0 := by
        dsimp only [F]; rw [hcl, clampUnit_of_mem ⟨le_rfl, zero_le_one⟩]; exact sub_self _
      exact this.le
    · have hcl : clampUnit (1 + ((n : ℝ) + 1)) = 1 := by
        ext; simp only [clampUnit_coe, Icc.coe_one]
        rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1 + ((n : ℝ) + 1)), max_eq_right zero_le_one]
      rw [sf.measure_Ioc, ENNReal.ofReal_eq_zero]
      have : F (1 + ((n : ℝ) + 1)) - F 1 = 0 := by
        dsimp only [F]; rw [hcl, clampUnit_of_mem ⟨zero_le_one, le_rfl⟩]; exact sub_self _
      exact this.le
  have hfin : IsFiniteMeasure μf := ⟨by
    rw [← measure_add_measure_compl measurableSet_Ioc, hμf_compl, add_zero, sf.measure_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have h_ac : μf ≪ volume := Measure.AbsolutelyContinuous.mk fun E _ hE ↦
    nonpos_iff_eq_zero.mp <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      let εR : ℝ := (ε : ℝ)
      have hεR : 0 < εR := NNReal.coe_pos.mpr hε
      let M : ℝ := max 2 (2 * C / εR + 1)
      have hM : 0 < M := by positivity
      have hCM : C / M ≤ εR / 2 := by
        rw [div_le_iff₀ hM]
        have hle_M : 2 * C / εR ≤ M :=
          (le_add_of_nonneg_right zero_le_one).trans (le_max_right (2 : ℝ) (2 * C / εR + 1))
        have := (div_le_iff₀ hεR).mp hle_M
        linarith
      let K : ℝ := (r : ℝ) * (Real.exp M - 1) + 1
      have hK : 0 < K := by have := Real.one_le_exp hM.le; positivity
      let δ : ℝ := εR / (2 * K)
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨U, hEU, hU_open, hU_vol⟩ := Set.exists_isOpen_lt_of_lt E (ENNReal.ofReal (δ / 2))
        (by rw [hE]; exact ENNReal.ofReal_pos.mpr (by positivity))
      let S (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter
        (fun k ↦ Set.Icc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1)) ⊆ U)
      let Um (m : ℕ) : Set ℝ :=
        ⋃ k ∈ S m, Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))
      have hUm_le (m : ℕ) : μf (Um m) ≤ (ε : ℝ≥0∞) := by
        have hdisj : PairwiseDisjoint (S m : Set ℕ)
            (fun k ↦ Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))) :=
          (ioc_grid_partition m).1.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
        have hUm_sub : Um m ⊆ U := Set.iUnion₂_subset fun k hk ↦
          Set.Ioc_subset_Icc_self.trans (Finset.mem_filter.mp hk).2
        have hvol_Um : volume (Um m) = ENNReal.ofReal ((S m).card * ((m : ℝ) + 1)⁻¹) := by
          rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
          simp only [Real.volume_Ioc]
          have hlen (k : ℕ) : ((k : ℝ) + 1) / ((m : ℝ) + 1) - (k : ℝ) / ((m : ℝ) + 1) =
              ((m : ℝ) + 1)⁻¹ := by
            have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            field_simp [hm.ne']; ring
          rw [Finset.sum_congr rfl fun k _ ↦ by rw [hlen k],
            ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((S m).card : ℝ) * ((m : ℝ) + 1)⁻¹ ≤ δ := by
          have hlt_enn : ENNReal.ofReal (((S m).card : ℝ) * ((m : ℝ) + 1)⁻¹) <
              ENNReal.ofReal (δ / 2) := by
            rw [← hvol_Um]; exact (measure_mono hUm_sub).trans_lt hU_vol
          have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < δ / 2)).mp hlt_enn
          linarith
        rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
        have hterm (k : ℕ) (hk : k ∈ S m) :
            μf (Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))) =
              ENNReal.ofReal (f (gridPt m (k + 1)) - f (gridPt m k)) := by
          rw [sf.measure_Ioc]; congr 1
          change f (clampUnit (((k : ℝ) + 1) / ((m : ℝ) + 1))) -
              f (clampUnit ((k : ℝ) / ((m : ℝ) + 1))) =
            f (gridPt m (k + 1)) - f (gridPt m k)
          rw [gridPt, gridPt]; push_cast; rfl
        have hgrid_mono (k : ℕ) : gridPt m k ≤ gridPt m (k + 1) := by
          rw [gridPt, gridPt]
          exact monotone_clampUnit (by gcongr; exact Nat.le_succ k)
        rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
          sub_nonneg.mpr (show f (gridPt m k) ≤ f (gridPt m (k + 1)) from hf.2 (hgrid_mono k))),
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal
          ((sum_grid_sub_le_of_gridPoissonRate_le hr hf hC (hgrid m) hM
            (S m) (Finset.filter_subset _ _)).trans ?_)
        have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) (2 * C / εR + 1)]
        have hpos_r : 0 ≤ (r : ℝ) * (Real.exp M - 1) := by
          have := Real.one_le_exp hM.le; positivity
        have hdiv : (C + ((S m).card : ℝ) * ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M - 1)) / M ≤
            C / M + δ * ((r : ℝ) * (Real.exp M - 1)) := by
          have hnum_nn : 0 ≤ ((S m).card : ℝ) * ((m : ℝ) + 1)⁻¹ * ((r : ℝ) * (Real.exp M - 1)) :=
            mul_nonneg (by positivity) hpos_r
          rw [add_div, mul_assoc]
          refine add_le_add le_rfl ((div_le_self hnum_nn hM1).trans ?_)
          exact mul_le_mul_of_nonneg_right hcard_le hpos_r
        have hδ_bound : δ * ((r : ℝ) * (Real.exp M - 1)) ≤ εR / 2 := by
          dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        linarith
      let V (m : ℕ) : Set ℝ := ⋂ n ≥ m, Um n
      have hV_mono : Monotone V := fun _ _ hm _ hx ↦
        Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hx n (hm.trans hn)
      have hcov : U ∩ Set.Ioc (0 : ℝ) 1 ⊆ ⋃ m : ℕ, V m := by
        rintro x ⟨hxU, hx0, hx1⟩
        obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
        refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        let k := ⌈((n : ℝ) + 1) * x⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈((n : ℝ) + 1) * x⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hn_pos hx0)).ne'
        have hceil_le : ⌈((n : ℝ) + 1) * x⌉₊ ≤ n + 1 := Nat.ceil_le.mpr (by push_cast; nlinarith)
        have hkx1 : (k : ℝ) / ((n : ℝ) + 1) < x := by
          rw [div_lt_iff₀ hn_pos, mul_comm]
          have := Nat.ceil_lt_add_one (mul_pos hn_pos hx0).le
          have hcast : (⌈((n : ℝ) + 1) * x⌉₊ : ℝ) = (k : ℝ) + 1 := by
            have : ⌈((n : ℝ) + 1) * x⌉₊ = k + 1 := by omega
            exact_mod_cast this
          linarith
        have hkx2 : x ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
          rw [le_div_iff₀ hn_pos, mul_comm]
          have hcast : ((k : ℝ) + 1) = (⌈((n : ℝ) + 1) * x⌉₊ : ℝ) := by
            have : k + 1 = ⌈((n : ℝ) + 1) * x⌉₊ := by omega
            exact_mod_cast this
          rw [hcast]; exact Nat.le_ceil _
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          fun z hz ↦ hball ?_⟩, ⟨hkx1, hkx2⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hlen : ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
          field_simp [hn_pos.ne']; ring
        have hinv : ((n : ℝ) + 1)⁻¹ < η / 2 := by
          have hN_lt : 2 / η < (n : ℝ) + 1 := hN.trans (by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
          rw [inv_lt_comm₀ hn_pos (half_pos hη), inv_div]; exact hN_lt
        constructor <;> linarith [hz.1, hz.2]
      have hμU : μf U = μf (U ∩ Set.Ioc (0 : ℝ) 1) := by
        refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
        have hcovU : U ⊆ (U ∩ Set.Ioc (0 : ℝ) 1) ∪ (Set.Ioc (0 : ℝ) 1)ᶜ := fun x hx ↦
          if hxI : x ∈ Set.Ioc (0 : ℝ) 1 then Or.inl ⟨hx, hxI⟩ else Or.inr hxI
        calc μf U ≤ μf ((U ∩ Set.Ioc (0 : ℝ) 1) ∪ (Set.Ioc (0 : ℝ) 1)ᶜ) := measure_mono hcovU
          _ ≤ μf (U ∩ Set.Ioc (0 : ℝ) 1) + μf (Set.Ioc (0 : ℝ) 1)ᶜ := measure_union_le _ _
          _ = μf (U ∩ Set.Ioc (0 : ℝ) 1) := by rw [hμf_compl, add_zero]
      calc μf E ≤ μf U := measure_mono hEU
        _ = μf (U ∩ Set.Ioc (0 : ℝ) 1) := hμU
        _ ≤ μf (⋃ m : ℕ, V m) := measure_mono hcov
        _ = ⨆ m : ℕ, μf (V m) := hV_mono.measure_iUnion
        _ ≤ 0 + (ε : ℝ≥0∞) := by
            rw [zero_add]; refine iSup_le fun m ↦ ?_
            exact (measure_mono fun x hx ↦ Set.mem_iInter₂.mp hx m le_rfl).trans (hUm_le m)
  let g : ℝ → ℝ := fun x ↦ (μf.rnDeriv volume x).toReal
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hg_int : Integrable g volume := by
    refine integrable_toReal_of_lintegral_ne_top (μf.measurable_rnDeriv volume).aemeasurable ?_
    have hwd := Measure.withDensity_rnDeriv_eq μf volume h_ac
    rw [← setLIntegral_univ, ← withDensity_apply (μf.rnDeriv volume) MeasurableSet.univ,
      hwd]
    exact measure_ne_top μf Set.univ
  have hg_eq : ∀ t : unitInterval, f t = ∫ s in (0 : ℝ)..(t : ℝ), g s := fun t ↦ by
    rw [intervalIntegral.integral_of_le t.2.1]
    have hwd := Measure.withDensity_rnDeriv_eq μf volume h_ac
    have heq : ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), g s) =
        μf (Set.Ioc (0 : ℝ) (t : ℝ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Eventually.of_forall fun _ ↦ hg_nn _), ← hwd,
        withDensity_apply (μf.rnDeriv volume) measurableSet_Ioc]
      exact lintegral_congr_ae
        ((ae_restrict_of_ae (μf.rnDeriv_ne_top volume)).mono fun _ hx ↦ ENNReal.ofReal_toReal hx)
    have hto := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hg_nn x),
      sf.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hF_mono t.2.1))] at hto
    dsimp only [F] at hto; rw [clampUnit_of_mem t.2] at hto
    have h0 : clampUnit 0 = 0 := clampUnit_of_mem ⟨le_rfl, zero_le_one⟩
    rw [h0, hf.1, sub_zero] at hto; exact hto.symm
  refine iInf₂_le_of_le g ⟨Eventually.of_forall fun _ ↦ hg_nn _, hg_int.integrableOn, hg_eq⟩ ?_
  let gm (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (m + 1),
    (Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))).indicator
      (fun _ ↦ ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k))) x
  have hgm_nn (m : ℕ) (x : ℝ) : 0 ≤ gm m x := Finset.sum_nonneg fun k _ ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr
      (hf.2 (monotone_clampUnit (by gcongr; exact Nat.le_succ k))))) x
  have hgm_int (m : ℕ) :
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (gm m t)) =
        gridPoissonRate r m f := by
    rw [← setLIntegral_congr Ioc_ae_eq_Icc, gridPoissonRate_of_cond r m hf]
    obtain ⟨hdisj, hunion⟩ := ioc_grid_partition m
    let J (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) / ((m : ℝ) + 1)) (((k : ℝ) + 1) / ((m : ℝ) + 1))
    rw [← hunion, lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have hconst : ∀ x ∈ J k, gm m x = ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)) := by
      intro x hx; dsimp only [gm]; rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hx _
      · intro i _ hne; exact Set.indicator_of_notMem (fun hxi ↦
          Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
            (Finset.mem_coe.mpr ‹i ∈ Finset.range (m + 1)›) hne.symm) hx hxi) _
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [hconst x hx],
      lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    have hsub : ((k : ℝ) + 1) / ((m : ℝ) + 1) - (k : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hm.ne']; ring
    rw [hsub, ENNReal.ofReal_mul (by positivity), mul_comm]
  let φExt (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    ((r : ℝ) * (((max 0 u) / (r : ℝ)) * Real.log ((max 0 u) / (r : ℝ))) - (max 0 u) + (r : ℝ))
  have hφExt_cont : Continuous φExt := ENNReal.continuous_ofReal.comp
    (((continuous_const.mul (Real.continuous_mul_log.comp
      ((continuous_const.max continuous_id).div_const _))).sub
      (continuous_const.max continuous_id)).add continuous_const)
  have hφExt_eq {u : ℝ} (hu : 0 ≤ u) : ENNReal.ofReal (poissonDiv r u) = φExt u := by
    congr 1; rw [max_eq_right hu]; have hrR : (0 : ℝ) < r := hr; unfold poissonDiv
    split_ifs with hpos
    · field_simp [hrR.ne']
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu; simp [hu0]
  have hae_lim : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Tendsto (fun m : ℕ ↦ ENNReal.ofReal (poissonDiv r (gm m t))) atTop
        (𝓝 (ENNReal.ofReal (poissonDiv r (g t)))) := by
    have hae_ioo : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h01 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
        (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr h01] with t ht hcc
      have hne0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have hne1 : t ≠ 1 := fun h1 ↦ ht (by simp [h1])
      exact ⟨lt_of_le_of_ne hcc.1 hne0.symm, lt_of_le_of_ne hcc.2 hne1⟩
    filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral
      hg_int.locallyIntegrable), hae_ioo] with t ht_deriv ht_ioo
    simp_rw [fun m ↦ hφExt_eq (hgm_nn m t), hφExt_eq (hg_nn t)]
    refine (hφExt_cont.tendsto (g t)).comp (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    have hderiv_eps := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp (ht_deriv 0))
      (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hderiv_eps
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let k := ⌈((m : ℝ) + 1) * t⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈((m : ℝ) + 1) * t⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hm_pos ht_ioo.1)).ne'
    have hceil_le : ⌈((m : ℝ) + 1) * t⌉₊ ≤ m + 1 :=
      Nat.ceil_le.mpr (by push_cast; nlinarith [ht_ioo.2])
    have hk_lt : k < m + 1 := by omega
    let a : ℝ := (k : ℝ) / ((m : ℝ) + 1)
    let b : ℝ := ((k : ℝ) + 1) / ((m : ℝ) + 1)
    have hat : a < t := by
      rw [div_lt_iff₀ hm_pos, mul_comm]
      have := Nat.ceil_lt_add_one (mul_pos hm_pos ht_ioo.1).le
      have hcast : (⌈((m : ℝ) + 1) * t⌉₊ : ℝ) = (k : ℝ) + 1 := by
        have : ⌈((m : ℝ) + 1) * t⌉₊ = k + 1 := by omega
        exact_mod_cast this
      linarith
    have htb : t ≤ b := by
      rw [le_div_iff₀ hm_pos, mul_comm]
      have hcast : ((k : ℝ) + 1) = (⌈((m : ℝ) + 1) * t⌉₊ : ℝ) := by
        have : k + 1 = ⌈((m : ℝ) + 1) * t⌉₊ := by omega
        exact_mod_cast this
      rw [hcast]; exact Nat.le_ceil _
    have hba : b - a = ((m : ℝ) + 1)⁻¹ := by dsimp [a, b]; field_simp [hm_pos.ne']; ring
    have hgm_val : gm m t = ((∫ s in (0 : ℝ)..b, g s) - (∫ s in (0 : ℝ)..a, g s)) / (b - a) := by
      have htJ : t ∈ Set.Ioc a b := ⟨hat, htb⟩
      have hsum : gm m t = ((m : ℝ) + 1) * (f (gridPt m (k + 1)) - f (gridPt m k)) := by
        dsimp only [gm]; rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem htJ _
        · intro i _ hne; exact Set.indicator_of_notMem (fun hti ↦
            Set.disjoint_left.mp ((ioc_grid_partition m).1
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt))
              (Finset.mem_coe.mpr ‹i ∈ Finset.range (m + 1)›) hne.symm) htJ hti) _
        · intro hnot; exact absurd (Finset.mem_range.mpr hk_lt) hnot
      have hf1 : f (gridPt m (k + 1)) = ∫ s in (0 : ℝ)..b, g s := by
        rw [hg_eq, gridPt_coe hk_lt]; dsimp [b]; push_cast; rfl
      have hf0 : f (gridPt m k) = ∫ s in (0 : ℝ)..a, g s := by
        rw [hg_eq, gridPt_coe hk_lt.le]
      rw [hsum, hf1, hf0, hba, div_inv_eq_mul, mul_comm]
    let G (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, g s
    have hinv : ((m : ℝ) + 1)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ (lt_of_lt_of_le hN (by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith))
    have hbound_pt {y : ℝ} (hy_dist : |y - t| < δ) :
        |G y - G t - g t * (y - t)| ≤ (ε / 2) * |y - t| := by
      rcases eq_or_ne y t with rfl | hne
      · simp
      · have hmem : y - t ∈ Metric.ball (0 : ℝ) δ := by simpa [Metric.mem_ball, Real.dist_eq]
        have hslope := hδ_lt ⟨hmem, Set.mem_compl_singleton_iff.mpr (sub_ne_zero.mpr hne)⟩
        change dist ((y - t)⁻¹ • ((∫ s in (0 : ℝ)..(t + (y - t)), g s) - ∫ s in (0 : ℝ)..t, g s))
          (g t) < ε / 2 at hslope
        rw [Real.dist_eq, add_sub_cancel, smul_eq_mul] at hslope
        have hpos : 0 < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hdiv : |G y - G t - g t * (y - t)| / |y - t| < ε / 2 := by
          rw [← abs_div]; convert hslope using 2
          dsimp only [G]; field_simp [sub_ne_zero.mpr hne]
        exact ((div_lt_iff₀ hpos).mp hdiv).le
    have hb_bd := hbound_pt (y := b) (by rw [abs_of_nonneg (sub_nonneg.mpr htb)]; linarith)
    have ha_bd := hbound_pt (y := a) (by rw [abs_of_neg (sub_neg.mpr hat)]; linarith)
    rw [Real.dist_eq, hgm_val]
    have htot : |(G b - G a) - g t * (b - a)| ≤ (ε / 2) * (b - a) := by
      have heq : (G b - G a) - g t * (b - a) =
          (G b - G t - g t * (b - t)) - (G a - G t - g t * (a - t)) := by ring
      rw [abs_of_nonneg (sub_nonneg.mpr htb)] at hb_bd
      rw [abs_of_neg (sub_neg.mpr hat)] at ha_bd
      rw [heq]
      linarith [abs_sub (G b - G t - g t * (b - t)) (G a - G t - g t * (a - t))]
    have hba_pos : 0 < b - a := sub_pos.mpr (hat.trans_le htb)
    have hdiv_lt : |(G b - G a) / (b - a) - g t| ≤ ε / 2 := by
      rw [show (G b - G a) / (b - a) - g t = ((G b - G a) - g t * (b - a)) / (b - a) by
        field_simp [hba_pos.ne'], abs_div, abs_of_pos hba_pos, div_le_iff₀ hba_pos]
      linarith
    linarith
  calc ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (g t))
    _ = ∫⁻ t in Set.Icc (0 : ℝ) 1,
          liminf (fun m : ℕ ↦ ENNReal.ofReal (poissonDiv r (gm m t))) atTop :=
        lintegral_congr_ae (hae_lim.mono fun t ht ↦ ht.liminf_eq.symm)
    _ ≤ liminf (fun m : ℕ ↦
          ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (poissonDiv r (gm m t))) atTop := by
        refine lintegral_liminf_le fun m ↦ ?_
        have hfun_eq : (fun t ↦ ENNReal.ofReal (poissonDiv r (gm m t))) =
            fun t ↦ φExt (gm m t) := funext fun t ↦ hφExt_eq (hgm_nn m t)
        rw [hfun_eq]
        exact hφExt_cont.measurable.comp
          (Finset.measurable_sum _ fun _ _ ↦
            Measurable.indicator measurable_const measurableSet_Ioc)
    _ ≤ ENNReal.ofReal C := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨m, hm⟩ := hb.exists
        exact hm.trans (by rw [hgm_int m]; exact hgrid m)
    _ = ⨆ m : ℕ, gridPoissonRate r m f := ENNReal.ofReal_toReal (ne_top_of_lt hlt)

/-- The Mogulskii–Poisson rate functional is a good rate function on `CadlagUnitInterval`. -/
theorem isGoodRateFunction_mogulskiiPoissonRate {r : ℝ≥0} (hr : 0 < r) :
    IsGoodRateFunction (mogulskiiPoissonRate r) where
  lowerSemicontinuous := by
    have heq : mogulskiiPoissonRate r = fun f ↦ ⨆ m : ℕ, gridPoissonRate r m f :=
      funext (mogulskiiPoissonRate_eq_iSup_grid hr)
    rw [heq]; exact lowerSemicontinuous_iSup fun m : ℕ ↦ lowerSemicontinuous_gridPoissonRate hr m
  isCompact_sublevel α hα := by
    lift α to ℝ≥0 using hα
    have heq_set : {f : CadlagUnitInterval | mogulskiiPoissonRate r f ≤ (α : ℝ≥0∞)} =
        (fun f ↦ ⨆ m : ℕ, gridPoissonRate r m f) ⁻¹' Set.Iic (α : ℝ≥0∞) := by
      ext f; simp [mogulskiiPoissonRate_eq_iSup_grid hr f]
    have hclosed : IsClosed {f : CadlagUnitInterval | mogulskiiPoissonRate r f ≤ (α : ℝ≥0∞)} := by
      rw [heq_set]
      exact (lowerSemicontinuous_iSup fun m : ℕ ↦
        lowerSemicontinuous_gridPoissonRate hr m).isClosed_preimage (α : ℝ≥0∞)
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, hclosed.isComplete⟩
    let C : ℝ := (α : ℝ)
    have hC : 0 ≤ C := α.coe_nonneg
    let M : ℝ := max 2 (8 * C / ε + 1)
    have hM : 0 < M := by positivity
    have hCM : C / M ≤ ε / 8 := by
      rw [div_le_iff₀ hM]
      have hle_M : 8 * C / ε ≤ M :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right (2 : ℝ) (8 * C / ε + 1))
      have := (div_le_iff₀ hε).mp hle_M
      linarith
    let K : ℝ := (r : ℝ) * (Real.exp M - 1) + 1
    have hK : 0 < K := by have := Real.one_le_exp hM.le; positivity
    obtain ⟨m, hm⟩ := exists_nat_gt (8 * K / ε)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm_step : ((m : ℝ) + 1)⁻¹ * ((r : ℝ) * (Real.exp M - 1)) ≤ ε / 8 := by
      have hpos_r : 0 ≤ (r : ℝ) * (Real.exp M - 1) := by
        have := Real.one_le_exp hM.le; positivity
      have hlt : 8 * K / ε < (m : ℝ) + 1 := hm.trans (by linarith)
      have hinv : ((m : ℝ) + 1)⁻¹ < ε / (8 * K) := by
        rw [inv_lt_comm₀ hm_pos (by positivity), inv_div]; exact hlt
      have hmul := mul_lt_mul_of_pos_right hinv (by positivity : 0 < 8 * K)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      nlinarith
    let B : ℝ := (C + (r : ℝ) * (Real.exp M - 1)) / M + 1
    obtain ⟨Q, hQ⟩ := Metric.totallyBounded_iff.mp
      (isCompact_Icc (a := (0 : ℝ)) (b := B)).totallyBounded (ε / 8) (by positivity)
    classical
    let _ : Fintype Q := hQ.1.fintype
    let nets : Finset CadlagUnitInterval :=
      (Finset.univ : Finset (Fin (m + 2) → Q)).image fun w ↦ linOfGrid m fun k ↦ (w k : ℝ)
    refine ⟨(nets : Set CadlagUnitInterval), nets.finite_toSet, fun f hf ↦ ?_⟩
    have hf_le : mogulskiiPoissonRate r f ≤ ENNReal.ofReal C := by simpa [C] using hf
    have hgrid (n : ℕ) : gridPoissonRate r n f ≤ ENNReal.ofReal C :=
      (gridPoissonRate_le_mogulskiiPoissonRate hr n f).trans hf_le
    have hf_cond : f 0 = 0 ∧ Monotone f.toFun := by
      by_contra hnot; have h0 := hgrid 0
      rw [gridPoissonRate_of_not_cond r 0 hnot] at h0
      exact not_lt_of_ge h0 ENNReal.ofReal_lt_top
    have hval_mem (k : Fin (m + 2)) : f (gridPt m k.1) ∈ Set.Icc (0 : ℝ) B := by
      refine ⟨hf_cond.1 ▸ hf_cond.2 (gridPt m k.1).2.1, ?_⟩
      have hb := sublevel_modulus_of_forall_grid_le hr hf_cond hC hgrid hM
        (unitInterval.nonneg' (t := gridPt m k.1))
      rw [hf_cond.1, sub_zero] at hb
      have hexp_nn : 0 ≤ Real.exp M - 1 := sub_nonneg.mpr (Real.one_le_exp hM.le)
      have hle1 : ((gridPt m k.1 : ℝ) - ((0 : unitInterval) : ℝ)) ≤ 1 := by
        rw [Icc.coe_zero, sub_zero]; exact (gridPt m k.1).2.2
      have hdiv :
          (C + ((gridPt m k.1 : ℝ) - ((0 : unitInterval) : ℝ)) * (r : ℝ) * (Real.exp M - 1)) / M ≤
            (C + (r : ℝ) * (Real.exp M - 1)) / M := by
        have hmul_le :
            ((gridPt m k.1 : ℝ) - ((0 : unitInterval) : ℝ)) * (r : ℝ) * (Real.exp M - 1) ≤
              (r : ℝ) * (Real.exp M - 1) := by
          rw [mul_assoc]
          exact mul_le_of_le_one_left (mul_nonneg r.coe_nonneg hexp_nn) hle1
        exact div_le_div_of_nonneg_right (by linarith) hM.le
      linarith
    have hex_w (k : Fin (m + 2)) : ∃ q ∈ Q, dist (f (gridPt m k.1)) q < ε / 8 := by
      simpa [Set.mem_iUnion, Metric.mem_ball] using hQ.2 (hval_mem k)
    choose w hwQ hw_dist using hex_w
    refine Set.mem_iUnion₂.mpr ⟨linOfGrid m w,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun k ↦ ⟨w k, hwQ k⟩, Finset.mem_univ _, rfl⟩), ?_⟩
    rw [Metric.mem_ball]
    have hinc (j : Fin (m + 1)) : f (gridPt m (j.1 + 1)) - f (gridPt m j.1) ≤ ε / 4 := by
      have hgrid_j : gridPt m j.1 ≤ gridPt m (j.1 + 1) := by
        rw [gridPt, gridPt]
        exact monotone_clampUnit (by gcongr; exact Nat.le_succ j.1)
      have hb := sublevel_modulus_of_forall_grid_le hr hf_cond hC hgrid hM hgrid_j
      have hstep : (gridPt m (j.1 + 1) : ℝ) - (gridPt m j.1 : ℝ) = ((m : ℝ) + 1)⁻¹ := by
        rw [gridPt_coe (by omega), gridPt_coe (by omega)]; push_cast; field_simp [hm_pos.ne']; ring
      rw [hstep, add_div] at hb
      have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) (8 * C / ε + 1)]
      have hpos_r : 0 ≤ (r : ℝ) * (Real.exp M - 1) := by
        have := Real.one_le_exp hM.le; positivity
      have hdiv : ((m : ℝ) + 1)⁻¹ * (r : ℝ) * (Real.exp M - 1) / M ≤
          ((m : ℝ) + 1)⁻¹ * ((r : ℝ) * (Real.exp M - 1)) := by
        rw [mul_assoc]; exact div_le_self (by positivity) hM1
      linarith
    have herr (k : Fin (m + 2)) : |f (gridPt m k.1) - w k| ≤ ε / 8 := by
      simpa [Real.dist_eq] using (hw_dist k).le
    have hd := dist_linOfGrid_le hf_cond.2 hinc herr
    linarith

end Papers.arxiv_2512_06325
