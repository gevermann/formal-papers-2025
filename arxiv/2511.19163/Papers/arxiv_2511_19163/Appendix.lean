module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2511_19163.Problem
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Capped-Logarithmic Reformulation and Closed-Form Proximal Mappings

This module formalizes the concrete logarithmic penalty, Cauchy loss, and linear loss profiles
from Section 5 together with the full Appendix analysis of Wanqin Nie, Kai Tu, Minglu Ye, and
Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse nonconvex
optimization models"*, `arXiv:2511.19163v1`, under standard Lean axioms. Specifically, it bridges
`TauCeti.moreauYosidaResolvent` for real-valued objectives to the Euclidean proximal operator,
proves nonemptiness and explicit blockwise and Euclidean boundedness of the global solution sets
for logarithmic group-sparse minimization, establishes exact equivalence of global minimizer sets
under objective capping by `psiCapLog`, and derives the radial, scalar piecewise, and block-product
proximal formulas for the capped logarithmic group penalty.

## Main declarations

- `Papers.arxiv_2511_19163.logPenalty`, `cauchyLoss`, `linearLoss`,
  `isPenaltyPsi_logPenalty`, `isLossPhi_cauchyLoss`, `isLossPhi_linearLoss`,
  `mem_feasibleSet_linearLoss_iff_norm_le`, `mem_moreauYosidaResolvent_coe_iff`:
  concrete Section 5 penalty/loss profiles, verification of `IsPenaltyPsi` and `IsLossPhi`,
  identification of the Euclidean residual-ball constraint with `feasibleSet linearLoss`, and
  real-valued characterization of `TauCeti.moreauYosidaResolvent`.
- `Papers.arxiv_2511_19163.capLogBoundC`, `capLogNu`,
  `nonempty_and_isBounded_logPenalty_minimizers`,
  `nonempty_and_isBounded_linearLoss_minimizers`,
  `nonempty_and_isBounded_cauchyLoss_minimizers`:
  reference objective level `C` at `A^† b`, capping threshold `ν = ε (e^C - 1)`, and nonemptiness
  and explicit blockwise/Euclidean bounds for the global minimizer sets.
- `Papers.arxiv_2511_19163.psiCapLog`, `psiCapLog_eq_min`,
  `minimizers_logPenalty_eq_minimizers_psiCapLog`:
  capped logarithmic scalar penalty and exact equality of global minimizer sets with the uncapped
  logarithmic group-sparse problem.
- `Papers.arxiv_2511_19163.blockCapLog`, `moreauYosidaResolvent_blockCapLog_zero`,
  `moreauYosidaResolvent_blockCapLog_of_ne_zero`, `moreauYosidaResolvent_blockCapLog`:
  radial reduction of the Euclidean proximal operator of `x ↦ ψ^{CapLog}(‖x‖)` to the scalar
  proximal operator at `‖x‖`.
- `Papers.arxiv_2511_19163.fCLog`, `capLogU1`, `capLogU2`,
  `nonempty_moreauYosidaResolvent_logPenalty`, `mem_moreauYosidaResolvent_blockCapLog_ite`,
  `moreauYosidaResolvent_blockCapLog_eq_of_lt`,
  `moreauYosidaResolvent_blockCapLog_eq_singleton_of_gt`,
  `mem_moreauYosidaResolvent_blockCapLog_of_eq`,
  `moreauYosidaResolvent_blockCapLog_eq_of_eq`:
  closed-form two-branch proximal formula via candidate minimizers on `[0, ν]` and `[ν, ∞)`.
- `Papers.arxiv_2511_19163.psiCapLogGroupObj`,
  `mem_moreauYosidaResolvent_groupPenaltyObj_psiCapLog_iff`,
  `mem_moreauYosidaResolvent_psiCapLogGroupObj_iff`:
  separable block-product decomposition of the group capped-logarithmic proximal mapping.

## Source correspondence

- Section 2 proximal operator (`\label{eq:def-prox}`, `main.tex:351-356`):
  `mem_moreauYosidaResolvent_coe_iff`.
- Section 5 concrete models (`\label{problem in experiment}`,
  `main.tex:1352-1362,1516-1522,1580-1585`):
  `logPenalty`, `cauchyLoss`, `linearLoss`, `isPenaltyPsi_logPenalty`, `isLossPhi_cauchyLoss`,
  `isLossPhi_linearLoss`, `mem_feasibleSet_linearLoss_iff_norm_le`.
- Appendix Lemma 1 (`\label{The form capped folded function for our problem}`,
  `main.tex:1793-1805`): `capLogBoundC`, `capLogNu`,
  `nonempty_and_isBounded_logPenalty_minimizers`,
  `nonempty_and_isBounded_linearLoss_minimizers`,
  `nonempty_and_isBounded_cauchyLoss_minimizers`.
- Appendix Remark 5 (`\label{reformulation of prob_numexperiment}`,
  `main.tex:1807-1823`): `psiCapLog`, `psiCapLog_eq_min`,
  `minimizers_logPenalty_eq_minimizers_psiCapLog`.
- Appendix Lemma 2 (`\label{proximal mapping for our problem}`,
  `main.tex:1826-1857`): `blockCapLog`, `moreauYosidaResolvent_blockCapLog_zero`,
  `moreauYosidaResolvent_blockCapLog_of_ne_zero`, `moreauYosidaResolvent_blockCapLog`.
- Appendix Lemma 3 (`\label{the form when xneq0}`, `main.tex:1861-1888`):
  `fCLog`, `capLogU1`, `capLogU2`, `nonempty_moreauYosidaResolvent_logPenalty`,
  `mem_moreauYosidaResolvent_blockCapLog_ite`, `moreauYosidaResolvent_blockCapLog_eq_of_lt`,
  `moreauYosidaResolvent_blockCapLog_eq_singleton_of_gt`,
  `mem_moreauYosidaResolvent_blockCapLog_of_eq`,
  `moreauYosidaResolvent_blockCapLog_eq_of_eq`.
- Appendix Remark 6 (`main.tex:1890-1909`): `psiCapLogGroupObj`,
  `mem_moreauYosidaResolvent_groupPenaltyObj_psiCapLog_iff`,
  `mem_moreauYosidaResolvent_psiCapLogGroupObj_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace NNReal

noncomputable section

/-! ### Concrete penalty and loss profiles and real Moreau–Yosida resolvent bridge -/

/-- Logarithmic sparsity penalty `t ↦ log(1 + |t| / ε)` with scale parameter `ε`. -/
def logPenalty (ε t : ℝ) : ℝ :=
  Real.log (1 + |t| / ε)

theorem logPenalty_def (ε t : ℝ) :
    logPenalty ε t = Real.log (1 + |t| / ε) := by
  rfl

@[simp]
theorem logPenalty_zero_right (ε : ℝ) :
    logPenalty ε 0 = 0 := by
  simp [logPenalty_def]

@[simp]
theorem logPenalty_neg (ε t : ℝ) :
    logPenalty ε (-t) = logPenalty ε t := by
  simp [logPenalty_def]

/-- For `t ≥ 0`, `logPenalty ε t` simplifies to `log(1 + t / ε)`. -/
theorem logPenalty_of_nonneg {ε t : ℝ} (ht : 0 ≤ t) :
    logPenalty ε t = Real.log (1 + t / ε) := by
  rw [logPenalty_def, abs_of_nonneg ht]

/-- Nonnegativity of `logPenalty ε` on all of `ℝ` when `ε > 0`. -/
theorem logPenalty_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ logPenalty ε t := by
  rw [logPenalty_def]
  exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (abs_nonneg t) hε.le))

/-- Global continuity of `logPenalty ε` on `ℝ` when `ε > 0`. -/
theorem continuous_logPenalty {ε : ℝ} (hε : 0 < ε) :
    Continuous (logPenalty ε) := by
  have hinner : Continuous (fun t : ℝ ↦ 1 + |t| / ε) :=
    continuous_const.add (continuous_abs.div_const ε)
  exact hinner.log fun t ↦ (by positivity : (0 : ℝ) < 1 + |t| / ε).ne'

private lemma hasDerivAt_logPenalty_of_pos {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (logPenalty ε) ((ε + t)⁻¹) t := by
  have haff : HasDerivAt (fun u : ℝ ↦ 1 + u / ε) (0 + 1 / ε) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const ε)
  have hpos : 0 < 1 + t / ε := by positivity
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u / ε))
      ((1 + t / ε)⁻¹ * (0 + 1 / ε)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp t haff
  have hderiv_eq : (1 + t / ε)⁻¹ * (0 + 1 / ε) = (ε + t)⁻¹ := by
    have hεt : ε + t ≠ 0 := by positivity
    field_simp [hε.ne', hεt]
    ring
  rw [hderiv_eq] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact logPenalty_of_nonneg (le_of_lt hu)

/-- For `ε > 0`, `logPenalty ε` satisfies the concave penalty assumptions `IsPenaltyPsi`. -/
theorem isPenaltyPsi_logPenalty {ε : ℝ} (hε : 0 < ε) :
    IsPenaltyPsi (logPenalty ε) := by
  rw [isPenaltyPsi_iff]
  refine ⟨(continuous_logPenalty hε).continuousOn, ?_, logPenalty_zero_right ε, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx' : 1 + x / ε ∈ Set.Ioi (0 : ℝ) := by
      have hx0 : 0 ≤ x := hx; exact Set.mem_Ioi.mpr (by positivity)
    have hy' : 1 + y / ε ∈ Set.Ioi (0 : ℝ) := by
      have hy0 : 0 ≤ y := hy; exact Set.mem_Ioi.mpr (by positivity)
    have hxy' : 1 + x / ε ≠ 1 + y / ε := by
      intro heq
      apply hxy
      have hdiv : x / ε = y / ε := by linarith
      exact (div_left_inj₀ hε.ne').mp hdiv
    have hcomb : a • x + b • y ∈ Set.Ici (0 : ℝ) := (convex_Ici 0) hx hy ha.le hb.le hab
    rw [logPenalty_of_nonneg hx, logPenalty_of_nonneg hy, logPenalty_of_nonneg hcomb]
    have hsc := strictConcaveOn_log_Ioi.2 hx' hy' hxy' ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    have hlin : a * (1 + x / ε) + b * (1 + y / ε) = 1 + (a * x + b * y) / ε := by
      calc
        a * (1 + x / ε) + b * (1 + y / ε) = (a + b) + (a * x + b * y) / ε := by ring
        _ = 1 + (a * x + b * y) / ε := by rw [hab]
    rwa [hlin] at hsc
  · have hlin : Tendsto (fun t : ℝ ↦ 1 + t / ε) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hε)
    refine (Real.tendsto_log_atTop.comp hlin).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (logPenalty_of_nonneg ht).symm
  · exact fun t ht ↦ (hasDerivAt_logPenalty_of_pos hε ht).differentiableAt
  · intro t ht
    rw [(hasDerivAt_logPenalty_of_pos hε ht).deriv]
    positivity
  · refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦ (ε + t)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by simpa using hε.ne')
    have hlim : Tendsto (fun t : ℝ ↦ (ε + t)⁻¹) (𝓝[>] 0) (𝓝 (ε⁻¹)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hasDerivAt_logPenalty_of_pos hε ht).deriv).symm

/-- Cauchy residual loss profile `t ↦ log(1 + t / δ^2)` with scale parameter `δ`. -/
def cauchyLoss (δ t : ℝ) : ℝ :=
  Real.log (1 + t / δ ^ 2)

theorem cauchyLoss_def (δ t : ℝ) :
    cauchyLoss δ t = Real.log (1 + t / δ ^ 2) := by
  rfl

@[simp]
theorem cauchyLoss_zero_right (δ : ℝ) :
    cauchyLoss δ 0 = 0 := by
  simp [cauchyLoss_def]

/-- On `[0, ∞)`, `cauchyLoss δ` coincides with `logPenalty (δ^2)`. -/
theorem cauchyLoss_eq_logPenalty_of_nonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    cauchyLoss δ t = logPenalty (δ ^ 2) t := by
  rw [cauchyLoss_def, logPenalty_of_nonneg ht]

/-- For `δ ≠ 0`, `cauchyLoss δ` satisfies the concave loss assumptions `IsLossPhi`. -/
theorem isLossPhi_cauchyLoss_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) :
    IsLossPhi (cauchyLoss δ) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hlog : IsLossPhi (logPenalty (δ ^ 2)) := (isPenaltyPsi_logPenalty hδ2).isLossPhi
  rw [isLossPhi_iff] at hlog ⊢
  obtain ⟨hcont, hconc, _, hdiff, hderiv_nonneg, l, hl_pos, hl_lim⟩ := hlog
  have heq_Ici : Set.EqOn (logPenalty (δ ^ 2)) (cauchyLoss δ) (Set.Ici 0) :=
    fun t ht ↦ (cauchyLoss_eq_logPenalty_of_nonneg δ ht).symm
  have hev : ∀ {t : ℝ}, 0 < t → cauchyLoss δ =ᶠ[𝓝 t] logPenalty (δ ^ 2) := by
    intro t ht
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact cauchyLoss_eq_logPenalty_of_nonneg δ (le_of_lt hu)
  refine ⟨hcont.congr heq_Ici.symm, ?_, cauchyLoss_zero_right δ,
    fun t ht ↦ (hdiff t ht).congr_of_eventuallyEq (hev ht),
    fun t ht ↦ (hev ht).deriv_eq.symm ▸ hderiv_nonneg t ht,
    ⟨l, hl_pos, hl_lim.congr' ?_⟩⟩
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb : a • x + b • y ∈ Set.Ici (0 : ℝ) := (convex_Ici 0) hx hy ha hb hab
    rw [cauchyLoss_eq_logPenalty_of_nonneg δ hx, cauchyLoss_eq_logPenalty_of_nonneg δ hy,
      cauchyLoss_eq_logPenalty_of_nonneg δ hcomb]
    exact hconc.2 hx hy ha hb hab
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hev ht).deriv_eq.symm

/-- For `δ > 0`, `cauchyLoss δ` satisfies the concave loss assumptions `IsLossPhi`. -/
theorem isLossPhi_cauchyLoss {δ : ℝ} (hδ : 0 < δ) :
    IsLossPhi (cauchyLoss δ) := by
  exact isLossPhi_cauchyLoss_of_ne_zero hδ.ne'

/-- Identity residual loss profile `t ↦ t` giving squared-norm residual constraints. -/
def linearLoss (t : ℝ) : ℝ :=
  t

theorem linearLoss_def :
    linearLoss = fun t : ℝ ↦ t := by
  rfl

@[simp, grind =]
theorem linearLoss_apply (t : ℝ) :
    linearLoss t = t := by
  rfl

/-- The identity profile `linearLoss` satisfies `IsLossPhi`. -/
theorem isLossPhi_linearLoss :
    IsLossPhi linearLoss := by
  rw [isLossPhi_iff]
  have hderiv : deriv linearLoss = fun _ : ℝ ↦ (1 : ℝ) := by
    ext t; exact deriv_id t
  refine ⟨continuous_id.continuousOn, ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩, rfl,
    fun _ _ ↦ differentiableAt_id, fun t _ ↦ by rw [hderiv]; norm_num,
    ⟨1, zero_lt_one, by rw [hderiv]; exact tendsto_const_nhds⟩⟩

/-- Under `linearLoss`, `residualLoss` reduces to the squared Euclidean residual `‖Ax - b‖^2`. -/
theorem residualLoss_linearLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    residualLoss linearLoss A b x = ‖matVecLp A x - b‖ ^ 2 := by
  rw [residualLoss_eq_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- For `σ ≥ 0`, membership in `feasibleSet linearLoss A b σ` is equivalent to `‖Ax - b‖ ≤ √σ`. -/
theorem mem_feasibleSet_linearLoss_iff_norm_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (hσ : 0 ≤ σ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet linearLoss A b σ ↔ ‖matVecLp A x - b‖ ≤ Real.sqrt σ := by
  rw [mem_feasibleSet_iff, residualLoss_linearLoss]
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ
  have hnn : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
  have hnorm : 0 ≤ ‖matVecLp A x - b‖ := norm_nonneg _
  constructor <;> intro h <;> nlinarith

/-- For `σ ≥ 0`, `feasibleSet linearLoss A b σ` equals `{x | ‖Ax - b‖ ≤ √σ}`. -/
theorem feasibleSet_linearLoss_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ) :
    feasibleSet linearLoss A b σ = {x | ‖matVecLp A x - b‖ ≤ Real.sqrt σ} := by
  ext x
  exact mem_feasibleSet_linearLoss_iff_norm_le hσ

/-- Real-valued characterization of `TauCeti.moreauYosidaResolvent` for `f : E → ℝ` and `lam > 0`:
`y` belongs to the Moreau–Yosida resolvent at `x` if and only if `y` globally minimizes
`z ↦ f z + ‖x - z‖^2 / (2 * lam)`. -/
theorem mem_moreauYosidaResolvent_coe_iff {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) {lam : ℝ≥0} (hlam : 0 < lam) (x y : E) :
    y ∈ TauCeti.moreauYosidaResolvent (fun u ↦ (f u : EReal)) lam x ↔
      ∀ z : E, f y + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) ≤ f z + ‖x - z‖ ^ 2 / (2 * (lam : ℝ)) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam x y,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam x z, dist_eq_norm, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-! ### Boundedness and nonemptiness of logarithmic group-sparse solution sets -/

/-- Reference objective level `C = ∑ i, log(1 + ‖(A^† b)_{𝒢_i}‖ / ε)` evaluated at `A^† b`. -/
def capLogBoundC {m n q : ℕ} (ε : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin q, Real.log (1 + ‖groupBlock 𝒢 i (pinvVec A b)‖ / ε)

theorem capLogBoundC_def {m n q : ℕ} (ε : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    capLogBoundC ε 𝒢 A b =
      ∑ i : Fin q, Real.log (1 + ‖groupBlock 𝒢 i (pinvVec A b)‖ / ε) := by
  rfl

/-- `capLogBoundC ε 𝒢 A b` equals `groupPenaltyObj (logPenalty ε) 𝒢 (pinvVec A b)`. -/
theorem capLogBoundC_eq_groupPenaltyObj {m n q : ℕ} (ε : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    capLogBoundC ε 𝒢 A b = groupPenaltyObj (logPenalty ε) 𝒢 (pinvVec A b) := by
  rw [capLogBoundC_def, groupPenaltyObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (logPenalty_of_nonneg (norm_nonneg _)).symm

/-- Nonnegativity of `capLogBoundC ε 𝒢 A b` for `ε > 0`. -/
theorem capLogBoundC_nonneg {m n q : ℕ} {ε : ℝ} (hε : 0 < ε) (𝒢 : Fin q → Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    0 ≤ capLogBoundC ε 𝒢 A b := by
  rw [capLogBoundC_eq_groupPenaltyObj, groupPenaltyObj_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ logPenalty_nonneg hε _

/-- Capping threshold `ν = ε (e^C - 1)` associated with `ε` and objective bound `C`. -/
def capLogNu (ε C : ℝ) : ℝ :=
  ε * (Real.exp C - 1)

theorem capLogNu_def (ε C : ℝ) :
    capLogNu ε C = ε * (Real.exp C - 1) := by
  rfl

/-- Nonnegativity of `capLogNu ε C` when `ε > 0` and `C ≥ 0`. -/
theorem capLogNu_nonneg {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    0 ≤ capLogNu ε C := by
  rw [capLogNu_def]
  exact mul_nonneg hε.le (sub_nonneg.mpr (Real.one_le_exp hC))

private lemma log_one_add_capLogNu_div {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Real.log (1 + capLogNu ε C / ε) = C := by
  rw [capLogNu_def, mul_div_cancel_left₀ _ hε.ne']
  have hexp : 1 + (Real.exp C - 1) = Real.exp C := by ring
  rw [hexp, Real.log_exp]

private lemma log_one_add_div_lt_iff_lt_capLogNu {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (C : ℝ) :
    Real.log (1 + t / ε) < C ↔ t < capLogNu ε C := by
  have hpos : 0 < 1 + t / ε := by positivity
  rw [Real.log_lt_iff_lt_exp hpos, capLogNu_def]
  constructor <;> intro h
  · have hdiv : t / ε < Real.exp C - 1 := by linarith
    have hmul := (div_lt_iff₀ hε).mp hdiv
    linarith
  · have hdiv : t / ε < Real.exp C - 1 := (div_lt_iff₀ hε).mpr (by linarith)
    linarith

private lemma log_one_add_div_le_iff_le_capLogNu {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (C : ℝ) :
    Real.log (1 + t / ε) ≤ C ↔ t ≤ capLogNu ε C := by
  rw [← not_lt, ← not_lt]
  exact not_congr <| by
    have hpos : 0 < 1 + t / ε := by positivity
    rw [Real.lt_log_iff_exp_lt hpos, capLogNu_def]
    constructor <;> intro h
    · have hdiv : Real.exp C - 1 < t / ε := by linarith
      have hmul := (lt_div_iff₀ hε).mp hdiv
      linarith
    · have hdiv : Real.exp C - 1 < t / ε := (lt_div_iff₀ hε).mpr (by linarith)
      linarith

private lemma continuous_sum_univ {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_residualLoss {m n : ℕ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (residualLoss φ A b) := by
  have hfun : residualLoss φ A b =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, φ ((⟪rowVec A i, x⟫_ℝ - b i) ^ 2) := by
    ext x
    exact residualLoss_eq_sum φ A b x
  rw [hfun]
  refine continuous_sum_univ _ fun i ↦ ?_
  have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) :=
    ((continuous_const.inner continuous_id).sub continuous_const).pow 2
  exact hφ.comp_continuous hsq fun x ↦ sq_nonneg _

private lemma continuous_groupPenaltyObj {n q : ℕ} {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Ici 0))
    (𝒢 : Fin q → Finset (Fin n)) :
    Continuous (groupPenaltyObj ψ 𝒢) := by
  have hfun : groupPenaltyObj ψ 𝒢 =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin q, ψ ‖groupBlock 𝒢 i x‖ := by
    ext x
    exact groupPenaltyObj_eq_sum ψ 𝒢 x
  rw [hfun]
  refine continuous_sum_univ _ fun i ↦ ?_
  exact hψ.comp_continuous (continuous_groupBlock 𝒢 i).norm fun x ↦ norm_nonneg _

private lemma isClosed_feasibleSet {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    IsClosed (feasibleSet φ A b σ) := by
  rw [feasibleSet_def]
  exact isClosed_le (continuous_residualLoss hφ.1 A b) continuous_const

private lemma pinvVec_mem_feasibleSet {m n : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 ≤ σ) :
    pinvVec A b ∈ feasibleSet φ A b σ := by
  rw [mem_feasibleSet_iff, residualLoss_def, matVecLp_pinvVec hA b, sub_self, hadamard_zero_left,
    lossPhiSum_def]
  simpa [hφ.2.2.1] using hσ

/-- Any point `x` in the `C`-sublevel set of `groupPenaltyObj (logPenalty ε) 𝒢` satisfies the
blockwise bound `‖groupBlock 𝒢 i x‖ ≤ capLogNu ε C`. -/
theorem norm_groupBlock_le_capLogNu_of_groupPenaltyObj_le {n q : ℕ} {ε C : ℝ} (hε : 0 < ε)
    {𝒢 : Fin q → Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : groupPenaltyObj (logPenalty ε) 𝒢 x ≤ C) (i : Fin q) :
    ‖groupBlock 𝒢 i x‖ ≤ capLogNu ε C := by
  rw [groupPenaltyObj_eq_sum] at hx
  have hi : logPenalty ε ‖groupBlock 𝒢 i x‖ ≤ C :=
    (Finset.single_le_sum (fun j _ ↦ logPenalty_nonneg hε ‖groupBlock 𝒢 j x‖)
      (Finset.mem_univ i)).trans hx
  rw [logPenalty_of_nonneg (norm_nonneg _),
    log_one_add_div_le_iff_le_capLogNu hε (norm_nonneg _)] at hi
  exact hi

/-- Under a group partition `𝒢`, any point `x` in the `C`-sublevel set (`C ≥ 0`) of
`groupPenaltyObj (logPenalty ε) 𝒢` satisfies `‖x‖ ≤ √q * capLogNu ε C`. -/
theorem norm_le_sqrt_mul_capLogNu_of_groupPenaltyObj_le {n q : ℕ} {ε C : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {x : EuclideanSpace ℝ (Fin n)} (hx : groupPenaltyObj (logPenalty ε) 𝒢 x ≤ C) :
    ‖x‖ ≤ Real.sqrt q * capLogNu ε C := by
  have hν : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt q * capLogNu ε C) ^ 2 := by
    rw [← sum_norm_groupBlock_sq_eq h𝒢 x, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    calc
      ∑ i : Fin q, ‖groupBlock 𝒢 i x‖ ^ 2
        ≤ ∑ _i : Fin q, (capLogNu ε C) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbi := norm_groupBlock_le_capLogNu_of_groupPenaltyObj_le hε hx i
          nlinarith [norm_nonneg (groupBlock 𝒢 i x)]
      _ = (q : ℝ) * (capLogNu ε C) ^ 2 := by simp
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg q) hν]

/-- Under `IsLossPhi φ`, full row rank `A.rank = m`, `σ > 0`, `IsGroupPartition 𝒢`, and `ε > 0`,
the global minimizer set of `groupPenaltyObj (logPenalty ε) 𝒢` over `feasibleSet φ A b σ` is
nonempty and bounded, with every minimizer satisfying the blockwise bound
`‖x_{𝒢_i}‖ ≤ capLogNu ε (capLogBoundC ε 𝒢 A b)` and Euclidean bound
`‖x‖ ≤ √q * capLogNu ε (capLogBoundC ε 𝒢 A b)`. -/
theorem nonempty_and_isBounded_logPenalty_minimizers {m n q : ℕ} {φ : ℝ → ℝ} (hφ : IsLossPhi φ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {ε : ℝ} (hε : 0 < ε) :
    let S := {x ∈ feasibleSet φ A b σ |
      IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) (feasibleSet φ A b σ) x}
    let C := capLogBoundC ε 𝒢 A b
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      (∀ x ∈ S, ∀ i : Fin q, ‖groupBlock 𝒢 i x‖ ≤ capLogNu ε C) ∧
      ∀ x ∈ S, ‖x‖ ≤ Real.sqrt q * capLogNu ε C := by
  intro S C
  have hpinv : pinvVec A b ∈ feasibleSet φ A b σ := pinvVec_mem_feasibleSet hφ hA b hσ.le
  have hC_nn : 0 ≤ C := capLogBoundC_nonneg hε 𝒢 A b
  have hC_eq : C = groupPenaltyObj (logPenalty ε) 𝒢 (pinvVec A b) :=
    capLogBoundC_eq_groupPenaltyObj ε 𝒢 A b
  have hsub_of_mem : ∀ x ∈ S, groupPenaltyObj (logPenalty ε) 𝒢 x ≤ C := by
    intro x hx
    rw [hC_eq]
    exact hx.2 hpinv
  have hblock : ∀ x ∈ S, ∀ i : Fin q, ‖groupBlock 𝒢 i x‖ ≤ capLogNu ε C :=
    fun x hx i ↦ norm_groupBlock_le_capLogNu_of_groupPenaltyObj_le hε (hsub_of_mem x hx) i
  have hnorm : ∀ x ∈ S, ‖x‖ ≤ Real.sqrt q * capLogNu ε C :=
    fun x hx ↦ norm_le_sqrt_mul_capLogNu_of_groupPenaltyObj_le hε hC_nn h𝒢 (hsub_of_mem x hx)
  have hS_sub_ball : S ⊆ Metric.closedBall 0 (Real.sqrt q * capLogNu ε C) := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm x hx
  refine ⟨?_, Metric.isBounded_closedBall.subset hS_sub_ball, hblock, hnorm⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    feasibleSet φ A b σ ∩ {x | groupPenaltyObj (logPenalty ε) 𝒢 x ≤ C}
  have hcont_obj : Continuous (groupPenaltyObj (logPenalty ε) 𝒢) :=
    continuous_groupPenaltyObj (isPenaltyPsi_logPenalty hε).1 𝒢
  have hK_closed : IsClosed K :=
    (isClosed_feasibleSet hφ A b σ).inter (isClosed_le hcont_obj continuous_const)
  have hK_sub_ball : K ⊆ Metric.closedBall 0 (Real.sqrt q * capLogNu ε C) := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_le_sqrt_mul_capLogNu_of_groupPenaltyObj_le hε hC_nn h𝒢 hx.2
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hK_closed
      (Metric.isBounded_closedBall.subset hK_sub_ball)
  have hpinv_K : pinvVec A b ∈ K := ⟨hpinv, hC_eq.symm.le⟩
  obtain ⟨xStar, hxStarK, hxStarMin⟩ :=
    hK_compact.exists_isMinOn ⟨pinvVec A b, hpinv_K⟩ hcont_obj.continuousOn
  refine ⟨xStar, hxStarK.1, fun y hy ↦ ?_⟩
  by_cases hyC : groupPenaltyObj (logPenalty ε) 𝒢 y ≤ C
  · exact hxStarMin ⟨hy, hyC⟩
  · have hlt : C < groupPenaltyObj (logPenalty ε) 𝒢 y := not_le.mp hyC
    exact (hxStarMin hpinv_K).trans (hC_eq.symm ▸ hlt.le)

/-- Specialization of nonemptiness and explicit boundedness of logarithmic group-sparse minimizers
to the Euclidean residual-ball constraint `{u | ‖Au - b‖ ≤ √σ}` (`φ = linearLoss`). -/
theorem nonempty_and_isBounded_linearLoss_minimizers {m n q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {ε : ℝ} (hε : 0 < ε) :
    let F := {u : EuclideanSpace ℝ (Fin n) | ‖matVecLp A u - b‖ ≤ Real.sqrt σ}
    let S := {x ∈ F | IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) F x}
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      (∀ x ∈ S, ∀ i : Fin q, ‖groupBlock 𝒢 i x‖ ≤ capLogNu ε (capLogBoundC ε 𝒢 A b)) ∧
      ∀ x ∈ S, ‖x‖ ≤ Real.sqrt q * capLogNu ε (capLogBoundC ε 𝒢 A b) := by
  intro F S
  have hF : F = feasibleSet linearLoss A b σ := (feasibleSet_linearLoss_eq A b hσ.le).symm
  have hS : S = {x ∈ feasibleSet linearLoss A b σ |
      IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) (feasibleSet linearLoss A b σ) x} := by
    simp only [S, hF]
  rw [hS]
  exact nonempty_and_isBounded_logPenalty_minimizers isLossPhi_linearLoss hA b hσ h𝒢 hε

/-- Specialization of nonemptiness and explicit boundedness of logarithmic group-sparse minimizers
to the Cauchy residual loss `φ = cauchyLoss δ` with `δ > 0`. -/
theorem nonempty_and_isBounded_cauchyLoss_minimizers {m n q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) (b : EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ) {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let S := {x ∈ feasibleSet (cauchyLoss δ) A b σ |
      IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) (feasibleSet (cauchyLoss δ) A b σ) x}
    let C := capLogBoundC ε 𝒢 A b
    S.Nonempty ∧
      Bornology.IsBounded S ∧
      (∀ x ∈ S, ∀ i : Fin q, ‖groupBlock 𝒢 i x‖ ≤ capLogNu ε C) ∧
      ∀ x ∈ S, ‖x‖ ≤ Real.sqrt q * capLogNu ε C := by
  exact nonempty_and_isBounded_logPenalty_minimizers (isLossPhi_cauchyLoss hδ) hA b hσ h𝒢 hε

/-! ### Capped logarithmic penalty and equivalence of global minimizer sets -/

/-- Capped logarithmic scalar penalty `ψ^{CapLog}(t)`, equal to `log(1 + |t| / ε)` for
`|t| < capLogNu ε C` and capped at `C` for `|t| ≥ capLogNu ε C`. -/
def psiCapLog (ε C t : ℝ) : ℝ :=
  if |t| < capLogNu ε C then Real.log (1 + |t| / ε) else C

theorem psiCapLog_def (ε C t : ℝ) :
    psiCapLog ε C t = if |t| < capLogNu ε C then Real.log (1 + |t| / ε) else C := by
  rfl

@[simp]
theorem psiCapLog_neg (ε C t : ℝ) :
    psiCapLog ε C (-t) = psiCapLog ε C t := by
  simp [psiCapLog_def]

/-- Representation of `psiCapLog ε C t` as `min (log(1 + |t| / ε)) C` for `ε > 0`. -/
theorem psiCapLog_eq_min {ε : ℝ} (hε : 0 < ε) (C t : ℝ) :
    psiCapLog ε C t = min (Real.log (1 + |t| / ε)) C := by
  rw [psiCapLog_def]
  split_ifs with hlt
  · have hlog : Real.log (1 + |t| / ε) < C :=
      (log_one_add_div_lt_iff_lt_capLogNu hε (abs_nonneg t) C).mpr hlt
    exact (min_eq_left hlog.le).symm
  · have hlog : C ≤ Real.log (1 + |t| / ε) := by
      by_contra hnot
      exact hlt ((log_one_add_div_lt_iff_lt_capLogNu hε (abs_nonneg t) C).mp (not_le.mp hnot))
    exact (min_eq_right hlog).symm

/-- Global continuity of `psiCapLog ε C` on `ℝ` for `ε > 0`. -/
theorem continuous_psiCapLog {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Continuous (psiCapLog ε C) := by
  have hfun : psiCapLog ε C = fun t : ℝ ↦ min (logPenalty ε t) C := by
    ext t
    rw [psiCapLog_eq_min hε, logPenalty_def]
  rw [hfun]
  exact (continuous_logPenalty hε).min continuous_const

/-- Pointwise dominance `psiCapLog ε C t ≤ logPenalty ε t` for `ε > 0`. -/
theorem psiCapLog_le_logPenalty {ε : ℝ} (hε : 0 < ε) (C t : ℝ) :
    psiCapLog ε C t ≤ logPenalty ε t := by
  rw [psiCapLog_eq_min hε, logPenalty_def]
  exact min_le_left _ _

/-- Pointwise nonnegativity of `psiCapLog ε C` when `ε > 0` and `C ≥ 0`. -/
theorem psiCapLog_nonneg {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (t : ℝ) :
    0 ≤ psiCapLog ε C t := by
  rw [psiCapLog_eq_min hε, ← logPenalty_def]
  exact le_min (logPenalty_nonneg hε t) hC

@[simp]
theorem psiCapLog_zero {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    psiCapLog ε C 0 = 0 := by
  rw [psiCapLog_eq_min hε, abs_zero, zero_div, add_zero, Real.log_one, min_eq_left hC]

private lemma psiCapLog_lt_iff {ε : ℝ} (hε : 0 < ε) (C t : ℝ) :
    psiCapLog ε C t < C ↔ |t| < capLogNu ε C := by
  rw [psiCapLog_eq_min hε, min_lt_iff, lt_self_iff_false, or_false]
  exact log_one_add_div_lt_iff_lt_capLogNu hε (abs_nonneg t) C

private lemma groupPenaltyObj_psiCapLog_eq_of_lt {n q : ℕ} {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {𝒢 : Fin q → Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hlt : groupPenaltyObj (psiCapLog ε C) 𝒢 x < C) :
    groupPenaltyObj (psiCapLog ε C) 𝒢 x = groupPenaltyObj (logPenalty ε) 𝒢 x := by
  rw [groupPenaltyObj_eq_sum] at hlt ⊢
  rw [groupPenaltyObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : psiCapLog ε C ‖groupBlock 𝒢 i x‖ ≤ ∑ j : Fin q, psiCapLog ε C ‖groupBlock 𝒢 j x‖ :=
    Finset.single_le_sum (fun j _ ↦ psiCapLog_nonneg hε hC ‖groupBlock 𝒢 j x‖)
      (Finset.mem_univ i)
  have hi_lt : |‖groupBlock 𝒢 i x‖| < capLogNu ε C :=
    (psiCapLog_lt_iff hε C ‖groupBlock 𝒢 i x‖).mp (hi_le.trans_lt hlt)
  rw [psiCapLog_def, ite_eq_left_iff.mpr fun h ↦ absurd hi_lt h, logPenalty_def]

/-- Exact equality of global minimizer sets for the uncapped logarithmic group-sparse objective
`groupPenaltyObj (logPenalty ε) 𝒢` and the capped objective
`groupPenaltyObj (psiCapLog ε (capLogBoundC ε 𝒢 A b)) 𝒢` over `feasibleSet φ A b σ` whenever
`IsLossPhi φ`, `A.rank = m`, `σ > 0`, `b ≠ 0`, `IsGroupPartition 𝒢`, and `ε > 0`. -/
theorem minimizers_logPenalty_eq_minimizers_psiCapLog_of_ne_zero {m n q : ℕ} {φ : ℝ → ℝ}
    (hφ : IsLossPhi φ) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0) {σ : ℝ} (hσ : 0 < σ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) {ε : ℝ} (hε : 0 < ε) :
    let C := capLogBoundC ε 𝒢 A b
    {x ∈ feasibleSet φ A b σ |
      IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) (feasibleSet φ A b σ) x} =
    {x ∈ feasibleSet φ A b σ |
      IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) (feasibleSet φ A b σ) x} := by
  intro C
  have hC_nn : 0 ≤ C := capLogBoundC_nonneg hε 𝒢 A b
  have hpinv_ne : pinvVec A b ≠ 0 := by
    intro h0
    apply hb
    rw [← matVecLp_pinvVec hA b, h0, map_zero]
  have hex_block : ∃ i₀ : Fin q, groupBlock 𝒢 i₀ (pinvVec A b) ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hpinv_ne ((eq_zero_iff_forall_groupBlock_eq_zero h𝒢).mpr hnot)
  obtain ⟨i₀, hi₀⟩ := hex_block
  have hray_cont : Continuous (fun t : ℝ ↦ residualLoss φ A b ((1 - t) • pinvVec A b)) :=
    (continuous_residualLoss hφ.1 A b).comp
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hray_zero : residualLoss φ A b (((1 : ℝ) - 0) • pinvVec A b) = 0 := by
    rw [sub_zero, one_smul, residualLoss_def, matVecLp_pinvVec hA b, sub_self, hadamard_zero_left,
      lossPhiSum_def]
    simp [hφ.2.2.1]
  have hnhds : {t : ℝ | residualLoss φ A b ((1 - t) • pinvVec A b) < σ} ∈ 𝓝 (0 : ℝ) := by
    have hmem : Set.Iio σ ∈ 𝓝 (residualLoss φ A b (((1 : ℝ) - 0) • pinvVec A b)) := by
      rw [hray_zero]
      exact Iio_mem_nhds hσ
    exact (hray_cont.continuousAt (x := 0)).preimage_mem_nhds hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have ht₀_lt_one : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  let xt : EuclideanSpace ℝ (Fin n) := (1 - t₀) • pinvVec A b
  have hxt_feas : xt ∈ feasibleSet φ A b σ :=
    mem_feasibleSet_iff.mpr (le_of_lt (hball ht₀_ball))
  have hxt_lt_C : groupPenaltyObj (logPenalty ε) 𝒢 xt < C := by
    change groupPenaltyObj (logPenalty ε) 𝒢 xt < capLogBoundC ε 𝒢 A b
    rw [capLogBoundC_eq_groupPenaltyObj, groupPenaltyObj_eq_sum, groupPenaltyObj_eq_sum]
    have h1t_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt_one
    have h1t_lt : 1 - t₀ < 1 := sub_lt_self 1 ht₀_pos
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · rw [groupBlock_smul, norm_smul, Real.norm_of_nonneg h1t_pos.le]
      exact (isPenaltyPsi_logPenalty hε).isLossPhi.monotoneOn
        (mul_nonneg h1t_pos.le (norm_nonneg _)) (norm_nonneg _)
        (mul_le_of_le_one_left (norm_nonneg _) h1t_lt.le)
    · rw [groupBlock_smul, norm_smul, Real.norm_of_nonneg h1t_pos.le]
      have hnorm_pos : 0 < ‖groupBlock 𝒢 i₀ (pinvVec A b)‖ := norm_pos_iff.mpr hi₀
      exact (isPenaltyPsi_logPenalty hε).strictMonoOn
        (mul_nonneg h1t_pos.le hnorm_pos.le) hnorm_pos.le (by nlinarith)
  have hcap_le_log : ∀ z : EuclideanSpace ℝ (Fin n),
      groupPenaltyObj (psiCapLog ε C) 𝒢 z ≤ groupPenaltyObj (logPenalty ε) 𝒢 z := by
    intro z
    rw [groupPenaltyObj_eq_sum, groupPenaltyObj_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ psiCapLog_le_logPenalty hε C _
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_feas, hx_min⟩
    have hx_lt_C : groupPenaltyObj (psiCapLog ε C) 𝒢 x < C :=
      ((hcap_le_log x).trans (hx_min hxt_feas)).trans_lt hxt_lt_C
    have hx_eq := groupPenaltyObj_psiCapLog_eq_of_lt hε hC_nn hx_lt_C
    refine ⟨hx_feas, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    by_cases hy_lt : groupPenaltyObj (psiCapLog ε C) 𝒢 y < C
    · rw [hx_eq, groupPenaltyObj_psiCapLog_eq_of_lt hε hC_nn hy_lt]
      exact hx_min hy
    · exact hx_lt_C.le.trans (not_lt.mp hy_lt)
  · rintro ⟨hx_feas, hx_min⟩
    have hx_lt_C : groupPenaltyObj (psiCapLog ε C) 𝒢 x < C :=
      ((hx_min hxt_feas).trans (hcap_le_log xt)).trans_lt hxt_lt_C
    have hx_eq := groupPenaltyObj_psiCapLog_eq_of_lt hε hC_nn hx_lt_C
    refine ⟨hx_feas, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [← hx_eq]
    exact (hx_min hy).trans (hcap_le_log y)

/-- Under `IsModelAssumption (logPenalty ε) φ A b σ`, `IsGroupPartition 𝒢`, and `ε > 0`, the
global minimizer sets of `groupPenaltyObj (logPenalty ε) 𝒢` and
`groupPenaltyObj (psiCapLog ε (capLogBoundC ε 𝒢 A b)) 𝒢` on `feasibleSet φ A b σ` coincide. -/
theorem minimizers_logPenalty_eq_minimizers_psiCapLog {m n q : ℕ} {ε : ℝ} {φ : ℝ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption (logPenalty ε) φ A b σ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) (hε : 0 < ε) :
    let C := capLogBoundC ε 𝒢 A b
    {x ∈ feasibleSet φ A b σ |
      IsMinOn (groupPenaltyObj (logPenalty ε) 𝒢) (feasibleSet φ A b σ) x} =
    {x ∈ feasibleSet φ A b σ |
      IsMinOn (groupPenaltyObj (psiCapLog ε C) 𝒢) (feasibleSet φ A b σ) x} := by
  exact minimizers_logPenalty_eq_minimizers_psiCapLog_of_ne_zero
    h.2.1 h.2.2.1 h.b_ne_zero h.2.2.2.1 h𝒢 hε

/-! ### Radial reduction of the capped-logarithmic block proximal operator -/

/-- Radially capped logarithmic block penalty `x ↦ psiCapLog ε C ‖x‖` on `EuclideanSpace ℝ ι`. -/
def blockCapLog {ι : Type*} [Fintype ι] (ε C : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  psiCapLog ε C ‖x‖

theorem blockCapLog_def {ι : Type*} [Fintype ι] (ε C : ℝ) (x : EuclideanSpace ℝ ι) :
    blockCapLog ε C x = psiCapLog ε C ‖x‖ := by
  rfl

@[simp]
theorem blockCapLog_zero {ι : Type*} [Fintype ι] {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    blockCapLog ε C (0 : EuclideanSpace ℝ ι) = 0 := by
  rw [blockCapLog_def, norm_zero, psiCapLog_zero hε hC]

/-- Nonnegativity of `blockCapLog ε C` when `ε > 0` and `C ≥ 0`. -/
theorem blockCapLog_nonneg {ι : Type*} [Fintype ι] {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ blockCapLog ε C x := by
  rw [blockCapLog_def]
  exact psiCapLog_nonneg hε hC ‖x‖

/-- At `x = 0`, the Moreau–Yosida resolvent of `blockCapLog ε C` (`ε > 0`, `C ≥ 0`, `lam > 0`) is
the singleton `{0}`. -/
theorem moreauYosidaResolvent_blockCapLog_zero {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam 0 = {0} := by
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  ext y
  rw [mem_moreauYosidaResolvent_coe_iff _ hlam, Set.mem_singleton_iff]
  constructor
  · intro hy
    have h0 := hy 0
    rw [blockCapLog_zero hε hC, sub_self, norm_zero, zero_sub, norm_neg] at h0
    have hdiv_le : ‖y‖ ^ 2 / (2 * (lam : ℝ)) ≤ 0 := by
      have : 0 ^ 2 / (2 * (lam : ℝ)) = 0 := by ring
      linarith [blockCapLog_nonneg hε hC y]
    have hsq_le : ‖y‖ ^ 2 ≤ 0 := by linarith [(div_le_iff₀ h2lam).mp hdiv_le]
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y‖])
  · rintro rfl z
    rw [blockCapLog_zero hε hC, sub_self, norm_zero]
    have hdiv_nn : 0 ≤ ‖(0 : EuclideanSpace ℝ ι) - z‖ ^ 2 / (2 * (lam : ℝ)) := by positivity
    have hzero : (0 : ℝ) + 0 ^ 2 / (2 * (lam : ℝ)) = 0 := by ring
    linarith [blockCapLog_nonneg hε hC z]

private lemma nonneg_of_mem_moreauYosidaResolvent_even {g : ℝ → ℝ}
    (heven : ∀ u : ℝ, g (-u) = g u) {lam : ℝ≥0} (hlam : 0 < lam) {t ω : ℝ} (ht : 0 < t)
    (hω : ω ∈ TauCeti.moreauYosidaResolvent (fun u : ℝ ↦ (g u : EReal)) lam t) :
    0 ≤ ω := by
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  by_contra hneg
  have hω_lt : ω < 0 := not_le.mp hneg
  have hineq := (mem_moreauYosidaResolvent_coe_iff g hlam t ω).mp hω (-ω)
  rw [heven ω, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hineq
  have hdiv : (t - -ω) ^ 2 / (2 * (lam : ℝ)) < (t - ω) ^ 2 / (2 * (lam : ℝ)) :=
    div_lt_div_of_pos_right (by nlinarith) h2lam
  linarith

/-- For `x ≠ 0` and `lam > 0`, the Moreau–Yosida resolvent of `blockCapLog ε C` at `x` equals the
radial rescaling `(fun ω ↦ (ω / ‖x‖) • x)` of the scalar resolvent of `psiCapLog ε C` at `‖x‖`. -/
theorem moreauYosidaResolvent_blockCapLog_of_ne_zero {ι : Type*} [Fintype ι]
    (ε C : ℝ) {lam : ℝ≥0} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x =
    (fun ω : ℝ ↦ (ω / ‖x‖) • x) ''
      TauCeti.moreauYosidaResolvent (fun ω : ℝ ↦ (psiCapLog ε C ω : EReal)) lam ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  have hradial_norm : ∀ r : ℝ, 0 ≤ r → ‖(r / ‖x‖) • x‖ = r := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hx_pos.le), div_mul_cancel₀ r hx_pos.ne']
  have hradial_sub_sq : ∀ r : ℝ, ‖x - (r / ‖x‖) • x‖ ^ 2 = (‖x‖ - r) ^ 2 := fun r ↦ by
    have hsub : x - (r / ‖x‖) • x = (1 - r / ‖x‖) • x := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hx_pos.ne']
  have hcs_sq : ∀ z : EuclideanSpace ℝ ι, (‖x‖ - ‖z‖) ^ 2 ≤ ‖x - z‖ ^ 2 := fun z ↦ by
    rw [norm_sub_sq_real]; nlinarith [real_inner_le_norm x z]
  ext y
  rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
  constructor
  · intro hy
    let y' : EuclideanSpace ℝ ι := (‖y‖ / ‖x‖) • x
    have hy'_norm : ‖y'‖ = ‖y‖ := hradial_norm ‖y‖ (norm_nonneg y)
    have hineq_y' := hy y'
    rw [blockCapLog_def, blockCapLog_def, hy'_norm, hradial_sub_sq ‖y‖] at hineq_y'
    have hsq_le : ‖x - y‖ ^ 2 ≤ (‖x‖ - ‖y‖) ^ 2 :=
      (div_le_div_iff_of_pos_right h2lam).mp (by linarith)
    have hsq_eq : ‖x - y‖ ^ 2 = (‖x‖ - ‖y‖) ^ 2 := le_antisymm hsq_le (hcs_sq y)
    have hinner_eq : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ := by have := norm_sub_sq_real x y; linarith
    have hy_eq : y = y' := by
      have hdiff0 : ‖y - y'‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hy'_norm, real_inner_smul_right, real_inner_comm x y, hinner_eq]
        field_simp [hx_pos.ne']; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y - y'‖]))
    refine ⟨‖y‖, ?_, hy_eq.symm⟩
    rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
    intro ω
    let z : EuclideanSpace ℝ ι := (|ω| / ‖x‖) • x
    have hz_psi : blockCapLog ε C z = psiCapLog ε C ω := by
      rw [blockCapLog_def, hradial_norm |ω| (abs_nonneg ω), psiCapLog_def, psiCapLog_def, abs_abs]
    have habs_sq : (‖x‖ - |ω|) ^ 2 ≤ ‖‖x‖ - ω‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [le_abs_self ω, sq_abs ω, hx_pos]
    have hineq_z := hy z
    rw [blockCapLog_def, hsq_eq, hz_psi, hradial_sub_sq |ω|] at hineq_z
    rw [Real.norm_eq_abs, sq_abs]
    exact hineq_z.trans (add_le_add_right (div_le_div_of_nonneg_right habs_sq h2lam.le) _)
  · rintro ⟨ω, hω, rfl⟩
    have hω_nn := nonneg_of_mem_moreauYosidaResolvent_even (psiCapLog_neg ε C) hlam hx_pos hω
    have hω_min := (mem_moreauYosidaResolvent_coe_iff _ hlam ‖x‖ ω).mp hω
    intro z
    rw [blockCapLog_def, blockCapLog_def, hradial_norm ω hω_nn, hradial_sub_sq ω]
    have hz_min := hω_min ‖z‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hz_min
    exact hz_min.trans (add_le_add_right (div_le_div_of_nonneg_right (hcs_sq z) h2lam.le) _)

/-- Combined radial formula for the Moreau–Yosida resolvent of `blockCapLog ε C` at any
`x : EuclideanSpace ℝ ι` when `ε > 0`, `C ≥ 0`, and `lam > 0`. -/
theorem moreauYosidaResolvent_blockCapLog {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x =
    if x = 0 then {0}
    else (fun ω : ℝ ↦ (ω / ‖x‖) • x) ''
      TauCeti.moreauYosidaResolvent (fun ω : ℝ ↦ (psiCapLog ε C ω : EReal)) lam ‖x‖ := by
  split_ifs with hx
  · subst hx; exact moreauYosidaResolvent_blockCapLog_zero hε hC hlam
  · exact moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx

/-! ### Closed-form piecewise scalar and Euclidean proximal formulas -/

/-- Scalar radial objective `f^{C-log}(u)`, equal to
`(1 / 2) * (u - normX)^2 + lam * log(1 + u / ε)` for `u < capLogNu ε C` and
`(1 / 2) * (u - normX)^2 + lam * C` otherwise. -/
def fCLog (ε C lam normX u : ℝ) : ℝ :=
  if u < capLogNu ε C then
    (1 / 2) * (u - normX) ^ 2 + lam * Real.log (1 + u / ε)
  else
    (1 / 2) * (u - normX) ^ 2 + lam * C

theorem fCLog_def (ε C lam normX u : ℝ) :
    fCLog ε C lam normX u =
      if u < capLogNu ε C then
        (1 / 2) * (u - normX) ^ 2 + lam * Real.log (1 + u / ε)
      else
        (1 / 2) * (u - normX) ^ 2 + lam * C := by
  rfl

/-- For `u ≥ 0`, `fCLog ε C lam normX u = (1 / 2) * (u - normX)^2 + lam * psiCapLog ε C u`. -/
theorem fCLog_eq_of_nonneg (ε C lam normX : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    fCLog ε C lam normX u = (1 / 2) * (u - normX) ^ 2 + lam * psiCapLog ε C u := by
  rw [fCLog_def, psiCapLog_def, abs_of_nonneg hu]
  split_ifs <;> rfl

private lemma fCLog_eq_uncapped_on_Icc {ε C : ℝ} (hε : 0 < ε) (lam normX : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 (capLogNu ε C)) :
    fCLog ε C lam normX u = (1 / 2) * (u - normX) ^ 2 + lam * logPenalty ε u := by
  rw [fCLog_def, logPenalty_of_nonneg hu.1]
  split_ifs with hlt
  · rfl
  · rw [le_antisymm hu.2 (not_lt.mp hlt), log_one_add_capLogNu_div hε C]

private lemma psiCapLog_penalized_le_iff_fCLog_le {ε C normX : ℝ} {lam : ℝ≥0} (hlam : 0 < lam)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    psiCapLog ε C u + ‖normX - u‖ ^ 2 / (2 * (lam : ℝ)) ≤
      psiCapLog ε C v + ‖normX - v‖ ^ 2 / (2 * (lam : ℝ)) ↔
      fCLog ε C (lam : ℝ) normX u ≤ fCLog ε C (lam : ℝ) normX v := by
  have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  rw [fCLog_eq_of_nonneg ε C (lam : ℝ) normX hu, fCLog_eq_of_nonneg ε C (lam : ℝ) normX hv,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hid : ∀ w : ℝ, (1 / 2) * (w - normX) ^ 2 + (lam : ℝ) * psiCapLog ε C w =
      (lam : ℝ) * (psiCapLog ε C w + (normX - w) ^ 2 / (2 * (lam : ℝ))) := fun w ↦ by
    field_simp [hlam_pos.ne']; ring
  rw [hid u, hid v, mul_le_mul_iff_right₀ hlam_pos]

/-- Candidate minimizer `u₁* = min(max(w, 0), capLogNu ε C)` on `[0, capLogNu ε C]`. -/
def capLogU1 (ε C w : ℝ) : ℝ :=
  min (max w 0) (capLogNu ε C)

theorem capLogU1_def (ε C w : ℝ) :
    capLogU1 ε C w = min (max w 0) (capLogNu ε C) := by
  rfl

/-- Candidate minimizer `u₂*(t) = max(t, capLogNu ε C)` on `[capLogNu ε C, ∞)`. -/
def capLogU2 (ε C t : ℝ) : ℝ :=
  max t (capLogNu ε C)

theorem capLogU2_def (ε C t : ℝ) :
    capLogU2 ε C t = max t (capLogNu ε C) := by
  rfl

/-- For `ε > 0`, `lam > 0`, and any `t : ℝ`, the Moreau–Yosida resolvent of `logPenalty ε` at `t`
is nonempty. -/
theorem nonempty_moreauYosidaResolvent_logPenalty {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ≥0} (hlam : 0 < lam) (t : ℝ) :
    (TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t).Nonempty := by
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  let h : ℝ → ℝ := fun s ↦ logPenalty ε s + ‖t - s‖ ^ 2 / (2 * (lam : ℝ))
  have hcont : Continuous h :=
    (continuous_logPenalty hε).add (((continuous_const.sub continuous_id).norm.pow 2).div_const _)
  let R : ℝ := Real.sqrt (2 * (lam : ℝ) * logPenalty ε t)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 2 * (lam : ℝ) * logPenalty ε t :=
    Real.sq_sqrt (mul_nonneg h2lam.le (logPenalty_nonneg hε t))
  have ht_mem : t ∈ Metric.closedBall t R := Metric.mem_closedBall_self hR_nn
  obtain ⟨w, _, hw_min⟩ := (isCompact_closedBall t R).exists_isMinOn ⟨t, ht_mem⟩ hcont.continuousOn
  refine ⟨w, (mem_moreauYosidaResolvent_coe_iff _ hlam t w).mpr fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall t R
  · exact hw_min hz
  · have hdist : R < ‖t - z‖ := by
      rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hz; exact hz
    have hsq_lt : R ^ 2 < ‖t - z‖ ^ 2 := by nlinarith
    have hdiv_lt : logPenalty ε t < ‖t - z‖ ^ 2 / (2 * (lam : ℝ)) := by
      rw [lt_div_iff₀ h2lam, mul_comm, ← hR_sq]; exact hsq_lt
    have hht : h t = logPenalty ε t := by simp [h]
    have hlt_z : h t < h z := by
      rw [hht]; change logPenalty ε t < logPenalty ε z + ‖t - z‖ ^ 2 / (2 * (lam : ℝ))
      linarith [logPenalty_nonneg hε z]
    exact (hw_min ht_mem).trans hlt_z.le

/-- For `ε > 0`, `lam > 0`, and `t ≥ 0`, every `w` in the Moreau–Yosida resolvent of `logPenalty ε`
at `t` lies in `[0, t]`. -/
theorem mem_Icc_of_mem_moreauYosidaResolvent_logPenalty {ε : ℝ} (hε : 0 < ε)
    {lam : ℝ≥0} (hlam : 0 < lam) {t w : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t) :
    w ∈ Set.Icc 0 t := by
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  have hw_min := (mem_moreauYosidaResolvent_coe_iff _ hlam t w).mp hw
  refine ⟨?_, ?_⟩
  · by_contra hneg
    have hw_lt : w < 0 := not_le.mp hneg
    have h0 := hw_min 0
    rw [logPenalty_zero_right, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h0
    have hdiv : t ^ 2 / (2 * (lam : ℝ)) < (t - w) ^ 2 / (2 * (lam : ℝ)) :=
      div_lt_div_of_pos_right (by nlinarith) h2lam
    linarith [logPenalty_nonneg hε w]
  · by_contra hgt
    have ht_lt : t < w := not_le.mp hgt
    have h_t := hw_min t
    rw [sub_self, norm_zero, Real.norm_eq_abs, sq_abs] at h_t
    have hmono := (isPenaltyPsi_logPenalty hε).isLossPhi.monotoneOn ht (ht.trans ht_lt.le) ht_lt.le
    have hdiv_pos : 0 < (t - w) ^ 2 / (2 * (lam : ℝ)) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht_lt.ne)) h2lam
    have hzero : 0 ^ 2 / (2 * (lam : ℝ)) = 0 := by ring
    linarith

private lemma uncapped_quad_le_of_mem_resolvent_logPenalty {lam : ℝ≥0} (hlam : 0 < lam)
    {ε t w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (u : ℝ) :
    (1 / 2) * (w - t) ^ 2 + (lam : ℝ) * logPenalty ε w ≤
      (1 / 2) * (u - t) ^ 2 + (lam : ℝ) * logPenalty ε u := by
  have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hmin := (mem_moreauYosidaResolvent_coe_iff _ hlam t w).mp hw u
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin hlam_pos.le
  have hid : ∀ s : ℝ, (lam : ℝ) * (logPenalty ε s + (t - s) ^ 2 / (2 * (lam : ℝ))) =
      (1 / 2) * (s - t) ^ 2 + (lam : ℝ) * logPenalty ε s := fun s ↦ by
    field_simp [hlam_pos.ne']; ring
  rwa [hid w, hid u] at hmul

/-- When `w ∈ moreauYosidaResolvent (logPenalty ε) lam t` (`t ≥ 0`, `ε > 0`, `lam > 0`) satisfies
`w ≤ capLogNu ε C`, `capLogU1 ε C w` minimizes `fCLog ε C (lam : ℝ) t` on `[0, capLogNu ε C]`. -/
theorem isMinOn_fCLog_Icc_capLogU1 {ε C : ℝ} (hε : 0 < ε) {lam : ℝ≥0} (hlam : 0 < lam)
    {t w : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (hw_le : w ≤ capLogNu ε C) :
    IsMinOn (fCLog ε C (lam : ℝ) t) (Set.Icc 0 (capLogNu ε C)) (capLogU1 ε C w) := by
  have hw_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam ht hw
  have hu1_eq : capLogU1 ε C w = w := by
    rw [capLogU1_def, max_eq_left hw_Icc.1, min_eq_left hw_le]
  rw [isMinOn_iff]
  intro u hu
  rw [hu1_eq, fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t ⟨hw_Icc.1, hw_le⟩,
    fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t hu]
  exact uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw u

/-- On `[capLogNu ε C, ∞)`, `capLogU2 ε C t` is the unique global minimizer of `fCLog ε C lam t`,
with strict inequality `fCLog ε C lam t (capLogU2 ε C t) < fCLog ε C lam t u` whenever
`u ≠ capLogU2 ε C t`. -/
theorem isMinOn_fCLog_Ici_capLogU2 (ε C lam t : ℝ) :
    IsMinOn (fCLog ε C lam t) (Set.Ici (capLogNu ε C)) (capLogU2 ε C t) ∧
      ∀ u ∈ Set.Ici (capLogNu ε C), u ≠ capLogU2 ε C t →
        fCLog ε C lam t (capLogU2 ε C t) < fCLog ε C lam t u := by
  have hu2_ge : capLogNu ε C ≤ capLogU2 ε C t := le_max_right t _
  have hf_ge : ∀ v : ℝ, capLogNu ε C ≤ v →
      fCLog ε C lam t v = (1 / 2) * (v - t) ^ 2 + lam * C := fun v hv ↦ by
    rw [fCLog_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hv)]
  have hstrict : ∀ u ∈ Set.Ici (capLogNu ε C), u ≠ capLogU2 ε C t →
      fCLog ε C lam t (capLogU2 ε C t) < fCLog ε C lam t u := by
    intro u hu hne
    have hu_ge : capLogNu ε C ≤ u := hu
    rw [hf_ge _ hu2_ge, hf_ge u hu_ge]
    by_cases ht : t ≤ capLogNu ε C
    · rw [capLogU2_def, max_eq_right ht] at hne ⊢
      have hlt : capLogNu ε C < u := lt_of_le_of_ne hu_ge hne.symm
      nlinarith
    · rw [capLogU2_def, max_eq_left (le_of_not_ge ht)] at hne ⊢
      have hsq : 0 < (u - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
  refine ⟨fun u hu ↦ ?_, hstrict⟩
  rcases eq_or_ne u (capLogU2 ε C t) with rfl | hne
  · exact le_rfl
  · exact (hstrict u hu hne).le

private lemma fCLog_capLogU2_lt_on_Icc_of_gt {ε C : ℝ} (hε : 0 < ε)
    {lam : ℝ≥0} (hlam : 0 < lam) {t w : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (hw_gt : capLogNu ε C < w) {u : ℝ} (hu : u ∈ Set.Icc 0 (capLogNu ε C)) :
    fCLog ε C (lam : ℝ) t (capLogU2 ε C t) < fCLog ε C (lam : ℝ) t u := by
  have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hw_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam ht hw
  have ht_gt : capLogNu ε C < t := hw_gt.trans_le hw_Icc.2
  have hf_u2 : fCLog ε C (lam : ℝ) t (capLogU2 ε C t) = (lam : ℝ) * C := by
    rw [capLogU2_def, max_eq_left ht_gt.le, fCLog_def,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht_gt.le)]; ring
  have hlog_gt : C < logPenalty ε w := by
    rw [logPenalty_of_nonneg hw_Icc.1]; by_contra hle
    have := (log_one_add_div_le_iff_le_capLogNu hε hw_Icc.1 C).mp (not_lt.mp hle); linarith
  have hquad_le := uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw u
  rw [hf_u2, fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t hu]
  have hmul_lt := mul_lt_mul_of_pos_left hlog_gt hlam_pos
  have hsq_nn : 0 ≤ (1 / 2) * (w - t) ^ 2 := by positivity
  linarith

private lemma mem_resolvent_psiCapLog_iff_isMinOn_fCLog {ε C : ℝ}
    {lam : ℝ≥0} (hlam : 0 < lam) {t ω : ℝ} (ht : 0 < t) :
    ω ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (psiCapLog ε C s : EReal)) lam t ↔
      0 ≤ ω ∧ IsMinOn (fCLog ε C (lam : ℝ) t) (Set.Ici 0) ω := by
  have h2lam : 0 < 2 * (lam : ℝ) := by have := NNReal.coe_pos.mpr hlam; positivity
  constructor
  · intro hω
    have hω_nn := nonneg_of_mem_moreauYosidaResolvent_even (psiCapLog_neg ε C) hlam ht hω
    exact ⟨hω_nn, fun u hu ↦ (psiCapLog_penalized_le_iff_fCLog_le hlam hω_nn hu).mp
      ((mem_moreauYosidaResolvent_coe_iff _ hlam t ω).mp hω u)⟩
  · rintro ⟨hω_nn, hmin⟩
    rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
    intro z
    have hle_abs :=
      (psiCapLog_penalized_le_iff_fCLog_le hlam hω_nn (abs_nonneg z)).mpr (hmin (abs_nonneg z))
    have habs_sq : ‖t - |z|‖ ^ 2 ≤ ‖t - z‖ ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [le_abs_self z, sq_abs z, ht]
    rw [show psiCapLog ε C |z| = psiCapLog ε C z by rw [psiCapLog_def, psiCapLog_def, abs_abs]]
      at hle_abs
    exact hle_abs.trans (add_le_add_right (div_le_div_of_nonneg_right habs_sq h2lam.le) _)

/-- Closed-form two-branch proximal point for `blockCapLog ε C` at `x ≠ 0` (`ε > 0`, `C ≥ 0`,
`lam > 0`): for any `w ∈ moreauYosidaResolvent (logPenalty ε) lam ‖x‖`, letting
`u₁ = capLogU1 ε C w` and `u₂ = capLogU2 ε C ‖x‖`, the vector `(u₁ / ‖x‖) • x` when
`fCLog ε C lam ‖x‖ u₁ ≤ fCLog ε C lam ‖x‖ u₂` and `(u₂ / ‖x‖) • x` otherwise belongs to
`TauCeti.moreauYosidaResolvent (fun y ↦ (blockCapLog ε C y : EReal)) lam x`. -/
theorem mem_moreauYosidaResolvent_blockCapLog_ite {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖) :
    let u₁ := capLogU1 ε C w
    let u₂ := capLogU2 ε C ‖x‖
    (if fCLog ε C (lam : ℝ) ‖x‖ u₁ ≤ fCLog ε C (lam : ℝ) ‖x‖ u₂ then
      (u₁ / ‖x‖) • x
    else
      (u₂ / ‖x‖) • x) ∈
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x := by
  intro u₁ u₂
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hν_nn : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hu1_Icc : u₁ ∈ Set.Icc 0 (capLogNu ε C) :=
    ⟨le_min (le_max_right w 0) hν_nn, min_le_right _ _⟩
  have hu2_Ici : u₂ ∈ Set.Ici (capLogNu ε C) := le_max_right ‖x‖ _
  have hu2_min := (isMinOn_fCLog_Ici_capLogU2 ε C (lam : ℝ) ‖x‖).1
  rw [moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx]
  split_ifs with hle
  · have hw_le : w ≤ capLogNu ε C := by
      by_contra hgt
      have hlt := fCLog_capLogU2_lt_on_Icc_of_gt hε hlam hx_pos.le hw (not_le.mp hgt) hu1_Icc
      linarith
    have hu1_min := isMinOn_fCLog_Icc_capLogU1 hε hlam hx_pos.le hw hw_le
    refine ⟨u₁, (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mpr
      ⟨hu1_Icc.1, fun u hu ↦ ?_⟩, rfl⟩
    by_cases hu_le : u ≤ capLogNu ε C
    · exact hu1_min ⟨hu, hu_le⟩
    · exact hle.trans (hu2_min (le_of_not_ge hu_le))
  · have hlt : fCLog ε C (lam : ℝ) ‖x‖ u₂ < fCLog ε C (lam : ℝ) ‖x‖ u₁ := not_le.mp hle
    refine ⟨u₂, (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mpr
      ⟨hν_nn.trans hu2_Ici, fun u hu ↦ ?_⟩, rfl⟩
    by_cases hu_le : u ≤ capLogNu ε C
    · by_cases hw_le : w ≤ capLogNu ε C
      · exact hlt.le.trans (isMinOn_fCLog_Icc_capLogU1 hε hlam hx_pos.le hw hw_le ⟨hu, hu_le⟩)
      · exact (fCLog_capLogU2_lt_on_Icc_of_gt hε hlam hx_pos.le hw
          (not_le.mp hw_le) ⟨hu, hu_le⟩).le
    · exact hu2_min (le_of_not_ge hu_le)

private lemma mem_resolvent_logPenalty_of_Icc_of_fCLog_le {ε C : ℝ} (hε : 0 < ε)
    {lam : ℝ≥0} (hlam : 0 < lam) {t w ω : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (hw_Icc : w ∈ Set.Icc 0 (capLogNu ε C)) (hω_Icc : ω ∈ Set.Icc 0 (capLogNu ε C))
    (hle : fCLog ε C (lam : ℝ) t ω ≤ fCLog ε C (lam : ℝ) t w) :
    ω ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t := by
  have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  rw [fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t hω_Icc,
    fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t hw_Icc] at hle
  rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
  intro z
  have hz := hle.trans (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw z)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hid : ∀ s : ℝ, (1 / 2) * (s - t) ^ 2 + (lam : ℝ) * logPenalty ε s =
      (lam : ℝ) * (logPenalty ε s + (t - s) ^ 2 / (2 * (lam : ℝ))) := fun s ↦ by
    field_simp [hlam_pos.ne']; ring
  rw [hid ω, hid z] at hz
  exact (mul_le_mul_iff_right₀ hlam_pos).mp hz

private lemma fCLog_capLogU2_lt_of_mem_resolvent_logPenalty_of_gt {ε C : ℝ} (hε : 0 < ε)
    {lam : ℝ≥0} (hlam : 0 < lam) {t w ω : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (hw_Icc : w ∈ Set.Icc 0 (capLogNu ε C))
    (hω : ω ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam t)
    (hgt : capLogNu ε C < ω) :
    fCLog ε C (lam : ℝ) t (capLogU2 ε C t) < fCLog ε C (lam : ℝ) t (capLogU1 ε C w) := by
  have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hω_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam ht hω
  have ht_gt : capLogNu ε C < t := hgt.trans_le hω_Icc.2
  have hf_u2 : fCLog ε C (lam : ℝ) t (capLogU2 ε C t) = (lam : ℝ) * C := by
    rw [capLogU2_def, max_eq_left ht_gt.le, fCLog_def,
      ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' (not_lt.mpr ht_gt.le)]; ring
  have hC_lt : C < logPenalty ε ω := by
    rw [logPenalty_of_nonneg hω_Icc.1]; by_contra hle
    have := (log_one_add_div_le_iff_le_capLogNu hε hω_Icc.1 C).mp (not_lt.mp hle); linarith
  have hu1_eq : capLogU1 ε C w = w := by
    rw [capLogU1_def, max_eq_left hw_Icc.1, min_eq_left hw_Icc.2]
  have heq_quad : (1 / 2) * (ω - t) ^ 2 + (lam : ℝ) * logPenalty ε ω =
      (1 / 2) * (w - t) ^ 2 + (lam : ℝ) * logPenalty ε w :=
    le_antisymm (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hω w)
      (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw ω)
  have hfw := fCLog_eq_uncapped_on_Icc hε (lam : ℝ) t hw_Icc
  have hsq_nn : 0 ≤ (1 / 2) * (ω - t) ^ 2 := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left hC_lt hlam_pos
  rw [hu1_eq, hfw, hf_u2, ← heq_quad]
  linarith

/-- When `fCLog ε C lam ‖x‖ (capLogU1 ε C w) < fCLog ε C lam ‖x‖ (capLogU2 ε C ‖x‖)`, the
Moreau–Yosida resolvent of `blockCapLog ε C` at `x ≠ 0` coincides with the radial rescaling of the
uncapped `logPenalty ε` resolvent at `‖x‖` (and in particular contains `(u₁ / ‖x‖) • x`). -/
theorem moreauYosidaResolvent_blockCapLog_eq_of_lt {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖)
    (hlt : fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w) <
      fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖)) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x =
    (fun ω : ℝ ↦ (ω / ‖x‖) • x) ''
      TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hν_nn : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hw_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam hx_pos.le hw
  have hu1_Icc : capLogU1 ε C w ∈ Set.Icc 0 (capLogNu ε C) :=
    ⟨le_min (le_max_right w 0) hν_nn, min_le_right _ _⟩
  have hw_le : w ≤ capLogNu ε C := by
    by_contra hgt
    have := fCLog_capLogU2_lt_on_Icc_of_gt hε hlam hx_pos.le hw (not_le.mp hgt) hu1_Icc
    linarith
  have hw_Icc' : w ∈ Set.Icc 0 (capLogNu ε C) := ⟨hw_Icc.1, hw_le⟩
  have hu1_eq : capLogU1 ε C w = w := by
    rw [capLogU1_def, max_eq_left hw_Icc.1, min_eq_left hw_le]
  have hu2_min := (isMinOn_fCLog_Ici_capLogU2 ε C (lam : ℝ) ‖x‖).1
  rw [moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx]
  refine congrArg ((fun ω : ℝ ↦ (ω / ‖x‖) • x) '' ·) ?_
  ext ω
  rw [mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos]
  constructor
  · rintro ⟨hω_nn, hω_min⟩
    have hω_lt_ν : ω < capLogNu ε C := by
      by_contra hge
      have h1 := isMinOn_iff.mp hu2_min _ (not_lt.mp hge)
      have h2 := isMinOn_iff.mp hω_min _ hu1_Icc.1
      linarith
    exact mem_resolvent_logPenalty_of_Icc_of_fCLog_le hε hlam hw hw_Icc'
      ⟨hω_nn, hω_lt_ν.le⟩ (by rw [← hu1_eq]; exact hω_min hu1_Icc.1)
  · intro hω
    have hω_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam hx_pos.le hω
    have hω_lt_ν : ω < capLogNu ε C := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
      · have := fCLog_capLogU2_lt_of_mem_resolvent_logPenalty_of_gt hε hlam hx_pos.le hw
          hw_Icc' hω hgt
        linarith
      · have h1 := isMinOn_iff.mp hu2_min _ le_rfl
        have h2 : fCLog ε C (lam : ℝ) ‖x‖ (capLogNu ε C) ≤
            fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w) := by
          rw [hu1_eq, fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ ⟨hν_nn, le_rfl⟩,
            fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ hw_Icc']
          exact uncapped_quad_le_of_mem_resolvent_logPenalty hlam hω w
        linarith
    have heq_quad : (1 / 2) * (ω - ‖x‖) ^ 2 + (lam : ℝ) * logPenalty ε ω =
        (1 / 2) * (w - ‖x‖) ^ 2 + (lam : ℝ) * logPenalty ε w :=
      le_antisymm (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hω w)
        (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw ω)
    have hω_eq_u1 : fCLog ε C (lam : ℝ) ‖x‖ ω = fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w) := by
      rw [hu1_eq, fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ ⟨hω_Icc.1, hω_lt_ν.le⟩,
        fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ hw_Icc', heq_quad]
    refine ⟨hω_Icc.1, isMinOn_iff.mpr fun u hu ↦ ?_⟩
    rw [hω_eq_u1]
    by_cases hu_le : u ≤ capLogNu ε C
    · exact isMinOn_fCLog_Icc_capLogU1 hε hlam hx_pos.le hw hw_le ⟨hu, hu_le⟩
    · exact hlt.le.trans (hu2_min (le_of_not_ge hu_le))

/-- When `fCLog ε C lam ‖x‖ (capLogU2 ε C ‖x‖) < fCLog ε C lam ‖x‖ (capLogU1 ε C w)`, the
Moreau–Yosida resolvent of `blockCapLog ε C` at `x ≠ 0` is the singleton `{(u₂ / ‖x‖) • x}`. -/
theorem moreauYosidaResolvent_blockCapLog_eq_singleton_of_gt {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖)
    (hgt : fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖) <
      fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w)) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x =
    {(capLogU2 ε C ‖x‖ / ‖x‖) • x} := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hν_nn : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hu2_strict := (isMinOn_fCLog_Ici_capLogU2 ε C (lam : ℝ) ‖x‖).2
  have hu2_Ici : capLogU2 ε C ‖x‖ ∈ Set.Ici (capLogNu ε C) := le_max_right ‖x‖ _
  have hmem : (capLogU2 ε C ‖x‖ / ‖x‖) • x ∈
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x := by
    simpa [not_le.mpr hgt] using mem_moreauYosidaResolvent_blockCapLog_ite hε hC hlam hx hw
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hmem)
  rw [moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx] at hy
  obtain ⟨ω, hω, rfl⟩ := hy
  obtain ⟨hω_nn, hω_min⟩ := (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mp hω
  have hle_u2 := isMinOn_iff.mp hω_min _ (hν_nn.trans hu2_Ici)
  have hω_eq : ω = capLogU2 ε C ‖x‖ := by
    by_contra hne
    by_cases hω_le : ω ≤ capLogNu ε C
    · have hlt_u2 : fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖) < fCLog ε C (lam : ℝ) ‖x‖ ω := by
        by_cases hw_le : w ≤ capLogNu ε C
        · exact hgt.trans_le
            (isMinOn_fCLog_Icc_capLogU1 hε hlam hx_pos.le hw hw_le ⟨hω_nn, hω_le⟩)
        · exact fCLog_capLogU2_lt_on_Icc_of_gt hε hlam hx_pos.le hw
            (not_le.mp hw_le) ⟨hω_nn, hω_le⟩
      linarith
    · have hlt_u2 := hu2_strict ω (le_of_not_ge hω_le) hne
      linarith
  simp [hω_eq]

/-- When `fCLog ε C lam ‖x‖ (capLogU1 ε C w) = fCLog ε C lam ‖x‖ (capLogU2 ε C ‖x‖)`, both
`(u₁ / ‖x‖) • x` and `(u₂ / ‖x‖) • x` belong to the Moreau–Yosida resolvent of
`blockCapLog ε C`. -/
theorem mem_moreauYosidaResolvent_blockCapLog_of_eq {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖)
    (heq : fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w) =
      fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖)) :
    (capLogU1 ε C w / ‖x‖) • x ∈
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x ∧
    (capLogU2 ε C ‖x‖ / ‖x‖) • x ∈
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hν_nn : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hu1_mem : (capLogU1 ε C w / ‖x‖) • x ∈
      TauCeti.moreauYosidaResolvent
        (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x := by
    simpa [heq.le] using mem_moreauYosidaResolvent_blockCapLog_ite hε hC hlam hx hw
  refine ⟨hu1_mem, ?_⟩
  rw [moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx] at hu1_mem ⊢
  obtain ⟨ω, hω, hω_vec⟩ := hu1_mem
  dsimp only at hω_vec
  have hω_eq : ω = capLogU1 ε C w := by
    have hsmul : (ω / ‖x‖ - capLogU1 ε C w / ‖x‖) • x = 0 := by rw [sub_smul, hω_vec, sub_self]
    rcases smul_eq_zero.mp hsmul with h0 | hx0
    · exact (div_left_inj₀ hx_pos.ne').mp (sub_eq_zero.mp h0)
    · exact False.elim (hx hx0)
  subst hω_eq
  obtain ⟨_, hu1_min⟩ := (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mp hω
  refine ⟨capLogU2 ε C ‖x‖, (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mpr
    ⟨hν_nn.trans (le_max_right ‖x‖ _), fun u hu ↦ ?_⟩, rfl⟩
  change fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖) ≤ fCLog ε C (lam : ℝ) ‖x‖ u
  rw [← heq]; exact hu1_min hu

/-- Exact equality-branch characterization of the Moreau–Yosida resolvent of `blockCapLog ε C` at
`x ≠ 0`: when `fCLog ε C lam ‖x‖ (capLogU1 ε C w) = fCLog ε C lam ‖x‖ (capLogU2 ε C ‖x‖)`, the
resolvent equals the union of the radial rescaling of the uncapped `logPenalty ε` resolvent at
`‖x‖` and `{(u₂ / ‖x‖) • x}`. -/
theorem moreauYosidaResolvent_blockCapLog_eq_of_eq {ι : Type*} [Fintype ι]
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) {lam : ℝ≥0} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) {w : ℝ}
    (hw : w ∈ TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖)
    (heq : fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C w) =
      fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖)) :
    TauCeti.moreauYosidaResolvent
      (fun y : EuclideanSpace ℝ ι ↦ (blockCapLog ε C y : EReal)) lam x =
    ((fun ω : ℝ ↦ (ω / ‖x‖) • x) ''
      TauCeti.moreauYosidaResolvent (fun s : ℝ ↦ (logPenalty ε s : EReal)) lam ‖x‖) ∪
    {(capLogU2 ε C ‖x‖ / ‖x‖) • x} := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hν_nn : 0 ≤ capLogNu ε C := capLogNu_nonneg hε hC
  have hw_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam hx_pos.le hw
  have hu1_Icc : capLogU1 ε C w ∈ Set.Icc 0 (capLogNu ε C) :=
    ⟨le_min (le_max_right w 0) hν_nn, min_le_right _ _⟩
  have hw_le : w ≤ capLogNu ε C := by
    by_contra hgt
    have := fCLog_capLogU2_lt_on_Icc_of_gt hε hlam hx_pos.le hw (not_le.mp hgt) hu1_Icc
    linarith
  have hw_Icc' : w ∈ Set.Icc 0 (capLogNu ε C) := ⟨hw_Icc.1, hw_le⟩
  have hu1_eq : capLogU1 ε C w = w := by
    rw [capLogU1_def, max_eq_left hw_Icc.1, min_eq_left hw_le]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
  · rw [moreauYosidaResolvent_blockCapLog_of_ne_zero ε C hlam hx] at hy
    obtain ⟨ω, hω, rfl⟩ := hy
    obtain ⟨hω_nn, hω_min⟩ := (mem_resolvent_psiCapLog_iff_isMinOn_fCLog hlam hx_pos).mp hω
    by_cases hω_le : ω ≤ capLogNu ε C
    · exact Or.inl ⟨ω, mem_resolvent_logPenalty_of_Icc_of_fCLog_le hε hlam hw hw_Icc'
        ⟨hω_nn, hω_le⟩ (by rw [← hu1_eq]; exact hω_min hu1_Icc.1), rfl⟩
    · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
      have hle_u2 : fCLog ε C (lam : ℝ) ‖x‖ ω ≤ fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖) :=
        hω_min (hν_nn.trans (le_max_right ‖x‖ _))
      have hω_eq : ω = capLogU2 ε C ‖x‖ := by
        by_contra hne
        have := (isMinOn_fCLog_Ici_capLogU2 ε C (lam : ℝ) ‖x‖).2 ω (le_of_not_ge hω_le) hne
        linarith
      simp [hω_eq]
  · rintro y (⟨ω, hω, rfl⟩ | rfl)
    · have hω_Icc := mem_Icc_of_mem_moreauYosidaResolvent_logPenalty hε hlam hx_pos.le hω
      have hω_le : ω ≤ capLogNu ε C := by
        by_contra hgt
        have := fCLog_capLogU2_lt_of_mem_resolvent_logPenalty_of_gt hε hlam hx_pos.le hw
          hw_Icc' hω (not_le.mp hgt)
        linarith
      have hu1_ω : capLogU1 ε C ω = ω := by
        rw [capLogU1_def, max_eq_left hω_Icc.1, min_eq_left hω_le]
      have heq_quad : (1 / 2) * (ω - ‖x‖) ^ 2 + (lam : ℝ) * logPenalty ε ω =
          (1 / 2) * (w - ‖x‖) ^ 2 + (lam : ℝ) * logPenalty ε w :=
        le_antisymm (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hω w)
          (uncapped_quad_le_of_mem_resolvent_logPenalty hlam hw ω)
      have heq_ω : fCLog ε C (lam : ℝ) ‖x‖ (capLogU1 ε C ω) =
          fCLog ε C (lam : ℝ) ‖x‖ (capLogU2 ε C ‖x‖) := by
        rw [hu1_ω, fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ ⟨hω_Icc.1, hω_le⟩, heq_quad,
          ← fCLog_eq_uncapped_on_Icc hε (lam : ℝ) ‖x‖ hw_Icc', ← hu1_eq, heq]
      simpa [hu1_ω] using (mem_moreauYosidaResolvent_blockCapLog_of_eq hε hC hlam hx hω heq_ω).1
    · exact (mem_moreauYosidaResolvent_blockCapLog_of_eq hε hC hlam hx hw heq).2

/-! ### Separable block-product proximal decomposition for `Ψ^{CapLog}` -/

/-- Capped logarithmic group-sparsity objective `Ψ^{CapLog}(x) = ∑ i, ψ^{CapLog}(‖x_{𝒢_i}‖)`. -/
def psiCapLogGroupObj {n q : ℕ} (ε C : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  groupPenaltyObj (psiCapLog ε C) 𝒢 x

theorem psiCapLogGroupObj_def {n q : ℕ} (ε C : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    psiCapLogGroupObj ε C 𝒢 x = groupPenaltyObj (psiCapLog ε C) 𝒢 x := by
  rfl

/-- Sum-of-blocks representation `psiCapLogGroupObj ε C 𝒢 x = ∑ i, blockCapLog ε C (x_{𝒢_i})`. -/
theorem psiCapLogGroupObj_eq_sum_blockCapLog {n q : ℕ} (ε C : ℝ) (𝒢 : Fin q → Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    psiCapLogGroupObj ε C 𝒢 x = ∑ i : Fin q, blockCapLog ε C (groupBlock 𝒢 i x) := by
  rw [psiCapLogGroupObj_def, groupPenaltyObj_eq_sum]; rfl

/-- Under a group partition `𝒢` and `lam > 0`, the Moreau–Yosida resolvent of a block-separable
real energy `u ↦ ∑ i, g i (u_{𝒢_i})` decomposes into the blockwise Moreau–Yosida resolvents. -/
theorem mem_moreauYosidaResolvent_sum_groupBlock_iff {n q : ℕ}
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢)
    (g : ∀ i : Fin q, EuclideanSpace ℝ (𝒢 i) → ℝ) {lam : ℝ≥0} (hlam : 0 < lam)
    (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ TauCeti.moreauYosidaResolvent
        (fun u ↦ ((∑ i : Fin q, g i (groupBlock 𝒢 i u) : ℝ) : EReal)) lam x ↔
      ∀ i : Fin q, groupBlock 𝒢 i y ∈
        TauCeti.moreauYosidaResolvent (fun w ↦ (g i w : EReal)) lam (groupBlock 𝒢 i x) := by
  classical
  rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
  have hsum_obj : ∀ u : EuclideanSpace ℝ (Fin n),
      (∑ i : Fin q, g i (groupBlock 𝒢 i u)) + ‖x - u‖ ^ 2 / (2 * (lam : ℝ)) =
        ∑ i : Fin q,
          (g i (groupBlock 𝒢 i u) +
            ‖groupBlock 𝒢 i x - groupBlock 𝒢 i u‖ ^ 2 / (2 * (lam : ℝ))) := fun u ↦ by
    rw [← sum_norm_groupBlock_sq_eq h𝒢 (x - u), Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [groupBlock_sub]
  constructor
  · intro h i
    rw [mem_moreauYosidaResolvent_coe_iff _ hlam]
    intro w
    let z : PiLp 2 (fun j : Fin q ↦ EuclideanSpace ℝ (𝒢 j)) :=
      WithLp.toLp 2 (Function.update (fun j ↦ groupBlock 𝒢 j y) i w)
    let u : EuclideanSpace ℝ (Fin n) := (toGroupPiLp h𝒢).symm z
    have hu_block : ∀ j : Fin q, groupBlock 𝒢 j u =
        Function.update (fun k ↦ groupBlock 𝒢 k y) i w j := fun j ↦ by simp [u, z]
    have hineq := h u
    rw [hsum_obj y, hsum_obj u] at hineq
    have hdiff : (∑ j : Fin q,
        (g j (groupBlock 𝒢 j u) +
          ‖groupBlock 𝒢 j x - groupBlock 𝒢 j u‖ ^ 2 / (2 * (lam : ℝ)))) -
        (∑ j : Fin q,
          (g j (groupBlock 𝒢 j y) +
            ‖groupBlock 𝒢 j x - groupBlock 𝒢 j y‖ ^ 2 / (2 * (lam : ℝ)))) =
        (g i w + ‖groupBlock 𝒢 i x - w‖ ^ 2 / (2 * (lam : ℝ))) -
          (g i (groupBlock 𝒢 i y) +
            ‖groupBlock 𝒢 i x - groupBlock 𝒢 i y‖ ^ 2 / (2 * (lam : ℝ))) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [hu_block]
      · intro j _ hji; simp [hu_block, Function.update_of_ne hji]
      · simp
    linarith
  · intro h u
    rw [hsum_obj y, hsum_obj u]
    exact Finset.sum_le_sum fun i _ ↦ (mem_moreauYosidaResolvent_coe_iff _ hlam _ _).mp (h i) _

/-- Separable block-product characterization of `TauCeti.moreauYosidaResolvent` for
`groupPenaltyObj (psiCapLog ε C) 𝒢` under `IsGroupPartition 𝒢` and `lam > 0`. -/
theorem mem_moreauYosidaResolvent_groupPenaltyObj_psiCapLog_iff {n q : ℕ} (ε C : ℝ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) {lam : ℝ≥0} (hlam : 0 < lam)
    (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ TauCeti.moreauYosidaResolvent
        (fun u ↦ (groupPenaltyObj (psiCapLog ε C) 𝒢 u : EReal)) lam x ↔
      ∀ i : Fin q, groupBlock 𝒢 i y ∈
        TauCeti.moreauYosidaResolvent
          (fun w ↦ (blockCapLog ε C w : EReal)) lam (groupBlock 𝒢 i x) := by
  have hfun : (fun u ↦ (groupPenaltyObj (psiCapLog ε C) 𝒢 u : EReal)) =
      fun u ↦ ((∑ i : Fin q, blockCapLog ε C (groupBlock 𝒢 i u) : ℝ) : EReal) := by
    ext u; rw [← psiCapLogGroupObj_eq_sum_blockCapLog, psiCapLogGroupObj_def]
  rw [hfun]
  exact mem_moreauYosidaResolvent_sum_groupBlock_iff h𝒢 (fun _ ↦ blockCapLog ε C) hlam x y

/-- Separable block-product characterization of `TauCeti.moreauYosidaResolvent` for
`psiCapLogGroupObj ε C 𝒢` under `IsGroupPartition 𝒢` and `lam > 0`. -/
theorem mem_moreauYosidaResolvent_psiCapLogGroupObj_iff {n q : ℕ} (ε C : ℝ)
    {𝒢 : Fin q → Finset (Fin n)} (h𝒢 : IsGroupPartition 𝒢) {lam : ℝ≥0} (hlam : 0 < lam)
    (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ TauCeti.moreauYosidaResolvent
        (fun u ↦ (psiCapLogGroupObj ε C 𝒢 u : EReal)) lam x ↔
      ∀ i : Fin q, groupBlock 𝒢 i y ∈
        TauCeti.moreauYosidaResolvent
          (fun w ↦ (blockCapLog ε C w : EReal)) lam (groupBlock 𝒢 i x) := by
  have hfun : psiCapLogGroupObj ε C 𝒢 = groupPenaltyObj (psiCapLog ε C) 𝒢 := by
    ext u; exact psiCapLogGroupObj_def ε C 𝒢 u
  rw [hfun]
  exact mem_moreauYosidaResolvent_groupPenaltyObj_psiCapLog_iff ε C h𝒢 hlam x y

end

end Papers.arxiv_2511_19163
