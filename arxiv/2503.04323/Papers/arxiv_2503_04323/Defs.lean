module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2503_04323.VolterraOperators
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlinear Propagator Model Definitions and Gain Functional Identities

Section 2 model formulation, admissible impact functions, revenue-risk functional `𝒥(u)`,
nonlinear operator `𝐀`, soft-penalty kernel `H_{φ,ϱ}`, and nonlinear stochastic Fredholm equation
for `arXiv:2503.04323v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04323».detProgL2`, `Papers.«arxiv-2503.04323».constProgL2`,
  `Papers.«arxiv-2503.04323».unitKernel`, `Papers.«arxiv-2503.04323».intOp`,
  `Papers.«arxiv-2503.04323».inventoryProcess`, `Papers.«arxiv-2503.04323».inventoryChangeAt`,
  `Papers.«arxiv-2503.04323».inventoryAt`, `Papers.«arxiv-2503.04323».terminalInventory`:
  deterministic progressive lifts and running/terminal inventory `X^u`.
* `Papers.«arxiv-2503.04323».distortionProcess`, `Papers.«arxiv-2503.04323».HasLinearGrowth`,
  `Papers.«arxiv-2503.04323».HasBoundedDeriv`, `Papers.«arxiv-2503.04323».derivSupNorm`,
  `Papers.«arxiv-2503.04323».HasStrictSublinearGrowth`,
  `Papers.«arxiv-2503.04323».IsAdmissibleImpact`, `Papers.«arxiv-2503.04323».compProgL2`,
  `Papers.«arxiv-2503.04323».mulBoundedProgL2`: price distortion `Z^u = g + 𝐆 u`, admissible
  nonlinear impact functions, and Nemytskii/multiplier operators on `ProgL2 ℱ P`.
* `Papers.«arxiv-2503.04323».effectivePrice`, `Papers.«arxiv-2503.04323».alphaSignal`,
  `Papers.«arxiv-2503.04323».impactCost`, `Papers.«arxiv-2503.04323».pnlFunctional`,
  `Papers.«arxiv-2503.04323».rawGainFunctional`, `Papers.«arxiv-2503.04323».gainFunctional`,
  `Papers.«arxiv-2503.04323».rawGainFunctional_eq_gainFunctional`: execution price, alpha signal,
  impact cost, PnL, and alpha-impact tradeoff representation of `𝒥(u)`.
* `Papers.«arxiv-2503.04323».nonlinearOp`, `Papers.«arxiv-2503.04323».IsMonotoneOp`,
  `Papers.«arxiv-2503.04323».penaltyKernel`, `Papers.«arxiv-2503.04323».penaltyDrift`,
  `Papers.«arxiv-2503.04323».effectiveSignal`, `Papers.«arxiv-2503.04323».IsOptimalStrategy`,
  `Papers.«arxiv-2503.04323».IsFredholmSolution`,
  `Papers.«arxiv-2503.04323».fredholmResidualSq`: nonlinear operator `𝐀`, monotonicity, soft
  penalty kernel `H_{φ,ϱ}`, optimality criterion, and nonlinear stochastic Fredholm equation.

## Source correspondence

* Section 2, `\label{s:problem_formulation_and_main_results}` and Section 3.1
  (`Nonlinear_Impact_paper.tex`, lines 295–452, 655–669): `\label{eq:running_inventory}`,
  `\label{eq:effective_price}`, `\label{eq:def_Z}`, `\label{eq:gain_functional}`,
  `\label{eq:optimal_strategy}`, `\label{eq:gain_functional_alpha_impact_cost_trade_of}`,
  `\label{eq:def_alpha_signal}`, `\label{eq:def_impact_costs}`,
  `\label{def:admissible_impact_function}`, `\label{eq:def_A_operator}`,
  `\label{eq:definition_monotone}`, `\label{eq:sdp_operator_def}`, `\label{eq:kernel_H}`, and
  `\label{eq:nonlinearfredholm}`.
-/

public section

namespace Papers.arxiv_2503_04323

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

private theorem ae_omega_ae_time {P : Measure Ω} [SFinite P]
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) := by
  rw [ambMeasure_def] at hQ
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := P)
      (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae hQ)

private theorem integral_sq_lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ 2 μ) : ∫ x, ((w : α → ℝ) x) ^ 2 ∂μ = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])

end Helpers

section Inventory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Lift of a deterministic `L²([0, T])` function `f` to `ProgL2 ℱ P`. -/
noncomputable def detProgL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {f : Set.Icc (0 : ℝ) T → ℝ} (hf : MemLp f 2 (timeMeasure T)) :
    ProgL2 ℱ P :=
  mkProgL2 (fun t _ ↦ hf.aestronglyMeasurable.mk f t)
    ((ℱ.measurable_progressive_iff (f := fun p ↦ hf.aestronglyMeasurable.mk f p.1)).mp
      (measurable_progressive_det ℱ
        hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable))
    (ambMeasure_def T P ▸ (hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk).comp_fst P)

/-- Almost-everywhere evaluation rule for `detProgL2`. -/
theorem detProgL2_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {f : Set.Icc (0 : ℝ) T → ℝ} (hf : MemLp f 2 (timeMeasure T)) :
    (detProgL2 ℱ P hf : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] fun p ↦ f p.1 := by
  rw [detProgL2]
  refine (mkProgL2_coeFn _ _ _).trans ?_
  rw [EventuallyEq, ambMeasure_def]
  exact (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).tendsto_ae
    hf.aestronglyMeasurable.ae_eq_mk.symm

/-- Constant deterministic process `(t, ω) ↦ c` in `ProgL2 ℱ P`. -/
noncomputable def constProgL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (c : ℝ) : ProgL2 ℱ P :=
  detProgL2 ℱ P (memLp_const c)

/-- Almost-everywhere evaluation rule for `constProgL2`. -/
theorem constProgL2_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (c : ℝ) :
    (constProgL2 ℱ P c : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P] fun _ ↦ c :=
  detProgL2_coeFn ℱ P (memLp_const c)

/-- Unit causal Volterra kernel `(t, s) ↦ 1_{s ≤ t}` inducing running integration on `[0, T]`. -/
noncomputable def unitKernel : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ t then 1 else 0

@[simp]
theorem unitKernel_apply (t s : ℝ) : unitKernel t s = if s ≤ t then 1 else 0 := by rfl

/-- `unitKernel` is an admissible Volterra propagator for every `T : ℝ`. -/
theorem isAdmissibleKernel_unitKernel (T : ℝ) : IsAdmissibleKernel T unitKernel := by
  rw [isAdmissibleKernel_iff]
  refine ⟨Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    (measurable_subtype_coe.comp measurable_fst)) measurable_const measurable_const,
    max T 0, fun t ht ↦ ?_⟩
  have heq : EqOn (fun s ↦ |unitKernel t s| ^ 2) (fun _ ↦ (1 : ℝ)) (Set.Icc 0 t) :=
    fun s hs ↦ by simp [unitKernel, hs.2]
  refine ⟨(integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun heq.symm
    measurableSet_Icc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]
  exact ht.2.trans (le_max_left T 0)

/-- Upper bound `kernelConst T unitKernel ≤ max T 0`. -/
theorem kernelConst_unitKernel_le (T : ℝ) : kernelConst T unitKernel ≤ max T 0 := by
  rw [kernelConst_def]
  by_cases hT : 0 ≤ T
  · refine csSup_le ((Set.nonempty_Icc.mpr hT).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have heq : EqOn (fun s ↦ |unitKernel t s| ^ 2) (fun _ ↦ (1 : ℝ)) (Set.Icc 0 t) :=
      fun s hs ↦ by simp [unitKernel, hs.2]
    dsimp only
    rw [setIntegral_congr_fun measurableSet_Icc heq, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht.1]
    exact ht.2.trans (le_max_left T 0)
  · have hemp : Set.Icc (0 : ℝ) T = ∅ := Set.Icc_eq_empty hT
    rw [hemp, image_empty, Real.sSup_empty]; exact le_max_right T 0

/-- Running time-integration operator `𝟏 : ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P` mapping `u` to
`t ↦ ∫_0^t u_s ds`. -/
noncomputable def intOp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P] :
    ProgL2 ℱ P →L[ℝ] ProgL2 ℱ P :=
  volterraOp ℱ P (isAdmissibleKernel_unitKernel T)

theorem intOp_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P] :
    intOp ℱ P = volterraOp ℱ P (isAdmissibleKernel_unitKernel T) := by rfl

/-- Almost-everywhere evaluation formula for `intOp`. -/
theorem intOp_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) [SFinite P]
    (u : ProgL2 ℱ P) :
    (intOp ℱ P u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ ∫ s in Set.Icc (0 : ℝ) p.1.1, evalProg u s p.2 := by
  refine (volterraOp_coeFn ℱ P (isAdmissibleKernel_unitKernel T) u).trans
    (Eventually.of_forall fun p ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
  simp [unitKernel, hs.2]

/-- Agent's running inventory process `X^u_t := X₀ + ∫_0^t u_s ds` in `ProgL2 ℱ P`
(`\label{eq:running_inventory}`). -/
noncomputable def inventoryProcess (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  constProgL2 ℱ P X₀ + intOp ℱ P u

theorem inventoryProcess_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) :
    inventoryProcess ℱ P X₀ u = constProgL2 ℱ P X₀ + intOp ℱ P u := by rfl

/-- Almost-everywhere evaluation formula for `inventoryProcess`. -/
theorem inventoryProcess_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) :
    (inventoryProcess ℱ P X₀ u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ X₀ + ∫ s in Set.Icc (0 : ℝ) p.1.1, evalProg u s p.2 :=
  (Lp.coeFn_add _ _).trans ((constProgL2_coeFn ℱ P X₀).add (intOp_coeFn ℱ P u))

private noncomputable def rawChangeAt (v : Set.Icc (0 : ℝ) T → Ω → ℝ) (t : Set.Icc (0 : ℝ) T)
    (ω : Ω) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, v s ω ∂(timeMeasure T)

private theorem rawChangeAt_sq_le (t : Set.Icc (0 : ℝ) T) {f : Set.Icc (0 : ℝ) T → ℝ}
    (hf_m : Measurable f) (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) :
    (∫ s : Set.Icc (0 : ℝ) T in Set.Iic t, f s ∂(timeMeasure T)) ^ 2 ≤
      T * ∫ s : Set.Icc (0 : ℝ) T, (f s) ^ 2 ∂(timeMeasure T) := by
  have hT : 0 ≤ T := t.2.1.trans t.2.2
  let μ_t : Measure (Set.Icc (0 : ℝ) T) := (timeMeasure T).restrict (Set.Iic t)
  have hf2 : MemLp f 2 μ_t :=
    ((memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable).mpr hf_sq).restrict (Set.Iic t)
  have hin : ∫ s, f s ∂μ_t = ⟪Lp.const 2 μ_t (1 : ℝ), hf2.toLp f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (((Lp.coeFn_const 2 μ_t (1 : ℝ)).mul hf2.coeFn_toLp).symm.mono
      fun s hs ↦ ?_)
    have hinner : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b ↦ by simp [mul_comm]
    dsimp only [Pi.mul_apply, Function.const_apply] at hs ⊢
    rw [hinner, ← hs, one_mul]
  have hcs : (∫ s, f s ∂μ_t) ^ 2 ≤ ‖Lp.const 2 μ_t (1 : ℝ)‖ ^ 2 * ‖hf2.toLp f‖ ^ 2 := by
    rw [hin, ← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans_eq
      (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  have h1 : ‖Lp.const 2 μ_t (1 : ℝ)‖ ^ 2 ≤ T := by
    rw [← integral_sq_lp_two]
    have heq : ∫ s, ((Lp.const 2 μ_t (1 : ℝ) : _ → ℝ) s) ^ 2 ∂μ_t = ∫ _, (1 : ℝ) ∂μ_t :=
      integral_congr_ae ((Lp.coeFn_const 2 μ_t (1 : ℝ)).mono fun _ hs ↦ by
        dsimp only [Function.const_apply] at hs ⊢; rw [hs, one_pow])
    rw [heq]
    refine (setIntegral_le_integral (integrable_const (μ := timeMeasure T) (1 : ℝ))
      (Eventually.of_forall fun _ ↦ zero_le_one)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_one]; exact timeMeasure_univ hT
  have h2 : ‖hf2.toLp f‖ ^ 2 ≤ ∫ s, (f s) ^ 2 ∂(timeMeasure T) := by
    rw [← integral_sq_lp_two]
    have heq : ∫ s, ((hf2.toLp f : _ → ℝ) s) ^ 2 ∂μ_t = ∫ s, (f s) ^ 2 ∂μ_t :=
      integral_congr_ae (hf2.coeFn_toLp.mono fun _ hs ↦ by dsimp only; rw [hs])
    rw [heq]; exact setIntegral_le_integral hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact hcs.trans (mul_le_mul h1 h2 (sq_nonneg _) hT)

private theorem memLp_rawChangeAt (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (t : Set.Icc (0 : ℝ) T) (u : ProgL2 ℱ P) :
    MemLp (rawChangeAt (progRep u) t) 2 P ∧
      ∫ ω, (rawChangeAt (progRep u) t ω) ^ 2 ∂P ≤ T * ‖u‖ ^ 2 := by
  let F : Ω × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.2.1 ≤ t.1 then progRep u q.2 q.1 else 0
  have hF_m : Measurable F :=
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const)
      ((measurable_progRep u).comp (measurable_snd.prodMk measurable_fst)) measurable_const
  have hsm : StronglyMeasurable (rawChangeAt (progRep u) t) := by
    have heq : rawChangeAt (progRep u) t = fun ω ↦ ∫ s, F (ω, s) ∂(timeMeasure T) := by
      ext ω; dsimp only [rawChangeAt, F]; rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      by_cases hs : s.1 ≤ t.1
      · rw [indicator_of_mem (show s ∈ Set.Iic t from hs)]; simp only [hs, ↓reduceIte]
      · rw [indicator_of_notMem (show s ∉ Set.Iic t from hs)]; simp only [hs, ↓reduceIte]
    exact heq ▸ hF_m.stronglyMeasurable.integral_prod_right'
  have hu_sq : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (progRep u p.1 p.2) ^ 2)
      ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]
    exact ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm).integrable_sq
  have hpt_ae : ∀ᵐ ω ∂P, (rawChangeAt (progRep u) t ω) ^ 2 ≤
      T * ∫ s : Set.Icc (0 : ℝ) T, (progRep u s ω) ^ 2 ∂(timeMeasure T) := by
    filter_upwards [hu_sq.prod_left_ae] with ω hω
    exact rawChangeAt_sq_le t
      ((measurable_progRep u).comp (measurable_id.prodMk (measurable_const (a := ω)))) hω
  have hint_sq : Integrable (fun ω ↦ (rawChangeAt (progRep u) t ω) ^ 2) P :=
    ((hu_sq.integral_prod_right).const_mul T).mono' (hsm.pow 2).aestronglyMeasurable
      (hpt_ae.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨(memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hint_sq, ?_⟩
  have hrhs : ∫ ω, (∫ s : Set.Icc (0 : ℝ) T, (progRep u s ω) ^ 2 ∂(timeMeasure T)) ∂P =
      ‖u‖ ^ 2 := by
    rw [norm_progL2_sq_eq u]; refine integral_congr_ae ?_
    filter_upwards [ae_omega_ae_time (progRep_ae_eq u).symm] with ω hω
    exact integral_congr_ae (hω.mono fun s hs ↦ by dsimp only [Function.uncurry] at hs ⊢; rw [hs])
  rw [← hrhs, ← integral_const_mul]
  exact integral_mono_ae hint_sq ((hu_sq.integral_prod_right).const_mul T) hpt_ae

/-- Continuous linear map `u ↦ (ω ↦ ∫_0^t u(s, ω) ds)` from `ProgL2 ℱ P` into `Lp ℝ 2 P` at time
`t ∈ [0, T]`. -/
noncomputable def inventoryChangeAt (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (t : Set.Icc (0 : ℝ) T) : ProgL2 ℱ P →L[ℝ] Lp ℝ 2 P :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_rawChangeAt ℱ P t u).1.toLp (rawChangeAt (progRep u) t)
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        have hu := (memLp_rawChangeAt ℱ P t u).1.coeFn_toLp
        have hv := (memLp_rawChangeAt ℱ P t v).1.coeFn_toLp
        have huv := (memLp_rawChangeAt ℱ P t (u + v)).1.coeFn_toLp
        have hadd_ae : Function.uncurry (progRep (u + v)) =ᵐ[ambMeasure T P]
            fun p ↦ progRep u p.1 p.2 + progRep v p.1 p.2 :=
          (progRep_ae_eq (u + v)).trans ((Lp.coeFn_add (u : Lp ℝ 2 (ambMeasure T P))
            (v : Lp ℝ 2 (ambMeasure T P))).trans ((progRep_ae_eq u).add (progRep_ae_eq v)).symm)
        have hsq_of : ∀ w : ProgL2 ℱ P,
            Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (progRep w p.1 p.2) ^ 2)
              ((timeMeasure T).prod P) := fun w ↦ by
          rw [← ambMeasure_def]
          exact ((Lp.memLp (w : Lp ℝ 2 (ambMeasure T P))).ae_eq
            (progRep_ae_eq w).symm).integrable_sq
        have hfiber : rawChangeAt (progRep (u + v)) t =ᵐ[P]
            rawChangeAt (progRep u) t + rawChangeAt (progRep v) t := by
          filter_upwards [ae_omega_ae_time hadd_ae, (hsq_of u).prod_left_ae,
            (hsq_of v).prod_left_ae] with ω hω huω hvω
          have hint : ∀ {w : ProgL2 ℱ P},
              Integrable (fun s ↦ (progRep w s ω) ^ 2) (timeMeasure T) →
              Integrable (fun s ↦ progRep w s ω) ((timeMeasure T).restrict (Set.Iic t)) :=
            fun {w} hwω ↦
              (((memLp_two_iff_integrable_sq ((measurable_progRep w).comp
                (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable).mpr
                hwω).integrable one_le_two).integrableOn
          change rawChangeAt (progRep (u + v)) t ω =
            rawChangeAt (progRep u) t ω + rawChangeAt (progRep v) t ω
          dsimp only [rawChangeAt]
          rw [← integral_add (hint huω) (hint hvω)]
          exact integral_congr_ae (ae_restrict_of_ae hω)
        exact huv.trans (hfiber.trans ((hu.add hv).symm.trans (Lp.coeFn_add _ _).symm))
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]; rw [Lp.ext_iff]
        have hu := (memLp_rawChangeAt ℱ P t u).1.coeFn_toLp
        have hcu := (memLp_rawChangeAt ℱ P t (c • u)).1.coeFn_toLp
        have hsmul_ae : Function.uncurry (progRep (c • u)) =ᵐ[ambMeasure T P]
            fun p ↦ c * progRep u p.1 p.2 :=
          (progRep_ae_eq (c • u)).trans ((Lp.coeFn_smul c (u : Lp ℝ 2 (ambMeasure T P))).trans
            ((progRep_ae_eq u).symm.mono fun _ hp ↦ by
              dsimp only [Pi.smul_apply, smul_eq_mul, Function.uncurry] at hp ⊢; rw [hp]))
        have hfiber : rawChangeAt (progRep (c • u)) t =ᵐ[P] c • rawChangeAt (progRep u) t := by
          filter_upwards [ae_omega_ae_time hsmul_ae] with ω hω
          change rawChangeAt (progRep (c • u)) t ω = c * rawChangeAt (progRep u) t ω
          dsimp only [rawChangeAt]
          rw [← integral_const_mul]; exact integral_congr_ae (ae_restrict_of_ae hω)
        exact hcu.trans (hfiber.trans ((hu.const_smul c).symm.trans (Lp.coeFn_smul c _).symm)) }
    (Real.sqrt T) (fun u ↦ by
      have hT : 0 ≤ T := t.2.1.trans t.2.2
      have hm := memLp_rawChangeAt ℱ P t u
      change ‖hm.1.toLp (rawChangeAt (progRep u) t)‖ ≤ _
      have hsq : ‖hm.1.toLp (rawChangeAt (progRep u) t)‖ ^ 2 ≤ T * ‖u‖ ^ 2 := by
        rw [← integral_sq_lp_two]
        have heq : ∫ ω, ((hm.1.toLp (rawChangeAt (progRep u) t) : Ω → ℝ) ω) ^ 2 ∂P =
            ∫ ω, (rawChangeAt (progRep u) t ω) ^ 2 ∂P :=
          integral_congr_ae (hm.1.coeFn_toLp.mono fun _ hω ↦ by dsimp only; rw [hω])
        rw [heq]; exact hm.2
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq <| by
        rw [Real.sqrt_mul hT, Real.sqrt_sq (norm_nonneg u)])

/-- Almost-everywhere formula for `inventoryChangeAt` on `Set.Iic t`. -/
theorem inventoryChangeAt_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (t : Set.Icc (0 : ℝ) T) (u : ProgL2 ℱ P) :
    (inventoryChangeAt ℱ P t u : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t,
        (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (s, ω) ∂(timeMeasure T) := by
  refine ((memLp_rawChangeAt ℱ P t u).1.coeFn_toLp).trans ?_
  filter_upwards [ae_omega_ae_time (progRep_ae_eq u)] with ω hω
  exact integral_congr_ae (ae_restrict_of_ae hω)

/-- Norm bound `‖inventoryChangeAt ℱ P t u‖ ≤ √T ‖u‖`. -/
theorem norm_inventoryChangeAt_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (t : Set.Icc (0 : ℝ) T) (u : ProgL2 ℱ P) :
    ‖inventoryChangeAt ℱ P t u‖ ≤ Real.sqrt T * ‖u‖ :=
  ((inventoryChangeAt ℱ P t).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg u))

/-- Inventory `X^u_t := X₀ + ∫_0^t u_s ds` in `Lp ℝ 2 P` at time `t ∈ [0, T]`
(`\label{eq:running_inventory}`). -/
noncomputable def inventoryAt (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) (t : Set.Icc (0 : ℝ) T) : Lp ℝ 2 P :=
  Lp.const 2 P X₀ + inventoryChangeAt ℱ P t u

theorem inventoryAt_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) (t : Set.Icc (0 : ℝ) T) :
    inventoryAt ℱ P X₀ u t = Lp.const 2 P X₀ + inventoryChangeAt ℱ P t u := by rfl

/-- Almost-everywhere evaluation formula for `inventoryAt`. -/
theorem inventoryAt_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) (t : Set.Icc (0 : ℝ) T) :
    (inventoryAt ℱ P X₀ u t : Ω → ℝ) =ᵐ[P]
      fun ω ↦ X₀ + ∫ s : Set.Icc (0 : ℝ) T in Set.Iic t,
        (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (s, ω) ∂(timeMeasure T) :=
  (Lp.coeFn_add _ _).trans ((Lp.coeFn_const 2 P X₀).add (inventoryChangeAt_coeFn ℱ P t u))

/-- Terminal inventory `X^u_T` in `Lp ℝ 2 P` for `0 ≤ T` (`\label{eq:running_inventory}`). -/
noncomputable def terminalInventory (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) (u : ProgL2 ℱ P) : Lp ℝ 2 P :=
  inventoryAt ℱ P X₀ u ⟨T, ⟨hT, le_rfl⟩⟩

theorem terminalInventory_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ : ℝ) (u : ProgL2 ℱ P) :
    terminalInventory ℱ P hT X₀ u = inventoryAt ℱ P X₀ u ⟨T, ⟨hT, le_rfl⟩⟩ := by rfl

/-- Uniform `L²(P)` bound `sup_{t ∈ [0, T]} E[|X^u_t|²] < ∞` (`Nonlinear_Impact_paper.tex`,
line 301). -/
theorem bddAbove_norm_inventoryAt_sq (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ : ℝ) (u : ProgL2 ℱ P) :
    ∃ M : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
      ∫ ω, ((inventoryAt ℱ P X₀ u t : Ω → ℝ) ω) ^ 2 ∂P ≤ M := by
  refine ⟨(‖Lp.const 2 P X₀‖ + Real.sqrt (max T 0) * ‖u‖) ^ 2, fun t ↦ ?_⟩
  rw [integral_sq_lp_two]
  have hle : ‖inventoryAt ℱ P X₀ u t‖ ≤ ‖Lp.const 2 P X₀‖ + Real.sqrt (max T 0) * ‖u‖ :=
    (norm_add_le _ _).trans (add_le_add_right ((norm_inventoryChangeAt_le ℱ P t u).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_max_left T 0)) (norm_nonneg u))) _)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Inventory

section DistortionAndImpact

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Transient price distortion process `Z^u := g + 𝐆 u` in `ProgL2 ℱ P` (`\label{eq:def_Z}`). -/
noncomputable def distortionProcess (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (g u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  g + volterraOp ℱ P hG u

/-- Definitional unfolding of `distortionProcess`. -/
theorem distortionProcess_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (g u : ProgL2 ℱ P) :
    distortionProcess ℱ P hG g u = g + volterraOp ℱ P hG u := by rfl

/-- Measurability and at-most-linear growth condition `|h x| ≤ C (1 + |x|)` ensuring `h(v) ∈ ℒ²`
for every `v ∈ ℒ²`. -/
def HasLinearGrowth (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |h x| ≤ C * (1 + |x|)

@[simp]
theorem hasLinearGrowth_iff (h : ℝ → ℝ) :
    HasLinearGrowth h ↔ Measurable h ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |h x| ≤ C * (1 + |x|) := by rfl

/-- Differentiability with globally bounded derivative `h'`
(`\label{def:admissible_impact_function}`(i)). -/
def HasBoundedDeriv (h : ℝ → ℝ) : Prop :=
  Differentiable ℝ h ∧ BddAbove (Set.range fun x ↦ |deriv h x|)

@[simp]
theorem hasBoundedDeriv_iff (h : ℝ → ℝ) :
    HasBoundedDeriv h ↔ Differentiable ℝ h ∧ BddAbove (Set.range fun x ↦ |deriv h x|) := by rfl

/-- Supremum norm `‖h'‖_∞ := ⨆ x : ℝ, |deriv h x|` of `h'`. -/
noncomputable def derivSupNorm (h : ℝ → ℝ) : ℝ := ⨆ x : ℝ, |deriv h x|

/-- Definitional unfolding of `derivSupNorm`. -/
theorem derivSupNorm_def (h : ℝ → ℝ) : derivSupNorm h = ⨆ x : ℝ, |deriv h x| := by rfl

/-- Pointwise derivative bound `|deriv h x| ≤ derivSupNorm h` under `HasBoundedDeriv h`. -/
theorem abs_deriv_le_derivSupNorm {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (x : ℝ) :
    |deriv h x| ≤ derivSupNorm h :=
  le_ciSup hh.2 x

/-- Nonnegativity of `derivSupNorm h` under `HasBoundedDeriv h`. -/
theorem derivSupNorm_nonneg {h : ℝ → ℝ} (hh : HasBoundedDeriv h) : 0 ≤ derivSupNorm h :=
  (abs_nonneg (deriv h 0)).trans (abs_deriv_le_derivSupNorm hh 0)

/-- Global Mean Value Theorem Lipschitz bound `|h x - h y| ≤ derivSupNorm h * |x - y|`. -/
theorem abs_sub_le_derivSupNorm {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (x y : ℝ) :
    |h x - h y| ≤ derivSupNorm h * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hh.1 z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_le_derivSupNorm hh z)
      (mem_univ y) (mem_univ x)

/-- Every function satisfying `HasBoundedDeriv h` is globally Lipschitz with constant
`derivSupNorm h`. -/
theorem HasBoundedDeriv.lipschitzWith {h : ℝ → ℝ} (hh : HasBoundedDeriv h) :
    LipschitzWith (Real.toNNReal (derivSupNorm h)) h := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ (derivSupNorm_nonneg hh)]
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_derivSupNorm hh x y

/-- Global Lipschitz continuity implies `HasLinearGrowth`. -/
theorem LipschitzWith.hasLinearGrowth {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h) :
    HasLinearGrowth h := by
  refine ⟨hK.continuous.measurable, max |h 0| (K : ℝ), le_max_of_le_left (abs_nonneg _), fun x ↦ ?_⟩
  have hsub : |h x - h 0| ≤ (K : ℝ) * |x| := by
    simpa only [Real.dist_eq, sub_zero] using hK.dist_le_mul x 0
  have htri : |h x| ≤ |h 0| + |h x - h 0| := by
    have := abs_add_le (h 0) (h x - h 0); rwa [add_sub_cancel] at this
  have h1 : |h 0| ≤ max |h 0| (K : ℝ) := le_max_left _ _
  have h2 : (K : ℝ) ≤ max |h 0| (K : ℝ) := le_max_right _ _
  calc
    |h x| ≤ |h 0| + (K : ℝ) * |x| := htri.trans (add_le_add_right hsub _)
    _ ≤ max |h 0| (K : ℝ) + max |h 0| (K : ℝ) * |x| :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg x))
    _ = max |h 0| (K : ℝ) * (1 + |x|) := by ring

/-- `HasBoundedDeriv h` implies `HasLinearGrowth h`. -/
theorem HasBoundedDeriv.hasLinearGrowth {h : ℝ → ℝ} (hh : HasBoundedDeriv h) : HasLinearGrowth h :=
  LipschitzWith.hasLinearGrowth (HasBoundedDeriv.lipschitzWith hh)

/-- Strict sublinear growth condition `|h x| ≤ C (1 + |x|^ζ)` for some `ζ ∈ (0, 1)` and `C > 0`
(`\label{def:admissible_impact_function}`(ii)). -/
def HasStrictSublinearGrowth (h : ℝ → ℝ) : Prop :=
  ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ x : ℝ, |h x| ≤ C * (1 + |x| ^ ζ)

@[simp]
theorem hasStrictSublinearGrowth_iff (h : ℝ → ℝ) :
    HasStrictSublinearGrowth h ↔
      ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∀ x : ℝ, |h x| ≤ C * (1 + |x| ^ ζ) := by rfl

/-- Any measurable function of strict sublinear growth satisfies `HasLinearGrowth`. -/
theorem HasStrictSublinearGrowth.hasLinearGrowth {h : ℝ → ℝ} (hm : Measurable h)
    (hh : HasStrictSublinearGrowth h) : HasLinearGrowth h := by
  obtain ⟨ζ, ⟨hζ0, hζ1⟩, C, hC, hb⟩ := hh
  refine ⟨hm, 2 * C, by positivity, fun x ↦ ?_⟩
  have hrpow : |x| ^ ζ ≤ 1 + |x| := by
    by_cases hx : |x| ≤ 1
    · exact (Real.rpow_le_rpow (abs_nonneg x) hx hζ0.le).trans
        (by rw [Real.one_rpow]; linarith [abs_nonneg x])
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hζ1.le).trans
        (by rw [Real.rpow_one]; linarith)
  calc
    |h x| ≤ C * (1 + (1 + |x|)) := (hb x).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    _ ≤ 2 * C * (1 + |x|) := by nlinarith [abs_nonneg x]

/-- Admissible nonlinear price impact function (`\label{def:admissible_impact_function}`). -/
def IsAdmissibleImpact (h : ℝ → ℝ) : Prop :=
  HasBoundedDeriv h ∧ HasStrictSublinearGrowth h

@[simp]
theorem isAdmissibleImpact_iff (h : ℝ → ℝ) :
    IsAdmissibleImpact h ↔ HasBoundedDeriv h ∧ HasStrictSublinearGrowth h := by rfl

/-- Every admissible impact function satisfies `HasLinearGrowth`. -/
theorem IsAdmissibleImpact.hasLinearGrowth {h : ℝ → ℝ} (hh : IsAdmissibleImpact h) :
    HasLinearGrowth h :=
  hh.1.hasLinearGrowth

/-- Nemytskii composition operator `v ↦ h ∘ v` on `ProgL2 ℱ P` under `HasLinearGrowth h`. -/
noncomputable def compProgL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {h : ℝ → ℝ} (hh : HasLinearGrowth h) (v : ProgL2 ℱ P) : ProgL2 ℱ P :=
  mkProgL2 (fun t ω ↦ h (progRep v t ω))
    (fun t₀ ↦ hh.1.comp (isProgressive_progRep v t₀))
    (by
      obtain ⟨C, _, hC⟩ := hh.2
      have hv_mem : MemLp (Function.uncurry (progRep v)) 2 (ambMeasure T P) :=
        (Lp.memLp (v : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq v).symm
      have hdom : MemLp (fun p : Set.Icc (0 : ℝ) T × Ω ↦ C * (1 + ‖progRep v p.1 p.2‖))
          2 (ambMeasure T P) :=
        ((memLp_const (1 : ℝ)).add hv_mem.norm).const_mul C
      exact hdom.mono' (hh.1.comp (measurable_progRep v)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact hC (progRep v p.1 p.2)))

/-- Almost-everywhere evaluation rule for `compProgL2`. -/
theorem compProgL2_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {h : ℝ → ℝ} (hh : HasLinearGrowth h) (v : ProgL2 ℱ P) :
    (compProgL2 ℱ P hh v : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ h ((v : Set.Icc (0 : ℝ) T × Ω → ℝ) p) :=
  (mkProgL2_coeFn _ _ _).trans ((progRep_ae_eq v).mono fun _ hp ↦ congrArg h hp)

/-- Global `L²` Lipschitz bound `‖h(u) - h(v)‖ ≤ K ‖u - v‖` on `ProgL2 ℱ P`. -/
theorem norm_compProgL2_sub_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {K : ℝ≥0} {h : ℝ → ℝ} (hK : LipschitzWith K h) (hh : HasLinearGrowth h)
    (u v : ProgL2 ℱ P) :
    ‖compProgL2 ℱ P hh u - compProgL2 ℱ P hh v‖ ≤ (K : ℝ) * ‖u - v‖ := by
  have hsq : ‖compProgL2 ℱ P hh u - compProgL2 ℱ P hh v‖ ^ 2 ≤ ((K : ℝ) * ‖u - v‖) ^ 2 := by
    have hn : ‖u - v‖ ^ 2 = ∫ x, (((u - v : ProgL2 ℱ P) : Lp ℝ 2 (ambMeasure T P)) x) ^ 2
        ∂(ambMeasure T P) :=
      (integral_sq_lp_two ((u - v : ProgL2 ℱ P) : Lp ℝ 2 (ambMeasure T P))).symm
    change ‖((compProgL2 ℱ P hh u - compProgL2 ℱ P hh v : ProgL2 ℱ P) :
      Lp ℝ 2 (ambMeasure T P))‖ ^ 2 ≤ _
    rw [← integral_sq_lp_two, mul_pow, hn, ← integral_const_mul]
    have hae_l := (Lp.coeFn_sub (compProgL2 ℱ P hh u : Lp ℝ 2 (ambMeasure T P))
      (compProgL2 ℱ P hh v : Lp ℝ 2 (ambMeasure T P))).trans
      ((compProgL2_coeFn ℱ P hh u).sub (compProgL2_coeFn ℱ P hh v))
    have hae_r := Lp.coeFn_sub (u : Lp ℝ 2 (ambMeasure T P)) (v : Lp ℝ 2 (ambMeasure T P))
    refine integral_mono_ae
      (Lp.memLp ((compProgL2 ℱ P hh u - compProgL2 ℱ P hh v : ProgL2 ℱ P) :
        Lp ℝ 2 (ambMeasure T P))).integrable_sq
      ((Lp.memLp ((u - v : ProgL2 ℱ P) : Lp ℝ 2 (ambMeasure T P))).integrable_sq.const_mul _) ?_
    filter_upwards [hae_l, hae_r] with p hpl hpr
    dsimp only [Pi.sub_apply] at hpl hpr
    change (((compProgL2 ℱ P hh u : Lp ℝ 2 (ambMeasure T P)) -
        (compProgL2 ℱ P hh v : Lp ℝ 2 (ambMeasure T P)) : Lp ℝ 2 (ambMeasure T P)) : _ → ℝ) p ^ 2 ≤
      (K : ℝ) ^ 2 * (((u : Lp ℝ 2 (ambMeasure T P)) -
        (v : Lp ℝ 2 (ambMeasure T P)) : Lp ℝ 2 (ambMeasure T P)) : _ → ℝ) p ^ 2
    rw [hpl, hpr, ← mul_pow]
    have hlip : |h ((u : _ → ℝ) p) - h ((v : _ → ℝ) p)| ≤
        (K : ℝ) * |(u : _ → ℝ) p - (v : _ → ℝ) p| := by
      simpa only [Real.dist_eq] using hK.dist_le_mul ((u : _ → ℝ) p) ((v : _ → ℝ) p)
    exact sq_le_sq.mpr (hlip.trans_eq (by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg K)]))
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg K.2 (norm_nonneg (u - v))))

/-- Bounded nonlinear multiplier `(z, u) ↦ m(z) u` on `ProgL2 ℱ P` for measurable `m` bounded by
`M`. -/
noncomputable def mulBoundedProgL2 (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    {m : ℝ → ℝ} (hm_meas : Measurable m) {M : ℝ} (hm_bdd : ∀ x, |m x| ≤ M)
    (z u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  mkProgL2 (fun t ω ↦ m (progRep z t ω) * progRep u t ω)
    (fun t₀ ↦ (hm_meas.comp (isProgressive_progRep z t₀)).mul (isProgressive_progRep u t₀))
    (by
      have hu_mem : MemLp (Function.uncurry (progRep u)) 2 (ambMeasure T P) :=
        (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm
      exact (hu_mem.norm.const_mul M).mono'
        ((hm_meas.comp (measurable_progRep z)).mul (measurable_progRep u)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hm_bdd _) (abs_nonneg _)))

/-- Almost-everywhere evaluation rule for `mulBoundedProgL2`. -/
theorem mulBoundedProgL2_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    {m : ℝ → ℝ} (hm_meas : Measurable m) {M : ℝ} (hm_bdd : ∀ x, |m x| ≤ M)
    (z u : ProgL2 ℱ P) :
    (mulBoundedProgL2 ℱ P hm_meas hm_bdd z u : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ m ((z : Set.Icc (0 : ℝ) T × Ω → ℝ) p) * (u : Set.Icc (0 : ℝ) T × Ω → ℝ) p :=
  (mkProgL2_coeFn _ _ _).trans (((progRep_ae_eq z).and (progRep_ae_eq u)).mono
    fun _ ⟨hpz, hpu⟩ ↦ by dsimp only [Function.uncurry] at hpz hpu ⊢; rw [hpz, hpu])

/-- Norm bound `‖m(z) u‖ ≤ M ‖u‖` for `mulBoundedProgL2`. -/
theorem norm_mulBoundedProgL2_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    {m : ℝ → ℝ} (hm_meas : Measurable m) {M : ℝ} (hm_bdd : ∀ x, |m x| ≤ M)
    (z u : ProgL2 ℱ P) :
    ‖mulBoundedProgL2 ℱ P hm_meas hm_bdd z u‖ ≤ M * ‖u‖ := by
  have hM : 0 ≤ M := (abs_nonneg (m 0)).trans (hm_bdd 0)
  have hsq : ‖mulBoundedProgL2 ℱ P hm_meas hm_bdd z u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    have hn : ‖u‖ ^ 2 = ∫ x, ((u : Lp ℝ 2 (ambMeasure T P)) x) ^ 2 ∂(ambMeasure T P) :=
      (integral_sq_lp_two (u : Lp ℝ 2 (ambMeasure T P))).symm
    change ‖(mulBoundedProgL2 ℱ P hm_meas hm_bdd z u : Lp ℝ 2 (ambMeasure T P))‖ ^ 2 ≤ _
    rw [← integral_sq_lp_two, mul_pow, hn, ← integral_const_mul]
    refine integral_mono_ae
      (Lp.memLp (mulBoundedProgL2 ℱ P hm_meas hm_bdd z u :
        Lp ℝ 2 (ambMeasure T P))).integrable_sq
      ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_sq.const_mul _) ?_
    filter_upwards [mulBoundedProgL2_coeFn ℱ P hm_meas hm_bdd z u] with p hp
    rw [hp, mul_pow, ← sq_abs (m _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm_bdd _) 2) (sq_nonneg _)
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (mul_nonneg hM (norm_nonneg u)))
end DistortionAndImpact

section GainFunctional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Effective execution price `S^u_t := S_t + (γ / 2) u_t + h(Z^u_t)` in `ProgL2 ℱ P`
(`\label{eq:effective_price}`). -/
noncomputable def effectivePrice (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (S g u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  S + (γ / 2) • u + compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)

/-- Definitional unfolding of `effectivePrice`. -/
theorem effectivePrice_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (S g u : ProgL2 ℱ P) :
    effectivePrice ℱ P γ hG hh S g u =
      S + (γ / 2) • u + compProgL2 ℱ P hh (distortionProcess ℱ P hG g u) := by rfl

/-- Asset alpha-signal `α_t := E_t[S_T - S_t]` realized in `ProgL2 ℱ P`
(`\label{eq:def_alpha_signal}`). -/
noncomputable def alphaSignal (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (S : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) : ProgL2 ℱ P :=
  progCondExpL2 ℱ P (liftOmegaL2 T P S_T) - S

/-- Definitional unfolding of `alphaSignal`. -/
theorem alphaSignal_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [SFinite P] (S : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    alphaSignal ℱ P S S_T = progCondExpL2 ℱ P (liftOmegaL2 T P S_T) - S := by rfl

/-- Slicewise `ℱ t`-conditional expectation characterization `α_t = E_t[S_T - S_t]`
(`\label{eq:def_alpha_signal}`). -/
theorem ae_time_alphaSignal_ae_eq (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (S : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) :
    ∀ᵐ t : Set.Icc (0 : ℝ) T ∂(timeMeasure T),
      (fun ω ↦ (alphaSignal ℱ P S S_T : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) =ᵐ[P]
        P[fun ω ↦ (S_T : Ω → ℝ) ω - (S : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) | ℱ t] := by
  have hS_int : Integrable (S : Set.Icc (0 : ℝ) T × Ω → ℝ) ((timeMeasure T).prod P) := by
    rw [← ambMeasure_def]; exact (Lp.memLp (S : Lp ℝ 2 (ambMeasure T P))).integrable one_le_two
  have hST_int : Integrable (S_T : Ω → ℝ) P := (Lp.memLp S_T).integrable one_le_two
  have hsub : (alphaSignal ℱ P S S_T : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[(timeMeasure T).prod P]
      (progCondExpL2 ℱ P (liftOmegaL2 T P S_T) : Set.Icc (0 : ℝ) T × Ω → ℝ) -
        (S : Set.Icc (0 : ℝ) T × Ω → ℝ) := by
    rw [← ambMeasure_def]
    exact Lp.coeFn_sub (progCondExpL2 ℱ P (liftOmegaL2 T P S_T) : Lp ℝ 2 (ambMeasure T P))
      (S : Lp ℝ 2 (ambMeasure T P))
  have hSrep : Function.uncurry (progRep S) =ᵐ[(timeMeasure T).prod P]
      (S : Set.Icc (0 : ℝ) T × Ω → ℝ) := by
    rw [← ambMeasure_def]; exact progRep_ae_eq S
  filter_upwards [Measure.ae_ae_of_ae_prod hsub,
    ae_time_progCondExpL2_liftOmegaL2_ae_eq_condExp ℱ P S_T,
    Measure.ae_ae_of_ae_prod hSrep, hS_int.prod_right_ae] with t htsub htce htSrep htS_int
  have hce_S : P[fun ω ↦ (S : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) | ℱ t] =ᵐ[P]
      fun ω ↦ (S : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) := by
    have htSrep' : (fun ω ↦ progRep S t ω) =ᵐ[P]
        fun ω ↦ (S : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) := htSrep
    have hce_rep : P[fun ω ↦ progRep S t ω | ℱ t] = fun ω ↦ progRep S t ω :=
      condExp_of_stronglyMeasurable (ℱ.le t)
        ((isProgressive_progRep S).adapted t).stronglyMeasurable
        (htS_int.congr htSrep'.symm)
    exact (condExp_congr_ae htSrep'.symm).trans ((EventuallyEq.of_eq hce_rep).trans htSrep')
  exact EventuallyEq.trans htsub
    ((EventuallyEq.sub htce hce_S.symm).trans (condExp_sub hST_int htS_int (ℱ t)).symm)

/-- Price impact cost process `I^u_t := (γ / 2) u_t + h(Z^u_t)` in `ProgL2 ℱ P`
(`\label{eq:def_impact_costs}`). -/
noncomputable def impactCost (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (g u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  (γ / 2) • u + compProgL2 ℱ P hh (distortionProcess ℱ P hG g u)

/-- Definitional unfolding of `impactCost`. -/
theorem impactCost_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (g u : ProgL2 ℱ P) :
    impactCost ℱ P γ hG hh g u =
      (γ / 2) • u + compProgL2 ℱ P hh (distortionProcess ℱ P hG g u) := by rfl

/-- Profit-and-Loss functional `PnL(u) := ⟪α - I^u, u⟫_ℝ = E[∫_0^T (α_t - I^u_t) u_t dt]`
(`Nonlinear_Impact_paper.tex`, line 657). -/
noncomputable def pnlFunctional (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (α g u : ProgL2 ℱ P) : ℝ :=
  ⟪α - impactCost ℱ P γ hG hh g u, u⟫_ℝ

theorem pnlFunctional_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (α g u : ProgL2 ℱ P) :
    pnlFunctional ℱ P γ hG hh α g u = ⟪α - impactCost ℱ P γ hG hh g u, u⟫_ℝ := by rfl

/-- Iterated expectation-time integral representation of `pnlFunctional`. -/
theorem pnlFunctional_eq_integral (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (γ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (α g u : ProgL2 ℱ P) :
    pnlFunctional ℱ P γ hG hh α g u =
      ∫ ω, (∫ t : Set.Icc (0 : ℝ) T,
        ((α : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) -
          (impactCost ℱ P γ hG hh g u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) *
          (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) ∂(timeMeasure T)) ∂P := by
  rw [pnlFunctional, inner_progL2_eq]; refine integral_congr_ae ?_
  filter_upwards [ae_omega_ae_time (Lp.coeFn_sub (α : Lp ℝ 2 (ambMeasure T P))
    (impactCost ℱ P γ hG hh g u : Lp ℝ 2 (ambMeasure T P)))] with ω hω
  refine integral_congr_ae (hω.mono fun t ht ↦ ?_)
  dsimp only [Pi.sub_apply] at ht
  change (((α : Lp ℝ 2 (ambMeasure T P)) -
      (impactCost ℱ P γ hG hh g u : Lp ℝ 2 (ambMeasure T P)) : Lp ℝ 2 (ambMeasure T P)) :
      Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) * _ = _
  rw [ht]

/-- Raw revenue-risk performance functional `𝒥(u)` defined directly from `S^u` and `X^u`
(`\label{eq:gain_functional}`). -/
noncomputable def rawGainFunctional (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h) (S : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (g u : ProgL2 ℱ P) : ℝ :=
  ∫ ω, (-(∫ t : Set.Icc (0 : ℝ) T,
        (effectivePrice ℱ P γ hG hh S g u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) *
          (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) ∂(timeMeasure T)) +
      (terminalInventory ℱ P hT X₀ u : Ω → ℝ) ω * (S_T : Ω → ℝ) ω -
      (φ / 2) * (∫ t : Set.Icc (0 : ℝ) T,
        ((inventoryProcess ℱ P X₀ u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)) -
      (ϱ / 2) * ((terminalInventory ℱ P hT X₀ u : Ω → ℝ) ω) ^ 2) ∂P

/-- Alpha-impact tradeoff gain functional `𝒥(u)` on `ProgL2 ℱ P`
(`\label{eq:gain_functional_alpha_impact_cost_trade_of}` and `\label{eq:J_def_rewrite}`). -/
noncomputable def gainFunctional (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) : ℝ :=
  ⟪α, u⟫_ℝ - (γ / 2) * ‖u‖ ^ 2 -
    ⟪compProgL2 ℱ P hh (distortionProcess ℱ P hG g u), u⟫_ℝ -
    (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 -
    (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 +
    X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P

theorem gainFunctional_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u =
      ⟪α, u⟫_ℝ - (γ / 2) * ‖u‖ ^ 2 -
        ⟪compProgL2 ℱ P hh (distortionProcess ℱ P hG g u), u⟫_ℝ -
        (φ / 2) * ‖inventoryProcess ℱ P X₀ u‖ ^ 2 -
        (ϱ / 2) * ‖terminalInventory ℱ P hT X₀ u‖ ^ 2 +
        X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P := by rfl

/-- Explicit expectation-integral representation of `gainFunctional` matching equation `(2.8)`
(`\label{eq:gain_functional_alpha_impact_cost_trade_of}`). -/
theorem gainFunctional_eq_integral (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u : ProgL2 ℱ P) :
    gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u =
      (∫ ω, ((∫ t : Set.Icc (0 : ℝ) T,
          ((α : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) -
            (impactCost ℱ P γ hG hh g u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) *
            (u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) ∂(timeMeasure T)) -
        (φ / 2) * (∫ t : Set.Icc (0 : ℝ) T,
          ((inventoryProcess ℱ P X₀ u : Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω)) ^ 2 ∂(timeMeasure T)) -
        (ϱ / 2) * ((terminalInventory ℱ P hT X₀ u : Ω → ℝ) ω) ^ 2) ∂P) +
      X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P := by
  have hpnl : ⟪α, u⟫_ℝ - (γ / 2) * ‖u‖ ^ 2 -
      ⟪compProgL2 ℱ P hh (distortionProcess ℱ P hG g u), u⟫_ℝ =
      pnlFunctional ℱ P γ hG hh α g u := by
    rw [pnlFunctional, impactCost, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have hi1 : Integrable (fun ω ↦ ∫ t : Set.Icc (0 : ℝ) T,
      ((α : _ → ℝ) (t, ω) - (impactCost ℱ P γ hG hh g u : _ → ℝ) (t, ω)) * (u : _ → ℝ) (t, ω)
      ∂(timeMeasure T)) P := by
    have hprod : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
        ((α - impactCost ℱ P γ hG hh g u : ProgL2 ℱ P) : _ → ℝ) p * (u : _ → ℝ) p)
        ((timeMeasure T).prod P) := by
      rw [← ambMeasure_def]
      exact (Lp.memLp ((α - impactCost ℱ P γ hG hh g u : ProgL2 ℱ P) :
        Lp ℝ 2 (ambMeasure T P))).integrable_mul (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P)))
    refine hprod.integral_prod_right.congr ?_
    filter_upwards [ae_omega_ae_time (Lp.coeFn_sub (α : Lp ℝ 2 (ambMeasure T P))
      (impactCost ℱ P γ hG hh g u : Lp ℝ 2 (ambMeasure T P)))] with ω hω
    refine integral_congr_ae (hω.mono fun t ht ↦ ?_)
    dsimp only [Pi.sub_apply] at ht
    change (((α : Lp ℝ 2 (ambMeasure T P)) -
        (impactCost ℱ P γ hG hh g u : Lp ℝ 2 (ambMeasure T P)) : Lp ℝ 2 (ambMeasure T P)) :
        Set.Icc (0 : ℝ) T × Ω → ℝ) (t, ω) * _ = _
    rw [ht]
  have hi2 : Integrable (pathL2Sq (inventoryProcess ℱ P X₀ u)) P :=
    integrable_pathL2Sq (inventoryProcess ℱ P X₀ u)
  have hi3 : Integrable (fun ω ↦ ((terminalInventory ℱ P hT X₀ u : Ω → ℝ) ω) ^ 2) P :=
    (Lp.memLp (terminalInventory ℱ P hT X₀ u)).integrable_sq
  rw [gainFunctional, hpnl, pnlFunctional_eq_integral, ← integral_pathL2Sq_eq_norm_sq,
    ← integral_sq_lp_two (terminalInventory ℱ P hT X₀ u), ← integral_const_mul (φ / 2),
    ← integral_const_mul (ϱ / 2)]
  simp_rw [← pathL2Sq_def (inventoryProcess ℱ P X₀ u)]
  have hsub2 := integral_sub (f := fun ω ↦
      (∫ t : Set.Icc (0 : ℝ) T,
        ((α : _ → ℝ) (t, ω) - (impactCost ℱ P γ hG hh g u : _ → ℝ) (t, ω)) *
          (u : _ → ℝ) (t, ω) ∂(timeMeasure T)) -
      (φ / 2) * pathL2Sq (inventoryProcess ℱ P X₀ u) ω)
    (hi1.sub (hi2.const_mul (φ / 2))) (hi3.const_mul (ϱ / 2))
  have hsub1 := integral_sub hi1 (hi2.const_mul (φ / 2))
  linarith

/-- Equivalence `(2.6) = (2.8)` between `rawGainFunctional` and `gainFunctional` with
`α = alphaSignal ℱ P S S_T` (`\label{eq:gain_functional}` and
`\label{eq:gain_functional_alpha_impact_cost_trade_of}`). -/
theorem rawGainFunctional_eq_gainFunctional (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (S : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (g u : ProgL2 ℱ P) :
    rawGainFunctional ℱ P hT X₀ γ φ ϱ hG hh S S_T g u =
      gainFunctional ℱ P hT X₀ γ φ ϱ hG hh (alphaSignal ℱ P S S_T) g S_T u := by
  let S_eff := effectivePrice ℱ P γ hG hh S g u
  let X_T := terminalInventory ℱ P hT X₀ u
  have hiA : Integrable (fun ω ↦ -(∫ t : Set.Icc (0 : ℝ) T,
      (S_eff : _ → ℝ) (t, ω) * (u : _ → ℝ) (t, ω) ∂(timeMeasure T))) P := by
    have hp : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ (S_eff : _ → ℝ) p * (u : _ → ℝ) p)
        ((timeMeasure T).prod P) := by
      rw [← ambMeasure_def]
      exact (Lp.memLp (S_eff : Lp ℝ 2 (ambMeasure T P))).integrable_mul
        (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P)))
    exact hp.integral_prod_right.neg
  have hiB : Integrable (fun ω ↦ (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω) P :=
    (Lp.memLp X_T).integrable_mul (Lp.memLp S_T)
  have hiC : Integrable (pathL2Sq (inventoryProcess ℱ P X₀ u)) P :=
    integrable_pathL2Sq (inventoryProcess ℱ P X₀ u)
  have hiD : Integrable (fun ω ↦ ((X_T : Ω → ℝ) ω) ^ 2) P := (Lp.memLp X_T).integrable_sq
  rw [rawGainFunctional]
  simp_rw [← pathL2Sq_def (inventoryProcess ℱ P X₀ u)]
  change (∫ ω, (-(∫ t : Set.Icc (0 : ℝ) T,
      (S_eff : _ → ℝ) (t, ω) * (u : _ → ℝ) (t, ω) ∂(timeMeasure T)) +
      (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω -
      (φ / 2) * pathL2Sq (inventoryProcess ℱ P X₀ u) ω -
      (ϱ / 2) * ((X_T : Ω → ℝ) ω) ^ 2) ∂P) = _
  have h1 := integral_sub (f := fun ω ↦
      -(∫ t : Set.Icc (0 : ℝ) T, (S_eff : _ → ℝ) (t, ω) * (u : _ → ℝ) (t, ω) ∂(timeMeasure T)) +
      (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω -
      (φ / 2) * pathL2Sq (inventoryProcess ℱ P X₀ u) ω)
    ((hiA.add hiB).sub (hiC.const_mul (φ / 2))) (hiD.const_mul (ϱ / 2))
  have h2 := integral_sub (f := fun ω ↦
      -(∫ t : Set.Icc (0 : ℝ) T, (S_eff : _ → ℝ) (t, ω) * (u : _ → ℝ) (t, ω) ∂(timeMeasure T)) +
      (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω)
    (hiA.add hiB) (hiC.const_mul (φ / 2))
  have h3 := integral_add hiA hiB
  rw [h1, h2, h3, integral_neg, ← inner_progL2_eq S_eff u,
    integral_const_mul, integral_pathL2Sq_eq_norm_sq, integral_const_mul,
    integral_sq_lp_two X_T]
  have hterm : ∫ ω, (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω ∂P =
      X₀ * ∫ ω, (S_T : Ω → ℝ) ω ∂P +
        ⟪progCondExpL2 ℱ P (liftOmegaL2 T P S_T), u⟫_ℝ := by
    let tMax : Set.Icc (0 : ℝ) T := ⟨T, ⟨hT, le_rfl⟩⟩
    have hXT_ae : (fun ω ↦ (X_T : Ω → ℝ) ω * (S_T : Ω → ℝ) ω) =ᵐ[P]
        fun ω ↦ X₀ * (S_T : Ω → ℝ) ω +
          (inventoryChangeAt ℱ P tMax u : Ω → ℝ) ω * (S_T : Ω → ℝ) ω := by
      filter_upwards [Lp.coeFn_add (Lp.const 2 P X₀) (inventoryChangeAt ℱ P tMax u),
        Lp.coeFn_const 2 P X₀] with ω hadd hc
      dsimp only [X_T, terminalInventory, inventoryAt, Pi.add_apply,
        Function.const_apply] at hadd hc ⊢
      rw [hadd, hc, add_mul]
    rw [integral_congr_ae hXT_ae,
      integral_add (g := fun ω ↦ (inventoryChangeAt ℱ P tMax u : Ω → ℝ) ω * (S_T : Ω → ℝ) ω)
        (((Lp.memLp S_T).integrable one_le_two).const_mul X₀)
        ((Lp.memLp (inventoryChangeAt ℱ P tMax u)).integrable_mul (Lp.memLp S_T)),
      integral_const_mul]
    congr 1
    rw [real_inner_comm, inner_progCondExpL2_right]
    let fprod : Set.Icc (0 : ℝ) T × Ω → ℝ :=
      fun p ↦ (u : _ → ℝ) p * (liftOmegaL2 T P S_T : _ → ℝ) p
    have hprod_int : Integrable fprod ((timeMeasure T).prod P) := by
      rw [← ambMeasure_def]
      exact (Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).integrable_mul
        (Lp.memLp (liftOmegaL2 T P S_T))
    have hmeas : ∫ p, fprod p ∂(ambMeasure T P) = ∫ p, fprod p ∂((timeMeasure T).prod P) :=
      congrArg (fun μ ↦ ∫ p, fprod p ∂μ) (ambMeasure_def T P)
    change _ = ∫ p, fprod p ∂(ambMeasure T P)
    rw [hmeas, integral_prod_symm _ hprod_int]
    refine integral_congr_ae ?_
    filter_upwards [inventoryChangeAt_coeFn ℱ P tMax u,
      ae_omega_ae_time (liftOmegaL2_coeFn T P S_T)] with ω hchg hlift
    have hIic : (Set.Iic tMax : Set (Set.Icc (0 : ℝ) T)) = Set.univ := by
      ext s; exact ⟨fun _ ↦ trivial, fun _ ↦ s.2.2⟩
    rw [hchg, hIic, Measure.restrict_univ, ← integral_mul_const]
    exact integral_congr_ae (hlift.mono fun s hs ↦ by dsimp only [fprod] at hs ⊢; rw [hs])
  have heff : ⟪S_eff, u⟫_ℝ = ⟪S, u⟫_ℝ + (γ / 2) * ‖u‖ ^ 2 +
      ⟪compProgL2 ℱ P hh (distortionProcess ℱ P hG g u), u⟫_ℝ := by
    dsimp only [S_eff, effectivePrice]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hterm, heff, gainFunctional, alphaSignal, inner_sub_left]; ring

end GainFunctional

section FredholmAndOptimality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Nonlinear operator `𝐀(u) := h(Z^u) + 𝐆^*(h'(Z^u) u)` on `ProgL2 ℱ P`
(`\label{eq:def_A_operator}`). -/
noncomputable def nonlinearOp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g u : ProgL2 ℱ P) : ProgL2 ℱ P :=
  let z := distortionProcess ℱ P hG g u
  compProgL2 ℱ P hh.hasLinearGrowth z +
    volterraAdjoint ℱ P hG
      (mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh) z u)

theorem nonlinearOp_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g u : ProgL2 ℱ P) :
    nonlinearOp ℱ P hG hh g u =
      compProgL2 ℱ P hh.hasLinearGrowth (distortionProcess ℱ P hG g u) +
        volterraAdjoint ℱ P hG
          (mulBoundedProgL2 ℱ P (measurable_deriv h) (abs_deriv_le_derivSupNorm hh)
            (distortionProcess ℱ P hG g u) u) := by rfl

/-- Hilbert-space monotonicity condition `⟪u - v, 𝐀(u) - 𝐀(v)⟫ ≥ 0` on `ProgL2 ℱ P`
(`\label{eq:definition_monotone}`). -/
def IsMonotoneOp (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g : ProgL2 ℱ P) : Prop :=
  ∀ u v : ProgL2 ℱ P,
    0 ≤ ⟪u - v, nonlinearOp ℱ P hG hh g u - nonlinearOp ℱ P hG hh g v⟫_ℝ

@[simp]
theorem isMonotoneOp_iff (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (g : ProgL2 ℱ P) :
    IsMonotoneOp ℱ P hG hh g ↔
      ∀ u v : ProgL2 ℱ P,
        0 ≤ ⟪u - v, nonlinearOp ℱ P hG hh g u - nonlinearOp ℱ P hG hh g v⟫_ℝ := by rfl

/-- The identity impact function `id : ℝ → ℝ` satisfies `HasBoundedDeriv`. -/
theorem hasBoundedDeriv_id : HasBoundedDeriv (id : ℝ → ℝ) :=
  ⟨differentiable_id, ⟨1, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- For linear impact `h = id`, `𝐀(u) = g + 𝐆 u + 𝐆^* u` (`Nonlinear_Impact_paper.tex`,
Remark 2.5). -/
theorem nonlinearOp_id (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G) (g u : ProgL2 ℱ P) :
    nonlinearOp ℱ P hG hasBoundedDeriv_id g u =
      g + volterraOp ℱ P hG u + volterraAdjoint ℱ P hG u := by
  dsimp only [nonlinearOp]
  have hcomp : compProgL2 ℱ P hasBoundedDeriv_id.hasLinearGrowth
      (distortionProcess ℱ P hG g u) = distortionProcess ℱ P hG g u := by
    rw [progL2_ext_ae]; exact compProgL2_coeFn ℱ P _ _
  have hmul : mulBoundedProgL2 ℱ P (measurable_deriv (id : ℝ → ℝ))
      (abs_deriv_le_derivSupNorm hasBoundedDeriv_id) (distortionProcess ℱ P hG g u) u = u := by
    rw [progL2_ext_ae]
    exact (mulBoundedProgL2_coeFn ℱ P _ _ _ u).trans
      (Eventually.of_forall fun p ↦ by simp)
  rw [hcomp, hmul, distortionProcess_def]

/-- For linear impact `h = id`, monotonicity of `𝐀` is equivalent to positive semi-definiteness of
`𝐆` (`\label{eq:sdp_operator_def}`). -/
theorem isMonotoneOp_id_iff_isPosSemidefKernel (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (g : ProgL2 ℱ P) :
    IsMonotoneOp ℱ P hG hasBoundedDeriv_id g ↔ IsPosSemidefKernel ℱ P hG := by
  rw [isPosSemidefKernel_iff_add_adjoint]
  have hdiff : ∀ u v : ProgL2 ℱ P,
      nonlinearOp ℱ P hG hasBoundedDeriv_id g u - nonlinearOp ℱ P hG hasBoundedDeriv_id g v =
        (volterraOp ℱ P hG + volterraAdjoint ℱ P hG) (u - v) := fun u v ↦ by
    rw [nonlinearOp_id, nonlinearOp_id, add_apply, map_sub, map_sub]; abel
  simp_rw [IsMonotoneOp, hdiff]
  refine ⟨fun h w ↦ by simpa using h w 0, fun h u v ↦ h (u - v)⟩

/-- Soft-penalization Volterra kernel `H_{φ,ϱ}(t, s) := (φ (T - t) + ϱ) 1_{s < t}`
(`\label{eq:kernel_H}`). -/
noncomputable def penaltyKernel (T φ ϱ : ℝ) : ℝ → ℝ → ℝ :=
  fun t s ↦ if s < t then φ * (T - t) + ϱ else 0

@[simp]
theorem penaltyKernel_apply (T φ ϱ t s : ℝ) :
    penaltyKernel T φ ϱ t s = if s < t then φ * (T - t) + ϱ else 0 := by rfl

/-- `penaltyKernel T φ ϱ` is an admissible Volterra propagator for all `T φ ϱ : ℝ`. -/
theorem isAdmissibleKernel_penaltyKernel (T φ ϱ : ℝ) :
    IsAdmissibleKernel T (penaltyKernel T φ ϱ) := by
  rw [isAdmissibleKernel_iff]
  let B : ℝ := |φ| * |T| + |ϱ|
  refine ⟨Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    (measurable_subtype_coe.comp measurable_fst))
    (((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).const_mul φ).add
      measurable_const) measurable_const,
    ⟨max T 0 * B ^ 2, fun t ht ↦ ?_⟩⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB_pt : ∀ s : ℝ, |penaltyKernel T φ ϱ t s| ^ 2 ≤ B ^ 2 := fun s ↦ by
    dsimp only [penaltyKernel]; split_ifs
    · refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hTt : |T - t| ≤ |T| := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg hT]; linarith [ht.1]
      exact (abs_add_le _ _).trans
        (by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hTt (abs_nonneg φ)) le_rfl)
    · rw [abs_zero, zero_pow two_ne_zero]; exact sq_nonneg B
  have haesm : AEStronglyMeasurable (fun s ↦ |penaltyKernel T φ ϱ t s| ^ 2)
      (volume.restrict (Set.Icc 0 t)) :=
    ((continuous_abs.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)).pow_const 2).aestronglyMeasurable
  have hdom : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Set.Icc 0 t) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint : IntegrableOn (fun s ↦ |penaltyKernel T φ ϱ t s| ^ 2) (Set.Icc 0 t) :=
    hdom.mono' haesm (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB_pt s)
  refine ⟨hint, (integral_mono hint hdom hB_pt).trans ?_⟩
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht.1]
  exact mul_le_mul_of_nonneg_right (ht.2.trans (le_max_left T 0)) (sq_nonneg B)

/-- `penaltyKernel T φ ϱ` satisfies the dual Volterra square-integrability condition `C_H^* < ∞`. -/
theorem isAdmissibleDualKernel_penaltyKernel (T φ ϱ : ℝ) :
    IsAdmissibleDualKernel T (penaltyKernel T φ ϱ) := by
  rw [isAdmissibleDualKernel_iff]
  let B : ℝ := |φ| * |T| + |ϱ|
  refine ⟨((isAdmissibleKernel_iff _ _).mp (isAdmissibleKernel_penaltyKernel T φ ϱ)).1,
    ⟨max T 0 * B ^ 2, fun t ht ↦ ?_⟩⟩
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB_pt : ∀ s ∈ Set.Icc t T, |penaltyKernel T φ ϱ s t| ^ 2 ≤ B ^ 2 := fun s hs ↦ by
    dsimp only [penaltyKernel]; split_ifs
    · refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hTs : |T - s| ≤ |T| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hT]; linarith [ht.1, hs.1]
      exact (abs_add_le _ _).trans
        (by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hTs (abs_nonneg φ)) le_rfl)
    · rw [abs_zero, zero_pow two_ne_zero]; exact sq_nonneg B
  have hm : Measurable (fun s : ℝ ↦ |penaltyKernel T φ ϱ s t| ^ 2) :=
    (continuous_abs.measurable.comp (Measurable.ite
      (measurableSet_lt measurable_const measurable_id)
      (((measurable_const.sub measurable_id).const_mul φ).add measurable_const)
      measurable_const)).pow_const 2
  have hdom : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Set.Icc t T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint : IntegrableOn (fun s ↦ |penaltyKernel T φ ϱ s t| ^ 2) (Set.Icc t T) :=
    hdom.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB_pt s hs)
  refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Icc hB_pt).trans ?_⟩
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  exact mul_le_mul_of_nonneg_right ((sub_le_self T ht.1).trans (le_max_left T 0)) (sq_nonneg B)

/-- Deterministic soft-penalty drift `(t, ω) ↦ X₀ (φ (T - t) + ϱ)` in `ProgL2 ℱ P`. -/
noncomputable def penaltyDrift (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ φ ϱ : ℝ) : ProgL2 ℱ P :=
  detProgL2 ℱ P (f := fun t : Set.Icc (0 : ℝ) T ↦ X₀ * (φ * (T - t.1) + ϱ))
    (by
      let B : ℝ := |X₀| * (|φ| * |T| + |ϱ|)
      have hm : Measurable (fun t : Set.Icc (0 : ℝ) T ↦ X₀ * (φ * (T - t.1) + ϱ)) :=
        (((measurable_const.sub measurable_subtype_coe).const_mul φ).add
          measurable_const).const_mul X₀
      exact (memLp_const (μ := timeMeasure T) B).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          have hT : 0 ≤ T := t.2.1.trans t.2.2
          have hTt : |T - t.1| ≤ |T| := by
            rw [abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg hT]; linarith [t.2.1]
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg X₀)
          rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hTt (abs_nonneg φ)) le_rfl))

/-- Almost-everywhere evaluation rule for `penaltyDrift`. -/
theorem penaltyDrift_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ φ ϱ : ℝ) :
    (penaltyDrift ℱ P X₀ φ ϱ : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ X₀ * (φ * (T - p.1.1) + ϱ) :=
  detProgL2_coeFn ℱ P _

/-- Penalized effective alpha-signal `α̃_t := α_t - X₀ (φ (T - t) + ϱ)` in `ProgL2 ℱ P`
(`\label{eq:effective_signal_with_soft_penalization}`). -/
noncomputable def effectiveSignal (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ φ ϱ : ℝ) (α : ProgL2 ℱ P) : ProgL2 ℱ P :=
  α - penaltyDrift ℱ P X₀ φ ϱ

theorem effectiveSignal_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ φ ϱ : ℝ) (α : ProgL2 ℱ P) :
    effectiveSignal ℱ P X₀ φ ϱ α = α - penaltyDrift ℱ P X₀ φ ϱ := by rfl

/-- Almost-everywhere evaluation rule for `effectiveSignal`. -/
theorem effectiveSignal_coeFn (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ φ ϱ : ℝ) (α : ProgL2 ℱ P) :
    (effectiveSignal ℱ P X₀ φ ϱ α : Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
      fun p ↦ (α : Set.Icc (0 : ℝ) T × Ω → ℝ) p - X₀ * (φ * (T - p.1.1) + ϱ) :=
  (Lp.coeFn_sub _ _).trans ((EventuallyEq.refl _ _).sub (penaltyDrift_coeFn ℱ P X₀ φ ϱ))

/-- Optimality predicate `𝒥(u_hat) = sup_{u ∈ ℒ²} 𝒥(u)` formulated via `IsMaxOn` on `Set.univ`
(`\label{eq:optimal_strategy}`). -/
def IsOptimalStrategy (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u_hat : ProgL2 ℱ P) : Prop :=
  IsMaxOn (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T) Set.univ u_hat

@[simp]
theorem isOptimalStrategy_iff (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u_hat : ProgL2 ℱ P) :
    IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat ↔
      IsMaxOn (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T) Set.univ u_hat := by rfl

/-- Universal-inequality characterization `∀ u, 𝒥(u) ≤ 𝒥(u_hat)` of `IsOptimalStrategy`. -/
theorem isOptimalStrategy_iff_forall_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P) (u_hat : ProgL2 ℱ P) :
    IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat ↔
      ∀ u : ProgL2 ℱ P,
        gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u ≤
          gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat :=
  ⟨fun h u ↦ h (mem_univ u), fun h u _ ↦ h u⟩

/-- Supremum characterization `𝒥(u_hat) = ⨆ u, 𝒥(u)` under `BddAbove`
(`\label{eq:optimal_strategy}`). -/
theorem isOptimalStrategy_iff_eq_iSup (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasLinearGrowth h)
    (α g : ProgL2 ℱ P) (S_T : Lp ℝ 2 P)
    (hbdd : BddAbove (Set.range (gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T)))
    (u_hat : ProgL2 ℱ P) :
    IsOptimalStrategy ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat ↔
      gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u_hat =
        ⨆ u : ProgL2 ℱ P, gainFunctional ℱ P hT X₀ γ φ ϱ hG hh α g S_T u := by
  rw [isOptimalStrategy_iff_forall_le]
  exact ⟨fun h ↦ le_antisymm (le_ciSup hbdd u_hat) (ciSup_le h),
    fun heq u ↦ (le_ciSup hbdd u).trans_eq heq.symm⟩

/-- Solution predicate for the nonlinear stochastic Fredholm equation
`γ u + 𝐀(u) + 𝐇_{φ,ϱ} u + 𝐇_{φ,ϱ}^* u = α - X₀ (φ (T - ·) + ϱ)` in `ProgL2 ℱ P`
(`\label{eq:nonlinearfredholm}`). -/
def IsFredholmSolution (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) : Prop :=
  γ • u + nonlinearOp ℱ P hG hh g u +
      volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
      volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u =
    effectiveSignal ℱ P X₀ φ ϱ α

@[simp]
theorem isFredholmSolution_iff (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) :
    IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u ↔
      γ • u + nonlinearOp ℱ P hG hh g u +
          volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
          volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u =
        effectiveSignal ℱ P X₀ φ ϱ α := by rfl

/-- `(dt ⊗ P)`-almost-everywhere characterization of `IsFredholmSolution` matching equation
`(2.15)` (`\label{eq:nonlinearfredholm}`). -/
theorem isFredholmSolution_iff_ae (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) :
    IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u ↔
      ((γ • u + nonlinearOp ℱ P hG hh g u +
          volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
          volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u : ProgL2 ℱ P) :
        Set.Icc (0 : ℝ) T × Ω → ℝ) =ᵐ[ambMeasure T P]
        fun p ↦ (α : Set.Icc (0 : ℝ) T × Ω → ℝ) p - X₀ * (φ * (T - p.1.1) + ϱ) := by
  rw [isFredholmSolution_iff, progL2_ext_ae]
  exact ⟨fun h ↦ h.trans (effectiveSignal_coeFn ℱ P X₀ φ ϱ α),
    fun h ↦ h.trans (effectiveSignal_coeFn ℱ P X₀ φ ϱ α).symm⟩

/-- Squared `L²` residual metric `E(u)` of the nonlinear stochastic Fredholm equation
(`Nonlinear_Impact_paper.tex`, lines 667–669). -/
noncomputable def fredholmResidualSq (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) : ℝ :=
  ‖γ • u + nonlinearOp ℱ P hG hh g u +
    volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
    volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u -
    effectiveSignal ℱ P X₀ φ ϱ α‖ ^ 2

theorem fredholmResidualSq_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) :
    fredholmResidualSq ℱ P X₀ γ φ ϱ hG hh α g u =
      ‖γ • u + nonlinearOp ℱ P hG hh g u +
        volterraOp ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u +
        volterraAdjoint ℱ P (isAdmissibleKernel_penaltyKernel T φ ϱ) u -
        effectiveSignal ℱ P X₀ φ ϱ α‖ ^ 2 := by rfl

/-- `fredholmResidualSq` vanishes if and only if `u` solves the nonlinear stochastic Fredholm
equation. -/
theorem fredholmResidualSq_eq_zero_iff (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (X₀ γ φ ϱ : ℝ)
    {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    {h : ℝ → ℝ} (hh : HasBoundedDeriv h) (α g u : ProgL2 ℱ P) :
    fredholmResidualSq ℱ P X₀ γ φ ϱ hG hh α g u = 0 ↔
      IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u := by
  rw [fredholmResidualSq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, isFredholmSolution_iff]

end FredholmAndOptimality

end Papers.arxiv_2503_04323
