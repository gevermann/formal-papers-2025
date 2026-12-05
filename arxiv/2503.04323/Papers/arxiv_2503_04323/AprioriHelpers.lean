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

public import Papers.arxiv_2503_04323.Optimality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 9 A Priori Constants and Conditional-Expectation Infrastructure

Slippage constants `aprioriForwardConst`, `aprioriDualConst`, and `aprioriDenomConst`,
deterministic forward/backward Volterra L² bounds, running path-norm estimates, and Fubini
product-space conditional-expectation identities supporting Section 9 (`arXiv:2503.04323v1`:
`\label{eq:def_c_h_k_constant}`, `\label{est_apriori}`, `\label{constant_Ctilde}`).

Source discrepancies: `aprioriDualConst` and `aprioriDenomConst` restore the `√(C_H^*)` factor
omitted
in unamended `(9.3)` and `(9.5)` of `arXiv:2503.04323v1`.
-/

public section
namespace Papers.arxiv_2503_04323
open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section AprioriConstants
/-- Forward Volterra kernel constant `C̃_{H,G} := √C_H + ‖h'‖_∞ √C_G`
(`\label{eq:def_c_h_k_constant}`). -/
noncomputable def aprioriForwardConst (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  Real.sqrt (kernelConst T (penaltyKernel T φ ϱ)) + derivSupNorm h * Real.sqrt (kernelConst T G)

/-- Definitional unfolding of `aprioriForwardConst` (`\label{eq:def_c_h_k_constant}`). -/
theorem aprioriForwardConst_def (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    aprioriForwardConst T φ ϱ G h = Real.sqrt (kernelConst T (penaltyKernel T φ ϱ)) +
      derivSupNorm h * Real.sqrt (kernelConst T G) := by rfl

/-- Nonnegativity of `aprioriForwardConst` under `HasBoundedDeriv h`. -/
theorem aprioriForwardConst_nonneg (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) : 0 ≤ aprioriForwardConst T φ ϱ G h := by
  rw [aprioriForwardConst_def]; have := derivSupNorm_nonneg hh; positivity

/-- Repaired dual Volterra kernel constant `D^*_{H,G} := √(C_H^*) + ‖h'‖_∞ √(C_G^*)` accounting
for both `𝐇_{φ,ϱ}^*` and `𝐆^*` in the pathwise `L²([0, T])` estimate (`\label{est_apriori}`). -/
noncomputable def aprioriDualConst (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  Real.sqrt (dualKernelConst T (penaltyKernel T φ ϱ)) +
    derivSupNorm h * Real.sqrt (dualKernelConst T G)

/-- Definitional unfolding of `aprioriDualConst` (`\label{est_apriori}`). -/
theorem aprioriDualConst_def (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    aprioriDualConst T φ ϱ G h = Real.sqrt (dualKernelConst T (penaltyKernel T φ ϱ)) +
      derivSupNorm h * Real.sqrt (dualKernelConst T G) := by rfl

/-- Nonnegativity of `aprioriDualConst` under `HasBoundedDeriv h`. -/
theorem aprioriDualConst_nonneg (T φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) {h : ℝ → ℝ}
    (hh : HasBoundedDeriv h) : 0 ≤ aprioriDualConst T φ ϱ G h := by
  rw [aprioriDualConst_def]; have := derivSupNorm_nonneg hh; positivity

/-- Repaired slippage denominator constant `C̃_γ` for the pathwise a priori bound
(`\label{constant_Ctilde}`). -/
noncomputable def aprioriDenomConst (T γ φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  γ - Real.sqrt T * (aprioriForwardConst T φ ϱ G h +
    Real.sqrt T * aprioriDualConst T φ ϱ G h *
      (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹ * aprioriForwardConst T φ ϱ G h)

/-- Definitional unfolding of `aprioriDenomConst` (`\label{constant_Ctilde}`). -/
theorem aprioriDenomConst_def (T γ φ ϱ : ℝ) (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    aprioriDenomConst T γ φ ϱ G h = γ - Real.sqrt T * (aprioriForwardConst T φ ϱ G h +
      Real.sqrt T * aprioriDualConst T φ ϱ G h *
        (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹ *
        aprioriForwardConst T φ ϱ G h) := by rfl

/-- Pathwise `L²([0, T])` norm written as `Real.sqrt (pathL2Sq u ω)`. -/
theorem pathL2Norm_eq_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} (u : ProgL2 ℱ P) (ω : Ω) :
    pathL2Norm u ω = Real.sqrt (pathL2Sq u ω) :=
  (Real.sqrt_sq (pathL2Norm_nonneg u ω)).symm.trans (congrArg Real.sqrt (sq_pathL2Norm u ω))
end AprioriConstants

section RepairedAprioriHelpers
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Equivalence between `∀ᵐ p ∂(ambMeasure T P)` and `∀ᵐ p ∂((timeMeasure T).prod P)`. -/
theorem ae_amb_iff {P : Measure Ω} {Q : Set.Icc (0 : ℝ) T × Ω → Prop} :
    (∀ᵐ p ∂(ambMeasure T P), Q p) ↔ ∀ᵐ p ∂((timeMeasure T).prod P), Q p :=
  (congrArg (fun ν ↦ ∀ᵐ p ∂ν, Q p) (ambMeasure_def T P)).to_iff

/-- Disintegration of `ambMeasure T P`-a.e. predicates into `P`-a.e. `ω` and `timeMeasure T`-a.e.
`s`. -/
theorem ae_om_time {P : Measure Ω} [SFinite P]
    {Q : Set.Icc (0 : ℝ) T × Ω → Prop} (hQ : ∀ᵐ p ∂(ambMeasure T P), Q p) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), Q (s, ω) :=
  Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae (ae_amb_iff.mp hQ))

/-- Product integrability of `(progRep u r.1 r.2)^2` on `(timeMeasure T).prod P`. -/
theorem integrable_progRep_sq {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) :
    Integrable (fun r : Set.Icc (0 : ℝ) T × Ω ↦ (progRep u r.1 r.2) ^ 2) ((timeMeasure T).prod P) :=
  ambMeasure_def T P ▸
    ((Lp.memLp (u : Lp ℝ 2 (ambMeasure T P))).ae_eq (progRep_ae_eq u).symm).integrable_sq

private theorem norm_toLp_two_eq_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ = Real.sqrt (∫ x, (f x) ^ 2 ∂ν) := by
  have hsq : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((hf.coeFn_toLp.mul hf.coeFn_toLp).mono fun _ hx ↦ by
      dsimp only [Pi.mul_apply] at hx; simp [hx, sq])
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz integrability and squared-integral inequality for two `L²` functions. -/
theorem sq_integral_mul_le_two {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f ν) (hg_m : AEStronglyMeasurable g ν)
    (hf : Integrable (fun x ↦ (f x) ^ 2) ν) (hg : Integrable (fun x ↦ (g x) ^ 2) ν) :
    Integrable (fun x ↦ f x * g x) ν ∧
      (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂ν) * ∫ x, (g x) ^ 2 ∂ν := by
  have hf2 := (memLp_two_iff_integrable_sq hf_m).mpr hf
  have hg2 := (memLp_two_iff_integrable_sq hg_m).mpr hg
  refine ⟨hf2.integrable_mul hg2, ?_⟩
  have hin : ∫ x, f x * g x ∂ν = ⟪hf2.toLp f, hg2.toLp g⟫_ℝ := by
    rw [L2.inner_def]; exact integral_congr_ae ((hf2.coeFn_toLp.mul hg2.coeFn_toLp).symm.mono
      fun _ hx ↦ by dsimp only [Pi.mul_apply] at hx; simp [hx, mul_comm])
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ((hin ▸ abs_real_inner_le_norm _ _) :
    |∫ x, f x * g x ∂ν| ≤ ‖hf2.toLp f‖ * ‖hg2.toLp g‖) 2
  rwa [sq_abs, mul_pow, norm_toLp_two_eq_sqrt hf2, norm_toLp_two_eq_sqrt hg2,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq

/-- `L²(ν)` norm upper bound predicate `eLpNorm f 2 ν ≤ ENNReal.ofReal B` together with
a.e. strong measurability. -/
def MemLpTwoLe {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) (B : ℝ) : Prop :=
  AEStronglyMeasurable f ν ∧ eLpNorm f 2 ν ≤ ENNReal.ofReal B

/-- Definitional characterization of `MemLpTwoLe`. -/
@[simp]
theorem memLpTwoLe_iff {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ) (B : ℝ) :
    MemLpTwoLe ν f B ↔ AEStronglyMeasurable f ν ∧ eLpNorm f 2 ν ≤ ENNReal.ofReal B := by rfl

/-- Construct `MemLpTwoLe` from an `L²`-integral square-root bound. -/
theorem memLpTwoLe_of_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ} {B : ℝ}
    (hf_m : AEStronglyMeasurable f ν) (hf_sq : Integrable (fun x ↦ (f x) ^ 2) ν)
    (hle : Real.sqrt (∫ x, (f x) ^ 2 ∂ν) ≤ B) : MemLpTwoLe ν f B := by
  have hf2 := (memLp_two_iff_integrable_sq hf_m).mpr hf_sq
  have hnorm : (eLpNorm f 2 ν).toReal ≤ B := by
    rw [← Lp.norm_toLp f hf2, norm_toLp_two_eq_sqrt hf2]; exact hle
  refine ⟨hf_m, ?_⟩
  rw [← ENNReal.ofReal_toReal hf2.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hnorm

/-- Extract square-integrability and `√(∫ f² dν) ≤ B` from `MemLpTwoLe`. -/
theorem memLpTwoLe_to_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : MemLpTwoLe ν f B) :
    Integrable (fun x ↦ (f x) ^ 2) ν ∧ Real.sqrt (∫ x, (f x) ^ 2 ∂ν) ≤ B := by
  have hf2 : MemLp f 2 ν := lt_of_le_of_lt hf.2 ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hf.1).mp hf2, ?_⟩
  rw [← norm_toLp_two_eq_sqrt hf2, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hB hf.2

/-- Triangle inequality for `MemLpTwoLe`. -/
theorem memLpTwoLe_add {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    {B₁ B₂ : ℝ} (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂) (hf : MemLpTwoLe ν f B₁) (hg : MemLpTwoLe ν g B₂) :
    MemLpTwoLe ν (fun x ↦ f x + g x) (B₁ + B₂) :=
  ⟨hf.1.add hg.1, (eLpNorm_add_le (f := f) (g := g) one_le_two).trans
    ((add_le_add hf.2 hg.2).trans (ENNReal.ofReal_add h1 h2).ge)⟩

/-- Positive scalar scaling for `MemLpTwoLe`. -/
theorem memLpTwoLe_cmul {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    {c B : ℝ} (hc : 0 ≤ c) (hf : MemLpTwoLe ν f B) : MemLpTwoLe ν (fun x ↦ c * f x) (c * B) :=
  ⟨hf.1.const_mul c, (eLpNorm_const_smul_le (c := c) (f := f)).trans
    (by rw [Real.eNorm_eq_ofReal hc, ENNReal.ofReal_mul hc]; exact mul_le_mul_right hf.2 _)⟩

/-- Pointwise a.e. monotonicity for nonnegative functions under `MemLpTwoLe`. -/
theorem memLpTwoLe_mono_ae {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    {B : ℝ} (hf_m : AEStronglyMeasurable f ν) (hle : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ g x)
    (hg : MemLpTwoLe ν g B) : MemLpTwoLe ν f B :=
  ⟨hf_m, (eLpNorm_mono_ae_real hf_m (hle.mono fun _ h ↦ by
    rw [Real.norm_of_nonneg h.1]; exact h.2)).trans hg.2⟩

/-- Measurable indicator restriction preserves `MemLpTwoLe`. -/
theorem memLpTwoLe_ite {α : Type*} [MeasurableSpace α] {ν : Measure α} {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) {f : α → ℝ} {B : ℝ} (hf : MemLpTwoLe ν f B) :
    MemLpTwoLe ν (fun x ↦ if x ∈ s then f x else 0) B := by
  have hm : AEStronglyMeasurable (fun x ↦ if x ∈ s then f x else 0) ν :=
    (hf.1.indicator hs).congr (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  exact ⟨hm, (eLpNorm_mono_ae hm (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; split_ifs <;> simp [abs_nonneg])).trans hf.2⟩

/-- Constant function bound in `MemLpTwoLe (timeMeasure T)`. -/
theorem memLpTwoLe_const_time {B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) :
    MemLpTwoLe (timeMeasure T) (fun _ ↦ B) (Real.sqrt T * B) := by
  refine ⟨aestronglyMeasurable_const, le_of_eq ?_⟩
  rw [eLpNorm_const' B two_ne_zero ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal hB,
    timeMeasure_univ_ennreal, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg hT (by norm_num), ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Deterministic forward Volterra integral `(detFwd K f)(v) = ∫_0^v K(v, s) f(s) ds`. -/
noncomputable def detFwd (K : ℝ → ℝ → ℝ) (f : Set.Icc (0 : ℝ) T → ℝ)
    (v : Set.Icc (0 : ℝ) T) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) T in Set.Iic v, K v.1 s.1 * f s ∂(timeMeasure T)

/-- Definitional unfolding of `detFwd`. -/
theorem detFwd_def (K : ℝ → ℝ → ℝ) (f : Set.Icc (0 : ℝ) T → ℝ) (v : Set.Icc (0 : ℝ) T) :
    detFwd K f v = ∫ s : Set.Icc (0 : ℝ) T in Set.Iic v, K v.1 s.1 * f s ∂(timeMeasure T) := by
  rfl

/-- Deterministic backward Volterra integral `(detBwd K f)(v) = ∫_v^T K(s, v) f(s) ds`. -/
noncomputable def detBwd (K : ℝ → ℝ → ℝ) (f : Set.Icc (0 : ℝ) T → ℝ)
    (v : Set.Icc (0 : ℝ) T) : ℝ :=
  ∫ s : Set.Icc (0 : ℝ) T in Set.Ici v, K s.1 v.1 * f s ∂(timeMeasure T)

/-- Definitional unfolding of `detBwd`. -/
theorem detBwd_def (K : ℝ → ℝ → ℝ) (f : Set.Icc (0 : ℝ) T → ℝ) (v : Set.Icc (0 : ℝ) T) :
    detBwd K f v = ∫ s : Set.Icc (0 : ℝ) T in Set.Ici v, K s.1 v.1 * f s ∂(timeMeasure T) := by
  rfl

/-- Forward slice square-integrability and `kernelConst T K` upper bound on `Set.Iic v`. -/
theorem integrableOn_Iic_kernel_sq {K : ℝ → ℝ → ℝ} (hK : IsAdmissibleKernel T K)
    (v : Set.Icc (0 : ℝ) T) : Integrable (fun s : Set.Icc (0 : ℝ) T ↦ (K v.1 s.1) ^ 2)
      ((timeMeasure T).restrict (Set.Iic v)) ∧
      (∫ s : Set.Icc (0 : ℝ) T in Set.Iic v, (K v.1 s.1) ^ 2 ∂(timeMeasure T)) ≤
        kernelConst T K := by
  have hind : (Set.Iic v).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (K v.1 s.1) ^ 2) =
      fun s ↦ (Set.Icc (0 : ℝ) v.1).indicator (fun r ↦ |K v.1 r| ^ 2) s.1 := by
    ext s; by_cases hs : s.1 ≤ v.1 <;>
      [simp [show s ∈ Set.Iic v from hs, show s.1 ∈ Set.Icc 0 v.1 from ⟨s.2.1, hs⟩];
       simp [show s ∉ Set.Iic v from hs, show s.1 ∉ Set.Icc 0 v.1 from fun h ↦ hs h.2]]
  refine ⟨(?_ : IntegrableOn _ _ _), ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Iic, hind, integrable_timeMeasure_iff]
    exact ((integrableOn_kernel_sq hK v.2).integrable_indicator measurableSet_Icc).integrableOn
  · rw [setIntegral_Iic_timeMeasure v (fun r ↦ (K v.1 r) ^ 2),
      show (fun r : ℝ ↦ (K v.1 r) ^ 2) = fun r ↦ |K v.1 r| ^ 2 by ext r; exact (sq_abs _).symm]
    exact setIntegral_sq_le_kernelConst hK v.2

/-- Backward slice square-integrability and `dualKernelConst T K` upper bound on `Set.Ici v`. -/
theorem integrableOn_Ici_dualKernel_sq {K : ℝ → ℝ → ℝ} (hKd : IsAdmissibleDualKernel T K)
    (v : Set.Icc (0 : ℝ) T) : Integrable (fun s : Set.Icc (0 : ℝ) T ↦ (K s.1 v.1) ^ 2)
      ((timeMeasure T).restrict (Set.Ici v)) ∧
      (∫ s : Set.Icc (0 : ℝ) T in Set.Ici v, (K s.1 v.1) ^ 2 ∂(timeMeasure T)) ≤
        dualKernelConst T K := by
  have hind : (Set.Ici v).indicator (fun s : Set.Icc (0 : ℝ) T ↦ (K s.1 v.1) ^ 2) =
      fun s ↦ (Set.Icc v.1 T).indicator (fun r ↦ |K r v.1| ^ 2) s.1 := by
    ext s; by_cases hs : v.1 ≤ s.1 <;>
      [simp [show s ∈ Set.Ici v from hs, show s.1 ∈ Set.Icc v.1 T from ⟨hs, s.2.2⟩];
       simp [show s ∉ Set.Ici v from hs, show s.1 ∉ Set.Icc v.1 T from fun h ↦ hs h.1]]
  refine ⟨(?_ : IntegrableOn _ _ _), ?_⟩
  · rw [← integrable_indicator_iff measurableSet_Ici, hind, integrable_timeMeasure_iff]
    exact ((integrableOn_dualKernel_sq hKd v.2).integrable_indicator measurableSet_Icc).integrableOn
  · rw [setIntegral_Ici_timeMeasure v (fun r ↦ (K r v.1) ^ 2),
      show (fun r : ℝ ↦ (K r v.1) ^ 2) = fun r ↦ |K r v.1| ^ 2 by ext r; exact (sq_abs _).symm]
    exact setIntegral_sq_le_dualKernelConst hKd v.2

/-- Deterministic `L²([0, T])` operator norm bound for `detFwd K`. -/
theorem detFwd_memLpTwoLe (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ} (hK : IsAdmissibleKernel T K)
    {f : Set.Icc (0 : ℝ) T → ℝ} (hf_m : Measurable f)
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) :
    Measurable (detFwd K f) ∧ MemLpTwoLe (timeMeasure T) (detFwd K f) (Real.sqrt T *
      Real.sqrt (kernelConst T K) * Real.sqrt (∫ s, (f s) ^ 2 ∂(timeMeasure T))) := by
  let μ := timeMeasure T; have hKm := ((isAdmissibleKernel_iff T K).mp hK).1
  have hm : Measurable (detFwd K f) := by
    have heq : detFwd K f = fun v ↦ ∫ s, (if s ≤ v then K v.1 s.1 * f s else 0) ∂μ :=
      funext fun v ↦ by
        dsimp only [detFwd]; rw [← integral_indicator measurableSet_Iic]
        exact integral_congr_ae (Eventually.of_forall fun s ↦ by by_cases hs : s ≤ v <;> simp [hs])
    rw [heq]; exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hKm.mul (hf_m.comp measurable_snd)) measurable_const).stronglyMeasurable.integral_prod_right'
      |>.measurable
  have hpt : ∀ v, (detFwd K f v) ^ 2 ≤ kernelConst T K * ∫ s, (f s) ^ 2 ∂μ := fun v ↦ by
    obtain ⟨hk_int, hk_le⟩ := integrableOn_Iic_kernel_sq hK v
    exact (sq_integral_mul_le_two
      (hKm.comp ((measurable_const (a := v)).prodMk measurable_id)).aestronglyMeasurable
      hf_m.aestronglyMeasurable hk_int hf_sq.integrableOn).2.trans
      (mul_le_mul hk_le (setIntegral_le_integral (s := Set.Iic v) hf_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _) (kernelConst_nonneg hT hK))
  have hint : Integrable (fun v ↦ (detFwd K f v) ^ 2) μ :=
    (integrable_const (kernelConst T K * ∫ s, (f s) ^ 2 ∂μ)).mono'
      (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v ↦
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt v))
  have hle : (∫ v, (detFwd K f v) ^ 2 ∂μ) ≤ T * (kernelConst T K * ∫ s, (f s) ^ 2 ∂μ) :=
    (integral_mono hint (integrable_const _) hpt).trans_eq
      (by rw [integral_const, smul_eq_mul, timeMeasure_univ hT])
  refine ⟨hm, memLpTwoLe_of_sqrt hm.aestronglyMeasurable hint ((Real.sqrt_le_sqrt hle).trans_eq ?_)⟩
  rw [Real.sqrt_mul hT, Real.sqrt_mul (kernelConst_nonneg hT hK), ← mul_assoc]

/-- Deterministic `L²([0, T])` operator norm bound for `detBwd K` using `√(T C_K)` via Fubini
duality against `detFwd K`. -/
theorem detBwd_memLpTwoLe (hT : 0 ≤ T) {K : ℝ → ℝ → ℝ} (hK_nn : ∀ v s, 0 ≤ K v s)
    (hK : IsAdmissibleKernel T K) (hKd : IsAdmissibleDualKernel T K) {f : Set.Icc (0 : ℝ) T → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ s, 0 ≤ f s)
    (hf_sq : Integrable (fun s ↦ (f s) ^ 2) (timeMeasure T)) :
    Measurable (detBwd K f) ∧ MemLpTwoLe (timeMeasure T) (detBwd K f) (Real.sqrt T *
      Real.sqrt (kernelConst T K) * Real.sqrt (∫ s, (f s) ^ 2 ∂(timeMeasure T))) := by
  let μ := timeMeasure T; have hKm := ((isAdmissibleKernel_iff T K).mp hK).1; let ψ := detBwd K f
  have hm : Measurable ψ := by
    have heq : ψ = fun v ↦ ∫ s, (if v ≤ s then K s.1 v.1 * f s else 0) ∂μ := funext fun v ↦ by
      dsimp only [ψ, detBwd]; rw [← integral_indicator measurableSet_Ici]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by by_cases hs : v ≤ s <;> simp [hs])
    rw [heq]; exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((hKm.comp (measurable_snd.prodMk measurable_fst)).mul (hf_m.comp measurable_snd))
      measurable_const).stronglyMeasurable.integral_prod_right'.measurable
  have hpt : ∀ v, (ψ v) ^ 2 ≤ dualKernelConst T K * ∫ s, (f s) ^ 2 ∂μ := fun v ↦ by
    obtain ⟨hk_int, hk_le⟩ := integrableOn_Ici_dualKernel_sq hKd v
    exact (sq_integral_mul_le_two
      (hKm.comp (measurable_id.prodMk (measurable_const (a := v)))).aestronglyMeasurable
      hf_m.aestronglyMeasurable hk_int hf_sq.integrableOn).2.trans
      (mul_le_mul hk_le (setIntegral_le_integral (s := Set.Ici v) hf_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _) (dualKernelConst_nonneg hT hKd))
  have hψ_sq : Integrable (fun v ↦ (ψ v) ^ 2) μ :=
    (integrable_const (dualKernelConst T K * ∫ s, (f s) ^ 2 ∂μ)).mono'
      (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt v))
  let J : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → ℝ :=
    fun q ↦ if q.1 ≤ q.2 then ψ q.1 * (K q.2.1 q.1.1 * f q.2) else 0
  have hJ_m : Measurable J := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    ((hm.comp measurable_fst).mul ((hKm.comp (measurable_snd.prodMk measurable_fst)).mul
      (hf_m.comp measurable_snd))) measurable_const
  have hJ_nn : ∀ q, 0 ≤ J q := fun q ↦ by
    dsimp only [J]; split_ifs
    · exact mul_nonneg (integral_nonneg fun s ↦ mul_nonneg (hK_nn s.1 _) (hf_nn s))
        (mul_nonneg (hK_nn _ _) (hf_nn _))
    · exact le_rfl
  have hJ_int : Integrable J (μ.prod μ) := by
    rw [integrable_prod_iff' hJ_m.aestronglyMeasurable]
    have hsl : ∀ s, Integrable (fun v ↦ J (v, s)) μ ∧ (∫ v, ‖J (v, s)‖ ∂μ) ≤ f s *
        (Real.sqrt (kernelConst T K) * Real.sqrt (∫ v, (ψ v) ^ 2 ∂μ)) := fun s ↦ by
      obtain ⟨hk_int, hk_le⟩ := integrableOn_Iic_kernel_sq hK s
      obtain ⟨hmul, hcs⟩ := sq_integral_mul_le_two (ν := μ.restrict (Set.Iic s))
        (hKm.comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
        hm.aestronglyMeasurable hk_int hψ_sq.integrableOn
      have heq_fn : (fun v ↦ J (v, s)) =
          fun v ↦ f s * (Set.Iic s).indicator (fun r : Set.Icc (0 : ℝ) T ↦ K s.1 r.1 * ψ r) v := by
        ext v; dsimp only [J]; by_cases hv : v ≤ s <;> simp [hv]; ring
      have hnorm_eq : (∫ v, ‖J (v, s)‖ ∂μ) = f s * ∫ v in Set.Iic s, K s.1 v.1 * ψ v ∂μ := by
        rw [integral_congr_ae (Eventually.of_forall fun v ↦ Real.norm_of_nonneg (hJ_nn (v, s))),
          heq_fn, integral_const_mul, integral_indicator measurableSet_Iic]
      exact ⟨heq_fn ▸ ((integrable_indicator_iff measurableSet_Iic).mpr hmul).const_mul (f s),
        hnorm_eq.trans_le (mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul
          hk_le (setIntegral_le_integral (s := Set.Iic s) hψ_sq (Eventually.of_forall fun _ ↦
            sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _) (kernelConst_nonneg hT hK)))
          ).trans_eq (Real.sqrt_mul (kernelConst_nonneg hT hK) _)) (hf_nn s))⟩
    refine ⟨Eventually.of_forall fun s ↦ (hsl s).1,
      ((((memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable).mpr hf_sq).integrable
        one_le_two).mul_const _).mono'
        (hJ_m.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦
          (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).trans_le (hsl s).2)⟩
  have hfub : ∫ v, (ψ v) ^ 2 ∂μ = ∫ s, f s * detFwd K ψ s ∂μ := by
    calc ∫ v, (ψ v) ^ 2 ∂μ = ∫ q, J q ∂(μ.prod μ) := by
          rw [integral_prod _ hJ_int]; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          dsimp only; rw [sq]; nth_rw 2 [show ψ v = ∫ s in Set.Ici v, K s.1 v.1 * f s ∂μ from rfl]
          rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
          exact integral_congr_ae (Eventually.of_forall fun s ↦ by
            dsimp only [J]; by_cases hs : v ≤ s <;> simp [hs])
      _ = ∫ s, f s * detFwd K ψ s ∂μ := by
          rw [integral_prod_symm _ hJ_int]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only [detFwd]; rw [← integral_const_mul, ← integral_indicator measurableSet_Iic]
          exact integral_congr_ae (Eventually.of_forall fun v ↦ by
            dsimp only [J]; by_cases hv : v ≤ s <;> simp [hv]; ring)
  obtain ⟨hfw_m, hfw_l2⟩ := detFwd_memLpTwoLe hT hK hm hψ_sq
  obtain ⟨hfw_sq, hfw_le⟩ := memLpTwoLe_to_sqrt (by positivity) hfw_l2
  have hcs := (sq_integral_mul_le_two hf_m.aestronglyMeasurable hfw_m.aestronglyMeasurable
    hf_sq hfw_sq).2
  rw [← hfub] at hcs
  have hprod_le : (Real.sqrt (∫ v, (ψ v) ^ 2 ∂μ)) ^ 2 ≤ (Real.sqrt T * Real.sqrt (kernelConst T K)
      * Real.sqrt (∫ s, (f s) ^ 2 ∂μ)) * Real.sqrt (∫ v, (ψ v) ^ 2 ∂μ) := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine (((Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul (integral_nonneg fun _ ↦
      sq_nonneg _) _)).trans (mul_le_mul_of_nonneg_left hfw_le (Real.sqrt_nonneg _))).trans_eq ?_
    ring
  refine ⟨hm, memLpTwoLe_of_sqrt hm.aestronglyMeasurable hψ_sq ?_⟩
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∫ v, (ψ v) ^ 2 ∂μ)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) hpos

/-- Product measurable space formed from an ambient sub-`σ`-algebra `m₀` on `X` and `Y`. -/
@[expose, instance_reducible]
def mProdSpace {X Y : Type*} (m₀ : MeasurableSpace X) [MeasurableSpace Y] :
    MeasurableSpace (X × Y) := @Prod.instMeasurableSpace X Y m₀ inferInstance

/-- Sub-`σ`-algebra monotonicity of `mProdSpace`. -/
theorem mProdSpace_le {X Y : Type*} {mX m₀ : MeasurableSpace X} (hm₀ : m₀ ≤ mX)
    [mY : MeasurableSpace Y] : mProdSpace (Y := Y) m₀ ≤ @Prod.instMeasurableSpace X Y mX mY :=
  sup_le_sup (MeasurableSpace.comap_mono hm₀) le_rfl

/-- Three-coordinate progressive product `σ`-algebra on `([0, T] × Ω) × [0, T]`. -/
abbrev m3Space (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    MeasurableSpace ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) :=
  mProdSpace ℱ.progressive

/-- Inclusion of `m3Space ℱ` into the ambient product `σ`-algebra. -/
theorem m3Space_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    m3Space ℱ ≤ Prod.instMeasurableSpace := mProdSpace_le (progressive_le_prod ℱ)

/-- Four-coordinate progressive product `σ`-algebra on `(([0, T] × Ω) × [0, T]) × [0, T]`. -/
abbrev m4Space (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    MeasurableSpace (((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T) :=
  mProdSpace (m3Space ℱ)

/-- Inclusion of `m4Space ℱ` into the ambient product `σ`-algebra. -/
theorem m4Space_le (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) :
    m4Space ℱ ≤ Prod.instMeasurableSpace := mProdSpace_le (m3Space_le ℱ)

private theorem sm_int_right {X Y : Type*} (m₀ : MeasurableSpace X) [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {f : X × Y → ℝ}
    (hf : @Measurable _ _ (@Prod.instMeasurableSpace X Y m₀ inferInstance) _ f) :
    StronglyMeasurable[m₀] (fun x ↦ ∫ y, f (x, y) ∂ν) := by
  let _ : MeasurableSpace X := m₀; exact hf.stronglyMeasurable.integral_prod_right'

/-- Fubini–conditional-expectation commutation for kernel integrals on `X × [0, T]`. -/
theorem condExp_integral_right {X : Type*} {m₀ : MeasurableSpace X}
    [mX : MeasurableSpace X] (hm₀ : m₀ ≤ mX) {ν : Measure X} [IsFiniteMeasure ν]
    {Φ Ψ k : X × Set.Icc (0 : ℝ) T → ℝ}
    (hΨ_m : Measurable[mProdSpace m₀] Ψ) (hk_m : Measurable[mProdSpace m₀] k)
    (hΦ_int : Integrable Φ (ν.prod (timeMeasure T)))
    (hkΦ_int : Integrable (fun z ↦ k z * Φ z) (ν.prod (timeMeasure T)))
    (hkΨ_int : Integrable (fun z ↦ k z * Ψ z) (ν.prod (timeMeasure T)))
    (hΨ_ce : Ψ =ᵐ[ν.prod (timeMeasure T)] (ν.prod (timeMeasure T))[Φ | mProdSpace m₀]) :
    (fun x ↦ ∫ s, k (x, s) * Ψ (x, s) ∂(timeMeasure T)) =ᵐ[ν]
      ν[fun x ↦ ∫ s, k (x, s) * Φ (x, s) ∂(timeMeasure T) | m₀] := by
  let μ := timeMeasure T; have hmP := mProdSpace_le (Y := Set.Icc (0 : ℝ) T) hm₀
  have hk_ce : (fun z ↦ k z * Ψ z) =ᵐ[ν.prod μ] (ν.prod μ)[fun z ↦ k z * Φ z | mProdSpace m₀] :=
    (EventuallyEq.mul (EventuallyEq.refl _ k) hΨ_ce).trans
      (condExp_mul_of_stronglyMeasurable_left (m := mProdSpace m₀) hk_m.stronglyMeasurable
        hkΦ_int hΦ_int).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hkΦ_int.integral_prod_left
    (fun _ _ _ ↦ hkΨ_int.integral_prod_left.integrableOn) (fun A hA _ ↦ ?_)
    (sm_int_right m₀ μ (hk_m.mul hΨ_m)).aestronglyMeasurable
  have hAU : MeasurableSet[mProdSpace m₀] (A ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) T))) :=
    @MeasurableSet.prod _ _ m₀ Subtype.instMeasurableSpace A Set.univ hA MeasurableSet.univ
  have h1 : ∫ x in A, (∫ s, k (x, s) * Ψ (x, s) ∂μ) ∂ν =
      ∫ z in A ×ˢ Set.univ, k z * Ψ z ∂(ν.prod μ) := by
    simpa only [setIntegral_univ] using
      (setIntegral_prod (fun z ↦ k z * Ψ z) (s := A) (t := Set.univ) hkΨ_int.integrableOn).symm
  have h2 : ∫ x in A, (∫ s, k (x, s) * Φ (x, s) ∂μ) ∂ν =
      ∫ z in A ×ˢ Set.univ, k z * Φ z ∂(ν.prod μ) := by
    simpa only [setIntegral_univ] using
      (setIntegral_prod (fun z ↦ k z * Φ z) (s := A) (t := Set.univ) hkΦ_int.integrableOn).symm
  rw [h1, h2, setIntegral_congr_ae (hmP _ hAU) (hk_ce.mono fun _ hz _ ↦ hz)]
  exact setIntegral_condExp hmP hkΦ_int hAU

/-- Jointly measurable nonnegative conditional-expectation version of `|v(r, ω)|` given
`m3Space ℱ` (`m^{(t)}_r` on `{t < r}`). -/
noncomputable def jointAbsCE (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω)
    (v : ProgL2 ℱ P) (q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) : ℝ :=
  max 0 ((((ambMeasure T P).prod (timeMeasure T))[
    fun q ↦ |progRep v q.2 q.1.2| | m3Space ℱ]) q)

/-- Definitional unfolding of `jointAbsCE`. -/
theorem jointAbsCE_def (ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ) (P : Measure Ω) (v : ProgL2 ℱ P)
    (q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) :
    jointAbsCE ℱ P v q = max 0 ((((ambMeasure T P).prod (timeMeasure T))[
      fun q ↦ |progRep v q.2 q.1.2| | m3Space ℱ]) q) := by rfl

/-- Nonnegativity, `m3Space ℱ`-measurability, `L²` integrability, and Jensen path-energy bound for
`jointAbsCE ℱ P v`. -/
theorem jointAbsCE_props {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (v : ProgL2 ℱ P) :
    (∀ q, 0 ≤ jointAbsCE ℱ P v q) ∧ Measurable[m3Space ℱ] (jointAbsCE ℱ P v) ∧
      MemLp (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦ |progRep v q.2 q.1.2|) 2
        ((ambMeasure T P).prod (timeMeasure T)) ∧
      MemLp (jointAbsCE ℱ P v) 2 ((ambMeasure T P).prod (timeMeasure T)) ∧
      (jointAbsCE ℱ P v =ᵐ[(ambMeasure T P).prod (timeMeasure T)]
        ((ambMeasure T P).prod (timeMeasure T))[
          fun q ↦ |progRep v q.2 q.1.2| | m3Space ℱ]) ∧
      (∀ᵐ p ∂(ambMeasure T P), Integrable (fun s ↦ (jointAbsCE ℱ P v (p, s)) ^ 2) (timeMeasure T) ∧
        (∫ s, (jointAbsCE ℱ P v (p, s)) ^ 2 ∂(timeMeasure T)) ≤
          ((ambMeasure T P)[fun p ↦ pathL2Sq v p.2 | ℱ.progressive]) p) := by
  let μ := ambMeasure T P; let μT := timeMeasure T
  let F : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦ |progRep v q.2 q.1.2|
  have hv_sq := integrable_progRep_sq v
  have hF_m : Measurable F := continuous_abs.measurable.comp
    ((measurable_progRep v).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hF_sq : Integrable (fun q ↦ (F q) ^ 2) (μ.prod μT) := by
    rw [integrable_prod_iff (hF_m.pow_const 2).aestronglyMeasurable]
    have hsl : ∀ᵐ p ∂μ, Integrable (fun s ↦ (F (p, s)) ^ 2) μT := by
      have hp : ∀ᵐ p : Set.Icc (0 : ℝ) T × Ω ∂(μT.prod P),
          Integrable (fun s ↦ (progRep v s p.2) ^ 2) μT :=
        (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).tendsto_ae hv_sq.prod_left_ae
      exact (ae_amb_iff.mpr hp).mono fun p hp' ↦ by simpa only [F, sq_abs] using hp'
    refine ⟨hsl, ?_⟩
    have hdom' : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ ∫ s, (progRep v s p.2) ^ 2 ∂μT)
        μ := by
      have h := hv_sq.integral_prod_right.comp_snd μT
      change Integrable _ ((timeMeasure T).prod P) at h; rwa [← ambMeasure_def] at h
    exact hdom'.congr (Eventually.of_forall fun p ↦ integral_congr_ae (Eventually.of_forall fun s ↦
      by dsimp only [F]; rw [sq_abs, Real.norm_of_nonneg (sq_nonneg _)]))
  have hF_lp2 : MemLp F 2 (μ.prod μT) :=
    (memLp_two_iff_integrable_sq hF_m.aestronglyMeasurable).mpr hF_sq
  have hae_ce : jointAbsCE ℱ P v =ᵐ[μ.prod μT] (μ.prod μT)[F | m3Space ℱ] :=
    (condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)).mono fun _ hq ↦ max_eq_right hq
  have hU_lp2 : MemLp (jointAbsCE ℱ P v) 2 (μ.prod μT) :=
    (hF_lp2.condExp (p := 2) one_le_two).ae_eq hae_ce.symm
  have hU_m : Measurable[m3Space ℱ] (jointAbsCE ℱ P v) :=
    (@measurable_const _ _ _ (m3Space ℱ) 0).max stronglyMeasurable_condExp.measurable
  refine ⟨fun _ ↦ le_max_left 0 _, hU_m, hF_lp2, hU_lp2, hae_ce, ?_⟩
  let Φ2 : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ := fun q ↦ (F q) ^ 2
  have hjen : ∀ᵐ q ∂(μ.prod μT), (jointAbsCE ℱ P v q) ^ 2 ≤ (μ.prod μT)[Φ2 | m3Space ℱ] q := by
    have hcvx := (even_two.convexOn_pow (𝕜 := ℝ)).map_condExp_le (m3Space_le ℱ)
      (continuousOn_pow 2).lowerSemicontinuousOn (Eventually.of_forall fun _ ↦ trivial)
      isClosed_univ (hF_lp2.integrable one_le_two) hF_sq
    filter_upwards [hae_ce, hcvx] with q hq hcv
    rw [hq]; exact hcv
  have hswap := condExp_integral_right (ν := μ) (progressive_le_prod ℱ)
    (Ψ := (μ.prod μT)[Φ2 | m3Space ℱ]) (Φ := Φ2) (k := fun _ ↦ 1)
    stronglyMeasurable_condExp.measurable (@measurable_const _ _ _ (m3Space ℱ) 1) hF_sq
    (by simpa only [one_mul] using hF_sq) (by simpa only [one_mul] using
      (integrable_condExp : Integrable ((μ.prod μT)[Φ2 | m3Space ℱ]) _)) (EventuallyEq.refl _ _)
  simp only [one_mul] at hswap
  have hpath_ae : (fun p : Set.Icc (0 : ℝ) T × Ω ↦ ∫ s, Φ2 (p, s) ∂μT) =ᵐ[μ]
      fun p ↦ pathL2Sq v p.2 := by
    have hom : ∀ᵐ ω ∂P, (∫ s, (progRep v s ω) ^ 2 ∂μT) = pathL2Sq v ω := by
      filter_upwards [ae_om_time (progRep_ae_eq v)] with ω hω
      rw [pathL2Sq_def]; exact integral_congr_ae (hω.mono fun s hs ↦ by
        dsimp only [Function.uncurry, Prod.swap] at hs ⊢; rw [hs])
    exact (ae_amb_iff.mpr
      ((Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).tendsto_ae hom)).mono fun _ hp' ↦
      (integral_congr_ae (Eventually.of_forall fun _ ↦ sq_abs _)).trans hp'
  filter_upwards [hU_lp2.integrable_sq.prod_right_ae,
    (integrable_condExp (m := m3Space ℱ) (f := Φ2) (μ := μ.prod μT)).prod_right_ae,
    Measure.ae_ae_of_ae_prod hjen, hswap, condExp_congr_ae hpath_ae]
    with p hpU hpC hle hsw hce
  exact ⟨hpU, (integral_mono_ae hpU hpC hle).trans_eq (hsw.trans hce)⟩

/-- Lift of `jointAbsCE ℱ P v` conditional-expectation identity to four coordinates under
`m4Space ℱ`. -/
theorem condExp_lift_m4 {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (v : ProgL2 ℱ P) :
    MemLp (fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
        |progRep v q4.2 q4.1.1.2|) 2
        (((ambMeasure T P).prod (timeMeasure T)).prod (timeMeasure T)) ∧
      MemLp (fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
        jointAbsCE ℱ P v (q4.1.1, q4.2)) 2
        (((ambMeasure T P).prod (timeMeasure T)).prod (timeMeasure T)) ∧
      ((fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
          jointAbsCE ℱ P v (q4.1.1, q4.2)) =ᵐ[
            ((ambMeasure T P).prod (timeMeasure T)).prod (timeMeasure T)]
        (((ambMeasure T P).prod (timeMeasure T)).prod (timeMeasure T))[
          fun q4 ↦ |progRep v q4.2 q4.1.1.2| | m4Space ℱ]) := by
  obtain ⟨_, hU_m, hF_lp2, hU_lp2, hae_ce, _⟩ := jointAbsCE_props v
  let μ := ambMeasure T P; let μT := timeMeasure T; let μ3 := μ.prod μT; let μ4 := μ3.prod μT
  let e4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ≃ᵐ
      ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T :=
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm
  have he4_mp : MeasurePreserving e4 μ4 μ4 :=
    ((measurePreserving_prodAssoc μ μT μT).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := μT) (ν := μT))).comp
        (measurePreserving_prodAssoc μ μT μT))
  let gU := fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
    jointAbsCE ℱ P v (q4.1.1, q4.2)
  let gF := fun q4 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) × Set.Icc (0 : ℝ) T ↦
    |progRep v q4.2 q4.1.1.2|
  have hgU_m : Measurable[m4Space ℱ] gU := hU_m.comp
    (((@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace).comp
      (@measurable_fst _ _ (m3Space ℱ) Subtype.instMeasurableSpace)).prodMk
      (@measurable_snd _ _ (m3Space ℱ) Subtype.instMeasurableSpace))
  have hgF_m : Measurable gF := continuous_abs.measurable.comp ((measurable_progRep v).comp
    (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hgF_lp2 : MemLp gF 2 μ4 := (memLp_two_iff_integrable_sq hgF_m.aestronglyMeasurable).mpr
    (he4_mp.integrable_comp_of_integrable (hF_lp2.integrable_sq.comp_fst μT))
  have hgU_lp2 : MemLp gU 2 μ4 :=
    (memLp_two_iff_integrable_sq (hgU_m.mono (m4Space_le ℱ) le_rfl).aestronglyMeasurable).mpr
      (he4_mp.integrable_comp_of_integrable (hU_lp2.integrable_sq.comp_fst μT))
  refine ⟨hgF_lp2, hgU_lp2, ae_eq_condExp_of_forall_setIntegral_eq (m4Space_le ℱ)
    (hgF_lp2.integrable one_le_two) (fun _ _ _ ↦ (hgU_lp2.integrable one_le_two).integrableOn)
    (fun S hS _ ↦ ?_) hgU_m.stronglyMeasurable.aestronglyMeasurable⟩
  have hS_prod : MeasurableSet S := m4Space_le ℱ S hS
  have heq_int : ∀ {H : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T → ℝ}, Integrable H μ3 →
      ∫ q4 in S, H (q4.1.1, q4.2) ∂μ4 = ∫ r : Set.Icc (0 : ℝ) T,
        (∫ q in {q | ((q.1, r), q.2) ∈ S}, H q ∂μ3) ∂μT := fun {H} hH ↦ by
    have h1 := he4_mp.setIntegral_preimage_emb e4.measurableEmbedding (fun q4 ↦ H q4.1) (e4 ⁻¹' S)
    rw [show e4 ⁻¹' (e4 ⁻¹' S) = S from rfl] at h1
    change ∫ q4 in S, H (q4.1.1, q4.2) ∂μ4 = _ at h1
    rw [h1, ← integral_indicator (e4.measurable hS_prod),
      integral_prod_symm _ ((hH.comp_fst μT).indicator (e4.measurable hS_prod))]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    have hSr : MeasurableSet
        {q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T | ((q.1, r), q.2) ∈ S} :=
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hS_prod
    dsimp only; rw [← integral_indicator hSr]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by
      by_cases hq : ((q.1, r), q.2) ∈ S <;>
        simp [show (q, r) ∈ e4 ⁻¹' S ↔ ((q.1, r), q.2) ∈ S from Iff.rfl, hq])
  rw [heq_int (hU_lp2.integrable one_le_two), heq_int (hF_lp2.integrable one_le_two)]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_); dsimp only
  have hSr_m3 : MeasurableSet[m3Space ℱ]
      {q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T | ((q.1, r), q.2) ∈ S} :=
    (((@measurable_fst _ _ ℱ.progressive Subtype.instMeasurableSpace).prodMk
      (@measurable_const _ _ Subtype.instMeasurableSpace (m3Space ℱ) r)).prodMk
      (@measurable_snd _ _ ℱ.progressive Subtype.instMeasurableSpace)) hS
  rw [setIntegral_congr_ae (m3Space_le ℱ _ hSr_m3) (hae_ce.mono fun _ hq _ ↦ hq)]
  exact setIntegral_condExp (m3Space_le ℱ) (hF_lp2.integrable one_le_two) hSr_m3

/-- Tower property identifying conditional expectation of `(rawBackwardAbs | ℱ.progressive)`
at `(r, ω)` given `m3Space ℱ` on `{t < r}` with that of `rawBackwardAbs` itself. -/
theorem condExp_tower_backward {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {rawB : Set.Icc (0 : ℝ) T × Ω → ℝ}
    (hrawB : Integrable rawB (ambMeasure T P)) :
    ((ambMeasure T P).prod (timeMeasure T))[fun q ↦ if q.1.1 < q.2 then
      ((ambMeasure T P)[rawB | ℱ.progressive]) (q.2, q.1.2) else 0 | m3Space ℱ] =ᵐ[
        (ambMeasure T P).prod (timeMeasure T)] ((ambMeasure T P).prod (timeMeasure T))[
          fun q ↦ if q.1.1 < q.2 then rawB (q.2, q.1.2) else 0 | m3Space ℱ] := by
  let μ := ambMeasure T P; let μT := timeMeasure T
  let e3 : ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T) ≃ᵐ
      Set.Icc (0 : ℝ) T × (Set.Icc (0 : ℝ) T × Ω) :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)
  have he3_mp : MeasurePreserving e3 (μ.prod μT) (μT.prod μ) := by
    rw [show μ = μT.prod P from ambMeasure_def T P]
    exact ((MeasurePreserving.id μT).prod (Measure.measurePreserving_swap (μ := P) (ν := μT))).comp
      (measurePreserving_prodAssoc μT P μT)
  have hlt_m : MeasurableSet {z : Set.Icc (0 : ℝ) T × (Set.Icc (0 : ℝ) T × Ω) | z.1 < z.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  have hint_of : ∀ {g : Set.Icc (0 : ℝ) T × Ω → ℝ}, Integrable g μ →
      Integrable (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then g (q.2, q.1.2) else 0) (μ.prod μT) := fun {g} hg ↦
    (he3_mp.integrable_comp_of_integrable ((hg.comp_snd μT).indicator hlt_m)).congr
      (Eventually.of_forall fun q ↦ by
        change (if (e3 q).1 < (e3 q).2.1 then g (e3 q).2 else 0) = _
        have h1 : (e3 q).1 = q.1.1 := rfl; have h2 : (e3 q).2 = (q.2, q.1.2) := rfl; rw [h1, h2])
  have hB_int : Integrable (μ[rawB | ℱ.progressive]) μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (m3Space_le ℱ) (hint_of hrawB)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun S hS _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (m3Space_le ℱ) (hint_of hB_int) hS]
  have hS_prod : MeasurableSet S := m3Space_le ℱ S hS
  have heq_int : ∀ {g : Set.Icc (0 : ℝ) T × Ω → ℝ}, Integrable g μ →
      ∫ q in S, (if q.1.1 < q.2 then g (q.2, q.1.2) else 0) ∂(μ.prod μT) =
        ∫ t : Set.Icc (0 : ℝ) T, (∫ p in
          {p : Set.Icc (0 : ℝ) T × Ω | ((t, p.2), p.1) ∈ S ∧ t < p.1}, g p ∂μ) ∂μT :=
    fun {g} hg ↦ by
    have h1 := ((he3_mp.symm e3).setIntegral_preimage_emb e3.symm.measurableEmbedding
      (fun q : (Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T ↦
        if q.1.1 < q.2 then g (q.2, q.1.2) else 0) S).symm
    have hz_int : Integrable ((e3.symm ⁻¹' S).indicator fun z ↦ if z.1 < z.2.1 then g z.2 else 0)
        (μT.prod μ) :=
      (((hg.comp_snd μT).indicator hlt_m).congr (Eventually.of_forall fun z ↦ by
        by_cases h : z.1 < z.2.1 <;> simp [h])).indicator (e3.symm.measurable hS_prod)
    rw [h1, ← integral_indicator (e3.symm.measurable hS_prod),
      show (fun x ↦ ((e3.symm ⁻¹' S).indicator fun q ↦
        if (e3.symm q).1.1 < (e3.symm q).2 then g ((e3.symm q).2, (e3.symm q).1.2) else 0) x) =
        (e3.symm ⁻¹' S).indicator fun z ↦ if z.1 < z.2.1 then g z.2 else 0 from rfl,
      integral_prod _ hz_int]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hSt_m : MeasurableSet {p : Set.Icc (0 : ℝ) T × Ω | ((t, p.2), p.1) ∈ S ∧ t < p.1} :=
      (((measurable_const.prodMk measurable_snd).prodMk measurable_fst) hS_prod).inter
        (measurableSet_lt measurable_const measurable_fst)
    dsimp only; rw [← integral_indicator hSt_m]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      by_cases hpS : ((t, p.2), p.1) ∈ S <;> by_cases htp : t < p.1 <;>
        simp [show (t, p) ∈ e3.symm ⁻¹' S ↔ ((t, p.2), p.1) ∈ S from Iff.rfl, hpS, htp])
  rw [heq_int hB_int, heq_int hrawB]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hSt_prog : MeasurableSet[ℱ.progressive]
      {p : Set.Icc (0 : ℝ) T × Ω | ((t, p.2), p.1) ∈ S ∧ t < p.1} := by
    rw [Filtration.measurableSet_progressive_iff]; intro u; by_cases htu : t ≤ u
    · have hι := Filtration.measurable_inclusion_progressive ℱ u
      have hmap : @Measurable (Set.Iic u × Ω) ((Set.Icc (0 : ℝ) T × Ω) × Set.Icc (0 : ℝ) T)
          (Subtype.instMeasurableSpace.prod (ℱ u)) (m3Space ℱ) (fun q ↦ ((t, q.2), q.1.1)) :=
        (hι.comp (measurable_const (a := (⟨t, htu⟩ : Set.Iic u)) |>.prodMk measurable_snd)).prodMk
          (measurable_subtype_coe.comp measurable_fst)
      exact (hmap hS).inter
        (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst))
    · have hemp : ((fun q : Set.Iic u × Ω ↦ (q.1.1, q.2)) ⁻¹'
          {p : Set.Icc (0 : ℝ) T × Ω | ((t, p.2), p.1) ∈ S ∧ t < p.1}) = ∅ :=
        Set.ext fun q ↦ ⟨fun ⟨_, hlt⟩ ↦ False.elim (htu (Subtype.coe_le_coe.mp (hlt.le.trans
          q.1.2))), False.elim⟩
      rw [hemp]; exact @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (ℱ u))
  exact setIntegral_condExp (progressive_le_prod ℱ) hrawB hSt_prog

/-- Running `L²([0, t])` norm `√(∫_0^t (progRep u s ω)² ds)` of `u : ProgL2 ℱ P`. -/
noncomputable def runningNorm {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (p : Set.Icc (0 : ℝ) T × Ω) : ℝ :=
  Real.sqrt (∫ s in Set.Iic p.1, (progRep u s p.2) ^ 2 ∂(timeMeasure T))

/-- Definitional unfolding of `runningNorm`. -/
theorem runningNorm_def {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (p : Set.Icc (0 : ℝ) T × Ω) :
    runningNorm u p = Real.sqrt (∫ s in Set.Iic p.1, (progRep u s p.2) ^ 2 ∂(timeMeasure T)) := by
  rfl

/-- Nonnegativity of `runningNorm u p`. -/
theorem runningNorm_nonneg {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    (u : ProgL2 ℱ P) (p : Set.Icc (0 : ℝ) T × Ω) : 0 ≤ runningNorm u p := by
  rw [runningNorm_def]; exact Real.sqrt_nonneg _

/-- Progressive measurability, ambient integrability, domination by `pathL2Norm`, and Cauchy–Schwarz
kernel bound on `[0, t]` for `runningNorm u`. -/
theorem runningNorm_props {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 ≤ T) (u : ProgL2 ℱ P) :
    Measurable[ℱ.progressive] (runningNorm u) ∧
      Integrable (runningNorm u) (ambMeasure T P) ∧
      (∀ᵐ ω ∂P, ∀ t, runningNorm u (t, ω) ≤ pathL2Norm u ω) ∧
      ∀ {K : ℝ → ℝ → ℝ}, IsAdmissibleKernel T K → ∀ᵐ ω ∂P, ∀ t r : Set.Icc (0 : ℝ) T, t < r →
        (∫ s in Set.Iic t, |K r.1 s.1| * |progRep u s ω| ∂(timeMeasure T)) ≤
          Real.sqrt (kernelConst T K) * runningNorm u (t, ω) := by
  let μT := timeMeasure T
  have hm_run : Measurable[ℱ.progressive] (runningNorm u) := by
    rw [ℱ.measurable_progressive_iff]; intro t₀
    let ν₀ : Measure (Set.Iic t₀) := Measure.comap Subtype.val μT
    have : IsFiniteMeasure ν₀ :=
      ⟨by rw [comap_subtype_coe_apply measurableSet_Iic, image_univ, Subtype.range_coe]
          exact measure_lt_top μT _⟩
    have heq : (fun p : Set.Iic t₀ × Ω ↦ runningNorm u (p.1.1, p.2)) =
        fun p : Set.Iic t₀ × Ω ↦ Real.sqrt (∫ s : Set.Iic t₀,
          (if s.1 ≤ p.1.1 then (progRep u s.1 p.2) ^ 2 else 0) ∂ν₀) := funext fun p ↦ by
      dsimp only [runningNorm]; congr 1
      rw [integral_subtype_comap measurableSet_Iic
          (fun s : Set.Icc (0 : ℝ) T ↦ if s ≤ p.1.1 then (progRep u s p.2) ^ 2 else 0),
        ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by
        by_cases hs0 : s ≤ t₀
        · by_cases hst : s ≤ p.1.1 <;> simp [show s ∈ Set.Iic t₀ from hs0, hst]
        · rw [indicator_of_notMem (fun h : s ≤ p.1.1 ↦ hs0 (h.trans p.1.2)),
            indicator_of_notMem (show s ∉ Set.Iic t₀ from hs0)])
    dsimp only [Function.curry]; rw [heq]
    have hjoint : @Measurable ((Set.Iic t₀ × Ω) × Set.Iic t₀) ℝ
        (mProdSpace (Subtype.instMeasurableSpace.prod (ℱ t₀))) _
        (fun q ↦ if q.2.1 ≤ q.1.1.1 then (progRep u q.2.1 q.1.2) ^ 2 else 0) :=
      Measurable.ite (measurableSet_le (measurable_subtype_coe.comp
        (@measurable_snd _ _ (Subtype.instMeasurableSpace.prod (ℱ t₀)) _))
        (measurable_subtype_coe.comp ((@measurable_fst _ _ _ (ℱ t₀)).comp
          (@measurable_fst _ _ (Subtype.instMeasurableSpace.prod (ℱ t₀)) _))))
        (((isProgressive_progRep u t₀).pow_const 2).comp
          ((@measurable_snd (Set.Iic t₀ × Ω) (Set.Iic t₀)
            (Subtype.instMeasurableSpace.prod (ℱ t₀)) Subtype.instMeasurableSpace).prodMk
            ((@measurable_snd (Set.Iic t₀) Ω Subtype.instMeasurableSpace (ℱ t₀)).comp
              (@measurable_fst (Set.Iic t₀ × Ω) (Set.Iic t₀)
                (Subtype.instMeasurableSpace.prod (ℱ t₀)) Subtype.instMeasurableSpace))))
        (@measurable_const _ _ _ (mProdSpace (Subtype.instMeasurableSpace.prod (ℱ t₀))) 0)
    exact Real.continuous_sqrt.measurable.comp
      (sm_int_right (Subtype.instMeasurableSpace.prod (ℱ t₀)) ν₀ hjoint).measurable
  have hu_sq := integrable_progRep_sq u
  have hle_om : ∀ᵐ ω ∂P, ∀ t, runningNorm u (t, ω) ≤ pathL2Norm u ω := by
    filter_upwards [hu_sq.prod_left_ae, ae_om_time (progRep_ae_eq u)] with ω huω hω t
    rw [runningNorm, pathL2Norm_eq_sqrt, pathL2Sq_def]
    exact Real.sqrt_le_sqrt ((setIntegral_le_integral huω
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq (integral_congr_ae (hω.mono fun s hs ↦
        by dsimp only [Function.uncurry, Prod.swap] at hs ⊢; rw [hs])))
  have hint_run : Integrable (runningNorm u) (ambMeasure T P) := by
    have hp_m : AEStronglyMeasurable (pathL2Norm u) P := by
      rw [show pathL2Norm u = fun ω ↦ Real.sqrt (pathL2Sq u ω) from funext (pathL2Norm_eq_sqrt u)]
      exact (Real.continuous_sqrt.measurable.comp_aemeasurable
        (integrable_pathL2Sq u).aemeasurable).aestronglyMeasurable
    have hp_int : Integrable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ pathL2Norm u p.2)
        (ambMeasure T P) := by
      rw [ambMeasure_def]; exact (((memLp_two_iff_integrable_sq hp_m).mpr
        (by simpa only [sq_pathL2Norm] using integrable_pathL2Sq u)).integrable one_le_two).comp_snd
        μT
    have hae_amb : ∀ᵐ p : Set.Icc (0 : ℝ) T × Ω ∂(ambMeasure T P),
        runningNorm u p ≤ pathL2Norm u p.2 := by
      rw [ambMeasure_def]
      exact ((Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).ae hle_om).mono
        fun p hp ↦ hp p.1
    exact hp_int.mono' (hm_run.mono (progressive_le_prod ℱ) le_rfl).aestronglyMeasurable
      (hae_amb.mono fun p hp ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le hp)
  refine ⟨hm_run, hint_run, hle_om, fun {K} hK ↦ hu_sq.prod_left_ae.mono fun ω huω t r htr ↦ ?_⟩
  have hKm := continuous_abs.measurable.comp ((isAdmissibleKernel_iff T K).mp hK).1
  obtain ⟨hk_int, hk_le⟩ := integrableOn_Iic_kernel_sq hK r
  have hk_r : Integrable (fun s ↦ (|K r.1 s.1|) ^ 2) (μT.restrict (Set.Iic r)) := by
    simpa only [sq_abs] using hk_int
  have hk_tle : (∫ s in Set.Iic t, (|K r.1 s.1|) ^ 2 ∂μT) ≤ kernelConst T K :=
    (setIntegral_mono_set hk_r (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hs ↦ Set.Iic_subset_Iic.mpr htr.le hs)).trans
      (by simpa only [sq_abs] using hk_le)
  have hcs := (sq_integral_mul_le_two (ν := μT.restrict (Set.Iic t))
    (f := fun s ↦ |K r.1 s.1|) (g := fun s ↦ |progRep u s ω|)
    (hKm.comp ((measurable_const (a := r)).prodMk measurable_id)).aestronglyMeasurable
    (continuous_abs.measurable.comp ((measurable_progRep u).comp
      (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable
    (hk_r.mono_measure (Measure.restrict_mono (Set.Iic_subset_Iic.mpr htr.le) le_rfl))
    (by simpa only [sq_abs] using huω.mono_measure Measure.restrict_le_self)).2
  rw [show (∫ s in Set.Iic t, |progRep u s ω| ^ 2 ∂μT) = ∫ s in Set.Iic t, (progRep u s ω) ^ 2 ∂μT
    from integral_congr_ae (Eventually.of_forall fun _ ↦ sq_abs _)] at hcs
  exact (Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right hk_tle
    (integral_nonneg fun _ ↦ sq_nonneg _)))).trans_eq (Real.sqrt_mul (kernelConst_nonneg hT hK) _)

/-- Zero `timeMeasure T` of singletons `{t}`. -/
theorem timeMeasure_singleton (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    timeMeasure T {t} = 0 := by
  rw [timeMeasure_def, comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton,
    measure_singleton]

/-- Product `MemLp · 2 (ν.prod (timeMeasure T))` from a uniform `L²([0, T])` slice bound. -/
theorem memLp_two_of_slice_sq_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {k : X × Set.Icc (0 : ℝ) T → ℝ} (hk_m : Measurable k) {C : ℝ}
    (hslice : ∀ x, Integrable (fun s ↦ (k (x, s)) ^ 2) (timeMeasure T) ∧
      (∫ s, (k (x, s)) ^ 2 ∂(timeMeasure T)) ≤ C) : MemLp k 2 (ν.prod (timeMeasure T)) := by
  refine (memLp_two_iff_integrable_sq hk_m.aestronglyMeasurable).mpr ?_
  rw [integrable_prod_iff (hk_m.pow_const 2).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ (hslice x).1, (integrable_const (max C 0)).mono'
    ((hk_m.pow_const 2).norm.stronglyMeasurable).integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  change ‖∫ s, ‖(k (x, s)) ^ 2‖ ∂(timeMeasure T)‖ ≤ max C 0
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    show (∫ s, ‖(k (x, s)) ^ 2‖ ∂(timeMeasure T)) = ∫ s, (k (x, s)) ^ 2 ∂(timeMeasure T) from
      integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))]
  exact (hslice x).2.trans (le_max_left C 0)

end RepairedAprioriHelpers
end Papers.arxiv_2503_04323
