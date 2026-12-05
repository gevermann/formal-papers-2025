module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Papers.arxiv_2506_11756.AlphaShift
public import Papers.arxiv_2506_11756.EpsilonShifts
public import Papers.arxiv_2506_11756.GammaShift

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Concrete probability-model constructors (`mkPiConfSCM`) and formalizations of joint
non-vacuity witnesses and compiling source-errata counterexamples for Kivva, Akbari,
Salehkaleybar, and Kiyavash, *Causal Effect Identification in Heterogeneous Environments from
Higher-Order Moments* (`arXiv:2506.11756v1`).

## Main declarations

- `Papers.arxiv_2506_11756.mkPiConfSCM`: universe-polymorphic product-measure constructor for
  `ConfLinearSCM` from independent 1D noise laws satisfying exponential moment integrability.
- `Papers.arxiv_2506_11756.witness_epsT_joint`,
  `Papers.arxiv_2506_11756.witness_epsU_joint`,
  `Papers.arxiv_2506_11756.witness_gamma_joint`,
  `Papers.arxiv_2506_11756.witness_alpha_joint`,
  `Papers.arxiv_2506_11756.witness_covariate_joint`,
  `Papers.arxiv_2506_11756.witness_degenerate_edges_identifiable`: joint non-vacuity witnesses
  for the four identifiable shift regimes, observed-covariate residualization, and the necessity
  of active confounding edges.
- `Papers.arxiv_2506_11756.erratum_case3_even_exponent`,
  `Papers.arxiv_2506_11756.erratum_case3_alg3_sign_bTilde`,
  `Papers.arxiv_2506_11756.erratum_case3_b_zero_gaussian_loop`,
  `Papers.arxiv_2506_11756.erratum_case4_quadratic_swapped`,
  `Papers.arxiv_2506_11756.erratum_case4_alpha1_zero_phi1_vanishes`,
  `Papers.arxiv_2506_11756.erratum_case4_even_leading_coeff_vanishes`,
  `Papers.arxiv_2506_11756.erratum_sec35_step1_same_Y`,
  `Papers.arxiv_2506_11756.erratum_sec35_step1_alpha_neg`,
  `Papers.arxiv_2506_11756.erratum_sec35_step2_zero_denom`: concrete counterexamples under
  standard Lean axioms for the source discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

- `uai2025.tex`: Sections 3.1–3.6, Appendix A.1, and Algorithm 3
  (`alg:case 3`) / Algorithm 4 (`alg:case 4`).

## Formalization Notes

All nine errata items documented in `README.md#formalization-notes` are witnessed by explicit
counterexamples in Section 2 of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_11756

universe u v

/-! ### Shared 1D exponential-moment regularity and Rademacher / Gaussian noise laws -/

section NoiseBuilders

private lemma finiteMoments_and_analytic_of_integrable_exp_abs {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} (hXm : Measurable X)
    (hX : Integrable (fun ω ↦ Real.exp |X ω|) P) :
    HasFiniteMoments X P ∧ HasAnalyticMomentSeries X P := by
  have hfin : HasFiniteMoments X P := by
    rw [hasFiniteMoments_iff]
    intro n
    refine (hX.const_mul (n.factorial : ℝ)).mono'
      (hXm.pow_const n).aestronglyMeasurable ?_
    filter_upwards with ω
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hle := Real.pow_div_factorial_le_exp |X ω| (abs_nonneg (X ω)) n
    have hmul : |X ω| ^ n ≤ (n.factorial : ℝ) * Real.exp |X ω| :=
      (div_le_iff₀' hfac).mp hle
    simpa [Real.norm_eq_abs, abs_pow, abs_of_pos hfac, abs_of_pos (Real.exp_pos _)] using hmul
  refine ⟨hfin, ?_⟩
  rw [hasAnalyticMomentSeries_iff]
  refine ⟨1, zero_lt_one, fun r hr0 hr1 ↦ ?_⟩
  set C : ℝ := ∫ ω, Real.exp |X ω| ∂P
  have hsumm : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left C
  refine hsumm.of_norm_bounded fun k ↦ ?_
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_int : Integrable (fun ω ↦ X ω ^ k) P := (hasFiniteMoments_iff X P).mp hfin k
  have hnorm_le : ‖∫ ω, X ω ^ k ∂P‖ ≤ (k.factorial : ℝ) * C := by
    calc ‖∫ ω, X ω ^ k ∂P‖
        ≤ ∫ ω, ‖X ω ^ k‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (k.factorial : ℝ) * Real.exp |X ω| ∂P := by
          refine integral_mono hk_int.norm (hX.const_mul _) fun ω ↦ ?_
          have hle := Real.pow_div_factorial_le_exp |X ω| (abs_nonneg (X ω)) k
          simpa [Real.norm_eq_abs, abs_pow] using (div_le_iff₀' hfac_pos).mp hle
      _ = (k.factorial : ℝ) * C := integral_const_mul _ _
  have hnorm_eq :
      ‖(∫ ω, X ω ^ k ∂P) * r ^ k / (k.factorial : ℝ)‖ =
        ‖∫ ω, X ω ^ k ∂P‖ * r ^ k / (k.factorial : ℝ) := by
    rw [norm_div, norm_mul, Real.norm_of_nonneg (pow_nonneg hr0.le k),
      Real.norm_of_nonneg hfac_pos.le]
  rw [hnorm_eq]
  calc ‖∫ ω, X ω ^ k ∂P‖ * r ^ k / (k.factorial : ℝ)
      ≤ ((k.factorial : ℝ) * C) * r ^ k / (k.factorial : ℝ) := by gcongr
    _ = C * r ^ k := by rw [mul_assoc, mul_div_cancel_left₀ _ hfac_pos.ne']

private lemma rademacher_mean : ∫ x : ℝ, x ∂rademacherMeasure = 0 :=
  integral_id_rademacherMeasure

private lemma rademacher_sq_pos : (0 : ℝ) < ∫ x : ℝ, x ^ 2 ∂rademacherMeasure := by
  rw [integral_pow_rademacherMeasure 2]
  norm_num

private lemma rademacher_exp_abs_integrable :
    Integrable (fun x : ℝ ↦ Real.exp |x|) rademacherMeasure :=
  integrable_rademacherMeasure _

private lemma rademacher_sq_eq : ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 := by
  rw [integral_pow_rademacherMeasure 2]
  simp [show Even 2 by decide]

private lemma rademacher_hasNonGaussianMoment :
    HasNonGaussianMoment id rademacherMeasure := by
  rw [hasNonGaussianMoment_iff]
  refine ⟨4, ?_⟩
  rw [hasNonGaussianMomentAt_iff]
  refine ⟨by decide, ?_⟩
  simp only [id_eq]
  have h4 : Even 4 := by decide
  have h2 : Even 2 := by decide
  rw [integral_pow_rademacherMeasure 4, integral_pow_rademacherMeasure 2]
  simp [h4, h2]
  norm_num

private noncomputable def radScaled (c : ℝ) : Measure ℝ :=
  rademacherMeasure.map (fun x ↦ c * x)

private lemma radScaled_isProbability (c : ℝ) : IsProbabilityMeasure (radScaled c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance

private lemma radScaled_mean (c : ℝ) : ∫ x : ℝ, x ∂radScaled c = 0 := by
  rw [radScaled, integral_map (f := fun x : ℝ ↦ x) (measurable_const_mul c).aemeasurable
    aestronglyMeasurable_id, integral_const_mul, rademacher_mean, mul_zero]

private lemma radScaled_sq_eq (c : ℝ) : ∫ x : ℝ, x ^ 2 ∂radScaled c = c ^ 2 := by
  rw [radScaled, integral_map (f := fun x : ℝ ↦ x ^ 2) (measurable_const_mul c).aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable]
  simp only [mul_pow, integral_const_mul, rademacher_sq_eq, mul_one]

private lemma radScaled_sq_pos {c : ℝ} (hc : c ≠ 0) : (0 : ℝ) < ∫ x : ℝ, x ^ 2 ∂radScaled c := by
  rw [radScaled_sq_eq]
  exact sq_pos_of_ne_zero hc

private lemma radScaled_exp_abs_integrable (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp |x|) (radScaled c) := by
  rw [radScaled, integrable_map_measure]
  · exact integrable_rademacherMeasure _
  · exact (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
  · exact (measurable_const_mul c).aemeasurable

private lemma gaussian01_mean : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 :=
  integral_id_gaussianReal

private lemma gaussian01_sq_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simpa [gaussian01_mean] using hv

private lemma gaussian01_sq_pos : (0 : ℝ) < ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
  rw [gaussian01_sq_eq]
  exact zero_lt_one

private lemma gaussian01_exp_abs_integrable :
    Integrable (fun x : ℝ ↦ Real.exp |x|) (gaussianReal 0 1) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 1
  have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)
  refine (h1.add h2).mono' (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, one_mul]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg hx, neg_one_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end NoiseBuilders

/-! ### Universe-polymorphic product `ConfLinearSCM` constructor -/

section PiBuilder

private noncomputable def piMeasure {m : ℕ} (μ : Fin m → Measure ℝ) :
    Measure (ULift.{u} (Fin m → ℝ)) :=
  (Measure.pi μ).map ULift.up

private lemma piMeasure_isProb {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (piMeasure.{u} μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance

private lemma measurePreserving_down_piMeasure {m : ℕ} (μ : Fin m → Measure ℝ) :
    MeasurePreserving ULift.down (piMeasure.{u} μ) (Measure.pi μ) := by
  refine ⟨measurable_down, ?_⟩
  rw [piMeasure, Measure.map_map measurable_down measurable_up]
  have hcomp : (ULift.down ∘ ULift.up : (Fin m → ℝ) → Fin m → ℝ) = id := rfl
  rw [hcomp, Measure.map_id]

private lemma measurePreserving_coord_piMeasure {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m) :
    MeasurePreserving (fun ω : ULift.{u} (Fin m → ℝ) ↦ ω.down i) (piMeasure.{u} μ) (μ i) :=
  (measurePreserving_eval μ i).comp (measurePreserving_down_piMeasure μ)

private lemma iIndepFun_coord_piMeasure {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i (ω : ULift.{u} (Fin m → ℝ)) ↦ ω.down i) (piMeasure.{u} μ) := by
  have hind : iIndepFun (fun i (x : Fin m → ℝ) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hm_all : MeasurableSet (⋂ i ∈ S, (fun x : Fin m → ℝ ↦ x i) ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hpre_all : (⋂ i ∈ S, (fun ω : ULift.{u} (Fin m → ℝ) ↦ ω.down i) ⁻¹' sets i) =
      ULift.down ⁻¹' (⋂ i ∈ S, (fun x : Fin m → ℝ ↦ x i) ⁻¹' sets i) := by
    ext ω; simp
  have hpre_i : ∀ i : Fin m,
      ((fun ω : ULift.{u} (Fin m → ℝ) ↦ ω.down i) ⁻¹' sets i) =
        ULift.down ⁻¹' ((fun x : Fin m → ℝ ↦ x i) ⁻¹' sets i) := fun _ ↦ rfl
  have hmp := measurePreserving_down_piMeasure.{u} μ
  rw [hpre_all, hmp.measure_preimage hm_all.nullMeasurableSet]
  simp_rw [hpre_i]
  have hprod : ∀ i ∈ S,
      (piMeasure.{u} μ) (ULift.down ⁻¹' ((fun x : Fin m → ℝ ↦ x i) ⁻¹' sets i)) =
        (Measure.pi μ) ((fun x : Fin m → ℝ ↦ x i) ⁻¹' sets i) := fun i hi ↦
    hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet
  rw [Finset.prod_congr rfl hprod]
  exact hind S hsets

private lemma identDistrib_of_measurePreserving_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : Ω → ℝ} (hmp : MeasurePreserving X P μ) :
    IdentDistrib X id P μ :=
  ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, by rw [hmp.map_eq, Measure.map_id]⟩

private lemma integral_sq_eq_of_identDistrib {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hID : IdentDistrib X id P μ) :
    ∫ ω, X ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂μ := by
  simpa only [Function.comp_def, id_eq] using (hID.comp (measurable_id.pow_const 2)).integral_eq

private lemma piMeasure_coord_reg {m : ℕ} (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m)
    (hexp : Integrable (fun x ↦ Real.exp |x|) (μ i)) :
    HasFiniteMoments (fun ω : ULift.{u} (Fin m → ℝ) ↦ ω.down i) (piMeasure.{u} μ) ∧
      HasAnalyticMomentSeries (fun ω : ULift.{u} (Fin m → ℝ) ↦ ω.down i) (piMeasure.{u} μ) :=
  finiteMoments_and_analytic_of_integrable_exp_abs ((measurable_pi_apply i).comp measurable_down)
    ((measurePreserving_coord_piMeasure.{u} μ i).integrable_comp_of_integrable hexp)

private lemma isProb_vec3 (μu μt μy : Measure ℝ) [IsProbabilityMeasure μu]
    [IsProbabilityMeasure μt] [IsProbabilityMeasure μy] :
    ∀ i : Fin 3, IsProbabilityMeasure (![μu, μt, μy] i) := fun i ↦ by
  fin_cases i <;> dsimp <;> infer_instance

private lemma coord_identDistrib_pi3 (μu μt μy : Measure ℝ) [IsProbabilityMeasure μu]
    [IsProbabilityMeasure μt] [IsProbabilityMeasure μy] (i : Fin 3) :
    IdentDistrib (fun ω : ULift.{u} (Fin 3 → ℝ) ↦ ω.down i) id
      (piMeasure.{u} ![μu, μt, μy]) (![μu, μt, μy] i) :=
  have := isProb_vec3 μu μt μy
  identDistrib_of_measurePreserving_id (measurePreserving_coord_piMeasure.{u} ![μu, μt, μy] i)

/-- Universe-polymorphic constructor for `ConfLinearSCM` on the product space of three
independent real noise distributions `(μu, μt, μy)` with zero mean, positive second moments for
`μu, μt`, and finite exponential absolute moments. -/
noncomputable def mkPiConfSCM (μu μt μy : Measure ℝ)
    [IsProbabilityMeasure μu] [IsProbabilityMeasure μt] [IsProbabilityMeasure μy]
    (hu_mean : ∫ x, x ∂μu = 0) (ht_mean : ∫ x, x ∂μt = 0) (hy_mean : ∫ x, x ∂μy = 0)
    (hu_var : 0 < ∫ x, x ^ 2 ∂μu) (ht_var : 0 < ∫ x, x ^ 2 ∂μt)
    (hu_exp : Integrable (fun x ↦ Real.exp |x|) μu)
    (ht_exp : Integrable (fun x ↦ Real.exp |x|) μt)
    (hy_exp : Integrable (fun x ↦ Real.exp |x|) μy)
    (α β γ : ℝ) : ConfLinearSCM.{u} where
  Ω := ULift.{u} (Fin 3 → ℝ)
  measΩ := inferInstance
  P := piMeasure.{u} ![μu, μt, μy]
  probP := have := isProb_vec3 μu μt μy; piMeasure_isProb ![μu, μt, μy]
  εu ω := ω.down 0
  εt ω := ω.down 1
  εy ω := ω.down 2
  meas_εu := (measurable_pi_apply 0).comp measurable_down
  meas_εt := (measurable_pi_apply 1).comp measurable_down
  meas_εy := (measurable_pi_apply 2).comp measurable_down
  indep := by
    have := isProb_vec3 μu μt μy
    have heq : (fun i (ω : ULift.{u} (Fin 3 → ℝ)) ↦ ω.down i) =
        ![fun ω ↦ ω.down 0, fun ω ↦ ω.down 1, fun ω ↦ ω.down 2] := by
      ext i ω; fin_cases i <;> rfl
    rw [← heq]
    exact iIndepFun_coord_piMeasure ![μu, μt, μy]
  mean_εu := by
    simpa [Matrix.cons_val_zero] using (coord_identDistrib_pi3 μu μt μy 0).integral_eq.trans hu_mean
  mean_εt := by
    simpa [Matrix.cons_val_one] using (coord_identDistrib_pi3 μu μt μy 1).integral_eq.trans ht_mean
  mean_εy := by
    simpa [Matrix.cons_val_two] using (coord_identDistrib_pi3 μu μt μy 2).integral_eq.trans hy_mean
  var_pos_εu := by
    simpa [integral_sq_eq_of_identDistrib (coord_identDistrib_pi3 μu μt μy 0)] using hu_var
  var_pos_εt := by
    simpa [integral_sq_eq_of_identDistrib (coord_identDistrib_pi3 μu μt μy 1)] using ht_var
  finiteMoments_εu := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 0 hu_exp).1
  finiteMoments_εt := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 1 ht_exp).1
  finiteMoments_εy := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 2 hy_exp).1
  analytic_εu := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 0 hu_exp).2
  analytic_εt := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 1 ht_exp).2
  analytic_εy := have := isProb_vec3 μu μt μy; (piMeasure_coord_reg ![μu, μt, μy] 2 hy_exp).2
  α := α
  β := β
  γ := γ

private lemma mkPiConfSCM_spec (μu μt μy : Measure ℝ)
    [IsProbabilityMeasure μu] [IsProbabilityMeasure μt] [IsProbabilityMeasure μy]
    (hu_mean : ∫ x, x ∂μu = 0) (ht_mean : ∫ x, x ∂μt = 0) (hy_mean : ∫ x, x ∂μy = 0)
    (hu_var : 0 < ∫ x, x ^ 2 ∂μu) (ht_var : 0 < ∫ x, x ^ 2 ∂μt)
    (hu_exp : Integrable (fun x ↦ Real.exp |x|) μu)
    (ht_exp : Integrable (fun x ↦ Real.exp |x|) μt)
    (hy_exp : Integrable (fun x ↦ Real.exp |x|) μy)
    (α β γ : ℝ) :
    let M := mkPiConfSCM.{u} μu μt μy hu_mean ht_mean hy_mean hu_var ht_var hu_exp ht_exp hy_exp
      α β γ
    M.α = α ∧ M.β = β ∧ M.γ = γ ∧
      IdentDistrib M.εu id M.P μu ∧ IdentDistrib M.εt id M.P μt ∧
        IdentDistrib M.εy id M.P μy :=
  ⟨rfl, rfl, rfl, coord_identDistrib_pi3 μu μt μy 0, coord_identDistrib_pi3 μu μt μy 1,
    coord_identDistrib_pi3 μu μt μy 2⟩

private lemma hasNonGaussianMoment_of_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hID : IdentDistrib X₁ X₂ P₁ P₂)
    (hng : HasNonGaussianMoment X₂ P₂) : HasNonGaussianMoment X₁ P₁ := by
  rw [hasNonGaussianMoment_iff] at hng ⊢
  obtain ⟨n, hn⟩ := hng
  rw [hasNonGaussianMomentAt_iff] at hn
  refine ⟨n, ?_⟩
  rw [hasNonGaussianMomentAt_iff]
  have hm : ∀ k : ℕ, ∫ ω, X₁ ω ^ k ∂P₁ = ∫ ω', X₂ ω' ^ k ∂P₂ := fun k ↦
    (hID.comp (measurable_id.pow_const k)).integral_eq
  rw [hm n, hm (n - 2), hm 2]
  exact hn

private lemma not_identDistrib_of_sq_ne {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} {μ₁ μ₂ : Measure ℝ}
    (h₁ : IdentDistrib X₁ id P₁ μ₁) (h₂ : IdentDistrib X₂ id P₂ μ₂)
    (hsq : ∫ x : ℝ, x ^ 2 ∂μ₁ ≠ ∫ x : ℝ, x ^ 2 ∂μ₂) :
    ¬ IdentDistrib X₁ X₂ P₁ P₂ := by
  intro hID
  apply hsq
  have hID' : IdentDistrib (id : ℝ → ℝ) id μ₁ μ₂ := h₁.symm.trans (hID.trans h₂)
  simpa using (hID'.comp (measurable_id.pow_const 2)).integral_eq

private lemma rad_minimalNonGaussOrder {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hID : IdentDistrib X id P rademacherMeasure) :
    minimalNonGaussOrder X P = 4 := by
  have hex : ∃ n : ℕ, 3 ≤ n ∧ cumulant X n P ≠ 0 := by
    refine ⟨4, by decide, ?_⟩
    rw [cumulant_congr_identDistrib hID 4]
    exact cumulant_id_rademacherMeasure_four_ne_zero
  obtain ⟨hn3, hne, hmin⟩ := minimalNonGaussOrder_spec_of_exists hex
  by_contra hne4
  rcases lt_or_gt_of_ne hne4 with hlt | hgt
  · have heq3 : minimalNonGaussOrder X P = 3 := by omega
    rw [heq3, cumulant_congr_identDistrib hID 3, cumulant_id_rademacherMeasure_three] at hne
    exact hne rfl
  · have h0 := hmin 4 (by decide) hgt
    rw [cumulant_congr_identDistrib hID 4] at h0
    exact cumulant_id_rademacherMeasure_four_ne_zero h0

private noncomputable def radSCM (α β γ : ℝ) : ConfLinearSCM.{u} :=
  mkPiConfSCM.{u} rademacherMeasure rademacherMeasure rademacherMeasure
    rademacher_mean rademacher_mean rademacher_mean rademacher_sq_pos rademacher_sq_pos
    rademacher_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    α β γ

private lemma radSCM_spec (α β γ : ℝ) :
    let M := radSCM.{u} α β γ
    M.α = α ∧ M.β = β ∧ M.γ = γ ∧
      IdentDistrib M.εu id M.P rademacherMeasure ∧
      IdentDistrib M.εt id M.P rademacherMeasure ∧
      IdentDistrib M.εy id M.P rademacherMeasure :=
  mkPiConfSCM_spec rademacherMeasure rademacherMeasure rademacherMeasure
    rademacher_mean rademacher_mean rademacher_mean rademacher_sq_pos rademacher_sq_pos
    rademacher_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    α β γ

private lemma radSCM_sq_moments (α β γ : ℝ) :
    let M := radSCM.{u} α β γ
    ∫ ω, M.εu ω ^ 2 ∂M.P = 1 ∧ ∫ ω, M.εt ω ^ 2 ∂M.P = 1 ∧ ∫ ω, M.εy ω ^ 2 ∂M.P = 1 := by
  obtain ⟨_, _, _, hU, hT, hY⟩ := radSCM_spec.{u} α β γ
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sq_eq_of_identDistrib hU, rademacher_sq_eq]
  · rw [integral_sq_eq_of_identDistrib hT, rademacher_sq_eq]
  · rw [integral_sq_eq_of_identDistrib hY, rademacher_sq_eq]

private lemma radSCM_nonInvariantFactors_gamma (α β γ₁ γ₂ : ℝ) (hγ : γ₁ ≠ γ₂) :
    nonInvariantFactors (radSCM.{u} α β γ₁) (radSCM.{v} α β γ₂) = {.gamma} := by
  obtain ⟨hα₁, _, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u} α β γ₁
  obtain ⟨hα₂, _, hγ₂, hU₂, hT₂, hY₂⟩ := radSCM_spec.{v} α β γ₂
  exact (nonInvariantFactors_eq_singleton_gamma_iff _ _).mpr
    ⟨hα₁.trans hα₂.symm, by rw [hγ₁, hγ₂]; exact hγ, hU₁.trans hU₂.symm,
      hT₁.trans hT₂.symm, hY₁.trans hY₂.symm⟩

private lemma radSCM_nonInvariantFactors_alpha (α₁ α₂ β γ : ℝ) (hα : α₁ ≠ α₂) :
    nonInvariantFactors (radSCM.{u} α₁ β γ) (radSCM.{v} α₂ β γ) = {.alpha} := by
  obtain ⟨hα₁, _, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u} α₁ β γ
  obtain ⟨hα₂, _, hγ₂, hU₂, hT₂, hY₂⟩ := radSCM_spec.{v} α₂ β γ
  exact (nonInvariantFactors_eq_singleton_alpha_iff _ _).mpr
    ⟨by rw [hα₁, hα₂]; exact hα, hγ₁.trans hγ₂.symm, hU₁.trans hU₂.symm,
      hT₁.trans hT₂.symm, hY₁.trans hY₂.symm⟩

private lemma radSCM_quad (α₁ α₂ β γ : ℝ) :
    let M₁ := radSCM.{u} α₁ β γ
    let M₂ := radSCM.{v} α₂ β γ
    case4QuadA M₁.obsDist M₂.obsDist = α₁ ^ 2 - α₂ ^ 2 ∧
      case4QuadB M₁.obsDist M₂.obsDist = (α₁ ^ 2 - α₂ ^ 2) * β + (α₁ - α₂) * γ ∧
      case4QuadC M₁.obsDist M₂.obsDist =
        (α₁ ^ 2 - α₂ ^ 2) * β ^ 2 + 2 * (α₁ - α₂) * γ * β := by
  let M₁ := radSCM.{u} α₁ β γ
  let M₂ := radSCM.{v} α₂ β γ
  obtain ⟨hα₁, hβ₁, hγ₁, _⟩ := radSCM_spec.{u} α₁ β γ
  obtain ⟨hα₂, hβ₂, hγ₂, _⟩ := radSCM_spec.{v} α₂ β γ
  obtain ⟨hu₁, ht₁, hy₁⟩ := radSCM_sq_moments.{u} α₁ β γ
  obtain ⟨hu₂, ht₂, hy₂⟩ := radSCM_sq_moments.{v} α₂ β γ
  refine ⟨?_, ?_, ?_⟩
  · rw [case4QuadA_def, M₁.moment_T_eq_obsDist 2, M₂.moment_T_eq_obsDist 2,
      M₁.moment_sq_T, M₂.moment_sq_T, hu₁, hu₂, ht₁, ht₂, hα₁, hα₂]
    ring
  · rw [case4QuadB_def,
      show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist) =
        ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₁.obsDist by simp,
      show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₂.obsDist) =
        ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₂.obsDist by simp,
      M₁.integral_mul_pow_eq_obsDist 1 1, M₂.integral_mul_pow_eq_obsDist 1 1]
    simp only [pow_one]
    rw [M₁.moment_mul_T_Y, M₂.moment_mul_T_Y, hu₁, hu₂, ht₁, ht₂, hα₁, hα₂, hβ₁, hβ₂, hγ₁, hγ₂]
    ring
  · rw [case4QuadC_def, M₁.moment_Y_eq_obsDist 2, M₂.moment_Y_eq_obsDist 2,
      M₁.moment_sq_Y, M₂.moment_sq_Y, hu₁, hu₂, ht₁, ht₂, hy₁, hy₂,
      hα₁, hα₂, hβ₁, hβ₂, hγ₁, hγ₂]
    ring

end PiBuilder

/-! ### Section 1: Joint non-vacuity witnesses -/

section JointWitnesses

/-- Joint non-vacuity witness for `th:case 1` / `algCase1` under `F = {.epsT}` with active edges
`M₁.HasActiveEdges` and `M₂.HasActiveEdges`. -/
theorem witness_epsT_joint :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.epsT} ∧
        M₁.β = M₂.β ∧ M₁.β = 3 ∧ algCase1 M₁.obsDist M₂.obsDist = 3 := by
  have := radScaled_isProbability 2
  let M₁ := radSCM.{u_1} 1 3 1
  let M₂ := mkPiConfSCM.{u_2} rademacherMeasure (radScaled 2) rademacherMeasure
    rademacher_mean (radScaled_mean 2) rademacher_mean
    rademacher_sq_pos (radScaled_sq_pos (by norm_num))
    rademacher_exp_abs_integrable (radScaled_exp_abs_integrable 2) rademacher_exp_abs_integrable
    1 3 1
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u_1} 1 3 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := mkPiConfSCM_spec.{u_2}
    rademacherMeasure (radScaled 2) rademacherMeasure
    rademacher_mean (radScaled_mean 2) rademacher_mean
    rademacher_sq_pos (radScaled_sq_pos (by norm_num))
    rademacher_exp_abs_integrable (radScaled_exp_abs_integrable 2) rademacher_exp_abs_integrable
    1 3 1
  have hTne : ¬ IdentDistrib M₁.εt M₂.εt M₁.P M₂.P :=
    not_identDistrib_of_sq_ne hT₁ hT₂ (by
      rw [integral_pow_rademacherMeasure 2, radScaled_sq_eq]
      norm_num)
  have hF : nonInvariantFactors M₁ M₂ = {.epsT} :=
    (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mpr
      ⟨hα₁.trans hα₂.symm, hγ₁.trans hγ₂.symm, hU₁.trans hU₂.symm, hTne, hY₁.trans hY₂.symm⟩
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hβ₁, ?_⟩
  rw [algCase1_eq_beta M₁ M₂ hF (hβ₁.trans hβ₂.symm), hβ₁]

/-- Joint non-vacuity witness for `th:case 2` / `algCase2` under `F = {.epsU}` with active edges
and non-Gaussian `εt`. -/
theorem witness_epsU_joint :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.epsU} ∧
        M₁.β = M₂.β ∧ M₁.β = 3 ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        algCase2 M₁.obsDist M₂.obsDist = 3 := by
  have := radScaled_isProbability 2
  let M₁ := radSCM.{u_1} 1 3 1
  let M₂ := mkPiConfSCM.{u_2} (radScaled 2) rademacherMeasure rademacherMeasure
    (radScaled_mean 2) rademacher_mean rademacher_mean
    (radScaled_sq_pos (by norm_num)) rademacher_sq_pos
    (radScaled_exp_abs_integrable 2) rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 3 1
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u_1} 1 3 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := mkPiConfSCM_spec.{u_2}
    (radScaled 2) rademacherMeasure rademacherMeasure
    (radScaled_mean 2) rademacher_mean rademacher_mean
    (radScaled_sq_pos (by norm_num)) rademacher_sq_pos
    (radScaled_exp_abs_integrable 2) rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 3 1
  have hUne : ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P :=
    not_identDistrib_of_sq_ne hU₁ hU₂ (by
      rw [integral_pow_rademacherMeasure 2, radScaled_sq_eq]
      norm_num)
  have hF : nonInvariantFactors M₁ M₂ = {.epsU} :=
    (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mpr
      ⟨hα₁.trans hα₂.symm, hγ₁.trans hγ₂.symm, hUne, hT₁.trans hT₂.symm, hY₁.trans hY₂.symm⟩
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hβ₁, hng, ?_⟩
  rw [algCase2_eq_beta M₁ M₂ hF (hβ₁.trans hβ₂.symm) hng, hβ₁]

/-- Joint non-vacuity witness for `th:case 3` / `algCase3` under `F = {.gamma}` with active edges
and non-Gaussian `εt`. -/
theorem witness_gamma_joint :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.gamma} ∧
        M₁.β = M₂.β ∧ M₁.β = 3 ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        algCase3 M₁.obsDist M₂.obsDist = 3 := by
  let M₁ := radSCM.{u_1} 1 3 1
  let M₂ := radSCM.{u_2} 1 3 2
  obtain ⟨hα₁, hβ₁, hγ₁, _, hT₁, _⟩ := radSCM_spec.{u_1} 1 3 1
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 1 3 2
  have hF := radSCM_nonInvariantFactors_gamma.{u_1, u_2} 1 3 1 2 (by norm_num)
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hβ₁, hng, ?_⟩
  rw [algCase3_eq_beta M₁ M₂ hF (by rw [hα₁]; norm_num) (hβ₁.trans hβ₂.symm) hng, hβ₁]

/-- Joint non-vacuity witness for `th:case 4` / `algCase4` under `F = {.alpha}` with active edges,
non-Gaussian `εu`, and explicit non-vanishing of `case4BadPoly`. -/
theorem witness_alpha_joint :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.alpha} ∧
        M₁.β = M₂.β ∧ M₁.β = 3 ∧ HasNonGaussianMoment M₁.εu M₁.P ∧
        (let n₀ := minimalNonGaussOrder M₁.εu M₁.P
         MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
           (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
             (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) ∧
        algCase4 M₁.obsDist M₂.obsDist = 3 := by
  let M₁ := radSCM.{u_1} 1 3 1
  let M₂ := radSCM.{u_2} 2 3 1
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, _⟩ := radSCM_spec.{u_1} 1 3 1
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 2 3 1
  obtain ⟨hu2, ht2, _⟩ := radSCM_sq_moments.{u_1} 1 3 1
  have hF := radSCM_nonInvariantFactors_alpha.{u_1, u_2} 1 2 3 1 (by norm_num)
  have hng : HasNonGaussianMoment M₁.εu M₁.P :=
    hasNonGaussianMoment_of_identDistrib hU₁ rademacher_hasNonGaussianMoment
  have hn₀ : minimalNonGaussOrder M₁.εu M₁.P = 4 := rad_minimalNonGaussOrder hU₁
  have hku : cumulant M₁.εu 4 M₁.P = -2 := by
    rw [cumulant_congr_identDistrib hU₁ 4, cumulant_id_rademacherMeasure_four]
  have hkt : cumulant M₁.εt 4 M₁.P = -2 := by
    rw [cumulant_congr_identDistrib hT₁ 4, cumulant_id_rademacherMeasure_four]
  have hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0 := by
    dsimp only
    rw [hn₀, hu2, ht2, hku, hkt, hα₁, hα₂, hγ₁]
    simp only [case4BadPoly_def, map_mul, map_add, map_sub, map_neg, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hβ₁, hng, hgood, ?_⟩
  rw [algCase4_eq_beta M₁ M₂ hF (hβ₁.trans hβ₂.symm) hng hgood, hβ₁]

/-- Joint non-vacuity witness for `CovariateLinearSCM 2`: active confounding edges, nonzero
covariate weights `wT` and `wY`, and positive-definite covariate second-moment matrix. -/
theorem witness_covariate_joint :
    ∃ M : CovariateLinearSCM 2,
      M.core.HasActiveEdges ∧ M.wT ≠ 0 ∧ M.wY ≠ 0 ∧
        (∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < ∫ ω, (∑ j, u j * M.X ω j) ^ 2 ∂M.core.P) := by
  let μ5 : Fin 5 → Measure ℝ := fun _ ↦ rademacherMeasure
  have h5_indep := iIndepFun_coord_piMeasure.{u_1} μ5
  have h3_indep :
      iIndepFun ![fun ω : ULift.{u_1} (Fin 5 → ℝ) ↦ ω.down 0,
        fun ω ↦ ω.down 1, fun ω ↦ ω.down 2] (piMeasure.{u_1} μ5) := by
    have hpre := h5_indep.precomp (g := ![0, 1, 2]) (by decide)
    convert hpre using 1
    ext i ω
    fin_cases i <;> rfl
  have hmean : ∀ i : Fin 5,
      ∫ ω : ULift.{u_1} (Fin 5 → ℝ), ω.down i ∂piMeasure.{u_1} μ5 = 0 := fun i ↦ by
    have hID :=
      identDistrib_of_measurePreserving_id (measurePreserving_coord_piMeasure.{u_1} μ5 i)
    simpa [μ5] using hID.integral_eq.trans rademacher_mean
  have hsq : ∀ i : Fin 5,
      ∫ ω : ULift.{u_1} (Fin 5 → ℝ), ω.down i ^ 2 ∂piMeasure.{u_1} μ5 = 1 := fun i ↦ by
    have hID :=
      identDistrib_of_measurePreserving_id (measurePreserving_coord_piMeasure.{u_1} μ5 i)
    simpa [μ5, rademacher_sq_eq] using integral_sq_eq_of_identDistrib hID
  have hfin_ana : ∀ i : Fin 5,
      HasFiniteMoments (fun ω : ULift.{u_1} (Fin 5 → ℝ) ↦ ω.down i) (piMeasure.{u_1} μ5) ∧
      HasAnalyticMomentSeries (fun ω : ULift.{u_1} (Fin 5 → ℝ) ↦ ω.down i)
        (piMeasure.{u_1} μ5) :=
    fun i ↦ piMeasure_coord_reg.{u_1} μ5 i rademacher_exp_abs_integrable
  let core : ConfLinearSCM.{u_1} := {
    Ω := ULift.{u_1} (Fin 5 → ℝ)
    measΩ := inferInstance
    P := piMeasure.{u_1} μ5
    probP := piMeasure_isProb μ5
    εu := fun ω ↦ ω.down 0
    εt := fun ω ↦ ω.down 1
    εy := fun ω ↦ ω.down 2
    meas_εu := (measurable_pi_apply 0).comp measurable_down
    meas_εt := (measurable_pi_apply 1).comp measurable_down
    meas_εy := (measurable_pi_apply 2).comp measurable_down
    indep := h3_indep
    mean_εu := hmean 0
    mean_εt := hmean 1
    mean_εy := hmean 2
    var_pos_εu := by rw [hsq 0]; exact zero_lt_one
    var_pos_εt := by rw [hsq 1]; exact zero_lt_one
    finiteMoments_εu := (hfin_ana 0).1
    finiteMoments_εt := (hfin_ana 1).1
    finiteMoments_εy := (hfin_ana 2).1
    analytic_εu := (hfin_ana 0).2
    analytic_εt := (hfin_ana 1).2
    analytic_εy := (hfin_ana 2).2
    α := 1
    β := 1
    γ := 1 }
  let X : core.Ω → Fin 2 → ℝ := fun ω j ↦ ω.down (j.natAdd 3)
  have hmX : ∀ j : Fin 2, Measurable (fun ω ↦ X ω j) := fun j ↦
    (measurable_pi_apply (j.natAdd 3)).comp measurable_down
  have hmemX : ∀ j : Fin 2, MemLp (fun ω ↦ X ω j) 2 core.P := fun j ↦
    (memLp_two_iff_integrable_sq (hmX j).aestronglyMeasurable).mpr
      ((hasFiniteMoments_iff _ _).mp (hfin_ana (j.natAdd 3)).1 2)
  have hmeanX : ∀ j : Fin 2, ∫ ω, X ω j ∂core.P = 0 := fun j ↦ hmean (j.natAdd 3)
  have hindX : IndepFun X (fun ω ↦ ![core.εu ω, core.εt ω, core.εy ω]) core.P := by
    let S : Finset (Fin 5) := {3, 4}
    let T : Finset (Fin 5) := {0, 1, 2}
    have hm5 : ∀ i : Fin 5, Measurable (fun ω : ULift.{u_1} (Fin 5 → ℝ) ↦ ω.down i) :=
      fun i ↦ (measurable_pi_apply i).comp measurable_down
    have hfin := h5_indep.indepFun_finset S T (by decide) hm5
    let g₁ : (S → ℝ) → (Fin 2 → ℝ) := fun f j ↦ f ⟨j.natAdd 3, by fin_cases j <;> decide⟩
    let g₂ : (T → ℝ) → (Fin 3 → ℝ) := fun f ↦
      ![f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩]
    have hg₁ : Measurable g₁ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    have hg₂ : Measurable g₂ := measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_pi_apply _
      · exact measurable_pi_apply _
      · exact measurable_pi_apply _
    have hcomp := hfin.comp hg₁ hg₂
    convert hcomp using 1
    · ext ω j
      simp [X, g₁]
    · ext ω i
      fin_cases i <;> rfl
  let M : CovariateLinearSCM.{u_1} 2 := {
    core := core
    X := X
    meas_X := hmX
    memLp_X := hmemX
    mean_X := hmeanX
    indep_X := hindX
    wT := ![1, 1]
    wY := ![1, 1] }
  have hwT : M.wT ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [M] at h0
  have hwY : M.wY ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [M] at h0
  refine ⟨M, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨one_ne_zero, one_ne_zero⟩, hwT, hwY,
    fun v hv ↦ ?_⟩
  have hind34 : (fun ω ↦ M.X ω 0) ⟂ᵢ[M.core.P] (fun ω ↦ M.X ω 1) :=
    h5_indep.indepFun (i := 3) (j := 4) (by decide)
  have hprod0 : ∫ ω, M.X ω 0 * M.X ω 1 ∂M.core.P = 0 := by
    rw [hind34.integral_fun_mul_eq_mul_integral (hmX 0).aestronglyMeasurable
      (hmX 1).aestronglyMeasurable, hmeanX 0, zero_mul]
  have hint_sq0 : Integrable (fun ω ↦ M.X ω 0 ^ 2) M.core.P :=
    (hasFiniteMoments_iff _ _).mp (hfin_ana 3).1 2
  have hint_sq1 : Integrable (fun ω ↦ M.X ω 1 ^ 2) M.core.P :=
    (hasFiniteMoments_iff _ _).mp (hfin_ana 4).1 2
  have hint_prod : Integrable (fun ω ↦ M.X ω 0 * M.X ω 1) M.core.P :=
    (hmemX 0).integrable_mul (hmemX 1)
  have hexp : (fun ω ↦ (∑ j : Fin 2, v j * M.X ω j) ^ 2) =
      fun ω ↦ (v 0 ^ 2 * M.X ω 0 ^ 2 + v 1 ^ 2 * M.X ω 1 ^ 2) +
        (2 * v 0 * v 1) * (M.X ω 0 * M.X ω 1) := by
    ext ω
    rw [Fin.sum_univ_two]
    ring
  rw [hexp, integral_add (f := fun ω ↦ v 0 ^ 2 * M.X ω 0 ^ 2 + v 1 ^ 2 * M.X ω 1 ^ 2)
    (g := fun ω ↦ 2 * v 0 * v 1 * (M.X ω 0 * M.X ω 1))
    ((hint_sq0.const_mul _).add (hint_sq1.const_mul _)) (hint_prod.const_mul _),
    integral_add (f := fun ω ↦ v 0 ^ 2 * M.X ω 0 ^ 2) (g := fun ω ↦ v 1 ^ 2 * M.X ω 1 ^ 2)
      (hint_sq0.const_mul _) (hint_sq1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hprod0, mul_zero, add_zero]
  have hx0 : ∫ ω, M.X ω 0 ^ 2 ∂M.core.P = 1 := hsq 3
  have hx1 : ∫ ω, M.X ω 1 ^ 2 ∂M.core.P = 1 := hsq 4
  rw [hx0, hx1, mul_one, mul_one]
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    apply hv
    ext j
    fin_cases j <;> simp [hboth.1, hboth.2]
  rcases hv_nz with hv0 | hv1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv1)

/-- Necessity of `HasActiveEdges` (`α ≠ 0 ∧ γ ≠ 0`) for non-identifiability: whenever
`M.α = 0 ∨ M.γ = 0`, single-domain ordinary least squares recovers `M.β` exactly. -/
theorem witness_degenerate_edges_identifiable (M : ConfLinearSCM.{u})
    (hdeg : M.α = 0 ∨ M.γ = 0) :
    (∫ p : ℝ × ℝ, p.1 * p.2 ∂M.obsDist) / (∫ p : ℝ × ℝ, p.1 ^ 2 ∂M.obsDist) = M.β := by
  have hnum : ∫ p : ℝ × ℝ, p.1 * p.2 ∂M.obsDist =
      M.β * (M.α ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + ∫ ω, M.εt ω ^ 2 ∂M.P) := by
    have h11 : (fun p : ℝ × ℝ ↦ p.1 * p.2) = fun p : ℝ × ℝ ↦ p.1 ^ 1 * p.2 ^ 1 := by
      ext p; ring
    rw [h11, M.integral_mul_pow_eq_obsDist 1 1]
    simp only [pow_one]
    rw [M.moment_mul_T_Y]
    rcases hdeg with hα | hγ
    · simp [hα]
    · simp [hγ]; ring
  have hden : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂M.obsDist =
      M.α ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + ∫ ω, M.εt ω ^ 2 ∂M.P := by
    rw [M.moment_T_eq_obsDist 2, M.moment_sq_T]
  have hpos : 0 < M.α ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + ∫ ω, M.εt ω ^ 2 ∂M.P :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) M.var_pos_εu.le) M.var_pos_εt
  rw [hnum, hden, mul_div_cancel_right₀ M.β hpos.ne']

end JointWitnesses

/-! ### Section 2: Compiling counterexamples for Case-1 source discrepancies -/

section ErrataCounterexamples

private lemma radSCM_cumulants_at_one (β γ : ℝ) :
    let M := radSCM.{u} 1 β γ
    cumulant (fun ω ↦ M.α * M.εu ω) 3 M.P = 0 ∧
      cumulant M.εt 3 M.P = 0 ∧
      cumulant (fun ω ↦ M.α * M.εu ω) 4 M.P = -2 ∧
      cumulant M.εt 4 M.P = -2 ∧
      (∀ j : ℕ, 3 ≤ j → j < 4 → cumulant (fun ω ↦ M.α * M.εu ω) j M.P = 0) ∧
      (∀ j : ℕ, 3 ≤ j → j < 4 → cumulant M.εt j M.P = 0) := by
  obtain ⟨hα, _, _, hU, hT, _⟩ := radSCM_spec.{u} 1 β γ
  have heq : (fun ω ↦ (radSCM.{u} 1 β γ).α * (radSCM.{u} 1 β γ).εu ω) =
      (radSCM.{u} 1 β γ).εu := by
    ext ω; rw [hα, one_mul]
  have hkU3 : cumulant (fun ω ↦ (radSCM.{u} 1 β γ).α * (radSCM.{u} 1 β γ).εu ω) 3
      (radSCM.{u} 1 β γ).P = 0 := by
    rw [heq, cumulant_congr_identDistrib hU 3, cumulant_id_rademacherMeasure_three]
  have hkT3 : cumulant (radSCM.{u} 1 β γ).εt 3 (radSCM.{u} 1 β γ).P = 0 := by
    rw [cumulant_congr_identDistrib hT 3, cumulant_id_rademacherMeasure_three]
  refine ⟨hkU3, hkT3, ?_, ?_,
    fun j hj3 hj4 ↦ (show j = 3 by omega) ▸ hkU3,
    fun j hj3 hj4 ↦ (show j = 3 by omega) ▸ hkT3⟩
  · rw [heq, cumulant_congr_identDistrib hU 4, cumulant_id_rademacherMeasure_four]
  · rw [cumulant_congr_identDistrib hT 4, cumulant_id_rademacherMeasure_four]

/-- Counterexample for Case 3 even-`n*` root exponent (`uai2025.tex`, Step 5 & Algorithm 3):
the source uses `l = n* - 1 = 3` at `n* = 4`, which fails to recover `|a| = 2` and `|b| = 4`,
whereas repaired `algCase3` (`l = n* - 2 = 2`) recovers `β = 0`. -/
theorem erratum_case3_even_exponent :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.gamma} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        gammaPhi1 M₁.obsDist M₂.obsDist 3 = 0 ∧
        gammaPhi2 M₁.obsDist M₂.obsDist 3 = 0 ∧
        (gammaPhi1 M₁.obsDist M₂.obsDist 4 ≠ 0 ∨ gammaPhi2 M₁.obsDist M₂.obsDist 4 ≠ 0) ∧
        |((gammaPsi1 M₁.obsDist M₂.obsDist 4 1 - gammaPsi2 M₁.obsDist M₂.obsDist 4 1) /
            (gammaPhi1 M₁.obsDist M₂.obsDist 4 - gammaPhi2 M₁.obsDist M₂.obsDist 4))| ^
          ((3 : ℝ)⁻¹) ≠ |M₂.γ / M₁.α - M₁.γ / M₁.α| ∧
        |((gammaPsi1 M₁.obsDist M₂.obsDist 4 1 + gammaPsi2 M₁.obsDist M₂.obsDist 4 1) /
            (gammaPhi1 M₁.obsDist M₂.obsDist 4 + gammaPhi2 M₁.obsDist M₂.obsDist 4))| ^
          ((3 : ℝ)⁻¹) ≠ |M₁.γ / M₁.α + M₂.γ / M₁.α| ∧
        algCase3 M₁.obsDist M₂.obsDist = M₁.β := by
  let M₁ := radSCM.{u_1} 1 0 1
  let M₂ := radSCM.{u_2} 1 0 3
  obtain ⟨hα₁, hβ₁, hγ₁, _, hT₁, _⟩ := radSCM_spec.{u_1} 1 0 1
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 1 0 3
  have hF := radSCM_nonInvariantFactors_gamma.{u_1, u_2} 1 0 1 3 (by norm_num)
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  obtain ⟨hkU3, hkT3, hkU4, hkT4, hvanU4, hvanT4⟩ := radSCM_cumulants_at_one.{u_1} 0 1
  have hα1_ne : M₁.α ≠ 0 := by rw [hα₁]; exact one_ne_zero
  have hβ_eq : M₁.β = M₂.β := hβ₁.trans hβ₂.symm
  have hphi3 := gammaPhi_eq_cumulant M₁ M₂ hF hα1_ne hβ_eq (n := 3) (by decide)
    (fun j hj3 hjlt ↦ by omega) (fun j hj3 hjlt ↦ by omega)
  have hphi4 := gammaPhi_eq_cumulant M₁ M₂ hF hα1_ne hβ_eq (n := 4) (by decide) hvanU4 hvanT4
  have hpsi4 := gammaPsi_even_eq M₁ M₂ hF hα1_ne hβ_eq (n := 4) (by decide) (by decide)
    hvanU4 hvanT4
  rw [hkU3, hkT3] at hphi3
  rw [hkU4, hkT4] at hphi4 hpsi4
  have ha_eq : M₂.γ / M₁.α - M₁.γ / M₁.α = 2 := by rw [hα₁, hγ₁, hγ₂]; norm_num
  have hb_eq : M₁.γ / M₁.α + M₂.γ / M₁.α = 4 := by rw [hα₁, hγ₁, hγ₂]; norm_num
  have hp1_3 : gammaPhi1 M₁.obsDist M₂.obsDist 3 = 0 := by linarith [hphi3.1]
  have hp2_3 : gammaPhi2 M₁.obsDist M₂.obsDist 3 = 0 := by linarith [hphi3.2]
  have hp1_4 : gammaPhi1 M₁.obsDist M₂.obsDist 4 = -12 := by
    rw [hphi4.1, ha_eq, hb_eq]; norm_num
  have hp2_4 : gammaPhi2 M₁.obsDist M₂.obsDist 4 = -4 := by
    rw [hphi4.2, ha_eq, hb_eq]; norm_num
  have hps1_4 : gammaPsi1 M₁.obsDist M₂.obsDist 4 1 = -144 := by
    rw [hpsi4.1, ha_eq, hb_eq]; norm_num
  have hps2_4 : gammaPsi2 M₁.obsDist M₂.obsDist 4 1 = -112 := by
    rw [hpsi4.2, ha_eq, hb_eq]; norm_num
  have ha_wrong :
      |((gammaPsi1 M₁.obsDist M₂.obsDist 4 1 - gammaPsi2 M₁.obsDist M₂.obsDist 4 1) /
          (gammaPhi1 M₁.obsDist M₂.obsDist 4 - gammaPhi2 M₁.obsDist M₂.obsDist 4))| ^
        ((3 : ℝ)⁻¹) ≠ |M₂.γ / M₁.α - M₁.γ / M₁.α| := by
    rw [hps1_4, hps2_4, hp1_4, hp2_4, ha_eq]
    have hq : ((-144 : ℝ) - -112) / (-12 - -4) = 4 := by norm_num
    rw [hq, show |(4 : ℝ)| = 4 by norm_num, show |(2 : ℝ)| = 2 by norm_num]
    intro heq
    have hcube := congrArg (· ^ (3 : ℕ)) heq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hcube
    norm_num at hcube
  have hb_wrong :
      |((gammaPsi1 M₁.obsDist M₂.obsDist 4 1 + gammaPsi2 M₁.obsDist M₂.obsDist 4 1) /
          (gammaPhi1 M₁.obsDist M₂.obsDist 4 + gammaPhi2 M₁.obsDist M₂.obsDist 4))| ^
        ((3 : ℝ)⁻¹) ≠ |M₁.γ / M₁.α + M₂.γ / M₁.α| := by
    rw [hps1_4, hps2_4, hp1_4, hp2_4, hb_eq]
    have hq : ((-144 : ℝ) + -112) / (-12 + -4) = 16 := by norm_num
    rw [hq, show |(16 : ℝ)| = 16 by norm_num, show |(4 : ℝ)| = 4 by norm_num]
    intro heq
    have hcube := congrArg (· ^ (3 : ℕ)) heq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hcube
    norm_num at hcube
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨hα1_ne, by rw [hγ₁]; norm_num⟩,
    (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num, by rw [hγ₂]; norm_num⟩,
    hF, hβ_eq, hng, hp1_3, hp2_3, Or.inl (by rw [hp1_4]; norm_num), ha_wrong, hb_wrong, ?_⟩
  exact algCase3_eq_beta M₁ M₂ hF hα1_ne hβ_eq hng

/-- Counterexample for Case 3 Algorithm 3 line 1426 (`uai2025.tex:1426`): printing `sign(b̃)`
instead of `sign(ã)` returns the wrong sign for `a = γ₂/α - γ₁/α` when `b̃ > 0` and `ã < 0`. -/
theorem erratum_case3_alg3_sign_bTilde :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.gamma} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        0 < gammaBTilde M₁.obsDist M₂.obsDist ∧
        gammaATilde M₁.obsDist M₂.obsDist < 0 ∧
        (let aWrong :=
           (if 0 < gammaBTilde M₁.obsDist M₂.obsDist then (1 : ℝ) else -1) *
             |((gammaPsi1 M₁.obsDist M₂.obsDist 4 1 - gammaPsi2 M₁.obsDist M₂.obsDist 4 1) /
                 (gammaPhi1 M₁.obsDist M₂.obsDist 4 - gammaPhi2 M₁.obsDist M₂.obsDist 4))| ^
               ((2 : ℝ)⁻¹)
         aWrong ≠ M₂.γ / M₁.α - M₁.γ / M₁.α ∧
           algCase3 M₁.obsDist M₂.obsDist = M₁.β) := by
  let M₁ := radSCM.{u_1} 1 0 2
  let M₂ := radSCM.{u_2} 1 0 1
  obtain ⟨hα₁, hβ₁, hγ₁, _, hT₁, _⟩ := radSCM_spec.{u_1} 1 0 2
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 1 0 1
  obtain ⟨hu2, ht2, _⟩ := radSCM_sq_moments.{u_1} 1 0 2
  have hF := radSCM_nonInvariantFactors_gamma.{u_1, u_2} 1 0 2 1 (by norm_num)
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  have hα1_ne : M₁.α ≠ 0 := by rw [hα₁]; exact one_ne_zero
  have hβ_eq : M₁.β = M₂.β := hβ₁.trans hβ₂.symm
  have haT : gammaATilde M₁.obsDist M₂.obsDist = -1 := by
    rw [gammaATilde_eq M₁ M₂ hF hα1_ne hβ_eq]
    have hsq : ∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P = 1 := by
      simp_rw [mul_pow, integral_const_mul]
      rw [hα₁, hu2]
      norm_num
    rw [hsq, hα₁, hγ₁, hγ₂]
    norm_num
  have hbT : gammaBTilde M₁.obsDist M₂.obsDist = 3 := by
    rw [gammaBTilde_eq M₁ M₂ hF hα1_ne hβ_eq, ht2, hα₁, hγ₁, hγ₂]
    norm_num
  obtain ⟨_, _, hkU4, hkT4, hvanU4, hvanT4⟩ := radSCM_cumulants_at_one.{u_1} 0 2
  have hphi4 := gammaPhi_eq_cumulant M₁ M₂ hF hα1_ne hβ_eq (n := 4) (by decide) hvanU4 hvanT4
  have hpsi4 := gammaPsi_even_eq M₁ M₂ hF hα1_ne hβ_eq (n := 4) (by decide) (by decide)
    hvanU4 hvanT4
  rw [hkU4, hkT4] at hphi4 hpsi4
  have ha_eq : M₂.γ / M₁.α - M₁.γ / M₁.α = -1 := by rw [hα₁, hγ₁, hγ₂]; norm_num
  have hb_eq : M₁.γ / M₁.α + M₂.γ / M₁.α = 3 := by rw [hα₁, hγ₁, hγ₂]; norm_num
  rw [ha_eq, hb_eq] at hphi4 hpsi4
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨hα1_ne, by rw [hγ₁]; norm_num⟩,
    (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num, by rw [hγ₂]; norm_num⟩,
    hF, hβ_eq, hng, by rw [hbT]; norm_num, by rw [haT]; norm_num, ?_⟩
  dsimp only
  rw [hbT, hpsi4.1, hpsi4.2, hphi4.1, hphi4.2, ha_eq]
  have hif : (if (0 : ℝ) < 3 then (1 : ℝ) else -1) = 1 := by
    simp only [show (0 : ℝ) < 3 by norm_num, ↓reduceIte]
  have hq :
      ((-1 : ℝ) ^ (4 - 1) * -2 + 3 ^ (4 - 1) * -2 -
          (-((-1 : ℝ) ^ (4 - 1)) * -2 + 3 ^ (4 - 1) * -2)) /
        (-1 * -2 + 3 * -2 - (-(-1) * -2 + 3 * -2)) = 1 := by
    norm_num
  rw [hif, hq, one_mul, abs_one, Real.one_rpow]
  exact ⟨by norm_num, algCase3_eq_beta M₁ M₂ hF hα1_ne hβ_eq hng⟩

private lemma gammaPhi_zero_of_gaussian_rademacher (M : ConfLinearSCM.{u})
    (hα : M.α = 1) (hU : IdentDistrib M.εu id M.P (gaussianReal 0 1))
    (hT : IdentDistrib M.εt id M.P rademacherMeasure) (r c : ℝ)
    (hX : ∀ ω, r * M.T ω - 2 * M.Y ω = c * M.εu ω + (-2) * M.εy ω)
    {n : ℕ} (hn : 3 ≤ n) :
    (∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂M.obsDist) =
      ((n : ℝ) - 1) * c * (∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂M.obsDist) ∧
      (Odd n → ∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂M.obsDist = 0) := by
  have hvanU : ∀ j : ℕ, 3 ≤ j → cumulant M.εu j M.P = 0 := fun j hj3 ↦ by
    rw [cumulant_congr_identDistrib hU j, cumulant_id_gaussianReal_of_three_le 0 1 hj3]
  have hU2 : ∫ ω, M.εu ω ^ 2 ∂M.P = 1 := by
    rw [integral_sq_eq_of_identDistrib hU, gaussian01_sq_eq]
  have hT_eq : ∀ ω, M.T ω = M.εu ω + M.εt ω := fun ω ↦ by
    rw [ConfLinearSCM.T_apply, hα, one_mul]
  have hTp_mem : MemLp (fun ω ↦ M.T ω ^ (n - 1)) 2 M.P := by
    refine (memLp_two_iff_integrable_sq
      (M.measurable_T.pow_const (n - 1)).aestronglyMeasurable).mpr ?_
    have hsq : (fun ω ↦ (M.T ω ^ (n - 1)) ^ 2) =
        fun ω ↦ (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) ^ ((n - 1) * 2) := by
      ext ω; simp [ConfLinearSCM.T_apply, pow_mul]
    rw [hsq]
    exact M.integrable_pow_linear3 _ _ _ _
  have hindY : M.εy ⟂ᵢ[M.P] M.T := by
    have h := M.indep_εy_linear_εu_εt M.α 1
    convert h using 1
    ext ω; simp [ConfLinearSCM.T_apply]
  have hY0 : ∫ ω, M.T ω ^ (n - 1) * M.εy ω ∂M.P = 0 := by
    have hindYp := hindY.symm.comp (measurable_id.pow_const (n - 1)) measurable_id
    dsimp only [Function.comp_def, id_eq] at hindYp
    rw [hindYp.integral_fun_mul_eq_mul_integral
      (M.measurable_T.pow_const (n - 1)).aestronglyMeasurable M.meas_εy.aestronglyMeasurable,
      M.mean_εy, mul_zero]
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (n - 1) * (r * p.1 - 2 * p.2)) :=
    (measurable_fst.pow_const (n - 1)).mul
      ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd))
  have hI1 : ∫ p : ℝ × ℝ, p.1 ^ (n - 1) * (r * p.1 - 2 * p.2) ∂M.obsDist =
      c * ∫ ω, (M.εu ω + M.εt ω) ^ (n - 1) * M.εu ω ∂M.P := by
    rw [M.integral_obsDist_eq hm1.aestronglyMeasurable]
    have hpt : (fun ω ↦ M.T ω ^ (n - 1) * (r * M.T ω - 2 * M.Y ω)) =
        fun ω ↦ c * (M.T ω ^ (n - 1) * M.εu ω) + (-2) * (M.T ω ^ (n - 1) * M.εy ω) := by
      ext ω; rw [hX ω]; ring
    rw [hpt, integral_add (f := fun ω ↦ c * (M.T ω ^ (n - 1) * M.εu ω))
        (g := fun ω ↦ (-2) * (M.T ω ^ (n - 1) * M.εy ω))
        ((hTp_mem.integrable_mul M.memLp_εu).const_mul c)
        ((hTp_mem.integrable_mul M.memLp_εy).const_mul (-2)),
      integral_const_mul, integral_const_mul, hY0, mul_zero, add_zero]
    simp_rw [hT_eq]
  have hI2 : ∫ p : ℝ × ℝ, p.1 ^ (n - 2) ∂M.obsDist =
      ∫ ω, (M.εu ω + M.εt ω) ^ (n - 2) ∂M.P := by
    rw [M.moment_T_eq_obsDist (n - 2)]
    simp_rw [hT_eq]
  have hcm := crossMoment_single_sub_eq_cumulant M.meas_εu M.meas_εt M.indep_εu_εt
    M.zero_mem_interior_integrableExpSet_εu M.zero_mem_interior_integrableExpSet_εt
    M.mean_εu 1 hn (fun j hj3 _ ↦ hvanU j hj3)
  simp only [one_mul, mul_one, one_pow, hU2, hvanU n hn, sub_eq_zero] at hcm
  refine ⟨by rw [hI1, hcm, hI2]; ring, fun hn_odd ↦ ?_⟩
  rw [hI2, integral_add_pow_of_indepFun M.meas_εu M.meas_εt M.indep_εu_εt
    M.finiteMoments_εu M.finiteMoments_εt (n - 2)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hm_odd : Odd (n - 2) := by obtain ⟨k, rfl⟩ := hn_odd; exact ⟨k - 1, by omega⟩
  rcases Nat.even_or_odd j with hj_even | hj_odd
  · have hsub_odd : Odd (n - 2 - j) := by
      obtain ⟨a, ha⟩ := hm_odd
      obtain ⟨b, hb⟩ := hj_even
      exact ⟨a - b, by omega⟩
    have h0 : ∫ ω, M.εt ω ^ (n - 2 - j) ∂M.P = 0 := by
      have h := (hT.comp (measurable_id.pow_const (n - 2 - j))).integral_eq
      simp only [Function.comp_def, id_eq] at h
      rw [h, integral_pow_rademacherMeasure]
      simp [Nat.not_even_iff_odd.mpr hsub_odd]
    rw [h0, mul_zero]
  · have h0 : ∫ ω, M.εu ω ^ j ∂M.P = 0 :=
      integral_pow_eq_zero_of_odd_of_forall_cumulant_eq_zero
        M.zero_mem_interior_integrableExpSet_εu M.mean_εu hj_odd (fun k hk3 _ ↦ hvanU k hk3)
    rw [h0, mul_zero, zero_mul]

/-- Counterexample for Case 3 when `b = γ₁ / α + γ₂ / α = 0` and `εu` is Gaussian (`uai2025.tex`,
Step 5 & Algorithm 3): `gammaBTilde` vanishes and both `gammaPhi1` and `gammaPhi2` vanish
identically for all `n ≥ 3` despite `εt` being non-Gaussian, so an unguarded search loop diverges,
whereas repaired `algCase3` exits early with `r / 2 = β`. -/
theorem erratum_case3_b_zero_gaussian_loop :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.gamma} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        (∀ n : ℕ, 3 ≤ n →
          gammaPhi1 M₁.obsDist M₂.obsDist n = 0 ∧
          gammaPhi2 M₁.obsDist M₂.obsDist n = 0) ∧
        gammaBTilde M₁.obsDist M₂.obsDist = 0 ∧
        algCase3 M₁.obsDist M₂.obsDist = M₁.β := by
  let M₁ := mkPiConfSCM.{u_1} (gaussianReal 0 1) rademacherMeasure rademacherMeasure
    gaussian01_mean rademacher_mean rademacher_mean gaussian01_sq_pos rademacher_sq_pos
    gaussian01_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 1
  let M₂ := mkPiConfSCM.{u_2} (gaussianReal 0 1) rademacherMeasure rademacherMeasure
    gaussian01_mean rademacher_mean rademacher_mean gaussian01_sq_pos rademacher_sq_pos
    gaussian01_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 (-1)
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := mkPiConfSCM_spec.{u_1}
    (gaussianReal 0 1) rademacherMeasure rademacherMeasure
    gaussian01_mean rademacher_mean rademacher_mean gaussian01_sq_pos rademacher_sq_pos
    gaussian01_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := mkPiConfSCM_spec.{u_2}
    (gaussianReal 0 1) rademacherMeasure rademacherMeasure
    gaussian01_mean rademacher_mean rademacher_mean gaussian01_sq_pos rademacher_sq_pos
    gaussian01_exp_abs_integrable rademacher_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 (-1)
  have hF : nonInvariantFactors M₁ M₂ = {.gamma} :=
    (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mpr
      ⟨hα₁.trans hα₂.symm, by rw [hγ₁, hγ₂]; norm_num, hU₁.trans hU₂.symm,
        hT₁.trans hT₂.symm, hY₁.trans hY₂.symm⟩
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  have hα1_ne : M₁.α ≠ 0 := by rw [hα₁]; exact one_ne_zero
  have hβ_eq : M₁.β = M₂.β := hβ₁.trans hβ₂.symm
  have hr : gammaStep1Ratio M₁.obsDist M₂.obsDist = 4 := by
    rw [gammaStep1Ratio_eq M₁ M₂ hF hα1_ne hβ_eq, hα₁, hβ₁, hγ₁, hγ₂]; norm_num
  have haT : gammaATilde M₁.obsDist M₂.obsDist = -2 := by
    rw [gammaATilde_eq M₁ M₂ hF hα1_ne hβ_eq]
    have hsq : ∫ ω, (M₁.α * M₁.εu ω) ^ 2 ∂M₁.P = 1 := by
      simp_rw [mul_pow, integral_const_mul]
      rw [hα₁, one_pow, one_mul, integral_sq_eq_of_identDistrib hU₁, gaussian01_sq_eq]
    rw [hsq, hα₁, hγ₁, hγ₂]; norm_num
  have hbT : gammaBTilde M₁.obsDist M₂.obsDist = 0 := by
    rw [gammaBTilde_eq M₁ M₂ hF hα1_ne hβ_eq, hα₁, hγ₁, hγ₂]; norm_num
  have hX₁ : ∀ ω, gammaStep1Ratio M₁.obsDist M₂.obsDist * M₁.T ω - 2 * M₁.Y ω =
      (-2) * M₁.εu ω + (-2) * M₁.εy ω := fun ω ↦ by
    rw [hr, ConfLinearSCM.T_apply, M₁.Y_eq_noise, hα₁, hβ₁, hγ₁]; ring
  have hX₂ : ∀ ω, gammaStep1Ratio M₁.obsDist M₂.obsDist * M₂.T ω - 2 * M₂.Y ω =
      2 * M₂.εu ω + (-2) * M₂.εy ω := fun ω ↦ by
    rw [hr, ConfLinearSCM.T_apply, M₂.Y_eq_noise, hα₂, hβ₂, hγ₂]; ring
  have hphi_zero : ∀ n : ℕ, 3 ≤ n →
      gammaPhi1 M₁.obsDist M₂.obsDist n = 0 ∧ gammaPhi2 M₁.obsDist M₂.obsDist n = 0 := by
    intro n hn
    obtain ⟨h1_eq, h1_odd⟩ := gammaPhi_zero_of_gaussian_rademacher M₁ hα₁ hU₁ hT₁ _ (-2) hX₁ hn
    obtain ⟨h2_eq, h2_odd⟩ := gammaPhi_zero_of_gaussian_rademacher M₂ hα₂ hU₂ hT₂ _ 2 hX₂ hn
    by_cases hn_odd : Odd n
    · rw [gammaPhi1_of_odd hn_odd, gammaPhi2_of_odd hn_odd, h1_eq, h2_eq,
        h1_odd hn_odd, h2_odd hn_odd]
      norm_num
    · rw [gammaPhi1_of_not_odd hn_odd, gammaPhi2_of_not_odd hn_odd, h1_eq, h2_eq, haT, hbT]
      constructor <;> ring
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨hα1_ne, by rw [hγ₁]; norm_num⟩,
    (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num, by rw [hγ₂]; norm_num⟩,
    hF, hβ_eq, hng, hphi_zero, hbT, ?_⟩
  rw [algCase3_eq_of_gammaBTilde_eq_zero hbT, hr, hβ₁]
  norm_num

/-- Counterexample for Case 4 swapped quadratic (`uai2025.tex:1192`): the paper writes
`C β̂² - 2 B β̂ + A = 0` with `Y` and `T` reversed, which is nonzero at the true `β = 2`, whereas
the corrected equation `A β̂² - 2 B β̂ + C = 0` holds at `β = 2`. -/
theorem erratum_case4_quadratic_swapped :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.alpha} ∧
        M₁.β = M₂.β ∧
        case4QuadC M₁.obsDist M₂.obsDist * M₁.β ^ 2 -
            2 * case4QuadB M₁.obsDist M₂.obsDist * M₁.β +
            case4QuadA M₁.obsDist M₂.obsDist ≠ 0 ∧
        case4QuadA M₁.obsDist M₂.obsDist * M₁.β ^ 2 -
            2 * case4QuadB M₁.obsDist M₂.obsDist * M₁.β +
            case4QuadC M₁.obsDist M₂.obsDist = 0 := by
  let M₁ := radSCM.{u_1} 1 2 1
  let M₂ := radSCM.{u_2} 2 2 1
  obtain ⟨hα₁, hβ₁, hγ₁, _, _, _⟩ := radSCM_spec.{u_1} 1 2 1
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 2 2 1
  obtain ⟨hA, hB, hC⟩ := radSCM_quad.{u_1, u_2} 1 2 2 1
  have hF := radSCM_nonInvariantFactors_alpha.{u_1, u_2} 1 2 2 1 (by norm_num)
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, ?_, ?_⟩
  · rw [hA, hB, hC, hβ₁]; norm_num
  · rw [hA, hB, hC, hβ₁]; norm_num

/-- Counterexample for Case 4 Algorithm 4 line 633 (`uai2025.tex:633`): when `α₁ = 0`, the
domain-1 statistic `Φ⁽¹⁾(β, n)` vanishes identically for all `n ≥ 3`, causing the one-domain
`while` loop to diverge; testing `Φ⁽¹⁾ ≠ 0 ∨ Φ⁽²⁾ ≠ 0` terminates at `n = 4` and recovers `β`. -/
theorem erratum_case4_alpha1_zero_phi1_vanishes :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.γ ≠ 0 ∧ M₂.γ ≠ 0 ∧ nonInvariantFactors M₁ M₂ = {.alpha} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εu M₁.P ∧
        (∀ n : ℕ, 3 ≤ n → case4Phi1 M₁.obsDist M₁.β n = 0) ∧
        case4Phi2 M₂.obsDist M₁.β 4 ≠ 0 ∧
        algCase4 M₁.obsDist M₂.obsDist = M₁.β := by
  let M₁ := mkPiConfSCM.{u_1} rademacherMeasure (gaussianReal 0 1) rademacherMeasure
    rademacher_mean gaussian01_mean rademacher_mean rademacher_sq_pos gaussian01_sq_pos
    rademacher_exp_abs_integrable gaussian01_exp_abs_integrable rademacher_exp_abs_integrable
    0 2 1
  let M₂ := mkPiConfSCM.{u_2} rademacherMeasure (gaussianReal 0 1) rademacherMeasure
    rademacher_mean gaussian01_mean rademacher_mean rademacher_sq_pos gaussian01_sq_pos
    rademacher_exp_abs_integrable gaussian01_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 1
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := mkPiConfSCM_spec.{u_1}
    rademacherMeasure (gaussianReal 0 1) rademacherMeasure
    rademacher_mean gaussian01_mean rademacher_mean rademacher_sq_pos gaussian01_sq_pos
    rademacher_exp_abs_integrable gaussian01_exp_abs_integrable rademacher_exp_abs_integrable
    0 2 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := mkPiConfSCM_spec.{u_2}
    rademacherMeasure (gaussianReal 0 1) rademacherMeasure
    rademacher_mean gaussian01_mean rademacher_mean rademacher_sq_pos gaussian01_sq_pos
    rademacher_exp_abs_integrable gaussian01_exp_abs_integrable rademacher_exp_abs_integrable
    1 2 1
  have hF : nonInvariantFactors M₁ M₂ = {.alpha} :=
    (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mpr
      ⟨by rw [hα₁, hα₂]; norm_num, hγ₁.trans hγ₂.symm, hU₁.trans hU₂.symm,
        hT₁.trans hT₂.symm, hY₁.trans hY₂.symm⟩
  have hng : HasNonGaussianMoment M₁.εu M₁.P :=
    hasNonGaussianMoment_of_identDistrib hU₁ rademacher_hasNonGaussianMoment
  have hphi1_zero : ∀ n : ℕ, 3 ≤ n → case4Phi1 M₁.obsDist M₁.β n = 0 := fun n _ ↦ by
    rw [case4Phi1_def, case4Phi_def]
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ (p.2 - M₁.β * p.1) ^ (n - 1) * p.1) :=
      ((measurable_snd.sub (measurable_const.mul measurable_fst)).pow_const (n - 1)).mul
        measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ (p.2 - M₁.β * p.1) * p.1) :=
      (measurable_snd.sub (measurable_const.mul measurable_fst)).mul measurable_fst
    have hind_t : M₁.εt ⟂ᵢ[M₁.P] (fun ω ↦ M₁.γ * M₁.εu ω + M₁.εy ω) := by
      have hind2 : iIndepFun ![M₁.εt, M₁.εu, M₁.εy] M₁.P := by
        have h := M₁.indep.precomp (g := ![1, 0, 2]) (by decide)
        convert h using 1
        ext i ω; fin_cases i <;> rfl
      have hs := hind2.comp (fun (i : Fin 3) x ↦ ![1, M₁.γ, 1] i * x)
        (fun _ ↦ measurable_const.mul measurable_id)
      have hm' : ∀ i : Fin 3,
          Measurable ((fun j : Fin 3 ↦
            (fun x ↦ ![1, M₁.γ, 1] j * x) ∘ ![M₁.εt, M₁.εu, M₁.εy] j) i) := fun i ↦ by
        fin_cases i
        · exact measurable_const.mul M₁.meas_εt
        · exact measurable_const.mul M₁.meas_εu
        · exact measurable_const.mul M₁.meas_εy
      have h := hs.indepFun_add_right hm' 0 1 2 (by decide) (by decide)
      convert h using 1
      · ext ω; simp
      · ext ω; simp
    have hmZ : Measurable (fun ω ↦ M₁.γ * M₁.εu ω + M₁.εy ω) :=
      (measurable_const.mul M₁.meas_εu).add M₁.meas_εy
    have hT_eq : ∀ ω, M₁.T ω = M₁.εt ω := fun ω ↦ by
      rw [ConfLinearSCM.T_apply, hα₁, zero_mul, zero_add]
    have hres_eq : ∀ ω, M₁.Y ω - M₁.β * M₁.T ω = M₁.γ * M₁.εu ω + M₁.εy ω := fun ω ↦ by
      rw [ConfLinearSCM.Y_apply]; ring
    have hI1 : ∫ p : ℝ × ℝ, (p.2 - M₁.β * p.1) ^ (n - 1) * p.1 ∂M₁.obsDist = 0 := by
      rw [M₁.integral_obsDist_eq hm1.aestronglyMeasurable]
      simp_rw [hres_eq, hT_eq]
      have hp := hind_t.symm.comp (measurable_id.pow_const (n - 1)) measurable_id
      dsimp only [Function.comp_def, id_eq] at hp
      rw [hp.integral_fun_mul_eq_mul_integral (hmZ.pow_const (n - 1)).aestronglyMeasurable
        M₁.meas_εt.aestronglyMeasurable, M₁.mean_εt, mul_zero]
    have hI2 : ∫ p : ℝ × ℝ, (p.2 - M₁.β * p.1) * p.1 ∂M₁.obsDist = 0 := by
      rw [M₁.integral_obsDist_eq hm2.aestronglyMeasurable]
      simp_rw [hres_eq, hT_eq]
      rw [hind_t.symm.integral_fun_mul_eq_mul_integral hmZ.aestronglyMeasurable
        M₁.meas_εt.aestronglyMeasurable, M₁.mean_εt, mul_zero]
    rw [hI1, hI2, mul_zero, zero_mul, sub_zero]
  have hkU3 : cumulant M₂.εu 3 M₂.P = 0 := by
    rw [cumulant_congr_identDistrib hU₂ 3, cumulant_id_rademacherMeasure_three]
  have hkU4 : cumulant M₂.εu 4 M₂.P = -2 := by
    rw [cumulant_congr_identDistrib hU₂ 4, cumulant_id_rademacherMeasure_four]
  have hphi2_ne : case4Phi2 M₂.obsDist M₁.β 4 ≠ 0 := by
    rw [case4Phi2_def, hβ₁.trans hβ₂.symm,
      case4Phi_eq_at_beta M₂ (n := 4) (by decide) (fun j hj3 hj4 ↦ by
        have hj : j = 3 := by omega
        rw [hj]
        exact hkU3), hkU4, hα₂, hγ₂]
    norm_num
  have hn₀ : minimalNonGaussOrder M₁.εu M₁.P = 4 := rad_minimalNonGaussOrder hU₁
  have hu2 : ∫ ω, M₁.εu ω ^ 2 ∂M₁.P = 1 := by
    rw [integral_sq_eq_of_identDistrib hU₁, rademacher_sq_eq]
  have ht2 : ∫ ω, M₁.εt ω ^ 2 ∂M₁.P = 1 := by
    rw [integral_sq_eq_of_identDistrib hT₁, gaussian01_sq_eq]
  have hku : cumulant M₁.εu 4 M₁.P = -2 := by
    rw [cumulant_congr_identDistrib hU₁ 4, cumulant_id_rademacherMeasure_four]
  have hkt : cumulant M₁.εt 4 M₁.P = 0 := by
    rw [cumulant_congr_identDistrib hT₁ 4, cumulant_id_gaussianReal_of_three_le 0 1 (by decide)]
  have hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0 := by
    dsimp only
    rw [hn₀, hu2, ht2, hku, hkt, hα₁, hα₂, hγ₁]
    simp only [case4BadPoly_def, map_mul, map_add, map_sub, map_neg, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  refine ⟨M₁, M₂, by rw [hγ₁]; norm_num, by rw [hγ₂]; norm_num, hF, hβ₁.trans hβ₂.symm, hng,
    hphi1_zero, hphi2_ne, ?_⟩
  exact algCase4_eq_beta M₁ M₂ hF (hβ₁.trans hβ₂.symm) hng hgood

/-- Counterexample for the Case 4 polynomial-degree argument (`uai2025.tex:1310`): when `n` is
even with `4 ≤ n` and `a₂ = -a₁`, the leading degree-`n` coefficient in `a₁` vanishes
identically. -/
theorem erratum_case4_even_leading_coeff_vanishes :
    ∀ (n : ℕ), Even n → 4 ≤ n → ∀ (α₁ α₂ b u2 t2 ku kt : ℝ),
      ((Polynomial.C (α₁ * u2) * Polynomial.X + Polynomial.C (b * t2)) *
          (Polynomial.C (α₂ * ku) * (-Polynomial.X) ^ (n - 1) +
            Polynomial.C (b ^ (n - 1) * kt)) -
        (Polynomial.C (α₂ * u2) * (-Polynomial.X) + Polynomial.C (b * t2)) *
          (Polynomial.C (α₁ * ku) * Polynomial.X ^ (n - 1) +
            Polynomial.C (b ^ (n - 1) * kt))).coeff n = 0 := by
  intro n hn_even hn4 α₁ α₂ b u2 t2 ku kt
  have hm_odd : Odd (n - 1) := by
    obtain ⟨k, rfl⟩ := hn_even
    exact ⟨k - 1, by omega⟩
  have hneg : (-Polynomial.X : Polynomial ℝ) ^ (n - 1) = -(Polynomial.X ^ (n - 1)) :=
    hm_odd.neg_pow Polynomial.X
  rw [hneg]
  set p :=
    (Polynomial.C (α₁ * u2) * Polynomial.X + Polynomial.C (b * t2)) *
        (Polynomial.C (α₂ * ku) * -(Polynomial.X ^ (n - 1)) + Polynomial.C (b ^ (n - 1) * kt)) -
      (Polynomial.C (α₂ * u2) * -Polynomial.X + Polynomial.C (b * t2)) *
        (Polynomial.C (α₁ * ku) * Polynomial.X ^ (n - 1) + Polynomial.C (b ^ (n - 1) * kt))
  have hp : p =
      Polynomial.C ((α₁ + α₂) * u2 * (b ^ (n - 1) * kt)) * Polynomial.X -
        Polynomial.C ((α₁ + α₂) * (b * t2) * ku) * Polynomial.X ^ (n - 1) := by
    dsimp only [p]
    have hc : ∀ (x y : ℝ), Polynomial.C x * Polynomial.C y = Polynomial.C (x * y) :=
      fun x y ↦ (Polynomial.C_mul).symm
    calc (Polynomial.C (α₁ * u2) * Polynomial.X + Polynomial.C (b * t2)) *
            (Polynomial.C (α₂ * ku) * -(Polynomial.X ^ (n - 1)) +
              Polynomial.C (b ^ (n - 1) * kt)) -
          (Polynomial.C (α₂ * u2) * -Polynomial.X + Polynomial.C (b * t2)) *
            (Polynomial.C (α₁ * ku) * Polynomial.X ^ (n - 1) + Polynomial.C (b ^ (n - 1) * kt))
        = (Polynomial.C (α₁ * ku) * Polynomial.C (α₂ * u2) -
              Polynomial.C (α₂ * ku) * Polynomial.C (α₁ * u2)) *
            (Polynomial.X * Polynomial.X ^ (n - 1)) +
          (Polynomial.C (α₁ * u2) * Polynomial.C (b ^ (n - 1) * kt) +
              Polynomial.C (α₂ * u2) * Polynomial.C (b ^ (n - 1) * kt)) * Polynomial.X -
          (Polynomial.C (b * t2) * Polynomial.C (α₂ * ku) +
              Polynomial.C (b * t2) * Polynomial.C (α₁ * ku)) * Polynomial.X ^ (n - 1) := by
            ring
      _ = Polynomial.C ((α₁ + α₂) * u2 * (b ^ (n - 1) * kt)) * Polynomial.X -
            Polynomial.C ((α₁ + α₂) * (b * t2) * ku) * Polynomial.X ^ (n - 1) := by
            simp only [hc, ← Polynomial.C_add, ← Polynomial.C_sub]
            have hz : α₁ * ku * (α₂ * u2) - α₂ * ku * (α₁ * u2) = 0 := by ring
            have h1 : α₁ * u2 * (b ^ (n - 1) * kt) + α₂ * u2 * (b ^ (n - 1) * kt) =
                (α₁ + α₂) * u2 * (b ^ (n - 1) * kt) := by ring
            have h2 : b * t2 * (α₂ * ku) + b * t2 * (α₁ * ku) =
                (α₁ + α₂) * (b * t2) * ku := by ring
            rw [hz, Polynomial.C_0, zero_mul, zero_add, h1, h2]
  rw [hp]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ n - 1 := by omega
  simp [h1, h2]

private lemma mgf_const_mul_rademacher {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hm : Measurable X) (hID : IdentDistrib X id P rademacherMeasure) (a t : ℝ) :
    mgf (fun ω ↦ a * X ω) P t = Real.cosh (a * t) := by
  rw [mgf_const_mul, ← congrFun (mgf_id_map hm.aemeasurable) (a * t), hID.map_eq, Measure.map_id,
    mgf_id_rademacherMeasure]

private lemma identDistrib_linear3_neg_first (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hU₁ : IdentDistrib M₁.εu id M₁.P rademacherMeasure)
    (hU₂ : IdentDistrib M₂.εu id M₂.P rademacherMeasure)
    (hT₁ : IdentDistrib M₁.εt id M₁.P rademacherMeasure)
    (hT₂ : IdentDistrib M₂.εt id M₂.P rademacherMeasure)
    (hY₁ : IdentDistrib M₁.εy id M₁.P rademacherMeasure)
    (hY₂ : IdentDistrib M₂.εy id M₂.P rademacherMeasure)
    {c₀ c₁ c₂ : ℝ} :
    IdentDistrib (fun ω ↦ c₀ * M₁.εu ω + c₁ * M₁.εt ω + c₂ * M₁.εy ω)
      (fun ω ↦ (-c₀) * M₂.εu ω + c₁ * M₂.εt ω + c₂ * M₂.εy ω) M₁.P M₂.P := by
  let Z₁ := fun ω ↦ c₀ * M₁.εu ω + c₁ * M₁.εt ω + c₂ * M₁.εy ω
  let Z₂ := fun ω ↦ (-c₀) * M₂.εu ω + c₁ * M₂.εt ω + c₂ * M₂.εy ω
  have hmZ₁ : Measurable Z₁ :=
    ((measurable_const.mul M₁.meas_εu).add (measurable_const.mul M₁.meas_εt)).add
      (measurable_const.mul M₁.meas_εy)
  have hmZ₂ : Measurable Z₂ :=
    ((measurable_const.mul M₂.meas_εu).add (measurable_const.mul M₂.meas_εt)).add
      (measurable_const.mul M₂.meas_εy)
  have hZ₁_int : (0 : ℝ) ∈ interior (integrableExpSet Z₁ M₁.P) :=
    M₁.zero_mem_interior_integrableExpSet_linear3 c₀ c₁ c₂
  refine ⟨hmZ₁.aemeasurable, hmZ₂.aemeasurable, ?_⟩
  refine TauCeti.Measure.ext_of_mgf (zero_mem_interior_integrableExpSet_id_map hmZ₁ hZ₁_int) ?_
  filter_upwards with t
  rw [congrFun (mgf_id_map hmZ₁.aemeasurable) t, congrFun (mgf_id_map hmZ₂.aemeasurable) t]
  have hind₁_0 : (fun ω ↦ c₀ * M₁.εu ω) ⟂ᵢ[M₁.P] (fun ω ↦ c₁ * M₁.εt ω + c₂ * M₁.εy ω) :=
    indepFun_scale_left_add_right M₁.meas_εu M₁.meas_εt M₁.meas_εy M₁.indep c₀ c₁ c₂
  have hind₁_12 : (fun ω ↦ c₁ * M₁.εt ω) ⟂ᵢ[M₁.P] (fun ω ↦ c₂ * M₁.εy ω) :=
    (iIndepFun_scale3 M₁.indep c₀ c₁ c₂).indepFun (i := 1) (j := 2) (by decide)
  have hind₂_0 : (fun ω ↦ (-c₀) * M₂.εu ω) ⟂ᵢ[M₂.P] (fun ω ↦ c₁ * M₂.εt ω + c₂ * M₂.εy ω) :=
    indepFun_scale_left_add_right M₂.meas_εu M₂.meas_εt M₂.meas_εy M₂.indep (-c₀) c₁ c₂
  have hind₂_12 : (fun ω ↦ c₁ * M₂.εt ω) ⟂ᵢ[M₂.P] (fun ω ↦ c₂ * M₂.εy ω) :=
    (iIndepFun_scale3 M₂.indep (-c₀) c₁ c₂).indepFun (i := 1) (j := 2) (by decide)
  have hZ₁_eq : Z₁ = (fun ω ↦ c₀ * M₁.εu ω) + (fun ω ↦ c₁ * M₁.εt ω + c₂ * M₁.εy ω) := by
    ext ω; dsimp [Z₁]; ring
  have hZ₂_eq : Z₂ = (fun ω ↦ (-c₀) * M₂.εu ω) + (fun ω ↦ c₁ * M₂.εt ω + c₂ * M₂.εy ω) := by
    ext ω; dsimp [Z₂]; ring
  have h12_eq₁ : (fun ω ↦ c₁ * M₁.εt ω + c₂ * M₁.εy ω) =
      (fun ω ↦ c₁ * M₁.εt ω) + (fun ω ↦ c₂ * M₁.εy ω) := rfl
  have h12_eq₂ : (fun ω ↦ c₁ * M₂.εt ω + c₂ * M₂.εy ω) =
      (fun ω ↦ c₁ * M₂.εt ω) + (fun ω ↦ c₂ * M₂.εy ω) := rfl
  have hm₁_0 : AEStronglyMeasurable (fun ω ↦ c₀ * M₁.εu ω) M₁.P :=
    (measurable_const.mul M₁.meas_εu).aestronglyMeasurable
  have hm₁_1 : AEStronglyMeasurable (fun ω ↦ c₁ * M₁.εt ω) M₁.P :=
    (measurable_const.mul M₁.meas_εt).aestronglyMeasurable
  have hm₁_2 : AEStronglyMeasurable (fun ω ↦ c₂ * M₁.εy ω) M₁.P :=
    (measurable_const.mul M₁.meas_εy).aestronglyMeasurable
  have hm₁_12 : AEStronglyMeasurable (fun ω ↦ c₁ * M₁.εt ω + c₂ * M₁.εy ω) M₁.P :=
    ((measurable_const.mul M₁.meas_εt).add (measurable_const.mul M₁.meas_εy)).aestronglyMeasurable
  have hm₂_0 : AEStronglyMeasurable (fun ω ↦ (-c₀) * M₂.εu ω) M₂.P :=
    (measurable_const.mul M₂.meas_εu).aestronglyMeasurable
  have hm₂_1 : AEStronglyMeasurable (fun ω ↦ c₁ * M₂.εt ω) M₂.P :=
    (measurable_const.mul M₂.meas_εt).aestronglyMeasurable
  have hm₂_2 : AEStronglyMeasurable (fun ω ↦ c₂ * M₂.εy ω) M₂.P :=
    (measurable_const.mul M₂.meas_εy).aestronglyMeasurable
  have hm₂_12 : AEStronglyMeasurable (fun ω ↦ c₁ * M₂.εt ω + c₂ * M₂.εy ω) M₂.P :=
    ((measurable_const.mul M₂.meas_εt).add (measurable_const.mul M₂.meas_εy)).aestronglyMeasurable
  change mgf Z₁ M₁.P t = mgf Z₂ M₂.P t
  rw [hZ₁_eq, hZ₂_eq, hind₁_0.mgf_add' hm₁_0 hm₁_12, hind₂_0.mgf_add' hm₂_0 hm₂_12,
    h12_eq₁, h12_eq₂, hind₁_12.mgf_add' hm₁_1 hm₁_2, hind₂_12.mgf_add' hm₂_1 hm₂_2,
    mgf_const_mul_rademacher M₁.meas_εu hU₁ c₀ t,
    mgf_const_mul_rademacher M₁.meas_εt hT₁ c₁ t,
    mgf_const_mul_rademacher M₁.meas_εy hY₁ c₂ t,
    mgf_const_mul_rademacher M₂.meas_εu hU₂ (-c₀) t,
    mgf_const_mul_rademacher M₂.meas_εt hT₂ c₁ t,
    mgf_const_mul_rademacher M₂.meas_εy hY₂ c₂ t,
    neg_mul, Real.cosh_neg]

/-- Counterexample for Section 3.5 Step 1 (`uai2025.tex:649, 1322`): marginal invariance
`T₁ =^d T₂` and `Y₁ =^d Y₂` can occur simultaneously even when `F = {.gamma}` and the joint
laws `(T₁, Y₁)` and `(T₂, Y₂)` differ. -/
theorem erratum_sec35_step1_same_Y :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.gamma} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εt M₁.P ∧
        IdentDistrib M₁.Y M₂.Y M₁.P M₂.P ∧ M₁.obsDist ≠ M₂.obsDist := by
  let M₁ := radSCM.{u_1} 1 1 1
  let M₂ := radSCM.{u_2} 1 1 (-3)
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u_1} 1 1 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := radSCM_spec.{u_2} 1 1 (-3)
  obtain ⟨hu2₁, ht2₁, _⟩ := radSCM_sq_moments.{u_1} 1 1 1
  obtain ⟨hu2₂, ht2₂, _⟩ := radSCM_sq_moments.{u_2} 1 1 (-3)
  have hF := radSCM_nonInvariantFactors_gamma.{u_1, u_2} 1 1 1 (-3) (by norm_num)
  have hng : HasNonGaussianMoment M₁.εt M₁.P :=
    hasNonGaussianMoment_of_identDistrib hT₁ rademacher_hasNonGaussianMoment
  have hY_id : IdentDistrib M₁.Y M₂.Y M₁.P M₂.P := by
    have hY₁_eq : M₁.Y = fun ω ↦ 2 * M₁.εu ω + 1 * M₁.εt ω + 1 * M₁.εy ω := by
      ext ω; rw [M₁.Y_eq_noise, hα₁, hβ₁, hγ₁]; ring
    have hY₂_eq : M₂.Y = fun ω ↦ (-2) * M₂.εu ω + 1 * M₂.εt ω + 1 * M₂.εy ω := by
      ext ω; rw [M₂.Y_eq_noise, hα₂, hβ₂, hγ₂]; ring
    rw [hY₁_eq, hY₂_eq]
    exact identDistrib_linear3_neg_first M₁ M₂ hU₁ hU₂ hT₁ hT₂ hY₁ hY₂
  have hobs_ne : M₁.obsDist ≠ M₂.obsDist := by
    intro h_eq
    have hint_eq : ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist = ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₂.obsDist := by
      rw [h_eq]
    rw [show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist) =
          ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₁.obsDist by simp,
        show (∫ p : ℝ × ℝ, p.1 * p.2 ∂M₂.obsDist) =
          ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₂.obsDist by simp,
        M₁.integral_mul_pow_eq_obsDist 1 1, M₂.integral_mul_pow_eq_obsDist 1 1] at hint_eq
    simp only [pow_one] at hint_eq
    rw [M₁.moment_mul_T_Y, M₂.moment_mul_T_Y, hu2₁, hu2₂, ht2₁, ht2₂,
      hα₁, hα₂, hβ₁, hβ₂, hγ₁, hγ₂] at hint_eq
    norm_num at hint_eq
  exact ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hng, hY_id, hobs_ne⟩

/-- Counterexample for Section 3.5 Step 1 (`uai2025.tex:649, 1322`): marginal signature
`T₁ =^d T₂` and `Y₁ ≠^d Y₂` can occur under `F = {.alpha}` when `α₂ = -α₁` and `εu` is
symmetric, so marginal tests alone do not separate `F = {.gamma}` from `F = {.alpha}`. -/
theorem erratum_sec35_step1_alpha_neg :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.alpha} ∧
        M₁.β = M₂.β ∧ HasNonGaussianMoment M₁.εu M₁.P ∧
        IdentDistrib M₁.T M₂.T M₁.P M₂.P ∧ ¬ IdentDistrib M₁.Y M₂.Y M₁.P M₂.P := by
  let M₁ := radSCM.{u_1} 1 1 1
  let M₂ := radSCM.{u_2} (-1) 1 1
  obtain ⟨hα₁, hβ₁, hγ₁, hU₁, hT₁, hY₁⟩ := radSCM_spec.{u_1} 1 1 1
  obtain ⟨hα₂, hβ₂, hγ₂, hU₂, hT₂, hY₂⟩ := radSCM_spec.{u_2} (-1) 1 1
  obtain ⟨hu2₁, ht2₁, hy2₁⟩ := radSCM_sq_moments.{u_1} 1 1 1
  obtain ⟨hu2₂, ht2₂, hy2₂⟩ := radSCM_sq_moments.{u_2} (-1) 1 1
  have hF := radSCM_nonInvariantFactors_alpha.{u_1, u_2} 1 (-1) 1 1 (by norm_num)
  have hng : HasNonGaussianMoment M₁.εu M₁.P :=
    hasNonGaussianMoment_of_identDistrib hU₁ rademacher_hasNonGaussianMoment
  have hT_id : IdentDistrib M₁.T M₂.T M₁.P M₂.P := by
    have hT₁_eq : M₁.T = fun ω ↦ 1 * M₁.εu ω + 1 * M₁.εt ω + 0 * M₁.εy ω := by
      ext ω; rw [ConfLinearSCM.T_apply, hα₁]; ring
    have hT₂_eq : M₂.T = fun ω ↦ (-1) * M₂.εu ω + 1 * M₂.εt ω + 0 * M₂.εy ω := by
      ext ω; rw [ConfLinearSCM.T_apply, hα₂]; ring
    rw [hT₁_eq, hT₂_eq]
    exact identDistrib_linear3_neg_first M₁ M₂ hU₁ hU₂ hT₁ hT₂ hY₁ hY₂
  have hY_ne : ¬ IdentDistrib M₁.Y M₂.Y M₁.P M₂.P := by
    intro hID
    have hsq := (hID.comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id_eq] at hsq
    rw [M₁.moment_sq_Y, M₂.moment_sq_Y, hu2₁, hu2₂, ht2₁, ht2₂, hy2₁, hy2₂,
      hα₁, hα₂, hβ₁, hβ₂, hγ₁, hγ₂] at hsq
    norm_num at hsq
  exact ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hng, hT_id, hY_ne⟩

/-- Counterexample for Section 3.5 Step 2 ratio test (`uai2025.tex:654-657, 1351`): when
`case4QuadB = 0`, the unguarded ratio `B / A = C / B` vanishes identically (via `0` denominator in
`C / B`), whereas the cleared-denominator determinant `A * C - B^2 = -9 < 0` detects `F = {.alpha}`
cleanly. -/
theorem erratum_sec35_step2_zero_denom :
    ∃ M₁ M₂ : ConfLinearSCM,
      M₁.HasActiveEdges ∧ M₂.HasActiveEdges ∧ nonInvariantFactors M₁ M₂ = {.alpha} ∧
        M₁.β = M₂.β ∧
        M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst ∧
        case4QuadB M₁.obsDist M₂.obsDist = 0 ∧
        case4QuadB M₁.obsDist M₂.obsDist / case4QuadA M₁.obsDist M₂.obsDist =
          case4QuadC M₁.obsDist M₂.obsDist / case4QuadB M₁.obsDist M₂.obsDist ∧
        case4QuadA M₁.obsDist M₂.obsDist * case4QuadC M₁.obsDist M₂.obsDist -
          case4QuadB M₁.obsDist M₂.obsDist ^ 2 < 0 := by
  let M₁ := radSCM.{u_1} 1 (-1) 3
  let M₂ := radSCM.{u_2} 2 (-1) 3
  obtain ⟨hα₁, hβ₁, hγ₁, _, _, _⟩ := radSCM_spec.{u_1} 1 (-1) 3
  obtain ⟨hα₂, hβ₂, hγ₂, _, _, _⟩ := radSCM_spec.{u_2} 2 (-1) 3
  obtain ⟨hu2₁, ht2₁, _⟩ := radSCM_sq_moments.{u_1} 1 (-1) 3
  obtain ⟨hu2₂, ht2₂, _⟩ := radSCM_sq_moments.{u_2} 2 (-1) 3
  obtain ⟨hA, hB, hC⟩ := radSCM_quad.{u_1, u_2} 1 2 (-1) 3
  have hF := radSCM_nonInvariantFactors_alpha.{u_1, u_2} 1 2 (-1) 3 (by norm_num)
  have hA' : case4QuadA M₁.obsDist M₂.obsDist = -3 := by rw [hA]; norm_num
  have hB' : case4QuadB M₁.obsDist M₂.obsDist = 0 := by rw [hB]; norm_num
  have hC' : case4QuadC M₁.obsDist M₂.obsDist = 3 := by rw [hC]; norm_num
  have hfst_ne : M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst := by
    intro h_eq
    have hsq1 : ∫ x : ℝ, x ^ 2 ∂M₁.obsDist.map Prod.fst = 2 := by
      rw [integral_map (f := fun x : ℝ ↦ x ^ 2) measurable_fst.aemeasurable
        (continuous_pow 2).aestronglyMeasurable, M₁.moment_T_eq_obsDist 2, M₁.moment_sq_T,
        hu2₁, ht2₁, hα₁]
      norm_num
    have hsq2 : ∫ x : ℝ, x ^ 2 ∂M₂.obsDist.map Prod.fst = 5 := by
      rw [integral_map (f := fun x : ℝ ↦ x ^ 2) measurable_fst.aemeasurable
        (continuous_pow 2).aestronglyMeasurable, M₂.moment_T_eq_obsDist 2, M₂.moment_sq_T,
        hu2₂, ht2₂, hα₂]
      norm_num
    rw [h_eq, hsq2] at hsq1
    norm_num at hsq1
  refine ⟨M₁, M₂, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₁]; norm_num,
    by rw [hγ₁]; norm_num⟩, (ConfLinearSCM.hasActiveEdges_iff _).mpr ⟨by rw [hα₂]; norm_num,
    by rw [hγ₂]; norm_num⟩, hF, hβ₁.trans hβ₂.symm, hfst_ne, hB', ?_, ?_⟩
  · rw [hA', hB', hC']; norm_num
  · rw [hA', hB', hC']; norm_num

end ErrataCounterexamples

end Papers.arxiv_2506_11756
