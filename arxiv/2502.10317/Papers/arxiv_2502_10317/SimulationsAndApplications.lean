module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song, "A
   Framework for Covariate-Adjusted Bivariate Causal Discovery", arXiv:2502.10317 (v1),
   https://arxiv.org/abs/2502.10317. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10317.ColliderDetection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Simulation Structural Causal Models and Epigenetic Blood-Pressure Analysis

Formalization under standard Lean axioms of Simulation Models 1–4, the failure of IGCI under
expanding generative dynamics, the counterexample and sharp characterization for the Simulation
Model 4 support condition, and the epigenetic DNA methylation blood-pressure collider analysis
(CpG site averaging, joint affine preprocessing invariance, and candidate gene-pair counts).

## Main declarations

- Models 1–2: `expLinearGFInv`, `simModel1GF`, `simModel1ZSupp`, `isContractingGF_simModel1GF`,
  `contractingAltHyp_simModel1GF`, `simModel2GF`, `simModel2ZSupp`, `isExpandingGF_simModel2GF`,
  `expandingAltHyp_simModel2GF`.
- Model 3: `simModel3GF`, `simModel3ZSupp`, `simModel3ZSupp_nonempty`, `simModel3GFInv`,
  `hasDerivAt_simModel3GF`, `deriv_simModel3GF`, `deriv_simModel3GF_bounds`,
  `meanLogAbsGrad_simModel3GF_le`, `isContractingGF_simModel3GF`,
  `pointwiseCondAsymmetry_simModel3GF_ge`, `contractingAltHyp_simModel3GF`,
  `contractingAltHyp_simModel3GF_full`.
- Model 4 (support characterization & repair): `simModel4GF`, `simModel4ZSuppPaper`,
  `simModel4GFInv`, `meanLogAbsGrad_simModel4GF`, `isExpandingGF_simModel4GF`,
  `isContractingGF_simModel4GF_of_lt`, `not_isExpandingGF_simModel4GF_of_le`,
  `isExpandingGF_simModel4GF_iff`, `isFunctionallyOrthogonal_simModel4GF`,
  `simModel4_not_expanding_on_stated_support`, `simModel4_contracting_region_pos_measure`,
  `simModel4ExpandingZSupp`, `expandingAltHyp_simModel4GF_of_isCompact`,
  `expandingAltHyp_simModel4GF`.
- IGCI: `igciPointwiseCriterion`, `igciPointwiseCriterion_holds_of_isContractingGF`,
  `igciCriterion_fails_on_expanding`, `igciCriterion_fails_on_simModel2`.
- Epigenetic BP analysis: `geneMethylationAvg`, `geneMethylationAvg_const`,
  `geneMethylationAvg_mem_Icc_zero_one`, `affinePreprocess`, `affinePreprocess_geneMethylationAvg`,
  `measureCondEntropy_map_affinePreprocess`, `measurePointwiseAsymmetry_map_same_affine`,
  `measureCondAsymmetry_map_same_affine`, `measureCondAsymmetryStar_map_same_affine`,
  `measurePointwiseAsymmetry_map_different_affine`, `dbpCandidateGeneCount`,
  `dbpCandidatePairCount_eq`, `sbpCandidateGeneCount`, `sbpCandidatePairCount_eq`.

## Source correspondence

- `01_manuscript.tex`, Section 7 (`\label{sec:sim}`, lines
  343–422): Models 1–4 (lines 348–353) and Finding 4 (line 419).
- `01_manuscript.tex`, Section 8 (`\label{sec:rda}`, lines
  425–484): CpG averaging and joint affine preprocessing (line 437), and DBP/SBP candidate pair
  counts `C(8, 2) = 28` and `C(9, 2) = 36` (lines 444, 461).

## Formalization Notes

- `01_manuscript.tex`, Section 7 (lines 352–353,
  arXiv:2502.10317v1): for Model 4 (`Y = 2 Z₁² X + cos(Z₂) + ε`) with `Z₁, Z₂ ~ U(-1, 1)`, the
  generating function on `[0, 1]` is expanding iff `1 < 2 * z.1 ^ 2` (`|z₁| > 1 / √2`), whereas it
  is contracting on the positive-measure subinterval `0 < |z₁| < 1 / √2`. Both the sharp boundary
  characterization and the repaired population identification on an expanding covariate support
  are proved (`simModel4_not_expanding_on_stated_support`,
  `simModel4_contracting_region_pos_measure`, `isExpandingGF_simModel4GF_iff`,
  `expandingAltHyp_simModel4GF`).
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace Papers.arxiv_2502_10317

/-! ### Simulation Studies: Structural Causal Models 1 and 2 -/

/-- Inverse `y ↦ (log y - z.1) / z.2` of the exponential linear generating mechanism
`x ↦ exp (z.1 + z.2 * x)` used in Simulation Models 1 and 2. -/
def expLinearGFInv (z : ℝ × ℝ) (y : ℝ) : ℝ := (log y - z.1) / z.2
theorem expLinearGFInv_def (z : ℝ × ℝ) (y : ℝ) : expLinearGFInv z y = (log y - z.1) / z.2 := by rfl
@[simp, grind =] theorem expLinearGFInv_apply (z : ℝ × ℝ) (y : ℝ) :
    expLinearGFInv z y = (log y - z.1) / z.2 := by rfl
private lemma deriv_exp_z_linear (z : ℝ × ℝ) (x : ℝ) :
    deriv (fun t : ℝ ↦ exp (z.1 + z.2 * t)) x = z.2 * exp (z.1 + z.2 * x) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ z.1 + z.2 * t) z.2 x := by
    simpa using ((hasDerivAt_id x).const_mul z.2).const_add z.1
  exact (by simpa [mul_comm] using h1.exp : HasDerivAt _ _ x).deriv
private lemma setIntegral_Icc_zero_one_linear (a b : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (a + b * x) = a + b / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ a * t + b * (t ^ 2 / 2)) (a + b * x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t : ℝ ↦ b * (t ^ 2 / 2)) (b * x) x := by
      convert ((hasDerivAt_pow 2 x).div_const 2).const_mul b using 1; ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun x : ℝ ↦ a + b * x) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
private lemma vol_Icc01_pos : 0 < volume.real (Set.Icc (0 : ℝ) 1) := by
  rw [Real.volume_real_Icc_of_le zero_le_one]; norm_num
private lemma log_abs_deriv_exp_z_linear {z : ℝ × ℝ} (hz2 : 0 < z.2) :
    (fun x : ℝ ↦ log |deriv (fun t : ℝ ↦ exp (z.1 + z.2 * t)) x|) =
      fun x ↦ (log z.2 + z.1) + z.2 * x := by
  ext x; rw [deriv_exp_z_linear, abs_of_pos (mul_pos hz2 (exp_pos _)),
    log_mul hz2.ne' (exp_pos _).ne', log_exp]; ring
private lemma meanLogAbsGrad_exp_z_linear {z : ℝ × ℝ} (hz2 : 0 < z.2) :
    meanLogAbsGrad (Set.Icc 0 1) (fun x ↦ exp (z.1 + z.2 * x)) = log z.2 + z.1 + z.2 / 2 := by
  rw [meanLogAbsGrad_def, Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul,
    log_abs_deriv_exp_z_linear hz2, setIntegral_Icc_zero_one_linear]
private lemma integrableOn_neg_log_unif01 :
    IntegrableOn (fun x : ℝ ↦ -log (uniformCondDensity 0 1 x) * uniformCondDensity 0 1 x)
      (Set.Icc 0 1) volume := by
  refine (integrableOn_const (C := (0 : ℝ)) (by simp)).congr_fun (fun x hx ↦ ?_) measurableSet_Icc
  rw [uniformCondDensity_of_mem zero_lt_one hx]; simp

/-- **Simulation Model 1 generating function**: `g_z(x) = exp(z₁ + z₂ x)` on `[0, 1]`. -/
def simModel1GF (z : ℝ × ℝ) (x : ℝ) : ℝ := exp (z.1 + z.2 * x)
theorem simModel1GF_def (z : ℝ × ℝ) (x : ℝ) : simModel1GF z x = exp (z.1 + z.2 * x) := by rfl
@[simp, grind =] theorem simModel1GF_apply (z : ℝ × ℝ) (x : ℝ) :
    simModel1GF z x = exp (z.1 + z.2 * x) := by rfl
/-- Covariate support `[-2, -1] × (0, 1/2]` for Simulation Model 1 (`Z₁ ~ U(-2, -1)`,
`Z₂ ~ U(0, 0.5)` with `Z₂ > 0`). -/
def simModel1ZSupp : Set (ℝ × ℝ) := Set.Icc (-2) (-1) ×ˢ Set.Ioc 0 (1 / 2)
theorem simModel1ZSupp_def : simModel1ZSupp = Set.Icc (-2) (-1) ×ˢ Set.Ioc 0 (1 / 2) := by rfl
theorem simModel1ZSupp_nonempty : simModel1ZSupp.Nonempty :=
  ⟨(-1, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
/-- Closed-form `meanLogAbsGrad` of Simulation Model 1 on `[0, 1]` for `0 < z.2`. -/
theorem meanLogAbsGrad_simModel1GF {z : ℝ × ℝ} (hz2 : 0 < z.2) :
    meanLogAbsGrad (Set.Icc 0 1) (simModel1GF z) = log z.2 + z.1 + z.2 / 2 :=
  meanLogAbsGrad_exp_z_linear hz2
/-- Upper bound `meanLogAbsGrad (Set.Icc 0 1) (simModel1GF z) ≤ -3 / 4 < 0` on `simModel1ZSupp`. -/
theorem meanLogAbsGrad_simModel1GF_le {z : ℝ × ℝ} (hz : z ∈ simModel1ZSupp) :
    meanLogAbsGrad (Set.Icc 0 1) (simModel1GF z) ≤ -(3 / 4 : ℝ) := by
  rcases hz with ⟨⟨_, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩
  rw [meanLogAbsGrad_simModel1GF hz2_lo]; linarith [log_nonpos hz2_lo.le (by linarith)]
/-- **Simulation Model 1 exhibits contracting dynamics** (`IsContractingGF`) on `[0, 1]` for every
`z ∈ simModel1ZSupp`. -/
theorem isContractingGF_simModel1GF {z : ℝ × ℝ} (hz : z ∈ simModel1ZSupp) :
    IsContractingGF (Set.Icc 0 1) (simModel1GF z) := by
  have hz2_lo : 0 < z.2 := hz.2.1; rw [isContractingGF_iff_meanLogAbsGrad_neg]
  have hfn : simModel1GF z = fun x ↦ exp (z.1 + z.2 * x) := rfl
  refine ⟨isCompact_Icc, vol_Icc01_pos, Or.inl fun x _ y _ hxy ↦ exp_le_exp.mpr (by nlinarith),
    (((differentiable_id.const_mul z.2).const_add z.1).exp).differentiableOn,
    fun x _ ↦ by rw [hfn, deriv_exp_z_linear]; exact (mul_pos hz2_lo (exp_pos _)).ne',
    (hfn ▸ log_abs_deriv_exp_z_linear hz2_lo) ▸
      (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc,
    lt_of_le_of_lt (meanLogAbsGrad_simModel1GF_le hz) (by norm_num)⟩
/-- Left-inverse property of `expLinearGFInv z` for `simModel1GF z` when `z.2 ≠ 0`. -/
theorem expLinearGFInv_simModel1GF {z : ℝ × ℝ} (hz2 : z.2 ≠ 0) (x : ℝ) :
    expLinearGFInv z (simModel1GF z x) = x := by
  rw [expLinearGFInv_def, simModel1GF_def, log_exp, add_sub_cancel_left, mul_div_cancel_left₀ x hz2]
/-- Functional orthogonality of Simulation Model 1 under `X | Z = z ~ U(0, 1)`. -/
theorem isFunctionallyOrthogonal_simModel1GF (z : ℝ × ℝ) :
    IsFunctionallyOrthogonal simModel1GF (fun x _ ↦ uniformCondDensity 0 1 x)
      (fun _ ↦ Set.Icc 0 1) z :=
  isFunctionallyOrthogonal_of_uniform_Icc_zero_one simModel1GF z
private lemma pointwiseCondAsymmetry_expLinear_uniform_eq {z : ℝ × ℝ} (hz2 : 0 < z.2) :
    pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel1GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel1GF w '' Set.Icc 0 1)) (fun w ↦ simModel1GF w '' Set.Icc 0 1) z =
      -meanLogAbsGrad (Set.Icc 0 1) (simModel1GF z) := by
  have hfn : simModel1GF z = fun x ↦ exp (z.1 + z.2 * x) := rfl
  have hdiff : Differentiable ℝ (simModel1GF z) :=
    ((differentiable_id.const_mul z.2).const_add z.1).exp
  have hinj : InjOn (simModel1GF z) (Set.Icc 0 1) := fun x₁ _ x₂ _ h ↦
    expLinearGFInv_simModel1GF hz2.ne' x₁ ▸ expLinearGFInv_simModel1GF hz2.ne' x₂ ▸
      congrArg (expLinearGFInv z) h
  have hgrad_base : IntegrableOn (fun x ↦ log |deriv (simModel1GF z) x|) (Set.Icc 0 1) volume :=
    (hfn ▸ log_abs_deriv_exp_z_linear hz2) ▸
      (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc
  have hgrad_int : IntegrableOn
      (fun x ↦ log |deriv (simModel1GF z) x| * uniformCondDensity 0 1 x) (Set.Icc 0 1) volume :=
    hgrad_base.congr_fun (fun x hx ↦ by
      rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one, mul_one]) measurableSet_Icc
  exact pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    (isCondDensityOn_uniform_Icc_zero_one z) (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt)
    hinj (fun x _ ↦ by rw [hfn, deriv_exp_z_linear]; exact (mul_pos hz2 (exp_pos _)).ne')
    (fun x _ ↦ expLinearGFInv_simModel1GF hz2.ne' x) rfl integrableOn_neg_log_unif01 hgrad_int
    (isFunctionallyOrthogonal_simModel1GF z) vol_Icc01_pos hgrad_base
/-- For every `z ∈ simModel1ZSupp`, the pointwise conditional asymmetry of Simulation Model 1 under
`X | Z = z ~ U(0, 1)` is at least `3 / 4 > 0`. -/
theorem pointwiseCondAsymmetry_simModel1GF_ge {z : ℝ × ℝ} (hz : z ∈ simModel1ZSupp) :
    (3 / 4 : ℝ) ≤ pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel1GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel1GF w '' Set.Icc 0 1)) (fun w ↦ simModel1GF w '' Set.Icc 0 1) z := by
  rw [pointwiseCondAsymmetry_expLinear_uniform_eq hz.2.1]
  linarith [meanLogAbsGrad_simModel1GF_le hz]
/-- **Population Causal Identification for Simulation Model 1**: `ContractingAltHyp` holds on
`simModel1ZSupp` (`C_{X → Y | Z} ≥ 3 / 4 > 0`). -/
theorem contractingAltHyp_simModel1GF :
    ContractingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel1GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel1GF w '' Set.Icc 0 1)) (fun w ↦ simModel1GF w '' Set.Icc 0 1)
      simModel1ZSupp :=
  contractingAltHyp_of_uniform_margin simModel1ZSupp_nonempty (by norm_num : (0 : ℝ) < 3 / 4)
    fun _ hz ↦ pointwiseCondAsymmetry_simModel1GF_ge hz

/-- **Simulation Model 2 generating function**: `g_z(x) = exp(z₁ + z₂ x)` on `[0, 1]`. -/
def simModel2GF (z : ℝ × ℝ) (x : ℝ) : ℝ := exp (z.1 + z.2 * x)
theorem simModel2GF_def (z : ℝ × ℝ) (x : ℝ) : simModel2GF z x = exp (z.1 + z.2 * x) := by rfl
@[simp, grind =] theorem simModel2GF_apply (z : ℝ × ℝ) (x : ℝ) :
    simModel2GF z x = exp (z.1 + z.2 * x) := by rfl
/-- Covariate support `[1, 2] × [1, 2]` for Simulation Model 2 (`Z₁, Z₂ ~ U(1, 2)`). -/
def simModel2ZSupp : Set (ℝ × ℝ) := Set.Icc 1 2 ×ˢ Set.Icc 1 2
theorem simModel2ZSupp_def : simModel2ZSupp = Set.Icc 1 2 ×ˢ Set.Icc 1 2 := by rfl
theorem simModel2ZSupp_nonempty : simModel2ZSupp.Nonempty :=
  ⟨(1, 1), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
/-- Closed-form `meanLogAbsGrad` of Simulation Model 2 on `[0, 1]` for `0 < z.2`. -/
theorem meanLogAbsGrad_simModel2GF {z : ℝ × ℝ} (hz2 : 0 < z.2) :
    meanLogAbsGrad (Set.Icc 0 1) (simModel2GF z) = log z.2 + z.1 + z.2 / 2 :=
  meanLogAbsGrad_exp_z_linear hz2
/-- Lower bound `3 / 2 ≤ meanLogAbsGrad (Set.Icc 0 1) (simModel2GF z)` on `simModel2ZSupp`. -/
theorem meanLogAbsGrad_simModel2GF_ge {z : ℝ × ℝ} (hz : z ∈ simModel2ZSupp) :
    (3 / 2 : ℝ) ≤ meanLogAbsGrad (Set.Icc 0 1) (simModel2GF z) := by
  rcases hz with ⟨⟨hz1_lo, _⟩, ⟨hz2_lo, _⟩⟩
  rw [meanLogAbsGrad_simModel2GF (by linarith)]; linarith [log_nonneg hz2_lo]
/-- **Simulation Model 2 exhibits expanding dynamics** (`IsExpandingGF`) on `[0, 1]` for every
`z ∈ simModel2ZSupp`. -/
theorem isExpandingGF_simModel2GF {z : ℝ × ℝ} (hz : z ∈ simModel2ZSupp) :
    IsExpandingGF (Set.Icc 0 1) (simModel2GF z) := by
  have hz2_pos : 0 < z.2 := lt_of_lt_of_le zero_lt_one hz.2.1
  rw [isExpandingGF_iff_meanLogAbsGrad_pos]
  have hfn : simModel2GF z = fun x ↦ exp (z.1 + z.2 * x) := rfl
  refine ⟨isCompact_Icc, vol_Icc01_pos, Or.inl fun x _ y _ hxy ↦ exp_le_exp.mpr (by nlinarith),
    (((differentiable_id.const_mul z.2).const_add z.1).exp).differentiableOn,
    fun x _ ↦ by rw [hfn, deriv_exp_z_linear]; exact (mul_pos hz2_pos (exp_pos _)).ne',
    (hfn ▸ log_abs_deriv_exp_z_linear hz2_pos) ▸
      (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) (meanLogAbsGrad_simModel2GF_ge hz)⟩
/-- Functional orthogonality of Simulation Model 2 under `X | Z = z ~ U(0, 1)`. -/
theorem isFunctionallyOrthogonal_simModel2GF (z : ℝ × ℝ) :
    IsFunctionallyOrthogonal simModel2GF (fun x _ ↦ uniformCondDensity 0 1 x)
      (fun _ ↦ Set.Icc 0 1) z :=
  isFunctionallyOrthogonal_of_uniform_Icc_zero_one simModel2GF z
/-- For every `z ∈ simModel2ZSupp`, the pointwise conditional asymmetry of Simulation Model 2 under
`X | Z = z ~ U(0, 1)` satisfies `pointwiseCondAsymmetry ... z ≤ -3 / 2 < 0`. -/
theorem pointwiseCondAsymmetry_simModel2GF_le {z : ℝ × ℝ} (hz : z ∈ simModel2ZSupp) :
    pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel2GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel2GF w '' Set.Icc 0 1)) (fun w ↦ simModel2GF w '' Set.Icc 0 1) z ≤
      -(3 / 2 : ℝ) := by
  have hz2 : 0 < z.2 := lt_of_lt_of_le zero_lt_one hz.2.1
  change pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel1GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel1GF w '' Set.Icc 0 1)) (fun w ↦ simModel1GF w '' Set.Icc 0 1) z ≤ _
  rw [pointwiseCondAsymmetry_expLinear_uniform_eq hz2,
    show meanLogAbsGrad (Set.Icc 0 1) (simModel1GF z) =
      meanLogAbsGrad (Set.Icc 0 1) (simModel2GF z) from rfl]
  linarith [meanLogAbsGrad_simModel2GF_ge hz]
/-- **Population Causal Identification for Simulation Model 2**: `ExpandingAltHyp` holds on
`simModel2ZSupp` (`C*_{X → Y | Z} ≤ -3 / 2 < 0`). -/
theorem expandingAltHyp_simModel2GF :
    ExpandingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel2GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel2GF w '' Set.Icc 0 1)) (fun w ↦ simModel2GF w '' Set.Icc 0 1)
      simModel2ZSupp :=
  expandingAltHyp_of_uniform_margin simModel2ZSupp_nonempty (by norm_num : (0 : ℝ) < 3 / 2)
    fun _ hz ↦ pointwiseCondAsymmetry_simModel2GF_le hz

/-! ### Simulation Model 3 (Hyperbolic Tangent Contracting Mechanism) -/

/-- **Simulation Model 3 generating function**: `g_z(x) = (1 / 2) * tanh ((1 + z₁) x - z₂)` on
`[0, 1]`. -/
def simModel3GF (z : ℝ × ℝ) (x : ℝ) : ℝ := (1 / 2 : ℝ) * tanh ((1 + z.1) * x - z.2)
theorem simModel3GF_def (z : ℝ × ℝ) (x : ℝ) :
    simModel3GF z x = (1 / 2 : ℝ) * tanh ((1 + z.1) * x - z.2) := by rfl
@[simp, grind =] theorem simModel3GF_apply (z : ℝ × ℝ) (x : ℝ) :
    simModel3GF z x = (1 / 2 : ℝ) * tanh ((1 + z.1) * x - z.2) := by rfl
/-- Covariate support `(-1, 1) × [-1, 1]` for Simulation Model 3 (`Z₁, Z₂ ~ U(-1, 1)` with
`|Z₁| < 1`). -/
def simModel3ZSupp : Set (ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Icc (-1) 1
theorem simModel3ZSupp_def : simModel3ZSupp = Set.Ioo (-1) 1 ×ˢ Set.Icc (-1) 1 := by rfl
/-- The Simulation Model 3 covariate support `(-1, 1) × [-1, 1]` is nonempty. -/
theorem simModel3ZSupp_nonempty : simModel3ZSupp.Nonempty :=
  ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
/-- Explicit inverse `y ↦ ((1 / 2) * log ((1 + 2 * y) / (1 - 2 * y)) + z.2) / (1 + z.1)` of
`simModel3GF z` for `z.1 ≠ -1`. -/
def simModel3GFInv (z : ℝ × ℝ) (y : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * log ((1 + 2 * y) / (1 - 2 * y)) + z.2) / (1 + z.1)
theorem simModel3GFInv_def (z : ℝ × ℝ) (y : ℝ) :
    simModel3GFInv z y =
      ((1 / 2 : ℝ) * log ((1 + 2 * y) / (1 - 2 * y)) + z.2) / (1 + z.1) := by rfl
@[simp, grind =] theorem simModel3GFInv_apply (z : ℝ × ℝ) (y : ℝ) :
    simModel3GFInv z y =
      ((1 / 2 : ℝ) * log ((1 + 2 * y) / (1 - 2 * y)) + z.2) / (1 + z.1) := by rfl
/-- Left-inverse property of `simModel3GFInv z` for `simModel3GF z` whenever `z.1 ≠ -1`. -/
theorem simModel3GFInv_simModel3GF {z : ℝ × ℝ} (hz1 : z.1 ≠ -1) (x : ℝ) :
    simModel3GFInv z (simModel3GF z x) = x := by
  rw [simModel3GFInv_def, simModel3GF_def]
  set u : ℝ := (1 + z.1) * x - z.2
  rw [show 2 * ((1 / 2 : ℝ) * tanh u) = tanh u by ring, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have hden : (exp u + exp (-u)) / 2 ≠ 0 := by positivity
  have h1 : 1 + (exp u - exp (-u)) / 2 / ((exp u + exp (-u)) / 2) =
      exp u / ((exp u + exp (-u)) / 2) := by field_simp [hden]; ring
  have h2 : 1 - (exp u - exp (-u)) / 2 / ((exp u + exp (-u)) / 2) =
      exp (-u) / ((exp u + exp (-u)) / 2) := by field_simp [hden]; ring
  rw [h1, h2, div_div_div_cancel_right₀ hden, ← exp_sub, show u - -u = 2 * u by ring, log_exp]
  have h1z : 1 + z.1 ≠ 0 := fun h ↦ hz1 (by linarith)
  dsimp only [u]; field_simp [h1z]; ring
private lemma hasDerivAt_sinh_real (u : ℝ) : HasDerivAt sinh (cosh u) u := by
  rw [show sinh = fun t : ℝ ↦ (exp t - exp (-t)) / 2 from funext sinh_eq, cosh_eq]
  exact (((hasDerivAt_exp u).sub (hasDerivAt_id u).neg.exp).div_const 2).congr_deriv (by simp)
private lemma hasDerivAt_cosh_real (u : ℝ) : HasDerivAt cosh (sinh u) u := by
  rw [show cosh = fun t : ℝ ↦ (exp t + exp (-t)) / 2 from funext cosh_eq, sinh_eq]
  exact (((hasDerivAt_exp u).add (hasDerivAt_id u).neg.exp).div_const 2).congr_deriv
    (by simp [sub_eq_add_neg])
private lemma hasDerivAt_tanh_real (u : ℝ) : HasDerivAt tanh (1 / (cosh u) ^ 2) u := by
  rw [show tanh = fun t : ℝ ↦ sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
  exact ((hasDerivAt_sinh_real u).div (hasDerivAt_cosh_real u) (cosh_pos u).ne').congr_deriv
    (by rw [← sq, ← sq, cosh_sq_sub_sinh_sq])
private lemma one_le_cosh_sq (u : ℝ) : 1 ≤ (cosh u) ^ 2 := by
  rw [cosh_sq]; linarith [sq_nonneg (sinh u)]
/-- Exact derivative formula for Simulation Model 3:
`deriv (simModel3GF z) x = (1 + z.1) / (2 * (cosh ((1 + z.1) * x - z.2)) ^ 2)`. -/
theorem hasDerivAt_simModel3GF (z : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (simModel3GF z) ((1 + z.1) / (2 * (cosh ((1 + z.1) * x - z.2)) ^ 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 + z.1) * t - z.2) (1 + z.1) x := by
    simpa using ((hasDerivAt_id x).const_mul (1 + z.1)).sub_const z.2
  have htanh : HasDerivAt (tanh ∘ fun t : ℝ ↦ (1 + z.1) * t - z.2)
      ((1 / (cosh ((1 + z.1) * x - z.2)) ^ 2) * (1 + z.1)) x :=
    HasDerivAt.comp x (hasDerivAt_tanh_real ((1 + z.1) * x - z.2)) hlin
  exact (htanh.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
/-- Pointwise `deriv` evaluation for `simModel3GF z`. -/
theorem deriv_simModel3GF (z : ℝ × ℝ) (x : ℝ) :
    deriv (simModel3GF z) x = (1 + z.1) / (2 * (cosh ((1 + z.1) * x - z.2)) ^ 2) :=
  (hasDerivAt_simModel3GF z x).deriv
/-- For every `z = (z₁, z₂)` with `z₁ ∈ (-1, 1)` and all `x : ℝ`, the derivative of `simModel3GF z`
satisfies `0 < deriv (simModel3GF z) x ≤ (1 + z.1) / 2 < 1`. -/
theorem deriv_simModel3GF_bounds {z : ℝ × ℝ} (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) (x : ℝ) :
    0 < deriv (simModel3GF z) x ∧ deriv (simModel3GF z) x ≤ (1 + z.1) / 2 ∧
      (1 + z.1) / 2 < 1 := by
  rcases hz1 with ⟨hz1_lo, hz1_hi⟩; have h1z : 0 < 1 + z.1 := by linarith
  have hden : 2 ≤ 2 * (cosh ((1 + z.1) * x - z.2)) ^ 2 := by
    linarith [one_le_cosh_sq ((1 + z.1) * x - z.2)]
  rw [deriv_simModel3GF]
  exact ⟨div_pos h1z (by positivity),
    div_le_div_of_nonneg_left h1z.le zero_lt_two hden, by linarith⟩
private lemma continuousOn_log_abs_deriv_simModel3GF {z : ℝ × ℝ}
    (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousOn (fun x : ℝ ↦ log |deriv (simModel3GF z) x|) (Set.Icc 0 1) := by
  have hcont_deriv : Continuous (fun x : ℝ ↦ deriv (simModel3GF z) x) := by
    simp_rw [deriv_simModel3GF]
    have hcosh_cont : Continuous (fun x : ℝ ↦ cosh ((1 + z.1) * x - z.2)) := by
      simp_rw [cosh_eq]; fun_prop
    exact continuous_const.div (continuous_const.mul (hcosh_cont.pow 2)) fun _ ↦ by positivity
  exact ContinuousOn.log hcont_deriv.abs.continuousOn fun x _ ↦
    abs_ne_zero.mpr (deriv_simModel3GF_bounds hz1 x).1.ne'
/-- Upper bound `meanLogAbsGrad (Set.Icc 0 1) (simModel3GF z) ≤ log ((1 + z.1) / 2) < 0` for
`z.1 ∈ (-1, 1)`. -/
theorem meanLogAbsGrad_simModel3GF_le {z : ℝ × ℝ} (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    meanLogAbsGrad (Set.Icc 0 1) (simModel3GF z) ≤ log ((1 + z.1) / 2) ∧
      log ((1 + z.1) / 2) < 0 := by
  have hle_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      log |deriv (simModel3GF z) x| ≤ log ((1 + z.1) / 2) := fun x _ ↦ by
    obtain ⟨hpos, hle, _⟩ := deriv_simModel3GF_bounds hz1 x
    rw [abs_of_pos hpos]; exact log_le_log hpos hle
  rw [meanLogAbsGrad_def, Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul]
  have hint_le := setIntegral_mono_on (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc
    (integrableOn_const (μ := volume) (C := log ((1 + z.1) / 2)) (by simp))
    measurableSet_Icc hle_pt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero,
    one_mul] at hint_le
  exact ⟨hint_le, log_neg (by linarith [hz1.1]) (by linarith [hz1.2])⟩
/-- **Simulation Model 3 exhibits contracting dynamics** (`IsContractingGF`) on `[0, 1]` for every
`z = (z₁, z₂)` with `z₁ ∈ (-1, 1)` (in particular for all `z ∈ simModel3ZSupp`). -/
theorem isContractingGF_simModel3GF {z : ℝ × ℝ} (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    IsContractingGF (Set.Icc 0 1) (simModel3GF z) := by
  rw [isContractingGF_iff_meanLogAbsGrad_neg]
  have hdiff : Differentiable ℝ (simModel3GF z) := fun x ↦
    (hasDerivAt_simModel3GF z x).differentiableAt
  have hmono : MonotoneOn (simModel3GF z) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x _ ↦ (deriv_simModel3GF_bounds hz1 x).1.le
  obtain ⟨hmean_le, hlog_neg⟩ := meanLogAbsGrad_simModel3GF_le (z := z) hz1
  exact ⟨isCompact_Icc, vol_Icc01_pos, Or.inl hmono, hdiff.differentiableOn,
    fun x _ ↦ (deriv_simModel3GF_bounds hz1 x).1.ne',
    (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc,
    lt_of_le_of_lt hmean_le hlog_neg⟩
/-- Functional orthogonality of Simulation Model 3 under `X | Z = z ~ U(0, 1)`. -/
theorem isFunctionallyOrthogonal_simModel3GF (z : ℝ × ℝ) :
    IsFunctionallyOrthogonal simModel3GF (fun x _ ↦ uniformCondDensity 0 1 x)
      (fun _ ↦ Set.Icc 0 1) z :=
  isFunctionallyOrthogonal_of_uniform_Icc_zero_one simModel3GF z
/-- For every `z` with `z.1 ∈ (-1, 1)`, the pointwise conditional asymmetry of Simulation Model 3
under `X | Z = z ~ U(0, 1)` is bounded below by `-log ((1 + z.1) / 2) > 0`. -/
theorem pointwiseCondAsymmetry_simModel3GF_ge {z : ℝ × ℝ} (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    -log ((1 + z.1) / 2) ≤
        pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity simModel3GF simModel3GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
            (fun w ↦ simModel3GF w '' Set.Icc 0 1)) (fun w ↦ simModel3GF w '' Set.Icc 0 1) z ∧
      0 < -log ((1 + z.1) / 2) := by
  have hz1_ne : z.1 ≠ -1 := ne_of_gt hz1.1
  have hdiff : Differentiable ℝ (simModel3GF z) := fun x ↦
    (hasDerivAt_simModel3GF z x).differentiableAt
  have hinj : InjOn (simModel3GF z) (Set.Icc 0 1) := fun x₁ _ x₂ _ h ↦
    simModel3GFInv_simModel3GF hz1_ne x₁ ▸ simModel3GFInv_simModel3GF hz1_ne x₂ ▸
      congrArg (simModel3GFInv z) h
  have hgrad_int : IntegrableOn
      (fun x ↦ log |deriv (simModel3GF z) x| * uniformCondDensity 0 1 x) (Set.Icc 0 1) volume :=
    (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc.congr_fun
      (fun x hx ↦ by rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one, mul_one])
      measurableSet_Icc
  have heq := pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    (Y_supp := fun w ↦ simModel3GF w '' Set.Icc 0 1)
    (isCondDensityOn_uniform_Icc_zero_one z) (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt)
    hinj (fun x _ ↦ (deriv_simModel3GF_bounds hz1 x).1.ne')
    (fun x _ ↦ simModel3GFInv_simModel3GF hz1_ne x) rfl integrableOn_neg_log_unif01 hgrad_int
    (isFunctionallyOrthogonal_simModel3GF z) vol_Icc01_pos
    (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc
  obtain ⟨hmean_le, hlog_neg⟩ := meanLogAbsGrad_simModel3GF_le (z := z) hz1
  rw [heq]; exact ⟨neg_le_neg hmean_le, neg_pos.mpr hlog_neg⟩
/-- **Population Causal Identification for Simulation Model 3**: `ContractingAltHyp` holds on any
compact sub-rectangle `Set.Icc a b ×ˢ Set.Icc (-1) 1` with `-1 < a ≤ b < 1`. -/
theorem contractingAltHyp_simModel3GF {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    ContractingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel3GF simModel3GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel3GF w '' Set.Icc 0 1)) (fun w ↦ simModel3GF w '' Set.Icc 0 1)
      (Set.Icc a b ×ˢ Set.Icc (-1) 1) := by
  refine contractingAltHyp_of_uniform_margin
    ⟨(a, 0), ⟨le_rfl, hab⟩, by norm_num, by norm_num⟩
    (neg_pos.mpr (log_neg (x := (1 + b) / 2) (by linarith) (by linarith))) fun z hz ↦ ?_
  have hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le ha hz.1.1, lt_of_le_of_lt hz.1.2 hb⟩
  exact le_trans (neg_le_neg (log_le_log (by linarith [hz1.1]) (by linarith [hz.1.2])))
    (pointwiseCondAsymmetry_simModel3GF_ge hz1).1
private lemma one_le_cosh_real (u : ℝ) : 1 ≤ cosh u := by
  nlinarith [one_le_cosh_sq u, cosh_pos u]
private lemma cosh_le_cosh_of_abs {a u : ℝ} (ha : 0 ≤ a) (hau : a ≤ |u|) :
    cosh a ≤ cosh u := by
  have h1 : exp |u| * exp (-(|u| + a)) = exp (-a) := by rw [← exp_add]; congr 1; ring
  have h2 : exp a * exp (-(|u| + a)) = exp (-|u|) := by rw [← exp_add]; congr 1; ring
  have hdiff : cosh |u| - cosh a = (exp |u| - exp a) * (1 - exp (-(|u| + a))) / 2 := by
    rw [cosh_eq, cosh_eq]
    linarith [show (exp |u| - exp a) * (1 - exp (-(|u| + a))) =
      exp |u| - exp |u| * exp (-(|u| + a)) - exp a + exp a * exp (-(|u| + a)) by ring]
  have hle : cosh a ≤ cosh |u| := by
    have hfac1 : 0 ≤ exp |u| - exp a := sub_nonneg.mpr (exp_le_exp.mpr hau)
    have hfac2 : 0 ≤ 1 - exp (-(|u| + a)) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [abs_nonneg u]))
    linarith [div_nonneg (mul_nonneg hfac1 hfac2) (by norm_num : (0 : ℝ) ≤ 2)]
  rcases le_or_gt 0 u with hu | hu
  · rwa [abs_of_nonneg hu] at hle
  · rwa [abs_of_neg hu, cosh_neg] at hle
private lemma pointwiseCondAsymmetry_simModel3GF_eq {z : ℝ × ℝ}
    (hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1) :
    pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel3GF simModel3GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel3GF w '' Set.Icc 0 1)) (fun w ↦ simModel3GF w '' Set.Icc 0 1) z =
      -log ((1 + z.1) / 2) +
        2 * ∫ x in Set.Icc (0 : ℝ) 1, log (cosh ((1 + z.1) * x - z.2)) := by
  have hz1_ne : z.1 ≠ -1 := ne_of_gt hz1.1
  have hdiff : Differentiable ℝ (simModel3GF z) := fun x ↦
    (hasDerivAt_simModel3GF z x).differentiableAt
  have hinj : InjOn (simModel3GF z) (Set.Icc 0 1) := fun x₁ _ x₂ _ h ↦
    simModel3GFInv_simModel3GF hz1_ne x₁ ▸ simModel3GFInv_simModel3GF hz1_ne x₂ ▸
      congrArg (simModel3GFInv z) h
  have hgrad_int : IntegrableOn
      (fun x ↦ log |deriv (simModel3GF z) x| * uniformCondDensity 0 1 x) (Set.Icc 0 1) volume :=
    (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc.congr_fun
      (fun x hx ↦ by rw [uniformCondDensity_of_mem zero_lt_one hx, sub_zero, inv_one, mul_one])
      measurableSet_Icc
  have heq := pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
    (Y_supp := fun w ↦ simModel3GF w '' Set.Icc 0 1)
    (isCondDensityOn_uniform_Icc_zero_one z) (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt)
    hinj (fun x _ ↦ (deriv_simModel3GF_bounds hz1 x).1.ne')
    (fun x _ ↦ simModel3GFInv_simModel3GF hz1_ne x) rfl integrableOn_neg_log_unif01 hgrad_int
    (isFunctionallyOrthogonal_simModel3GF z) vol_Icc01_pos
    (continuousOn_log_abs_deriv_simModel3GF hz1).integrableOn_Icc
  have hlog_eq : ∀ x : ℝ, log |deriv (simModel3GF z) x| =
      log ((1 + z.1) / 2) - 2 * log (cosh ((1 + z.1) * x - z.2)) := fun x ↦ by
    have h1z : 0 < (1 + z.1) / 2 := by linarith [hz1.1]
    have hpos := (deriv_simModel3GF_bounds hz1 x).1
    rw [abs_of_pos hpos, deriv_simModel3GF,
      show (1 + z.1) / (2 * (cosh ((1 + z.1) * x - z.2)) ^ 2) =
        ((1 + z.1) / 2) / (cosh ((1 + z.1) * x - z.2)) ^ 2 by ring,
      log_div h1z.ne' (by positivity), log_pow]
    norm_num
  have hcont_log_cosh : Continuous (fun x : ℝ ↦ log (cosh ((1 + z.1) * x - z.2))) := by
    have hcosh_cont : Continuous (fun x : ℝ ↦ cosh ((1 + z.1) * x - z.2)) := by
      simp_rw [cosh_eq]; fun_prop
    exact hcosh_cont.log fun x ↦ (cosh_pos _).ne'
  rw [heq, meanLogAbsGrad_def, Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul]
  simp_rw [hlog_eq]
  rw [integral_sub (integrableOn_const (by simp)) (hcont_log_cosh.integrableOn_Icc.const_mul 2),
    integral_const_mul, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
  ring
/-- **Full-Support Population Causal Identification for Simulation Model 3**: `ContractingAltHyp`
holds across the full covariate support `simModel3ZSupp = (-1, 1) × [-1, 1]`. -/
theorem contractingAltHyp_simModel3GF_full :
    ContractingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel3GF simModel3GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel3GF w '' Set.Icc 0 1)) (fun w ↦ simModel3GF w '' Set.Icc 0 1)
      simModel3ZSupp := by
  have hcosh_gt1 : (1 : ℝ) < cosh (1 / 8) := by
    have hsinh : (0 : ℝ) < sinh (1 / 8) := by
      rw [sinh_eq]; linarith [exp_lt_exp.mpr (by norm_num : -(1 / 8 : ℝ) < 1 / 8)]
    nlinarith [cosh_sq (1 / 8 : ℝ), cosh_pos (1 / 8 : ℝ), sq_pos_of_pos hsinh]
  have hδ_pos : 0 < min (log 2) ((1 / 8 : ℝ) * log (cosh (1 / 8))) :=
    lt_min (log_pos one_lt_two) (mul_pos (by norm_num) (log_pos hcosh_gt1))
  refine contractingAltHyp_of_uniform_margin simModel3ZSupp_nonempty hδ_pos fun z hz ↦ ?_
  have hz1 : z.1 ∈ Set.Ioo (-1 : ℝ) 1 := hz.1
  by_cases hz1_le : z.1 ≤ 0
  · have hlog2 : log 2 ≤ -log ((1 + z.1) / 2) := by
      have h1 : log ((1 + z.1) / 2) ≤ log (2 : ℝ)⁻¹ :=
        log_le_log (by linarith [hz1.1]) (by linarith)
      rw [log_inv] at h1; linarith
    exact le_trans (min_le_left _ _) (le_trans hlog2 (pointwiseCondAsymmetry_simModel3GF_ge hz1).1)
  · push Not at hz1_le
    have hsub_exists : ∃ c d : ℝ, 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧ d - c = 1 / 16 ∧
        ∀ x ∈ Set.Icc c d, (1 / 8 : ℝ) ≤ |(1 + z.1) * x - z.2| := by
      by_cases hlo : z.2 ≤ -(1 / 4 : ℝ)
      · refine ⟨0, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩
        have hpos : (1 / 8 : ℝ) ≤ (1 + z.1) * x - z.2 := by nlinarith [hx.1, hz1_le, hlo]
        exact le_trans hpos (le_abs_self _)
      · by_cases hhi : (1 / 4 : ℝ) ≤ z.2
        · refine ⟨0, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩
          have hneg : (1 + z.1) * x - z.2 ≤ -(1 / 8 : ℝ) := by
            nlinarith [hx.1, hx.2, hz1.2, hhi]
          exact le_trans (by linarith) (neg_le_abs _)
        · refine ⟨3 / 4, 13 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
            fun x hx ↦ ?_⟩
          have hpos : (1 / 8 : ℝ) ≤ (1 + z.1) * x - z.2 := by nlinarith [hx.1, hz1_le, hhi]
          exact le_trans hpos (le_abs_self _)
    obtain ⟨c, d, hc0, hcd, hd1, hlen, habs⟩ := hsub_exists
    have hcont_log_cosh : Continuous (fun x : ℝ ↦ log (cosh ((1 + z.1) * x - z.2))) := by
      have hcosh_cont : Continuous (fun x : ℝ ↦ cosh ((1 + z.1) * x - z.2)) := by
        simp_rw [cosh_eq]; fun_prop
      exact hcosh_cont.log fun x ↦ (cosh_pos _).ne'
    have hstep1 : ∫ x in Set.Icc c d, log (cosh ((1 + z.1) * x - z.2)) ≤
        ∫ x in Set.Icc (0 : ℝ) 1, log (cosh ((1 + z.1) * x - z.2)) :=
      setIntegral_mono_set hcont_log_cosh.integrableOn_Icc
        (Filter.Eventually.of_forall fun x ↦ log_nonneg (one_le_cosh_real _))
        (Filter.Eventually.of_forall fun _ hx ↦ Set.Icc_subset_Icc hc0 hd1 hx)
    have hstep2 : (1 / 16 : ℝ) * log (cosh (1 / 8)) ≤
        ∫ x in Set.Icc c d, log (cosh ((1 + z.1) * x - z.2)) := by
      have hmono := setIntegral_mono_on
        (integrableOn_const (μ := volume) (C := log (cosh (1 / 8))) (by simp))
        hcont_log_cosh.integrableOn_Icc measurableSet_Icc fun x hx ↦
          log_le_log (cosh_pos _) (cosh_le_cosh_of_abs (by norm_num) (habs x hx))
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hcd, hlen] at hmono
      exact hmono
    have hlog_neg : 0 < -log ((1 + z.1) / 2) :=
      neg_pos.mpr (log_neg (by linarith [hz1.1]) (by linarith [hz1.2]))
    refine le_trans (min_le_right _ _) ?_
    rw [pointwiseCondAsymmetry_simModel3GF_eq hz1]
    linarith

/-! ### Simulation Model 4: Sharp Characterization and Repaired Identification -/

/-- **Simulation Model 4 generating function**: `g_z(x) = 2 * z₁² * x + cos z₂` on `[0, 1]`. -/
def simModel4GF (z : ℝ × ℝ) (x : ℝ) : ℝ := 2 * z.1 ^ 2 * x + cos z.2
theorem simModel4GF_def (z : ℝ × ℝ) (x : ℝ) :
    simModel4GF z x = 2 * z.1 ^ 2 * x + cos z.2 := by rfl
@[simp, grind =] theorem simModel4GF_apply (z : ℝ × ℝ) (x : ℝ) :
    simModel4GF z x = 2 * z.1 ^ 2 * x + cos z.2 := by rfl
/-- The covariate support `[-1, 1] × [-1, 1]` stated in the paper for Simulation Model 4
(`Z₁, Z₂ ~ U(-1, 1)`). -/
def simModel4ZSuppPaper : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1
theorem simModel4ZSuppPaper_def :
    simModel4ZSuppPaper = Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by rfl
/-- Explicit inverse `y ↦ (y - cos z.2) / (2 * z.1 ^ 2)` of `simModel4GF z` for `z.1 ≠ 0`. -/
def simModel4GFInv (z : ℝ × ℝ) (y : ℝ) : ℝ := (y - cos z.2) / (2 * z.1 ^ 2)
theorem simModel4GFInv_def (z : ℝ × ℝ) (y : ℝ) :
    simModel4GFInv z y = (y - cos z.2) / (2 * z.1 ^ 2) := by rfl
@[simp, grind =] theorem simModel4GFInv_apply (z : ℝ × ℝ) (y : ℝ) :
    simModel4GFInv z y = (y - cos z.2) / (2 * z.1 ^ 2) := by rfl
/-- Left-inverse property of `simModel4GFInv z` for `simModel4GF z` whenever `z.1 ≠ 0`. -/
theorem simModel4GFInv_simModel4GF {z : ℝ × ℝ} (hz1 : z.1 ≠ 0) (x : ℝ) :
    simModel4GFInv z (simModel4GF z x) = x := by
  have hden : 2 * z.1 ^ 2 ≠ 0 := by positivity
  rw [simModel4GFInv_def, simModel4GF_def, add_sub_cancel_right, mul_div_cancel_left₀ x hden]
private lemma deriv_simModel4GF (z : ℝ × ℝ) (x : ℝ) :
    deriv (simModel4GF z) x = 2 * z.1 ^ 2 :=
  (((hasDerivAt_id x).const_mul (2 * z.1 ^ 2)).add_const (cos z.2) |>.congr_deriv (by ring)).deriv
/-- Closed-form `meanLogAbsGrad` of Simulation Model 4 on `[0, 1]` when `0 < 2 * z.1 ^ 2`. -/
theorem meanLogAbsGrad_simModel4GF {z : ℝ × ℝ} (hz1 : 0 < 2 * z.1 ^ 2) :
    meanLogAbsGrad (Set.Icc 0 1) (simModel4GF z) = log (2 * z.1 ^ 2) := by
  change meanLogAbsGrad (Set.Icc 0 1) (fun x ↦ (2 * z.1 ^ 2) * x + cos z.2) = _
  rw [meanLogAbsGrad_affine vol_Icc01_pos, abs_of_pos hz1]
/-- **Simulation Model 4 exhibits expanding dynamics** (`IsExpandingGF`) on `[0, 1]` whenever
`1 < 2 * z.1 ^ 2` (i.e. `|z.1| > 1 / √2` in `[-1, 1]`). -/
theorem isExpandingGF_simModel4GF {z : ℝ × ℝ} (hz1 : 1 < 2 * z.1 ^ 2) :
    IsExpandingGF (Set.Icc 0 1) (simModel4GF z) := by
  change IsExpandingGF (Set.Icc 0 1) (fun x ↦ (2 * z.1 ^ 2) * x + cos z.2)
  refine isExpandingGF_affine_Icc zero_lt_one ?_
  rw [abs_of_pos (lt_trans zero_lt_one hz1)]; exact hz1
/-- **Contracting region of Simulation Model 4**: whenever `0 < 2 * z.1 ^ 2 < 1` (i.e.
`0 < |z.1| < 1 / √2`), `simModel4GF z` exhibits contracting dynamics (`IsContractingGF`) and is
strictly not expanding (`¬ IsExpandingGF`). -/
theorem isContractingGF_simModel4GF_of_lt {z : ℝ × ℝ} (hz0 : 0 < 2 * z.1 ^ 2)
    (hz1 : 2 * z.1 ^ 2 < 1) :
    IsContractingGF (Set.Icc 0 1) (simModel4GF z) ∧ ¬ IsExpandingGF (Set.Icc 0 1) (simModel4GF z) :=
  let hcont : IsContractingGF (Set.Icc 0 1) (simModel4GF z) := by
    change IsContractingGF (Set.Icc 0 1) (fun x ↦ (2 * z.1 ^ 2) * x + cos z.2)
    exact isContractingGF_affine_Icc zero_lt_one hz0.ne' (by rw [abs_of_pos hz0]; exact hz1)
  ⟨hcont, not_isExpandingGF_of_isContractingGF hcont⟩
/-- **Failure of expanding dynamics for `2 * z.1 ^ 2 ≤ 1`**: covers the degenerate case `z.1 = 0`,
the contracting regime `0 < |z.1| < 1 / √2`, and the isometric boundary `|z.1| = 1 / √2`. -/
theorem not_isExpandingGF_simModel4GF_of_le {z : ℝ × ℝ} (hz1 : 2 * z.1 ^ 2 ≤ 1) :
    ¬ IsExpandingGF (Set.Icc 0 1) (simModel4GF z) := fun hexp ↦ by
  by_cases h0 : z.1 = 0
  · have hd := hexp.deriv_ne_zero (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [deriv_simModel4GF, h0] at hd; norm_num at hd
  · have hpos : 0 < 2 * z.1 ^ 2 := by positivity
    have hmean := hexp.meanLogAbsGrad_pos
    rw [meanLogAbsGrad_simModel4GF hpos] at hmean
    exact not_lt_of_ge (log_nonpos hpos.le hz1) hmean
/-- **Sharp characterization of expanding dynamics for Simulation Model 4**: `simModel4GF z` is
expanding on `[0, 1]` if and only if `1 < 2 * z.1 ^ 2`. -/
theorem isExpandingGF_simModel4GF_iff (z : ℝ × ℝ) :
    IsExpandingGF (Set.Icc 0 1) (simModel4GF z) ↔ 1 < 2 * z.1 ^ 2 :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ not_isExpandingGF_simModel4GF_of_le hle h,
    isExpandingGF_simModel4GF⟩
/-- **Universal Functional Orthogonality of Simulation Model 4**: because `simModel4GF z` is affine
in `x`, `IsFunctionallyOrthogonal` holds for **every** conditional probability density `f_X` on
`[0, 1]`. -/
theorem isFunctionallyOrthogonal_simModel4GF {f_X : ℝ → ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hf : IsCondDensityOn f_X (fun _ ↦ Set.Icc 0 1) z) :
    IsFunctionallyOrthogonal simModel4GF f_X (fun _ ↦ Set.Icc 0 1) z :=
  isFunctionallyOrthogonal_of_affine (fun w : ℝ × ℝ ↦ 2 * w.1 ^ 2)
    (fun w : ℝ × ℝ ↦ cos w.2) hf vol_Icc01_pos
/-- Exact pointwise conditional asymmetry of Simulation Model 4 under `X | Z = z ~ U(0, 1)` for
`z.1 ≠ 0`: `pointwiseCondAsymmetry ... z = -log (2 * z.1 ^ 2)`. -/
theorem pointwiseCondAsymmetry_simModel4GF_eq {z : ℝ × ℝ} (hz1 : z.1 ≠ 0) :
    pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel4GF w '' Set.Icc 0 1)) (fun w ↦ simModel4GF w '' Set.Icc 0 1) z =
      -log (2 * z.1 ^ 2) := by
  have hpos : 0 < 2 * z.1 ^ 2 := by positivity
  have hdiff : Differentiable ℝ (simModel4GF z) :=
    (differentiable_id.const_mul (2 * z.1 ^ 2)).add_const (cos z.2)
  have hinj : InjOn (simModel4GF z) (Set.Icc 0 1) := fun x₁ _ x₂ _ h ↦
    simModel4GFInv_simModel4GF hz1 x₁ ▸ simModel4GFInv_simModel4GF hz1 x₂ ▸
      congrArg (simModel4GFInv z) h
  have hgrad_int : IntegrableOn
      (fun x ↦ log |deriv (simModel4GF z) x| * uniformCondDensity 0 1 x)
      (Set.Icc 0 1) volume := by
    refine (integrableOn_const (C := log (2 * z.1 ^ 2)) (by simp)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Icc
    rw [deriv_simModel4GF, abs_of_pos hpos, uniformCondDensity_of_mem zero_lt_one hx,
      sub_zero, inv_one, mul_one]
  have hgrad_base : IntegrableOn (fun x ↦ log |deriv (simModel4GF z) x|) (Set.Icc 0 1) volume :=
    (integrableOn_const (C := log (2 * z.1 ^ 2)) (by simp)).congr_fun
      (fun x _ ↦ by rw [deriv_simModel4GF, abs_of_pos hpos]) measurableSet_Icc
  rw [pointwiseCondAsymmetry_pushforward_eq_neg_meanLogAbsGrad
      (isCondDensityOn_uniform_Icc_zero_one z) (fun x _ ↦ (hdiff x).hasDerivAt.hasDerivWithinAt)
      hinj (fun x _ ↦ by rw [deriv_simModel4GF]; exact hpos.ne')
      (fun x _ ↦ simModel4GFInv_simModel4GF hz1 x) rfl integrableOn_neg_log_unif01 hgrad_int
      (isFunctionallyOrthogonal_simModel4GF (isCondDensityOn_uniform_Icc_zero_one z))
      vol_Icc01_pos hgrad_base,
    meanLogAbsGrad_simModel4GF hpos]
/-- **Counterexample to the stated Simulation Model 4 expanding claim on `[-1, 1]²`**: the interior
point `(1 / 2, 0) ∈ simModel4ZSuppPaper` produces a contracting generating function with strictly
positive pointwise conditional asymmetry `log 2 > 0` (opposite sign to an expanding GF). -/
theorem simModel4_not_expanding_on_stated_support :
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ simModel4ZSuppPaper ∧
      IsContractingGF (Set.Icc 0 1) (simModel4GF (1 / 2, 0)) ∧
      ¬ IsExpandingGF (Set.Icc 0 1) (simModel4GF (1 / 2, 0)) ∧
      pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
        (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
          (fun w ↦ simModel4GF w '' Set.Icc 0 1))
        (fun w ↦ simModel4GF w '' Set.Icc 0 1) (1 / 2, 0) = log 2 ∧
      0 < pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
        (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
          (fun w ↦ simModel4GF w '' Set.Icc 0 1))
        (fun w ↦ simModel4GF w '' Set.Icc 0 1) (1 / 2, 0) := by
  have hmem : ((1 / 2 : ℝ), (0 : ℝ)) ∈ simModel4ZSuppPaper := by
    rw [simModel4ZSuppPaper_def]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hcont := isContractingGF_simModel4GF_of_lt (z := (1 / 2, 0)) (by norm_num) (by norm_num)
  have hasym : pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel4GF w '' Set.Icc 0 1))
      (fun w ↦ simModel4GF w '' Set.Icc 0 1) (1 / 2, 0) = log 2 := by
    rw [pointwiseCondAsymmetry_simModel4GF_eq (by norm_num),
      show (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = (2 : ℝ)⁻¹ by norm_num, log_inv, neg_neg]
  exact ⟨hmem, hcont.1, hcont.2, hasym, hasym.symm ▸ log_pos one_lt_two⟩
/-- **Positive-measure contracting region inside `[-1, 1]` for Simulation Model 4**: every
`z₁ ∈ (0, 1 / √2)` (a subinterval of `[-1, 1]` of Lebesgue measure `1 / √2 > 1 / 2`) yields
contracting dynamics for all `z₂ ∈ [-1, 1]`. -/
theorem simModel4_contracting_region_pos_measure :
    Set.Ioo (0 : ℝ) (1 / √2) ⊆
        {z₁ ∈ Set.Icc (-1 : ℝ) 1 | ∀ z₂ ∈ Set.Icc (-1 : ℝ) 1,
          IsContractingGF (Set.Icc 0 1) (simModel4GF (z₁, z₂)) ∧
            ¬ IsExpandingGF (Set.Icc 0 1) (simModel4GF (z₁, z₂))} ∧
      volume.real (Set.Ioo (0 : ℝ) (1 / √2)) = 1 / √2 ∧
      (1 / 2 : ℝ) < volume.real (Set.Ioo (0 : ℝ) (1 / √2)) := by
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt1 : 1 < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt2 : √2 < 2 := by
    calc √2 < √(2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  have hvol : volume.real (Set.Ioo (0 : ℝ) (1 / √2)) = 1 / √2 := by
    rw [Real.volume_real_Ioo_of_le (by positivity), sub_zero]
  refine ⟨fun z₁ hz₁ ↦ ?_, hvol, ?_⟩
  · have hz1_lt1 : z₁ < 1 := lt_trans hz₁.2 ((div_lt_one hsqrt_pos).mpr hsqrt_gt1)
    refine ⟨⟨by linarith [hz₁.1], hz1_lt1.le⟩, fun z₂ _ ↦ ?_⟩
    have hsq : z₁ ^ 2 < (1 / √2) ^ 2 := by nlinarith [hz₁.1, hz₁.2]
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
    exact isContractingGF_simModel4GF_of_lt (z := (z₁, z₂))
      (mul_pos zero_lt_two (sq_pos_of_pos hz₁.1)) (by linarith)
  · rw [hvol]; exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt2
/-- Repaired expanding covariate support `[4 / 5, 1] × [-1, 1]` for Simulation Model 4, where
`2 * z.1 ^ 2 ≥ 32 / 25 > 1`. -/
def simModel4ExpandingZSupp : Set (ℝ × ℝ) := Set.Icc (4 / 5 : ℝ) 1 ×ˢ Set.Icc (-1) 1
theorem simModel4ExpandingZSupp_def :
    simModel4ExpandingZSupp = Set.Icc (4 / 5 : ℝ) 1 ×ˢ Set.Icc (-1) 1 := by rfl
theorem simModel4ExpandingZSupp_nonempty : simModel4ExpandingZSupp.Nonempty :=
  ⟨(1, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
/-- **Repaired Population Identification for Simulation Model 4 on Compact Expanding Supports**:
`ExpandingAltHyp` holds on every nonempty compact subset `Z_supp ⊆ {z | 1 < 2 * z.1 ^ 2}`. -/
theorem expandingAltHyp_simModel4GF_of_isCompact {Z_supp : Set (ℝ × ℝ)} (hcomp : IsCompact Z_supp)
    (hne : Z_supp.Nonempty) (hZ : ∀ z ∈ Z_supp, 1 < 2 * z.1 ^ 2) :
    ExpandingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel4GF w '' Set.Icc 0 1)) (fun w ↦ simModel4GF w '' Set.Icc 0 1)
      Z_supp := by
  have hz1_ne : ∀ z ∈ Z_supp, z.1 ≠ 0 := fun z hz h0 ↦ by
    have := hZ z hz; rw [h0] at this; norm_num at this
  have hcont_log : ContinuousOn (fun z : ℝ × ℝ ↦ -log (2 * z.1 ^ 2)) Z_supp :=
    ContinuousOn.neg (ContinuousOn.log
      (continuous_const.mul (continuous_fst.pow 2)).continuousOn
      fun z hz ↦ (lt_trans zero_lt_one (hZ z hz)).ne')
  have hcont : ContinuousOn
      (pointwiseCondAsymmetry (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
        (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
          (fun w ↦ simModel4GF w '' Set.Icc 0 1)) (fun w ↦ simModel4GF w '' Set.Icc 0 1))
      Z_supp :=
    hcont_log.congr fun z hz ↦ pointwiseCondAsymmetry_simModel4GF_eq (hz1_ne z hz)
  refine expandingAltHyp_of_isCompact hcomp hne hcont fun z hz ↦ ?_
  rw [pointwiseCondAsymmetry_simModel4GF_eq (hz1_ne z hz), neg_lt_zero]; exact log_pos (hZ z hz)
/-- **Repaired Population Causal Identification for Simulation Model 4**: `ExpandingAltHyp` holds
on `simModel4ExpandingZSupp = [4 / 5, 1] × [-1, 1]`. -/
theorem expandingAltHyp_simModel4GF :
    ExpandingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
      (pushforwardCondDensity simModel4GF simModel4GFInv (fun x _ ↦ uniformCondDensity 0 1 x)
        (fun w ↦ simModel4GF w '' Set.Icc 0 1)) (fun w ↦ simModel4GF w '' Set.Icc 0 1)
      simModel4ExpandingZSupp :=
  expandingAltHyp_simModel4GF_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    simModel4ExpandingZSupp_nonempty fun z hz ↦ by nlinarith [hz.1.1]

/-! ### Failure of IGCI under Expanding Generative Dynamics -/

/-- Pointwise IGCI criterion: assigns `X → Y | Z = z` only when `0 < H(X | z) - H(Y | z)`. -/
def igciPointwiseCriterion {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (z : Z) : Prop :=
  0 < pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z
theorem igciPointwiseCriterion_def {Z : Type*} (f_X : ℝ → Z → ℝ) (X_supp : Z → Set ℝ)
    (f_Y : ℝ → Z → ℝ) (Y_supp : Z → Set ℝ) (z : Z) :
    igciPointwiseCriterion f_X X_supp f_Y Y_supp z ↔
      0 < pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z := Iff.rfl
@[simp, grind =] theorem igciPointwiseCriterion_iff {Z : Type*} {f_X : ℝ → Z → ℝ}
    {X_supp : Z → Set ℝ} {f_Y : ℝ → Z → ℝ} {Y_supp : Z → Set ℝ} {z : Z} :
    igciPointwiseCriterion f_X X_supp f_Y Y_supp z ↔
      0 < pointwiseCondAsymmetry f_X X_supp f_Y Y_supp z := Iff.rfl
/-- **IGCI succeeds on contracting dynamics**: under `IsContractingGF` and
`IsFunctionallyOrthogonal`, `igciPointwiseCriterion` holds. -/
theorem igciPointwiseCriterion_holds_of_isContractingGF
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x)
    (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z) (hcont : IsContractingGF (X_supp z) (g z)) :
    igciPointwiseCriterion f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z :=
  pointwiseCondAsymmetry_pushforward_pos_of_isContractingGF
    hf_X hderiv hinj hinv hY hent_int hgrad_int horth hcont
/-- **Failure of IGCI on Expanding Dynamics**: for every expanding generating mechanism
(`IsExpandingGF`) satisfying `IsFunctionallyOrthogonal`, `igciPointwiseCriterion` fails while
`pointwiseCondAsymmetry ... z < 0` holds. -/
theorem igciCriterion_fails_on_expanding
    {Z : Type*} {g gInv : Z → ℝ → ℝ} {f_X : ℝ → Z → ℝ} {X_supp Y_supp : Z → Set ℝ} {z : Z}
    (hf_X : IsCondDensityOn f_X X_supp z)
    (hderiv : ∀ x ∈ X_supp z, HasDerivWithinAt (g z) (deriv (g z) x) (X_supp z) x)
    (hinj : InjOn (g z) (X_supp z)) (hinv : ∀ x ∈ X_supp z, gInv z (g z x) = x)
    (hY : Y_supp z = g z '' X_supp z)
    (hent_int : IntegrableOn (fun x ↦ -log (f_X x z) * f_X x z) (X_supp z) volume)
    (hgrad_int : IntegrableOn (fun x ↦ log |deriv (g z) x| * f_X x z) (X_supp z) volume)
    (horth : IsFunctionallyOrthogonal g f_X X_supp z) (hexp : IsExpandingGF (X_supp z) (g z)) :
    ¬ igciPointwiseCriterion f_X X_supp (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z ∧
      pointwiseCondAsymmetry f_X X_supp
        (pushforwardCondDensity g gInv f_X Y_supp) Y_supp z < 0 := by
  have hneg := pointwiseCondAsymmetry_pushforward_neg_of_isExpandingGF
    hf_X hderiv hinj hinv hY hent_int hgrad_int horth hexp
  exact ⟨not_lt_of_gt hneg, hneg⟩
/-- **Concrete Failure of IGCI vs. Success of CAC on Simulation Model 2**: at every
`z ∈ simModel2ZSupp`, `igciPointwiseCriterion` fails while `ExpandingAltHyp` succeeds. -/
theorem igciCriterion_fails_on_simModel2 :
    (∀ z ∈ simModel2ZSupp,
      ¬ igciPointwiseCriterion (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
          (pushforwardCondDensity simModel2GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
            (fun w ↦ simModel2GF w '' Set.Icc 0 1)) (fun w ↦ simModel2GF w '' Set.Icc 0 1) z) ∧
      ExpandingAltHyp (fun x _ ↦ uniformCondDensity 0 1 x) (fun _ ↦ Set.Icc 0 1)
        (pushforwardCondDensity simModel2GF expLinearGFInv (fun x _ ↦ uniformCondDensity 0 1 x)
          (fun w ↦ simModel2GF w '' Set.Icc 0 1)) (fun w ↦ simModel2GF w '' Set.Icc 0 1)
        simModel2ZSupp := by
  refine ⟨fun z hz ↦ ?_, expandingAltHyp_simModel2GF⟩
  rw [igciPointwiseCriterion_iff]; linarith [pointwiseCondAsymmetry_simModel2GF_le hz]

/-! ### Epigenetic Blood-Pressure Collider Analysis (`ELEMENT` Study) -/

/-- Gene-level CpG DNA methylation average `(card κ)⁻¹ * ∑ s : κ, β_val s` over CpG sites `κ`. -/
def geneMethylationAvg {κ : Type*} [Fintype κ] (β_val : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ s : κ, β_val s
theorem geneMethylationAvg_def {κ : Type*} [Fintype κ] (β_val : κ → ℝ) :
    geneMethylationAvg β_val = (Fintype.card κ : ℝ)⁻¹ * ∑ s : κ, β_val s := by rfl
@[simp, grind =] theorem geneMethylationAvg_apply {κ : Type*} [Fintype κ] (β_val : κ → ℝ) :
    geneMethylationAvg β_val = (Fintype.card κ : ℝ)⁻¹ * ∑ s : κ, β_val s := by rfl
/-- Averaging a constant methylation value `c` over a nonempty CpG site set `κ` yields `c`. -/
theorem geneMethylationAvg_const {κ : Type*} [Fintype κ] [Nonempty κ] (c : ℝ) :
    geneMethylationAvg (fun _ : κ ↦ c) = c := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [geneMethylationAvg_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hne]
/-- If all CpG methylation `β`-values lie in `[0, 1]`, so does `geneMethylationAvg β_val`. -/
theorem geneMethylationAvg_mem_Icc_zero_one {κ : Type*} [Fintype κ] [Nonempty κ] {β_val : κ → ℝ}
    (hβ : ∀ s : κ, β_val s ∈ Set.Icc (0 : ℝ) 1) :
    geneMethylationAvg β_val ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [geneMethylationAvg_def, Set.mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.sum_nonneg fun s _ ↦ (hβ s).1), ?_⟩
  rw [inv_mul_le_iff₀ hpos]
  calc ∑ s : κ, β_val s ≤ ∑ _s : κ, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ (hβ s).2
    _ = (Fintype.card κ : ℝ) * 1 := by simp

/-- Location-scale affine preprocessing `u ↦ a * u + b` applied jointly to methylation and BP. -/
def affinePreprocess (a b u : ℝ) : ℝ := a * u + b
theorem affinePreprocess_def (a b u : ℝ) : affinePreprocess a b u = a * u + b := by rfl
@[simp, grind =] theorem affinePreprocess_apply (a b u : ℝ) :
    affinePreprocess a b u = a * u + b := by rfl
/-- Equivariance of `geneMethylationAvg` under `affinePreprocess a b` (`[Nonempty κ]`). -/
theorem affinePreprocess_geneMethylationAvg {κ : Type*} [Fintype κ] [Nonempty κ]
    (a b : ℝ) (β_val : κ → ℝ) :
    affinePreprocess a b (geneMethylationAvg β_val) =
      geneMethylationAvg (fun s ↦ affinePreprocess a b (β_val s)) := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [affinePreprocess_def, geneMethylationAvg_def, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hne]
/-- **Conditional differential entropy shift under affine preprocessing**: for `a ≠ 0` and finite
`diffEntropy (P z)`, `H(a X + b | Z = z) = H(X | Z = z) + log |a|`. -/
theorem measureCondEntropy_map_affinePreprocess {Z : Type*} (P : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P z)] {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hbot : diffEntropy (P z) ≠ ⊥) (htop : diffEntropy (P z) ≠ ⊤) :
    measureCondEntropy (fun w ↦ (P w).map (affinePreprocess a b)) z =
      measureCondEntropy P z + log |a| := by
  have hcoe : diffEntropy (P z) = ((measureCondEntropy P z : ℝ) : EReal) :=
    (EReal.coe_toReal htop hbot).symm
  rw [measureCondEntropy_def (fun w ↦ (P w).map (affinePreprocess a b)) z,
    show affinePreprocess a b = fun x ↦ a * x + b from rfl,
    diffEntropy_map_affine ha b, hcoe, ← EReal.coe_add, EReal.toReal_coe]
/-- **Joint Affine Invariance of Pointwise Conditional Asymmetry**: applying the same affine map
`u ↦ a * u + b` (`a ≠ 0`) to both `X` and `Y` leaves `measurePointwiseAsymmetry` invariant. -/
theorem measurePointwiseAsymmetry_map_same_affine {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_X z)] [IsProbabilityMeasure (P_Y z)] {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (hbotX : diffEntropy (P_X z) ≠ ⊥) (htopX : diffEntropy (P_X z) ≠ ⊤)
    (hbotY : diffEntropy (P_Y z) ≠ ⊥) (htopY : diffEntropy (P_Y z) ≠ ⊤) :
    measurePointwiseAsymmetry (fun w ↦ (P_X w).map (affinePreprocess a b))
        (fun w ↦ (P_Y w).map (affinePreprocess a b)) z =
      measurePointwiseAsymmetry P_X P_Y z := by
  rw [measurePointwiseAsymmetry_def, measurePointwiseAsymmetry_def,
    measureCondEntropy_map_affinePreprocess P_X z ha b hbotX htopX,
    measureCondEntropy_map_affinePreprocess P_Y z ha b hbotY htopY, add_sub_add_right_eq_sub]
/-- **Joint Affine Invariance of `C_{X → Y | Z}`**: applying the same affine map (`a ≠ 0`) to both
`X` and `Y` leaves `measureCondAsymmetry` strictly invariant across `Z_supp`. -/
theorem measureCondAsymmetry_map_same_affine {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (Z_supp : Set Z) [∀ z, IsProbabilityMeasure (P_X z)] [∀ z, IsProbabilityMeasure (P_Y z)]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (hbotX : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (htopX : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤) (hbotY : ∀ z ∈ Z_supp, diffEntropy (P_Y z) ≠ ⊥)
    (htopY : ∀ z ∈ Z_supp, diffEntropy (P_Y z) ≠ ⊤) :
    measureCondAsymmetry (fun w ↦ (P_X w).map (affinePreprocess a b))
        (fun w ↦ (P_Y w).map (affinePreprocess a b)) Z_supp =
      measureCondAsymmetry P_X P_Y Z_supp := by
  rw [measureCondAsymmetry_def, measureCondAsymmetry_def]; congr 1
  exact image_congr fun z hz ↦ measurePointwiseAsymmetry_map_same_affine P_X P_Y z ha b
    (hbotX z hz) (htopX z hz) (hbotY z hz) (htopY z hz)
/-- **Joint Affine Invariance of `C*_{X → Y | Z}`**: applying the same affine map (`a ≠ 0`) to both
`X` and `Y` leaves `measureCondAsymmetryStar` strictly invariant across `Z_supp`. -/
theorem measureCondAsymmetryStar_map_same_affine {Z : Type*} (P_X P_Y : Z → Measure ℝ)
    (Z_supp : Set Z) [∀ z, IsProbabilityMeasure (P_X z)] [∀ z, IsProbabilityMeasure (P_Y z)]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (hbotX : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊥)
    (htopX : ∀ z ∈ Z_supp, diffEntropy (P_X z) ≠ ⊤) (hbotY : ∀ z ∈ Z_supp, diffEntropy (P_Y z) ≠ ⊥)
    (htopY : ∀ z ∈ Z_supp, diffEntropy (P_Y z) ≠ ⊤) :
    measureCondAsymmetryStar (fun w ↦ (P_X w).map (affinePreprocess a b))
        (fun w ↦ (P_Y w).map (affinePreprocess a b)) Z_supp =
      measureCondAsymmetryStar P_X P_Y Z_supp := by
  rw [measureCondAsymmetryStar_def, measureCondAsymmetryStar_def]; congr 1
  exact image_congr fun z hz ↦ measurePointwiseAsymmetry_map_same_affine P_X P_Y z ha b
    (hbotX z hz) (htopX z hz) (hbotY z hz) (htopY z hz)
/-- **Necessity of Equal Scale Factors in Affine Preprocessing**: distinct scale factors
`a₁, a₂ ≠ 0` shift `measurePointwiseAsymmetry` by `log |a₁| - log |a₂|`. -/
theorem measurePointwiseAsymmetry_map_different_affine {Z : Type*} (P_X P_Y : Z → Measure ℝ) (z : Z)
    [IsProbabilityMeasure (P_X z)] [IsProbabilityMeasure (P_Y z)] {a₁ a₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (b₁ b₂ : ℝ)
    (hbotX : diffEntropy (P_X z) ≠ ⊥) (htopX : diffEntropy (P_X z) ≠ ⊤)
    (hbotY : diffEntropy (P_Y z) ≠ ⊥) (htopY : diffEntropy (P_Y z) ≠ ⊤) :
    measurePointwiseAsymmetry (fun w ↦ (P_X w).map (affinePreprocess a₁ b₁))
        (fun w ↦ (P_Y w).map (affinePreprocess a₂ b₂)) z =
      measurePointwiseAsymmetry P_X P_Y z + (log |a₁| - log |a₂|) := by
  rw [measurePointwiseAsymmetry_def, measurePointwiseAsymmetry_def,
    measureCondEntropy_map_affinePreprocess P_X z ha₁ b₁ hbotX htopX,
    measureCondEntropy_map_affinePreprocess P_Y z ha₂ b₂ hbotY htopY]; ring

/-- Number of candidate genes (`8`) selected for Diastolic Blood Pressure (`DBP`). -/
def dbpCandidateGeneCount : ℕ := 8
theorem dbpCandidateGeneCount_def : dbpCandidateGeneCount = 8 := by rfl
/-- The `8` DBP candidate genes form `C(8, 2) = 28` unordered gene pairs `(G₁, G₂)`. -/
theorem dbpCandidatePairCount_eq : Nat.choose dbpCandidateGeneCount 2 = 28 := by
  rw [dbpCandidateGeneCount_def]; rfl
/-- Number of candidate genes (`9`) selected for Systolic Blood Pressure (`SBP`). -/
def sbpCandidateGeneCount : ℕ := 9
theorem sbpCandidateGeneCount_def : sbpCandidateGeneCount = 9 := by rfl
/-- The `9` SBP candidate genes form `C(9, 2) = 36` unordered gene pairs `(G₁, G₂)`. -/
theorem sbpCandidatePairCount_eq : Nat.choose sbpCandidateGeneCount 2 = 36 := by
  rw [sbpCandidateGeneCount_def]; rfl

end Papers.arxiv_2502_10317
