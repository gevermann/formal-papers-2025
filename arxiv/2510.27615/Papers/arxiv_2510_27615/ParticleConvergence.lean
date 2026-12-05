module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27615.ParticleSpatialCoercivity

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Exact $H^{-s}(\mathbb{T}^d)$ Itô/Dynkin Energy Derivative and Proposition 2 (`prop:u_K_mu`)

Completes the Section 3 continuous-time convergence proof for Lyu and Lei (`arXiv:2510.27615v3`)
in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuity & Exact Hilbert-Space Itô/Dynkin Energy Derivative
   (`continuousOn_expectedParticleSobErrEnergy`, `hasDerivAt_expectedParticleSobErrEnergy`)**:
   Differentiates the Bessel-weighted Fourier series of `expectedParticleSobErrEnergy` on `(0, T)`
   directly from `IsProjectedADRSolution` (Eq. (20)) and `IsBranchingDiffusionProcess` (Eq. (21)).
2. **Proposition 2 (`prop_u_K_mu`, `prop:u_K_mu`, `main.tex:558-575`) & $K$-Uniform Linear
   Specialization (`prop_u_K_mu_linear_uniform`)**: Proves
   `𝔼[‖u_K(t) - μ^N(t)‖_{H^{-s}}^2] ≤ C_T (𝔼[‖u_K(0) - μ^N(0)‖_{H^{-s}}^2] + 1 / N)` with zero
   detached parameters.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

section ParticleConvergenceProofs

/-- **Continuity of `expectedParticleSobErrEnergy` on `[0, T]`**: proved directly from
`IsProjectedADRSolution`, joint continuity of `u_K`, `|I(t, ω)| ≤ C_N N`, and
`IsBranchingDiffusionProcess` via uniform convergence of the Bessel-weighted Fourier series. -/
theorem continuousOn_expectedParticleSobErrEnergy {d K N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {C_N T : ℝ}
    (_hT : 0 < T) (hCN : 0 ≤ C_N)
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ)) :
    ContinuousOn (expectedParticleSobErrEnergy N hs huK P I X) (Set.Icc 0 T) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  obtain ⟨_, _, hm_cont, _, _⟩ := (isBranchingDiffusionProcess_def a D r K N T P I X).1 hbd
  obtain ⟨Cu, hCu_bd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod isCompact_univ
    |>.exists_bound_of_continuousOn huK_c
  let Bu : ℝ := max 0 Cu
  let B : ℝ := Bu * (2 * Real.pi) ^ d + C_N
  let g : (Fin d → ℤ) → ℝ → ℝ := fun k t ↦
    (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
      ((cubeTrigCoeff (uK t) k) ^ 2 -
        2 * cubeTrigCoeff (uK t) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P) +
        (∫ ω, (measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P))
  refine ContinuousOn.congr (f := fun t ↦ ∑' k : Fin d → ℤ, g k t) ?_
    (fun t ht ↦ expectedParticleSobErrEnergy_eq_tsum hN hs hCN huK hbd hcard ht)
  refine continuousOn_tsum (fun k ↦ ?_)
    ((summable_torusModeWeight_neg_rpow hs0).mul_left (2 * B ^ 2))
    (fun k t ht ↦ ?_)
  · have hc_cont : ContinuousOn (fun t ↦ cubeTrigCoeff (uK t) k) (Set.Icc 0 T) := by
      have heq : (fun t ↦ cubeTrigCoeff (uK t) k) =
          fun t ↦ torusMass (fun x ↦ uK t x * realTrigProd k x) := by
        ext t; rw [cubeTrigCoeff_def, torusMass_def]
      rw [heq]
      exact continuousOn_torusMass (huK_c.mul
        (((continuous_realTrigProd k).comp continuous_snd).continuousOn))
    obtain ⟨hm1_c, hm2_c⟩ := hm_cont (realTrigProd k) (torusContDiff_realTrigProd 2 k)
    exact continuousOn_const.mul
      (((hc_cont.pow 2).sub ((continuousOn_const.mul hc_cont).mul hm1_c)).add hm2_c)
  · have huK_cont : Continuous (uK t) :=
      (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous
    have hc : |cubeTrigCoeff (uK t) k| ≤ B := by
      have hc1 := abs_cubeTrigCoeff_le_of_bound huK_cont (le_max_left 0 Cu)
        (fun x ↦ (Real.norm_eq_abs _ ▸ hCu_bd (t, x) ⟨ht, Set.mem_univ x⟩).trans
          (le_max_right 0 Cu)) k
      dsimp only [B]; linarith
    have hm1 : |∫ ω, measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P| ≤ B := by
      calc |∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P|
          ≤ ∫ ω, ‖measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))‖ ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, C_N ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const C_N)
              (ae_of_all _ fun ω ↦ by
                dsimp only
                rw [Real.norm_eq_abs, measurePairing_def, ← cubeMeasureCoeff_def]
                exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht ω) (X t ω) k)
        _ = C_N := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ B := by dsimp only [B, Bu]; exact le_add_of_nonneg_left (by positivity)
    have hm2 : |∫ ω, (measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P| ≤ B ^ 2 := by
      have hCN_le_B : C_N ≤ B := by
        dsimp only [B, Bu]; exact le_add_of_nonneg_left (by positivity)
      calc |∫ ω, (measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P|
          ≤ ∫ ω, ‖(measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2‖ ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, B ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (B ^ 2))
              (ae_of_all _ fun ω ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs,
                  measurePairing_def, ← cubeMeasureCoeff_def]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht ω) (X t ω) k).trans
                    hCN_le_B) 2)
        _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have hquad_abs : |(cubeTrigCoeff (uK t) k) ^ 2 -
        2 * cubeTrigCoeff (uK t) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P) +
        (∫ ω, (measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)| ≤ 4 * B ^ 2 := by
      have h1 : (cubeTrigCoeff (uK t) k) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      have h2 : |2 * cubeTrigCoeff (uK t) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P)| ≤ 2 * B ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul hc hm1 (abs_nonneg _) (by dsimp [B, Bu]; positivity)).trans_eq (sq B).symm)
          zero_le_two
      have hsub := (abs_sub ((cubeTrigCoeff (uK t) k) ^ 2)
        (2 * cubeTrigCoeff (uK t) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P))).trans
        (add_le_add ((abs_of_nonneg (sq_nonneg _)).le.trans h1) h2)
      exact (abs_add_le _ _).trans (by linarith)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (by positivity) (torusModeWeight_rpow_pos (-s) k)),
      mul_comm (2 * B ^ 2)]
    calc (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * _
        ≤ (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * (4 * B ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_abs
            (mul_nonneg (by positivity) (torusModeWeight_rpow_pos (-s) k).le)
      _ = torusModeWeight k ^ (-s) * (2 * B ^ 2) := by ring

private def flipCoordEquivPC {d : ℕ} (j : Fin d) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun k := Function.update k j (-k j)
  invFun k := Function.update k j (-k j)
  left_inv k := by ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [*]
  right_inv k := by ext i; by_cases hi : i = j <;> [subst hi; skip] <;> simp [*]

private theorem integral_projectedADRRhs_mul_realTrigProd {d K : ℕ} {a : ℝ → Fin d → ℝ}
    {D : ℝ} {r : ℝ → ℝ} (hr_cont : Continuous r)
    {uK : Torus2Pi d → ℝ} (huK2 : TorusContDiff 2 uK)
    (huK_flux : ∀ j, TorusContDiff 1 fun x ↦ a (cubeProjFun K uK x) j * uK x)
    (k : Fin d → ℤ) :
    ∫ x : Torus2Pi d, projectedADRRhs a D r K uK x * realTrigProd k x ∂torusMeasure d =
      -(∑ j : Fin d, (k j : ℝ) *
          cubeTrigCoeff (fun x ↦ a (cubeProjFun K uK x) j * uK x)
            (Function.update k j (-k j))) -
        (D * ∑ j : Fin d, (k j : ℝ) ^ 2) * cubeTrigCoeff uK k +
        cubeTrigCoeff (fun x ↦ r (cubeProjFun K uK x) * uK x) k := by
  have huK_cont : Continuous uK := huK2.continuous
  have h1_int : Integrable (fun x : Torus2Pi d ↦
      torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x * realTrigProd k x)
      (torusMeasure d) :=
    ((continuous_torusDiv huK_flux).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2_int : Integrable (fun x : Torus2Pi d ↦
      (D * torusLaplacian uK x) * realTrigProd k x) (torusMeasure d) :=
    ((continuous_const.mul (continuous_torusLaplacian huK2)).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3_int : Integrable (fun x : Torus2Pi d ↦
      (r (cubeProjFun K uK x) * uK x) * realTrigProd k x) (torusMeasure d) :=
    (((hr_cont.comp (continuous_cubeProjFun K uK)).mul huK_cont).mul (continuous_realTrigProd k))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit : (fun x : Torus2Pi d ↦ projectedADRRhs a D r K uK x * realTrigProd k x) =
      fun x ↦ (torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x * realTrigProd k x +
          (D * torusLaplacian uK x) * realTrigProd k x) +
        (r (cubeProjFun K uK x) * uK x) * realTrigProd k x := by
    ext x; rw [projectedADRRhs_def]; ring
  have h12_int : Integrable (fun x : Torus2Pi d ↦
      torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x * realTrigProd k x +
        (D * torusLaplacian uK x) * realTrigProd k x) (torusMeasure d) :=
    (h1_int.add h2_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
  rw [hsplit, integral_add h12_int h3_int, integral_add h1_int h2_int]
  have hdiv_eq : (∫ x : Torus2Pi d,
      torusDiv (fun y j ↦ a (cubeProjFun K uK y) j * uK y) x * realTrigProd k x ∂torusMeasure d) =
      -(∑ j : Fin d, (k j : ℝ) *
        cubeTrigCoeff (fun x ↦ a (cubeProjFun K uK x) j * uK x)
          (Function.update k j (-k j))) := by
    rw [integral_torusDiv_mul _ (realTrigProd k) huK_flux (torusContDiff_realTrigProd 1 k)]
    congr 1
    have hj_int : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x : Torus2Pi d ↦
        (a (cubeProjFun K uK x) j * uK x) * torusGrad (realTrigProd k) x j) (torusMeasure d) := by
      intro j _
      simp_rw [torusGrad_def]
      exact ((huK_flux j).continuous.mul
        (continuous_torusPartialDeriv j (torusContDiff_realTrigProd 1 k)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_finsetSum Finset.univ hj_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt_j : (fun x : Torus2Pi d ↦
        (a (cubeProjFun K uK x) j * uK x) * torusGrad (realTrigProd k) x j) =
        fun x ↦ (k j : ℝ) * ((a (cubeProjFun K uK x) j * uK x) *
          realTrigProd (Function.update k j (-k j)) x) := by
      ext x; rw [torusGrad_def, torusPartialDeriv_realTrigProd]; ring
    rw [hpt_j, integral_const_mul, ← cubeTrigCoeff_def]
  have hlap_eq : (∫ x : Torus2Pi d,
      (D * torusLaplacian uK x) * realTrigProd k x ∂torusMeasure d) =
      -((D * ∑ j : Fin d, (k j : ℝ) ^ 2) * cubeTrigCoeff uK k) := by
    have hgreen1 := integral_torusLaplacian_mul uK (realTrigProd k) huK2
      (torusContDiff_realTrigProd 1 k)
    have hgreen2 := integral_torusLaplacian_mul (realTrigProd k) uK
      (torusContDiff_realTrigProd 2 k) (huK2.of_le (by norm_num))
    have hsymm : (∫ x : Torus2Pi d, torusLaplacian uK x * realTrigProd k x ∂torusMeasure d) =
        ∫ x : Torus2Pi d, torusLaplacian (realTrigProd k) x * uK x ∂torusMeasure d := by
      rw [hgreen1, hgreen2]; congr 1
      exact integral_congr_ae (ae_of_all _ fun x ↦
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    rw [show (fun x : Torus2Pi d ↦ (D * torusLaplacian uK x) * realTrigProd k x) =
        fun x ↦ D * (torusLaplacian uK x * realTrigProd k x) from funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul, hsymm]
    simp_rw [torusLaplacian_realTrigProd]
    rw [show (fun x : Torus2Pi d ↦ (-(∑ j : Fin d, (k j : ℝ) ^ 2) * realTrigProd k x) * uK x) =
        fun x ↦ -(∑ j : Fin d, (k j : ℝ) ^ 2) * (uK x * realTrigProd k x) from
        funext fun _ ↦ by ring,
      integral_const_mul, ← cubeTrigCoeff_def]
    ring
  rw [hdiv_eq, hlap_eq, ← cubeTrigCoeff_def]
  ring

private theorem hasSum_spatial_terms_pointwise {d K N : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ}
    (ha_cont : ∀ j, Continuous fun y ↦ a y j) (hr_cont : Continuous r)
    {uK : Torus2Pi d → ℝ} (huK2 : TorusContDiff 2 uK)
    (huK_flux : ∀ j, TorusContDiff 1 fun x ↦ a (cubeProjFun K uK x) j * uK x)
    {ι : Type*} (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) :
    let huK_cont := huK2.continuous
    let μ := empiricalMeasure N (fun i : I₀ ↦ X₀ i)
    let e := sobErrHi hs uK huK_cont μ
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (-s) *
        (cubeTrigCoeff uK k - measurePairing (realTrigProd k) μ) *
        ((∫ x : Torus2Pi d, projectedADRRhs a D r K uK x * realTrigProd k x ∂torusMeasure d) -
          branchingGeneratorPairing a D r K N I₀ X₀ (realTrigProd k)) +
      (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * branchingMartingaleQv D r K N I₀ X₀ (realTrigProd k))
      (prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont uK huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N I₀ +
        prop31TrueTermI5 s r K N I₀ X₀) := by
  intro huK_cont μ e e_s
  have hs0 : (d : ℝ) / 2 < s := by linarith
  let φ_K := besselPotential d s e_s
  -- 1. Advection HasSum (`prop31TermI1`)
  have hI1 : HasSum (fun k : Fin d → ℤ ↦
      ∑ j : Fin d, torusModeWeight k ^ (-s) * e.coeff k *
        ((k j : ℝ) * (concreteFluxDiff hs K ha_cont uK huK_cont μ j).coeff
          (Function.update k j (-k j))))
      (prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ)) := by
    rw [prop31TermI1_def]
    refine hasSum_sum fun j _ ↦ ?_
    have hp := hasSum_fracSobolevPairing
      (concreteFluxDiff hs K ha_cont uK huK_cont μ j) (fracPartialDeriv j φ_K)
    refine ((flipCoordEquivPC j).hasSum_iff.2 hp).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_def, flipCoordEquivPC, Equiv.coe_fn_mk, φ_K, e_s]
    rw [fracPartialDeriv_coeff, besselPotential_coeff, TorusFracSobolev.toLower_coeff]
    have hupd : Function.update (Function.update k j (-k j)) j (-(-k j)) = k := by
      ext i; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    simp only [Function.update_self, Int.cast_neg, hupd]
    ring
  -- 2. Diffusion HasSum (`prop31TermI2`)
  have hI2 : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (-s) * e.coeff k * (-(D * ∑ j : Fin d, (k j : ℝ) ^ 2) * e.coeff k))
      (prop31TermI2 D e) := by
    rw [prop31TermI2_def]
    refine ((hasSum_fracSobolevPairing e _).mul_left D).congr_fun fun k ↦ ?_
    rw [TorusFracSobolev.toLower_coeff, fracLaplacian_coeff, besselShift_coeff]
    ring
  -- 3. Reaction HasSum (`prop31TermI3`)
  have hI3 : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (-s) * e.coeff k *
        (concreteReactDiff hs K hr_cont uK huK_cont μ).coeff k)
      (prop31TermI3 e_s (concreteReactDiff hs K hr_cont uK huK_cont μ)) := by
    rw [prop31TermI3_def]
    refine (hasSum_fracSobolevPairing (concreteReactDiff hs K hr_cont uK huK_cont μ) φ_K).congr_fun
      fun k ↦ ?_
    dsimp only [φ_K, e_s]
    rw [besselPotential_coeff, TorusFracSobolev.toLower_coeff]
    ring
  -- 4. True Brownian QV HasSum (`prop31TrueTermI4`)
  have hI4 : HasSum (fun k : Fin d → ℤ ↦
      (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
        ((2 * D / (N : ℝ) ^ 2) * ∑ i ∈ I₀, ∑ j : Fin d, (torusGrad (realTrigProd k) (X₀ i) j) ^ 2))
      (prop31TrueTermI4 (d := d) s D N I₀) := by
    have hcard_sum : prop31TrueTermI4 (d := d) s D N I₀ =
        ∑ i ∈ I₀, (D / (N : ℝ) ^ 2) *
          ∑ j : Fin d, ‖partialDerivDiracFracSobolev hs j (X₀ i)‖ ^ 2 := by
      rw [prop31TrueTermI4_def]
      simp_rw [sum_norm_partialDerivDiracFracSobolev_sq hs]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hcard_sum]
    refine (hasSum_sum fun i _ ↦ (hasSum_sum fun j _ ↦
        TorusFracSobolev.hasSum_norm_sq (partialDerivDiracFracSobolev hs j (X₀ i))).mul_left
          (D / (N : ℝ) ^ 2)).congr_fun fun k ↦ ?_
    simp_rw [partialDerivDiracFracSobolev_coeff, ← torusPartialDeriv_realTrigProd, ← torusGrad_def,
      ← Finset.mul_sum]
    ring
  -- 5. True Branching QV HasSum (`prop31TrueTermI5`)
  have hI5 : HasSum (fun k : Fin d → ℤ ↦
      (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
        ((1 / (N : ℝ) ^ 2) * ∑ i ∈ I₀,
          (realTrigProd k (X₀ i)) ^ 2 * |r (cubeProjMeasure K μ (X₀ i))|))
      (prop31TrueTermI5 s r K N I₀ X₀) := by
    have hag_sq : (agmonConst d s) ^ 2 =
        (2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) := by
      rw [agmonConst_def, Real.sq_sqrt (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ (torusModeWeight_rpow_pos (-s) k).le))]
    have hsum_i : prop31TrueTermI5 s r K N I₀ X₀ =
        ∑ i ∈ I₀, (1 / (2 * (N : ℝ) ^ 2)) *
          (((2 * Real.pi) ^ (-(d : ℝ)) * ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s)) *
            |r (cubeProjMeasure K μ (X₀ i))|) := by
      rw [prop31TrueTermI5_def]; dsimp only
      rw [hag_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_i]
    refine (hasSum_sum fun i _ ↦
      ((hasSum_torusModeWeight_neg_rpow_mul_realTrigProd_sq hs0 (X₀ i)).mul_right
        |r (cubeProjMeasure K μ (X₀ i))|).mul_left
        (1 / (2 * (N : ℝ) ^ 2))).congr_fun fun k ↦ ?_
    rw [← Finset.mul_sum]
    have hinner : (∑ i ∈ I₀, torusModeWeight k ^ (-s) * (realTrigProd k (X₀ i)) ^ 2 *
        |r (cubeProjMeasure K μ (X₀ i))|) =
        torusModeWeight k ^ (-s) * ∑ i ∈ I₀,
          (realTrigProd k (X₀ i)) ^ 2 * |r (cubeProjMeasure K μ (X₀ i))| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hinner]; ring
  -- Combine all 5 HasSums and match summands modewise
  refine ((((hI1.add hI2).add hI3).add hI4).add hI5).congr_fun fun k ↦ ?_
  rw [integral_projectedADRRhs_mul_realTrigProd hr_cont huK2 huK_flux k,
    branchingGeneratorPairing_def, branchingMartingaleQv_def]
  dsimp only [e]
  rw [sobErrHi_coeff, concreteReactDiff_coeff, cubeMeasureCoeff_def, measurePairing_def]
  have hgen_adv : measurePairing
      (fun x ↦ ∑ j : Fin d, torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) μ =
      ∑ j : Fin d, (k j : ℝ) *
        ∫ x : Torus2Pi d, a (cubeProjMeasure K μ x) j *
          realTrigProd (Function.update k j (-k j)) x ∂μ := by
    rw [measurePairing_def]
    have hj_int : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x : Torus2Pi d ↦
        torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) μ := fun j _ ↦ by
      simp_rw [torusGrad_def]
      exact ((continuous_torusPartialDeriv j (torusContDiff_realTrigProd 1 k)).mul
        ((ha_cont j).comp (continuous_cubeProjMeasure K μ))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum Finset.univ hj_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt : (fun x : Torus2Pi d ↦
        torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) =
        fun x ↦ (k j : ℝ) *
          (a (cubeProjMeasure K μ x) j * realTrigProd (Function.update k j (-k j)) x) := by
      ext x; rw [torusGrad_def, torusPartialDeriv_realTrigProd]; ring
    rw [hpt, integral_const_mul]
  have hgen_lap : measurePairing (torusLaplacian (realTrigProd k)) μ =
      -(∑ j : Fin d, (k j : ℝ) ^ 2) * ∫ x : Torus2Pi d, realTrigProd k x ∂μ := by
    rw [measurePairing_def]
    simp_rw [torusLaplacian_realTrigProd, integral_const_mul]
  have hgen_r : measurePairing (fun x ↦ realTrigProd k x * r (cubeProjMeasure K μ x)) μ =
      ∫ x : Torus2Pi d, r (cubeProjMeasure K μ x) * realTrigProd k x ∂μ := by
    rw [measurePairing_def]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hgen_adv, hgen_lap, hgen_r]
  simp_rw [concreteFluxDiff_coeff]
  have hsum_adv :
      (∑ j : Fin d, torusModeWeight k ^ (-s) *
        (cubeTrigCoeff uK k - ∫ x : Torus2Pi d, realTrigProd k x ∂μ) *
        ((k j : ℝ) * ((∫ x : Torus2Pi d, a (cubeProjMeasure K μ x) j *
            realTrigProd (Function.update k j (-k j)) x ∂μ) -
          cubeTrigCoeff (fun x ↦ a (cubeProjFun K uK x) j * uK x)
            (Function.update k j (-k j))))) =
      torusModeWeight k ^ (-s) *
        (cubeTrigCoeff uK k - ∫ x : Torus2Pi d, realTrigProd k x ∂μ) *
        ((∑ j : Fin d, (k j : ℝ) *
            ∫ x : Torus2Pi d, a (cubeProjMeasure K μ x) j *
              realTrigProd (Function.update k j (-k j)) x ∂μ) -
          ∑ j : Fin d, (k j : ℝ) *
            cubeTrigCoeff (fun x ↦ a (cubeProjFun K uK x) j * uK x)
              (Function.update k j (-k j))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_adv]
  ring

/-- **Exact Hilbert-Space Itô/Dynkin Energy Derivative (`main.tex:578-596`)**:
for `s > d / 2 + 1`, `N ≥ 1`, bounded continuous `a, r`, `IsProjectedADRSolution`, and
`IsBranchingDiffusionProcess`, the concrete 5-term spatial energy functional is `P`-integrable at
every `t ∈ (0, T)` and equals the exact time derivative of `expectedParticleSobErrEnergy` at `t`. -/
theorem hasDerivAt_expectedParticleSobErrEnergy {d K N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {C_rate C_N T : ℝ}
    (hCr : 0 ≤ C_rate) (hCN : 0 ≤ C_N)
    (ha_cont : ∀ j, Continuous fun y ↦ a y j) (hr_cont : Continuous r)
    (ha_bd : ∀ z j, |a z j| ≤ C_rate) (hr_bd : ∀ z, |r z| ≤ C_rate)
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    let ht_cc := Set.Ioo_subset_Icc_self ht
    let huK_cont := (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht_cc).continuous
    Integrable (fun ω ↦
      let μ := empiricalMeasure N (fun i : I t ω ↦ X t ω i)
      let e := sobErrHi hs (uK t) huK_cont μ
      let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
      prop31TermI1 e (concreteFluxDiff hs K ha_cont (uK t) huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont (uK t) huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N (I t ω) +
        prop31TrueTermI5 s r K N (I t ω) (X t ω)) P ∧
    HasDerivAt (expectedParticleSobErrEnergy N hs huK P I X)
      (∫ ω,
        (let μ := empiricalMeasure N (fun i : I t ω ↦ X t ω i)
         let e := sobErrHi hs (uK t) huK_cont μ
         let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
         prop31TermI1 e (concreteFluxDiff hs K ha_cont (uK t) huK_cont μ) +
           prop31TermI2 D e +
           prop31TermI3 e_s (concreteReactDiff hs K hr_cont (uK t) huK_cont μ) +
           prop31TrueTermI4 (d := d) s D N (I t ω) +
           prop31TrueTermI5 s r K N (I t ω) (X t ω)) ∂P) t := by
  intro ht_cc huK_cont
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨huK_cd, huK_flux, huK_dt⟩ := (isProjectedADRSolution_def a D r K T uK).1 huK
  obtain ⟨hI, hX, _, hm1_deriv, hm2_deriv⟩ :=
    (isBranchingDiffusionProcess_def a D r K N T P I X).1 hbd
  -- Choose preconnected open subinterval `(t₁, t₂) ⋐ (0, T)` around `t`
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := (t + T) / 2
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith [ht.1]
  have ht_in : t ∈ Set.Ioo t₁ t₂ := ⟨by dsimp [t₁]; linarith [ht.1], by dsimp [t₂]; linarith [ht.2]⟩
  have hsub_oo : Set.Icc t₁ t₂ ⊆ Set.Ioo 0 T := fun τ hτ ↦
    ⟨lt_of_lt_of_le ht₁_pos hτ.1, lt_of_le_of_lt hτ.2 (by dsimp [t₂]; linarith [ht.1, ht.2])⟩
  have hsub_cc : Set.Ioo t₁ t₂ ⊆ Set.Icc 0 T :=
    fun τ hτ ↦ Set.Ioo_subset_Icc_self (hsub_oo (Set.Ioo_subset_Icc_self hτ))
  obtain ⟨Cu, hCu_bd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod isCompact_univ
    |>.exists_bound_of_continuousOn huK_c
  obtain ⟨Crhs, hCrhs_bd⟩ := (isCompact_Icc (a := t₁) (b := t₂)).prod isCompact_univ
    |>.exists_bound_of_continuousOn
      (huKrhs_c.mono (Set.prod_mono hsub_oo Set.Subset.rfl))
  let Bu : ℝ := max 0 Cu
  let Brhs : ℝ := max 0 Crhs
  let Bc : ℝ := Bu * (2 * Real.pi) ^ d
  let Bdc : ℝ := Brhs * (2 * Real.pi) ^ d
  let BL : ℝ := C_N * (((d : ℝ) + 2) * C_rate + |D|)
  let Bqv : ℝ := C_N * (2 * |D| + C_rate)
  let Btot : ℝ := (Bc + C_N) * (Bdc + BL) + (1 / 2 : ℝ) * Bqv
  have hBtot_nn : 0 ≤ Btot := by dsimp [Btot, Bc, Bdc, BL, Bqv, Bu, Brhs]; positivity
  -- Bounds on `L_K(φ_k)` and `q_K(φ_k)` for all `τ ∈ Icc 0 T`, `ω : Ω`, `k : Fin d → ℤ`
  have hfreq_abs_le : ∀ k : Fin d → ℤ, (∑ j : Fin d, |(k j : ℝ)|) ≤
      ((d : ℝ) + 1) * torusModeWeight k := fun k ↦ by
    have h1 : ∑ j : Fin d, |(k j : ℝ)| ≤ ∑ j : Fin d, (1 + (k j : ℝ) ^ 2) :=
      Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (|(k j : ℝ)| - 1), sq_abs (k j : ℝ)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have h2 : (d : ℝ) + ∑ j : Fin d, (k j : ℝ) ^ 2 ≤ ((d : ℝ) + 1) * torusModeWeight k := by
      rw [torusModeWeight_def]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
        sq_nonneg (k j : ℝ), hd_nn]
    exact h1.trans h2
  have hL_bd : ∀ τ ∈ Set.Icc 0 T, ∀ (ω : Ω) (k : Fin d → ℤ),
      |branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k)| ≤
        BL * torusModeWeight k := by
    intro τ hτ ω k
    let μ := empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)
    have hμ_mass : μ.real Set.univ ≤ C_N := by
      dsimp only [μ]
      rw [empiricalMeasure_real_univ N (fun i : I τ ω ↦ X τ ω i), Fintype.card_coe,
        inv_mul_eq_div, div_le_iff₀ hN_pos]
      exact hcard τ hτ ω
    rw [branchingGeneratorPairing_def]
    dsimp only
    have hb1 : |-(measurePairing
        (fun x ↦ ∑ j : Fin d, torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) μ)| ≤
        C_N * (((d : ℝ) + 1) * C_rate) * torusModeWeight k := by
      rw [abs_neg, measurePairing_def]
      calc |∫ x, (∑ j : Fin d, torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) ∂μ|
          ≤ ∫ x, ‖∑ j : Fin d, torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j‖ ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Torus2Pi d, C_rate * ∑ j : Fin d, |(k j : ℝ)| ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ by
                dsimp only
                rw [Real.norm_eq_abs]
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, torusGrad_def, torusPartialDeriv_realTrigProd, abs_mul,
                  mul_comm C_rate]
                exact mul_le_mul
                  (mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one _ _))
                  (ha_bd _ j) (abs_nonneg _) (abs_nonneg _))
        _ = (C_rate * ∑ j : Fin d, |(k j : ℝ)|) * μ.real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ (C_rate * (((d : ℝ) + 1) * torusModeWeight k)) * C_N :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfreq_abs_le k) hCr) hμ_mass
              measureReal_nonneg
                (mul_nonneg hCr (mul_nonneg (by positivity) (torusModeWeight_pos k).le))
        _ = C_N * (((d : ℝ) + 1) * C_rate) * torusModeWeight k := by ring
    have hb2 : |D * measurePairing (torusLaplacian (realTrigProd k)) μ| ≤
        (C_N * |D|) * torusModeWeight k := by
      rw [abs_mul, measurePairing_def]
      have hlap_le : |∫ x, torusLaplacian (realTrigProd k) x ∂μ| ≤
          (∑ j : Fin d, (k j : ℝ) ^ 2) * C_N := by
        simp_rw [torusLaplacian_realTrigProd]
        rw [integral_const_mul, abs_mul, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
            sq_nonneg (k j : ℝ)),
          ← cubeMeasureCoeff_def]
        exact mul_le_mul_of_nonneg_left (abs_cubeMeasureCoeff_emp_le hN (I τ ω) (hcard τ hτ ω) _ k)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hfreq2_le : ∑ j : Fin d, (k j : ℝ) ^ 2 ≤ torusModeWeight k := by
        rw [torusModeWeight_def]; linarith
      calc |D| * |∫ x, torusLaplacian (realTrigProd k) x ∂μ|
          ≤ |D| * ((∑ j : Fin d, (k j : ℝ) ^ 2) * C_N) :=
            mul_le_mul_of_nonneg_left hlap_le (abs_nonneg D)
        _ ≤ |D| * (torusModeWeight k * C_N) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfreq2_le hCN) (abs_nonneg D)
        _ = (C_N * |D|) * torusModeWeight k := by ring
    have hb3 : |measurePairing (fun x ↦ realTrigProd k x * r (cubeProjMeasure K μ x)) μ| ≤
        (C_N * C_rate) * torusModeWeight k := by
      rw [measurePairing_def]
      calc |∫ x, realTrigProd k x * r (cubeProjMeasure K μ x) ∂μ|
          ≤ ∫ x, ‖realTrigProd k x * r (cubeProjMeasure K μ x)‖ ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Torus2Pi d, C_rate ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_of_le_one_left (abs_nonneg _) (abs_realTrigProd_le_one k x)).trans
                  (hr_bd _))
        _ = C_rate * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ ≤ C_rate * C_N := mul_le_mul_of_nonneg_left hμ_mass hCr
        _ ≤ (C_N * C_rate) * torusModeWeight k := by
            rw [mul_comm C_rate C_N]
            exact le_mul_of_one_le_right (mul_nonneg hCN hCr) (one_le_torusModeWeight k)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    dsimp only [BL]
    linarith [hb1, hb2, hb3]
  have hqv_bd : ∀ τ ∈ Set.Icc 0 T, ∀ (ω : Ω) (k : Fin d → ℤ),
      |branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)| ≤
        Bqv * torusModeWeight k := by
    intro τ hτ ω k
    let μ := empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)
    have hcard_N2 : ((I τ ω).card : ℝ) / (N : ℝ) ^ 2 ≤ C_N := by
      calc ((I τ ω).card : ℝ) / (N : ℝ) ^ 2
          ≤ (C_N * (N : ℝ)) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (hcard τ hτ ω) (sq_nonneg _)
        _ = C_N / (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ C_N := div_le_self hCN hN_ge1
    rw [branchingMartingaleQv_def]; dsimp only
    have hq1 : |(2 * D / (N : ℝ) ^ 2) *
        ∑ i ∈ I τ ω, ∑ j : Fin d, (torusGrad (realTrigProd k) (X τ ω i) j) ^ 2| ≤
        (2 * |D| * C_N) * torusModeWeight k := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg (N : ℝ)),
        abs_of_nonneg (Finset.sum_nonneg fun i (_ : i ∈ I τ ω) ↦
          Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
            sq_nonneg (torusGrad (realTrigProd k) (X τ ω i) j))]
      have hsum_i : (∑ i ∈ I τ ω, ∑ j : Fin d, (torusGrad (realTrigProd k) (X τ ω i) j) ^ 2) ≤
          (I τ ω).card * torusModeWeight k := by
        calc ∑ i ∈ I τ ω, ∑ j : Fin d, (torusGrad (realTrigProd k) (X τ ω i) j) ^ 2
            ≤ ∑ _i ∈ I τ ω, torusModeWeight k := Finset.sum_le_sum fun i _ ↦ by
                rw [torusModeWeight_def]
                refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (by linarith)
                rw [torusGrad_def, torusPartialDeriv_realTrigProd, mul_pow]
                have hr1 : (realTrigProd (Function.update k j (-k j)) (X τ ω i)) ^ 2 ≤ 1 := by
                  rw [← sq_abs]
                  exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one _ _)
                exact mul_le_of_le_one_right (sq_nonneg _) hr1
          _ = (I τ ω).card * torusModeWeight k := by simp
      calc (2 * |D| / (N : ℝ) ^ 2) * _
          ≤ (2 * |D| / (N : ℝ) ^ 2) * ((I τ ω).card * torusModeWeight k) :=
            mul_le_mul_of_nonneg_left hsum_i (by positivity)
        _ = 2 * |D| * (((I τ ω).card : ℝ) / (N : ℝ) ^ 2) * torusModeWeight k := by ring
        _ ≤ (2 * |D| * C_N) * torusModeWeight k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard_N2 (by positivity))
              (torusModeWeight_pos k).le
    have hq2 : abs ((1 / (N : ℝ) ^ 2) *
        ∑ i ∈ I τ ω, (realTrigProd k (X τ ω i)) ^ 2 * |r (cubeProjMeasure K μ (X τ ω i))|) ≤
        (C_N * C_rate) * torusModeWeight k := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2),
        abs_of_nonneg (Finset.sum_nonneg fun i (_ : i ∈ I τ ω) ↦
          mul_nonneg (sq_nonneg (realTrigProd k (X τ ω i)))
            (abs_nonneg (r (cubeProjMeasure K μ (X τ ω i)))))]
      have hsum_i : (∑ i ∈ I τ ω,
          (realTrigProd k (X τ ω i)) ^ 2 * |r (cubeProjMeasure K μ (X τ ω i))|) ≤
          (I τ ω).card * C_rate := by
        calc ∑ i ∈ I τ ω, (realTrigProd k (X τ ω i)) ^ 2 * |r (cubeProjMeasure K μ (X τ ω i))|
            ≤ ∑ _i ∈ I τ ω, C_rate := Finset.sum_le_sum fun i _ ↦ by
              have hr1 : (realTrigProd k (X τ ω i)) ^ 2 ≤ 1 := by
                rw [← sq_abs]
                exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one _ _)
              exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (hr_bd _)
          _ = (I τ ω).card * C_rate := by simp
      calc (1 / (N : ℝ) ^ 2) * _
          ≤ (1 / (N : ℝ) ^ 2) * ((I τ ω).card * C_rate) :=
            mul_le_mul_of_nonneg_left hsum_i (by positivity)
        _ = (((I τ ω).card : ℝ) / (N : ℝ) ^ 2) * C_rate := by ring
        _ ≤ C_N * C_rate := mul_le_mul_of_nonneg_right hcard_N2 hCr
        _ ≤ (C_N * C_rate) * torusModeWeight k :=
            le_mul_of_one_le_right (mul_nonneg hCN hCr) (one_le_torusModeWeight k)
    refine (abs_add_le _ _).trans ?_
    dsimp only [Bqv]
    linarith [hq1, hq2]
  -- Measurability of `branchingGeneratorPairing` and `branchingMartingaleQv` at time `t`
  have hproj_meas : Measurable (fun p : Ω × Torus2Pi d ↦
      cubeProjMeasure K (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) p.2) := by
    have heq : (fun p : Ω × Torus2Pi d ↦
        cubeProjMeasure K (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) p.2) =
        fun p ↦ ∑ l ∈ cubeModes d K,
          cubeMeasureCoeff (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) l *
            realTrigProd l p.2 := by
      ext p; rw [cubeProjMeasure_def]
    rw [heq]
    exact Finset.measurable_sum (cubeModes d K) fun l _ ↦
      ((measurable_cubeMeasureCoeff_particles (I t) (X t) (hI t ht_cc) (hX t ht_cc) l).comp
        measurable_fst).mul ((continuous_realTrigProd l).measurable.comp measurable_snd)
  have hL_meas : ∀ k : Fin d → ℤ, Measurable fun ω ↦
      branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k) := fun k ↦ by
    have heq : (fun ω ↦ branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) =
        fun ω ↦ -((N : ℝ)⁻¹ * ∑ i ∈ I t ω, ∑ j : Fin d,
            torusGrad (realTrigProd k) (X t ω i) j *
              a (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i)) j) +
          D * ((N : ℝ)⁻¹ * ∑ i ∈ I t ω, torusLaplacian (realTrigProd k) (X t ω i)) +
          ((N : ℝ)⁻¹ * ∑ i ∈ I t ω,
            realTrigProd k (X t ω i) *
              r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i))) := by
      ext ω
      let μ := empiricalMeasure N (fun i : I t ω ↦ X t ω i)
      have hm1 : Measurable (fun x : Torus2Pi d ↦
          ∑ j : Fin d, torusGrad (realTrigProd k) x j * a (cubeProjMeasure K μ x) j) := by
        simp_rw [torusGrad_def]
        exact (continuous_sum_finset Finset.univ fun j _ ↦
          (continuous_torusPartialDeriv j (torusContDiff_realTrigProd 1 k)).mul
            ((ha_cont j).comp (continuous_cubeProjMeasure K μ))).measurable
      have hm2 : Measurable (torusLaplacian (realTrigProd k)) :=
        (continuous_torusLaplacian (torusContDiff_realTrigProd 2 k)).measurable
      have hm3 : Measurable (fun x : Torus2Pi d ↦
          realTrigProd k x * r (cubeProjMeasure K μ x)) :=
        ((continuous_realTrigProd k).mul (hr_cont.comp (continuous_cubeProjMeasure K μ))).measurable
      rw [branchingGeneratorPairing_def]
      dsimp only
      rw [measurePairing_empiricalMeasure_finset N (I t ω) (X t ω) hm1,
        measurePairing_empiricalMeasure_finset N (I t ω) (X t ω) hm2,
        measurePairing_empiricalMeasure_finset N (I t ω) (X t ω) hm3]
    rw [heq]
    have hpart1 : Measurable fun ω ↦ ∑ i ∈ I t ω, ∑ j : Fin d,
        torusGrad (realTrigProd k) (X t ω i) j *
          a (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i)) j := by
      refine measurable_finsetSum_particles (I t) (X t)
        (H := fun ω y ↦ ∑ j : Fin d, torusGrad (realTrigProd k) y j *
          a (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) y) j)
        (hI t ht_cc) (hX t ht_cc) ?_
      have hm_sum : Measurable fun p : Ω × Torus2Pi d ↦ ∑ j : Fin d,
          torusGrad (realTrigProd k) p.2 j *
            a (cubeProjMeasure K (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) p.2) j := by
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hg_j : Continuous fun x : Torus2Pi d ↦ torusGrad (realTrigProd k) x j := by
          simp_rw [torusGrad_def]
          exact continuous_torusPartialDeriv j (torusContDiff_realTrigProd 1 k)
        exact (hg_j.measurable.comp measurable_snd).mul ((ha_cont j).measurable.comp hproj_meas)
      simpa only [Function.uncurry_def] using hm_sum
    have hpart2 : Measurable fun ω ↦ ∑ i ∈ I t ω, torusLaplacian (realTrigProd k) (X t ω i) :=
      measurable_finsetSum_particles (I t) (X t) (hI t ht_cc) (hX t ht_cc)
        ((continuous_torusLaplacian (torusContDiff_realTrigProd 2 k)).measurable.comp
          measurable_snd)
    have hpart3 : Measurable fun ω ↦ ∑ i ∈ I t ω,
        realTrigProd k (X t ω i) *
          r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i)) := by
      refine measurable_finsetSum_particles (I t) (X t)
        (H := fun ω y ↦ realTrigProd k y *
          r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) y))
        (hI t ht_cc) (hX t ht_cc) ?_
      have hm_mul : Measurable fun p : Ω × Torus2Pi d ↦
          realTrigProd k p.2 *
            r (cubeProjMeasure K (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) p.2) :=
        ((continuous_realTrigProd k).measurable.comp measurable_snd).mul
          (hr_cont.measurable.comp hproj_meas)
      simpa only [Function.uncurry_def] using hm_mul
    exact ((measurable_const.mul hpart1).neg.add
      (measurable_const.mul (measurable_const.mul hpart2))).add (measurable_const.mul hpart3)
  have hqv_meas : ∀ k : Fin d → ℤ, Measurable fun ω ↦
      branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k) := fun k ↦ by
    have heq : (fun ω ↦ branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k)) =
        fun ω ↦ (2 * D / (N : ℝ) ^ 2) *
            (∑ i ∈ I t ω, ∑ j : Fin d, (torusGrad (realTrigProd k) (X t ω i) j) ^ 2) +
          (1 / (N : ℝ) ^ 2) * ∑ i ∈ I t ω, (realTrigProd k (X t ω i)) ^ 2 *
            |r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i))| := by
      ext ω; rw [branchingMartingaleQv_def]
    rw [heq]
    have hq1 : Measurable fun ω ↦
        ∑ i ∈ I t ω, ∑ j : Fin d, (torusGrad (realTrigProd k) (X t ω i) j) ^ 2 := by
      refine measurable_finsetSum_particles (I t) (X t)
        (H := fun _ y ↦ ∑ j : Fin d, (torusGrad (realTrigProd k) y j) ^ 2)
        (hI t ht_cc) (hX t ht_cc) ?_
      have hg_sq : Continuous fun x : Torus2Pi d ↦
          ∑ j : Fin d, (torusGrad (realTrigProd k) x j) ^ 2 := by
        simp_rw [torusGrad_def]
        exact continuous_sum_finset Finset.univ fun j _ ↦
          (continuous_torusPartialDeriv j (torusContDiff_realTrigProd 1 k)).pow 2
      have hm_sq : Measurable fun p : Ω × Torus2Pi d ↦
          ∑ j : Fin d, (torusGrad (realTrigProd k) p.2 j) ^ 2 :=
        hg_sq.measurable.comp measurable_snd
      simpa only [Function.uncurry_def] using hm_sq
    have hq2 : Measurable fun ω ↦ ∑ i ∈ I t ω, (realTrigProd k (X t ω i)) ^ 2 *
        |r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) (X t ω i))| := by
      refine measurable_finsetSum_particles (I t) (X t)
        (H := fun ω y ↦ (realTrigProd k y) ^ 2 *
          |r (cubeProjMeasure K (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) y)|)
        (hI t ht_cc) (hX t ht_cc) ?_
      have hm_mul : Measurable fun p : Ω × Torus2Pi d ↦
          (realTrigProd k p.2) ^ 2 *
            |r (cubeProjMeasure K (empiricalMeasure N (fun i : I t p.1 ↦ X t p.1 i)) p.2)| :=
        (((continuous_realTrigProd k).pow 2).measurable.comp measurable_snd).mul
          (continuous_abs.measurable.comp (hr_cont.measurable.comp hproj_meas))
      simpa only [Function.uncurry_def] using hm_mul
    exact (measurable_const.mul hq1).add (measurable_const.mul hq2)
  -- Modewise random derivative summand `Ψ k ω` at time `t`
  let dc_k : (Fin d → ℤ) → ℝ := fun k ↦
    ∫ x : Torus2Pi d, projectedADRRhs a D r K (uK t) x * realTrigProd k x ∂torusMeasure d
  let Ψ : (Fin d → ℤ) → Ω → ℝ := fun k ω ↦
    torusModeWeight k ^ (-s) *
      (cubeTrigCoeff (uK t) k -
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) *
      (dc_k k - branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) +
    (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
      branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k)
  have hΨ_meas : ∀ k : Fin d → ℤ, Measurable (Ψ k) := fun k ↦ by
    have hm_k : Measurable fun ω ↦
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := by
      simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
      exact measurable_cubeMeasureCoeff_particles (I t) (X t) (hI t ht_cc) (hX t ht_cc) k
    exact ((measurable_const.mul (measurable_const.sub hm_k)).mul
      (measurable_const.sub (hL_meas k))).add (measurable_const.mul (hqv_meas k))
  have hΨ_bd : ∀ (k : Fin d → ℤ) (ω : Ω),
      ‖Ψ k ω‖ ≤ Btot * torusModeWeight k ^ (-(s - 1)) := fun k ω ↦ by
    have hw_split : torusModeWeight k ^ (-s) * torusModeWeight k =
        torusModeWeight k ^ (-(s - 1)) := by
      rw [← Real.rpow_add_one (torusModeWeight_pos k).ne']; congr 1; ring
    have hc_bd : |cubeTrigCoeff (uK t) k| ≤ Bc :=
      abs_cubeTrigCoeff_le_of_bound huK_cont (le_max_left 0 Cu)
        (fun x ↦ (Real.norm_eq_abs _ ▸ hCu_bd (t, x) ⟨ht_cc, Set.mem_univ x⟩).trans
          (le_max_right 0 Cu)) k
    have hm_bd : |measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))| ≤ C_N := by
      rw [measurePairing_def, ← cubeMeasureCoeff_def]
      exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht_cc ω) (X t ω) k
    have hdc_bd : |dc_k k| ≤ Bdc * torusModeWeight k := by
      have hcont_rhs : Continuous (projectedADRRhs a D r K (uK t)) :=
        huKrhs_c.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht, Set.mem_univ x⟩
      have h1 : |dc_k k| ≤ Bdc := by
        dsimp only [dc_k, Bdc]
        simpa only [cubeTrigCoeff_def] using abs_cubeTrigCoeff_le_of_bound hcont_rhs
          (le_max_left 0 Crhs)
          (fun x ↦ (Real.norm_eq_abs _ ▸
            hCrhs_bd (t, x) ⟨Set.Ioo_subset_Icc_self ht_in, Set.mem_univ x⟩).trans
            (le_max_right 0 Crhs)) k
      exact h1.trans (le_mul_of_one_le_right (by dsimp [Bdc, Brhs]; positivity)
        (one_le_torusModeWeight k))
    have hdiff_e : |cubeTrigCoeff (uK t) k -
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))| ≤
        Bc + C_N := (abs_sub _ _).trans (add_le_add hc_bd hm_bd)
    have hdiff_d : |dc_k k -
        branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)| ≤
        (Bdc + BL) * torusModeWeight k := by
      calc |dc_k k - branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)|
          ≤ Bdc * torusModeWeight k + BL * torusModeWeight k :=
            (abs_sub _ _).trans (add_le_add hdc_bd (hL_bd t ht_cc ω k))
        _ = (Bdc + BL) * torusModeWeight k := by ring
    dsimp only [Ψ]
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    have hp1 : |torusModeWeight k ^ (-s) *
        (cubeTrigCoeff (uK t) k -
          measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) *
        (dc_k k - branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k))| ≤
        ((Bc + C_N) * (Bdc + BL)) * torusModeWeight k ^ (-(s - 1)) := by
      rw [abs_mul, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k), mul_assoc]
      calc torusModeWeight k ^ (-s) * _
          ≤ torusModeWeight k ^ (-s) * ((Bc + C_N) * ((Bdc + BL) * torusModeWeight k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hdiff_e hdiff_d (abs_nonneg _) (by dsimp [Bc, Bu]; positivity))
              (torusModeWeight_rpow_pos (-s) k).le
        _ = ((Bc + C_N) * (Bdc + BL)) * (torusModeWeight k ^ (-s) * torusModeWeight k) := by ring
        _ = ((Bc + C_N) * (Bdc + BL)) * torusModeWeight k ^ (-(s - 1)) := by rw [hw_split]
    have hp2 : |(1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
        branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k)| ≤
        ((1 / 2 : ℝ) * Bqv) * torusModeWeight k ^ (-(s - 1)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ)),
        abs_of_pos (torusModeWeight_rpow_pos (-s) k), mul_assoc]
      calc (1 / 2 : ℝ) * (torusModeWeight k ^ (-s) * _)
          ≤ (1 / 2 : ℝ) * (torusModeWeight k ^ (-s) * (Bqv * torusModeWeight k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hqv_bd t ht_cc ω k)
                (torusModeWeight_rpow_pos (-s) k).le)
              (by positivity)
        _ = ((1 / 2 : ℝ) * Bqv) * (torusModeWeight k ^ (-s) * torusModeWeight k) := by ring
        _ = ((1 / 2 : ℝ) * Bqv) * torusModeWeight k ^ (-(s - 1)) := by rw [hw_split]
    dsimp only [Btot]
    linarith [hp1, hp2]
  have hΨ_int : ∀ k : Fin d → ℤ, Integrable (Ψ k) P := fun k ↦
    Integrable.of_bound (hΨ_meas k).aestronglyMeasurable
      (Btot * torusModeWeight k ^ (-(s - 1))) (ae_of_all _ (hΨ_bd k))
  have hΨ_sum_norm : Summable fun k : Fin d → ℤ ↦ ∫ ω, ‖Ψ k ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      ((summable_torusModeWeight_neg_rpow hs1).mul_left Btot)
    calc ∫ ω, ‖Ψ k ω‖ ∂P
        ≤ ∫ _ : Ω, Btot * torusModeWeight k ^ (-(s - 1)) ∂P :=
          integral_mono (hΨ_int k).norm (integrable_const _) (hΨ_bd k)
      _ = Btot * torusModeWeight k ^ (-(s - 1)) := by rw [integral_const, probReal_univ, one_smul]
  have hΨ_tsum_eq : ∀ ω : Ω, (∑' k : Fin d → ℤ, Ψ k ω) =
      (let μ := empiricalMeasure N (fun i : I t ω ↦ X t ω i)
       let e := sobErrHi hs (uK t) huK_cont μ
       let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
       prop31TermI1 e (concreteFluxDiff hs K ha_cont (uK t) huK_cont μ) +
         prop31TermI2 D e +
         prop31TermI3 e_s (concreteReactDiff hs K hr_cont (uK t) huK_cont μ) +
         prop31TrueTermI4 (d := d) s D N (I t ω) +
         prop31TrueTermI5 s r K N (I t ω) (X t ω)) := fun ω ↦
    (hasSum_spatial_terms_pointwise hs ha_cont hr_cont (huK_cd t ht_cc)
      (huK_flux t ht_cc) (I t ω) (X t ω)).tsum_eq
  -- First conjunct: Integrability of the 5-term RHS at `t`
  have hRHS_int : Integrable (fun ω ↦
      let μ := empiricalMeasure N (fun i : I t ω ↦ X t ω i)
      let e := sobErrHi hs (uK t) huK_cont μ
      let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
      prop31TermI1 e (concreteFluxDiff hs K ha_cont (uK t) huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont (uK t) huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N (I t ω) +
        prop31TrueTermI5 s r K N (I t ω) (X t ω)) P := by
    rw [← funext hΨ_tsum_eq]
    have htsum_meas : Measurable fun ω ↦ ∑' k : Fin d → ℤ, Ψ k ω := by fun_prop
    have hU_sum : Summable fun k : Fin d → ℤ ↦ Btot * torusModeWeight k ^ (-(s - 1)) :=
      (summable_torusModeWeight_neg_rpow hs1).mul_left Btot
    refine Integrable.of_bound htsum_meas.aestronglyMeasurable
      (∑' k : Fin d → ℤ, Btot * torusModeWeight k ^ (-(s - 1))) (ae_of_all _ fun ω ↦ ?_)
    have hsum_ω : Summable fun k : Fin d → ℤ ↦ ‖Ψ k ω‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hΨ_bd k ω) hU_sum
    exact (norm_tsum_le_tsum_norm hsum_ω).trans (hsum_ω.tsum_le_tsum (fun k ↦ hΨ_bd k ω) hU_sum)
  refine ⟨hRHS_int, ?_⟩
  -- Second conjunct: `HasDerivAt` via `hasDerivAt_tsum_of_isPreconnected` on `Set.Ioo t₁ t₂`
  let g : (Fin d → ℤ) → ℝ → ℝ := fun k τ ↦
    (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
      ((cubeTrigCoeff (uK τ) k) ^ 2 -
        2 * cubeTrigCoeff (uK τ) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P) +
        (∫ ω, (measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i))) ^ 2 ∂P))
  let g' : (Fin d → ℤ) → ℝ → ℝ := fun k τ ↦
    torusModeWeight k ^ (-s) *
      ((cubeTrigCoeff (uK τ) k -
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P)) *
        (∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x ∂torusMeasure d) -
      cubeTrigCoeff (uK τ) k *
        (∫ ω, branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) ∂P) +
      (1 / 2 : ℝ) *
        (∫ ω, (2 * measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
            branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) +
          branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)) ∂P))
  have hc_deriv : ∀ (k : Fin d → ℤ), ∀ τ ∈ Set.Ioo 0 T,
      HasDerivAt (fun u ↦ cubeTrigCoeff (uK u) k)
        (∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x ∂torusMeasure d)
        τ := by
    intro k τ hτ
    have hd := hasDerivAt_torusMass (isOpen_Ioo.mem_nhds hτ)
      (fun u hu ↦ ((huK_cd u (Set.Ioo_subset_Icc_self hu)).continuous.mul
        (continuous_realTrigProd k)))
      (huKrhs_c.mul (((continuous_realTrigProd k).comp continuous_snd).continuousOn))
      (fun u hu x ↦ (huK_dt u (Set.Ioo_subset_Ioc_self hu) x).mul_const (realTrigProd k x))
    simpa only [torusMass_def, cubeTrigCoeff_def, Pi.mul_apply] using hd
  have hg_deriv : ∀ (k : Fin d → ℤ) (τ : ℝ), τ ∈ Set.Ioo t₁ t₂ → HasDerivAt (g k) (g' k τ) τ := by
    intro k τ hτ
    have hτ_oo : τ ∈ Set.Ioo 0 T := hsub_oo (Set.Ioo_subset_Icc_self hτ)
    have hdc := hc_deriv k τ hτ_oo
    have hdm1 := hm1_deriv (realTrigProd k) (torusContDiff_realTrigProd 2 k) τ hτ_oo
    have hdm2 := hm2_deriv (realTrigProd k) (torusContDiff_realTrigProd 2 k) τ hτ_oo
    have hquad := ((hdc.pow 2).sub ((hdc.const_mul 2).mul hdm1)).add hdm2
    refine (hquad.const_mul ((1 / 2 : ℝ) * torusModeWeight k ^ (-s))).congr_deriv ?_
    dsimp only [g', id]
    push_cast
    ring
  have hg'_bd : ∀ (k : Fin d → ℤ) (τ : ℝ), τ ∈ Set.Ioo t₁ t₂ →
      ‖g' k τ‖ ≤ Btot * torusModeWeight k ^ (-(s - 1)) := by
    intro k τ hτ
    have hτ_oo : τ ∈ Set.Ioo 0 T := hsub_oo (Set.Ioo_subset_Icc_self hτ)
    have hτ_cc : τ ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hτ_oo
    have hw_split : torusModeWeight k ^ (-s) * torusModeWeight k =
        torusModeWeight k ^ (-(s - 1)) := by
      rw [← Real.rpow_add_one (torusModeWeight_pos k).ne']; congr 1; ring
    have hc_bd : |cubeTrigCoeff (uK τ) k| ≤ Bc :=
      abs_cubeTrigCoeff_le_of_bound (huK_cd τ hτ_cc).continuous (le_max_left 0 Cu)
        (fun x ↦ (Real.norm_eq_abs _ ▸ hCu_bd (τ, x) ⟨hτ_cc, Set.mem_univ x⟩).trans
          (le_max_right 0 Cu)) k
    have hm1_bd : |∫ ω, measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P| ≤ C_N := by
      calc |∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P|
          ≤ ∫ ω, ‖measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i))‖ ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, C_N ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const C_N)
              (ae_of_all _ fun ω ↦ by
                dsimp only
                rw [Real.norm_eq_abs, measurePairing_def, ← cubeMeasureCoeff_def]
                exact abs_cubeMeasureCoeff_emp_le hN (I τ ω) (hcard τ hτ_cc ω) (X τ ω) k)
        _ = C_N := by rw [integral_const, probReal_univ, one_smul]
    have hdc_bd : |∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x
        ∂torusMeasure d| ≤ Bdc * torusModeWeight k := by
      have hcont_rhs : Continuous (projectedADRRhs a D r K (uK τ)) :=
        huKrhs_c.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨hτ_oo, Set.mem_univ x⟩
      have h1 : |∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x
          ∂torusMeasure d| ≤ Bdc := by
        simpa only [cubeTrigCoeff_def] using abs_cubeTrigCoeff_le_of_bound hcont_rhs
          (le_max_left 0 Crhs)
          (fun x ↦ (Real.norm_eq_abs _ ▸
            hCrhs_bd (τ, x) ⟨Set.Ioo_subset_Icc_self hτ, Set.mem_univ x⟩).trans
            (le_max_right 0 Crhs)) k
      exact h1.trans (le_mul_of_one_le_right (by dsimp [Bdc, Brhs]; positivity)
        (one_le_torusModeWeight k))
    have hEL_bd : |∫ ω, branchingGeneratorPairing a D r K N (I τ ω) (X τ ω)
        (realTrigProd k) ∂P| ≤ BL * torusModeWeight k := by
      calc |∫ ω, branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) ∂P|
          ≤ ∫ ω, ‖branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k)‖ ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, BL * torusModeWeight k ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hL_bd τ hτ_cc ω k)
        _ = BL * torusModeWeight k := by rw [integral_const, probReal_univ, one_smul]
    have hE2_bd : |∫ ω, (2 * measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
          branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) +
        branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)) ∂P| ≤
        (2 * C_N * BL + Bqv) * torusModeWeight k := by
      calc |∫ ω, _ ∂P|
          ≤ ∫ ω, ‖2 * measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
              branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) +
            branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)‖ ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, (2 * C_N * BL + Bqv) * torusModeWeight k ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun ω ↦ by
                dsimp only
                rw [Real.norm_eq_abs]
                refine (abs_add_le _ _).trans ?_
                have hm_ω : |measurePairing (realTrigProd k)
                    (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i))| ≤ C_N := by
                  rw [measurePairing_def, ← cubeMeasureCoeff_def]
                  exact abs_cubeMeasureCoeff_emp_le hN (I τ ω) (hcard τ hτ_cc ω) (X τ ω) k
                have hp_mL : |2 * measurePairing (realTrigProd k)
                    (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
                    branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k)| ≤
                    (2 * C_N * BL) * torusModeWeight k := by
                  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
                  calc 2 * _
                      ≤ 2 * (C_N * (BL * torusModeWeight k)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul hm_ω (hL_bd τ hτ_cc ω k) (abs_nonneg _) hCN) zero_le_two
                    _ = (2 * C_N * BL) * torusModeWeight k := by ring
                linarith [hp_mL, hqv_bd τ hτ_cc ω k])
        _ = (2 * C_N * BL + Bqv) * torusModeWeight k := by
            rw [integral_const, probReal_univ, one_smul]
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k)]
    have hinner_bd : |(cubeTrigCoeff (uK τ) k -
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P)) *
        (∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x ∂torusMeasure d) -
      cubeTrigCoeff (uK τ) k *
        (∫ ω, branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) ∂P) +
      (1 / 2 : ℝ) *
        (∫ ω, (2 * measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
            branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) +
          branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)) ∂P)| ≤
        Btot * torusModeWeight k := by
      have ht1 : |(cubeTrigCoeff (uK τ) k -
            (∫ ω, measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P)) *
          (∫ x : Torus2Pi d, projectedADRRhs a D r K (uK τ) x * realTrigProd k x
            ∂torusMeasure d)| ≤ ((Bc + C_N) * Bdc) * torusModeWeight k := by
        rw [abs_mul]
        calc _ ≤ (Bc + C_N) * (Bdc * torusModeWeight k) :=
              mul_le_mul ((abs_sub _ _).trans (add_le_add hc_bd hm1_bd)) hdc_bd
                (abs_nonneg _) (by dsimp [Bc, Bu]; positivity)
          _ = ((Bc + C_N) * Bdc) * torusModeWeight k := by ring
      have ht2 : |cubeTrigCoeff (uK τ) k *
          (∫ ω, branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) ∂P)| ≤
          (Bc * BL) * torusModeWeight k := by
        rw [abs_mul]
        calc _ ≤ Bc * (BL * torusModeWeight k) :=
              mul_le_mul hc_bd hEL_bd (abs_nonneg _) (by dsimp [Bc, Bu]; positivity)
          _ = (Bc * BL) * torusModeWeight k := by ring
      have ht3 : |(1 / 2 : ℝ) *
          (∫ ω, (2 * measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) *
              branchingGeneratorPairing a D r K N (I τ ω) (X τ ω) (realTrigProd k) +
            branchingMartingaleQv D r K N (I τ ω) (X τ ω) (realTrigProd k)) ∂P)| ≤
          (C_N * BL + (1 / 2 : ℝ) * Bqv) * torusModeWeight k := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ))]
        calc (1 / 2 : ℝ) * _
            ≤ (1 / 2 : ℝ) * ((2 * C_N * BL + Bqv) * torusModeWeight k) :=
              mul_le_mul_of_nonneg_left hE2_bd (by positivity)
          _ = (C_N * BL + (1 / 2 : ℝ) * Bqv) * torusModeWeight k := by ring
      have h12 := (abs_sub _ _).trans (add_le_add ht1 ht2)
      refine (abs_add_le _ _).trans (by dsimp only [Btot]; linarith [h12, ht3])
    calc torusModeWeight k ^ (-s) * _
        ≤ torusModeWeight k ^ (-s) * (Btot * torusModeWeight k) :=
          mul_le_mul_of_nonneg_left hinner_bd (torusModeWeight_rpow_pos (-s) k).le
      _ = Btot * (torusModeWeight k ^ (-s) * torusModeWeight k) := by ring
      _ = Btot * torusModeWeight k ^ (-(s - 1)) := by rw [hw_split]
  have hg0_sum : Summable fun k : Fin d → ℤ ↦ g k t := by
    let B0 : ℝ := Bc + C_N
    refine Summable.of_norm_bounded
      ((summable_torusModeWeight_neg_rpow hs0).mul_left (2 * B0 ^ 2)) fun k ↦ ?_
    have hc : |cubeTrigCoeff (uK t) k| ≤ B0 := by
      have hc1 := abs_cubeTrigCoeff_le_of_bound huK_cont (le_max_left 0 Cu)
        (fun x ↦ (Real.norm_eq_abs _ ▸ hCu_bd (t, x) ⟨ht_cc, Set.mem_univ x⟩).trans
          (le_max_right 0 Cu)) k
      dsimp only [B0]; linarith
    have hm1 : |∫ ω, measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P| ≤ B0 := by
      have hm1_cn : |∫ ω, measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P| ≤ C_N := by
        calc |∫ ω, _ ∂P|
            ≤ ∫ ω, ‖measurePairing (realTrigProd k)
                (empiricalMeasure N (fun i : I t ω ↦ X t ω i))‖ ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Ω, C_N ∂P :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const C_N)
                (ae_of_all _ fun ω ↦ by
                  dsimp only
                  rw [Real.norm_eq_abs, measurePairing_def, ← cubeMeasureCoeff_def]
                  exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht_cc ω) (X t ω) k)
          _ = C_N := by rw [integral_const, probReal_univ, one_smul]
      exact hm1_cn.trans (le_add_of_nonneg_left (by dsimp [Bc, Bu]; positivity))
    have hm2 : |∫ ω, (measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P| ≤ B0 ^ 2 := by
      have hCN_le : C_N ≤ B0 := le_add_of_nonneg_left (by dsimp [Bc, Bu]; positivity)
      calc |∫ ω, _ ∂P|
          ≤ ∫ ω, ‖(measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2‖ ∂P :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Ω, B0 ^ 2 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (B0 ^ 2))
              (ae_of_all _ fun ω ↦ by
                dsimp only
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs,
                  measurePairing_def, ← cubeMeasureCoeff_def]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht_cc ω) (X t ω) k).trans
                    hCN_le) 2)
        _ = B0 ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have h1 : (cubeTrigCoeff (uK t) k) ^ 2 ≤ B0 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have h2 : |2 * cubeTrigCoeff (uK t) k *
        (∫ ω, measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P)| ≤ 2 * B0 ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hc hm1 (abs_nonneg _) (by dsimp [B0, Bc, Bu]; positivity)).trans_eq
          (sq B0).symm) zero_le_two
    have hsub := (abs_sub ((cubeTrigCoeff (uK t) k) ^ 2)
      (2 * cubeTrigCoeff (uK t) k *
        (∫ ω, measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P))).trans
      (add_le_add ((abs_of_nonneg (sq_nonneg _)).le.trans h1) h2)
    have hquad : |(cubeTrigCoeff (uK t) k) ^ 2 -
        2 * cubeTrigCoeff (uK t) k *
          (∫ ω, measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P) +
        (∫ ω, (measurePairing (realTrigProd k)
          (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)| ≤ 4 * B0 ^ 2 :=
      (abs_add_le _ _).trans (by linarith [hsub, hm2])
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (by positivity) (torusModeWeight_rpow_pos (-s) k)),
      mul_comm (2 * B0 ^ 2)]
    calc (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * _
        ≤ (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * (4 * B0 ^ 2) :=
          mul_le_mul_of_nonneg_left hquad
            (mul_nonneg (by positivity) (torusModeWeight_rpow_pos (-s) k).le)
      _ = torusModeWeight k ^ (-s) * (2 * B0 ^ 2) := by ring
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected
    ((summable_torusModeWeight_neg_rpow hs1).mul_left Btot)
    isOpen_Ioo isPreconnected_Ioo hg_deriv hg'_bd ht_in hg0_sum ht_in
  have hev_eq : expectedParticleSobErrEnergy N hs huK P I X =ᶠ[𝓝 t] fun τ ↦ ∑' k, g k τ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_in] with τ hτ
    exact expectedParticleSobErrEnergy_eq_tsum hN hs hCN huK hbd hcard (hsub_cc hτ)
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq htsum_deriv hev_eq) ?_
  -- Identify `∑' k, g' k t` with `∫ ω, (5-term spatial sum) ∂P` via Fubini (`Ψ`)
  have hg'_eq_int : ∀ k : Fin d → ℤ, g' k t = ∫ ω, Ψ k ω ∂P := fun k ↦ by
    have hm_int : Integrable (fun ω ↦
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) P :=
      Integrable.of_bound
        ((by simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
             exact measurable_cubeMeasureCoeff_particles (I t) (X t) (hI t ht_cc) (hX t ht_cc) k :
          Measurable _).aestronglyMeasurable)
        C_N (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, measurePairing_def, ← cubeMeasureCoeff_def]
          exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht_cc ω) (X t ω) k)
    have hL_int : Integrable (fun ω ↦
        branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) P :=
      Integrable.of_bound (hL_meas k).aestronglyMeasurable (BL * torusModeWeight k)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hL_bd t ht_cc ω k)
    have hmL_int : Integrable (fun ω ↦
        2 * measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
          branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) P :=
      Integrable.of_bound
        (((measurable_const.mul
          (by simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
              exact measurable_cubeMeasureCoeff_particles (I t) (X t)
                (hI t ht_cc) (hX t ht_cc) k)).mul
          (hL_meas k)).aestronglyMeasurable)
        ((2 * C_N * BL) * torusModeWeight k) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
          have hm_ω : |measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))| ≤ C_N := by
            rw [measurePairing_def, ← cubeMeasureCoeff_def]
            exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht_cc ω) (X t ω) k
          calc 2 * _
              ≤ 2 * (C_N * (BL * torusModeWeight k)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hm_ω (hL_bd t ht_cc ω k) (abs_nonneg _) hCN) zero_le_two
            _ = (2 * C_N * BL) * torusModeWeight k := by ring)
    have hqv_int : Integrable (fun ω ↦
        branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k)) P :=
      Integrable.of_bound (hqv_meas k).aestronglyMeasurable (Bqv * torusModeWeight k)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hqv_bd t ht_cc ω k)
    have hΨ_expand : Ψ k = fun ω ↦
        ((torusModeWeight k ^ (-s) * cubeTrigCoeff (uK t) k * dc_k k -
            torusModeWeight k ^ (-s) * dc_k k *
              measurePairing (realTrigProd k)
                (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) -
          torusModeWeight k ^ (-s) * cubeTrigCoeff (uK t) k *
            branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) +
        ((1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
          (2 * measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
              branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k) +
            branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k))) := by
      ext ω; dsimp only [Ψ]; ring
    have hiA : Integrable (fun ω ↦
        torusModeWeight k ^ (-s) * cubeTrigCoeff (uK t) k * dc_k k -
          torusModeWeight k ^ (-s) * dc_k k *
            measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) P :=
      (integrable_const _).sub (hm_int.const_mul _)
    have hiB : Integrable (fun ω ↦
        (torusModeWeight k ^ (-s) * cubeTrigCoeff (uK t) k * dc_k k -
          torusModeWeight k ^ (-s) * dc_k k *
            measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) -
        torusModeWeight k ^ (-s) * cubeTrigCoeff (uK t) k *
          branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k)) P :=
      hiA.sub (hL_int.const_mul _)
    have hiC : Integrable (fun ω ↦
        2 * measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
            branchingGeneratorPairing a D r K N (I t ω) (X t ω) (realTrigProd k) +
          branchingMartingaleQv D r K N (I t ω) (X t ω) (realTrigProd k)) P :=
      (hmL_int.add hqv_int).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    rw [hΨ_expand, integral_add hiB (hiC.const_mul _), integral_sub hiA (hL_int.const_mul _),
      integral_sub (integrable_const _) (hm_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    dsimp only [g', dc_k]
    ring
  simp_rw [hg'_eq_int]
  rw [integral_tsum_of_summable_integral_norm hΨ_int hΨ_sum_norm, funext hΨ_tsum_eq]

/-- **Proposition 2 (`prop:u_K_mu`, `main.tex:558-575`)**: For `s > d / 2 + 1`, `2q > d / 2 + s`,
`D > 0`, `T > 0`, `N ≥ 1`, `C^{2q}` bounded Lipschitz coefficients `a, r`, classical projected PDE
solution `u_K` (`IsProjectedADRSolution`, Eq. (20)), and continuous-time stochastic
branching-diffusion empirical process `(I, X)` (`IsBranchingDiffusionProcess`, Eq. (21)),
`𝔼[‖u_K(t) - μ^N(t)‖_{H^{-s}}^2] ≤ C_T (𝔼[‖u_K(0) - μ^N(0)‖_{H^{-s}}^2] + 1 / N)` on `[0, T]`. -/
theorem prop_u_K_mu {d K N q : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {C_lip C_rate C_u C_N B T : ℝ}
    (hT : 0 < T) (hN : 1 ≤ N)
    (hClip : 0 ≤ C_lip) (hCr : 0 ≤ C_rate) (hCu : 0 ≤ C_u) (hCN : 0 ≤ C_N) (hB : 0 ≤ B)
    (ha_smooth : ∀ j, ContDiff ℝ (2 * q) (fun y ↦ a y j))
    (hr_smooth : ContDiff ℝ (2 * q) r)
    (ha_bd : ∀ z j, |a z j| ≤ C_rate)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_lip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_rate)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_lip * |y - z|)
    (ha_deriv : ∀ j, ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i (fun z ↦ a z j) y| ≤ B)
    (hr_deriv : ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i r y| ≤ B)
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    (huK_inf : ∀ t ∈ Set.Icc 0 T, ∀ x, |uK t x| ≤ C_u)
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs a D r K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ)) :
    let M_a := smoothCubeProjMultiplierBound d q K (s - 1) C_N B
    let M_r := smoothCubeProjMultiplierBound d q K s C_N B
    let C_gron := prop31GronwallRate d K s D M_a M_r C_lip C_u
    let C_qv := prop31TrueQvRate d s D C_rate C_N
    let C_T := Real.exp (C_gron * T) * max 1 (2 * C_qv * T)
    ∀ t ∈ Set.Icc 0 T,
      2 * expectedParticleSobErrEnergy N hs huK P I X t ≤
        C_T * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) := by
  intro M_a M_r C_gron C_qv C_T t ht
  have ha_cont : ∀ j, Continuous fun y ↦ a y j := fun j ↦ (ha_smooth j).continuous
  have hr_cont : Continuous r := hr_smooth.continuous
  have hMa : 0 ≤ M_a := smoothCubeProjMultiplierBound_nonneg d q K (s - 1) C_N B hB
  have hMr : 0 ≤ M_r := smoothCubeProjMultiplierBound_nonneg d q K s C_N B hB
  have hC_gron : 0 ≤ C_gron := prop31GronwallRate_nonneg hD hMa hMr hClip hCu
  have hC_qv : 0 ≤ C_qv := prop31TrueQvRate_nonneg hD.le hCr hCN
  let E_exp := expectedParticleSobErrEnergy N hs huK P I X
  have hE_nonneg : ∀ τ ∈ Set.Icc 0 T, 0 ≤ E_exp τ := fun τ hτ ↦ by
    dsimp only [E_exp]
    rw [expectedParticleSobErrEnergy_def]
    simp only [hτ, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ sobErrEnergy_nonneg _
  have hE_cont : ContinuousOn E_exp (Set.Icc 0 T) :=
    continuousOn_expectedParticleSobErrEnergy hN hs hT hCN huK huK_c hbd hcard
  let g_src : ℝ → ℝ := fun _ ↦ C_qv / (N : ℝ)
  have hd_lin : ∀ τ ∈ Set.Ioo 0 T,
      ∃ dE : ℝ, HasDerivAt E_exp dE τ ∧ dE ≤ C_gron * E_exp τ + g_src τ := by
    intro τ hτ
    have hτ_cc := Set.Ioo_subset_Icc_self hτ
    obtain ⟨hR_int, hE_deriv⟩ := hasDerivAt_expectedParticleSobErrEnergy hN hs hCr hCN
      ha_cont hr_cont ha_bd hr_bd huK huK_c huKrhs_c hbd hcard hτ
    refine ⟨_, hE_deriv, ?_⟩
    have hE_int := integrable_particleSobErrEnergy hN hs hCN huK hbd hcard τ hτ_cc
    have hpt (ω : Ω) :
        (let μ := empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)
         let huK_τ := (((isProjectedADRSolution_def a D r K T uK).1 huK).1 τ hτ_cc).continuous
         let e := sobErrHi hs (uK τ) huK_τ μ
         let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
         prop31TermI1 e (concreteFluxDiff hs K ha_cont (uK τ) huK_τ μ) +
           prop31TermI2 D e +
           prop31TermI3 e_s (concreteReactDiff hs K hr_cont (uK τ) huK_τ μ) +
           prop31TrueTermI4 (d := d) s D N (I τ ω) +
           prop31TrueTermI5 s r K N (I τ ω) (X τ ω)) ≤
        C_gron * sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) + C_qv / (N : ℝ) := by
      have hsp := prop31_true_spatial_energy_bound_smooth hs hq hD hClip hCr hCu hCN hB hN
        ha_smooth hr_smooth ha_lip hr_lip hr_bd ha_deriv hr_deriv (uK τ)
        (((isProjectedADRSolution_def a D r K T uK).1 huK).1 τ hτ_cc).continuous
        (huK_inf τ hτ_cc) (I τ ω) (hcard τ hτ_cc ω) (X τ ω)
      dsimp only [C_gron, C_qv, M_a, M_r, ha_cont, hr_cont] at hsp ⊢
      rw [← toLower_sobErrHi_eq_particleSobErr N hs huK I X τ hτ_cc ω]
      exact hsp
    have hdom_int : Integrable
        (fun ω ↦ C_gron * sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) + C_qv / (N : ℝ))
        P :=
      ((hE_int.const_mul C_gron).add (integrable_const _)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    have hint_le := integral_mono hR_int hdom_int hpt
    rw [integral_add (hE_int.const_mul C_gron) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    have hE_eq : ∫ ω, sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) ∂P = E_exp τ := by
      dsimp only [E_exp]; rw [expectedParticleSobErrEnergy_def]; simp only [hτ_cc, ↓reduceDIte]
    rwa [hE_eq] at hint_le
  have hgron := gronwall_nonneg_bound hT hC_gron (hE_nonneg 0 (Set.left_mem_Icc.2 hT.le))
    hE_cont (continuousOn_const : ContinuousOn g_src (Set.Icc 0 T))
    (fun _ _ ↦ div_nonneg hC_qv (Nat.cast_nonneg N)) hd_lin t ht
  have hint_g : (∫ _τ in (0 : ℝ)..t, g_src _τ) = (C_qv / (N : ℝ)) * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  rw [hint_g] at hgron
  have hqt : (C_qv / (N : ℝ)) * t ≤ (C_qv / (N : ℝ)) * T :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h2_le : 2 * E_exp t ≤
      Real.exp (C_gron * T) * (2 * E_exp 0 + (2 * C_qv * T) * (1 / (N : ℝ))) := by
    calc 2 * E_exp t
        ≤ 2 * (Real.exp (C_gron * T) * (E_exp 0 + (C_qv / (N : ℝ)) * T)) :=
          mul_le_mul_of_nonneg_left
            (hgron.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqt) (Real.exp_pos _).le))
            zero_le_two
      _ = Real.exp (C_gron * T) * (2 * E_exp 0 + (2 * C_qv * T) * (1 / (N : ℝ))) := by ring
  refine h2_le.trans ?_
  dsimp [C_T]
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : 2 * E_exp 0 ≤ max 1 (2 * C_qv * T) * (2 * E_exp 0) :=
    le_mul_of_one_le_left (mul_nonneg zero_le_two (hE_nonneg 0 (Set.left_mem_Icc.2 hT.le)))
      (le_max_left 1 _)
  have h2 : (2 * C_qv * T) * (1 / (N : ℝ)) ≤ max 1 (2 * C_qv * T) * (1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
  linarith

/-- **$K$-Uniform Linear Non-Conservative Specialization of Proposition 2 (`main.tex:558-575`)**:
when `a ≡ a₀` and `r ≡ r₀` (including non-conservative `r₀ ≠ 0`), the convergence prefactor `C_T`
is completely independent of the Fourier truncation cutoff `K`. -/
theorem prop_u_K_mu_linear_uniform {d K N : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (a₀ : Fin d → ℝ) {D : ℝ} (hD : 0 < D) (r₀ : ℝ)
    {C_N T : ℝ} (hT : 0 < T) (hN : 1 ≤ N) (hCN : 0 ≤ C_N)
    {uK : ℝ → Torus2Pi d → ℝ}
    (huK : IsProjectedADRSolution (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK)
    (huK_c : ContinuousOn (fun p : ℝ × Torus2Pi d ↦ uK p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (huKrhs_c : ContinuousOn
      (fun p : ℝ × Torus2Pi d ↦ projectedADRRhs (fun _ ↦ a₀) D (fun _ ↦ r₀) K (uK p.1) p.2)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess (fun _ ↦ a₀) D (fun _ ↦ r₀) K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ)) :
    let M_a := ∑ j : Fin d, |a₀ j|
    let C_gron0 := prop31GronwallRate d 0 s D M_a |r₀| 0 0
    let C_qv0 := prop31TrueQvRate d s D |r₀| C_N
    let C_T := Real.exp (C_gron0 * T) * max 1 (2 * C_qv0 * T)
    ∀ t ∈ Set.Icc 0 T,
      2 * expectedParticleSobErrEnergy N hs huK P I X t ≤
        C_T * (2 * expectedParticleSobErrEnergy N hs huK P I X 0 + 1 / (N : ℝ)) := by
  intro M_a C_gron0 C_qv0 C_T t ht
  let C_rate : ℝ := max M_a |r₀|
  have hMa : 0 ≤ M_a := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCr : 0 ≤ C_rate := le_trans hMa (le_max_left _ _)
  have ha_bd : ∀ _z : ℝ, ∀ j : Fin d, |a₀ j| ≤ C_rate := fun _ j ↦
    (Finset.single_le_sum (f := fun i : Fin d ↦ |a₀ i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (le_max_left _ _)
  have hr_bd : ∀ _z : ℝ, |r₀| ≤ C_rate := fun _ ↦ le_max_right _ _
  have hC_gron0 : 0 ≤ C_gron0 :=
    prop31GronwallRate_nonneg hD hMa (abs_nonneg r₀) le_rfl le_rfl
  have hC_qv0 : 0 ≤ C_qv0 := prop31TrueQvRate_nonneg hD.le (abs_nonneg r₀) hCN
  let E_exp := expectedParticleSobErrEnergy N hs huK P I X
  have hE_nonneg : ∀ τ ∈ Set.Icc 0 T, 0 ≤ E_exp τ := fun τ hτ ↦ by
    dsimp only [E_exp]
    rw [expectedParticleSobErrEnergy_def]
    simp only [hτ, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ sobErrEnergy_nonneg _
  have hE_cont : ContinuousOn E_exp (Set.Icc 0 T) :=
    continuousOn_expectedParticleSobErrEnergy hN hs hT hCN huK huK_c hbd hcard
  let g_src : ℝ → ℝ := fun _ ↦ C_qv0 / (N : ℝ)
  have hd_lin : ∀ τ ∈ Set.Ioo 0 T,
      ∃ dE : ℝ, HasDerivAt E_exp dE τ ∧ dE ≤ C_gron0 * E_exp τ + g_src τ := by
    intro τ hτ
    have hτ_cc := Set.Ioo_subset_Icc_self hτ
    obtain ⟨hR_int, hE_deriv⟩ := hasDerivAt_expectedParticleSobErrEnergy
      (a := fun _ ↦ a₀) (r := fun _ ↦ r₀) hN hs hCr hCN
      (fun _ ↦ continuous_const) continuous_const ha_bd hr_bd huK huK_c huKrhs_c hbd hcard hτ
    refine ⟨_, hE_deriv, ?_⟩
    have hE_int := integrable_particleSobErrEnergy hN hs hCN huK hbd hcard τ hτ_cc
    have hpt (ω : Ω) :
        (let μ := empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)
         let huK_τ :=
           (((isProjectedADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK).1 huK).1
             τ hτ_cc).continuous
         let e := sobErrHi hs (uK τ) huK_τ μ
         let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
         prop31TermI1 e
             (concreteFluxDiff hs K (a := fun _ ↦ a₀) (fun _ ↦ continuous_const) (uK τ) huK_τ μ) +
           prop31TermI2 D e +
           prop31TermI3 e_s
             (concreteReactDiff hs K (r := fun _ ↦ r₀) continuous_const (uK τ) huK_τ μ) +
           prop31TrueTermI4 (d := d) s D N (I τ ω) +
           prop31TrueTermI5 s (fun _ ↦ r₀) K N (I τ ω) (X τ ω)) ≤
        C_gron0 * sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) + C_qv0 / (N : ℝ) := by
      have hsp := prop31_true_spatial_energy_bound_constCoeff (K := K) hs a₀ hD r₀ hCN hN
        (uK τ) (((isProjectedADRSolution_def (fun _ ↦ a₀) D (fun _ ↦ r₀) K T uK).1 huK).1
          τ hτ_cc).continuous
        (I τ ω) (hcard τ hτ_cc ω) (X τ ω)
      dsimp only [C_gron0, C_qv0, M_a] at hsp ⊢
      rw [← toLower_sobErrHi_eq_particleSobErr N hs huK I X τ hτ_cc ω]
      exact hsp
    have hdom_int : Integrable
        (fun ω ↦ C_gron0 * sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) + C_qv0 / (N : ℝ))
        P :=
      ((hE_int.const_mul C_gron0).add (integrable_const _)).congr
        (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply])
    have hint_le := integral_mono hR_int hdom_int hpt
    rw [integral_add (hE_int.const_mul C_gron0) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint_le
    have hE_eq : ∫ ω, sobErrEnergy (particleSobErr N hs huK I X τ hτ_cc ω) ∂P = E_exp τ := by
      dsimp only [E_exp]; rw [expectedParticleSobErrEnergy_def]; simp only [hτ_cc, ↓reduceDIte]
    rwa [hE_eq] at hint_le
  have hgron := gronwall_nonneg_bound hT hC_gron0 (hE_nonneg 0 (Set.left_mem_Icc.2 hT.le))
    hE_cont (continuousOn_const : ContinuousOn g_src (Set.Icc 0 T))
    (fun _ _ ↦ div_nonneg hC_qv0 (Nat.cast_nonneg N)) hd_lin t ht
  have hint_g : (∫ _τ in (0 : ℝ)..t, g_src _τ) = (C_qv0 / (N : ℝ)) * t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  rw [hint_g] at hgron
  have hqt : (C_qv0 / (N : ℝ)) * t ≤ (C_qv0 / (N : ℝ)) * T :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h2_le : 2 * E_exp t ≤
      Real.exp (C_gron0 * T) * (2 * E_exp 0 + (2 * C_qv0 * T) * (1 / (N : ℝ))) := by
    calc 2 * E_exp t
        ≤ 2 * (Real.exp (C_gron0 * T) * (E_exp 0 + (C_qv0 / (N : ℝ)) * T)) :=
          mul_le_mul_of_nonneg_left
            (hgron.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqt) (Real.exp_pos _).le))
            zero_le_two
      _ = Real.exp (C_gron0 * T) * (2 * E_exp 0 + (2 * C_qv0 * T) * (1 / (N : ℝ))) := by ring
  refine h2_le.trans ?_
  dsimp [C_T]
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : 2 * E_exp 0 ≤ max 1 (2 * C_qv0 * T) * (2 * E_exp 0) :=
    le_mul_of_one_le_left (mul_nonneg zero_le_two (hE_nonneg 0 (Set.left_mem_Icc.2 hT.le)))
      (le_max_left 1 _)
  have h2 : (2 * C_qv0 * T) * (1 / (N : ℝ)) ≤ max 1 (2 * C_qv0 * T) * (1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
  linarith

end ParticleConvergenceProofs

end Papers.arxiv_2510_27615
