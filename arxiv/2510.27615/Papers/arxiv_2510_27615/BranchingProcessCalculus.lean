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

public import Papers.arxiv_2510_27615.ErrorEstimates

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Section 3 Distributional Flux/Reaction Functionals, Weak Process & Initial Sampling

Provides the concrete Sobolev duality functionals, continuous-time branching-diffusion moment
evolution predicate (Eq. (21)), and i.i.d. initial Monte Carlo $H^{-s}(\mathbb{T}^d)$ sampling
bound (`main.tex:1027-1028`) for `arXiv:2510.27615v3`, proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Concrete Distributional Flux & Reaction Differences (`sobErrHi`, `concreteFluxDiff`,
   `concreteReactDiff`)**: Realizes $u_K - \mu^N \in H^{-(s-1)}$,
   $a(\mathcal{P}_K \mu^N)\mu^N - a(\mathcal{P}_K u_K)u_K \in H^{-(s-1)}$, and
   $r(\mathcal{P}_K u_K)u_K - r(\mathcal{P}_K \mu^N)\mu^N \in H^{-s}$ directly without external
   bridge parameters, proving their exact $C^{2q}$ multiplier pairing decompositions.
2. **Continuous-Time Branching-Diffusion Process (`IsBranchingDiffusionProcess`, Eq. (21))**:
   Formalizes the compensated empirical-measure martingale/Dynkin moment problem against all smooth
   periodic test functions $f \in C^2(\mathbb{T}^d)$.
3. **Initial i.i.d. Monte Carlo Sampling Bound (`expected_sobErrEnergy_iid_le`,
   `main.tex:1027-1028`)**: Proves $\mathbb{E}[E_K(0)] \le \frac{C_s}{N}$ with
   $C_s = \frac{1}{2}(\mathrm{agmonConst}\;d\;s)^2$ for $N$ pairwise-independent particles sampled
   from a probability density $u_0$ on $\mathbb{T}^d$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

/-! ### 1. Weighted Finite-Measure Embeddings & Concrete Flux/Reaction Functionals -/

section ConcreteFluxAndReaction

private theorem integrable_sum_finset_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_add := (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h_add.congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hat])

private theorem integral_sum_finset_loc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_head := hg a (Finset.mem_insert_self a t)
    have h_tail : ∀ i ∈ t, Integrable (g i) P := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add h_head (integrable_sum_finset_loc t h_tail), ih h_tail]

/-- Half-squared $H^{-s}(\mathbb{T}^d)$ error energy `E_K = (1 / 2) ‖e_s‖_{H^{-s}}^2`
(`main.tex:566`). -/
def sobErrEnergy {d : ℕ} {s : ℝ} (e_s : TorusFracSobolev d (-s)) : ℝ :=
  (1 / 2 : ℝ) * ‖e_s‖ ^ 2

/-- Definitional unfolding of `sobErrEnergy`. -/
@[simp, grind =] theorem sobErrEnergy_def {d : ℕ} {s : ℝ} (e_s : TorusFracSobolev d (-s)) :
    sobErrEnergy e_s = (1 / 2 : ℝ) * ‖e_s‖ ^ 2 := by rfl

/-- Nonnegativity of `sobErrEnergy`. -/
theorem sobErrEnergy_nonneg {d : ℕ} {s : ℝ} (e_s : TorusFracSobolev d (-s)) :
    0 ≤ sobErrEnergy e_s := by
  rw [sobErrEnergy_def]; positivity

/-- Doubling identity `2 * sobErrEnergy e_s = ‖e_s‖ ^ 2`. -/
theorem two_mul_sobErrEnergy {d : ℕ} {s : ℝ} (e_s : TorusFracSobolev d (-s)) :
    2 * sobErrEnergy e_s = ‖e_s‖ ^ 2 := by
  rw [sobErrEnergy_def]; ring

/-- Embeds a continuous-density-weighted finite measure `g · μ` on `Torus2Pi d` into
`TorusFracSobolev d (-σ)` when `σ > d / 2`. -/
def weightedMeasureToFracSobolev {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (g : Torus2Pi d → ℝ) (hg : Continuous g)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] : TorusFracSobolev d (-σ) where
  coeff k := ∫ x : Torus2Pi d, g x * realTrigProd k x ∂μ
  summable_sq := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    let M : ℝ := max 0 C
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-σ) k).le (sq_nonneg _))
      (fun k ↦ ?_)
      ((summable_torusModeWeight_neg_rpow hσ).mul_left ((M * μ.real Set.univ) ^ 2))
    have habs : |∫ x : Torus2Pi d, g x * realTrigProd k x ∂μ| ≤ M * μ.real Set.univ := by
      calc |∫ x : Torus2Pi d, g x * realTrigProd k x ∂μ|
          ≤ ∫ x : Torus2Pi d, ‖g x * realTrigProd k x‖ ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Torus2Pi d, M ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const M) (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hgx : |g x| ≤ M := (by simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x) :
              |g x| ≤ C).trans (le_max_right 0 C)
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x)).trans hgx
        _ = M * μ.real Set.univ := by simp [mul_comm]
    have hsq : (∫ x : Torus2Pi d, g x * realTrigProd k x ∂μ) ^ 2 ≤ (M * μ.real Set.univ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsq (torusModeWeight_rpow_pos (-σ) k).le

/-- Modewise Fourier coefficients of `weightedMeasureToFracSobolev`. -/
@[simp, grind =] theorem weightedMeasureToFracSobolev_coeff {d : ℕ} {σ : ℝ}
    (hσ : (d : ℝ) / 2 < σ) (g : Torus2Pi d → ℝ) (hg : Continuous g)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (k : Fin d → ℤ) :
    (weightedMeasureToFracSobolev hσ g hg μ).coeff k =
      ∫ x : Torus2Pi d, g x * realTrigProd k x ∂μ := by rfl

/-- Duality pairing with `weightedMeasureToFracSobolev hσ g hg μ` equals `∫ (eval ψ) * g ∂μ`. -/
theorem fracSobolevPairing_weightedMeasure_eq_integral {d : ℕ} {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (g : Torus2Pi d → ℝ) (hg : Continuous g)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (ψ : TorusFracSobolev d σ) :
    fracSobolevPairing (weightedMeasureToFracSobolev hσ g hg μ) ψ =
      ∫ x : Torus2Pi d, fracSobolevEval ψ x * g x ∂μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max 0 C
  have hint_fn : ∀ k : Fin d → ℤ,
      Integrable (fun x : Torus2Pi d ↦ ψ.coeff k * (g x * realTrigProd k x)) μ := fun k ↦
    (continuous_const.mul (hg.mul (continuous_realTrigProd k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_tsum : Summable fun k : Fin d → ℤ ↦
      ∫ x : Torus2Pi d, ‖ψ.coeff k * (g x * realTrigProd k x)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_abs_coeff_of_lt hσ ψ).mul_right (M * μ.real Set.univ))
    calc ∫ x : Torus2Pi d, ‖ψ.coeff k * (g x * realTrigProd k x)‖ ∂μ
        ≤ ∫ _ : Torus2Pi d, |ψ.coeff k| * M ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hgx : |g x| ≤ M := (by simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x) :
            |g x| ≤ C).trans (le_max_right 0 C)
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x)).trans hgx)
            (abs_nonneg _)
      _ = |ψ.coeff k| * (M * μ.real Set.univ) := by
          rw [integral_const, smul_eq_mul]; ring
  have hfun : (fun x : Torus2Pi d ↦ fracSobolevEval ψ x * g x) =
      fun x ↦ ∑' k : Fin d → ℤ, ψ.coeff k * (g x * realTrigProd k x) := by
    ext x
    rw [fracSobolevEval_def, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by ring
  rw [fracSobolevPairing_eq_tsum, hfun, ← integral_tsum_of_summable_integral_norm hint_fn hint_tsum]
  exact tsum_congr fun k ↦ by
    rw [weightedMeasureToFracSobolev_coeff, integral_const_mul, mul_comm]

/-- Concrete higher-index error `uK - μ` in `TorusFracSobolev d (-(s - 1))` when `s > d / 2 + 1`. -/
def sobErrHi {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] : TorusFracSobolev d (-(s - 1)) :=
  l2ToFracSobolev_neg (by linarith : (d : ℝ) / 2 < s - 1) (memLp_two_cont_torus huK) -
    measureToFracSobolev (by linarith : (d : ℝ) / 2 < s - 1) μ

/-- Modewise Fourier coefficients of `sobErrHi`. -/
@[simp, grind =] theorem sobErrHi_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (k : Fin d → ℤ) :
    (sobErrHi hs uK huK μ).coeff k = cubeTrigCoeff uK k - cubeMeasureCoeff μ k := by
  simp [sobErrHi]

/-- Lowering `sobErrHi` from `H^{-(s-1)}` to `H^{-s}` recovers `uK - μ` in `H^{-s}`. -/
theorem toLower_sobErrHi {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] :
    TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) (sobErrHi hs uK huK μ) =
      l2ToFracSobolev_neg (by linarith : (d : ℝ) / 2 < s) (memLp_two_cont_torus huK) -
        measureToFracSobolev (by linarith : (d : ℝ) / 2 < s) μ := by
  ext k
  simp [sobErrHi]

/-- Concrete $H^{-(s-1)}(\mathbb{T}^d)$ advection flux difference
`a_j(𝒫_K μ) μ - a_j(𝒫_K u_K) u_K` in Eq. (23) (`main.tex:588`). -/
def concreteFluxDiff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (K : ℕ)
    {a : ℝ → Fin d → ℝ} (ha : ∀ j, Continuous fun y ↦ a y j)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (j : Fin d) :
    TorusFracSobolev d (-(s - 1)) :=
  weightedMeasureToFracSobolev (by linarith : (d : ℝ) / 2 < s - 1)
    (fun x ↦ a (cubeProjMeasure K μ x) j) ((ha j).comp (continuous_cubeProjMeasure K μ)) μ -
  l2ToFracSobolev_neg (by linarith : (d : ℝ) / 2 < s - 1)
    (memLp_two_cont_torus (show Continuous fun x ↦ a (cubeProjFun K uK x) j * uK x from
      ((ha j).comp (continuous_cubeProjFun K uK)).mul huK))

/-- Concrete $H^{-s}(\mathbb{T}^d)$ reaction difference
`r(𝒫_K u_K) u_K - r(𝒫_K μ) μ` in Eq. (23) (`main.tex:590`). -/
def concreteReactDiff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (K : ℕ)
    {r : ℝ → ℝ} (hr : Continuous r)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] : TorusFracSobolev d (-s) :=
  l2ToFracSobolev_neg (by linarith : (d : ℝ) / 2 < s)
    (memLp_two_cont_torus (show Continuous fun x ↦ r (cubeProjFun K uK x) * uK x from
      (hr.comp (continuous_cubeProjFun K uK)).mul huK)) -
  weightedMeasureToFracSobolev (by linarith : (d : ℝ) / 2 < s)
    (fun x ↦ r (cubeProjMeasure K μ x)) (hr.comp (continuous_cubeProjMeasure K μ)) μ

/-- Modewise Fourier coefficients of `concreteFluxDiff`. -/
@[simp, grind =] theorem concreteFluxDiff_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (K : ℕ)
    {a : ℝ → Fin d → ℝ} (ha : ∀ j, Continuous fun y ↦ a y j)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (j : Fin d) (k : Fin d → ℤ) :
    (concreteFluxDiff hs K ha uK huK μ j).coeff k =
      (∫ x : Torus2Pi d, a (cubeProjMeasure K μ x) j * realTrigProd k x ∂μ) -
        cubeTrigCoeff (fun x ↦ a (cubeProjFun K uK x) j * uK x) k := by
  simp [concreteFluxDiff]

/-- Modewise Fourier coefficients of `concreteReactDiff`. -/
@[simp, grind =] theorem concreteReactDiff_coeff {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (K : ℕ)
    {r : ℝ → ℝ} (hr : Continuous r)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (k : Fin d → ℤ) :
    (concreteReactDiff hs K hr uK huK μ).coeff k =
      cubeTrigCoeff (fun x ↦ r (cubeProjFun K uK x) * uK x) k -
        ∫ x : Torus2Pi d, r (cubeProjMeasure K μ x) * realTrigProd k x ∂μ := by
  simp [concreteReactDiff]

private theorem l2ToFracSobolev_of_nonpos_eq_neg {d : ℕ} {σ : ℝ}
    (hσ : -σ ≤ 0) (hs : (d : ℝ) / 2 < σ)
    {g : Torus2Pi d → ℝ} (hg : MemLp g 2 (torusMeasure d)) :
    l2ToFracSobolev_of_nonpos hσ hg = l2ToFracSobolev_neg hs hg := by
  ext k
  rw [l2ToFracSobolev_of_nonpos_coeff, l2ToFracSobolev_neg_coeff]

/-- Exact duality decomposition of `concreteFluxDiff` into `I₁₁ + I₁₂` (`main.tex:598-607`)
using the concrete smooth multiplier `mulSmoothFracSobolev` when `a_j ∈ C^{2q}(ℝ)`. -/
theorem fracSobolevPairing_concreteFluxDiff_smooth {d K q : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    {a : ℝ → Fin d → ℝ} (ha_smooth : ∀ j, ContDiff ℝ (2 * q) (fun y ↦ a y j))
    (ha_cont : ∀ j, Continuous fun y ↦ a y j)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ]
    (j : Fin d) (ψ : TorusFracSobolev d (s - 1)) :
    fracSobolevPairing (concreteFluxDiff hs K ha_cont uK huK μ j) ψ =
      -fracSobolevPairing (sobErrHi hs uK huK μ)
        (mulSmoothFracSobolev
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : 0 ≤ s - 1)
          (torusContDiff_comp (ha_smooth j)
            (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ))
          (by linarith : (d : ℝ) / 2 + (s - 1) < 2 * (q : ℝ)) ψ) +
      fracSobolevPairing
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -(s - 1) ≤ 0)
          (memLp_two_cont_torus ((((ha_cont j).comp (continuous_cubeProjMeasure K μ)).sub
            ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK))) ψ := by
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1_nonneg : 0 ≤ s - 1 := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have hq1 : (d : ℝ) / 2 + (s - 1) < 2 * (q : ℝ) := by linarith
  rw [concreteFluxDiff, fracSobolevPairing_sub_left,
    fracSobolevPairing_weightedMeasure_eq_integral hs1 _ _ μ ψ,
    fracSobolevPairing_l2_eq_integral hs1 _ ψ,
    sobErrHi, fracSobolevPairing_l2_sub_measure_eq_integral hs1 _ μ _,
    l2ToFracSobolev_of_nonpos_eq_neg _ hs1, fracSobolevPairing_l2_eq_integral hs1 _ ψ,
    fracSobolevEval_mulSmoothFracSobolev hs1_nonneg hs1 _ hq1 ψ]
  dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply]
  have hψ_cont : Continuous (fracSobolevEval ψ) := continuous_fracSobolevEval hs1 ψ
  have hint1 : Integrable (fun x : Torus2Pi d ↦
      a (cubeProjMeasure K μ x) j * fracSobolevEval ψ x * uK x) (torusMeasure d) :=
    (((ha_cont j).comp (continuous_cubeProjMeasure K μ)).mul hψ_cont |>.mul
      huK).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun x : Torus2Pi d ↦
      fracSobolevEval ψ x * ((a (cubeProjMeasure K μ x) j - a (cubeProjFun K uK x) j) * uK x))
      (torusMeasure d) :=
    (hψ_cont.mul ((((ha_cont j).comp (continuous_cubeProjMeasure K μ)).sub
      ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul
      huK)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff : (∫ x : Torus2Pi d,
        a (cubeProjMeasure K μ x) j * fracSobolevEval ψ x * uK x ∂torusMeasure d) -
      (∫ x : Torus2Pi d,
        fracSobolevEval ψ x * ((a (cubeProjMeasure K μ x) j - a (cubeProjFun K uK x) j) * uK x)
          ∂torusMeasure d) =
      ∫ x : Torus2Pi d,
        fracSobolevEval ψ x * (a (cubeProjFun K uK x) j * uK x) ∂torusMeasure d := by
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hmu : ∫ x : Torus2Pi d, a (cubeProjMeasure K μ x) j * fracSobolevEval ψ x ∂μ =
      ∫ x : Torus2Pi d, fracSobolevEval ψ x * a (cubeProjMeasure K μ x) j ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  linarith [hdiff, hmu]

/-- Exact duality decomposition of `concreteReactDiff` (`main.tex:648-656`) using the concrete
smooth multiplier `mulSmoothFracSobolev` when `r ∈ C^{2q}(ℝ)`. -/
theorem fracSobolevPairing_concreteReactDiff_smooth {d K q : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ (2 * q) r) (hr_cont : Continuous r)
    (uK : Torus2Pi d → ℝ) (huK : Continuous uK)
    (μ : Measure (Torus2Pi d)) [IsFiniteMeasure μ] (ψ : TorusFracSobolev d s) :
    fracSobolevPairing (concreteReactDiff hs K hr_cont uK huK μ) ψ =
      fracSobolevPairing
        (TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) (sobErrHi hs uK huK μ))
        (mulSmoothFracSobolev
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : 0 ≤ s)
          (torusContDiff_comp hr_smooth
            (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)) hq ψ) +
      fracSobolevPairing
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
          (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
            (hr_cont.comp (continuous_cubeProjMeasure K μ))).mul huK))) ψ := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs_nonneg : 0 ≤ s := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  rw [concreteReactDiff, fracSobolevPairing_sub_left,
    fracSobolevPairing_l2_eq_integral hs0 _ ψ,
    fracSobolevPairing_weightedMeasure_eq_integral hs0 _ _ μ ψ,
    toLower_sobErrHi, fracSobolevPairing_l2_sub_measure_eq_integral hs0 _ μ _,
    l2ToFracSobolev_of_nonpos_eq_neg _ hs0, fracSobolevPairing_l2_eq_integral hs0 _ ψ,
    fracSobolevEval_mulSmoothFracSobolev hs_nonneg hs0 _ hq ψ]
  dsimp only [Function.comp_def, Pi.mul_apply, Pi.sub_apply]
  have hψ_cont : Continuous (fracSobolevEval ψ) := continuous_fracSobolevEval hs0 ψ
  have hint1 : Integrable (fun x : Torus2Pi d ↦
      r (cubeProjMeasure K μ x) * fracSobolevEval ψ x * uK x) (torusMeasure d) :=
    ((hr_cont.comp (continuous_cubeProjMeasure K μ)).mul hψ_cont |>.mul
      huK).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (fun x : Torus2Pi d ↦
      fracSobolevEval ψ x * ((r (cubeProjFun K uK x) - r (cubeProjMeasure K μ x)) * uK x))
      (torusMeasure d) :=
    (hψ_cont.mul (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
      (hr_cont.comp (continuous_cubeProjMeasure K μ))).mul
      huK)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum : (∫ x : Torus2Pi d,
        r (cubeProjMeasure K μ x) * fracSobolevEval ψ x * uK x ∂torusMeasure d) +
      (∫ x : Torus2Pi d,
        fracSobolevEval ψ x * ((r (cubeProjFun K uK x) - r (cubeProjMeasure K μ x)) * uK x)
          ∂torusMeasure d) =
      ∫ x : Torus2Pi d, fracSobolevEval ψ x * (r (cubeProjFun K uK x) * uK x) ∂torusMeasure d := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hmu : ∫ x : Torus2Pi d, r (cubeProjMeasure K μ x) * fracSobolevEval ψ x ∂μ =
      ∫ x : Torus2Pi d, fracSobolevEval ψ x * r (cubeProjMeasure K μ x) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  linarith [hsum, hmu]

end ConcreteFluxAndReaction

/-! ### 2. Continuous-Time Branching-Diffusion Process (Eq. (21)) -/

section BranchingDiffusionProcess

/-- Drift/generator action `ℒ_K(μ^N)(f)` of the continuous-time stochastic branching-diffusion
empirical measure `μ^N` on a `C^2(𝕋^d)` test function `f` in Eq. (21) (`main.tex:535-540`):
`-⟨∇f, a(𝒫_K μ^N) μ^N⟩ + D ⟨Δf, μ^N⟩ + ⟨f, r(𝒫_K μ^N) μ^N⟩`. -/
def branchingGeneratorPairing {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) (f : Torus2Pi d → ℝ) : ℝ :=
  let μ := empiricalMeasure N (fun i : I₀ ↦ X₀ i);
  -(measurePairing (fun x ↦ ∑ j : Fin d, torusGrad f x j * a (cubeProjMeasure K μ x) j) μ) +
    D * measurePairing (torusLaplacian f) μ +
    measurePairing (fun x ↦ f x * r (cubeProjMeasure K μ x)) μ

/-- Definitional unfolding of `branchingGeneratorPairing`. -/
theorem branchingGeneratorPairing_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) (f : Torus2Pi d → ℝ) :
    branchingGeneratorPairing a D r K N I₀ X₀ f =
      let μ := empiricalMeasure N (fun i : I₀ ↦ X₀ i);
      -(measurePairing (fun x ↦ ∑ j : Fin d, torusGrad f x j * a (cubeProjMeasure K μ x) j) μ) +
        D * measurePairing (torusLaplacian f) μ +
        measurePairing (fun x ↦ f x * r (cubeProjMeasure K μ x)) μ := by rfl

/-- Predictable quadratic-variation rate `q_K(f)` of the compensated Brownian + birth/death
martingale part of `⟨f, μ^N(t)⟩` in Eq. (21) (`main.tex:541-547`; see `README.md`
`## Formalization Notes` Item 2):
`(2 D / N^2) ∑_{i ∈ I₀} |∇f(X_i)|^2 + (1 / N^2) ∑_{i ∈ I₀} f(X_i)^2 |r(𝒫_K μ^N(X_i))|`. -/
def branchingMartingaleQv {d : ℕ} (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) (f : Torus2Pi d → ℝ) : ℝ :=
  let μ := empiricalMeasure N (fun i : I₀ ↦ X₀ i);
  (2 * D / (N : ℝ) ^ 2) * (∑ i ∈ I₀, ∑ j : Fin d, (torusGrad f (X₀ i) j) ^ 2) +
    (1 / (N : ℝ) ^ 2) * ∑ i ∈ I₀, (f (X₀ i)) ^ 2 * |r (cubeProjMeasure K μ (X₀ i))|

/-- Definitional unfolding of `branchingMartingaleQv`. -/
theorem branchingMartingaleQv_def {d : ℕ} (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) (f : Torus2Pi d → ℝ) :
    branchingMartingaleQv D r K N I₀ X₀ f =
      let μ := empiricalMeasure N (fun i : I₀ ↦ X₀ i);
      (2 * D / (N : ℝ) ^ 2) * (∑ i ∈ I₀, ∑ j : Fin d, (torusGrad f (X₀ i) j) ^ 2) +
        (1 / (N : ℝ) ^ 2) * ∑ i ∈ I₀, (f (X₀ i)) ^ 2 * |r (cubeProjMeasure K μ (X₀ i))| := by rfl

/-- Continuous-time stochastic branching-diffusion empirical particle process `(I, X)` on `[0, T]`
solving the compensated weak/martingale evolution of Eq. (21) (`main.tex:532-555`) against
all smooth periodic test functions `f ∈ C^2(𝕋^d)`. -/
def IsBranchingDiffusionProcess {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    (T : ℝ) {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ i : ι, MeasurableSet {ω | i ∈ I t ω}) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ i : ι, Measurable fun ω ↦ X t ω i) ∧
  (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f →
    ContinuousOn
      (fun t ↦ ∫ ω, measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P)
      (Set.Icc 0 T) ∧
    ContinuousOn
      (fun t ↦ ∫ ω, (measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)
      (Set.Icc 0 T)) ∧
  (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f → ∀ t ∈ Set.Ioo 0 T,
    HasDerivAt
      (fun τ ↦ ∫ ω, measurePairing f (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P)
      (∫ ω, branchingGeneratorPairing a D r K N (I t ω) (X t ω) f ∂P) t) ∧
  (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f → ∀ t ∈ Set.Ioo 0 T,
    HasDerivAt
      (fun τ ↦ ∫ ω, (measurePairing f (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i))) ^ 2 ∂P)
      (∫ ω, (2 * measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
          branchingGeneratorPairing a D r K N (I t ω) (X t ω) f +
        branchingMartingaleQv D r K N (I t ω) (X t ω) f) ∂P) t)

/-- Definitional unfolding of `IsBranchingDiffusionProcess`. -/
theorem isBranchingDiffusionProcess_def {d : ℕ} (a : ℝ → Fin d → ℝ) (D : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    (T : ℝ) {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) :
    IsBranchingDiffusionProcess a D r K N T P I X ↔
      (∀ t ∈ Set.Icc 0 T, ∀ i : ι, MeasurableSet {ω | i ∈ I t ω}) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : ι, Measurable fun ω ↦ X t ω i) ∧
      (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f →
        ContinuousOn
          (fun t ↦ ∫ ω, measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P)
          (Set.Icc 0 T) ∧
        ContinuousOn
          (fun t ↦ ∫ ω, (measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)
          (Set.Icc 0 T)) ∧
      (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f → ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt
          (fun τ ↦ ∫ ω, measurePairing f (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i)) ∂P)
          (∫ ω, branchingGeneratorPairing a D r K N (I t ω) (X t ω) f ∂P) t) ∧
      (∀ f : Torus2Pi d → ℝ, TorusContDiff 2 f → ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt
          (fun τ ↦ ∫ ω, (measurePairing f (empiricalMeasure N (fun i : I τ ω ↦ X τ ω i))) ^ 2 ∂P)
          (∫ ω, (2 * measurePairing f (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) *
              branchingGeneratorPairing a D r K N (I t ω) (X t ω) f +
            branchingMartingaleQv D r K N (I t ω) (X t ω) f) ∂P) t) := by rfl

/-- Measurability of random finite sums `ω ↦ ∑ i ∈ I₀ ω, H ω (X₀ ω i)` over a countable particle
index type `ι`. -/
theorem measurable_finsetSum_particles {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (I₀ : Ω → Finset ι) (X₀ : Ω → ι → Torus2Pi d)
    (hI : ∀ i : ι, MeasurableSet {ω | i ∈ I₀ ω})
    (hX : ∀ i : ι, Measurable fun ω ↦ X₀ ω i)
    {H : Ω → Torus2Pi d → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable fun ω ↦ ∑ i ∈ I₀ ω, H ω (X₀ ω i) := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
    let dec : ℕ → Option ι := fun m ↦
      if h : ∃ i : ι, enc i = m then some (Classical.choose h) else none
    let partSum : ℕ → Ω → ℝ := fun M ω ↦
      ∑ m ∈ Finset.range M, match dec m with
        | none => 0
        | some i => Set.indicator {ω' | i ∈ I₀ ω'} (fun ω' ↦ H ω' (X₀ ω' i)) ω
    have hmeas_part : ∀ M : ℕ, Measurable (partSum M) := fun M ↦ by
      refine Finset.measurable_sum (Finset.range M) fun m _ ↦ ?_
      cases hdec : dec m with
      | none => simp
      | some i =>
        have hHi : Measurable fun ω' ↦ H ω' (X₀ ω' i) :=
          hH.comp (measurable_id.prodMk (hX i))
        exact hHi.indicator (hI i)
    refine measurable_of_tendsto_metrizable hmeas_part (tendsto_pi_nhds.2 fun ω ↦ ?_)
    have hev : ∀ᶠ M in atTop, partSum M ω = ∑ i ∈ I₀ ω, H ω (X₀ ω i) := by
      refine eventually_atTop.2 ⟨(I₀ ω).sup fun i ↦ enc i + 1, fun M hM ↦ ?_⟩
      have hterm : ∀ m ∈ Finset.range M,
          (match dec m with
            | none => (0 : ℝ)
            | some i => Set.indicator {ω' | i ∈ I₀ ω'} (fun ω' ↦ H ω' (X₀ ω' i)) ω) =
          ∑ i ∈ (I₀ ω).filter (fun i ↦ enc i = m), H ω (X₀ ω i) := by
        intro m _
        by_cases hex : ∃ i : ι, enc i = m
        · have hdec_eq : dec m = some (Classical.choose hex) := by simp [dec, hex]
          rw [hdec_eq]
          dsimp only
          set i₀ := Classical.choose hex
          have hi₀_eq : enc i₀ = m := Classical.choose_spec hex
          by_cases hi_mem : i₀ ∈ I₀ ω
          · have hfilt : (I₀ ω).filter (fun i ↦ enc i = m) = {i₀} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun ⟨_, hj⟩ ↦ henc (hj.trans hi₀_eq.symm),
                fun hj ↦ ⟨hj ▸ hi_mem, hj ▸ hi₀_eq⟩⟩
            have hind : Set.indicator {ω' | i₀ ∈ I₀ ω'} (fun ω' ↦ H ω' (X₀ ω' i₀)) ω =
                H ω (X₀ ω i₀) :=
              Set.indicator_of_mem (show ω ∈ {ω' | i₀ ∈ I₀ ω'} from hi_mem) _
            rw [hfilt, Finset.sum_singleton, hind]
          · have hfilt : (I₀ ω).filter (fun i ↦ enc i = m) = ∅ := by
              ext j
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hj_mem hj_eq
              exact hi_mem (henc (hj_eq.trans hi₀_eq.symm) ▸ hj_mem)
            have hind : Set.indicator {ω' | i₀ ∈ I₀ ω'} (fun ω' ↦ H ω' (X₀ ω' i₀)) ω = 0 :=
              Set.indicator_of_notMem (show ω ∉ {ω' | i₀ ∈ I₀ ω'} from hi_mem) _
            rw [hfilt, Finset.sum_empty, hind]
        · have hdec_eq : dec m = none := by simp [dec, hex]
          rw [hdec_eq]
          dsimp only
          have hfilt : (I₀ ω).filter (fun i ↦ enc i = m) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hj_eq
            exact hex ⟨j, hj_eq⟩
          rw [hfilt, Finset.sum_empty]
      dsimp only [partSum]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ⟨enc i, ?_, hi, rfl⟩⟩
        have hsup : enc i + 1 ≤ (I₀ ω).sup (fun j ↦ enc j + 1) :=
          Finset.le_sup (f := fun j ↦ enc j + 1) hi
        omega
      · intro m₁ _ m₂ _ hne_m
        change Disjoint ((I₀ ω).filter fun x ↦ enc x = m₁) ((I₀ ω).filter fun x ↦ enc x = m₂)
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter] at hj1 hj2
        exact hne_m (hj1.2.symm.trans hj2.2)
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · rw [not_nonempty_iff] at hne
    have h0 : (fun ω ↦ ∑ i ∈ I₀ ω, H ω (X₀ ω i)) = fun _ ↦ 0 := by
      ext ω
      have hemp : I₀ ω = ∅ := Finset.eq_empty_of_isEmpty (I₀ ω)
      rw [hemp, Finset.sum_empty]
    rw [h0]
    exact measurable_const

/-- Evaluation of `measurePairing` against `empiricalMeasure N (fun i : I₀ ↦ X₀ i)` as an explicit
`Finset.sum` over `I₀`. -/
theorem measurePairing_empiricalMeasure_finset {d : ℕ} (N : ℕ) {ι : Type*}
    (I₀ : Finset ι) (X₀ : ι → Torus2Pi d) {g : Torus2Pi d → ℝ} (hg : Measurable g) :
    measurePairing g (empiricalMeasure N (fun i : I₀ ↦ X₀ i)) =
      (N : ℝ)⁻¹ * ∑ i ∈ I₀, g (X₀ i) := by
  rw [measurePairing_empiricalMeasure_of_measurable N (fun i : I₀ ↦ X₀ i) hg]
  congr 1
  exact Finset.sum_coe_sort I₀ (fun i ↦ g (X₀ i))

end BranchingDiffusionProcess

/-! ### 3. Initial i.i.d. Monte Carlo $H^{-s}(\mathbb{T}^d)$ Sampling Bound
(`main.tex:1027-1028`) -/

section InitialSamplingBound

/-- Probability measure `u₀(x) dx` on `Torus2Pi d` induced by a continuous nonnegative density `u₀`
with unit integral (`main.tex:250-254, 1027-1028`). -/
def initDensityMeasure {d : ℕ} (u₀ : Torus2Pi d → ℝ) : Measure (Torus2Pi d) :=
  (torusMeasure d).withDensity fun x ↦ ENNReal.ofReal (u₀ x)

/-- `initDensityMeasure u₀` is a probability measure whenever `u₀ ≥ 0` is continuous and integrates
to `1` on `Torus2Pi d`. -/
theorem isProbabilityMeasure_initDensityMeasure {d : ℕ} {u₀ : Torus2Pi d → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mass : ∫ x : Torus2Pi d, u₀ x ∂torusMeasure d = 1) :
    IsProbabilityMeasure (initDensityMeasure u₀) := by
  refine ⟨?_⟩
  rw [initDensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hu₀_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ hu₀_nonneg),
    hu₀_mass, ENNReal.ofReal_one]

/-- Integration against `initDensityMeasure u₀` equals integration against `u₀ * g` on
`torusMeasure d`. -/
theorem integral_initDensityMeasure {d : ℕ} {u₀ : Torus2Pi d → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x) (g : Torus2Pi d → ℝ) :
    ∫ x : Torus2Pi d, g x ∂initDensityMeasure u₀ =
      ∫ x : Torus2Pi d, u₀ x * g x ∂torusMeasure d := by
  rw [initDensityMeasure, integral_withDensity_eq_integral_toReal_smul
    hu₀_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hu₀_nonneg x), smul_eq_mul]

/-- **Exact i.i.d. Initial Sampling $H^{-s}(\mathbb{T}^d)$ Mean-Square Identity**: for `N ≥ 1`
pairwise-independent particles `X₀ : Ω → Fin N → Torus2Pi d` each distributed according to
`initDensityMeasure u₀`,
`𝔼[‖u₀ - μ^N_0‖_{H^{-s}}^2] = ((agmonConst d s)^2 - ‖u₀‖_{H^{-s}}^2) / N`. -/
theorem expected_sobErr_sq_iid_eq {d N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u₀ : Torus2Pi d → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mass : ∫ x : Torus2Pi d, u₀ x ∂torusMeasure d = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → Fin N → Torus2Pi d}
    (hlaw : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) (initDensityMeasure u₀) P)
    (hindep : Pairwise fun i l : Fin N ↦ IndepFun (fun ω ↦ X₀ ω i) (fun ω ↦ X₀ ω l) P) :
    let u₀_sob := l2ToFracSobolev_neg hs (memLp_two_cont_torus hu₀_cont)
    ∫ ω, ‖u₀_sob - measureToFracSobolev hs (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))‖ ^ 2 ∂P =
      ((agmonConst d s) ^ 2 - ‖u₀_sob‖ ^ 2) / (N : ℝ) := by
  intro u₀_sob
  have : IsProbabilityMeasure (initDensityMeasure u₀) :=
    isProbabilityMeasure_initDensityMeasure hu₀_cont hu₀_nonneg hu₀_mass
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ X₀ ω i) P := fun i ↦ (hlaw i).aemeasurable
  have hcoeff_sub : ∀ (k : Fin d → ℤ) (ω : Ω),
      (u₀_sob - measureToFracSobolev hs
        (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))).coeff k =
      cubeTrigCoeff u₀ k -
        cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k := fun k ω ↦ by
    rw [TorusFracSobolev.sub_coeff, l2ToFracSobolev_neg_coeff, measureToFracSobolev_coeff]
  have hmode_var : ∀ k : Fin d → ℤ,
      ∫ ω, (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2 ∂P =
        ((N : ℝ)⁻¹) * ((∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂initDensityMeasure u₀) -
          (cubeTrigCoeff u₀ k) ^ 2) := by
    intro k
    set c_k := cubeTrigCoeff u₀ k
    let Y : Fin N → Ω → ℝ := fun i ω ↦ realTrigProd k (X₀ ω i) - c_k
    have hY_meas : ∀ i : Fin N, AEStronglyMeasurable (Y i) P := fun i ↦
      ((continuous_realTrigProd k).aestronglyMeasurable.comp_aemeasurable (hX_meas i)).sub
        aestronglyMeasurable_const
    have hY_bd : ∀ i : Fin N, ∀ ω : Ω, |Y i ω| ≤ 1 + |c_k| := fun _ _ ↦
      (abs_sub _ _).trans (add_le_add (abs_realTrigProd_le_one k _) le_rfl)
    have hcomp1 : ∀ i : Fin N, ∫ ω, realTrigProd k (X₀ ω i) ∂P = c_k := fun i ↦ by
      have hc := (hlaw i).integral_comp (continuous_realTrigProd k).aestronglyMeasurable
      dsimp only [Function.comp_def] at hc
      rw [hc, integral_initDensityMeasure hu₀_cont hu₀_nonneg, ← cubeTrigCoeff_def]
    have hcomp2 : ∀ i : Fin N, ∫ ω, (realTrigProd k (X₀ ω i)) ^ 2 ∂P =
        ∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂(initDensityMeasure u₀) := fun i ↦ by
      have hc := (hlaw i).integral_comp ((continuous_realTrigProd k).pow 2).aestronglyMeasurable
      simpa only [Function.comp_def, Pi.pow_apply] using hc
    have hY_mean : ∀ i : Fin N, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
      have h1 : Integrable (fun ω ↦ realTrigProd k (X₀ ω i)) P :=
        Integrable.of_bound ((continuous_realTrigProd k).aestronglyMeasurable.comp_aemeasurable
          (hX_meas i)) 1
          (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_realTrigProd_le_one k _)
      dsimp only [Y]
      rw [integral_sub h1 (integrable_const c_k), hcomp1 i, integral_const, probReal_univ,
        one_smul, sub_self]
    have hY_var : ∀ i : Fin N, ∫ ω, (Y i ω) ^ 2 ∂P =
        (∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂(initDensityMeasure u₀)) - c_k ^ 2 := fun i ↦ by
      have h1 : Integrable (fun ω ↦ (realTrigProd k (X₀ ω i)) ^ 2) P :=
        Integrable.of_bound
          (((continuous_realTrigProd k).pow 2).aestronglyMeasurable.comp_aemeasurable
            (hX_meas i)) 1
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one k _))
      have h2 : Integrable (fun ω ↦ 2 * c_k * realTrigProd k (X₀ ω i)) P :=
        (Integrable.of_bound ((continuous_realTrigProd k).aestronglyMeasurable.comp_aemeasurable
          (hX_meas i)) 1
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs]; exact abs_realTrigProd_le_one k _)).const_mul (2 * c_k)
      have hexp_pt : (fun ω ↦ (Y i ω) ^ 2) = fun ω ↦
          ((realTrigProd k (X₀ ω i)) ^ 2 - 2 * c_k * realTrigProd k (X₀ ω i)) + c_k ^ 2 := by
        ext ω; dsimp only [Y]; ring
      have h12 : Integrable
          (fun ω ↦ (realTrigProd k (X₀ ω i)) ^ 2 - 2 * c_k * realTrigProd k (X₀ ω i)) P :=
        h1.sub h2
      rw [hexp_pt, integral_add h12 (integrable_const (c_k ^ 2)), integral_sub h1 h2,
        integral_const_mul, integral_const, probReal_univ, one_smul, hcomp2 i, hcomp1 i]
      ring
    have hY_orth : ∀ i : Fin N, ∀ l ∈ Finset.univ.erase i, ∫ ω, Y i ω * Y l ω ∂P = 0 := by
      intro i l hl
      have hne : i ≠ l := (Finset.mem_erase.1 hl).1.symm
      have hiY : IndepFun (Y i) (Y l) P :=
        (hindep hne).comp ((continuous_realTrigProd k).measurable.sub measurable_const)
          ((continuous_realTrigProd k).measurable.sub measurable_const)
      simpa only [Pi.mul_apply, hY_mean i, zero_mul] using
        hiY.integral_mul_eq_mul_integral (hY_meas i) (hY_meas l)
    have hcoeff_eq : ∀ ω : Ω,
        (c_k - cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, Y i ω) ^ 2 := by
      intro ω
      rw [cubeMeasureCoeff_def, ← measurePairing_def,
        measurePairing_empiricalMeasure_of_measurable N _ (continuous_realTrigProd k).measurable]
      have hsum_Y : ∑ i : Fin N, Y i ω =
          (∑ i : Fin N, realTrigProd k (X₀ ω i)) - (N : ℝ) * c_k := by
        simp [Y, Finset.sum_sub_distrib]
      have hsub : c_k - (N : ℝ)⁻¹ * ∑ i : Fin N, realTrigProd k (X₀ ω i) =
          -((N : ℝ)⁻¹ * ∑ i : Fin N, Y i ω) := by
        rw [hsum_Y]; field_simp [hN_pos.ne']; ring
      rw [hsub, neg_sq, mul_pow]
    simp_rw [hcoeff_eq, integral_const_mul]
    have hsq_sum : (fun ω : Ω ↦ (∑ i : Fin N, Y i ω) ^ 2) =
        fun ω ↦ (∑ i : Fin N, (Y i ω) ^ 2) +
          ∑ i : Fin N, ∑ l ∈ Finset.univ.erase i, Y i ω * Y l ω := by
      ext ω
      have hsplit : ∀ i : Fin N, Y i ω * (∑ l : Fin N, Y l ω) =
          (Y i ω) ^ 2 + ∑ l ∈ Finset.univ.erase i, Y i ω * Y l ω := fun i ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun l ↦ Y i ω * Y l ω)
          (Finset.mem_univ i), sq]
      rw [sq, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
    have hYi2_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ω ↦ (Y i ω) ^ 2) P := fun i _ ↦
      Integrable.of_bound ((hY_meas i).pow 2) ((1 + |c_k|) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd i ω) 2)
    have hYil_int : ∀ i l : Fin N, Integrable (fun ω ↦ Y i ω * Y l ω) P := fun i l ↦
      Integrable.of_bound ((hY_meas i).mul (hY_meas l)) ((1 + |c_k|) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul (hY_bd i ω) (hY_bd l ω) (abs_nonneg _) (by positivity))
    rw [hsq_sum, integral_add (integrable_sum_finset_loc Finset.univ hYi2_int)
      (integrable_sum_finset_loc Finset.univ fun i _ ↦
        integrable_sum_finset_loc (Finset.univ.erase i) fun l _ ↦ hYil_int i l),
      integral_sum_finset_loc Finset.univ hYi2_int,
      integral_sum_finset_loc Finset.univ fun i _ ↦
        integrable_sum_finset_loc (Finset.univ.erase i) fun l _ ↦ hYil_int i l]
    have hoff_zero : (∑ i : Fin N, ∫ ω, (∑ l ∈ Finset.univ.erase i, Y i ω * Y l ω) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_sum_finset_loc (Finset.univ.erase i) fun l _ ↦ hYil_int i l]
      exact Finset.sum_eq_zero fun l hl ↦ hY_orth i l hl
    rw [hoff_zero, add_zero]
    simp_rw [hY_var]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hfn_int : ∀ k : Fin d → ℤ,
      Integrable (fun ω ↦ torusModeWeight k ^ (-s) *
        (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2) P := by
    intro k
    have hsum_int : Integrable
        (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin N)), realTrigProd k (X₀ ω i)) P :=
      integrable_sum_finset_loc Finset.univ fun i _ ↦
        Integrable.of_bound ((continuous_realTrigProd k).aestronglyMeasurable.comp_aemeasurable
          (hX_meas i)) 1
          (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_realTrigProd_le_one k _)
    have hc_meas : AEStronglyMeasurable (fun ω ↦
        (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2) P := by
      have h1 : (fun ω ↦ (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2) =
          fun ω ↦ (cubeTrigCoeff u₀ k -
            (N : ℝ)⁻¹ * ∑ i ∈ (Finset.univ : Finset (Fin N)), realTrigProd k (X₀ ω i)) ^ 2 := by
        ext ω
        rw [cubeMeasureCoeff_def, ← measurePairing_def,
          measurePairing_empiricalMeasure_of_measurable N _ (continuous_realTrigProd k).measurable]
      rw [h1]
      exact (aestronglyMeasurable_const.sub
        (hsum_int.aestronglyMeasurable.const_mul (N : ℝ)⁻¹)).pow 2
    refine Integrable.of_bound (hc_meas.const_mul (torusModeWeight k ^ (-s)))
      (torusModeWeight k ^ (-s) * (|cubeTrigCoeff u₀ k| + 1) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k),
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (torusModeWeight_rpow_pos (-s) k).le
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hmc : |cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k| ≤ 1 := by
      refine (abs_cubeMeasureCoeff_le_one_mul _ k).trans ?_
      rw [empiricalMeasure_real_univ, Fintype.card_fin, inv_mul_cancel₀ hN_pos.ne']
    exact (abs_sub _ _).trans (add_le_add le_rfl hmc)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hu₀_cont.continuousOn
  let C_u0 : ℝ := (max 0 M₀ * (2 * Real.pi) ^ d + 1) ^ 2
  have htsum_int : Summable fun k : Fin d → ℤ ↦
      ∫ ω, ‖torusModeWeight k ^ (-s) *
        (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((summable_torusModeWeight_neg_rpow hs).mul_right C_u0)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (torusModeWeight k ^ (-s) * C_u0)) (ae_of_all _ fun ω ↦ ?_)).trans_eq
      (by simp)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k),
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (torusModeWeight_rpow_pos (-s) k).le
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 : |cubeTrigCoeff u₀ k| ≤ max 0 M₀ * (2 * Real.pi) ^ d := by
      rw [cubeTrigCoeff_def]
      calc |∫ x : Torus2Pi d, u₀ x * realTrigProd k x ∂torusMeasure d|
          ≤ ∫ x : Torus2Pi d, ‖u₀ x * realTrigProd k x‖ ∂torusMeasure d :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Torus2Pi d, max 0 M₀ ∂torusMeasure d :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ by
                dsimp only; rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_of_le_one_right (abs_nonneg _)
                  (abs_realTrigProd_le_one k x)).trans
                  ((by simpa only [Real.norm_eq_abs] using hM₀ x (Set.mem_univ x) :
                    |u₀ x| ≤ M₀).trans (le_max_right 0 M₀)))
        _ = max 0 M₀ * (2 * Real.pi) ^ d := by
            rw [integral_const, smul_eq_mul, Measure.real, torusMeasure_univ,
              ENNReal.toReal_ofReal (by positivity), mul_comm]
    have h2 : |cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k| ≤ 1 := by
      refine (abs_cubeMeasureCoeff_le_one_mul _ k).trans ?_
      rw [empiricalMeasure_real_univ, Fintype.card_fin, inv_mul_cancel₀ hN_pos.ne']
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hlhs_eq : (∫ ω, ‖u₀_sob - measureToFracSobolev hs
        (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))‖ ^ 2 ∂P) =
      ∫ ω, (∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) *
        (cubeTrigCoeff u₀ k -
          cubeMeasureCoeff (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i)) k) ^ 2) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [TorusFracSobolev.norm_sq_eq_tsum]
    simp_rw [hcoeff_sub]
  rw [hlhs_eq, ← integral_tsum_of_summable_integral_norm hfn_int htsum_int]
  simp_rw [integral_const_mul, hmode_var]
  have h1_sum : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (-s) *
        ∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂(initDensityMeasure u₀))
      ((agmonConst d s) ^ 2) := by
    have hpt : ∀ x : Torus2Pi d,
        (∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2) =
          (agmonConst d s) ^ 2 := fun x ↦ by
      rw [agmonConst_def, Real.sq_sqrt (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ (torusModeWeight_rpow_pos (-s) k).le))]
      exact (hasSum_torusModeWeight_neg_rpow_mul_realTrigProd_sq hs x).tsum_eq
    have hfn_i : ∀ k : Fin d → ℤ,
        Integrable (fun x : Torus2Pi d ↦ torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2)
          (initDensityMeasure u₀) := fun k ↦
      Integrable.of_bound (continuous_const.mul
        ((continuous_realTrigProd k).pow 2)).aestronglyMeasurable
        (torusModeWeight k ^ (-s)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k),
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (torusModeWeight_rpow_pos (-s) k).le
            (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one k x)))
    have hts_i : Summable (fun k : Fin d → ℤ ↦
        ∫ x : Torus2Pi d, ‖torusModeWeight k ^ (-s) * (realTrigProd k x) ^ 2‖
          ∂(initDensityMeasure u₀)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (summable_torusModeWeight_neg_rpow hs)
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (torusModeWeight k ^ (-s))) (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (torusModeWeight_rpow_pos (-s) k),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (torusModeWeight_rpow_pos (-s) k).le
        (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one k x))
    have hsum_s : Summable (fun k : Fin d → ℤ ↦
        torusModeWeight k ^ (-s) *
          ∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂(initDensityMeasure u₀)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le
          (integral_nonneg fun _ ↦ sq_nonneg _))
        (fun k ↦ ?_) (summable_torusModeWeight_neg_rpow hs)
      rw [← integral_const_mul]
      refine (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le (sq_nonneg _))
        (integrable_const (torusModeWeight k ^ (-s)))
        (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
      exact mul_le_of_le_one_right (torusModeWeight_rpow_pos (-s) k).le
        (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_realTrigProd_le_one k x))
    convert hsum_s.hasSum using 1
    simp_rw [← integral_const_mul]
    rw [integral_tsum_of_summable_integral_norm hfn_i hts_i]
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  have h2_sum : HasSum (fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s) * (cubeTrigCoeff u₀ k) ^ 2)
      (‖u₀_sob‖ ^ 2) :=
    (TorusFracSobolev.hasSum_norm_sq u₀_sob).congr_fun fun k ↦ by
      dsimp only [u₀_sob]; rw [l2ToFracSobolev_neg_coeff]
  have hcomb_sum : HasSum (fun k : Fin d → ℤ ↦
      torusModeWeight k ^ (-s) * ((N : ℝ)⁻¹ *
        ((∫ x : Torus2Pi d, (realTrigProd k x) ^ 2 ∂initDensityMeasure u₀) -
          (cubeTrigCoeff u₀ k) ^ 2)))
      (((agmonConst d s) ^ 2 - ‖u₀_sob‖ ^ 2) / (N : ℝ)) := by
    have hsub := (h1_sum.sub h2_sum).mul_left (N : ℝ)⁻¹
    rw [show (N : ℝ)⁻¹ * ((agmonConst d s) ^ 2 - ‖u₀_sob‖ ^ 2) =
      ((agmonConst d s) ^ 2 - ‖u₀_sob‖ ^ 2) / (N : ℝ) by ring] at hsub
    exact hsub.congr_fun fun k ↦ by ring
  exact hcomb_sum.tsum_eq

/-- **Initial i.i.d. Monte Carlo $H^{-s}(\mathbb{T}^d)$ Sampling Bound (`main.tex:1027-1028`)**:
for `N ≥ 1` pairwise-independent initial particles sampled from probability density `u₀`,
`𝔼[E_K(0)] ≤ ((agmonConst d s)^2 / 2) / N`. -/
theorem expected_sobErrEnergy_iid_le {d N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {u₀ : Torus2Pi d → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nonneg : ∀ x, 0 ≤ u₀ x)
    (hu₀_mass : ∫ x : Torus2Pi d, u₀ x ∂torusMeasure d = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → Fin N → Torus2Pi d}
    (hlaw : ∀ i : Fin N, HasLaw (fun ω ↦ X₀ ω i) (initDensityMeasure u₀) P)
    (hindep : Pairwise fun i l : Fin N ↦ IndepFun (fun ω ↦ X₀ ω i) (fun ω ↦ X₀ ω l) P) :
    ∫ ω, sobErrEnergy (l2ToFracSobolev_neg hs (memLp_two_cont_torus hu₀_cont) -
        measureToFracSobolev hs (empiricalMeasure N (fun i : Fin N ↦ X₀ ω i))) ∂P ≤
      ((agmonConst d s) ^ 2 / 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  simp_rw [sobErrEnergy_def]
  rw [integral_const_mul, expected_sobErr_sq_iid_eq hN hs hu₀_cont hu₀_nonneg hu₀_mass hlaw hindep]
  have hsub : (agmonConst d s) ^ 2 -
      ‖l2ToFracSobolev_neg hs (memLp_two_cont_torus hu₀_cont)‖ ^ 2 ≤ (agmonConst d s) ^ 2 :=
    sub_le_self _ (sq_nonneg _)
  calc (1 / 2 : ℝ) * (((agmonConst d s) ^ 2 -
          ‖l2ToFracSobolev_neg hs (memLp_two_cont_torus hu₀_cont)‖ ^ 2) / (N : ℝ))
      ≤ (1 / 2 : ℝ) * ((agmonConst d s) ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hN_pos.le) (by positivity)
    _ = ((agmonConst d s) ^ 2 / 2) / (N : ℝ) := by ring

end InitialSamplingBound

end Papers.arxiv_2510_27615
