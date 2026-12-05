module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08924.ProcessMixing
public import Papers.arxiv_2509_08924.ContractionDecay

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Increment Mixing and Superpolynomial/Exponential Contraction Expectation Decay

Formalizes the discrete unit-step propagator increment processes $\{\varphi_{n, n+1}\}_{n \in
\mathbb{N}_0}$ and $\{\varphi_{m-1, m}\}_{m \in \mathbb{Z}}$, strict sub-$\sigma$-algebra
measurability of discrete propagator block products, the submultiplicative $\rho$-mixing covariance
inequality, superpolynomial decay under $\rho$-, $\psi$-, and $\varphi$-mixing, exponential decay
under independent increments, and continuous-time extensions from Subsection 4.2 of Pathirana and
Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».DynamicalPropagator.unitIncrementProcess`,
  `DynamicalPropagator.intIncrementProcess`,
  `DynamicalPropagator.unitIncrementProcess_eq_intIncrementProcess_succ`,
  `DynamicalPropagator.iIndepFun_unitIncrementProcess_of_intIncrementProcess`
* `Papers.«arxiv-2509.08924».DynamicalPropagator.integral_contractionCoeff_add_three_le`,
  `DynamicalPropagator.integral_contractionCoeff_add_le_mul_of_iIndepFun`
* `Papers.«arxiv-2509.08924».DynamicalPropagator.exists_integral_contractionCoeff_le_div_pow`,
  `DynamicalPropagator.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing`
* `Papers.«arxiv-2509.08924».DynamicalPropagator.exists_integral_contractionCoeff_le_exp`,
  `DynamicalPropagator.exists_integral_contractionCoeff_le_exp_sub`

## Source correspondence

Subsection 4.2 of `Sections/4_mixing.tex`:
`\label{lemma:C_decay_in_poly}`, `\label{lemma:expectation_discrete}`, and Equations 4.18–4.20.

-/

public section

open Filter Function MeasureTheory Metric Set Topology PaperLib
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_08924

section IncrementProcesses

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

/-- Discrete unit-step propagator increment process $n \mapsto \varphi_{n, n+1}^\omega$ indexed by
$n \in \mathbb{N}$. -/
def DynamicalPropagator.unitIncrementProcess (prop : DynamicalPropagator env D) (n : ℕ) (ω : Ω) :
    SuperOp D := prop.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω
lemma DynamicalPropagator.unitIncrementProcess_def (prop : DynamicalPropagator env D) (n : ℕ) :
    prop.unitIncrementProcess n = prop.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) := by rfl
@[simp] lemma DynamicalPropagator.unitIncrementProcess_apply (prop : DynamicalPropagator env D)
    (n : ℕ) (ω : Ω) :
    prop.unitIncrementProcess n ω = prop.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω := by rfl
@[fun_prop] lemma DynamicalPropagator.measurable_unitIncrementProcess
    (prop : DynamicalPropagator env D) (n : ℕ) : Measurable (prop.unitIncrementProcess n) :=
  prop.measurable_φ (by exact_mod_cast Nat.le_succ n)

/-- Bi-infinite discrete unit-step propagator increment process
$m \mapsto \varphi_{m - 1, m}^\omega$ indexed by $m \in \mathbb{Z}$. -/
def DynamicalPropagator.intIncrementProcess (prop : DynamicalPropagator env D) (m : ℤ) (ω : Ω) :
    SuperOp D := prop.φ ((m : ℝ) - 1) (m : ℝ) ω
lemma DynamicalPropagator.intIncrementProcess_def (prop : DynamicalPropagator env D) (m : ℤ) :
    prop.intIncrementProcess m = prop.φ ((m : ℝ) - 1) (m : ℝ) := by rfl
@[simp] lemma DynamicalPropagator.intIncrementProcess_apply (prop : DynamicalPropagator env D)
    (m : ℤ) (ω : Ω) : prop.intIncrementProcess m ω = prop.φ ((m : ℝ) - 1) (m : ℝ) ω := by rfl
@[fun_prop] lemma DynamicalPropagator.measurable_intIncrementProcess
    (prop : DynamicalPropagator env D) (m : ℤ) : Measurable (prop.intIncrementProcess m) :=
  prop.measurable_φ (by linarith)

/-- Index shift identity identifying $\varphi_{n, n+1}$ for $n \in \mathbb{N}$ with
$\varphi_{m-1, m}$ at $m = n + 1 \in \mathbb{Z}$. -/
lemma DynamicalPropagator.unitIncrementProcess_eq_intIncrementProcess_succ
    (prop : DynamicalPropagator env D) (n : ℕ) :
    prop.unitIncrementProcess n = prop.intIncrementProcess ((n : ℤ) + 1) := by
  ext ω; simp only [unitIncrementProcess_apply, intIncrementProcess_apply]
  rw [show (((n : ℤ) + 1 : ℤ) : ℝ) - 1 = (n : ℝ) by push_cast; ring,
    show (((n : ℤ) + 1 : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]

/-- Joint independence of the $\mathbb{Z}$-indexed increments $\{\varphi_{m-1, m}\}_{m \in
\mathbb{Z}}$ implies joint independence of the $\mathbb{N}$-indexed increments
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
lemma DynamicalPropagator.iIndepFun_unitIncrementProcess_of_intIncrementProcess
    (prop : DynamicalPropagator env D)
    (hindep : ProbabilityTheory.iIndepFun prop.intIncrementProcess env.ℙ) :
    ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ := by
  rw [funext prop.unitIncrementProcess_eq_intIncrementProcess_succ]
  exact hindep.precomp fun _ _ hmn ↦ by omega

end IncrementProcesses

section BlockProductsAndCovariance

private lemma continuous_superOp_comp (D : ℕ) :
    Continuous (fun p : SuperOp D × SuperOp D ↦ p.1.comp p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨φ₀, ψ₀⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : SuperOp D × SuperOp D ↦ ‖p.1 - φ₀‖) (𝓝 (φ₀, ψ₀)) (𝓝 0) := by
    simpa using ((continuousAt_fst (p := (φ₀, ψ₀))).sub (continuousAt_const (y := φ₀))).norm.tendsto
  have h2 : Tendsto (fun p : SuperOp D × SuperOp D ↦ ‖p.2 - ψ₀‖) (𝓝 (φ₀, ψ₀)) (𝓝 0) := by
    simpa using ((continuousAt_snd (p := (φ₀, ψ₀))).sub (continuousAt_const (y := ψ₀))).norm.tendsto
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (by simpa using ((h1.mul h2).add (h1.mul_const ‖ψ₀‖)).add (h2.const_mul ‖φ₀‖))
  rw [show p.1.comp p.2 - φ₀.comp ψ₀ =
    (p.1 - φ₀).comp (p.2 - ψ₀) + (p.1 - φ₀).comp ψ₀ + φ₀.comp (p.2 - ψ₀) by
    ext X; simp [SuperOp.map_sub]]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (SuperOp.norm_comp_le _ _) (SuperOp.norm_comp_le _ _)))
    (SuperOp.norm_comp_le _ _))

private def blockComp {Ω : Type*} {D : ℕ} (X : ℕ → Ω → SuperOp D) (a : ℕ) : ℕ → Ω → SuperOp D
  | 0, _ => SuperOp.id D
  | k + 1, ω => (X (a + k) ω).comp (blockComp X a k ω)

private lemma measurable_blockComp_of_mem_Ico {Ω : Type*} {D : ℕ} (m : MeasurableSpace Ω)
    (X : ℕ → Ω → SuperOp D) (a k : ℕ)
    (hX : ∀ j : ℕ, a ≤ j → j < a + k → Measurable[m] (X j)) :
    Measurable[m] (blockComp X a k) := by
  induction k with
  | zero => exact @measurable_const _ _ _ m (SuperOp.id D)
  | succ k ih =>
    exact (continuous_superOp_comp D).measurable.comp
      ((hX (a + k) (by omega) (by omega)).prodMk (ih fun j hj1 _ ↦ hX j hj1 (by omega)))

private lemma measurable_blockComp_natPastSigma {Ω : Type*} {D : ℕ}
    (X : ℕ → Ω → SuperOp D) {r : ℕ} (hr : 1 ≤ r) :
    Measurable[ProbabilityTheory.natPastSigma X (r - 1)] (blockComp X 0 r) :=
  measurable_blockComp_of_mem_Ico (ProbabilityTheory.natPastSigma X (r - 1)) X 0 r
    fun _ _ hj2 ↦ ProbabilityTheory.measurable_natPastSigma_of_le X (by omega)

private lemma measurable_blockComp_natFutureSigma {Ω : Type*} {D : ℕ}
    (X : ℕ → Ω → SuperOp D) (b k : ℕ) :
    Measurable[ProbabilityTheory.natFutureSigma X b] (blockComp X b k) :=
  measurable_blockComp_of_mem_Ico (ProbabilityTheory.natFutureSigma X b) X b k fun _ hj1 _ ↦
    ProbabilityTheory.measurable_natFutureSigma_of_le X hj1

private def coordProj {D : ℕ} (S : Finset ℕ) (j : ℕ) (f : S → SuperOp D) : SuperOp D :=
  if hj : j ∈ S then f ⟨j, hj⟩ else SuperOp.id D

private lemma blockComp_coordProj_eq {Ω : Type*} {D : ℕ} (X : ℕ → Ω → SuperOp D)
    (S : Finset ℕ) (a k : ℕ) (hS : ∀ j : ℕ, a ≤ j → j < a + k → j ∈ S) (ω : Ω) :
    blockComp (coordProj S) a k (fun i : S ↦ X i.1 ω) = blockComp X a k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hak : a + k ∈ S := hS (a + k) (by omega) (by omega)
    simp only [blockComp, coordProj, hak, ↓reduceDIte, ih (fun j hj1 _ ↦ hS j hj1 (by omega))]

private lemma measurable_blockComp_coordProj {D : ℕ} (S : Finset ℕ) (a k : ℕ)
    (hS : ∀ j : ℕ, a ≤ j → j < a + k → j ∈ S) :
    Measurable (blockComp (coordProj (D := D) S) a k) :=
  measurable_blockComp_of_mem_Ico inferInstance (coordProj S) a k fun j hj1 hj2 ↦ by
    have hj : j ∈ S := hS j hj1 hj2
    rw [show coordProj (D := D) S j = fun f : S → SuperOp D ↦ f ⟨j, hj⟩ by
      ext f; simp [coordProj, hj]]
    exact measurable_pi_apply (⟨j, hj⟩ : S)

private noncomputable def guardedContraction (D : ℕ) (φ : SuperOp D) : ℝ := by
  classical exact if φ ∈ BothPosFaithfulCone D then contractionCoeff φ else 1

private lemma measurable_guardedContraction (D : ℕ) : Measurable (guardedContraction D) := by
  classical exact measurable_ite_bothPosFaithfulCone_contractionCoeff D 1

private lemma guardedContraction_bounds {D : ℕ} (φ : SuperOp D) :
    0 ≤ guardedContraction D φ ∧ guardedContraction D φ ≤ 1 := by
  classical dsimp [guardedContraction]; split_ifs
  · exact ⟨contractionCoeff_nonneg φ, contractionCoeff_le_one φ⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma guardedContraction_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {D : ℕ} {F : Ω → SuperOp D} (hF : Measurable F) :
    MemLp (fun ω ↦ guardedContraction D (F ω)) 2 μ :=
  MemLp.of_bound ((measurable_guardedContraction D).comp hF).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      obtain ⟨h0, h1⟩ := guardedContraction_bounds (F ω)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)

private lemma eLpNorm_two_guardedContraction_le_sqrt_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {D : ℕ} {F : Ω → SuperOp D} (hF : Measurable F) :
    (eLpNorm (fun ω ↦ guardedContraction D (F ω)) 2 μ).toReal ≤
      Real.sqrt (∫ ω, guardedContraction D (F ω) ∂μ) := by
  set U : Ω → ℝ := fun ω ↦ guardedContraction D (F ω)
  have hU2 : MemLp U 2 μ := guardedContraction_memLp_two μ hF
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω ↦ (guardedContraction_bounds (F ω)).1
  have hlin : ∫⁻ ω, ‖U ω‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (∫ ω, U ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (hU2.integrable one_le_two) (Eventually.of_forall hU_nn)]
    refine lintegral_mono fun ω ↦ ?_
    rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [guardedContraction_bounds (F ω)])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hU2.aestronglyMeasurable, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  refine (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_le_rpow hlin (by positivity))).trans_eq ?_
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg hU_nn)]

section PropagatorExpectations

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

private lemma contractionCoeff_comp_le_of_both {φ ψ : SuperOp D}
    (hφ : φ ∈ BothPosFaithfulCone D) (hψ : ψ ∈ BothPosFaithfulCone D) :
    contractionCoeff (φ.comp ψ) ≤ contractionCoeff φ * contractionCoeff ψ :=
  contractionCoeff_comp_le ((mem_bothPosFaithfulCone_iff φ).mp hφ).1
    ((mem_bothPosFaithfulCone_iff ψ).mp hψ).1

private lemma blockComp_unitIncrementProcess_ae_eq (prop : DynamicalPropagator env D)
    (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockComp prop.unitIncrementProcess a k =ᵐ[env.ℙ] prop.φ (a : ℝ) ((a + k : ℕ) : ℝ) := by
  filter_upwards [prop.ae_valid] with ω ⟨_, hcoc, _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); clear hk
  induction m with
  | zero => simp only [blockComp, DynamicalPropagator.unitIncrementProcess_apply]; ext X; simp
  | succ m ih =>
    rw [blockComp, ih, DynamicalPropagator.unitIncrementProcess_apply]
    exact hcoc (by exact_mod_cast Nat.le_add_right a (m + 1))
      (by exact_mod_cast Nat.le_succ (a + (m + 1)))

private noncomputable def blockObs (prop : DynamicalPropagator env D) (a k : ℕ) (ω : Ω) : ℝ :=
  guardedContraction D (blockComp prop.unitIncrementProcess a k ω)

private lemma blockObs_ae_eq (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    blockObs prop a k =ᵐ[env.ℙ]
      fun ω ↦ contractionCoeff (prop.φ (a : ℝ) ((a + k : ℕ) : ℝ) ω) := by
  filter_upwards [blockComp_unitIncrementProcess_ae_eq prop a hk, h1] with ω hblk hcone
  have hle : (a : ℝ) ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a k
  classical simp only [blockObs, guardedContraction, hblk, hcone hle, ↓reduceIte]

private lemma memLp_blockObs (prop : DynamicalPropagator env D) (a k : ℕ) :
    MemLp (blockObs prop a k) 2 env.ℙ :=
  guardedContraction_memLp_two env.ℙ ((measurable_blockComp_natFutureSigma _ a k).mono
    (ProbabilityTheory.natFutureSigma_le prop.measurable_unitIncrementProcess a) le_rfl)

/-- Under `SatisfiesAssumption1`, the contraction coefficient $c(\varphi_{s, t}^\omega)$ is
Bochner integrable with respect to $\mathbb{P}$ for all $s \le t$. -/
theorem DynamicalPropagator.integrable_contractionCoeff (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) {s t : ℝ} (hst : s ≤ t) :
    Integrable (fun ω ↦ contractionCoeff (prop.φ s t ω)) env.ℙ := by
  refine ((guardedContraction_memLp_two env.ℙ (prop.measurable_φ hst)).integrable
    one_le_two).congr ?_
  filter_upwards [h1] with ω hcone; classical simp only [guardedContraction, hcone hst, ↓reduceIte]

/-- Shift invariance of the expected Birkhoff contraction coefficient:
$\mathbb{E}[c(\varphi_{t_1, t_2})] = \mathbb{E}[c(\varphi_{0, t_2 - t_1})]$ for all
$t_1 \le t_2$. -/
theorem DynamicalPropagator.integral_contractionCoeff_eq_sub (prop : DynamicalPropagator env D)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ∫ ω, contractionCoeff (prop.φ t₁ t₂ ω) ∂env.ℙ =
      ∫ ω, contractionCoeff (prop.φ 0 (t₂ - t₁) ω) ∂env.ℙ := by
  have hae : (fun ω ↦ contractionCoeff (prop.φ t₁ t₂ ω)) =ᵐ[env.ℙ]
      fun ω ↦ contractionCoeff (prop.φ 0 (t₂ - t₁) (env.θ t₁ ω)) := by
    filter_upwards [prop.ae_valid] with ω ⟨_, _, hcov⟩
    have hsh := hcov t₁ (sub_nonneg.mpr ht); rw [zero_add, sub_add_cancel] at hsh; rw [hsh]
  rw [integral_congr_ae hae]
  exact (env.measurePreserving_shiftEquiv t₁).integral_comp
    (env.shiftEquiv t₁).measurableEmbedding (fun ω ↦ contractionCoeff (prop.φ 0 (t₂ - t₁) ω))

private lemma integral_blockObs_eq (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, blockObs prop a k ω ∂env.ℙ = ∫ ω, contractionCoeff (prop.φ 0 (k : ℝ) ω) ∂env.ℙ := by
  rw [integral_congr_ae (blockObs_ae_eq prop h1 a hk),
    prop.integral_contractionCoeff_eq_sub (by exact_mod_cast Nat.le_add_right a k)]
  congr 1; ext ω; congr 2; push_cast; ring

/-- Interval monotonicity of expected contraction coefficients: for $t_1 \le t_2 \le t_3 \le t_4$,
$\mathbb{E}[c(\varphi_{t_1, t_4})] \le \mathbb{E}[c(\varphi_{t_2, t_3})]$. -/
theorem DynamicalPropagator.integral_contractionCoeff_mono (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) {t₁ t₂ t₃ t₄ : ℝ}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ ≤ t₄) :
    ∫ ω, contractionCoeff (prop.φ t₁ t₄ ω) ∂env.ℙ ≤
      ∫ ω, contractionCoeff (prop.φ t₂ t₃ ω) ∂env.ℙ := by
  refine integral_mono_ae (prop.integrable_contractionCoeff h1 (h12.trans (h23.trans h34)))
    (prop.integrable_contractionCoeff h1 h23) ?_
  filter_upwards [prop.ae_valid, h1] with ω ⟨_, hcoc, _⟩ hcone
  have h13 : t₁ ≤ t₃ := h12.trans h23
  rw [← hcoc h13 h34]
  refine ((contractionCoeff_comp_le_of_both (hcone h34) (hcone h13)).trans
    (mul_le_of_le_one_left (contractionCoeff_nonneg _) (contractionCoeff_le_one _))).trans ?_
  rw [← hcoc h12 h23]
  exact (contractionCoeff_comp_le_of_both (hcone h23) (hcone h12)).trans
    (mul_le_of_le_one_right (contractionCoeff_nonneg _) (contractionCoeff_le_one _))

private lemma integral_contractionCoeff_le_mul_add_cov (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, contractionCoeff (prop.φ 0 ((r + s + t : ℕ) : ℝ) ω) ∂env.ℙ ≤
      (∫ ω, contractionCoeff (prop.φ 0 (r : ℝ) ω) ∂env.ℙ) *
        (∫ ω, contractionCoeff (prop.φ 0 (t : ℝ) ω) ∂env.ℙ) +
      cov[blockObs prop 0 r, blockObs prop (r + s) t; env.ℙ] := by
  have hU2 := memLp_blockObs prop 0 r; have hV2 := memLp_blockObs prop (r + s) t
  have hU_ae : blockObs prop 0 r =ᵐ[env.ℙ] fun ω ↦ contractionCoeff (prop.φ 0 (r : ℝ) ω) := by
    simpa using blockObs_ae_eq prop h1 0 hr
  have hV_ae : blockObs prop (r + s) t =ᵐ[env.ℙ]
      fun ω ↦ contractionCoeff (prop.φ ((r + s : ℕ) : ℝ) ((r + s + t : ℕ) : ℝ) ω) := by
    simpa [Nat.add_assoc] using blockObs_ae_eq prop h1 (r + s) ht
  have hprod : ∫ ω, contractionCoeff (prop.φ 0 ((r + s + t : ℕ) : ℝ) ω) ∂env.ℙ ≤
      ∫ ω, (blockObs prop 0 r * blockObs prop (r + s) t) ω ∂env.ℙ := by
    refine integral_mono_ae
      (prop.integrable_contractionCoeff h1 (Nat.cast_nonneg _)) (hU2.integrable_mul hV2) ?_
    filter_upwards [prop.ae_valid, h1, hU_ae, hV_ae] with ω ⟨_, hcoc, _⟩ hcone hUω hVω
    simp only [Pi.mul_apply, hUω, hVω]
    have h0r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hrrs : (r : ℝ) ≤ ((r + s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r s
    have hrst : ((r + s : ℕ) : ℝ) ≤ ((r + s + t : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right (r + s) t
    rw [← hcoc (h0r.trans hrrs) hrst]
    have hstep1 := contractionCoeff_comp_le_of_both (hcone hrst) (hcone (h0r.trans hrrs))
    rw [← hcoc h0r hrrs] at hstep1 ⊢
    linarith [hstep1.trans (mul_le_mul_of_nonneg_left
      ((contractionCoeff_comp_le_of_both (hcone hrrs) (hcone h0r)).trans
        (mul_le_of_le_one_left (contractionCoeff_nonneg _) (contractionCoeff_le_one _)))
      (contractionCoeff_nonneg _))]
  have hcov := ProbabilityTheory.covariance_eq_sub hU2 hV2
  rw [← integral_blockObs_eq prop h1 0 hr, ← integral_blockObs_eq prop h1 (r + s) ht]; linarith

/-- Submultiplicative $\rho$-mixing covariance inequality for discrete contraction expectations:
for all $r \ge 1$, $s \in \mathbb{N}$, and $t \ge 1$,
$\mathbb{E}[c(\varphi_{0, r + s + t})] \le \mathbb{E}[c(\varphi_{0, r})]
\mathbb{E}[c(\varphi_{0, t})] + \rho_s \sqrt{\mathbb{E}[c(\varphi_{0, r})]}
\sqrt{\mathbb{E}[c(\varphi_{0, t})]}$. -/
theorem DynamicalPropagator.integral_contractionCoeff_add_three_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    {r : ℕ} (hr : 1 ≤ r) (s : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, contractionCoeff (prop.φ 0 ((r + s + t : ℕ) : ℝ) ω) ∂env.ℙ ≤
      (∫ ω, contractionCoeff (prop.φ 0 (r : ℝ) ω) ∂env.ℙ) *
        (∫ ω, contractionCoeff (prop.φ 0 (t : ℝ) ω) ∂env.ℙ) +
      processRhoMixing prop.unitIncrementProcess env.ℙ s *
        Real.sqrt (∫ ω, contractionCoeff (prop.φ 0 (r : ℝ) ω) ∂env.ℙ) *
        Real.sqrt (∫ ω, contractionCoeff (prop.φ 0 (t : ℝ) ω) ∂env.ℙ) := by
  let X := prop.unitIncrementProcess; have hX := prop.measurable_unitIncrementProcess
  have hFU := (measurable_blockComp_natPastSigma X hr).mono
    (ProbabilityTheory.natPastSigma_le hX (r - 1)) le_rfl
  have hFV := (measurable_blockComp_natFutureSigma X (r + s) t).mono
    (ProbabilityTheory.natFutureSigma_le hX (r + s)) le_rfl
  have hU_past : Measurable[ProbabilityTheory.natPastSigma X (r - 1)] (blockObs prop 0 r) :=
    (measurable_guardedContraction D).comp (measurable_blockComp_natPastSigma X hr)
  have hV_fut :
      Measurable[ProbabilityTheory.natFutureSigma X ((r - 1) + s)] (blockObs prop (r + s) t) :=
    ((measurable_guardedContraction D).comp
      (measurable_blockComp_natFutureSigma X (r + s) t)).mono
      (ProbabilityTheory.natFutureSigma_anti X (by omega)) le_rfl
  have habs := abs_covariance_le_rhoMixing_mul_eLpNorm hU_past.stronglyMeasurable
    hV_fut.stronglyMeasurable (memLp_blockObs prop 0 r) (memLp_blockObs prop (r + s) t)
  have hρ0 := processRhoMixing_nonneg X env.ℙ s
  have hcov_le : cov[blockObs prop 0 r, blockObs prop (r + s) t; env.ℙ] ≤
      processRhoMixing X env.ℙ s *
        Real.sqrt (∫ ω, contractionCoeff (prop.φ 0 (r : ℝ) ω) ∂env.ℙ) *
        Real.sqrt (∫ ω, contractionCoeff (prop.φ 0 (t : ℝ) ω) ∂env.ℙ) := by
    rw [← integral_blockObs_eq prop h1 0 hr, ← integral_blockObs_eq prop h1 (r + s) ht]
    exact (le_abs_self _).trans (habs.trans (mul_le_mul
      (mul_le_mul (rhoMixing_past_future_le X env.ℙ (r - 1) s)
        (eLpNorm_two_guardedContraction_le_sqrt_integral env.ℙ hFU) ENNReal.toReal_nonneg hρ0)
      (eLpNorm_two_guardedContraction_le_sqrt_integral env.ℙ hFV) ENNReal.toReal_nonneg
      (mul_nonneg hρ0 (Real.sqrt_nonneg _))))
  exact (integral_contractionCoeff_le_mul_add_cov prop h1 hr s ht).trans (add_le_add le_rfl hcov_le)

/-- Under independent unit increments, discrete contraction expectations are submultiplicative:
$\mathbb{E}[c(\varphi_{0, r + t})] \le \mathbb{E}[c(\varphi_{0, r})]
\mathbb{E}[c(\varphi_{0, t})]$ for all $r \ge 1$ and $t \ge 1$. -/
theorem DynamicalPropagator.integral_contractionCoeff_add_le_mul_of_iIndepFun
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (hindep : ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ)
    {r : ℕ} (hr : 1 ≤ r) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, contractionCoeff (prop.φ 0 ((r + t : ℕ) : ℝ) ω) ∂env.ℙ ≤
      (∫ ω, contractionCoeff (prop.φ 0 (r : ℝ) ω) ∂env.ℙ) *
        (∫ ω, contractionCoeff (prop.φ 0 (t : ℝ) ω) ∂env.ℙ) := by
  let S : Finset ℕ := Finset.Ico 0 r; let T : Finset ℕ := Finset.Ico r (r + t)
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦ by
    simp only [S, T, Finset.mem_Ico] at hjS hjT; omega
  have hS_mem : ∀ j : ℕ, 0 ≤ j → j < 0 + r → j ∈ S := fun _ h1' h2' ↦
    Finset.mem_Ico.mpr ⟨h1', by omega⟩
  have hT_mem : ∀ j : ℕ, r ≤ j → j < r + t → j ∈ T := fun _ h1' h2' ↦
    Finset.mem_Ico.mpr ⟨h1', h2'⟩
  have hindUV : ProbabilityTheory.IndepFun (blockObs prop 0 r) (blockObs prop r t) env.ℙ := by
    have hcomp := (hindep.indepFun_finset S T hdisj prop.measurable_unitIncrementProcess).comp
      ((measurable_guardedContraction D).comp (measurable_blockComp_coordProj S 0 r hS_mem))
      ((measurable_guardedContraction D).comp (measurable_blockComp_coordProj T r t hT_mem))
    rw [show ((guardedContraction D ∘ blockComp (coordProj S) 0 r) ∘
        fun a (i : S) ↦ prop.unitIncrementProcess i.1 a) = blockObs prop 0 r from
      funext fun ω ↦ congrArg (guardedContraction D)
        (blockComp_coordProj_eq prop.unitIncrementProcess S 0 r hS_mem ω),
      show ((guardedContraction D ∘ blockComp (coordProj T) r t) ∘
        fun a (i : T) ↦ prop.unitIncrementProcess i.1 a) = blockObs prop r t from
      funext fun ω ↦ congrArg (guardedContraction D)
        (blockComp_coordProj_eq prop.unitIncrementProcess T r t hT_mem ω)] at hcomp
    exact hcomp
  have hcov0 := hindUV.covariance_eq_zero (memLp_blockObs prop 0 r) (memLp_blockObs prop r t)
  simpa only [Nat.add_zero, hcov0, add_zero] using
    integral_contractionCoeff_le_mul_add_cov prop h1 hr 0 ht

end PropagatorExpectations

end BlockProductsAndCovariance

section SuperpolynomialDecay

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

private def dyadicGapSeq (N₀ M : ℕ) : ℕ → ℕ
  | 0 => N₀
  | i + 1 => 2 * dyadicGapSeq N₀ M i + M

private lemma dyadicGapSeq_ge (N₀ M i : ℕ) : N₀ ≤ dyadicGapSeq N₀ M i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => dsimp [dyadicGapSeq]; omega

private lemma dyadicGapSeq_add_ge (N₀ : ℕ) {M : ℕ} (hM : 1 ≤ M) (i : ℕ) :
    N₀ + i ≤ dyadicGapSeq N₀ M i := by
  induction i with
  | zero => simp [dyadicGapSeq]
  | succ i ih => dsimp [dyadicGapSeq]; omega

private lemma dyadicGapSeq_succ_le_four_mul_pow {N₀ M : ℕ} (hMN : M ≤ N₀) (i : ℕ) :
    dyadicGapSeq N₀ M (i + 1) ≤ 4 * 4 ^ i * N₀ := by
  have h2 : ∀ j : ℕ, dyadicGapSeq N₀ M j + N₀ ≤ 2 ^ (j + 1) * N₀ := fun j ↦ by
    induction j with
    | zero => dsimp [dyadicGapSeq]; ring_nf; exact le_rfl
    | succ j ih =>
      dsimp [dyadicGapSeq]
      calc 2 * dyadicGapSeq N₀ M j + M + N₀ ≤ 2 * (dyadicGapSeq N₀ M j + N₀) := by omega
        _ ≤ 2 * (2 ^ (j + 1) * N₀) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 2) * N₀ := by ring
  have hpow : 2 ^ (i + 2) ≤ 4 * 4 ^ i := by
    rw [show 2 ^ (i + 2) = 4 * 2 ^ i by ring]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) i)
  exact (Nat.le_add_right _ N₀).trans ((h2 (i + 1)).trans (Nat.mul_le_mul_right N₀ hpow))

private lemma integral_contractionCoeff_bounds (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (n : ℕ) :
    0 ≤ ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ∧
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ 1 :=
  ⟨integral_nonneg fun _ ↦ contractionCoeff_nonneg _, by
    simpa using integral_mono (prop.integrable_contractionCoeff h1 (Nat.cast_nonneg n))
      (integrable_const (1 : ℝ)) fun _ ↦ contractionCoeff_le_one _⟩

private lemma integral_contractionCoeff_nat_anti (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) {m n : ℕ} (hmn : m ≤ n) :
    ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤
      ∫ ω, contractionCoeff (prop.φ 0 (m : ℝ) ω) ∂env.ℙ :=
  prop.integral_contractionCoeff_mono h1 le_rfl (Nat.cast_nonneg m) (by exact_mod_cast hmn)

/-- If the discrete unit-step increment process $\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$ is
$\rho$-mixing, then the expected contraction coefficients $\mathbb{E}[c(\varphi_{0, n})]$ decay
faster than any polynomial: for every $p \in \mathbb{N}$, there exists $C_p > 0$ such that
$\mathbb{E}[c(\varphi_{0, n})] \le C_p / n^p$ for all $n \ge 1$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_pow
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsRhoMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ C_p / (n : ℝ) ^ p := by
  rw [isRhoMixing_iff] at hmix
  let c : ℕ → ℝ := fun n ↦ ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ
  let α : ℝ := (1 / 4 : ℝ) ^ p
  have hα_pos : 0 < α := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hmix.eventually (Iio_mem_nhds (half_pos hα_pos)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((prop.tendsto_integral_contractionCoeff_nat_zero h1 h2).eventually
      (Iio_mem_nhds (half_pos hα_pos)))
  let M : ℕ := max 1 M₁; let N₀ : ℕ := max M N₁
  have hM1 : 1 ≤ M := le_max_left 1 M₁; have hMN₀ : M ≤ N₀ := le_max_left M N₁
  have hN₀1 : 1 ≤ N₀ := hM1.trans hMN₀
  have hρM : processRhoMixing prop.unitIncrementProcess env.ℙ M ≤ α / 2 :=
    (hM₁ M (le_max_right 1 M₁)).le
  have hcN₀ : c N₀ ≤ α / 2 := (hN₁ N₀ (le_max_right M N₁)).le
  have hiter : ∀ i : ℕ, c (dyadicGapSeq N₀ M i) ≤ α ^ i * c N₀ := fun i ↦ by
    induction i with
    | zero => simp [dyadicGapSeq]
    | succ i ih =>
      have hNi1 : 1 ≤ dyadicGapSeq N₀ M i := hN₀1.trans (dyadicGapSeq_ge N₀ M i)
      have hstep := prop.integral_contractionCoeff_add_three_le h1 hNi1 M hNi1
      rw [show ((dyadicGapSeq N₀ M i + M + dyadicGapSeq N₀ M i : ℕ) : ℝ) =
          ((dyadicGapSeq N₀ M (i + 1) : ℕ) : ℝ) by dsimp [dyadicGapSeq]; ring_nf,
        mul_assoc, Real.mul_self_sqrt (integral_contractionCoeff_bounds prop h1 _).1] at hstep
      have hci_le : c (dyadicGapSeq N₀ M i) ≤ c N₀ :=
        integral_contractionCoeff_nat_anti prop h1 (dyadicGapSeq_ge N₀ M i)
      calc c (dyadicGapSeq N₀ M (i + 1))
          ≤ (c (dyadicGapSeq N₀ M i) + processRhoMixing prop.unitIncrementProcess env.ℙ M) *
              c (dyadicGapSeq N₀ M i) := by linarith
        _ ≤ α * c (dyadicGapSeq N₀ M i) :=
            mul_le_mul_of_nonneg_right (by linarith) (integral_contractionCoeff_bounds prop h1 _).1
        _ ≤ α * (α ^ i * c N₀) := mul_le_mul_of_nonneg_left ih hα_pos.le
        _ = α ^ (i + 1) * c N₀ := by ring
  let C_p : ℝ := (4 * (N₀ : ℝ)) ^ p
  refine ⟨C_p, by have : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1; positivity, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnp_pos : (0 : ℝ) < (n : ℝ) ^ p := pow_pos hn_pos p
  rw [le_div_iff₀ hnp_pos]
  by_cases hnN₀ : n < N₀
  · have hn_le : (n : ℝ) ≤ 4 * (N₀ : ℝ) := by
      have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hnN₀.le
      linarith
    exact (mul_le_mul_of_nonneg_right (integral_contractionCoeff_bounds prop h1 n).2
      hnp_pos.le).trans ((one_mul _).trans_le (pow_le_pow_left₀ hn_pos.le hn_le p))
  · have hex : ∃ j : ℕ, n < dyadicGapSeq N₀ M j :=
      ⟨n + 1, by have := dyadicGapSeq_add_ge N₀ hM1 (n + 1); omega⟩
    classical
    let j : ℕ := Nat.find hex
    have hj_spec : n < dyadicGapSeq N₀ M j := Nat.find_spec hex
    have hj_ne0 : j ≠ 0 := fun hj0 ↦ by
      rw [hj0] at hj_spec; dsimp [dyadicGapSeq] at hj_spec; omega
    let i : ℕ := j - 1
    have hNi_le : dyadicGapSeq N₀ M i ≤ n := not_lt.mp (Nat.find_min hex (by omega))
    have hn_lt : n < dyadicGapSeq N₀ M (i + 1) := by rwa [show i + 1 = j by omega]
    have hn_le_four : (n : ℝ) ≤ (4 * (N₀ : ℝ)) * (4 : ℝ) ^ i := by
      have hcast : (n : ℝ) ≤ ((4 * 4 ^ i * N₀ : ℕ) : ℝ) := by
        exact_mod_cast hn_lt.le.trans (dyadicGapSeq_succ_le_four_mul_pow hMN₀ i)
      push_cast at hcast; linarith
    have hpow_le : (n : ℝ) ^ p ≤ C_p * ((4 : ℝ) ^ p) ^ i :=
      (pow_le_pow_left₀ hn_pos.le hn_le_four p).trans_eq
        (by rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul])
    have hci : c n ≤ α ^ i := (integral_contractionCoeff_nat_anti prop h1 hNi_le).trans
      ((hiter i).trans ((mul_le_mul_of_nonneg_left
        (integral_contractionCoeff_bounds prop h1 N₀).2 (pow_nonneg hα_pos.le i)).trans_eq
        (mul_one _)))
    have hα_inv : α ^ i * ((4 : ℝ) ^ p) ^ i = 1 := by
      rw [← mul_pow, show α * (4 : ℝ) ^ p = 1 by dsimp [α]; rw [← mul_pow]; norm_num, one_pow]
    calc c n * (n : ℝ) ^ p ≤ α ^ i * (C_p * ((4 : ℝ) ^ p) ^ i) :=
          mul_le_mul hci hpow_le hnp_pos.le (pow_nonneg hα_pos.le i)
      _ = C_p := by linear_combination C_p * hα_inv

/-- Superpolynomial discrete contraction expectation decay under $\psi$-mixing of the unit-step
increment process $\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_pow_of_isPsiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPsiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ C_p / (n : ℝ) ^ p :=
  prop.exists_integral_contractionCoeff_le_div_pow h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Superpolynomial discrete contraction expectation decay under $\varphi$-mixing of the unit-step
increment process $\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_pow_of_isPhiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPhiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ C_p / (n : ℝ) ^ p :=
  prop.exists_integral_contractionCoeff_le_div_pow h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Continuous-time superpolynomial contraction expectation bound under $\rho$-mixing of the
unit-step increment process: for every $p \in \mathbb{N}$, there exists $C_p > 0$ such that
$\mathbb{E}[c(\varphi_{s, t})] \le C_p / (t - s)^p$ whenever $t > s + 1$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsRhoMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := prop.exists_integral_contractionCoeff_le_div_pow h1 h2 hmix p
  refine ⟨(2 : ℝ) ^ p * C₀, by positivity, fun s t hst ↦ ?_⟩
  let n : ℕ := Nat.floor (t - s); have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hhalf_le : (t - s) / 2 ≤ (n : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one (t - s); have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  rw [prop.integral_contractionCoeff_eq_sub (by linarith)]
  refine (prop.integral_contractionCoeff_mono h1 le_rfl (Nat.cast_nonneg n)
    (Nat.floor_le (by linarith))).trans ((hC₀ n hn1).trans ?_)
  refine (div_le_div_of_nonneg_left hC₀_pos.le (pow_pos (by linarith) p)
    (pow_le_pow_left₀ (by linarith) hhalf_le p)).trans_eq ?_
  rw [div_pow, div_div_eq_mul_div, mul_comm C₀]

/-- Continuous-time superpolynomial contraction expectation bound under $\psi$-mixing of the
unit-step increment process: for every $p \in \mathbb{N}$, there exists $C_p > 0$ such that
$\mathbb{E}[c(\varphi_{s, t})] \le C_p / (t - s)^p$ whenever $t > s + 1$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_rpow_of_isPsiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPsiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p :=
  prop.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Continuous-time superpolynomial contraction expectation bound under $\varphi$-mixing of the
unit-step increment process: for every $p \in \mathbb{N}$, there exists $C_p > 0$ such that
$\mathbb{E}[c(\varphi_{s, t})] \le C_p / (t - s)^p$ whenever $t > s + 1$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_div_rpow_of_isPhiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPhiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p :=
  prop.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

end SuperpolynomialDecay

section ExponentialDecay

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ}

/-- If the discrete unit-step increments $\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$ are jointly
independent, then there exist constants $C > 0$ and $\delta > 0$ such that
$\mathbb{E}[c(\varphi_{0, n})] \le C e^{-\delta n}$ for all $n \in \mathbb{N}$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_exp
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ C * Real.exp (-δ * (n : ℝ)) := by
  let c : ℕ → ℝ := fun n ↦ ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((prop.tendsto_integral_contractionCoeff_nat_zero h1 h2).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N₀ : ℕ := max 1 N₁; have hN₀1 : 1 ≤ N₀ := le_max_left 1 N₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀1
  have hcN₀ : c N₀ ≤ 1 / 2 := (hN₁ N₀ (le_max_right 1 N₁)).le
  have hpow : ∀ m : ℕ, 1 ≤ m → c (m * N₀) ≤ (c N₀) ^ m := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); clear hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1 + 1) * N₀ = (k + 1) * N₀ + N₀ by ring, pow_succ]
      exact (prop.integral_contractionCoeff_add_le_mul_of_iIndepFun h1 hindep
        (Nat.mul_pos (by omega) hN₀1) hN₀1).trans
        (mul_le_mul_of_nonneg_right ih (integral_contractionCoeff_bounds prop h1 N₀).1)
  let δ : ℝ := Real.log 2 / (4 * (N₀ : ℝ))
  have hδ_pos : 0 < δ := by have := Real.log_pos one_lt_two; positivity
  refine ⟨Real.exp (2 * (N₀ : ℝ) * δ), by positivity, δ, hδ_pos, fun n ↦ ?_⟩
  by_cases hn : n < 2 * N₀
  · have hn_le : (n : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hn.le
    exact (integral_contractionCoeff_bounds prop h1 n).2.trans
      ((Real.one_le_exp (by nlinarith : 0 ≤ 2 * (N₀ : ℝ) * δ + (-δ * (n : ℝ)))).trans_eq
        (Real.exp_add _ _))
  · have hn_ge : 2 * N₀ ≤ n := not_lt.mp hn; let i : ℕ := n / (2 * N₀)
    have hi1 : 1 ≤ i := Nat.div_pos hn_ge (by omega)
    have hlo : (2 * i) * N₀ ≤ n := (by ring : (2 * i) * N₀ = i * (2 * N₀)).symm ▸
      Nat.div_mul_le_self n (2 * N₀)
    have hhi : n < 4 * i * N₀ := by
      have hlt : n < (i + 1) * (2 * N₀) := by rw [mul_comm]; exact Nat.lt_mul_div_succ n (by omega)
      nlinarith
    have hhalf_le : (1 / 2 : ℝ) ≤ Real.exp (-(2 * (N₀ : ℝ) * δ)) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [one_div, Real.exp_neg, Real.exp_log zero_lt_two]]
      refine Real.exp_le_exp.mpr ?_
      have h2N : 2 * (N₀ : ℝ) * δ = Real.log 2 / 2 := by dsimp [δ]; field_simp [hN₀_pos.ne']; ring
      have := Real.log_pos one_lt_two; linarith
    have hc_le_exp : c n ≤ Real.exp (-δ * (n : ℝ)) := by
      calc c n ≤ c ((2 * i) * N₀) := integral_contractionCoeff_nat_anti prop h1 hlo
        _ ≤ (c N₀) ^ (2 * i) := hpow (2 * i) (by omega)
        _ ≤ (1 / 2 : ℝ) ^ (2 * i) :=
            pow_le_pow_left₀ (integral_contractionCoeff_bounds prop h1 N₀).1 hcN₀ (2 * i)
        _ ≤ (Real.exp (-(2 * (N₀ : ℝ) * δ))) ^ (2 * i) :=
            pow_le_pow_left₀ (by positivity) hhalf_le (2 * i)
        _ = Real.exp (((2 * i : ℕ) : ℝ) * (-(2 * (N₀ : ℝ) * δ))) :=
            (Real.exp_nat_mul _ (2 * i)).symm
        _ ≤ Real.exp (-δ * (n : ℝ)) := Real.exp_le_exp.mpr <| by
            have hhi_cast : (n : ℝ) ≤ 4 * (i : ℝ) * (N₀ : ℝ) := by
              have : (n : ℝ) ≤ ((4 * i * N₀ : ℕ) : ℝ) := by exact_mod_cast hhi.le
              push_cast at this; linarith
            push_cast; nlinarith
    exact hc_le_exp.trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (Real.exp_pos _).le))

/-- If the $\mathbb{Z}$-indexed unit-step increments $\{\varphi_{m-1, m}\}_{m \in \mathbb{Z}}$ are
jointly independent, then there exist constants $C > 0$ and $\delta > 0$ such that
$\mathbb{E}[c(\varphi_{0, n})] \le C e^{-\delta n}$ for all $n \in \mathbb{N}$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_exp_of_intIncrementProcess
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.intIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      ∫ ω, contractionCoeff (prop.φ 0 (n : ℝ) ω) ∂env.ℙ ≤ C * Real.exp (-δ * (n : ℝ)) :=
  prop.exists_integral_contractionCoeff_le_exp h1 h2
    (prop.iIndepFun_unitIncrementProcess_of_intIncrementProcess hindep)

/-- Continuous-time exponential contraction expectation bound under independent $\mathbb{N}$-indexed
unit increments: there exist constants $C > 0$ and $\delta > 0$ such that
$\mathbb{E}[c(\varphi_{s, t})] \le C e^{-\delta (t - s)}$ for all $s < t$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_exp_sub
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s < t →
      ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ C * Real.exp (-δ * (t - s)) := by
  obtain ⟨C₀, hC₀_pos, δ, hδ_pos, hC₀⟩ := prop.exists_integral_contractionCoeff_le_exp h1 h2 hindep
  refine ⟨C₀ * Real.exp δ, by positivity, δ, hδ_pos, fun s t hst ↦ ?_⟩
  let n : ℕ := Nat.floor (t - s); have hlt1 := Nat.lt_floor_add_one (t - s)
  rw [prop.integral_contractionCoeff_eq_sub hst.le]
  refine (prop.integral_contractionCoeff_mono h1 le_rfl (Nat.cast_nonneg n)
    (Nat.floor_le (by linarith))).trans ((hC₀ n).trans ?_)
  have hexp_le : Real.exp (-δ * (n : ℝ)) ≤ Real.exp δ * Real.exp (-δ * (t - s)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp_le hC₀_pos.le).trans_eq (mul_assoc _ _ _).symm

/-- Continuous-time exponential contraction expectation bound under independent $\mathbb{Z}$-indexed
unit increments: there exist constants $C > 0$ and $\delta > 0$ such that
$\mathbb{E}[c(\varphi_{s, t})] \le C e^{-\delta (t - s)}$ for all $s < t$. -/
theorem DynamicalPropagator.exists_integral_contractionCoeff_le_exp_sub_of_intIncrementProcess
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.intIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, s < t →
      ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ C * Real.exp (-δ * (t - s)) :=
  prop.exists_integral_contractionCoeff_le_exp_sub h1 h2
    (prop.iIndepFun_unitIncrementProcess_of_intIncrementProcess hindep)

end ExponentialDecay

end Papers.arxiv_2509_08924
