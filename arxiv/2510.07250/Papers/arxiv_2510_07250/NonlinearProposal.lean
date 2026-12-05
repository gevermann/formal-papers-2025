module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearDeficiency

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposal Kernel, Reduction Kernel, and Envelope Bound (`arXiv:2510.07250`)

Threshold constant `constCThm2`, parameter scaling inequalities (`nonlinear_param_ineqs`),
Gaussian proposal density/kernel (`nonlinearProposalDensity`, `nonlinearProposalKernel`),
piecewise rejection-sampling kernel (`nonlinearReductionKernel`), and pointwise envelope bound
(`nonlinearTarget_envelope_bound`) for Theorem 2 of Lou, Bresler, and Pananjady
(`arXiv:2510.07250`, Section 2.3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma ntd_eq (f : ℝ → ℝ) (τ y θ : ℝ) :
    nonlinearTargetDensity f τ y θ =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (θ / τ)) ^ 2 / 2)) := by
  change ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp [neg_div]

private lemma tsk_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x = ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := rfl

/-! ### Threshold constant `constCThm2` and parameter consequences -/

/-- Explicit universal threshold constant $C = 60000$ in Theorem 2. -/
def constCThm2 : ℝ := 60000

theorem constCThm2_def : constCThm2 = 60000 := rfl

theorem constCThm2_pos : 0 < constCThm2 := by norm_num [constCThm2_def]

/-- Parameter inequalities implied by the Theorem 2 threshold condition (`constCThm2 = 60000`). -/
theorem nonlinear_param_ineqs {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hτ_pos : 0 < τ)
    {N : ℕ} (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    {Θ : Set ℝ} (hΘ_bdd : BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
    (hτ_ge : constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 *
        (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 *
          (N : ℝ) ^ 2)
        (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2) :
    500 ≤ N ∧
    240 * (cTildeLink ⊔ 1) ^ 2 *
        (linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1) * (N : ℝ) ≤ τ ∧
    8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ ∧
    (∀ θ ∈ Θ, 2 * Real.sqrt 2 * max 1 |θ| ≤ τ) ∧
    8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) * (N : ℝ) ≤ τ ∧
    16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 *
        (N : ℝ) ≤ τ ^ 2 ∧
    16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
        (linkLTilde f cTildeLink (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2 ∧
    12 * Real.exp (-(τ / (linkL f cTildeLink (2 * N) ⊔ 1)) / 8) ≤
      (1 / 2 : ℝ) * constCLinkB cLink *
        Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  let L₀ : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  let L₁ : ℝ := linkLTilde f cTildeLink (2 * N) τ ⊔ 1
  let ML : ℝ := linkL f cTildeLink (2 * N) ⊔ linkLTilde f cTildeLink (2 * N) τ ⊔ 1
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have h1000 := constCLinkB_ge_thousand cLink
  have hN500 : 500 ≤ N := by
    by_contra hlt
    have h1 : 2 * (N : ℝ) + 1 ≤ 999 := by exact_mod_cast (by omega : 2 * N + 1 ≤ 999)
    linarith
  have hN500R : (500 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN500
  have hc1 : 1 ≤ cTildeLink ⊔ 1 := le_max_right _ _
  have hc1_nn : 0 ≤ cTildeLink ⊔ 1 := zero_le_one.trans hc1
  have hML1 : 1 ≤ ML := le_max_right _ _
  have hL0_ML : L₀ ≤ ML := sup_le (le_trans (le_max_left _ _) (le_max_left _ _)) hML1
  have hL1_ML : L₁ ≤ ML := sup_le (le_trans (le_max_right _ _) (le_max_left _ _)) hML1
  have hsq_bd : (240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ)) ^ 2 ≤ τ ^ 2 := by
    calc (240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ)) ^ 2
        = 57600 * ((cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2) := by ring
      _ ≤ 60000 * ((cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2) := by gcongr; norm_num
      _ ≤ constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2)
            (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) := by
          rw [constCThm2_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ ≤ τ ^ 2 := hτ_ge
  have h240 : 240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ) ≤ τ := by
    have h1 := Real.sqrt_le_sqrt hsq_bd
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hτ_pos.le] at h1
  have hτ_12e4 : 120000 ≤ τ := by
    calc (120000 : ℝ) = 240 * 1 ^ 2 * 1 * 500 := by norm_num
      _ ≤ 240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ) := by gcongr
      _ ≤ τ := h240
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
  have he1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he2_le : Real.exp 2 ≤ 9 := by
    have h : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    nlinarith [Real.exp_pos 1]
  have he3_le : Real.exp 3 ≤ 27 := by
    have h : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    calc Real.exp 3 = (Real.exp 1) ^ 3 := h
      _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1_le 3
      _ = 27 := by norm_num
  have hcT_sq : cTildeLink ≤ (cTildeLink ⊔ 1) ^ 2 :=
    (le_max_left cTildeLink 1).trans (le_self_pow₀ hc1 (by norm_num))
  have hτ_cT : 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink ≤ τ := by
    calc 8 * Real.sqrt 2 * Real.exp 3 * cTildeLink
        ≤ 8 * 2 * 27 * (cTildeLink ⊔ 1) ^ 2 := by gcongr
      _ = 432 * (cTildeLink ⊔ 1) ^ 2 := by ring
      _ ≤ 240 * (cTildeLink ⊔ 1) ^ 2 * (1 * 500) := by
          have : (432 : ℝ) ≤ 240 * 500 := by norm_num
          nlinarith [sq_nonneg (cTildeLink ⊔ 1)]
      _ ≤ 240 * (cTildeLink ⊔ 1) ^ 2 * (ML * (N : ℝ)) := by gcongr
      _ ≤ τ := by linarith [h240]
  have hΘ_bd : ∀ θ ∈ Θ, 2 * Real.sqrt 2 * max 1 |θ| ≤ τ := fun θ hθ ↦ by
    have h1 : 2 * Real.sqrt 2 * 1 ≤ τ := by linarith
    have hθ_sq : θ ^ 2 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := le_csSup hΘ_bdd ⟨θ, hθ, rfl⟩
    have hsup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := (sq_nonneg θ).trans hθ_sq
    have hsq_θ : (2 * Real.sqrt 2 * |θ|) ^ 2 ≤ τ ^ 2 := by
      calc (2 * Real.sqrt 2 * |θ|) ^ 2 = 8 * θ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring
        _ ≤ 60000 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by nlinarith
        _ ≤ constCThm2 * max ((cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2)
              (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) := by
            rw [constCThm2_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        _ ≤ τ ^ 2 := hτ_ge
    have h2 : 2 * Real.sqrt 2 * |θ| ≤ τ := by
      have hs := Real.sqrt_le_sqrt hsq_θ
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hτ_pos.le] at hs
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le h1 h2
  have hτ_L0 : 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ * (N : ℝ) ≤ τ := by
    have h72 : 8 * Real.exp 2 ≤ 240 := by linarith
    calc 8 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ * (N : ℝ)
        ≤ 240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ) := by gcongr
      _ ≤ τ := h240
  have hL0_sq : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ) ≤ τ ^ 2 := by
    have hc4 : (cTildeLink ⊔ 1) ^ 2 ≤ (cTildeLink ⊔ 1) ^ 4 :=
      pow_le_pow_right₀ hc1 (by norm_num : 2 ≤ 4)
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ)
        ≤ 144 * (cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2 := by gcongr; linarith
      _ ≤ (240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ)) ^ 2 := by
          nlinarith [pow_nonneg hc1_nn 4, sq_nonneg ML, sq_nonneg (N : ℝ)]
      _ ≤ τ ^ 2 := hsq_bd
  have hL1_sq : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₁ ^ 2 * (N : ℝ) ≤ τ ^ 2 := by
    have hc4 : (cTildeLink ⊔ 1) ^ 2 ≤ (cTildeLink ⊔ 1) ^ 4 :=
      pow_le_pow_right₀ hc1 (by norm_num : 2 ≤ 4)
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₁ ^ 2 * (N : ℝ)
        ≤ 144 * (cTildeLink ⊔ 1) ^ 4 * ML ^ 2 * (N : ℝ) ^ 2 := by gcongr; linarith
      _ ≤ (240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ)) ^ 2 := by
          nlinarith [pow_nonneg hc1_nn 4, sq_nonneg ML, sq_nonneg (N : ℝ)]
      _ ≤ τ ^ 2 := hsq_bd
  have habs_exp : 12 * Real.exp (-(τ / L₀) / 8) ≤ (1 / 2 : ℝ) * constCLinkB cLink *
      Real.exp (-((2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
    let u : ℝ := (2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹)
    have hu_le : u ≤ 30 * (N : ℝ) := by
      have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (2 * Real.exp 1)⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hrpow : (2 * (N : ℝ) + 1) ^ ((2 * (1 + cLink) : ℝ)⁻¹) ≤ 2 * (N : ℝ) + 1 := by
        have hb1 : (2 * (1 + cLink) : ℝ)⁻¹ ≤ 1 := by
          rw [inv_eq_one_div, div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ 2 * (1 + cLink))
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hb1
      calc u ≤ (1 / 4 : ℝ) * (2 * (N : ℝ) + 1) :=
            mul_le_mul hinv hrpow (by positivity) (by norm_num)
        _ ≤ 30 * (N : ℝ) := by linarith
    have hr8 : 30 * (N : ℝ) ≤ (τ / L₀) / 8 := by
      have hL0_pos : 0 < L₀ := zero_lt_one.trans_le (le_max_right _ _)
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hL0_pos]
      calc 30 * (N : ℝ) * 8 * L₀ = 240 * 1 ^ 2 * L₀ * (N : ℝ) := by ring
        _ ≤ 240 * (cTildeLink ⊔ 1) ^ 2 * ML * (N : ℝ) := by gcongr
        _ ≤ τ := h240
    have hexp_le : Real.exp (-(τ / L₀) / 8) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by linarith)
    have h12 : (12 : ℝ) ≤ (1 / 2 : ℝ) * constCLinkB cLink := by linarith
    exact mul_le_mul h12 hexp_le (Real.exp_pos _).le (by positivity)
  exact ⟨hN500, h240, hτ_cT, hΘ_bd, hτ_L0, hL0_sq, hL1_sq, habs_exp⟩

/-! ### Gaussian proposal kernel and piecewise rejection-sampling reduction -/

/-- Gaussian proposal density $d(y \mid x) = \frac{1}{2\sqrt{2\pi}}
\exp(-(y - f(x/\tau))^2 / 8)$ of $\mathcal{N}(f(x/\tau), 4)$. -/
def nonlinearProposalDensity (f : ℝ → ℝ) (τ y x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (f (x / τ)) 4 y

theorem nonlinearProposalDensity_def (f : ℝ → ℝ) (τ y x : ℝ) :
    nonlinearProposalDensity f τ y x = ProbabilityTheory.gaussianPDFReal (f (x / τ)) 4 y := rfl

theorem nonlinearProposalDensity_eq (f : ℝ → ℝ) (τ y x : ℝ) :
    nonlinearProposalDensity f τ y x =
      (2 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (x / τ)) ^ 2 / 8)) := by
  rw [nonlinearProposalDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  have h4 : (2 : ℝ) * Real.pi * ((4 : ℝ≥0) : ℝ) = 2 ^ 2 * (2 * Real.pi) := by norm_num; ring
  have h8 : (2 : ℝ) * ((4 : ℝ≥0) : ℝ) = 8 := by norm_num
  dsimp only
  rw [h4, h8, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, neg_div]

theorem nonlinearProposalDensity_nonneg (f : ℝ → ℝ) (τ y x : ℝ) :
    0 ≤ nonlinearProposalDensity f τ y x :=
  ProbabilityTheory.gaussianPDFReal_nonneg (f (x / τ)) 4 y

theorem measurable_uncurry_nonlinearProposalDensity {f : ℝ → ℝ} (hf : Measurable f) (τ : ℝ) :
    Measurable (Function.uncurry (nonlinearProposalDensity f τ)) :=
  ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
    ((hf.comp (measurable_snd.div_const τ)).prodMk
      ((measurable_const : Measurable fun _ : ℝ × ℝ ↦ (4 : ℝ≥0)).prodMk measurable_fst))

theorem integrable_nonlinearProposalDensity (f : ℝ → ℝ) (τ x : ℝ) :
    Integrable (fun y : ℝ ↦ nonlinearProposalDensity f τ y x) volume :=
  ProbabilityTheory.integrable_gaussianPDFReal (f (x / τ)) 4

theorem integral_nonlinearProposalDensity_eq_one (f : ℝ → ℝ) (τ x : ℝ) :
    (∫ y : ℝ, nonlinearProposalDensity f τ y x) = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one (f (x / τ)) (by norm_num)

/-- Gaussian proposal Markov kernel $\mathcal{D}(\cdot \mid x) = \mathcal{N}(f(x/\tau), 4)$
(falling back to $\mathcal{N}(0, 1)$ when $f$ is not measurable). -/
def nonlinearProposalKernel (f : ℝ → ℝ) (τ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  @dite _ (Measurable f) (Classical.propDecidable _)
    (fun hf ↦
      { toFun := fun x ↦ ProbabilityTheory.gaussianReal (f (x / τ)) 4
        measurable' := ProbabilityTheory.measurable_gaussianReal.comp
          ((hf.comp (measurable_id.div_const τ)).prodMk measurable_const) })
    (fun _ ↦ ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1))

instance instIsMarkovKernelNonlinearProposalKernel (f : ℝ → ℝ) (τ : ℝ) :
    IsMarkovKernel (nonlinearProposalKernel f τ) := by
  by_cases hf : Measurable f
  · rw [nonlinearProposalKernel, dite_eq_left hf]
    exact ⟨fun x ↦ inferInstanceAs
      (IsProbabilityMeasure (ProbabilityTheory.gaussianReal (f (x / τ)) 4))⟩
  · rw [nonlinearProposalKernel, dite_eq_right hf]
    infer_instance

theorem nonlinearProposalKernel_apply_eq_gaussianReal {f : ℝ → ℝ} (hf : Measurable f)
    (τ x : ℝ) :
    nonlinearProposalKernel f τ x = ProbabilityTheory.gaussianReal (f (x / τ)) 4 := by
  rw [nonlinearProposalKernel, dite_eq_left hf]; rfl

theorem nonlinearProposalKernel_apply {f : ℝ → ℝ} (hf : Measurable f) (τ x : ℝ) :
    nonlinearProposalKernel f τ x =
      volume.withDensity fun y ↦ ENNReal.ofReal (nonlinearProposalDensity f τ y x) := by
  rw [nonlinearProposalKernel_apply_eq_gaussianReal hf τ x,
    ProbabilityTheory.gaussianReal_of_var_ne_zero (f (x / τ)) (by norm_num),
    ProbabilityTheory.gaussianPDF_def]
  rfl

/-- Rejection-sampling Markov reduction $\mathsf{K}$: runs `T`
iterations of rejection sampling with envelope $4\sqrt{2\pi}$ and proposal $\mathcal{N}(f(x/\tau),
4)$ when $|x| \le \tau$, and returns $0$ otherwise. -/
def nonlinearReductionKernel (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) : ProbabilityTheory.Kernel ℝ ℝ :=
  ProbabilityTheory.Kernel.piecewise (s := Set.Icc (-τ) τ) measurableSet_Icc
    (rejKernel (nonlinearProposalKernel f τ) (nonlinearProposalDensity f τ)
      (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) (4 * Real.sqrt (2 * Real.pi)) 0 T)
    (ProbabilityTheory.Kernel.const ℝ (Measure.dirac 0))

theorem nonlinearReductionKernel_eq (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    nonlinearReductionKernel f τ N T =
      ProbabilityTheory.Kernel.piecewise (s := Set.Icc (-τ) τ) measurableSet_Icc
        (rejKernel (nonlinearProposalKernel f τ) (nonlinearProposalDensity f τ)
          (truncSignedKernel N 1 (nonlinearTargetDensity f τ)) (4 * Real.sqrt (2 * Real.pi)) 0 T)
        (ProbabilityTheory.Kernel.const ℝ (Measure.dirac 0)) := rfl

instance instIsMarkovKernelNonlinearReductionKernel (f : ℝ → ℝ) (τ : ℝ) (N T : ℕ) :
    IsMarkovKernel (nonlinearReductionKernel f τ N T) := by
  dsimp only [nonlinearReductionKernel]
  exact ProbabilityTheory.Kernel.IsMarkovKernel.piecewise

theorem nonlinearReductionKernel_apply_of_abs_le {f : ℝ → ℝ} {τ x : ℝ} (N T : ℕ)
    (hx : |x| ≤ τ) :
    nonlinearReductionKernel f τ N T x =
      rejKernel (nonlinearProposalKernel f τ) (nonlinearProposalDensity f τ)
        (truncSignedKernel N 1 (nonlinearTargetDensity f τ))
        (4 * Real.sqrt (2 * Real.pi)) 0 T x := by
  have hx' : x ∈ Set.Icc (-τ) τ := abs_le.mp hx
  rw [nonlinearReductionKernel, ProbabilityTheory.Kernel.piecewise_apply, ite_eq_left hx']

theorem nonlinearReductionKernel_apply_of_lt_abs {f : ℝ → ℝ} {τ x : ℝ} (N T : ℕ)
    (hx : τ < |x|) :
    nonlinearReductionKernel f τ N T x = Measure.dirac 0 := by
  have hx' : x ∉ Set.Icc (-τ) τ := fun h ↦ hx.not_ge (abs_le.mpr h)
  rw [nonlinearReductionKernel, ProbabilityTheory.Kernel.piecewise_apply, ite_eq_right hx',
    ProbabilityTheory.Kernel.const_apply]

/-! ### Envelope domination on `|x| ≤ τ` -/

/-- Pointwise envelope bound `max (S y x) 0 ≤ (4 * √(2π)) * d y x` on `|x| ≤ τ`. -/
theorem nonlinearTarget_envelope_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {cTildeLink τ : ℝ} (hcT : 0 < cTildeLink) (hτ_pos : 0 < τ) (N : ℕ)
    (hL_bd : 16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 *
      (linkL f cTildeLink (2 * N) ⊔ 1) ^ 2 * (N : ℝ) ≤ τ ^ 2)
    {x : ℝ} (hx : |x| ≤ τ) (y : ℝ) :
    max (truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x) 0 ≤
      (4 * Real.sqrt (2 * Real.pi)) * nonlinearProposalDensity f τ y x := by
  let v := nonlinearTargetDensity f τ
  let d := nonlinearProposalDensity f τ
  let L₀ : ℝ := linkL f cTildeLink (2 * N) ⊔ 1
  have hcT_le : cTildeLink ^ 2 ≤ (cTildeLink ⊔ 1) ^ 2 :=
    pow_le_pow_left₀ hcT.le (le_max_left _ _) 2
  have hd_nn : 0 ≤ d y x := nonlinearProposalDensity_nonneg f τ y x
  have hx_div : |x / τ| ≤ 1 := by rw [abs_div, abs_of_pos hτ_pos]; exact (div_le_one hτ_pos).mpr hx
  have hv_le_2d : v y x ≤ 2 * d y x := by
    rw [show v y x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (x / τ)) ^ 2 / 2)) from
        ntd_eq ..,
      show d y x = (2 * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - f (x / τ)) ^ 2 / 8)) from
        nonlinearProposalDensity_eq ..]
    have hexp : Real.exp (-((y - f (x / τ)) ^ 2 / 2)) ≤ Real.exp (-((y - f (x / τ)) ^ 2 / 8)) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg (y - f (x / τ))])
    have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ = 2 * (2 * Real.sqrt (2 * Real.pi))⁻¹ := by
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) zero_le_two
  have hterm : ∀ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
      |iteratedDeriv (2 * k) (fun t ↦ v y t) x| ≤
      2 * Real.sqrt (2 * Real.pi) * d y x * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hbd := aux_derivative_bound_nonlinear hf hcT hτ_pos (by omega : 1 ≤ 2 * k) y x
    have hexp_d : Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) ≤
        2 * Real.sqrt (2 * Real.pi) * d y x := by
      have h1 : Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) =
          Real.exp (-((y - f (x / τ)) ^ 2 / 4)) := by
        rw [div_pow, Real.sq_sqrt zero_le_two]; congr 1; ring
      have h2 : Real.exp (-((y - f (x / τ)) ^ 2 / 4)) ≤
          Real.exp (-((y - f (x / τ)) ^ 2 / 8)) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg (y - f (x / τ))])
      have h3 : 2 * Real.sqrt (2 * Real.pi) * d y x = Real.exp (-((y - f (x / τ)) ^ 2 / 8)) := by
        dsimp only [d]; rw [nonlinearProposalDensity_eq]
        have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne]
      rw [h1, h3]; exact h2
    have hS_le : max ((∑ j ∈ Finset.Icc 1 (2 * k),
        |iteratedDeriv j f (x / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ (2 * k)) 1 ≤ L₀ ^ (2 * k) :=
      max_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((sum_iteratedDeriv_div_le_linkL hf cTildeLink (2 * k) hx_div).trans
          ((linkL_mono hf hcT.le (by omega : 2 * k ≤ 2 * N)).trans (le_max_left _ _))) _)
        (one_le_pow₀ (le_max_right _ _))
    have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ k :=
      (factorial_div_doubleFactorial_le k).trans
        (pow_le_pow_left₀ (by positivity) (by gcongr; exact_mod_cast hk.2) k)
    have hbase : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 / τ ^ 2 ≤ 1 / 2 := by
      have h1 : 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 ≤
          (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ)) := by
        calc 8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2
            = (1 / 2 : ℝ) * (16 * Real.exp 2 * cTildeLink ^ 2 * L₀ ^ 2 * (N : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (16 * Real.exp 2 * (cTildeLink ⊔ 1) ^ 2 * L₀ ^ 2 * (N : ℝ)) := by
              gcongr
      rw [div_le_iff₀ (sq_pos_of_pos hτ_pos)]; linarith only [h1, hL_bd]
    have hexp2k : Real.exp ((2 * k : ℕ) : ℝ) = (Real.exp 2) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (1 / (((2 * k)‼ : ℕ) : ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x|
        ≤ (1 / (((2 * k)‼ : ℕ) : ℝ)) * (Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) *
            ((2 * cTildeLink) ^ (2 * k) / τ ^ (2 * k)) * ((2 * k)! : ℝ) *
            Real.exp ((2 * k : ℕ) : ℝ) * max _ 1) := by gcongr
      _ = Real.exp (-(((f (x / τ) - y) / Real.sqrt 2) ^ 2 / 2)) *
            ((((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) *
              ((2 * cTildeLink / τ) ^ (2 * k) * Real.exp ((2 * k : ℕ) : ℝ)) * max _ 1) := by
            rw [div_pow]; ring
      _ ≤ (2 * Real.sqrt (2 * Real.pi) * d y x) *
            ((2 * (N : ℝ)) ^ k * ((2 * cTildeLink / τ) ^ (2 * k) * (Real.exp 2) ^ k) *
              L₀ ^ (2 * k)) := by rw [hexp2k]; gcongr
      _ = 2 * Real.sqrt (2 * Real.pi) * d y x *
            (8 * Real.exp 2 * cTildeLink ^ 2 * (N : ℝ) * L₀ ^ 2 / τ ^ 2) ^ k := by
            congr 1
            rw [pow_mul _ 2 k, pow_mul L₀ 2 k, div_pow, mul_pow, mul_pow]
            simp only [← mul_pow]; congr 1; ring
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * d y x * (1 / 2 : ℝ) ^ k := by gcongr
  have hS_le : truncSignedKernel N 1 v y x ≤ (4 * Real.sqrt (2 * Real.pi)) * d y x := by
    have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
    have hdecomp : truncSignedKernel N 1 v y x = v y x + ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k) (fun t ↦ v y t) x := by
      rw [tsk_eq, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
      rw [add_comm]; congr 1
      exact Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun _ _ ↦ by ring)
    have hsum_le : ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
          iteratedDeriv (2 * k) (fun t ↦ v y t) x ≤ 2 * Real.sqrt (2 * Real.pi) * d y x := by
      calc ∑ k ∈ Finset.Icc 1 N, ((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun t ↦ v y t) x
          ≤ ∑ k ∈ Finset.Icc 1 N, |((-1 : ℝ) ^ k / (((2 * k)‼ : ℕ) : ℝ)) *
              iteratedDeriv (2 * k) (fun t ↦ v y t) x| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ k ∈ Finset.Icc 1 N, (1 / (((2 * k)‼ : ℕ) : ℝ)) *
              |iteratedDeriv (2 * k) (fun t ↦ v y t) x| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_nonneg (Nat.cast_nonneg _), one_div]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, 2 * Real.sqrt (2 * Real.pi) * d y x * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum hterm
        _ = 2 * Real.sqrt (2 * Real.pi) * d y x * ∑ k ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ k := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * Real.sqrt (2 * Real.pi) * d y x * 1 := by gcongr; exact geom_Icc_half_le_one N
        _ = 2 * Real.sqrt (2 * Real.pi) * d y x := mul_one _
    have h1pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    calc truncSignedKernel N 1 v y x
        ≤ 2 * d y x + 2 * Real.sqrt (2 * Real.pi) * d y x := by rw [hdecomp]; linarith
      _ = (2 * 1) * d y x + 2 * Real.sqrt (2 * Real.pi) * d y x := by ring
      _ ≤ (2 * Real.sqrt (2 * Real.pi)) * d y x + 2 * Real.sqrt (2 * Real.pi) * d y x := by gcongr
      _ = 4 * Real.sqrt (2 * Real.pi) * d y x := by ring
  exact max_le hS_le (by positivity)

end Papers.arxiv_2510_07250
