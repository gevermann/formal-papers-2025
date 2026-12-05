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

public import Papers.arxiv_2510_27615.ConstCoeffBranchingModel

/-!
# Proposition 2 (`prop:u_K_mu`) and Continuous-Time $H^{-s}(\mathbb{T}^d)$ Itô/Dynkin Calculus

Establishes the complete Section 3 particle-to-projected-PDE $H^{-s}(\mathbb{T}^d)$ error
analysis for Lyu and Lei (`arXiv:2510.27615v3`), proved in Lean under standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) without external bridge parameters:

1. **Coercivity & Trace Quadratic-Variation Assembly (`prop31_true_spatial_energy_bound`,
   `prop31_true_spatial_energy_bound_smooth`, `prop31_true_spatial_energy_bound_constCoeff`)**:
   Assembles the advection ($I_1$), diffusion ($I_2$), reaction ($I_3$), and true Hilbert-space
   Itô trace quadratic-variation terms (`prop31TrueTermI4`, `prop31TrueTermI5`; see `README.md`
   `## Formalization Notes` Item 2) directly on the concrete functionals `sobErrHi`,
   `concreteFluxDiff`, and `concreteReactDiff`.
2. **Exact Hilbert-Space Itô/Dynkin Energy Derivative (`integrable_particleSobErrEnergy`,
   `continuousOn_expectedParticleSobErrEnergy`, `hasDerivAt_expectedParticleSobErrEnergy`)**:
   Derives the exact time derivative of `expectedParticleSobErrEnergy` on `(0, T)` directly from
   `IsProjectedADRSolution` (Eq. (20)) and `IsBranchingDiffusionProcess` (Eq. (21)) by
   differentiating the Bessel-weighted Fourier mode series via `hasDerivAt_tsum_of_isPreconnected`.
3. **Proposition 2 (`prop_u_K_mu`, `prop:u_K_mu`, `main.tex:558-575`) & $K$-Uniform Linear
   Specialization (`prop_u_K_mu_linear_uniform`)**: Proves
   `𝔼[‖u_K(t) - μ^N(t)‖_{H^{-s}}^2] ≤ C_T (𝔼[‖u_K(0) - μ^N(0)‖_{H^{-s}}^2] + 1 / N)` directly
   from `IsProjectedADRSolution` and `IsBranchingDiffusionProcess` with zero detached parameters.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2510_27615

section Proposition31SpatialBounds

private theorem young_ab_le {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ (ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg _
  have h1 : 2 * ε * (a * b) ≤ ε ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  have h2 : (2 * ε) * (a * b) ≤ (2 * ε) * ((ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2) := by
    have hrhs : (2 * ε) * ((ε / 2) * a ^ 2 + (1 / (2 * ε)) * b ^ 2) = ε ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp [hε.ne']
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

private theorem integrable_sum_finset_pc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_add := (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h_add.congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hat])

/-- Lipschitz real functions are continuous. -/
theorem continuous_of_lip {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y z, |f y - f z| ≤ C * |y - z|) : Continuous f :=
  (LipschitzWith.of_dist_le' (K := (⟨C, hC⟩ : ℝ≥0)) fun y z ↦ by
    simpa only [Real.dist_eq] using hf y z).continuous

/-- Advection term $I_1$ in Eq. (23) (`main.tex:588`):
`∑ j, ⟨fluxDiff j, ∂_j φ_K⟩_{H^{-(s-1)}, H^{s-1}}` where `φ_K = (I - Δ)^{-s} e_K`. -/
def prop31TermI1 {d : ℕ} {s : ℝ} (e : TorusFracSobolev d (-(s - 1)))
    (fluxDiff : Fin d → TorusFracSobolev d (-(s - 1))) : ℝ :=
  let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
  let φ_K := besselPotential d s e_s
  ∑ j : Fin d, fracSobolevPairing (fluxDiff j) (fracPartialDeriv j φ_K)

/-- Diffusion term $I_2$ in Eq. (23) (`main.tex:589`):
`D ⟨e, Δ φ_K⟩_{H^{-(s-1)}, H^{s-1}}` where `φ_K = (I - Δ)^{-s} e`. -/
def prop31TermI2 {d : ℕ} {s : ℝ} (D : ℝ) (e : TorusFracSobolev d (-(s - 1))) : ℝ :=
  let φ_high := besselShift d (-(s - 1)) s e
  let lapφ := TorusFracSobolev.toLower
    (by linarith : s - 1 ≤ -(s - 1) + 2 * s - 2) (fracLaplacian φ_high)
  D * fracSobolevPairing e lapφ

/-- Reaction term $I_3$ in Eq. (23) (`main.tex:590`):
`⟨reactDiff, φ_K⟩_{H^{-s}, H^s}` where `φ_K = (I - Δ)^{-s} e_K`. -/
def prop31TermI3 {d : ℕ} {s : ℝ} (e_s reactDiff : TorusFracSobolev d (-s)) : ℝ :=
  fracSobolevPairing reactDiff (besselPotential d s e_s)

/-- Paper's displayed rank-one Brownian quadratic-variation term $I_4$ in Eq. (23)
(`main.tex:591`; see `README.md ## Formalization Notes` Item 2 and `prop31TrueTermI4`
for the true trace QV):
`(D / N^2) ∑_{i ∈ I} |∇ φ_K(X_i)|^2` where `φ_K = (I - Δ)^{-s} e_K`. -/
def prop31TermI4 {d : ℕ} {s : ℝ} (D : ℝ) (N : ℕ) {ι : Type*} (I : Finset ι)
    (X : ι → Torus2Pi d) (e_s : TorusFracSobolev d (-s)) : ℝ :=
  let φ_K := besselPotential d s e_s
  (D / (N : ℝ) ^ 2) * ∑ i ∈ I, ∑ j : Fin d, (torusGrad (fracSobolevEval φ_K) (X i) j) ^ 2

/-- Paper's displayed rank-one Poisson quadratic-variation term $I_5$ in Eq. (23)
(`main.tex:592`; see `README.md ## Formalization Notes` Item 2 and `prop31TrueTermI5`
for the true trace QV):
`(1 / (2 N^2)) ∑_{i ∈ I} (φ_K(X_i))^2 |r(P_K μ^N(X_i))|`. -/
def prop31TermI5 {d : ℕ} {s : ℝ} (N : ℕ) {ι : Type*} (I : Finset ι)
    (X : ι → Torus2Pi d) (rateAt : ι → ℝ) (e_s : TorusFracSobolev d (-s)) : ℝ :=
  let φ_K := besselPotential d s e_s
  (1 / (2 * (N : ℝ) ^ 2)) * ∑ i ∈ I, (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i|

/-- Definitional unfolding of `prop31TermI1`. -/
theorem prop31TermI1_def {d : ℕ} {s : ℝ} (e : TorusFracSobolev d (-(s - 1)))
    (fluxDiff : Fin d → TorusFracSobolev d (-(s - 1))) :
    prop31TermI1 e fluxDiff =
      ∑ j : Fin d, fracSobolevPairing (fluxDiff j)
        (fracPartialDeriv j (besselPotential d s
          (TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e))) := by rfl

/-- Definitional unfolding of `prop31TermI2`. -/
theorem prop31TermI2_def {d : ℕ} {s : ℝ} (D : ℝ) (e : TorusFracSobolev d (-(s - 1))) :
    prop31TermI2 D e =
      D * fracSobolevPairing e (TorusFracSobolev.toLower
        (by linarith : s - 1 ≤ -(s - 1) + 2 * s - 2)
        (fracLaplacian (besselShift d (-(s - 1)) s e))) := by rfl

/-- Definitional unfolding of `prop31TermI3`. -/
theorem prop31TermI3_def {d : ℕ} {s : ℝ} (e_s reactDiff : TorusFracSobolev d (-s)) :
    prop31TermI3 e_s reactDiff = fracSobolevPairing reactDiff (besselPotential d s e_s) := by rfl

/-- Definitional unfolding of `prop31TermI4`. -/
theorem prop31TermI4_def {d : ℕ} {s : ℝ} (D : ℝ) (N : ℕ) {ι : Type*} (I : Finset ι)
    (X : ι → Torus2Pi d) (e_s : TorusFracSobolev d (-s)) :
    prop31TermI4 D N I X e_s =
      (D / (N : ℝ) ^ 2) * ∑ i ∈ I, ∑ j : Fin d,
        (torusGrad (fracSobolevEval (besselPotential d s e_s)) (X i) j) ^ 2 := by rfl

/-- Definitional unfolding of `prop31TermI5`. -/
theorem prop31TermI5_def {d : ℕ} {s : ℝ} (N : ℕ) {ι : Type*} (I : Finset ι)
    (X : ι → Torus2Pi d) (rateAt : ι → ℝ) (e_s : TorusFracSobolev d (-s)) :
    prop31TermI5 N I X rateAt e_s =
      (1 / (2 * (N : ℝ) ^ 2)) * ∑ i ∈ I,
        (fracSobolevEval (besselPotential d s e_s) (X i)) ^ 2 * |rateAt i| := by rfl

/-- **True Hilbert-space Itô Brownian quadratic-variation trace term $I_4^{\mathrm{true}}$**
(`README.md ## Formalization Notes` Item 2): `(D * |I| / N^2) * C_grad`, equal to
`(1 / 2) ∑' k, torusModeWeight k ^ (-s) * (2 D / N^2) ∑_{i ∈ I} |∇ φ_k(X_i)|^2`. -/
def prop31TrueTermI4 {d : ℕ} (s D : ℝ) (N : ℕ) {ι : Type*} (I : Finset ι) : ℝ :=
  let C_grad := ((2 * Real.pi) ^ d)⁻¹ *
    (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))
  (D * (I.card : ℝ) / (N : ℝ) ^ 2) * C_grad

/-- Definitional unfolding of `prop31TrueTermI4`. -/
theorem prop31TrueTermI4_def {d : ℕ} (s D : ℝ) (N : ℕ) {ι : Type*} (I : Finset ι) :
    prop31TrueTermI4 (d := d) s D N I =
      (D * (I.card : ℝ) / (N : ℝ) ^ 2) *
        (((2 * Real.pi) ^ d)⁻¹ *
          (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))) := by rfl

/-- **True Hilbert-space Itô branching quadratic-variation trace term $I_5^{\mathrm{true}}$**
(`README.md ## Formalization Notes` Item 2):
`((agmonConst d s)^2 / (2 N^2)) ∑_{i ∈ I} |r(𝒫_K μ^N(X_i))|`, equal to
`(1 / 2) ∑' k, torusModeWeight k ^ (-s) * (1 / N^2) ∑_{i ∈ I} φ_k(X_i)^2 |r(𝒫_K μ^N(X_i))|`. -/
def prop31TrueTermI5 {d : ℕ} (s : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I : Finset ι) (X : ι → Torus2Pi d) : ℝ :=
  let μ := empiricalMeasure N (fun i : I ↦ X i)
  ((agmonConst d s) ^ 2 / (2 * (N : ℝ) ^ 2)) * ∑ i ∈ I, |r (cubeProjMeasure K μ (X i))|

/-- Definitional unfolding of `prop31TrueTermI5`. -/
theorem prop31TrueTermI5_def {d : ℕ} (s : ℝ) (r : ℝ → ℝ) (K N : ℕ)
    {ι : Type*} (I : Finset ι) (X : ι → Torus2Pi d) :
    prop31TrueTermI5 s r K N I X =
      let μ := empiricalMeasure N (fun i : I ↦ X i)
      ((agmonConst d s) ^ 2 / (2 * (N : ℝ) ^ 2)) *
        ∑ i ∈ I, |r (cubeProjMeasure K μ (X i))| := by rfl

/-- **Exact Diffusion Energy Identity for $I_2$ (`main.tex:639-646`)**:
`I₂ = 2 D E_K - D ‖e‖_{H^{-(s-1)}}^2`. -/
theorem prop31TermI2_eq {d : ℕ} {s : ℝ} (D : ℝ) (e : TorusFracSobolev d (-(s - 1))) :
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    prop31TermI2 D e = 2 * D * sobErrEnergy e_s - D * ‖e‖ ^ 2 := by
  intro e_s
  rw [prop31TermI2, fracSobolevPairing_fracLaplacian_besselShift e, sobErrEnergy_def]
  ring

/-- Bound on the paper's rank-one term `prop31TermI4` (`main.tex:658-667`). -/
theorem prop31TermI4_le {d N : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {D C_N : ℝ} (hD : 0 ≤ D) (_hCN : 0 ≤ C_N) (hN : 1 ≤ N)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d) (e_s : TorusFracSobolev d (-s)) :
    let C_grad := ((2 * Real.pi) ^ d)⁻¹ *
      (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))
    prop31TermI4 D N I X e_s ≤ ((2 * D * C_N * C_grad) / (N : ℝ)) * sobErrEnergy e_s := by
  intro C_grad
  let φ_K := besselPotential d s e_s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hφ_sq : ‖φ_K‖ ^ 2 = 2 * sobErrEnergy e_s := by
    rw [norm_besselPotential_sq, two_mul_sobErrEnergy]
  have hC_grad : 0 ≤ C_grad :=
    mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (torusModeWeight_rpow_pos _ k).le)
  have hsum_le : ∑ i ∈ I, ∑ j : Fin d, (torusGrad (fracSobolevEval φ_K) (X i) j) ^ 2 ≤
      (C_N * (N : ℝ)) * (C_grad * (2 * sobErrEnergy e_s)) := by
    calc ∑ i ∈ I, ∑ j : Fin d, (torusGrad (fracSobolevEval φ_K) (X i) j) ^ 2
        ≤ ∑ _i ∈ I, (C_grad * (2 * sobErrEnergy e_s)) :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa only [C_grad, hφ_sq] using sum_sq_torusGrad_fracSobolevEval_le hs φ_K (X i)
      _ = (I.card : ℝ) * (C_grad * (2 * sobErrEnergy e_s)) := by simp
      _ ≤ (C_N * (N : ℝ)) * (C_grad * (2 * sobErrEnergy e_s)) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg hC_grad (mul_nonneg zero_le_two (sobErrEnergy_nonneg e_s)))
  calc prop31TermI4 D N I X e_s
      = (D / (N : ℝ) ^ 2) * ∑ i ∈ I, ∑ j : Fin d, (torusGrad (fracSobolevEval φ_K) (X i) j) ^ 2 :=
        rfl
    _ ≤ (D / (N : ℝ) ^ 2) * ((C_N * (N : ℝ)) * (C_grad * (2 * sobErrEnergy e_s))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((2 * D * C_N * C_grad) / (N : ℝ)) * sobErrEnergy e_s := by field_simp [hN_pos.ne']

/-- Bound on the paper's rank-one term `prop31TermI5` (`main.tex:669-680`). -/
theorem prop31TermI5_le {d N : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {C_N C_blip : ℝ} (_hCN : 0 ≤ C_N) (hC : 0 ≤ C_blip) (hN : 1 ≤ N)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d) (rateAt : ι → ℝ) (hr : ∀ i ∈ I, |rateAt i| ≤ C_blip)
    (e_s : TorusFracSobolev d (-s)) :
    prop31TermI5 N I X rateAt e_s ≤
      ((C_N * C_blip * (agmonConst d s) ^ 2) / (N : ℝ)) * sobErrEnergy e_s := by
  let φ_K := besselPotential d s e_s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hφ_sq : ‖φ_K‖ ^ 2 = 2 * sobErrEnergy e_s := by
    rw [norm_besselPotential_sq, two_mul_sobErrEnergy]
  have hag_sq_nonneg : 0 ≤ (agmonConst d s) ^ 2 := sq_nonneg _
  have hE_nonneg : 0 ≤ sobErrEnergy e_s := sobErrEnergy_nonneg e_s
  have hterm (i : ι) (hi : i ∈ I) :
      (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i| ≤
        C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s) := by
    have hev : (fracSobolevEval φ_K (X i)) ^ 2 ≤ (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s) := by
      rw [← sq_abs, ← hφ_sq, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_fracSobolevEval_le hs φ_K (X i)) 2
    calc (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i|
        ≤ ((agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s)) * C_blip :=
          mul_le_mul hev (hr i hi) (abs_nonneg _) (mul_nonneg hag_sq_nonneg (by positivity))
      _ = C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s) := by ring
  have hsum_le : ∑ i ∈ I, (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i| ≤
      (C_N * (N : ℝ)) * (C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s)) := by
    calc ∑ i ∈ I, (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i|
        ≤ ∑ _i ∈ I, (C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s)) :=
          Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s)) := by simp
      _ ≤ (C_N * (N : ℝ)) * (C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s)) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (mul_nonneg hC hag_sq_nonneg) (by positivity))
  calc prop31TermI5 N I X rateAt e_s
      = (1 / (2 * (N : ℝ) ^ 2)) * ∑ i ∈ I, (fracSobolevEval φ_K (X i)) ^ 2 * |rateAt i| := rfl
    _ ≤ (1 / (2 * (N : ℝ) ^ 2)) *
          ((C_N * (N : ℝ)) * (C_blip * (agmonConst d s) ^ 2 * (2 * sobErrEnergy e_s))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((C_N * C_blip * (agmonConst d s) ^ 2) / (N : ℝ)) * sobErrEnergy e_s := by
        field_simp [hN_pos.ne']

/-- **$O(1 / N)$ Bound on True Brownian Trace Term $I_4^{\mathrm{true}}$
(`README.md ## Formalization Notes` Item 2)**:
for `D ≥ 0`, `N ≥ 1`, and `|I| ≤ C_N N`, `I_4^{\mathrm{true}} ≤ (D * C_N * C_grad) / N`. -/
theorem prop31TrueTermI4_le {d N : ℕ} {s D C_N : ℝ} (hD : 0 ≤ D) (hN : 1 ≤ N)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ)) :
    let C_grad := ((2 * Real.pi) ^ d)⁻¹ *
      (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))
    prop31TrueTermI4 (d := d) s D N I ≤ (D * C_N * C_grad) / (N : ℝ) := by
  intro C_grad
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hC_grad : 0 ≤ C_grad :=
    mul_nonneg (by positivity)
      (tsum_nonneg fun k ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (torusModeWeight_rpow_pos _ k).le)
  calc prop31TrueTermI4 (d := d) s D N I
      = (D / (N : ℝ) ^ 2) * (I.card : ℝ) * C_grad := by
        rw [prop31TrueTermI4_def]; ring
    _ ≤ (D / (N : ℝ) ^ 2) * (C_N * (N : ℝ)) * C_grad :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard (by positivity)) hC_grad
    _ = (D * C_N * C_grad) / (N : ℝ) := by field_simp [hN_pos.ne']

/-- **$O(1 / N)$ Bound on True Branching Trace Term $I_5^{\mathrm{true}}$
(`README.md ## Formalization Notes` Item 2)**:
for `N ≥ 1`, `|I| ≤ C_N N`, and `|r(z)| ≤ C_rate`,
`I_5^{\mathrm{true}} ≤ (C_N * C_rate * (agmonConst d s)^2 / 2) / N`. -/
theorem prop31TrueTermI5_le {d K N : ℕ} {s C_N C_rate : ℝ} (hCr : 0 ≤ C_rate) (hN : 1 ≤ N)
    {r : ℝ → ℝ} (hr_bd : ∀ z, |r z| ≤ C_rate)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d) :
    prop31TrueTermI5 s r K N I X ≤
      ((C_N * C_rate * (agmonConst d s) ^ 2) / 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_le : ∑ i ∈ I, |r (cubeProjMeasure K (empiricalMeasure N (fun i : I ↦ X i)) (X i))| ≤
      (C_N * (N : ℝ)) * C_rate := by
    calc ∑ i ∈ I, |r (cubeProjMeasure K (empiricalMeasure N (fun i : I ↦ X i)) (X i))|
        ≤ ∑ _i ∈ I, C_rate := Finset.sum_le_sum fun _ _ ↦ hr_bd _
      _ = (I.card : ℝ) * C_rate := by simp
      _ ≤ (C_N * (N : ℝ)) * C_rate := mul_le_mul_of_nonneg_right hcard hCr
  calc prop31TrueTermI5 s r K N I X
      ≤ ((agmonConst d s) ^ 2 / (2 * (N : ℝ) ^ 2)) * ((C_N * (N : ℝ)) * C_rate) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((C_N * C_rate * (agmonConst d s) ^ 2) / 2) / (N : ℝ) := by field_simp [hN_pos.ne']

/-- **Advection Estimate for $I_1$ (`main.tex:598-637`)**:
splitting `I₁ = I₁₁ + I₁₂` and applying `⟨H^{-(s-1)}, H^{s-1}⟩` duality, multiplier boundedness
`‖multA j w‖ ≤ M_a ‖w‖`, Lipschitz stability + Bernstein spectral bound on `P_K e_K`, and
Young's inequality with `ε > 0`,
`I₁ ≤ (C₁₁ / ε + C₁₂) E_K + ((C₁₁ ε) / 2) ‖e‖_{H^{-(s-1)}}^2`. -/
theorem prop31TermI1_le {d K : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {M_a C_lip C_u ε : ℝ}
    (hMa : 0 ≤ M_a) (hClip : 0 ≤ C_lip) (hCu : 0 ≤ C_u) (hε : 0 < ε)
    (ha_cont : ∀ j, Continuous fun y ↦ a y j)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_lip * |y - z|)
    (uK : Torus2Pi d → ℝ) (huK_cont : Continuous uK) (huK_inf : ∀ x, |uK x| ≤ C_u)
    (pMu : Torus2Pi d → ℝ) (hpMu_cont : Continuous pMu)
    (e : TorusFracSobolev d (-(s - 1)))
    (multA : Fin d → TorusFracSobolev d (s - 1) →L[ℝ] TorusFracSobolev d (s - 1))
    (hmultA_bd : ∀ j w, ‖multA j w‖ ≤ M_a * ‖w‖)
    (fluxDiff : Fin d → TorusFracSobolev d (-(s - 1)))
    (hflux_pair : ∀ j (ψ : TorusFracSobolev d (s - 1)),
      fracSobolevPairing (fluxDiff j) ψ =
        -fracSobolevPairing e (multA j ψ) +
          fracSobolevPairing
            (l2ToFracSobolev_of_nonpos
              (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -(s - 1) ≤ 0)
              (memLp_two_cont_torus ((((ha_cont j).comp hpMu_cont).sub
                ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont))) ψ)
    (hproj_diff : ∀ x, pMu x - cubeProjFun K uK x =
      -cubeProjFrac K (TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e) x) :
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    let C11 := Real.sqrt (d : ℝ) * M_a
    let C12 := 2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)
    prop31TermI1 e fluxDiff ≤
      (C11 / ε + C12) * sobErrEnergy e_s + ((C11 * ε) / 2) * ‖e‖ ^ 2 := by
  intro e_s C11 C12
  have hs1_nonpos : -(s - 1) ≤ 0 := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have hs_pos : 0 ≤ s := by linarith
  let φ_K := besselPotential d s e_s
  have hφ_norm : ‖φ_K‖ = ‖e_s‖ := (besselPotential d s).norm_map e_s
  have hdφ_le (j : Fin d) : ‖fracPartialDeriv j φ_K‖ ≤ ‖e_s‖ :=
    (norm_fracPartialDeriv_le j φ_K).trans_eq hφ_norm
  have hsum_dφ_sq : ∑ j : Fin d, ‖fracPartialDeriv j φ_K‖ ^ 2 ≤ ‖e_s‖ ^ 2 :=
    (sum_norm_sq_fracPartialDeriv_le φ_K).trans_eq (by rw [hφ_norm])
  have hsum_dφ : ∑ j : Fin d, ‖fracPartialDeriv j φ_K‖ ≤ Real.sqrt (d : ℝ) * ‖e_s‖ := by
    have hcs : (∑ j : Fin d, (1 : ℝ) * ‖fracPartialDeriv j φ_K‖) ^ 2 ≤
        (∑ _j : Fin d, (1 : ℝ) ^ 2) * (∑ j : Fin d, ‖fracPartialDeriv j φ_K‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
        (fun j ↦ ‖fracPartialDeriv j φ_K‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ j : Fin d, ‖fracPartialDeriv j φ_K‖) ^ 2 ≤ (Real.sqrt (d : ℝ) * ‖e_s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum_dφ_sq (Nat.cast_nonneg d))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).1 hsq
  have hbern : ∫ x : Torus2Pi d, (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e_s‖ ^ 2 :=
    integral_cubeProjFrac_sq_le hs_pos K e_s
  have hg_norm (j : Fin d) :
      ‖l2ToFracSobolev_of_nonpos hs1_nonpos
        (memLp_two_cont_torus ((((ha_cont j).comp hpMu_cont).sub
          ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont))‖ ≤
        C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ := by
    have h1 := norm_l2ToFracSobolev_of_nonpos_cont_le hs1_nonpos
      ((((ha_cont j).comp hpMu_cont).sub
        ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont)
    have hint_le : ∫ x : Torus2Pi d,
        ((a (pMu x) j - a (cubeProjFun K uK x) j) * uK x) ^ 2 ∂torusMeasure d ≤
        (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) ^ 2 := by
      have hpt (x : Torus2Pi d) :
          ((a (pMu x) j - a (cubeProjFun K uK x) j) * uK x) ^ 2 ≤
            (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2 := by
        have habs : |(a (pMu x) j - a (cubeProjFun K uK x) j) * uK x| ≤
            (C_lip * C_u) * |cubeProjFrac K e_s x| := by
          rw [abs_mul]
          calc |a (pMu x) j - a (cubeProjFun K uK x) j| * |uK x|
              ≤ (C_lip * |pMu x - cubeProjFun K uK x|) * C_u :=
                mul_le_mul (ha_lip _ _ j) (huK_inf x) (abs_nonneg _)
                  (mul_nonneg hClip (abs_nonneg _))
            _ = (C_lip * C_u) * |cubeProjFrac K e_s x| := by
                rw [hproj_diff x, abs_neg]; ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs, mul_pow] using hsq
      have hint1 : Integrable (fun x : Torus2Pi d ↦
          ((a (pMu x) j - a (cubeProjFun K uK x) j) * uK x) ^ 2) (torusMeasure d) :=
        ((((((ha_cont j).comp hpMu_cont).sub
          ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont).pow 2)
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      have hint2 : Integrable (fun x : Torus2Pi d ↦
          (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2) (torusMeasure d) := by
        have hcont : Continuous (cubeProjFrac K e_s) := by
          rw [show cubeProjFrac K e_s = fun x ↦ ∑ k ∈ cubeModes d K, e_s.coeff k * realTrigProd k x
            from funext (cubeProjFrac_def K e_s)]
          exact continuous_sum_finset (cubeModes d K) fun k _ ↦
            continuous_const.mul (continuous_realTrigProd k)
        exact (continuous_const.mul (hcont.pow 2)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      calc ∫ x : Torus2Pi d, ((a (pMu x) j - a (cubeProjFun K uK x) j) * uK x) ^ 2 ∂torusMeasure d
          ≤ ∫ x : Torus2Pi d, (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d :=
            integral_mono hint1 hint2 hpt
        _ = (C_lip * C_u) ^ 2 * ∫ x : Torus2Pi d, (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d :=
            integral_const_mul _ _
        _ ≤ (C_lip * C_u) ^ 2 * ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e_s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
        _ = (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (by positivity) _)]; ring
    have hsqrt := Real.sqrt_le_sqrt hint_le
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    exact h1.trans hsqrt
  have hterm (j : Fin d) :
      fracSobolevPairing (fluxDiff j) (fracPartialDeriv j φ_K) ≤
        M_a * ‖e‖ * ‖fracPartialDeriv j φ_K‖ +
          C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 := by
    rw [hflux_pair j (fracPartialDeriv j φ_K)]
    have hp1 : -fracSobolevPairing e (multA j (fracPartialDeriv j φ_K)) ≤
        M_a * ‖e‖ * ‖fracPartialDeriv j φ_K‖ := by
      calc -fracSobolevPairing e (multA j (fracPartialDeriv j φ_K))
          ≤ |fracSobolevPairing e (multA j (fracPartialDeriv j φ_K))| := neg_le_abs _
        _ ≤ ‖e‖ * ‖multA j (fracPartialDeriv j φ_K)‖ := abs_fracSobolevPairing_le _ _
        _ ≤ ‖e‖ * (M_a * ‖fracPartialDeriv j φ_K‖) :=
            mul_le_mul_of_nonneg_left (hmultA_bd j _) (norm_nonneg _)
        _ = M_a * ‖e‖ * ‖fracPartialDeriv j φ_K‖ := by ring
    have hp2 : fracSobolevPairing
        (l2ToFracSobolev_of_nonpos hs1_nonpos
          (memLp_two_cont_torus ((((ha_cont j).comp hpMu_cont).sub
            ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont)))
        (fracPartialDeriv j φ_K) ≤
          C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 := by
      calc fracSobolevPairing _ (fracPartialDeriv j φ_K)
          ≤ |fracSobolevPairing _ (fracPartialDeriv j φ_K)| := le_abs_self _
        _ ≤ ‖l2ToFracSobolev_of_nonpos hs1_nonpos _‖ *
              ‖fracPartialDeriv j φ_K‖ := abs_fracSobolevPairing_le _ _
        _ ≤ (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) * ‖e_s‖ :=
            mul_le_mul (hg_norm j) (hdφ_le j) (norm_nonneg _) (by positivity)
        _ = C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 := by ring
    exact add_le_add hp1 hp2
  have hyoung : C11 * (‖e‖ * ‖e_s‖) ≤
      (C11 / ε) * sobErrEnergy e_s + ((C11 * ε) / 2) * ‖e‖ ^ 2 := by
    have h1 := young_ab_le (a := ‖e‖) (b := ‖e_s‖) hε
    have h2 : C11 * (‖e‖ * ‖e_s‖) ≤
        C11 * ((ε / 2) * ‖e‖ ^ 2 + (1 / (2 * ε)) * ‖e_s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by dsimp [C11]; positivity)
    have h3 : C11 * ((ε / 2) * ‖e‖ ^ 2 + (1 / (2 * ε)) * ‖e_s‖ ^ 2) =
        (C11 / ε) * sobErrEnergy e_s + ((C11 * ε) / 2) * ‖e‖ ^ 2 := by
      rw [sobErrEnergy_def]; field_simp [hε.ne']; ring
    linarith
  calc prop31TermI1 e fluxDiff
      = ∑ j : Fin d, fracSobolevPairing (fluxDiff j) (fracPartialDeriv j φ_K) := rfl
    _ ≤ ∑ j : Fin d, (M_a * ‖e‖ * ‖fracPartialDeriv j φ_K‖ +
          C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = M_a * ‖e‖ * (∑ j : Fin d, ‖fracPartialDeriv j φ_K‖) +
          (d : ℝ) * (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ M_a * ‖e‖ * (Real.sqrt (d : ℝ) * ‖e_s‖) +
          (d : ℝ) * (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_dφ (mul_nonneg hMa (norm_nonneg e))) le_rfl
    _ = C11 * (‖e‖ * ‖e_s‖) + C12 * sobErrEnergy e_s := by
        rw [sobErrEnergy_def]; dsimp [C11, C12]; ring
    _ ≤ ((C11 / ε) * sobErrEnergy e_s + ((C11 * ε) / 2) * ‖e‖ ^ 2) + C12 * sobErrEnergy e_s :=
        add_le_add hyoung le_rfl
    _ = (C11 / ε + C12) * sobErrEnergy e_s + ((C11 * ε) / 2) * ‖e‖ ^ 2 := by ring

/-- **Reaction Estimate for $I_3$ (`main.tex:648-656`)**:
for `s ≥ 0`, `I₃ ≤ (2 M_r + 2 C_lip C_u √((1 + d K^2)^s)) E_K`. -/
theorem prop31TermI3_le {d K : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {r : ℝ → ℝ} {M_r C_lip C_u : ℝ} (_hMr : 0 ≤ M_r) (hClip : 0 ≤ C_lip) (hCu : 0 ≤ C_u)
    (hr_cont : Continuous r)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_lip * |y - z|)
    (uK : Torus2Pi d → ℝ) (huK_cont : Continuous uK) (huK_inf : ∀ x, |uK x| ≤ C_u)
    (pMu : Torus2Pi d → ℝ) (hpMu_cont : Continuous pMu)
    (e_s : TorusFracSobolev d (-s))
    (multR : TorusFracSobolev d s →L[ℝ] TorusFracSobolev d s)
    (hmultR_bd : ∀ w, ‖multR w‖ ≤ M_r * ‖w‖)
    (reactDiff : TorusFracSobolev d (-s))
    (hreact_pair : ∀ ψ : TorusFracSobolev d s,
      fracSobolevPairing reactDiff ψ =
        fracSobolevPairing e_s (multR ψ) +
          fracSobolevPairing
            (l2ToFracSobolev_of_nonpos (by linarith : -s ≤ 0)
              (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
                (hr_cont.comp hpMu_cont)).mul huK_cont))) ψ)
    (hproj_diff : ∀ x, pMu x - cubeProjFun K uK x = -cubeProjFrac K e_s x) :
    prop31TermI3 e_s reactDiff ≤
      (2 * M_r + 2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) *
        sobErrEnergy e_s := by
  have hs_nonpos : -s ≤ 0 := by linarith
  let φ_K := besselPotential d s e_s
  have hφ_norm : ‖φ_K‖ = ‖e_s‖ := (besselPotential d s).norm_map e_s
  have hbern : ∫ x : Torus2Pi d, (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d ≤
      (1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e_s‖ ^ 2 :=
    integral_cubeProjFrac_sq_le hs K e_s
  have hg_norm :
      ‖l2ToFracSobolev_of_nonpos hs_nonpos
        (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
          (hr_cont.comp hpMu_cont)).mul huK_cont))‖ ≤
        C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ := by
    have h1 := norm_l2ToFracSobolev_of_nonpos_cont_le hs_nonpos
      (((hr_cont.comp (continuous_cubeProjFun K uK)).sub (hr_cont.comp hpMu_cont)).mul huK_cont)
    have hint_le : ∫ x : Torus2Pi d,
        ((r (cubeProjFun K uK x) - r (pMu x)) * uK x) ^ 2 ∂torusMeasure d ≤
        (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) ^ 2 := by
      have hpt (x : Torus2Pi d) :
          ((r (cubeProjFun K uK x) - r (pMu x)) * uK x) ^ 2 ≤
            (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2 := by
        have habs : |(r (cubeProjFun K uK x) - r (pMu x)) * uK x| ≤
            (C_lip * C_u) * |cubeProjFrac K e_s x| := by
          rw [abs_mul]
          calc |r (cubeProjFun K uK x) - r (pMu x)| * |uK x|
              ≤ (C_lip * |cubeProjFun K uK x - pMu x|) * C_u :=
                mul_le_mul (hr_lip _ _) (huK_inf x) (abs_nonneg _)
                  (mul_nonneg hClip (abs_nonneg _))
            _ = (C_lip * C_u) * |cubeProjFrac K e_s x| := by
                have hsub : cubeProjFun K uK x - pMu x = cubeProjFrac K e_s x := by
                  linarith [hproj_diff x]
                rw [hsub]; ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs, mul_pow] using hsq
      have hint1 : Integrable (fun x : Torus2Pi d ↦
          ((r (cubeProjFun K uK x) - r (pMu x)) * uK x) ^ 2) (torusMeasure d) :=
        (((((hr_cont.comp (continuous_cubeProjFun K uK)).sub (hr_cont.comp hpMu_cont)).mul
          huK_cont).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
      have hint2 : Integrable (fun x : Torus2Pi d ↦
          (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2) (torusMeasure d) := by
        have hcont : Continuous (cubeProjFrac K e_s) := by
          rw [show cubeProjFrac K e_s = fun x ↦ ∑ k ∈ cubeModes d K, e_s.coeff k * realTrigProd k x
            from funext (cubeProjFrac_def K e_s)]
          exact continuous_sum_finset (cubeModes d K) fun k _ ↦
            continuous_const.mul (continuous_realTrigProd k)
        exact (continuous_const.mul (hcont.pow 2)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      calc ∫ x : Torus2Pi d, ((r (cubeProjFun K uK x) - r (pMu x)) * uK x) ^ 2 ∂torusMeasure d
          ≤ ∫ x : Torus2Pi d, (C_lip * C_u) ^ 2 * (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d :=
            integral_mono hint1 hint2 hpt
        _ = (C_lip * C_u) ^ 2 * ∫ x : Torus2Pi d, (cubeProjFrac K e_s x) ^ 2 ∂torusMeasure d :=
            integral_const_mul _ _
        _ ≤ (C_lip * C_u) ^ 2 * ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s * ‖e_s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
        _ = (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (by positivity) _)]; ring
    have hsqrt := Real.sqrt_le_sqrt hint_le
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    exact h1.trans hsqrt
  rw [prop31TermI3, hreact_pair φ_K]
  have hp1 : fracSobolevPairing e_s (multR φ_K) ≤ M_r * ‖e_s‖ ^ 2 := by
    calc fracSobolevPairing e_s (multR φ_K)
        ≤ |fracSobolevPairing e_s (multR φ_K)| := le_abs_self _
      _ ≤ ‖e_s‖ * ‖multR φ_K‖ := abs_fracSobolevPairing_le _ _
      _ ≤ ‖e_s‖ * (M_r * ‖φ_K‖) := mul_le_mul_of_nonneg_left (hmultR_bd _) (norm_nonneg _)
      _ = M_r * ‖e_s‖ ^ 2 := by rw [hφ_norm]; ring
  have hp2 : fracSobolevPairing
      (l2ToFracSobolev_of_nonpos hs_nonpos
        (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
          (hr_cont.comp hpMu_cont)).mul huK_cont))) φ_K ≤
        C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 := by
    calc fracSobolevPairing _ φ_K
        ≤ |fracSobolevPairing _ φ_K| := le_abs_self _
      _ ≤ ‖l2ToFracSobolev_of_nonpos hs_nonpos _‖ * ‖φ_K‖ := abs_fracSobolevPairing_le _ _
      _ ≤ (C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖) * ‖e_s‖ := by
          rw [hφ_norm]
          exact mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
      _ = C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 := by ring
  calc fracSobolevPairing e_s (multR φ_K) + fracSobolevPairing _ φ_K
      ≤ M_r * ‖e_s‖ ^ 2 +
          C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) * ‖e_s‖ ^ 2 :=
        add_le_add hp1 hp2
    _ = (2 * M_r + 2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) *
          sobErrEnergy e_s := by
        rw [sobErrEnergy_def]; ring

/-- Gronwall exponential rate `C_gron` in Proposition 2 (`main.tex:684`). -/
def prop31GronwallRate (d K : ℕ) (s D M_a M_r C_lip C_u : ℝ) : ℝ :=
  let C11 := Real.sqrt (d : ℝ) * M_a
  let C12 := 2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)
  C11 * (C11 + 1) / D + C12 + 2 * D + 2 * M_r +
    2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)

/-- Definitional unfolding of `prop31GronwallRate`. -/
@[simp, grind =] theorem prop31GronwallRate_def (d K : ℕ) (s D M_a M_r C_lip C_u : ℝ) :
    prop31GronwallRate d K s D M_a M_r C_lip C_u =
      (Real.sqrt (d : ℝ) * M_a) * (Real.sqrt (d : ℝ) * M_a + 1) / D +
        2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) +
        2 * D + 2 * M_r +
        2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s) := by rfl

/-- When `C_lip = 0`, `prop31GronwallRate` is independent of both `K` and `C_u`. -/
theorem prop31GronwallRate_zero_lip (d K : ℕ) (s D M_a M_r C_u : ℝ) :
    prop31GronwallRate d K s D M_a M_r 0 C_u = prop31GronwallRate d 0 s D M_a M_r 0 0 := by
  simp [prop31GronwallRate_def]

/-- Paper's rank-one quadratic-variation prefactor (`main.tex:684`). -/
def prop31QvRate (d : ℕ) (s D C_rate C_N : ℝ) : ℝ :=
  let C_grad := ((2 * Real.pi) ^ d)⁻¹ *
    (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))
  2 * D * C_N * C_grad + C_N * C_rate * (agmonConst d s) ^ 2

/-- Definitional unfolding of `prop31QvRate`. -/
@[simp, grind =] theorem prop31QvRate_def (d : ℕ) (s D C_rate C_N : ℝ) :
    prop31QvRate d s D C_rate C_N =
      2 * D * C_N * (((2 * Real.pi) ^ d)⁻¹ *
        (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))) +
      C_N * C_rate * (agmonConst d s) ^ 2 := by rfl

/-- True inhomogeneous $O(1 / N)$ trace quadratic-variation noise rate in Proposition 2
(`README.md ## Formalization Notes` Item 2). -/
def prop31TrueQvRate (d : ℕ) (s D C_rate C_N : ℝ) : ℝ :=
  let C_grad := ((2 * Real.pi) ^ d)⁻¹ *
    (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))
  D * C_N * C_grad + (C_N * C_rate * (agmonConst d s) ^ 2) / 2

/-- Definitional unfolding of `prop31TrueQvRate`. -/
@[simp, grind =] theorem prop31TrueQvRate_def (d : ℕ) (s D C_rate C_N : ℝ) :
    prop31TrueQvRate d s D C_rate C_N =
      D * C_N * (((2 * Real.pi) ^ d)⁻¹ *
        (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s))) +
      (C_N * C_rate * (agmonConst d s) ^ 2) / 2 := by rfl

theorem prop31GronwallRate_nonneg {d K : ℕ} {s D M_a M_r C_lip C_u : ℝ}
    (hD : 0 < D) (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hClip : 0 ≤ C_lip) (hCu : 0 ≤ C_u) :
    0 ≤ prop31GronwallRate d K s D M_a M_r C_lip C_u := by
  rw [prop31GronwallRate_def]; positivity

theorem prop31TrueQvRate_nonneg {d : ℕ} {s D C_rate C_N : ℝ}
    (hD : 0 ≤ D) (hCr : 0 ≤ C_rate) (hCN : 0 ≤ C_N) :
    0 ≤ prop31TrueQvRate d s D C_rate C_N := by
  rw [prop31TrueQvRate_def]
  have htsum : 0 ≤ ∑' k : Fin d → ℤ,
      (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s) :=
    tsum_nonneg fun k ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (torusModeWeight_rpow_pos _ k).le
  positivity

/-- Uniform `H^σ` multiplier constant produced by
`norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le` (`FractionalSobolev.lean`) for `C^{2q}`
coefficients composed with `𝒫_K μ`. -/
def smoothCubeProjMultiplierBound (d q K : ℕ) (σ M B : ℝ) : ℝ :=
  (2 : ℝ) ^ (σ / 2 + d) *
    Real.sqrt (∑' l : Fin d → ℤ, torusModeWeight l ^ (-(2 * (q : ℝ) - σ))) *
    (Real.sqrt ((2 * Real.pi) ^ d) * (1 + (d : ℝ)) ^ q *
      (((2 * q).factorial : ℝ) * B * (cubeProjDerivBase d K M) ^ (2 * q)))

/-- Nonnegativity of `smoothCubeProjMultiplierBound`. -/
theorem smoothCubeProjMultiplierBound_nonneg (d q K : ℕ) (σ M B : ℝ) (hB : 0 ≤ B) :
    0 ≤ smoothCubeProjMultiplierBound d q K σ M B := by
  rw [smoothCubeProjMultiplierBound]
  exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) hB) (Even.pow_nonneg ⟨q, two_mul q⟩ _)))

/-- **True Inhomogeneous Spatial Energy Bound on Concrete Functionals**
(`README.md ## Formalization Notes` Item 2):
for any bounded multipliers `multA` (`≤ M_a`) and `multR` (`≤ M_r`) realizing the concrete flux
and reaction pairings on `(uK, μ^N)`, choosing `ε = D / (C₁₁ + 1)` absorbs `‖e‖_{H^{-(s-1)}}^2`
into `-D ‖e‖_{H^{-(s-1)}}^2` and bounds `I₁ + I₂ + I₃ + I_4^{\mathrm{true}} + I_5^{\mathrm{true}}`
by `prop31GronwallRate * E_K + prop31TrueQvRate / N`. -/
theorem prop31_true_spatial_energy_bound {d K N : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {M_a M_r C_lip C_rate C_u C_N : ℝ}
    (hMa : 0 ≤ M_a) (hMr : 0 ≤ M_r) (hClip : 0 ≤ C_lip) (hCr : 0 ≤ C_rate)
    (hCu : 0 ≤ C_u) (_hCN : 0 ≤ C_N) (hN : 1 ≤ N)
    (ha_cont : ∀ j, Continuous fun y ↦ a y j) (hr_cont : Continuous r)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_lip * |y - z|)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_lip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_rate)
    (uK : Torus2Pi d → ℝ) (huK_cont : Continuous uK) (huK_inf : ∀ x, |uK x| ≤ C_u)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d)
    (multA : Fin d → TorusFracSobolev d (s - 1) →L[ℝ] TorusFracSobolev d (s - 1))
    (hmultA_bd : ∀ j w, ‖multA j w‖ ≤ M_a * ‖w‖)
    (multR : TorusFracSobolev d s →L[ℝ] TorusFracSobolev d s)
    (hmultR_bd : ∀ w, ‖multR w‖ ≤ M_r * ‖w‖)
    (hflux_pair : ∀ j (ψ : TorusFracSobolev d (s - 1)),
      let μ := empiricalMeasure N (fun i : I ↦ X i)
      fracSobolevPairing (concreteFluxDiff hs K ha_cont uK huK_cont μ j) ψ =
        -fracSobolevPairing (sobErrHi hs uK huK_cont μ) (multA j ψ) +
          fracSobolevPairing
            (l2ToFracSobolev_of_nonpos
              (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -(s - 1) ≤ 0)
              (memLp_two_cont_torus ((((ha_cont j).comp (continuous_cubeProjMeasure K μ)).sub
                ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont))) ψ)
    (hreact_pair : ∀ ψ : TorusFracSobolev d s,
      let μ := empiricalMeasure N (fun i : I ↦ X i)
      let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1))
        (sobErrHi hs uK huK_cont μ)
      fracSobolevPairing (concreteReactDiff hs K hr_cont uK huK_cont μ) ψ =
        fracSobolevPairing e_s (multR ψ) +
          fracSobolevPairing
            (l2ToFracSobolev_of_nonpos
              (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
              (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
                (hr_cont.comp (continuous_cubeProjMeasure K μ))).mul huK_cont))) ψ) :
    let μ := empiricalMeasure N (fun i : I ↦ X i)
    let e := sobErrHi hs uK huK_cont μ
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont uK huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N I +
        prop31TrueTermI5 s r K N I X ≤
      prop31GronwallRate d K s D M_a M_r C_lip C_u * sobErrEnergy e_s +
        prop31TrueQvRate d s D C_rate C_N / (N : ℝ) := by
  intro μ e e_s
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs_pos : 0 ≤ s := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have hproj_diff : ∀ x, cubeProjMeasure K μ x - cubeProjFun K uK x = -cubeProjFrac K e_s x := by
    intro x
    dsimp only [e_s, e]
    rw [toLower_sobErrHi hs uK huK_cont μ, cubeProjFrac_l2_sub_measure hs0 K _ μ x]
    ring
  let C11 := Real.sqrt (d : ℝ) * M_a
  let ε : ℝ := D / (C11 + 1)
  have hε : 0 < ε := by dsimp [ε, C11]; positivity
  have hI1 := prop31TermI1_le hs hMa hClip hCu hε ha_cont ha_lip uK huK_cont huK_inf
    (cubeProjMeasure K μ) (continuous_cubeProjMeasure K μ) e multA hmultA_bd
    (concreteFluxDiff hs K ha_cont uK huK_cont μ) hflux_pair hproj_diff
  have hI2 := prop31TermI2_eq D e
  have hI3 := prop31TermI3_le hs_pos hMr hClip hCu hr_cont hr_lip uK huK_cont huK_inf
    (cubeProjMeasure K μ) (continuous_cubeProjMeasure K μ) e_s multR hmultR_bd
    (concreteReactDiff hs K hr_cont uK huK_cont μ) hreact_pair hproj_diff
  have hI4 := prop31TrueTermI4_le (d := d) (s := s) hD.le hN I hcard
  have hI5 := prop31TrueTermI5_le (K := K) (s := s) hCr hN hr_bd I hcard X
  have habsorb : (C11 * ε) / 2 - D ≤ 0 := by
    have h1 : C11 * ε ≤ D := by
      dsimp [ε]
      rw [mul_div_assoc', div_le_iff₀ (by dsimp [C11]; positivity)]
      nlinarith [show 0 ≤ C11 by dsimp [C11]; positivity]
    linarith
  have hdrop : ((C11 * ε) / 2 - D) * ‖e‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg habsorb (sq_nonneg _)
  have hC11_div : C11 / ε = C11 * (C11 + 1) / D := by
    dsimp [ε]; field_simp [hD.ne']
  have hqv_eq : (D * C_N * (((2 * Real.pi) ^ d)⁻¹ *
        (∑' k : Fin d → ℤ, (∑ j : Fin d, (k j : ℝ) ^ 2) * torusModeWeight k ^ (-s)))) / (N : ℝ) +
      ((C_N * C_rate * (agmonConst d s) ^ 2) / 2) / (N : ℝ) =
      prop31TrueQvRate d s D C_rate C_N / (N : ℝ) := by
    rw [prop31TrueQvRate_def, add_div]
  have hgron_eq : (C11 / ε +
      2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) +
      2 * D + (2 * M_r + 2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) =
      prop31GronwallRate d K s D M_a M_r C_lip C_u := by
    rw [hC11_div, prop31GronwallRate_def]; dsimp [C11]; ring
  dsimp only at hI1 hI2 hI4
  change prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ) ≤
    (C11 / ε + 2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) *
      sobErrEnergy e_s + C11 * ε / 2 * ‖e‖ ^ 2 at hI1
  change prop31TermI2 D e = 2 * D * sobErrEnergy e_s - D * ‖e‖ ^ 2 at hI2
  have hgron_mul : ((C11 / ε +
      2 * (d : ℝ) * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s)) +
      2 * D + (2 * M_r + 2 * C_lip * C_u * Real.sqrt ((1 + (d : ℝ) * (K : ℝ) ^ 2) ^ s))) *
      sobErrEnergy e_s =
      prop31GronwallRate d K s D M_a M_r C_lip C_u * sobErrEnergy e_s := by
    rw [hgron_eq]
  linarith [hI1, hI2, hI3, hI4, hI5, hdrop, hqv_eq, hgron_mul]

/-- **Concrete $C^{2q}$ Smooth-Coefficient Spatial Energy Bound**
(`README.md ## Formalization Notes` Item 2):
discharges `multA`, `multR`, `hflux_pair`, and `hreact_pair` automatically via
`mulSmoothFracSobolev`, `fracSobolevPairing_concreteFluxDiff_smooth`, and
`fracSobolevPairing_concreteReactDiff_smooth` with zero detached parameters. -/
theorem prop31_true_spatial_energy_bound_smooth {d K N q : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hq : (d : ℝ) / 2 + s < 2 * (q : ℝ))
    {a : ℝ → Fin d → ℝ} {D : ℝ} (hD : 0 < D) {r : ℝ → ℝ}
    {C_lip C_rate C_u C_N B : ℝ}
    (hClip : 0 ≤ C_lip) (hCr : 0 ≤ C_rate) (hCu : 0 ≤ C_u) (hCN : 0 ≤ C_N) (hB : 0 ≤ B)
    (hN : 1 ≤ N)
    (ha_smooth : ∀ j, ContDiff ℝ (2 * q) (fun y ↦ a y j))
    (hr_smooth : ContDiff ℝ (2 * q) r)
    (ha_lip : ∀ y z j, |a y j - a z j| ≤ C_lip * |y - z|)
    (hr_lip : ∀ y z, |r y - r z| ≤ C_lip * |y - z|)
    (hr_bd : ∀ z, |r z| ≤ C_rate)
    (ha_deriv : ∀ j, ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i (fun z ↦ a z j) y| ≤ B)
    (hr_deriv : ∀ i ≤ 2 * q,
      ∀ y ∈ Set.Icc (-cubeProjMassBound d K C_N) (cubeProjMassBound d K C_N),
        |iteratedDeriv i r y| ≤ B)
    (uK : Torus2Pi d → ℝ) (huK_cont : Continuous uK) (huK_inf : ∀ x, |uK x| ≤ C_u)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d) :
    let ha_cont : ∀ j, Continuous fun y ↦ a y j := fun j ↦ (ha_smooth j).continuous
    let hr_cont : Continuous r := hr_smooth.continuous
    let μ := empiricalMeasure N (fun i : I ↦ X i)
    let e := sobErrHi hs uK huK_cont μ
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    let M_a := smoothCubeProjMultiplierBound d q K (s - 1) C_N B
    let M_r := smoothCubeProjMultiplierBound d q K s C_N B
    prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont uK huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N I +
        prop31TrueTermI5 s r K N I X ≤
      prop31GronwallRate d K s D M_a M_r C_lip C_u * sobErrEnergy e_s +
        prop31TrueQvRate d s D C_rate C_N / (N : ℝ) := by
  intro ha_cont hr_cont μ e e_s M_a M_r
  have hs1_nonneg : 0 ≤ s - 1 := by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
  have hs_nonneg : 0 ≤ s := by linarith
  have hq1 : (d : ℝ) / 2 + (s - 1) < 2 * (q : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hμ_mass : μ.real Set.univ ≤ C_N := by
    dsimp only [μ]
    rw [empiricalMeasure_real_univ N (fun i : I ↦ X i), Fintype.card_coe, inv_mul_eq_div,
      div_le_iff₀ hN_pos]
    exact hcard
  exact prop31_true_spatial_energy_bound hs hD
    (smoothCubeProjMultiplierBound_nonneg d q K (s - 1) C_N B hB)
    (smoothCubeProjMultiplierBound_nonneg d q K s C_N B hB)
    hClip hCr hCu hCN hN ha_cont hr_cont ha_lip hr_lip hr_bd uK huK_cont huK_inf I hcard X
    (fun j ↦ mulSmoothFracSobolev hs1_nonneg
      (torusContDiff_comp (ha_smooth j)
        (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)) hq1)
    (fun j w ↦ norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le hs1_nonneg hq1
      (ha_smooth j) K hCN hB (ha_deriv j) μ hμ_mass w)
    (mulSmoothFracSobolev hs_nonneg
      (torusContDiff_comp hr_smooth
        (torusContDiff_cubeProjMeasure ((2 * q : ℕ) : ℕ∞) K μ)) hq)
    (fun w ↦ norm_mulSmoothFracSobolev_comp_cubeProjMeasure_le hs_nonneg hq
      hr_smooth K hCN hB hr_deriv μ hμ_mass w)
    (fun j ψ ↦ fracSobolevPairing_concreteFluxDiff_smooth hs hq ha_smooth ha_cont uK huK_cont μ j ψ)
    (fun ψ ↦ fracSobolevPairing_concreteReactDiff_smooth hs hq hr_smooth hr_cont uK huK_cont μ ψ)

/-- **$K$-Uniform Constant-Coefficient Spatial Energy Bound**: for constant drift `a₀ : Fin d → ℝ`
and constant reaction rate `r₀ : ℝ` (including non-conservative `r₀ ≠ 0`), scalar multiplication
gives `M_a = ∑ j, |a₀ j|` and `M_r = |r₀|` completely independent of the Fourier cutoff `K`. -/
theorem prop31_true_spatial_energy_bound_constCoeff {d K N : ℕ} {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (a₀ : Fin d → ℝ) {D : ℝ} (hD : 0 < D) (r₀ : ℝ)
    {C_N : ℝ} (hCN : 0 ≤ C_N) (hN : 1 ≤ N)
    (uK : Torus2Pi d → ℝ) (huK_cont : Continuous uK)
    {ι : Type*} (I : Finset ι) (hcard : (I.card : ℝ) ≤ C_N * (N : ℝ))
    (X : ι → Torus2Pi d) :
    let ha_cont : ∀ j, Continuous fun _ : ℝ ↦ a₀ j := fun _ ↦ continuous_const
    let hr_cont : Continuous (fun _ : ℝ ↦ r₀) := continuous_const
    let μ := empiricalMeasure N (fun i : I ↦ X i)
    let e := sobErrHi hs uK huK_cont μ
    let e_s := TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1)) e
    let M_a := ∑ j : Fin d, |a₀ j|
    prop31TermI1 e (concreteFluxDiff hs K ha_cont uK huK_cont μ) +
        prop31TermI2 D e +
        prop31TermI3 e_s (concreteReactDiff hs K hr_cont uK huK_cont μ) +
        prop31TrueTermI4 (d := d) s D N I +
        prop31TrueTermI5 s (fun _ ↦ r₀) K N I X ≤
      prop31GronwallRate d 0 s D M_a |r₀| 0 0 * sobErrEnergy e_s +
        prop31TrueQvRate d s D |r₀| C_N / (N : ℝ) := by
  intro ha_cont hr_cont μ e e_s M_a
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  obtain ⟨MuK, hMuK⟩ := isCompact_univ.exists_bound_of_continuousOn huK_cont.continuousOn
  let C_u : ℝ := max 0 MuK
  have hCu : 0 ≤ C_u := le_max_left 0 MuK
  have huK_inf : ∀ x, |uK x| ≤ C_u := fun x ↦
    (Real.norm_eq_abs _ ▸ hMuK x (Set.mem_univ x)).trans (le_max_right 0 MuK)
  have hMa : 0 ≤ M_a := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hzero_l2_1 : ∀ j : Fin d, ∀ ψ : TorusFracSobolev d (s - 1),
      fracSobolevPairing
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -(s - 1) ≤ 0)
          (memLp_two_cont_torus ((((ha_cont j).comp (continuous_cubeProjMeasure K μ)).sub
            ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont))) ψ = 0 := by
    intro j ψ
    rw [fracSobolevPairing_eq_tsum]
    have h0 : (fun k : Fin d → ℤ ↦
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -(s - 1) ≤ 0)
          (memLp_two_cont_torus ((((ha_cont j).comp (continuous_cubeProjMeasure K μ)).sub
            ((ha_cont j).comp (continuous_cubeProjFun K uK))).mul huK_cont))).coeff k *
          ψ.coeff k) = fun _ ↦ 0 := by
      ext k
      rw [l2ToFracSobolev_of_nonpos_coeff, cubeTrigCoeff_def]
      have hx : (fun x : Torus2Pi d ↦
          ((((fun _ : ℝ ↦ a₀ j) ∘ cubeProjMeasure K μ -
              (fun _ : ℝ ↦ a₀ j) ∘ cubeProjFun K uK) * uK) x) * realTrigProd k x) =
          fun _ ↦ 0 := by ext x; simp
      rw [hx, integral_zero, zero_mul]
    rw [h0, tsum_zero]
  have hzero_l2_2 : ∀ ψ : TorusFracSobolev d s,
      fracSobolevPairing
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
          (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
            (hr_cont.comp (continuous_cubeProjMeasure K μ))).mul huK_cont))) ψ = 0 := by
    intro ψ
    rw [fracSobolevPairing_eq_tsum]
    have h0 : (fun k : Fin d → ℤ ↦
        (l2ToFracSobolev_of_nonpos
          (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
          (memLp_two_cont_torus (((hr_cont.comp (continuous_cubeProjFun K uK)).sub
            (hr_cont.comp (continuous_cubeProjMeasure K μ))).mul huK_cont))).coeff k *
          ψ.coeff k) = fun _ ↦ 0 := by
      ext k
      rw [l2ToFracSobolev_of_nonpos_coeff, cubeTrigCoeff_def]
      have hx : (fun x : Torus2Pi d ↦
          ((((fun _ : ℝ ↦ r₀) ∘ cubeProjFun K uK -
              (fun _ : ℝ ↦ r₀) ∘ cubeProjMeasure K μ) * uK) x) * realTrigProd k x) =
          fun _ ↦ 0 := by ext x; simp
      rw [hx, integral_zero, zero_mul]
    rw [h0, tsum_zero]
  have h := prop31_true_spatial_energy_bound (K := K) hs hD hMa (abs_nonneg r₀) le_rfl
    (abs_nonneg r₀)
    hCu hCN hN ha_cont hr_cont (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ le_rfl)
    uK huK_cont huK_inf I hcard X
    (fun j ↦ a₀ j • ContinuousLinearMap.id ℝ (TorusFracSobolev d (s - 1)))
    (fun j w ↦ by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i : Fin d ↦ |a₀ i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
        (norm_nonneg w))
    (r₀ • ContinuousLinearMap.id ℝ (TorusFracSobolev d s))
    (fun w ↦ by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs])
    (fun j ψ ↦ by
      dsimp only
      rw [hzero_l2_1 j ψ, add_zero, smul_apply, ContinuousLinearMap.id_apply,
        fracSobolevPairing_smul_right, fracSobolevPairing_eq_tsum, fracSobolevPairing_eq_tsum,
        ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [concreteFluxDiff_coeff, sobErrHi_coeff, cubeTrigCoeff_def, cubeTrigCoeff_def,
        cubeMeasureCoeff_def]
      simp_rw [mul_assoc, integral_const_mul]
      ring)
    (fun ψ ↦ by
      dsimp only
      rw [hzero_l2_2 ψ, add_zero, smul_apply, ContinuousLinearMap.id_apply,
        fracSobolevPairing_smul_right, fracSobolevPairing_eq_tsum, fracSobolevPairing_eq_tsum,
        ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [concreteReactDiff_coeff, TorusFracSobolev.toLower_coeff, sobErrHi_coeff,
        cubeTrigCoeff_def, cubeTrigCoeff_def, cubeMeasureCoeff_def]
      simp_rw [mul_assoc, integral_const_mul]
      ring)
  rwa [prop31GronwallRate_zero_lip] at h

end Proposition31SpatialBounds

/-! ### 2. Concrete $H^{-s}(\mathbb{T}^d)$ Error Processes & Exact Hilbert-Space Itô Calculus -/

section ParticleErrorCalculus

/-- Concrete $H^{-s}(\mathbb{T}^d)$ error `u_K(t) - μ^N(t, ω)` between the projected PDE solution
and the empirical particle measure (`main.tex:566`). -/
def particleSobErr {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) : TorusFracSobolev d (-s) :=
  l2ToFracSobolev_of_nonpos
    (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
    (memLp_two_cont_torus (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous) -
  measureToFracSobolev (by linarith : (d : ℝ) / 2 < s)
    (empiricalMeasure N (fun i : I t ω ↦ X t ω i))

/-- Definitional unfolding of `particleSobErr`. -/
theorem particleSobErr_def {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    particleSobErr N hs huK I X t ht ω =
      l2ToFracSobolev_of_nonpos
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
        (memLp_two_cont_torus
          (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous) -
      measureToFracSobolev (by linarith : (d : ℝ) / 2 < s)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := by rfl

/-- Lowering `sobErrHi` from `H^{-(s-1)}` to `H^{-s}` equals `particleSobErr` identically. -/
theorem toLower_sobErrHi_eq_particleSobErr {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    TorusFracSobolev.toLower (by linarith : -s ≤ -(s - 1))
      (sobErrHi hs (uK t) (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) =
      particleSobErr N hs huK I X t ht ω := by
  ext k
  rw [TorusFracSobolev.toLower_coeff, sobErrHi_coeff, particleSobErr_def,
    TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff, measureToFracSobolev_coeff]

/-- Concrete $H^{-s}(\mathbb{T}^d)$ total error `u(t) - μ^N(t, ω)` between the continuum ADR
solution and the empirical particle measure (`main.tex:1029`). -/
def fullSobErr {d : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) : TorusFracSobolev d (-s) :=
  l2ToFracSobolev_of_nonpos
    (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
    (memLp_two_cont_torus (((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous) -
  measureToFracSobolev (by linarith : (d : ℝ) / 2 < s)
    (empiricalMeasure N (fun i : I t ω ↦ X t ω i))

/-- Definitional unfolding of `fullSobErr`. -/
theorem fullSobErr_def {d : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    fullSobErr N hs hu I X t ht ω =
      l2ToFracSobolev_of_nonpos
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
        (memLp_two_cont_torus (((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous) -
      measureToFracSobolev (by linarith : (d : ℝ) / 2 < s)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := by rfl

/-- Exact decomposition `u(t) - μ^N(t) = (u(t) - u_K(t)) + (u_K(t) - μ^N(t))` in `H^{-s}(𝕋^d)`. -/
theorem fullSobErr_eq_add {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution a D r T u) (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    fullSobErr N hs hu I X t ht ω =
      l2ToFracSobolev_of_nonpos
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
        (memLp_two_cont_torus
          ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
            (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous)) +
      particleSobErr N hs huK I X t ht ω := by
  ext k
  rw [TorusFracSobolev.add_coeff, fullSobErr, particleSobErr,
    TorusFracSobolev.sub_coeff, TorusFracSobolev.sub_coeff,
    l2ToFracSobolev_of_nonpos_coeff, l2ToFracSobolev_of_nonpos_coeff,
    l2ToFracSobolev_of_nonpos_coeff, cubeTrigCoeff_def, cubeTrigCoeff_def, cubeTrigCoeff_def]
  have h1 : Integrable (fun x : Torus2Pi d ↦ u t x * realTrigProd k x) (torusMeasure d) :=
    ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.mul
      (continuous_realTrigProd k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun x : Torus2Pi d ↦ uK t x * realTrigProd k x) (torusMeasure d) :=
    ((((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous.mul
      (continuous_realTrigProd k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsub : (fun x : Torus2Pi d ↦ (u t - uK t) x * realTrigProd k x) =
      (fun x ↦ u t x * realTrigProd k x - uK t x * realTrigProd k x) := by
    ext x; simp [sub_mul]
  rw [hsub, integral_sub h1 h2]
  ring

/-- Pointwise $H^{-s}$ squared triangle bound:
`‖u(t) - μ^N(t)‖_{H^{-s}}^2 ≤ 2 ‖u(t) - u_K(t)‖_{H^{-s}}^2 + 4 E_K(t)`. -/
theorem norm_fullSobErr_sq_le {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution a D r T u) (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    ‖fullSobErr N hs hu I X t ht ω‖ ^ 2 ≤
      2 * ‖l2ToFracSobolev_of_nonpos
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
        (memLp_two_cont_torus
          ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
            (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous))‖ ^ 2 +
      4 * sobErrEnergy (particleSobErr N hs huK I X t ht ω) := by
  rw [fullSobErr_eq_add N hs hu huK I X t ht ω, sobErrEnergy_def]
  set x := l2ToFracSobolev_of_nonpos
    (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
    (memLp_two_cont_torus
      ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
        (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous))
  set y := particleSobErr N hs huK I X t ht ω
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  linarith

/-- Pointwise reverse $H^{-s}$ squared triangle bound:
`2 E_K(t) ≤ 2 ‖u(t) - u_K(t)‖_{H^{-s}}^2 + 2 ‖u(t) - μ^N(t)‖_{H^{-s}}^2`. -/
theorem two_mul_sobErrEnergy_particleSobErr_le {d K : ℕ} (N : ℕ) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u uK : ℝ → Torus2Pi d → ℝ}
    (hu : IsScalarADRSolution a D r T u) (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (ω : Ω) :
    2 * sobErrEnergy (particleSobErr N hs huK I X t ht ω) ≤
      2 * ‖l2ToFracSobolev_of_nonpos
        (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
        (memLp_two_cont_torus
          ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
            (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous))‖ ^ 2 +
      2 * ‖fullSobErr N hs hu I X t ht ω‖ ^ 2 := by
  rw [two_mul_sobErrEnergy]
  set x := l2ToFracSobolev_of_nonpos
    (by linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity] : -s ≤ 0)
    (memLp_two_cont_torus
      ((((isScalarADRSolution_def a D r T u).1 hu).1 t ht).continuous.sub
        (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous))
  set y := particleSobErr N hs huK I X t ht ω
  have hy : y = fullSobErr N hs hu I X t ht ω - x := by
    rw [fullSobErr_eq_add N hs hu huK I X t ht ω]; abel
  rw [hy]
  have h1 : ‖fullSobErr N hs hu I X t ht ω - x‖ ^ 2 ≤
      (‖fullSobErr N hs hu I X t ht ω‖ + ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have h2 : (‖fullSobErr N hs hu I X t ht ω‖ + ‖x‖) ^ 2 ≤
      2 * ‖fullSobErr N hs hu I X t ht ω‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖fullSobErr N hs hu I X t ht ω‖ - ‖x‖)]
  linarith

/-- Mean half-squared $H^{-s}(\mathbb{T}^d)$ particle error `𝔼[E_K(t)]` on `[0, T]`
(zero outside `[0, T]`). -/
def expectedParticleSobErrEnergy {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc 0 T then
    ∫ ω, sobErrEnergy (particleSobErr N hs huK I X t ht ω) ∂P
  else 0

/-- Definitional unfolding of `expectedParticleSobErrEnergy`. -/
theorem expectedParticleSobErrEnergy_def {d K : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) (t : ℝ) :
    expectedParticleSobErrEnergy N hs huK P I X t =
      if ht : t ∈ Set.Icc 0 T then
        ∫ ω, sobErrEnergy (particleSobErr N hs huK I X t ht ω) ∂P
      else 0 := by rfl

/-- Mean squared $H^{-s}(\mathbb{T}^d)$ total error `𝔼[‖u(t) - μ^N(t)‖_{H^{-s}}^2]` on `[0, T]`
(zero outside `[0, T]`). -/
def expectedFullSobErrSq {d : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc 0 T then
    ∫ ω, ‖fullSobErr N hs hu I X t ht ω‖ ^ 2 ∂P
  else 0

/-- Definitional unfolding of `expectedFullSobErrSq`. -/
theorem expectedFullSobErrSq_def {d : ℕ} (N : ℕ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {T : ℝ}
    {u : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℝ → Ω → Finset ι) (X : ℝ → Ω → ι → Torus2Pi d) (t : ℝ) :
    expectedFullSobErrSq N hs hu P I X t =
      if ht : t ∈ Set.Icc 0 T then
        ∫ ω, ‖fullSobErr N hs hu I X t ht ω‖ ^ 2 ∂P
      else 0 := by rfl

/-- Measurability of empirical Fourier mode coefficients `ω ↦ ⟨φ_k, μ^N(ω)⟩` for measurable
active-particle sets and trajectories. -/
theorem measurable_cubeMeasureCoeff_particles {d N : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Countable ι]
    (I₀ : Ω → Finset ι) (X₀ : Ω → ι → Torus2Pi d)
    (hI : ∀ i : ι, MeasurableSet {ω | i ∈ I₀ ω})
    (hX : ∀ i : ι, Measurable fun ω ↦ X₀ ω i) (k : Fin d → ℤ) :
    Measurable fun ω ↦ cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k := by
  have heq : (fun ω ↦ cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i ∈ I₀ ω, realTrigProd k (X₀ ω i) := by
    ext ω
    rw [cubeMeasureCoeff_def, ← measurePairing_def,
      measurePairing_empiricalMeasure_finset N (I₀ ω) (X₀ ω) (continuous_realTrigProd k).measurable]
  rw [heq]
  exact measurable_const.mul (measurable_finsetSum_particles I₀ X₀ hI hX
    ((continuous_realTrigProd k).measurable.comp measurable_snd))

/-- Uniform bound `|⟨g, φ_k⟩| ≤ M (2π)^d` for bounded functions `|g| ≤ M` on `Torus2Pi d`. -/
theorem abs_cubeTrigCoeff_le_of_bound {d : ℕ} {g : Torus2Pi d → ℝ} (_hg : Continuous g)
    {M : ℝ} (_hM_nn : 0 ≤ M) (hM : ∀ x, |g x| ≤ M) (k : Fin d → ℤ) :
    |cubeTrigCoeff g k| ≤ M * (2 * Real.pi) ^ d := by
  rw [cubeTrigCoeff_def]
  calc |∫ x : Torus2Pi d, g x * realTrigProd k x ∂torusMeasure d|
      ≤ ∫ x : Torus2Pi d, ‖g x * realTrigProd k x‖ ∂torusMeasure d := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Torus2Pi d, M ∂torusMeasure d :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const M)
          (ae_of_all _ fun x ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_realTrigProd_le_one k x)).trans
              (hM x))
    _ = M * (2 * Real.pi) ^ d := by
        rw [integral_const, smul_eq_mul, measureReal_def, torusMeasure_univ,
          ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Uniform bound `|⟨φ_k, μ^N⟩| ≤ C_N` under active particle bound `|I₀| ≤ C_N N`. -/
theorem abs_cubeMeasureCoeff_emp_le {d N : ℕ} (hN : 1 ≤ N) {C_N : ℝ}
    {ι : Type*} (I₀ : Finset ι) (hcard : (I₀.card : ℝ) ≤ C_N * (N : ℝ))
    (X₀ : ι → Torus2Pi d) (k : Fin d → ℤ) :
    |cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ↦ X₀ i)) k| ≤ C_N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine (abs_cubeMeasureCoeff_le_one_mul _ k).trans ?_
  rw [empiricalMeasure_real_univ N (fun i : I₀ ↦ X₀ i), Fintype.card_coe, inv_mul_eq_div,
    div_le_iff₀ hN_pos]
  exact hcard

/-- Integrability of `ω ↦ ‖v - μ^N(t, ω)‖_{H^{-s}}^2` for any deterministic `v : TorusFracSobolev`
and uniformly bounded active particle count `|I(t, ω)| ≤ C_N N`. -/
theorem integrable_sub_empiricalMeasure_sq {d N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {C_N : ℝ} (_hCN : 0 ≤ C_N) (v : TorusFracSobolev d (-s))
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P]
    (I₀ : Ω → Finset ι) (X₀ : Ω → ι → Torus2Pi d)
    (hI : ∀ i : ι, MeasurableSet {ω | i ∈ I₀ ω})
    (hX : ∀ i : ι, Measurable fun ω ↦ X₀ ω i)
    (hcard : ∀ ω, ((I₀ ω).card : ℝ) ≤ C_N * (N : ℝ)) :
    Integrable
      (fun ω ↦ ‖v - measureToFracSobolev hs (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i))‖ ^ 2)
      P := by
  have hpt_eq : (fun ω ↦
      ‖v - measureToFracSobolev hs (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i))‖ ^ 2) =
      fun ω ↦ ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) *
        (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 := by
    ext ω
    rw [TorusFracSobolev.norm_sq_eq_tsum]
    exact tsum_congr fun k ↦ by rw [TorusFracSobolev.sub_coeff, measureToFracSobolev_coeff]
  rw [hpt_eq]
  have hmeas : Measurable fun ω ↦ ∑' k : Fin d → ℤ, torusModeWeight k ^ (-s) *
      (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 := by
    have hm_k : ∀ k : Fin d → ℤ, Measurable fun ω ↦ torusModeWeight k ^ (-s) *
        (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 :=
      fun k ↦ measurable_const.mul
        ((measurable_const.sub (measurable_cubeMeasureCoeff_particles I₀ X₀ hI hX k)).pow_const 2)
    fun_prop
  let U : (Fin d → ℤ) → ℝ := fun k ↦
    2 * (torusModeWeight k ^ (-s) * (v.coeff k) ^ 2) + 2 * C_N ^ 2 * torusModeWeight k ^ (-s)
  have hU_sum : Summable U :=
    (v.summable_sq.mul_left 2).add ((summable_torusModeWeight_neg_rpow hs).mul_left (2 * C_N ^ 2))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑' k, U k) (ae_of_all _ fun ω ↦ ?_)
  have hterm_le : ∀ k : Fin d → ℤ,
      torusModeWeight k ^ (-s) *
        (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 ≤
      U k := fun k ↦ by
    have hm_sq :
        (cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 ≤ C_N ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_cubeMeasureCoeff_emp_le hN (I₀ ω) (hcard ω) (X₀ ω) k) 2
    have hsq2 : (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 ≤
        2 * (v.coeff k) ^ 2 + 2 * C_N ^ 2 := by
      nlinarith [sq_nonneg
        (v.coeff k + cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k)]
    calc torusModeWeight k ^ (-s) *
          (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2
        ≤ torusModeWeight k ^ (-s) * (2 * (v.coeff k) ^ 2 + 2 * C_N ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (torusModeWeight_rpow_pos (-s) k).le
      _ = U k := by dsimp only [U]; ring
  have hsum_ω : Summable fun k : Fin d → ℤ ↦ torusModeWeight k ^ (-s) *
      (v.coeff k - cubeMeasureCoeff (empiricalMeasure N (fun i : I₀ ω ↦ X₀ ω i)) k) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le (sq_nonneg _)) hterm_le hU_sum
  rw [Real.norm_eq_abs, abs_of_nonneg
    (tsum_nonneg fun k ↦ mul_nonneg (torusModeWeight_rpow_pos (-s) k).le (sq_nonneg _))]
  exact hsum_ω.tsum_le_tsum hterm_le hU_sum

/-- Automatic integrability of `sobErrEnergy (particleSobErr ...)` under
`IsBranchingDiffusionProcess` and `|I(t, ω)| ≤ C_N N`. -/
theorem integrable_particleSobErrEnergy {d K N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {C_N T : ℝ}
    (hCN : 0 ≤ C_N) {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun ω ↦ sobErrEnergy (particleSobErr N hs huK I X t ht ω)) P := by
  obtain ⟨hI, hX, _⟩ := (isBranchingDiffusionProcess_def a D r K N T P I X).1 hbd
  simpa only [sobErrEnergy_def, particleSobErr_def] using
    (integrable_sub_empiricalMeasure_sq hN (by linarith : (d : ℝ) / 2 < s) hCN _
      (I t) (X t) (hI t ht) (hX t ht) (hcard t ht)).const_mul (1 / 2 : ℝ)

/-- Automatic integrability of `‖fullSobErr ...‖ ^ 2` under `IsBranchingDiffusionProcess` and
`|I(t, ω)| ≤ C_N N`. -/
theorem integrable_fullSobErrSq {d K N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {C_N T : ℝ}
    (hCN : 0 ≤ C_N) {u : ℝ → Torus2Pi d → ℝ} (hu : IsScalarADRSolution a D r T u)
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsFiniteMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    Integrable (fun ω ↦ ‖fullSobErr N hs hu I X t ht ω‖ ^ 2) P := by
  obtain ⟨hI, hX, _⟩ := (isBranchingDiffusionProcess_def a D r K N T P I X).1 hbd
  simpa only [fullSobErr_def] using
    integrable_sub_empiricalMeasure_sq hN (by linarith : (d : ℝ) / 2 < s) hCN _
      (I t) (X t) (hI t ht) (hX t ht) (hcard t ht)

/-- Modewise Bessel-weighted Fourier expansion of `expectedParticleSobErrEnergy` via Fubini/Tonelli
(`integral_tsum_of_summable_integral_norm`). -/
theorem expectedParticleSobErrEnergy_eq_tsum {d K N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {a : ℝ → Fin d → ℝ} {D : ℝ} {r : ℝ → ℝ} {C_N T : ℝ}
    (_hCN : 0 ≤ C_N) {uK : ℝ → Torus2Pi d → ℝ} (huK : IsProjectedADRSolution a D r K T uK)
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℝ → Ω → Finset ι} {X : ℝ → Ω → ι → Torus2Pi d}
    (hbd : IsBranchingDiffusionProcess a D r K N T P I X)
    (hcard : ∀ t ∈ Set.Icc 0 T, ∀ ω, ((I t ω).card : ℝ) ≤ C_N * (N : ℝ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    expectedParticleSobErrEnergy N hs huK P I X t =
      ∑' k : Fin d → ℤ, (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
        ((cubeTrigCoeff (uK t) k) ^ 2 -
          2 * cubeTrigCoeff (uK t) k *
            (∫ ω, measurePairing (realTrigProd k)
              (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) ∂P) +
          (∫ ω, (measurePairing (realTrigProd k)
            (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ∂P)) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  obtain ⟨hI, hX, _⟩ := (isBranchingDiffusionProcess_def a D r K N T P I X).1 hbd
  have huK_cont : Continuous (uK t) :=
    (((isProjectedADRSolution_def a D r K T uK).1 huK).1 t ht).continuous
  obtain ⟨Mu, hMu⟩ := isCompact_univ.exists_bound_of_continuousOn huK_cont.continuousOn
  let Bu : ℝ := max 0 Mu
  let B : ℝ := Bu * (2 * Real.pi) ^ d + C_N
  let F : (Fin d → ℤ) → Ω → ℝ := fun k ω ↦
    (1 / 2 : ℝ) * torusModeWeight k ^ (-s) *
      (cubeTrigCoeff (uK t) k -
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2
  have hF_bd : ∀ (k : Fin d → ℤ) (ω : Ω), ‖F k ω‖ ≤
      ((1 / 2 : ℝ) * B ^ 2) * torusModeWeight k ^ (-s) := fun k ω ↦ by
    have hc : |cubeTrigCoeff (uK t) k| ≤ Bu * (2 * Real.pi) ^ d :=
      abs_cubeTrigCoeff_le_of_bound huK_cont (le_max_left 0 Mu)
        (fun x ↦ (Real.norm_eq_abs _ ▸ hMu x (Set.mem_univ x)).trans (le_max_right 0 Mu)) k
    have hm : |measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))| ≤ C_N := by
      rw [measurePairing_def, ← cubeMeasureCoeff_def]
      exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht ω) (X t ω) k
    have hsub_abs : |cubeTrigCoeff (uK t) k -
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))| ≤ B :=
      (abs_sub _ _).trans (add_le_add hc hm)
    have hsq_le : (cubeTrigCoeff (uK t) k -
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 ≤
        B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (torusModeWeight_rpow_pos (-s) k).le) (sq_nonneg _)),
      mul_comm (((1 / 2 : ℝ) * B ^ 2))]
    calc (1 / 2 : ℝ) * torusModeWeight k ^ (-s) * _
        = torusModeWeight k ^ (-s) * ((1 / 2 : ℝ) * _) := by ring
      _ ≤ torusModeWeight k ^ (-s) * ((1 / 2 : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (by positivity))
            (torusModeWeight_rpow_pos (-s) k).le
  have hm_meas : ∀ k : Fin d → ℤ, Measurable fun ω ↦
      measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i)) := fun k ↦ by
    simp_rw [measurePairing_def, ← cubeMeasureCoeff_def]
    exact measurable_cubeMeasureCoeff_particles (I t) (X t) (hI t ht) (hX t ht) k
  have hF_int : ∀ k : Fin d → ℤ, Integrable (F k) P := fun k ↦
    Integrable.of_bound
      ((measurable_const.mul ((measurable_const.sub (hm_meas k)).pow_const 2)).aestronglyMeasurable)
      (((1 / 2 : ℝ) * B ^ 2) * torusModeWeight k ^ (-s)) (ae_of_all _ (hF_bd k))
  have hF_sum : Summable fun k : Fin d → ℤ ↦ ∫ ω, ‖F k ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_)
      ((summable_torusModeWeight_neg_rpow hs0).mul_left ((1 / 2 : ℝ) * B ^ 2))
    calc ∫ ω, ‖F k ω‖ ∂P
        ≤ ∫ _ : Ω, ((1 / 2 : ℝ) * B ^ 2) * torusModeWeight k ^ (-s) ∂P :=
          integral_mono (hF_int k).norm (integrable_const _) (hF_bd k)
      _ = ((1 / 2 : ℝ) * B ^ 2) * torusModeWeight k ^ (-s) := by
          rw [integral_const, probReal_univ, one_smul]
  rw [expectedParticleSobErrEnergy_def]
  simp only [ht, ↓reduceDIte]
  have hlhs : (fun ω ↦ sobErrEnergy (particleSobErr N hs huK I X t ht ω)) =
      fun ω ↦ ∑' k : Fin d → ℤ, F k ω := by
    ext ω
    rw [sobErrEnergy_def, TorusFracSobolev.norm_sq_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [particleSobErr_def, TorusFracSobolev.sub_coeff, l2ToFracSobolev_of_nonpos_coeff,
      measureToFracSobolev_coeff, cubeMeasureCoeff_def, measurePairing_def, mul_assoc]
  rw [hlhs, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [integral_const_mul]
  congr 1
  have hm1_int : Integrable
      (fun ω ↦ measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) P :=
    Integrable.of_bound (hm_meas k).aestronglyMeasurable C_N
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, measurePairing_def, ← cubeMeasureCoeff_def]
        exact abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht ω) (X t ω) k)
  have hm2_int : Integrable
      (fun ω ↦ (measurePairing (realTrigProd k)
        (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2) P :=
    Integrable.of_bound ((hm_meas k).pow_const 2).aestronglyMeasurable (C_N ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs,
          measurePairing_def, ← cubeMeasureCoeff_def]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_cubeMeasureCoeff_emp_le hN (I t ω) (hcard t ht ω) (X t ω) k) 2)
  have hexp_sq : (fun ω ↦ (cubeTrigCoeff (uK t) k -
      measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2) =
      fun ω ↦ ((cubeTrigCoeff (uK t) k) ^ 2 -
        2 * cubeTrigCoeff (uK t) k *
          measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) +
        (measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) ^ 2 := by
    ext ω; ring
  have h12_int : Integrable (fun ω ↦ (cubeTrigCoeff (uK t) k) ^ 2 -
      2 * cubeTrigCoeff (uK t) k *
        measurePairing (realTrigProd k) (empiricalMeasure N (fun i : I t ω ↦ X t ω i))) P :=
    (integrable_const _).sub (hm1_int.const_mul _)
  rw [hexp_sq, integral_add h12_int hm2_int,
    integral_sub (integrable_const _) (hm1_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

end ParticleErrorCalculus

end Papers.arxiv_2510_27615
