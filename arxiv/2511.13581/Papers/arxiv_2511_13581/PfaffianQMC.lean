module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.PfaffianRecursion

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pfaffian Quantum Monte Carlo Representation for the Fermi–Hubbard Model

Formalizes Section 5.1 (Theorem 5.2, eqs. 3.9–3.10, 3.12, 3.14–3.16, 3.18, and Remark (i)) of
Lehmann (2025), *Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov
Transformation* (`arXiv:2511.13581v1`).

## Main definitions
* `dh1Mat`, `dh2Mat`, `dh3Mat`, `hubbardStepDh`: single-step Hubbard–Stratonovich skew-symmetric
  $4|\Gamma| \times 4|\Gamma|$ matrices (eq. 3.10) and combined step generator $dh^k$ (eq. 3.16).
* `HubbardStepNoise`, `HubbardPathNoise`, `siteGaussianMeasure`, `hubbardStepMeasure`,
  `hubbardQMCMeasure`: standard Gaussian product measure $dP_k(\phi, \xi, \theta)$ on
  $\mathbb{R}^{3 k |\Gamma|}$ (eq. 2.21).
* `hubbardStepList`, `hubbardMatrixList`, `hubbardThermoEvolution`, `hubbardFockEvolution`,
  `hubbardPartitionWeight`, `hubbardCorrWeight`: four-factor thermodynamic evolution
  $U_k(\phi,\xi,\theta) \in \mathrm{SO}(4|\Gamma|, \mathbb{C})$ (eq. 3.9), Fock-space evolution
  (eq. 2.19), Pfaffian partition weight $Z_k(\phi,\xi,\theta)$, and sample correlation matrix
  $G_k(\phi,\xi,\theta) = 2(I + U_k)^{-1} - I$ (eq. 3.15).
* `majoranaCorrBeta`, `hubbardTrotterOp`: grand canonical Majorana correlation matrix $C_\beta$
  (eq. 3.12) and four-factor Lie–Trotter operator (eq. 2.17).

## Main results
* `hubbardH_isHermitian`, `trace_exp_neg_beta_hubbardH_ne_zero`: Hermiticity of the Hubbard
  Hamiltonian and non-vanishing of $\mathrm{Tr}_{\mathcal{F}}(e^{-\beta H})$.
* `ae_det_one_add_hubbardThermoEvolution_ne_zero`, `ae_hubbardPartitionWeight_ne_zero`:
  $dP_k$-almost-everywhere non-vanishing of $\det(I + U_k(\phi,\xi,\theta))$ and
  $Z_k(\phi,\xi,\theta)$.
* `integrable_and_integral_hubbardFockEvolution`: exact discrete-time Gaussian representation
  (eq. 2.19).
* `theorem_5_2_partition_discrete`, `theorem_5_2_partition_tendsto`: Theorem 5.2 partition function
  formula (eq. 3.18) at fixed Trotter step $k$ and in the Lie–Trotter limit $k \to \infty$.
* `theorem_5_2_corr_discrete`, `theorem_5_2_corr_tendsto`, `majoranaCorrBeta_transpose`:
  Theorem 5.2 correlation matrix representation (eqs. 3.12, 3.14, 3.15) and skew-symmetry of
  $C_\beta$ (Remark (i)).
* `theorem_5_2_four_substep_recursion`, `theorem_5_2_one_step_recursion`: exact four-substep and
  combined one-step Pfaffian recursions (eq. 3.16).
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open scoped Matrix
open Filter Topology MeasureTheory ProbabilityTheory

section SingleStepHubbardMatrices

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Channel 1 Hubbard–Stratonovich matrix increment $dh_1(\phi)$. -/
noncomputable def dh1Mat (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (φ j : ℂ)) • chanD ν₁ (ε₁ : ℂ) j

/-- Channel 2 Hubbard–Stratonovich matrix increment $dh_2(\xi)$. -/
noncomputable def dh2Mat (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (ξ j : ℂ)) • chanE ν₂ (ε₂ : ℂ) j

/-- Channel 3 Hubbard–Stratonovich matrix increment $dh_3(\theta)$. -/
noncomputable def dh3Mat (sqrtU ν₃ : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  ∑ j : Γ, (sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * (θ j : ℂ)) • chanF ν₃ (ε₃ : ℂ) j

theorem dh1Mat_transpose (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    (dh1Mat sqrtU ν₁ ε₁ dt φ)ᵀ = -dh1Mat sqrtU ν₁ ε₁ dt φ := by
  simp only [dh1Mat, Matrix.transpose_sum, Matrix.transpose_smul, chanD_transpose, smul_neg,
    Finset.sum_neg_distrib]

theorem dh2Mat_transpose (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    (dh2Mat sqrtU ν₂ ε₂ dt ξ)ᵀ = -dh2Mat sqrtU ν₂ ε₂ dt ξ := by
  simp only [dh2Mat, Matrix.transpose_sum, Matrix.transpose_smul, chanE_transpose, smul_neg,
    Finset.sum_neg_distrib]

theorem dh3Mat_transpose (sqrtU ν₃ : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) :
    (dh3Mat sqrtU ν₃ ε₃ dt θ)ᵀ = -dh3Mat sqrtU ν₃ ε₃ dt θ := by
  simp only [dh3Mat, Matrix.transpose_sum, Matrix.transpose_smul, chanF_transpose, smul_neg,
    Finset.sum_neg_distrib]

/-- Combined single-step skew-symmetric generator
$dh^k = i\,dt\,h_0 + i\,dh_1(\phi) + i\,dh_2(\xi) + i\,dh_3(\theta)$. -/
noncomputable def hubbardStepDh (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) (φ ξ θ : Γ → ℝ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  Complex.I • ((dt : ℂ) • h0Matrix ε μ r s) + Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ +
    Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ + Complex.I • dh3Mat sqrtU ν₃ ε₃ dt θ

theorem hubbardStepDh_transpose (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) (φ ξ θ : Γ → ℝ) :
    (hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt φ ξ θ)ᵀ =
      -hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt φ ξ θ := by
  simp only [hubbardStepDh, Matrix.transpose_add, Matrix.transpose_smul, h0Matrix_transpose,
    dh1Mat_transpose, dh2Mat_transpose, dh3Mat_transpose, smul_neg]
  abel

/-- Single time-step Gaussian noise tuple $(\phi_\ell, \xi_\ell, \theta_\ell) \in
\mathbb{R}^{3|\Gamma|}$. -/
abbrev HubbardStepNoise (Γ : Type*) := (Γ → ℝ) × (Γ → ℝ) × (Γ → ℝ)

/-- Discrete-time Gaussian path $(\phi_\ell, \xi_\ell, \theta_\ell)_{\ell=1}^k \in
\mathbb{R}^{3 k |\Gamma|}$. -/
abbrev HubbardPathNoise (Γ : Type*) (k : ℕ) := Fin k → HubbardStepNoise Γ

/-- Four-factor list of skew-symmetric generators $[i\,dt\,h_0, i\,dh_1(\phi), i\,dh_2(\xi),
i\,dh_3(\theta)]$ for one Trotter time slice. -/
noncomputable def hubbardStepList (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) (step : HubbardStepNoise Γ) :
    List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :=
  [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s),
   Complex.I • dh1Mat sqrtU ν₁ ε₁ dt step.1,
   Complex.I • dh2Mat sqrtU ν₂ ε₂ dt step.2.1,
   Complex.I • dh3Mat sqrtU ν₃ ε₃ dt step.2.2]

theorem hubbardStepList_skew (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) (step : HubbardStepNoise Γ) :
    ∀ h ∈ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt step, hᵀ = -h := by
  intro h hh
  simp only [hubbardStepList, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · simp [h0Matrix_transpose]
  · simp [dh1Mat_transpose]
  · simp [dh2Mat_transpose]
  · simp [dh3Mat_transpose]

/-- Full $4k$-factor list of skew-symmetric generators for a $k$-step Hubbard–Stratonovich path. -/
noncomputable def hubbardMatrixList (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :=
  (List.finRange k).flatMap fun ℓ ↦ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ)

theorem hubbardMatrixList_skew (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    ∀ h ∈ hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω, hᵀ = -h := by
  intro h hh
  rcases List.mem_flatMap.mp hh with ⟨ℓ, _, hmem⟩
  exact hubbardStepList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ) h hmem

end SingleStepHubbardMatrices

section GaussianPathMeasures

/-- Product standard Gaussian measure on a single site-indexed field $\mathbb{R}^{|\Gamma|}$. -/
noncomputable def siteGaussianMeasure (Γ : Type*) [Fintype Γ] : Measure (Γ → ℝ) :=
  Measure.pi fun _ : Γ ↦ gaussianReal 0 1

/-- Single time-step standard Gaussian measure on $\mathbb{R}^{3|\Gamma|}$. -/
noncomputable def hubbardStepMeasure (Γ : Type*) [Fintype Γ] : Measure (HubbardStepNoise Γ) :=
  (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ))

/-- Full $k$-step standard Gaussian path measure $dP_k(\phi, \xi, \theta)$ on
$\mathbb{R}^{3 k |\Gamma|}$. -/
noncomputable def hubbardQMCMeasure (Γ : Type*) [Fintype Γ] (k : ℕ) :
    Measure (HubbardPathNoise Γ k) :=
  Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ

/-- `siteGaussianMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSiteGaussian {Γ : Type*} [Fintype Γ] :
    IsProbabilityMeasure (siteGaussianMeasure Γ) := by
  unfold siteGaussianMeasure; infer_instance

/-- `hubbardStepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHubbardStep {Γ : Type*} [Fintype Γ] :
    IsProbabilityMeasure (hubbardStepMeasure Γ) := by
  unfold hubbardStepMeasure; infer_instance

/-- `hubbardQMCMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHubbardQMC {Γ : Type*} [Fintype Γ] (k : ℕ) :
    IsProbabilityMeasure (hubbardQMCMeasure Γ k) := by
  unfold hubbardQMCMeasure; infer_instance

end GaussianPathMeasures

section HermiticityAndNonVanishing

private lemma h0Matrix_conjTranspose {Γ : Type*} [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) :
    (h0Matrix ε μ r s)ᴴ = -h0Matrix ε μ r s := by
  have h0def : h0Matrix ε μ r s = ofFlavorBlocks (0 : Matrix (SpinSite Γ) (SpinSite Γ) ℂ)
      ((h0UpperReal ε μ r s).map (algebraMap ℝ ℂ))
      (-((h0UpperReal ε μ r s).map (algebraMap ℝ ℂ))ᵀ) 0 := rfl
  have hreal : ∀ x y : MajoranaIdx Γ, star (h0Matrix ε μ r s x y) = h0Matrix ε μ r s x y := by
    rintro ⟨f₁, σ₁, i⟩ ⟨f₂, σ₂, j⟩
    rw [h0def]
    fin_cases f₁ <;> fin_cases f₂ <;> simp
  rw [← h0Matrix_transpose ε μ r s]
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, hreal]

private lemma majoranaQuad_isHermitian {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hM : Mᴴ = -M) :
    (majoranaQuad M).IsHermitian := by
  have hquad : majoranaQuad M = (Complex.I / 4) •
      ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, M x y • (majoranaOp x * majoranaOp y) := rfl
  rw [Matrix.IsHermitian, hquad, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    (majoranaOp_isHermitian _).eq]
  rw [Finset.sum_comm]
  have hcoeff : star (Complex.I / 4) = -(Complex.I / 4) := by
    simp [div_eq_mul_inv]
  rw [hcoeff, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hxy : star (M y x) = -M x y := by simpa using congr_fun (congr_fun hM x) y
  rw [hxy, neg_smul, neg_neg]

/-- Hermiticity of the shifted grand canonical Hubbard Hamiltonian $H = H_0 + H_{\mathrm{int}}$. -/
theorem hubbardH_isHermitian {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) :
    (hubbardH (Γ := Γ) ε μ r s u).IsHermitian := by
  have hH : hubbardH (Γ := Γ) ε μ r s u = hubbardH0 ε μ r s + hubbardInt u := rfl
  have hH0 : (hubbardH0 (Γ := Γ) ε μ r s).IsHermitian := by
    rw [hubbardH0_eq_majoranaQuad]
    exact majoranaQuad_isHermitian (h0Matrix_conjTranspose ε μ r s)
  have hInt : (hubbardInt (Γ := Γ) u).IsHermitian := by
    rw [hubbardInt_eq_diagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    ext t
    change star ((u / 4 : ℂ) * ∑ j : Γ,
      if ((.up, j) ∈ t ↔ (.down, j) ∈ t) then (1 : ℂ) else -1) = _
    simp only [map_mul, map_div₀, map_sum, Complex.star_def, Complex.conj_ofReal, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hH]
  exact hH0.add hInt

private lemma exp_isHermitian_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (NormedSpace.exp H).IsHermitian := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.IsHermitian, ← Matrix.exp_conjTranspose, hH.eq]

private lemma exp_eq_mul_conjTranspose_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp H =
      NormedSpace.exp ((2⁻¹ : ℂ) • H) * (NormedSpace.exp ((2⁻¹ : ℂ) • H))ᴴ := by
  have hhalf : ((2⁻¹ : ℂ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
    simp
  rw [(exp_isHermitian_of_isHermitian hhalf).eq,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _), ← add_smul]
  norm_num

private lemma trace_exp_hermitian_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Matrix.trace (NormedSpace.exp H) ≠ 0 := by
  set B := NormedSpace.exp ((2⁻¹ : ℂ) • H)
  have hE : NormedSpace.exp H = B * Bᴴ := exp_eq_mul_conjTranspose_half hH
  intro hzero
  rw [hE] at hzero
  have hre : (Matrix.trace (B * Bᴴ)).re = ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    simp
  have hsum : ∑ i : ι, ∑ j : ι, ‖B i j‖ ^ 2 = 0 := by rw [← hre, hzero]; simp
  have hB0 : B = 0 := by
    ext i j
    have hi : ∑ k : ι, ‖B i k‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij : ‖B i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  have h1 : B * NormedSpace.exp (-((2⁻¹ : ℂ) • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl ((2⁻¹ : ℂ) • H)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [hB0, zero_mul] at h1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h01 := congr_fun (congr_fun h1 i₀) i₀
  simp at h01

/-- Non-vanishing of the grand canonical Hubbard partition function
$\mathrm{Tr}_{\mathcal{F}}(e^{-\beta H}) \ne 0$ for all parameters $\varepsilon, \mu, r, s, u,
\beta \in \mathbb{R}$. -/
theorem trace_exp_neg_beta_hubbardH_ne_zero {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) ≠ 0 := by
  have hH : (-(β : ℂ) • hubbardH (Γ := Γ) ε μ r s u).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hubbardH_isHermitian ε μ r s u).eq]
    simp
  exact trace_exp_hermitian_ne_zero hH

private lemma det_one_add_exp_hermitian_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (1 + NormedSpace.exp H).det ≠ 0 := by
  set B := NormedSpace.exp ((2⁻¹ : ℂ) • H)
  have hBh : B.IsHermitian := by
    refine exp_isHermitian_of_isHermitian ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]; simp
  have hE : NormedSpace.exp H = Bᴴ * B := by
    rw [exp_eq_mul_conjTranspose_half hH, hBh.eq]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct (star v) ((1 + Bᴴ * B) *ᵥ v) = 0 := by rw [← hE, hv0, dotProduct_zero]
  have hexp : dotProduct (star v) ((1 + Bᴴ * B) *ᵥ v) =
      dotProduct (star v) v + dotProduct (star (B *ᵥ v)) (B *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hnorm_dot : ∀ w : ι → ℂ, (dotProduct (star w) w).re = ∑ i : ι, ‖w i‖ ^ 2 := fun w ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]; simp
  have hre : ∑ i : ι, ‖v i‖ ^ 2 + ∑ i : ι, ‖(B *ᵥ v) i‖ ^ 2 = 0 := by
    rw [← hnorm_dot v, ← hnorm_dot (B *ᵥ v), ← Complex.add_re, ← hexp, hdot]; simp
  have hB_nonneg : 0 ≤ ∑ i : ι, ‖(B *ᵥ v) i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv_sum : ∑ i : ι, ‖v i‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  apply hv_ne
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv_sum i (Finset.mem_univ i)))

/-- Non-vanishing of $\det(I + e^{-i \beta h_0})$ for all $\varepsilon, \mu, r, s, \beta$. -/
theorem det_one_add_exp_neg_i_h0_ne_zero {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s β : ℝ) :
    (1 + NormedSpace.exp (-(Complex.I • ((β : ℂ) • h0Matrix (Γ := Γ) ε μ r s)))).det ≠ 0 := by
  refine det_one_add_exp_hermitian_ne_zero ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, h0Matrix_conjTranspose]
  simp

end HermiticityAndNonVanishing

section MatrixFubiniAndMeasureZero

private lemma differentiable_exp_add_smul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (r s : ι) :
    Differentiable ℂ (fun z : ℂ ↦ NormedSpace.exp (A + z • B) r s) := by
  open scoped Matrix.Norms.Operator in
  let proj : Matrix ι ι ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M r s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply s).comp (continuous_apply r) }
  intro z
  have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ A + w • B) z :=
    (differentiableAt_const A).add (differentiableAt_id.smul_const B)
  have hexp : DifferentiableAt ℂ (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) (A + z • B) :=
    (NormedSpace.exp_analytic (A + z • B)).differentiableAt
  exact proj.differentiableAt.comp z (hexp.comp z hlin)

private lemma continuous_matrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  open scoped Matrix.Norms.Operator in
  exact continuous_iff_continuousAt.mpr fun A ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) A).continuousAt

private lemma countable_zeros_of_entire_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {t₀ : ℝ} (ht₀ : g t₀ ≠ 0) :
    ({t : ℝ | g t = 0}).Countable := by
  let S : Set ℝ := {t : ℝ | g t = 0}
  have hisol : ∀ t ∈ S, ∃ ε > 0, ∀ t' ∈ S, |t' - t| < ε → t' = t := by
    intro t _
    by_contra hno
    push Not at hno
    have hfreq : ∃ᶠ z in 𝓝[≠] (t : ℂ), g z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨ε, hε, hsub⟩ := hU
      obtain ⟨t', ht'S, hlt, hne⟩ := hno ε hε
      refine ⟨(t' : ℂ), hsub ⟨?_, Complex.ofReal_injective.ne hne⟩, ht'S⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hlt
    have hall :=
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr
        hg).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ (t : ℂ)) hfreq
    exact ht₀ (hall (Set.mem_univ (t₀ : ℂ)))
  choose ε hε_pos hε_iso using fun t : S ↦ hisol t.1 t.2
  have hrat : ∀ t : S, ∃ p q : ℚ,
      t.1 - ε t / 2 < (p : ℝ) ∧ (p : ℝ) < t.1 ∧ t.1 < (q : ℝ) ∧ (q : ℝ) < t.1 + ε t / 2 :=
    fun t ↦ by
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (by linarith [hε_pos t] : t.1 - ε t / 2 < t.1)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith [hε_pos t] : t.1 < t.1 + ε t / 2)
      exact ⟨p, q, hp1, hp2, hq1, hq2⟩
  choose p q hp1 hp2 hq1 hq2 using hrat
  have hinj : Function.Injective (fun t : S ↦ (p t, q t)) := by
    intro t₁ t₂ heq
    have hp : p t₁ = p t₂ := congrArg Prod.fst heq
    have hq : q t₁ = q t₂ := congrArg Prod.snd heq
    have hlt : |t₂.1 - t₁.1| < ε t₁ := by
      rw [abs_lt]
      have h1 := hp1 t₁; have h2 := hp2 t₂; have h3 := hq1 t₂; have h4 := hq2 t₁
      rw [hp] at h1; rw [hq] at h4
      constructor <;> linarith [hε_pos t₁]
    exact Subtype.ext (hε_iso t₁ t₂.1 t₂.2 hlt).symm
  exact Set.countable_coe_iff.mp hinj.countable

private lemma gaussianReal_measure_zeros_of_entire {f : ℝ → ℂ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hfg : ∀ t : ℝ, g t = f t) {t₀ : ℝ} (ht₀ : f t₀ ≠ 0) :
    gaussianReal 0 1 {t : ℝ | f t = 0} = 0 := by
  have hset : {t : ℝ | f t = 0} = {t : ℝ | g t = 0} := by ext t; simp [hfg]
  rw [hset]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero
    ((countable_zeros_of_entire_ne_zero hg (by rw [hfg]; exact ht₀)).measure_zero volume)

private lemma measure_prod_zero_of_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {F : X × Y → ℂ} (hmeas : MeasurableSet {p : X × Y | F p = 0})
    {y₀ : Y} (hx : μ {x : X | F (x, y₀) = 0} = 0)
    (hy : ∀ x : X, F (x, y₀) ≠ 0 → ν {y : Y | F (x, y) = 0} = 0) :
    (μ.prod ν) {p : X × Y | F p = 0} = 0 := by
  rw [Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)).mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr hx] with x hx_ne
  exact hy x hx_ne

private lemma measure_pi_fin_zero_of_slices {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (P : (X → ℂ) → Prop)
    (hP_zero : ∀ f : X → ℂ, P f → (∃ x₀, f x₀ ≠ 0) → μ {x | f x = 0} = 0) :
    ∀ {n : ℕ} {F : (Fin n → X) → ℂ},
      Continuous F →
      (∀ (ω : Fin n → X) (i : Fin n), P (fun x ↦ F (Function.update ω i x))) →
      (∃ ω₀, F ω₀ ≠ 0) →
      (Measure.pi fun _ : Fin n ↦ μ) {ω | F ω = 0} = 0
  | 0, F, _, _, ⟨ω₀, hω₀⟩ => by
    have hemp : {ω : Fin 0 → X | F ω = 0} = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hω₀ (Subsingleton.elim ω₀ ω ▸ h)
    rw [hemp, measure_empty]
  | n + 1, F, hcont, hP, ⟨ω₀, hω₀⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have he_symm_cont : Continuous (fun p : X × (Fin n → X) ↦ e.symm p) := by
      refine continuous_pi fun i ↦ Fin.cases ?_ ?_ i
      · simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using continuous_fst
      · intro j
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def] using
          (continuous_apply j).comp continuous_snd
    have hcont_symm : Continuous (fun p : X × (Fin n → X) ↦ F (e.symm p)) :=
      hcont.comp he_symm_cont
    have hmeas : MeasurableSet {p : X × (Fin n → X) | F (e.symm p) = 0} :=
      (isClosed_singleton.preimage hcont_symm).measurableSet
    have hpre : {ω | F ω = 0} = e ⁻¹' {p : X × (Fin n → X) | F (e.symm p) = 0} := by
      ext ω; simp [e]
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
    refine measure_prod_zero_of_slices hmeas (y₀ := Fin.tail ω₀) ?_ ?_
    · have hfn : ∀ x : X, e.symm (x, Fin.tail ω₀) = Function.update ω₀ 0 x := fun x ↦ by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e, Fin.tail]
      simp_rw [hfn]
      exact hP_zero _ (hP ω₀ 0) ⟨ω₀ 0, by simpa using hω₀⟩
    · intro x hx
      refine measure_pi_fin_zero_of_slices P hP_zero
        (hcont_symm.comp (continuous_const.prodMk continuous_id))
        (fun y j ↦ ?_) ⟨Fin.tail ω₀, hx⟩
      have hupd : (fun x' : X ↦ F (e.symm (x, Function.update y j x'))) =
          fun x' ↦ F (Function.update (e.symm (x, y)) j.succ x') := by
        funext x'; congr 1; ext i
        refine Fin.cases ?_ ?_ i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro k
          by_cases hkj : k = j
          · subst hkj; simp [e]
          · simp [e, hkj]
      rw [hupd]
      exact hP (e.symm (x, y)) j.succ

private lemma siteGaussianMeasure_zero_of_slices {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {F : (Γ → ℝ) → ℂ} (hcont : Continuous F)
    (hslice : ∀ (φ : Γ → ℝ) (j : Γ),
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t : ℝ, g t = F (Function.update φ j t))
    (hw : ∃ φ₀ : Γ → ℝ, F φ₀ ≠ 0) :
    siteGaussianMeasure Γ {φ | F φ = 0} = 0 := by
  let e : Fin (Fintype.card Γ) ≃ Γ := (Fintype.equivFin Γ).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : Γ ↦ ℝ) e
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (Fintype.card Γ) ↦ gaussianReal 0 1)
      (siteGaussianMeasure Γ) :=
    measurePreserving_piCongrLeft (fun _ : Γ ↦ gaussianReal 0 1) e
  have hS_meas : MeasurableSet {φ : Γ → ℝ | F φ = 0} :=
    (isClosed_singleton.preimage hcont).measurableSet
  rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
  have heqv_apply : ∀ (y : Fin (Fintype.card Γ) → ℝ) (j : Γ), eqv y j = y (e.symm j) := by
    intro y j
    have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Γ ↦ ℝ) y (e.symm j)
    simpa [eqv] using h
  have hcont' : Continuous (fun y : Fin (Fintype.card Γ) → ℝ ↦ F (eqv y)) :=
    hcont.comp (continuous_pi fun j ↦ by
      have hfn : (fun y : Fin (Fintype.card Γ) → ℝ ↦ eqv y j) = fun y ↦ y (e.symm j) :=
        funext fun y ↦ heqv_apply y j
      rw [hfn]; exact continuous_apply (e.symm j))
  obtain ⟨φ₀, hφ₀⟩ := hw
  refine measure_pi_fin_zero_of_slices
    (fun f : ℝ → ℂ ↦ ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ t : ℝ, g t = f t)
    (fun f ⟨g, hg, hfg⟩ ⟨t₀, ht₀⟩ ↦ gaussianReal_measure_zeros_of_entire hg hfg ht₀)
    hcont' (fun y i ↦ ?_) ⟨eqv.symm φ₀, by simpa using hφ₀⟩
  obtain ⟨g, hg, hfg⟩ := hslice (eqv y) (e i)
  refine ⟨g, hg, fun t ↦ ?_⟩
  rw [hfg t]
  congr 1; ext j
  rw [heqv_apply]
  by_cases hj : j = e i
  · subst hj; simp
  · have hij : e.symm j ≠ i := fun h ↦ hj (by rw [← h, e.apply_symm_apply])
    rw [Function.update_of_ne hij, Function.update_of_ne hj, heqv_apply]

private lemma hubbardStepMeasure_zero_of_slices {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {F : HubbardStepNoise Γ → ℂ} (hcont : Continuous F)
    (h1 : ∀ (φ ξ θ : Γ → ℝ) (j : Γ), ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℝ, g t = F (Function.update φ j t, ξ, θ))
    (h2 : ∀ (φ ξ θ : Γ → ℝ) (j : Γ), ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℝ, g t = F (φ, Function.update ξ j t, θ))
    (h3 : ∀ (φ ξ θ : Γ → ℝ) (j : Γ), ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ t : ℝ, g t = F (φ, ξ, Function.update θ j t))
    (hw : ∃ s₀ : HubbardStepNoise Γ, F s₀ ≠ 0) :
    hubbardStepMeasure Γ {s | F s = 0} = 0 := by
  obtain ⟨⟨φ₀, ξ₀, θ₀⟩, h0⟩ := hw
  refine measure_prod_zero_of_slices (isClosed_singleton.preimage hcont).measurableSet
    (y₀ := (ξ₀, θ₀)) ?_ ?_
  · exact siteGaussianMeasure_zero_of_slices
      (hcont.comp (continuous_id.prodMk continuous_const))
      (fun φ j ↦ h1 φ ξ₀ θ₀ j) ⟨φ₀, h0⟩
  · intro φ hφ
    refine measure_prod_zero_of_slices
      (isClosed_singleton.preimage
        (hcont.comp (continuous_const.prodMk continuous_id))).measurableSet
      (y₀ := θ₀) ?_ ?_
    · exact siteGaussianMeasure_zero_of_slices
        (hcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        (fun ξ j ↦ h2 φ ξ θ₀ j) ⟨ξ₀, hφ⟩
    · intro ξ hξ
      exact siteGaussianMeasure_zero_of_slices
        (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
        (fun θ j ↦ h3 φ ξ θ j) ⟨θ₀, hξ⟩

private lemma list_prod_flatMap {α β : Type*} [Monoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

section MatrixElementwiseFubini

open scoped Matrix.Norms.Operator

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
noncomputable local instance instENormedAddCommMonoidMatrixOp {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddCommMonoid (Matrix m n ℂ) :=
  NormedAddCommGroup.toENormedAddCommMonoid

private lemma integrable_and_integral_matrix_mul_prod {α X Y : Type*} [Fintype α]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : X → Matrix α α ℂ} {G : Y → Matrix α α ℂ}
    (hF : Integrable F μ) (hG : Integrable G ν) :
    Integrable (fun p : X × Y ↦ F p.1 * G p.2) (μ.prod ν) ∧
    ∫ p : X × Y, F p.1 * G p.2 ∂(μ.prod ν) = (∫ x, F x ∂μ) * (∫ y, G y ∂ν) := by
  classical
  have hint : Integrable (fun p : X × Y ↦ F p.1 * G p.2) (μ.prod ν) :=
    (hF.norm.mul_prod hG.norm).mono'
      (hF.aestronglyMeasurable.comp_fst.mul hG.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun p ↦ norm_mul_le (F p.1) (G p.2))
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_prod _ hint]
  have hinner : ∀ x : X, ∫ y : Y, F x * G y ∂ν = F x * (∫ y : Y, G y ∂ν) := fun x ↦ by
    let L : Matrix α α ℂ →L[ℝ] Matrix α α ℂ :=
      { toFun := fun M ↦ F x * M
        map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
        map_smul' := fun c M ↦ by simp
        cont := continuous_const.mul continuous_id }
    exact L.integral_comp_comm hG
  simp_rw [hinner]
  let R : Matrix α α ℂ →L[ℝ] Matrix α α ℂ :=
    { toFun := fun M ↦ M * (∫ y : Y, G y ∂ν)
      map_add' := fun _ _ ↦ Matrix.add_mul _ _ _
      map_smul' := fun c M ↦ by simp
      cont := continuous_id.mul continuous_const }
  exact R.integral_comp_comm hF

private lemma integrable_and_integral_pi_list_prod {α X : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (F : Fin n → X → Matrix α α ℂ), (∀ i, Integrable (F i) μ) →
      Integrable (fun ω : Fin n → X ↦ ((List.finRange n).map fun i ↦ F i (ω i)).prod)
        (Measure.pi fun _ : Fin n ↦ μ) ∧
      ∫ ω : Fin n → X, ((List.finRange n).map fun i ↦ F i (ω i)).prod
          ∂(Measure.pi fun _ : Fin n ↦ μ) =
        ((List.finRange n).map fun i ↦ ∫ x, F i x ∂μ).prod
  | 0, _, _ => by
    refine ⟨integrable_const (1 : Matrix α α ℂ), ?_⟩
    simp [integral_const, probReal_univ]
  | n + 1, F, hF => by
    obtain ⟨ih_int, ih_val⟩ :=
      integrable_and_integral_pi_list_prod (fun i : Fin n ↦ F i.succ) (fun i ↦ hF i.succ)
    obtain ⟨hprod_int, hprod_val⟩ :=
      integrable_and_integral_matrix_mul_prod (hF 0) ih_int
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hcomp : (fun ω : Fin (n + 1) → X ↦
          ((List.finRange (n + 1)).map fun i ↦ F i (ω i)).prod) =
        (fun p : X × (Fin n → X) ↦
          F 0 p.1 * ((List.finRange n).map fun i ↦ F i.succ (p.2 i)).prod) ∘ e := by
      funext ω
      simp only [Function.comp_apply, List.finRange_succ, List.map_cons, List.prod_cons,
        List.map_map, e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    rw [hcomp]
    refine ⟨(hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int, ?_⟩
    have hcomp_int := MeasurePreserving.integral_comp' hmp (fun p : X × (Fin n → X) ↦
      F 0 p.1 * ((List.finRange n).map fun i ↦ F i.succ (p.2 i)).prod)
    change ∫ ω, ((fun p : X × (Fin n → X) ↦
      F 0 p.1 * ((List.finRange n).map fun i ↦ F i.succ (p.2 i)).prod) (e ω)) ∂_ = _
    rw [hcomp_int, hprod_val, ih_val, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map]
    rfl

private lemma list_prod_eq_noncommProd {Γ α : Type*} [Fintype Γ] [Fintype α] [DecidableEq α]
    (e : Fin (Fintype.card Γ) ≃ Γ) (f : Γ → Matrix α α ℂ)
    (hcomm : (↑(Finset.univ : Finset Γ) : Set Γ).Pairwise (Function.onFun Commute f)) :
    ((List.finRange (Fintype.card Γ)).map fun i ↦ f (e i)).prod =
      Finset.univ.noncommProd f hcomm := by
  classical
  have hpw : ∀ s : Finset Γ, (↑s : Set Γ).Pairwise (Function.onFun Commute f) :=
    fun s i _ j _ hij ↦ hcomm (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hmem : ∀ s : List (Fin (Fintype.card Γ)), s.Nodup →
      (s.map fun i ↦ f (e i)).prod =
        (s.map e).toFinset.noncommProd f (hpw _) := by
    intro s
    induction s with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have ha_not : e a ∉ (l.map e).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro b hb heq; exact hnd.1 (e.injective heq ▸ hb)
      simp only [List.map_cons, List.prod_cons]
      calc f (e a) * (l.map fun i ↦ f (e i)).prod
          = f (e a) * (l.map e).toFinset.noncommProd f (hpw _) := by rw [ih hnd.2]
        _ = (insert (e a) (l.map e).toFinset).noncommProd f (hpw _) :=
            (Finset.noncommProd_insert_of_notMem _ _ _ _ ha_not).symm
        _ = (e a :: l.map e).toFinset.noncommProd f (hpw _) :=
            Finset.noncommProd_congr (List.toFinset_cons.symm) (fun _ _ ↦ rfl) _
  have huniv : ((List.finRange (Fintype.card Γ)).map e).toFinset = Finset.univ := by
    ext j
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨e.symm j, e.apply_symm_apply j⟩
  exact (hmem _ (List.nodup_finRange _)).trans
    (Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) _)

private lemma integrable_and_integral_exp_site_channel {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (X : FockMat Γ) (hX : X * (X * X) = (-4 : ℂ) • X) (c : ℂ) :
    Integrable (fun φ : ℝ ↦ NormedSpace.exp ((c * (φ : ℂ)) • X)) (gaussianReal 0 1) ∧
    ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • X) ∂(gaussianReal 0 1) =
      NormedSpace.exp ((c ^ 2 / 2) • (X * X)) := by
  refine ⟨?_, gaussian_integral_exp_of_cube_eq_neg_four X hX c⟩
  simp_rw [exp_smul_of_cube_eq_neg_four X hX]
  have hexp_int (z : ℂ) : Integrable (fun φ : ℝ ↦ Complex.exp (z * (φ : ℂ))) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) z.re).mono'
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      (ae_of_all _ fun φ ↦ by rw [Complex.norm_exp]; simp)
  have hpos := hexp_int (2 * c * Complex.I)
  have hneg := hexp_int (-(2 * c * Complex.I))
  have hsin : Integrable (fun φ : ℝ ↦ Complex.sin (2 * (c * (φ : ℂ))) / 2) (gaussianReal 0 1) := by
    rw [show (fun φ : ℝ ↦ Complex.sin (2 * (c * (φ : ℂ))) / 2) =
        fun φ : ℝ ↦ ((Complex.exp ((2 * c * Complex.I) * (φ : ℂ)) -
          Complex.exp ((-(2 * c * Complex.I)) * (φ : ℂ))) / (2 * Complex.I)) / 2 from funext
      fun φ ↦ by
        rw [Complex.sin, show -(2 * (c * (φ : ℂ))) * Complex.I = (-(2 * c * Complex.I)) * (φ : ℂ)
          by ring, show 2 * (c * (φ : ℂ)) * Complex.I = (2 * c * Complex.I) * (φ : ℂ) by ring]
        field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]]
    exact ((hpos.sub hneg).div_const _).div_const _
  have hcos : Integrable (fun φ : ℝ ↦ (1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4)
      (gaussianReal 0 1) := by
    rw [show (fun φ : ℝ ↦ (1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4) =
        fun φ : ℝ ↦ (1 - (Complex.exp ((2 * c * Complex.I) * (φ : ℂ)) +
          Complex.exp ((-(2 * c * Complex.I)) * (φ : ℂ))) / 2) / 4 from funext fun φ ↦ by
      rw [Complex.cos, show -(2 * (c * (φ : ℂ))) * Complex.I = (-(2 * c * Complex.I)) * (φ : ℂ)
        by ring, show 2 * (c * (φ : ℂ)) * Complex.I = (2 * c * Complex.I) * (φ : ℂ) by ring]]
    exact ((integrable_const (1 : ℂ)).sub ((hpos.add hneg).div_const _)).div_const _
  exact ((integrable_const (1 : FockMat Γ)).add (hsin.smul_const X)).add (hcos.smul_const (X * X))

private lemma integrable_and_integral_site_channel {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (X : Γ → FockMat Γ) (hcube : ∀ j, X j * (X j * X j) = (-4 : ℂ) • X j)
    (hcomm : ∀ i j, i ≠ j → Commute (X i) (X j)) (c : ℂ) :
    Integrable (fun φ : Γ → ℝ ↦ NormedSpace.exp (∑ j : Γ, (c * (φ j : ℂ)) • X j))
      (siteGaussianMeasure Γ) ∧
    ∫ φ : Γ → ℝ, NormedSpace.exp (∑ j : Γ, (c * (φ j : ℂ)) • X j) ∂(siteGaussianMeasure Γ) =
      NormedSpace.exp ((c ^ 2 / 2) • ∑ j : Γ, X j * X j) := by
  let e : Fin (Fintype.card Γ) ≃ Γ := (Fintype.equivFin Γ).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : Γ ↦ ℝ) e
  have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (Fintype.card Γ) ↦ gaussianReal 0 1)
      (siteGaussianMeasure Γ) :=
    measurePreserving_piCongrLeft (fun _ : Γ ↦ gaussianReal 0 1) e
  have hexp_prod : ∀ φ : Γ → ℝ,
      NormedSpace.exp (∑ j : Γ, (c * (φ j : ℂ)) • X j) =
        ((List.finRange (Fintype.card Γ)).map
          fun i ↦ NormedSpace.exp ((c * (φ (e i) : ℂ)) • X (e i))).prod := fun φ ↦ by
    rw [Matrix.exp_sum_of_commute Finset.univ (fun j ↦ (c * (φ j : ℂ)) • X j)
      (fun i _ j _ hij ↦ ((hcomm i j hij).smul_left _).smul_right _)]
    exact (list_prod_eq_noncommProd e
      (fun j ↦ NormedSpace.exp ((c * (φ j : ℂ)) • X j))
      (fun i _ j _ hij ↦ (((hcomm i j hij).smul_left _).smul_right _).exp)).symm
  have hsite := fun i : Fin (Fintype.card Γ) ↦
    integrable_and_integral_exp_site_channel (X (e i)) (hcube (e i)) c
  obtain ⟨hpi_int, hpi_val⟩ := integrable_and_integral_pi_list_prod
    (fun i : Fin (Fintype.card Γ) ↦ fun x : ℝ ↦ NormedSpace.exp ((c * (x : ℂ)) • X (e i)))
    (fun i ↦ (hsite i).1)
  have hcomp : (fun y : Fin (Fintype.card Γ) → ℝ ↦
        NormedSpace.exp (∑ j : Γ, (c * (eqv y j : ℂ)) • X j)) =
      fun y ↦ ((List.finRange (Fintype.card Γ)).map
        fun i ↦ NormedSpace.exp ((c * (y i : ℂ)) • X (e i))).prod := by
    funext y
    rw [hexp_prod (eqv y)]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    have hi := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ : Γ ↦ ℝ) y i
    simp only [eqv] at hi ⊢
    rw [hi]
  have hint : Integrable (fun φ : Γ → ℝ ↦ NormedSpace.exp (∑ j : Γ, (c * (φ j : ℂ)) • X j))
      (siteGaussianMeasure Γ) := by
    rw [← hmp.integrable_comp_emb eqv.measurableEmbedding]
    change Integrable (fun y ↦ NormedSpace.exp (∑ j : Γ, (c * (eqv y j : ℂ)) • X j)) _
    rw [hcomp]; exact hpi_int
  refine ⟨hint, ?_⟩
  rw [← hmp.integral_comp' (f := eqv)]
  change ∫ y, NormedSpace.exp (∑ j : Γ, (c * (eqv y j : ℂ)) • X j) ∂_ = _
  rw [hcomp, hpi_val]
  have hmap : ((List.finRange (Fintype.card Γ)).map fun i ↦
        ∫ x : ℝ, NormedSpace.exp ((c * (x : ℂ)) • X (e i)) ∂(gaussianReal 0 1)) =
      (List.finRange (Fintype.card Γ)).map fun i ↦
        NormedSpace.exp ((c ^ 2 / 2) • (X (e i) * X (e i))) :=
    List.map_congr_left fun i _ ↦ (hsite i).2
  have hsq_comm : ∀ i j, i ≠ j → Commute ((c ^ 2 / 2) • (X i * X i)) ((c ^ 2 / 2) • (X j * X j)) :=
    fun i j hij ↦
      ((((hcomm i j hij).mul_left (hcomm i j hij)).mul_right
        ((hcomm i j hij).mul_left (hcomm i j hij))).smul_left _).smul_right _
  rw [hmap, list_prod_eq_noncommProd e
    (fun j ↦ NormedSpace.exp ((c ^ 2 / 2) • (X j * X j)))
    (fun i _ j _ hij ↦ (hsq_comm i j hij).exp), Finset.smul_sum,
    Matrix.exp_sum_of_commute Finset.univ _ (fun i _ j _ hij ↦ hsq_comm i j hij)]

end MatrixElementwiseFubini

end MatrixFubiniAndMeasureZero

/-! ### Theorem 5.2: Pfaffian Quantum Monte Carlo Representation (eqs. 3.9, 3.12, 3.14–3.18) -/

section Theorem52

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Thermodynamic evolution matrix $U_k(\phi, \xi, \theta) \in \mathrm{SO}(4|\Gamma|, \mathbb{C})$.
-/
noncomputable def hubbardThermoEvolution (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  thermoEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)

/-- Fock-space evolution operator $\prod_{\ell=1}^k e^{-dt H_0} e^{-dQ_1} e^{-dQ_2} e^{-dQ_3}$.
-/
noncomputable def hubbardFockEvolution (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) : FockMat Γ :=
  fockEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)

/-- Pfaffian QMC partition weight $Z_k(\phi, \xi, \theta) = \mathrm{Tr}_{\mathcal{F}}(\cdots)$.
-/
noncomputable def hubbardPartitionWeight (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) : ℂ :=
  fockPartition (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)

/-- Sample correlation matrix $G_k(\phi, \xi, \theta) = 2(I + U_k)^{-1} - I$. -/
noncomputable def hubbardCorrWeight (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  (2 : ℂ) • (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)⁻¹ - 1

/-- Grand canonical Majorana correlation matrix $C_\beta = \langle a a^T \rangle_\beta - I$. -/
noncomputable def majoranaCorrBeta (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  Matrix.of (fun x y ↦
    grandCanonicalExpect β (hubbardH ε μ r s u) (majoranaOp x * majoranaOp y)) - 1

/-- Four-factor Lie–Trotter operator $(e^{-dt H_0} e^{-dt H_1} e^{-dt H_2} e^{-dt H_3})^k$
with $dt = \beta / k$. -/
noncomputable def hubbardTrotterOp (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (k : ℕ) : FockMat Γ :=
  (NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH0 ε μ r s) *
    NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH1 u w₁ ε₁) *
    NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH2 u w₂ ε₂) *
    NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH3 u w₃ ε₃)) ^ k

theorem hubbardThermoEvolution_eq_prod (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω =
      ((List.finRange k).map fun ℓ ↦
        NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
        NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt (ω ℓ).1)) *
        NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt (ω ℓ).2.1)) *
        NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt (ω ℓ).2.2))).prod := by
  have hte : ∀ l, thermoEvolution (Γ := Γ) l = (l.map fun h ↦ NormedSpace.exp (-h)).prod :=
    fun _ ↦ rfl
  rw [hubbardThermoEvolution, hte, hubbardMatrixList, List.map_flatMap, list_prod_flatMap]
  congr 1; refine List.map_congr_left fun ℓ _ ↦ ?_
  simp [hubbardStepList, Matrix.mul_assoc]

theorem hubbardThermoEvolution_mul_transpose (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω *
        (hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)ᵀ = 1 :=
  thermoEvolution_mul_transpose (hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)

theorem det_hubbardThermoEvolution (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) :
    (hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω).det = 1 :=
  det_thermoEvolution (hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)

/-- Skew-symmetry $C_\beta^T = -C_\beta$ of the grand canonical Majorana correlation matrix. -/
theorem majoranaCorrBeta_transpose (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) :
    (majoranaCorrBeta (Γ := Γ) ε μ r s u β)ᵀ = -majoranaCorrBeta ε μ r s u β := by
  have hZ : Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH (Γ := Γ) ε μ r s u)) ≠ 0 :=
    trace_exp_neg_beta_hubbardH_ne_zero ε μ r s u β
  have hgc : ∀ A : FockMat Γ, grandCanonicalExpect β (hubbardH ε μ r s u) A =
      Matrix.trace (A * NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)) /
        Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)) := fun _ ↦ rfl
  ext x y
  simp only [majoranaCorrBeta, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply, hgc]
  by_cases hxy : x = y
  · subst hxy
    rw [majoranaOp_sq, Matrix.one_mul, div_self hZ]; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte, sub_zero]
    rw [majoranaOp_mul_swap hyx, Matrix.neg_mul, Matrix.trace_neg, neg_div]

omit [LinearOrder Γ] in
private lemma continuous_site_sum (c : ℂ) (M : Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Continuous (fun φ : Γ → ℝ ↦ ∑ j : Γ, (c * (φ j : ℂ)) • M j) :=
  continuous_finsetSum _ fun j _ ↦
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).smul
      continuous_const

private lemma continuous_exp_neg_i {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hf : Continuous f) :
    Continuous (fun x : X ↦ NormedSpace.exp (-(Complex.I • f x))) := by
  have hI : Continuous (fun _ : X ↦ Complex.I) := continuous_const
  exact continuous_matrix_exp.comp (hI.smul hf).neg

private noncomputable def hubbardStepMat (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) (st : HubbardStepNoise Γ) :
    Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
  NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1)) *
  NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1)) *
  NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2))

private lemma continuous_hubbardStepMat (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (ε₁ ε₂ ε₃ dt : ℝ) :
    Continuous (hubbardStepMat (Γ := Γ) ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt) := by
  have hc1 : Continuous (dh1Mat (Γ := Γ) sqrtU ν₁ ε₁ dt) := continuous_site_sum _ _
  have hc2 : Continuous (dh2Mat (Γ := Γ) sqrtU ν₂ ε₂ dt) := continuous_site_sum _ _
  have hc3 : Continuous (dh3Mat (Γ := Γ) sqrtU ν₃ ε₃ dt) := continuous_site_sum _ _
  have hp1 : Continuous (fun st : HubbardStepNoise Γ ↦ st.1) := continuous_fst
  have hp2 : Continuous (fun st : HubbardStepNoise Γ ↦ st.2.1) :=
    continuous_fst.comp continuous_snd
  have hp3 : Continuous (fun st : HubbardStepNoise Γ ↦ st.2.2) :=
    continuous_snd.comp continuous_snd
  have h0 : Continuous (fun _ : HubbardStepNoise Γ ↦
      NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)))) := continuous_const
  exact (((h0.matrix_mul (continuous_exp_neg_i (hc1.comp hp1))).matrix_mul
    (continuous_exp_neg_i (hc2.comp hp2))).matrix_mul
    (continuous_exp_neg_i (hc3.comp hp3)))

private lemma continuous_det_one_add_hubbardThermoEvolution (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (k : ℕ) :
    Continuous (fun ω : HubbardPathNoise Γ k ↦
      (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω).det) := by
  have hstep := continuous_hubbardStepMat (Γ := Γ) ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
  have hlist : ∀ l : List (Fin k),
      Continuous (fun ω : HubbardPathNoise Γ k ↦
        (l.map fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ)).prod) := by
    intro l
    induction l with
    | nil => simpa using continuous_const
    | cons ℓ rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hstep.comp (continuous_apply ℓ)).matrix_mul ih
  have h1 : Continuous (fun _ : HubbardPathNoise Γ k ↦
      (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)) := continuous_const
  refine (h1.add (hlist (List.finRange k))).matrix_det.congr fun ω ↦ ?_
  rw [hubbardThermoEvolution_eq_prod]; rfl

private lemma det_one_add_hubbardThermoEvolution_zero_ne_zero (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (k : ℕ) :
    (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
      (fun _ : Fin k ↦ (0, 0, 0))).det ≠ 0 := by
  have hzero : hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (0, 0, 0) =
      NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) := by
    simp [hubbardStepMat, dh1Mat, dh2Mat, dh3Mat, NormedSpace.exp_zero]
  have hU0 : hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
      (fun _ : Fin k ↦ (0, 0, 0)) =
      NormedSpace.exp (-(Complex.I • (((k : ℝ) * dt : ℝ) : ℂ) • h0Matrix ε μ r s)) := by
    rw [hubbardThermoEvolution_eq_prod]
    change ((List.finRange k).map fun _ ↦
      hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (0, 0, 0)).prod = _
    simp_rw [hzero, List.map_const', List.length_finRange, List.prod_replicate, ← Matrix.exp_nsmul]
    congr 1; ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  rw [hU0]
  exact det_one_add_exp_neg_i_h0_ne_zero ε μ r s ((k : ℝ) * dt)

private lemma differentiable_det_one_add_sandwich
    (L R A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ (1 + L * NormedSpace.exp (A + z • B) * R).det) := by
  have h1 (a' b') : Differentiable ℂ (fun z : ℂ ↦ (L * NormedSpace.exp (A + z • B)) a' b') := by
    simp_rw [Matrix.mul_apply]; exact Differentiable.fun_sum fun c _ ↦
      (differentiable_exp_add_smul_entry A B c b').const_mul (L a' c)
  have hmul (a b) : Differentiable ℂ (fun z : ℂ ↦ (L * NormedSpace.exp (A + z • B) * R) a b) := by
    simp_rw [Matrix.mul_apply]; exact Differentiable.fun_sum fun c _ ↦ (h1 a c).mul_const (R c b)
  rw [show (fun z : ℂ ↦ (1 + L * NormedSpace.exp (A + z • B) * R).det) =
      fun z ↦ ∑ σ : Equiv.Perm (MajoranaIdx Γ), (Equiv.Perm.sign σ : ℂ) *
        ∏ a : MajoranaIdx Γ, ((1 : Matrix _ _ ℂ) (σ a) a +
          (L * NormedSpace.exp (A + z • B) * R) (σ a) a) from funext fun z ↦ by
    rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def]]
  exact Differentiable.fun_sum fun σ _ ↦ (Differentiable.fun_finsetProd fun a _ ↦
    (differentiable_const _).fun_add (hmul (σ a) a)).const_mul _

private lemma hubbardThermoEvolution_update_split (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) {k : ℕ} (ω : HubbardPathNoise Γ k) (ℓ₀ : Fin k) :
    ∃ L R : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ, ∀ st : HubbardStepNoise Γ,
      hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (Function.update ω ℓ₀ st) =
        L * hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st * R := by
  let l1 := (List.finRange k).take ℓ₀; let l2 := (List.finRange k).drop (ℓ₀.1 + 1)
  have hsplit : List.finRange k = l1 ++ ℓ₀ :: l2 := by
    have hlt : ℓ₀.1 < (List.finRange k).length := by simp
    conv_lhs => rw [← List.take_append_drop ℓ₀.1 (List.finRange k),
      List.drop_eq_getElem_cons hlt, show (List.finRange k)[ℓ₀.1] = ℓ₀ by simp]
  have hnot1 : ℓ₀ ∉ l1 := fun hm ↦ by
    rcases List.mem_iff_getElem.mp hm with ⟨i, hi, hget⟩
    simp only [l1, List.getElem_take, List.getElem_finRange] at hget
    exact (ne_of_lt (lt_of_lt_of_le hi (List.length_take_le _ _))) (congrArg Fin.val hget)
  have hnot2 : ℓ₀ ∉ l2 := fun hm ↦ by
    rcases List.mem_iff_getElem.mp hm with ⟨i, _, hget⟩
    simp only [l2, List.getElem_drop, List.getElem_finRange] at hget
    have : ℓ₀.1 + 1 + i = ℓ₀.1 := congrArg Fin.val hget; omega
  refine ⟨(l1.map fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ)).prod,
    (l2.map fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (ω ℓ)).prod, fun st ↦ ?_⟩
  rw [hubbardThermoEvolution_eq_prod]
  change ((List.finRange k).map fun ℓ ↦
    hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt (Function.update ω ℓ₀ st ℓ)).prod = _
  rw [hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    Function.update_self, show l1.map (fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
      (Function.update ω ℓ₀ st ℓ)) = l1.map (fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ dt (ω ℓ)) from List.map_congr_left fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (fun heq : ℓ = ℓ₀ ↦ hnot1 (heq ▸ hℓ))],
    show l2.map (fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt
      (Function.update ω ℓ₀ st ℓ)) = l2.map (fun ℓ ↦ hubbardStepMat ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ dt (ω ℓ)) from List.map_congr_left fun ℓ hℓ ↦ by
      rw [Function.update_of_ne (fun heq : ℓ = ℓ₀ ↦ hnot2 (heq ▸ hℓ))]]; simp [Matrix.mul_assoc]

private lemma neg_i_site_sum_update (M : Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)
    (φ : Γ → ℝ) (j : Γ) (c : ℂ) :
    ∃ A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ, ∀ t : ℝ,
      -(Complex.I • ∑ i : Γ, (c * (Function.update φ j t i : ℂ)) • M i) = A + (t : ℂ) • B := by
  refine ⟨-(Complex.I • ∑ i ∈ Finset.univ.erase j, (c * (φ i : ℂ)) • M i),
    -(Complex.I • (c • M j)), fun t ↦ ?_⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, smul_add,
    neg_add, add_comm]
  congr 1
  · congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · simp only [smul_neg, smul_smul]; congr 2; ring

private lemma differentiable_slice_det_of_channel (L R : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)
    (M : Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (φ : Γ → ℝ) (j : Γ) (c : ℂ) :
    ∃ (A B : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧
      (∀ z : ℂ, g z = (1 + L * NormedSpace.exp (A + z • B) * R).det) ∧
      (∀ t : ℝ, -(Complex.I • ∑ i : Γ, (c * (Function.update φ j t i : ℂ)) • M i) =
        A + (t : ℂ) • B) := by
  obtain ⟨A, B, hAB⟩ := neg_i_site_sum_update M φ j c
  exact ⟨A, B, fun z ↦ (1 + L * NormedSpace.exp (A + z • B) * R).det,
    differentiable_det_one_add_sandwich L R A B, fun _ ↦ rfl, hAB⟩

/-- Almost-everywhere non-vanishing of $\det(I + U_k(\phi, \xi, \theta))$ under the Gaussian QMC
measure $dP_k$. -/
theorem ae_det_one_add_hubbardThermoEvolution_ne_zero (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂(hubbardQMCMeasure Γ k),
      (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω).det ≠ 0 := by
  let F : HubbardPathNoise Γ k → ℂ := fun ω ↦
    (1 + hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω).det
  have hF_cont : Continuous F :=
    continuous_det_one_add_hubbardThermoEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt k
  have h0_ne : F (fun _ ↦ (0, 0, 0)) ≠ 0 :=
    det_one_add_hubbardThermoEvolution_zero_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt k
  have hmeas_zero : hubbardQMCMeasure Γ k {ω | F ω = 0} = 0 := by
    refine measure_pi_fin_zero_of_slices
      (fun g : HubbardStepNoise Γ → ℂ ↦ Continuous g ∧
        (∀ φ ξ θ j, ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
          ∀ t : ℝ, h t = g (Function.update φ j t, ξ, θ)) ∧
        (∀ φ ξ θ j, ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
          ∀ t : ℝ, h t = g (φ, Function.update ξ j t, θ)) ∧
        (∀ φ ξ θ j, ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
          ∀ t : ℝ, h t = g (φ, ξ, Function.update θ j t)))
      (fun g ⟨hg_c, hg1, hg2, hg3⟩ hw ↦ hubbardStepMeasure_zero_of_slices hg_c hg1 hg2 hg3 hw)
      hF_cont (fun ω ℓ₀ ↦ ?_) ⟨fun _ ↦ (0, 0, 0), h0_ne⟩
    obtain ⟨L, R, hLR⟩ :=
      hubbardThermoEvolution_update_split ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω ℓ₀
    have hupd_cont : Continuous (fun st : HubbardStepNoise Γ ↦ F (Function.update ω ℓ₀ st)) :=
      hF_cont.comp ((continuous_update ℓ₀).comp
        ((continuous_const : Continuous fun _ : HubbardStepNoise Γ ↦ ω).prodMk continuous_id))
    refine ⟨hupd_cont, ?_, ?_, ?_⟩
    · intro φ ξ θ j
      let L' := L * NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)))
      let R' := NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ)) *
        NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt θ)) * R
      obtain ⟨A, B, g, hg, hgz, hAB⟩ := differentiable_slice_det_of_channel L' R'
        (fun i ↦ chanD ν₁ (ε₁ : ℂ) i) φ j (sqrtU * ((Real.sqrt dt : ℝ) : ℂ))
      refine ⟨g, hg, fun t ↦ ?_⟩
      rw [hgz t]; dsimp only [F]
      rw [hLR, hubbardStepMat, dh1Mat, hAB t]; simp only [L', R', Matrix.mul_assoc]
    · intro φ ξ θ j
      let L' := L * NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
        NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ))
      let R' := NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt θ)) * R
      obtain ⟨A, B, g, hg, hgz, hAB⟩ := differentiable_slice_det_of_channel L' R'
        (fun i ↦ chanE ν₂ (ε₂ : ℂ) i) ξ j (sqrtU * ((Real.sqrt dt : ℝ) : ℂ))
      refine ⟨g, hg, fun t ↦ ?_⟩
      rw [hgz t]; dsimp only [F]
      rw [hLR, hubbardStepMat, dh2Mat, hAB t]; simp only [L', R', Matrix.mul_assoc]
    · intro φ ξ θ j
      let L' := L * NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s))) *
        NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ)) *
        NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ))
      obtain ⟨A, B, g, hg, hgz, hAB⟩ := differentiable_slice_det_of_channel L' R
        (fun i ↦ chanF ν₃ (ε₃ : ℂ) i) θ j (sqrtU * ((Real.sqrt dt : ℝ) : ℂ))
      refine ⟨g, hg, fun t ↦ ?_⟩
      rw [hgz t]; dsimp only [F]
      rw [hLR, hubbardStepMat, dh3Mat, hAB t]; simp only [L', Matrix.mul_assoc]
  exact compl_mem_ae_iff.mpr (by simpa [F] using hmeas_zero)

/-- Almost-everywhere non-vanishing of the Pfaffian partition weight $Z_k(\phi, \xi, \theta)$
under $dP_k$. -/
theorem ae_hubbardPartitionWeight_ne_zero (ε : Matrix Γ Γ ℝ) (μ r s : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (k : ℕ) :
    ∀ᵐ ω ∂(hubbardQMCMeasure Γ k),
      hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω ≠ 0 := by
  filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃
    ε₁ ε₂ ε₃ dt k] with ω hdet
  exact (fockPartition_ne_zero_iff_det_ne_zero
    (hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt ω)).mpr hdet

section IntegralRepresentation

open scoped Matrix.Norms.Operator

/-- Local `ENormedAddCommMonoid` instance on matrices from the operator norm. -/
noncomputable local instance instENormedAddCommMonoidMatrixOp' {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddCommMonoid (Matrix m n ℂ) :=
  NormedAddCommGroup.toENormedAddCommMonoid

private lemma majoranaQuadRaw_neg_i_h0 (ε : Matrix Γ Γ ℝ) (μ r s dt : ℝ) :
    -majoranaQuadRaw (Complex.I • ((dt : ℂ) • h0Matrix (Γ := Γ) ε μ r s)) =
      -(dt : ℂ) • hubbardH0 ε μ r s := by
  rw [smul_comm, majoranaQuadRaw_smul, ← majoranaQuad_eq_majoranaQuadRaw,
    ← hubbardH0_eq_majoranaQuad, neg_smul]

private lemma majoranaQuad_sum_smul (s : Finset Γ) (c : Γ → ℂ)
    (M : Γ → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuad (∑ j ∈ s, c j • M j) = ∑ j ∈ s, c j • majoranaQuad (M j) := by
  induction s using Finset.induction with
  | empty => simp [majoranaQuad_eq_majoranaQuadRaw, majoranaQuadRaw_zero]
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, majoranaQuad_eq_majoranaQuadRaw,
      smul_add, majoranaQuadRaw_add, ← majoranaQuad_eq_majoranaQuadRaw,
      ← majoranaQuad_eq_majoranaQuadRaw, ih, majoranaQuad_eq_majoranaQuadRaw, smul_comm,
      majoranaQuadRaw_smul, ← majoranaQuad_eq_majoranaQuadRaw]

private lemma majoranaQuadRaw_neg_i_dh1 (sqrtU ν₁ : ℂ) (ε₁ dt : ℝ) (φ : Γ → ℝ) :
    -majoranaQuadRaw (Complex.I • dh1Mat sqrtU ν₁ ε₁ dt φ) =
      ∑ j : Γ, ((-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₁ / 2)) * (φ j : ℂ)) •
        hsSiteOp1 ε₁ j := by
  rw [← majoranaQuad_eq_majoranaQuadRaw, dh1Mat, majoranaQuad_sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majoranaQuad_chanD_eq, smul_smul, ← neg_smul]; congr 1; ring

private lemma majoranaQuadRaw_neg_i_dh2 (sqrtU ν₂ : ℂ) (ε₂ dt : ℝ) (ξ : Γ → ℝ) :
    -majoranaQuadRaw (Complex.I • dh2Mat sqrtU ν₂ ε₂ dt ξ) =
      ∑ j : Γ, ((-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₂ / 2)) * (ξ j : ℂ)) •
        hsSiteOp2 ε₂ j := by
  rw [← majoranaQuad_eq_majoranaQuadRaw, dh2Mat, majoranaQuad_sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majoranaQuad_chanE_eq, smul_smul, ← neg_smul]; congr 1; ring

private lemma majoranaQuadRaw_neg_i_dh3 (sqrtU ν₃ : ℂ) (ε₃ dt : ℝ) (θ : Γ → ℝ) :
    -majoranaQuadRaw (Complex.I • dh3Mat sqrtU ν₃ ε₃ dt θ) =
      ∑ j : Γ, ((-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₃ / 2)) * (θ j : ℂ)) •
        hsSiteOp3 ε₃ j := by
  rw [← majoranaQuad_eq_majoranaQuadRaw, dh3Mat, majoranaQuad_sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [majoranaQuad_chanF_eq, smul_smul, ← neg_smul]; congr 1; ring

private lemma hs_coupling_half_sq {u dt w ε : ℝ} {sqrtU ν : ℂ} (hdt : 0 ≤ dt)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν : ν ^ 2 = ((w * ε : ℝ) : ℂ)) :
    (-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν / 2)) ^ 2 / 2 =
      -(dt : ℂ) * ((u / 8 * w * ε : ℝ) : ℂ) := by
  have hsqdt : ((Real.sqrt dt : ℝ) : ℂ) ^ 2 = (dt : ℂ) := by exact_mod_cast Real.sq_sqrt hdt
  calc (-(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν / 2)) ^ 2 / 2
      = Complex.I ^ 2 * sqrtU ^ 2 * ((Real.sqrt dt : ℝ) : ℂ) ^ 2 * ν ^ 2 / 8 := by ring
    _ = -(dt : ℂ) * ((u / 8 * w * ε : ℝ) : ℂ) := by
        rw [Complex.I_sq, hsqrtU, hsqdt, hν]; push_cast; ring

/-- Exact discrete-time Gaussian representation of the Fock-space Lie–Trotter operator:
$\int dP_k(\phi, \xi, \theta) \prod_{\ell=1}^k e^{-dt H_0} e^{-dQ_1(\phi_\ell)}
e^{-dQ_2(\xi_\ell)} e^{-dQ_3(\theta_\ell)} = (e^{-dt H_0} e^{-dt H_1} e^{-dt H_2}
e^{-dt H_3})^k$. -/
theorem integrable_and_integral_hubbardFockEvolution (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    Integrable (hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k))
      (hubbardQMCMeasure Γ k) ∧
    ∫ ω, hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k) =
      hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k := by
  let dt := β / (k : ℝ)
  have hdt : 0 ≤ dt := div_nonneg hβ (Nat.cast_nonneg k)
  let c₁ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₁ / 2)
  let c₂ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₂ / 2)
  let c₃ : ℂ := -(Complex.I * sqrtU * ((Real.sqrt dt : ℝ) : ℂ) * ν₃ / 2)
  let E₀ : FockMat Γ := NormedSpace.exp (-(dt : ℂ) • hubbardH0 ε μ r s)
  let F₁ : (Γ → ℝ) → FockMat Γ :=
    fun φ ↦ NormedSpace.exp (∑ j : Γ, (c₁ * (φ j : ℂ)) • hsSiteOp1 ε₁ j)
  let F₂ : (Γ → ℝ) → FockMat Γ :=
    fun ξ ↦ NormedSpace.exp (∑ j : Γ, (c₂ * (ξ j : ℂ)) • hsSiteOp2 ε₂ j)
  let F₃ : (Γ → ℝ) → FockMat Γ :=
    fun θ ↦ NormedSpace.exp (∑ j : Γ, (c₃ * (θ j : ℂ)) • hsSiteOp3 ε₃ j)
  obtain ⟨hI₁, hV₁⟩ := integrable_and_integral_site_channel (hsSiteOp1 ε₁) (hsSiteOp1_cube h1)
    (fun _ _ h ↦ hsSiteOp1_commute (Γ := Γ) ε₁ h) c₁
  obtain ⟨hI₂, hV₂⟩ := integrable_and_integral_site_channel (hsSiteOp2 ε₂) (hsSiteOp2_cube h2)
    (fun _ _ h ↦ hsSiteOp2_commute (Γ := Γ) ε₂ h) c₂
  obtain ⟨hI₃, hV₃⟩ := integrable_and_integral_site_channel (hsSiteOp3 ε₃) (hsSiteOp3_cube h3)
    (fun _ _ h ↦ hsSiteOp3_commute (Γ := Γ) ε₃ h) c₃
  have hE1 : NormedSpace.exp ((c₁ ^ 2 / 2) • ∑ j : Γ, hsSiteOp1 ε₁ j * hsSiteOp1 ε₁ j) =
      NormedSpace.exp (-(dt : ℂ) • hubbardH1 u w₁ ε₁) := by
    rw [show hubbardH1 (Γ := Γ) u w₁ ε₁ =
      ((u / 8 * w₁ * ε₁ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp1 ε₁ j * hsSiteOp1 ε₁ j from rfl,
      smul_smul, hs_coupling_half_sq hdt hsqrtU hν₁]
  have hE2 : NormedSpace.exp ((c₂ ^ 2 / 2) • ∑ j : Γ, hsSiteOp2 ε₂ j * hsSiteOp2 ε₂ j) =
      NormedSpace.exp (-(dt : ℂ) • hubbardH2 u w₂ ε₂) := by
    rw [show hubbardH2 (Γ := Γ) u w₂ ε₂ =
      ((u / 8 * w₂ * ε₂ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp2 ε₂ j * hsSiteOp2 ε₂ j from rfl,
      smul_smul, hs_coupling_half_sq hdt hsqrtU hν₂]
  have hE3 : NormedSpace.exp ((c₃ ^ 2 / 2) • ∑ j : Γ, hsSiteOp3 ε₃ j * hsSiteOp3 ε₃ j) =
      NormedSpace.exp (-(dt : ℂ) • hubbardH3 u w₃ ε₃) := by
    rw [show hubbardH3 (Γ := Γ) u w₃ ε₃ =
      ((u / 8 * w₃ * ε₃ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp3 ε₃ j * hsSiteOp3 ε₃ j from rfl,
      smul_smul, hs_coupling_half_sq hdt hsqrtU hν₃]
  rw [hE1] at hV₁; rw [hE2] at hV₂; rw [hE3] at hV₃
  obtain ⟨hI₂₃, hV₂₃⟩ := integrable_and_integral_matrix_mul_prod hI₂ hI₃
  let L₀ : FockMat Γ →L[ℝ] FockMat Γ :=
    { toFun := fun M ↦ E₀ * M
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ by simp
      cont := continuous_const.mul continuous_id }
  have hI₀₁ : Integrable (fun φ : Γ → ℝ ↦ E₀ * F₁ φ) (siteGaussianMeasure Γ) :=
    L₀.integrable_comp hI₁
  have hV₀₁ : ∫ φ, E₀ * F₁ φ ∂(siteGaussianMeasure Γ) =
      E₀ * NormedSpace.exp (-(dt : ℂ) • hubbardH1 u w₁ ε₁) := by
    rw [← hV₁]; exact L₀.integral_comp_comm hI₁
  obtain ⟨hIstep, hVstep⟩ := integrable_and_integral_matrix_mul_prod hI₀₁ hI₂₃
  let stepOp : HubbardStepNoise Γ → FockMat Γ := fun st ↦
    (E₀ * F₁ st.1) * (F₂ st.2.1 * F₃ st.2.2)
  have hstep_m : hubbardStepMeasure Γ =
      (siteGaussianMeasure Γ).prod ((siteGaussianMeasure Γ).prod (siteGaussianMeasure Γ)) := rfl
  rw [← hstep_m] at hIstep hVstep
  have hstep_val : ∫ st : HubbardStepNoise Γ, stepOp st ∂(hubbardStepMeasure Γ) =
      E₀ * NormedSpace.exp (-(dt : ℂ) • hubbardH1 u w₁ ε₁) *
        (NormedSpace.exp (-(dt : ℂ) • hubbardH2 u w₂ ε₂) *
         NormedSpace.exp (-(dt : ℂ) • hubbardH3 u w₃ ε₃)) := by
    rw [hVstep, hV₀₁, hV₂₃, hV₂, hV₃]
  have hfe : ∀ l, fockEvolution (Γ := Γ) l =
      (l.map fun h ↦ NormedSpace.exp (-majoranaQuadRaw h)).prod := fun _ ↦ rfl
  have hfock_eq : hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt =
      fun ω ↦ ((List.finRange k).map fun ℓ ↦ stepOp (ω ℓ)).prod := by
    funext ω
    rw [hubbardFockEvolution, hfe, hubbardMatrixList, List.map_flatMap, list_prod_flatMap]
    congr 1; refine List.map_congr_left fun ℓ _ ↦ ?_
    simp only [hubbardStepList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one, majoranaQuadRaw_neg_i_h0, majoranaQuadRaw_neg_i_dh1,
      majoranaQuadRaw_neg_i_dh2, majoranaQuadRaw_neg_i_dh3, stepOp, E₀, F₁, F₂, F₃, c₁, c₂, c₃,
      Matrix.mul_assoc]
  obtain ⟨hIall, hVall⟩ := integrable_and_integral_pi_list_prod
    (fun _ : Fin k ↦ stepOp) (fun _ ↦ hIstep)
  rw [hfock_eq]
  refine ⟨hIall, ?_⟩
  change ∫ ω, ((List.finRange k).map fun ℓ ↦ stepOp (ω ℓ)).prod
      ∂(Measure.pi fun _ : Fin k ↦ hubbardStepMeasure Γ) = _
  rw [hVall, List.map_const', List.length_finRange, List.prod_replicate, hstep_val,
    hubbardTrotterOp]
  simp only [E₀, dt, Matrix.mul_assoc]

end IntegralRepresentation

/-- Exact Gaussian QMC expectation of $\mathrm{Tr}_{\mathcal{F}}(A W_k(\omega))$ at Trotter step
$k$, equaling $\mathrm{Tr}_{\mathcal{F}}(A W^{(k)})$ for every Fock operator $A$. -/
theorem trace_integral_hubbardFockEvolution (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) (A : FockMat Γ) :
    ∫ ω, Matrix.trace (A * hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω)
        ∂(hubbardQMCMeasure Γ k) =
      Matrix.trace (A * hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) := by
  open scoped Matrix.Norms.Operator in
  let _ : ENormedAddCommMonoid (FockMat Γ) := NormedAddCommGroup.toENormedAddCommMonoid
  obtain ⟨hI, hV⟩ := integrable_and_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    sqrtU ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
  let T : FockMat Γ →L[ℝ] ℂ :=
    { toFun := fun M ↦ Matrix.trace (A * M)
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c M ↦ by simp [Matrix.trace_smul]
      cont := by
        rw [show (fun M : FockMat Γ ↦ Matrix.trace (A * M)) = fun M ↦ ∑ i, ∑ j, A i j * M j i from
          funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_apply j)) }
  rw [← hV]; exact T.integral_comp_comm hI

/-- Partition function expectation at fixed Trotter step $k$:
$\int Z_k(\phi, \xi, \theta)\, dP_k = \mathrm{Tr}_{\mathcal{F}}(W^{(k)})$. -/
theorem theorem_5_2_partition_discrete (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k)) =
      Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) := by
  have h := trace_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
    hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃ 1
  have hfp : ∀ l, fockPartition (Γ := Γ) l = Matrix.trace (fockEvolution l) := fun _ ↦ rfl
  simpa only [hubbardPartitionWeight, hubbardFockEvolution, hfp, Matrix.one_mul] using h

/-- Partition function in the Lie–Trotter limit $k \to \infty$:
$\lim_{k \to \infty} (\int Z_k\, dP_k) e^{-\beta \frac{u}{4}(w\varepsilon)|\Gamma|} =
\mathrm{Tr}_{\mathcal{F}}(e^{-\beta H})$. -/
theorem theorem_5_2_partition_tendsto (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) *
        Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
          (Fintype.card Γ : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)))) := by
  have htr_cont : Continuous (Matrix.trace : FockMat Γ → ℂ) :=
    continuous_finsetSum _ fun s _ ↦ (continuous_apply s).comp (continuous_apply s)
  refine ((htr_cont.tendsto _).comp
    (tendsto_lieTrotter_hubbard ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β hw h1 h2 h3)).congr fun k ↦ ?_
  simp only [Function.comp_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    mul_comm (Complex.exp _)]
  rw [theorem_5_2_partition_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
    hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃, hubbardTrotterOp]

/-- Lie–Trotter convergence of the discrete Trotter expectation ratio
$\mathrm{Tr}_{\mathcal{F}}(A W^{(k)}) / \mathrm{Tr}_{\mathcal{F}}(W^{(k)}) \to
\langle A \rangle_\beta$ together with eventual non-vanishing of
$\mathrm{Tr}_{\mathcal{F}}(W^{(k)})$. -/
theorem tendsto_trace_hubbardTrotterOp_div (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (A : FockMat Γ) :
    (∀ᶠ k : ℕ in atTop, Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) ≠ 0) ∧
    Tendsto (fun k : ℕ ↦
        Matrix.trace (A * hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) /
          Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k))
      atTop (𝓝 (grandCanonicalExpect β (hubbardH ε μ r s u) A)) := by
  let c : ℂ := Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
    (Fintype.card Γ : ℝ) : ℝ) : ℂ))
  have hc_ne : c ≠ 0 := Complex.exp_ne_zero _
  have htr_cont (B : FockMat Γ) : Continuous (fun M : FockMat Γ ↦ Matrix.trace (B * M)) := by
    rw [show (fun M : FockMat Γ ↦ Matrix.trace (B * M)) = fun M ↦ ∑ i, ∑ j, B i j * M j i from
      funext fun M ↦ by simp [Matrix.trace, Matrix.mul_apply]]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  have hlt := tendsto_lieTrotter_hubbard ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β hw h1 h2 h3
  have hnum := ((htr_cont A).tendsto _).comp hlt
  have hden := ((htr_cont 1).tendsto _).comp hlt
  have hZ_ne : Matrix.trace (1 * NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)) ≠ 0 := by
    rw [Matrix.one_mul]; exact trace_exp_neg_beta_hubbardH_ne_zero ε μ r s u β
  have hev : ∀ᶠ k : ℕ in atTop,
      Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) ≠ 0 := by
    filter_upwards [hden.eventually_ne hZ_ne] with k hk h0
    apply hk; change Matrix.trace (1 * (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k *
      c • (1 : FockMat Γ))) = 0
    rw [Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, h0, smul_zero]
  refine ⟨hev, ?_⟩
  have hgc : grandCanonicalExpect β (hubbardH ε μ r s u) A =
      Matrix.trace (A * NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)) /
        Matrix.trace (1 * NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u)) := by
    change _ / Matrix.trace (NormedSpace.exp _) = _; rw [Matrix.one_mul]
  rw [hgc]; refine (hnum.div hden hZ_ne).congr fun k ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]
  rw [mul_div_mul_left _ _ hc_ne]; rfl

/-- Correlation matrix expectation at fixed Trotter step $k$:
$(\int G_{k,xy} Z_k\, dP_k) / (\int Z_k\, dP_k) =
\mathrm{Tr}_{\mathcal{F}}(a_x a_y W^{(k)}) / \mathrm{Tr}_{\mathcal{F}}(W^{(k)}) - \delta_{xy}$. -/
theorem theorem_5_2_corr_discrete (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ)
    (hβ : 0 ≤ β) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (hZk : Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) ≠ 0)
    (x y : MajoranaIdx Γ) :
    (∫ ω, hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
        hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k)) /
      (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k)) =
      Matrix.trace (majoranaOp x * majoranaOp y *
        hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) /
        Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) -
      (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) x y := by
  have hae : (fun ω ↦ hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
        hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) =ᵐ[hubbardQMCMeasure Γ k]
      fun ω ↦ Matrix.trace ((majoranaOp x * majoranaOp y -
        (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) x y • (1 : FockMat Γ)) *
        hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) := by
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ (β / k) k] with ω hdet
    have hskew := hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
    have hZ : hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω ≠ 0 :=
      (fockPartition_ne_zero_iff_det_ne_zero hskew).mpr hdet
    have hGxy := congr_fun (congr_fun (theorem_5_1_corrMat hskew hZ hdet).1 x) y
    have hcorr : majoranaCorrMat (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) x y =
        Matrix.trace (majoranaOp x * majoranaOp y *
          hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) /
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω -
        (1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) x y := rfl
    change ((2 : ℂ) •
      (1 + thermoEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω))⁻¹ - 1)
        x y * hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω = _
    rw [← hGxy, hcorr, sub_mul, div_mul_cancel₀ _ hZ, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rfl
  rw [integral_congr_ae hae,
    trace_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
      hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃,
    theorem_5_2_partition_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
      hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_div, mul_div_cancel_right₀ _ hZk]

/-- Correlation matrix in the Lie–Trotter limit $k \to \infty$:
$\lim_{k \to \infty} (\int G_{k,xy} Z_k\, dP_k) / (\int Z_k\, dP_k) = (C_\beta)_{xy}$. -/
theorem theorem_5_2_corr_tendsto (ε : Matrix Γ Γ ℝ)
    (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ)
    (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ))
    (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ)) (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (x y : MajoranaIdx Γ) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (majoranaCorrBeta ε μ r s u β x y)) := by
  obtain ⟨hev, hlim⟩ := tendsto_trace_hubbardTrotterOp_div ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    hw h1 h2 h3 (majoranaOp x * majoranaOp y)
  refine (hlim.sub_const ((1 : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) x y)).congr' ?_
  filter_upwards [hev] with k hk
  exact (theorem_5_2_corr_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
    hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃ hk x y).symm

/-- Combined one-step Pfaffian product for
$dh^k = i\,dt\,h_0 + i\,dh_1(\phi) + i\,dh_2(\xi) + i\,dh_3(\theta)$. -/
theorem theorem_5_2_one_step_recursion
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h' ∈ hs, h'ᵀ = -h')
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ) (φ ξ θ : Γ → ℝ)
    (hU : (1 + thermoEvolution hs).det ≠ 0)
    (hdh_det : (1 + NormedSpace.exp
      (-hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt φ ξ θ)).det ≠ 0) :
    let dh := hubbardStepDh ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt φ ξ θ
    fockPartition (hs ++ [dh]) = fockPartition hs *
      blockPfaffian (majoranaCorrMat hs) (matTanh ((2⁻¹ : ℂ) • dh)) *
      blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh))
        ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • dh)) :=
  theorem_5_1_pfaffian_recursion hskew
    (hubbardStepDh_transpose ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt φ ξ θ) hU hdh_det

/-- Exact four-substep Pfaffian recursion for appending a single Trotter slice `hubbardStepList`
$[i\,dt\,h_0, i\,dh_1(\phi), i\,dh_2(\xi), i\,dh_3(\theta)]$ to a prefix `hs`. -/
theorem theorem_5_2_four_substep_recursion
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h' ∈ hs, h'ᵀ = -h')
    (ε : Matrix Γ Γ ℝ) (μ r s : ℝ) (sqrtU ν₁ ν₂ ν₃ : ℂ) (ε₁ ε₂ ε₃ dt : ℝ)
    (st : HubbardStepNoise Γ)
    (h0_det : (1 + NormedSpace.exp (-(Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)))).det ≠ 0)
    (h1_det : (1 + NormedSpace.exp (-(Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1))).det ≠ 0)
    (h2_det : (1 + NormedSpace.exp (-(Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1))).det ≠ 0)
    (h3_det : (1 + NormedSpace.exp (-(Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2))).det ≠ 0)
    (hU0 : (1 + thermoEvolution hs).det ≠ 0)
    (hU1 : (1 + thermoEvolution (hs ++ [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)])).det ≠ 0)
    (hU2 : (1 + thermoEvolution (hs ++ [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s),
      Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1])).det ≠ 0)
    (hU3 : (1 + thermoEvolution (hs ++ [Complex.I • ((dt : ℂ) • h0Matrix ε μ r s),
      Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1,
      Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1])).det ≠ 0) :
    let h₀ := Complex.I • ((dt : ℂ) • h0Matrix ε μ r s)
    let h₁ := Complex.I • dh1Mat sqrtU ν₁ ε₁ dt st.1
    let h₂ := Complex.I • dh2Mat sqrtU ν₂ ε₂ dt st.2.1
    let h₃ := Complex.I • dh3Mat sqrtU ν₃ ε₃ dt st.2.2
    let stepFactor (p : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ))
        (h : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) : ℂ :=
      blockPfaffian (majoranaCorrMat p) (matTanh ((2⁻¹ : ℂ) • h)) *
      blockPfaffian ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h))
        ((Real.sqrt 2 : ℂ) • matSinh ((4⁻¹ : ℂ) • h))
    fockPartition (hs ++ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st) =
      fockPartition hs * stepFactor hs h₀ * stepFactor (hs ++ [h₀]) h₁ *
        stepFactor (hs ++ [h₀, h₁]) h₂ * stepFactor (hs ++ [h₀, h₁, h₂]) h₃ := by
  intro h₀ h₁ h₂ h₃ stepFactor
  have hh₀ : h₀ᵀ = -h₀ := by simp [h₀, h0Matrix_transpose]
  have hh₁ : h₁ᵀ = -h₁ := by simp [h₁, dh1Mat_transpose]
  have hh₂ : h₂ᵀ = -h₂ := by simp [h₂, dh2Mat_transpose]
  have hh₃ : h₃ᵀ = -h₃ := by simp [h₃, dh3Mat_transpose]
  have hs1 : ∀ h' ∈ hs ++ [h₀], h'ᵀ = -h' := fun h' hh' ↦
    (List.mem_append.mp hh').elim (hskew h') (fun h ↦ by rw [List.mem_singleton.mp h]; exact hh₀)
  have hs2 : ∀ h' ∈ hs ++ [h₀, h₁], h'ᵀ = -h' := fun h' hh' ↦ by
    rcases List.mem_append.mp hh' with h | h; · exact hskew h' h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
  have hs3 : ∀ h' ∈ hs ++ [h₀, h₁, h₂], h'ᵀ = -h' := fun h' hh' ↦ by
    rcases List.mem_append.mp hh' with h | h; · exact hskew h' h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> assumption
  rw [show hs ++ hubbardStepList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ dt st =
      (hs ++ [h₀, h₁, h₂]) ++ [h₃] by simp [hubbardStepList, h₀, h₁, h₂, h₃],
    theorem_5_1_pfaffian_recursion hs3 hh₃ hU3 h3_det,
    show hs ++ [h₀, h₁, h₂] = (hs ++ [h₀, h₁]) ++ [h₂] by simp,
    theorem_5_1_pfaffian_recursion hs2 hh₂ hU2 h2_det,
    show hs ++ [h₀, h₁] = (hs ++ [h₀]) ++ [h₁] by simp,
    theorem_5_1_pfaffian_recursion hs1 hh₁ hU1 h1_det,
    theorem_5_1_pfaffian_recursion hskew hh₀ hU0 h0_det]
  simp only [stepFactor]; ring
end Theorem52
end Papers.arxiv_2511_13581
