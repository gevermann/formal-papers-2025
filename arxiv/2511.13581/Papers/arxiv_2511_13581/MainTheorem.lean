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

public import Papers.arxiv_2511_13581.GeneralHSDrift
public import Papers.arxiv_2511_13581.GirsanovBridge
public import Papers.arxiv_2511_13581.OneStepCounterexamples
public import Papers.arxiv_2511_13581.ForwardEulerCounterexamples

/-!
# Main Theorem, Grand Canonical Observables, PfQMC Real Limits, and $3 \times 2$ Lattice Witness

Formalizes the culminating Section 2.3 & Section 5.4 grand-canonical packaging and Section 4.2
$3 \times 2$ open-boundary lattice witness of Detlef Lehmann, *"Thermodynamics of the
Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation"*,
`arXiv:2511.13581v1`, under standard Lean axioms:

1. **Section 5.4 & 2.3 Grand Canonical Observables and Energy** (eqs. `2.24`, `2.34`–`2.36`,
   `n2.37`): `mainCorrBeta`, observable blocks (`grandCanonical_{numberMat,hopping,pairing}_eq_*`),
   pathwise Wick energy (`fock_energy_wick_identity`), and PfQMC energy limits
   (`pfqmc_energy_discrete`, `pfqmc_energy_tendsto`).
2. **Section 2.3 Main Theorem Packaging**: `main_theorem_pfqmc_limits`,
   `main_theorem_pfqmc_real_limits`, single-shift `main_theorem_girsanov_sde_and_boltzmann`,
   unconditional box-cutoff `main_theorem_girsanov_sde_and_boltzmann_box`,
   `main_theorem_hs_invariance`, and `main_theorem_general_hs_drift`.
3. **Section 4.2 Concrete $3 \times 2$ Bipartite Lattice Witness**: `Lattice3x2`, `bipartite3x2`,
   `hopping3x2`, `lattice3x2_joint_instantiation`, and
   `lattice3x2_boltzmann_and_counterexample_instantiation` for $u = \pm 4$.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal Matrix.Norms.Operator

section UpstreamRef
private lemma grandCanonicalExpect_eq_raw {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (β : ℝ) (H A : FockMat Γ) : grandCanonicalExpect β H A = Matrix.trace
    (A * NormedSpace.exp (-(β : ℂ) • H)) / Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)) := rfl
private lemma hubbardH0_eq_raw {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s : ℝ) : hubbardH0 (Γ := Γ) ε μ r s = (Complex.I / 2) • (
      (∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) •
        (majoranaA (.up, i) * majoranaB (.up, j) + majoranaA (.down, i) * majoranaB (.down, j))) +
      ((s - r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.up, j) * majoranaB (.down, j)) +
      ((s + r : ℝ) : ℂ) • (∑ j : Γ, majoranaA (.down, j) * majoranaB (.up, j))) := rfl
end UpstreamRef

/-! ### Section 1: Grand Canonical Observables and Energy Identities -/
section GrandCanonicalObservablesAndEnergy

private lemma fock_lin_expect {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (β : ℝ) (H : FockMat Γ) :
    ∀ (a b : ℂ) (A B : FockMat Γ), grandCanonicalExpect β H (a • A + b • B) =
      a * grandCanonicalExpect β H A + b * grandCanonicalExpect β H B := fun a b A B ↦ by
  simp only [grandCanonicalExpect_eq_raw, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, add_div, mul_div_assoc]

/-- Grand canonical rescaled Majorana correlation matrix $\widetilde{C}_\beta = i C_\beta$. -/
def mainCorrBeta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ :=
  Complex.I • majoranaCorrBeta ε μ r s u β
@[simp] theorem mainCorrBeta_apply {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (x y : MajoranaIdx Γ) :
    mainCorrBeta ε μ r s u β x y = Complex.I * majoranaCorrBeta ε μ r s u β x y :=
  by unfold mainCorrBeta; rfl
theorem mainCorrBeta_def {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) :
    mainCorrBeta ε μ r s u β = Complex.I • majoranaCorrBeta ε μ r s u β :=
  by unfold mainCorrBeta; rfl

/-- Skew-symmetry $\widetilde{C}_\beta^T = -\widetilde{C}_\beta$. -/
theorem mainCorrBeta_transpose {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) :
    (mainCorrBeta (Γ := Γ) ε μ r s u β)ᵀ = -mainCorrBeta ε μ r s u β := by
  rw [mainCorrBeta_def, Matrix.transpose_smul, majoranaCorrBeta_transpose, smul_neg]

private lemma mainCorrBeta_ab_eq {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (σ τ : Spin) (i j : Γ) :
    subBlock (mainCorrBeta ε μ r s u β) 0 σ 1 τ i j =
      Complex.I * grandCanonicalExpect β (hubbardH ε μ r s u)
        (majoranaA (σ, i) * majoranaB (τ, j)) := by
  change Complex.I * ((Matrix.of (fun x y ↦ grandCanonicalExpect β (hubbardH ε μ r s u)
    (majoranaOp x * majoranaOp y)) - 1) (0, σ, i) (1, τ, j)) = _
  simp [majoranaOp_zero, majoranaOp_one]

/-- Exact grand canonical site-density formula from the Majorana correlation matrix. -/
theorem grandCanonical_numberMat_eq_mainCorrBeta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (σ : Spin) (j : Γ) :
    grandCanonicalExpect β (hubbardH ε μ r s u) (numberMat (σ, j)) - (1 / 2 : ℂ) =
      (1 / 2 : ℂ) * subBlock (mainCorrBeta ε μ r s u β) 0 σ 1 σ j j := by
  have hone : grandCanonicalExpect β (hubbardH (Γ := Γ) ε μ r s u) 1 = 1 := by
    rw [grandCanonicalExpect_eq_raw, Matrix.one_mul,
      div_self (trace_exp_neg_beta_hubbardH_ne_zero ε μ r s u β)]
  rw [numberMat_eq_majorana, fock_lin_expect (a := Complex.I / 2) (b := (2⁻¹ : ℂ)),
    hone, mainCorrBeta_ab_eq]; ring

/-- Exact grand canonical spin-flip / exchange expectation in terms of `mainCorrBeta`. -/
theorem grandCanonical_hopping_eq_mainCorrBeta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) :
    grandCanonicalExpect β (hubbardH ε μ r s u)
        (createMat (.up, i) * annihilMat (.down, j) +
          createMat (.down, j) * annihilMat (.up, i)) =
      (1 / 2 : ℂ) * (subBlock (mainCorrBeta ε μ r s u β) 0 .up 1 .down i j +
        subBlock (mainCorrBeta ε μ r s u β) 0 .down 1 .up j i) := by
  have h1 := congrArg (grandCanonicalExpect β (hubbardH ε μ r s u))
    (majorana_symm_ab (.up, i) (.down, j))
  have hne : ((Spin.up, i) : SpinSite Γ) ≠ (Spin.down, j) := by simp
  simp only [hne, ↓reduceIte, sub_zero, smul_add] at h1
  rw [← h1, fock_lin_expect, mainCorrBeta_ab_eq, mainCorrBeta_ab_eq]; ring

/-- Exact grand canonical pairing expectation in terms of `mainCorrBeta`. -/
theorem grandCanonical_pairing_eq_mainCorrBeta {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (ε : Matrix Γ Γ ℝ) (μ r s u β : ℝ) (i j : Γ) :
    grandCanonicalExpect β (hubbardH ε μ r s u)
        (createMat (.up, i) * createMat (.down, j) +
          annihilMat (.down, j) * annihilMat (.up, i)) =
      -(1 / 2 : ℂ) * (subBlock (mainCorrBeta ε μ r s u β) 0 .up 1 .down i j -
        subBlock (mainCorrBeta ε μ r s u β) 0 .down 1 .up j i) := by
  have h1 := congrArg (grandCanonicalExpect β (hubbardH ε μ r s u))
    (majorana_antisymm_ab (.down, j) (.up, i))
  rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul,
    add_comm (annihilMat (.down, j) * annihilMat (.up, i))] at h1
  rw [← h1, fock_lin_expect, mainCorrBeta_ab_eq, mainCorrBeta_ab_eq]; ring

/-- Exact Fock-space pathwise energy Wick identity: for any skew-symmetric operator list `hs`
with nonzero Fock partition function and invertible `1 + thermoEvolution hs`, the normalized trace
$\mathrm{Tr}_{\mathcal{F}}(H W_k) / Z_k$ equals $W(i G_k)$. -/
theorem fock_energy_wick_identity {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u : ℝ)
    {hs : List (Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ)} (hskew : ∀ h ∈ hs, hᵀ = -h)
    (hZ : fockPartition hs ≠ 0) (hdet : (1 + thermoEvolution hs).det ≠ 0) :
    Matrix.trace (hubbardH ε μ r s u * fockEvolution hs) / fockPartition hs =
      energyW ε μ r s u (Complex.I • majoranaCorrMat hs) := by
  let G := majoranaCorrMat hs; let Gt := Complex.I • G
  have h2pt (f₁ f₂ : Fin 2) (σ₁ σ₂ : Spin) (i j : Γ) (hne : (f₁, σ₁, i) ≠ (f₂, σ₂, j)) :
      majoranaTwoPt hs (f₁, σ₁, i) (f₂, σ₂, j) = G (f₁, σ₁, i) (f₂, σ₂, j) :=
    (majoranaCorrMat_offDiag hs hne).symm
  have htp_ab (σ₁ σ₂ : Spin) (i j : Γ) : Matrix.trace (majoranaA (σ₁, i) * majoranaB (σ₂, j) *
      fockEvolution hs) / fockPartition hs = -Complex.I * subBlock Gt 0 σ₁ 1 σ₂ i j := by
    change majoranaTwoPt hs (0, σ₁, i) (1, σ₂, j) = _
    rw [h2pt 0 1 σ₁ σ₂ i j (by simp), subBlock_apply]
    simp only [Gt, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have hmulI (a b : ℂ) : (Complex.I / 2) * (a * (-Complex.I * b)) = (1 / 2 : ℂ) * (a * b) := by
    linear_combination -(a * b / 2) * Complex.I_sq
  have hH0 : Matrix.trace (hubbardH0 ε μ r s * fockEvolution hs) / fockPartition hs =
      (1 / 2 : ℂ) * Matrix.trace ((ε.map (algebraMap ℝ ℂ) - (μ : ℂ) • 1) *
          (subBlock Gt 0 .up 1 .up + subBlock Gt 0 .down 1 .down) +
        ((s + r : ℝ) : ℂ) • subBlock Gt 0 .down 1 .up +
        ((s - r : ℝ) : ℂ) • subBlock Gt 0 .up 1 .down) := by
    have htr_symm (σ : Spin) : Matrix.trace ((ε.map (algebraMap ℝ ℂ) - (μ : ℂ) • 1) *
          subBlock Gt 0 σ 1 σ) = ∑ i : Γ, ∑ j : Γ,
        ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) * subBlock Gt 0 σ 1 σ i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Complex.coe_algebraMap, smul_eq_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hεij : ε j i = ε i j := congr_fun (congr_fun hε i) j
      by_cases hij : j = i <;> [subst hij; have hij' : i ≠ j := Ne.symm hij] <;> simp [*]
    rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.mul_add, Matrix.trace_add, htr_symm .up, htr_symm .down,
      hubbardH0_eq_raw]
    conv_rhs => simp only [Matrix.trace, Matrix.diag_apply]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sum, Finset.sum_mul, smul_eq_mul, Finset.sum_div, add_div,
      mul_div_assoc, htp_ab, mul_add, Finset.sum_add_distrib]
    have hsum_spin (σ : Spin) : (Complex.I / 2) * ∑ i : Γ, ∑ j : Γ, ((ε i j - μ * (if i = j then 1
        else 0) : ℝ) : ℂ) * (-Complex.I * subBlock Gt 0 σ 1 σ i j) = (1 / 2 : ℂ) * ∑ i : Γ, ∑ j
        : Γ, ((ε i j - μ * (if i = j then 1 else 0) : ℝ) : ℂ) * subBlock Gt 0 σ 1 σ i j := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        hmulI _ _
    have hso (c : ℂ) (σ₁ σ₂ : Spin) : (Complex.I / 2) * (c * ∑ j : Γ, -Complex.I *
        subBlock Gt 0 σ₁ 1 σ₂ j j) = (1 / 2 : ℂ) * (c * ∑ j : Γ, subBlock Gt 0 σ₁ 1 σ₂ j j) := by
      rw [← Finset.mul_sum]; exact hmulI _ _
    rw [hsum_spin .up, hsum_spin .down, hso _ .up .down, hso _ .down .up]; ring
  have hInt : Matrix.trace (hubbardInt u * fockEvolution hs) / fockPartition hs =
      ((u : ℂ) / 4) * ∑ j : Γ, (subBlock Gt 0 .up 1 .up j j * subBlock Gt 0 .down 1 .down j j -
        subBlock Gt 0 .up 1 .down j j * subBlock Gt 0 .down 1 .up j j -
        subBlock Gt 0 .up 0 .down j j * subBlock Gt 1 .up 1 .down j j) := by
    rw [hubbardInt_eq_majorana, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.trace_sum, mul_div_assoc, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw := majoranaFourPt_wick hskew hZ hdet (0, .up, j) (0, .down, j) (1, .up, j) (1, .down, j)
    simp only [majoranaOp_zero, majoranaOp_one] at hw
    rw [hw, h2pt 0 0 .up .down j j (by simp), h2pt 1 1 .up .down j j (by simp),
      h2pt 0 1 .up .up j j (by simp), h2pt 0 1 .down .down j j (by simp),
      h2pt 0 1 .up .down j j (by simp), h2pt 0 1 .down .up j j (by simp)]
    simp only [Gt, subBlock_apply, Matrix.smul_apply, smul_eq_mul]; ring_nf; simp [Complex.I_sq]
    ring
  rw [show hubbardH ε μ r s u = hubbardH0 ε μ r s + hubbardInt u from rfl,
    Matrix.add_mul, Matrix.trace_add, add_div, hH0, hInt, energyW_def]

/-- Discrete Trotter step-$k$ PfQMC energy ratio:
$(\int W(i G_k) Z_k\,dP_k) / (\int Z_k\,dP_k) = \mathrm{Tr}_{\mathcal{F}}(H W^{(k)}) /
\mathrm{Tr}_{\mathcal{F}}(W^{(k)})$. -/
theorem pfqmc_energy_discrete {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (k : ℕ) (hβ : 0 ≤ β)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ))
    (hZk : Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) ≠ 0) :
    (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k) ≠ 0) ∧
    (∫ ω, energyW ε μ r s u (Complex.I •
          hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
        hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k)) /
      (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
        ∂(hubbardQMCMeasure Γ k)) =
      Matrix.trace (hubbardH ε μ r s u *
        hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) /
        Matrix.trace (hubbardTrotterOp ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β k) := by
  have hae : (fun ω ↦ energyW ε μ r s u (Complex.I •
          hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
        hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) =ᵐ[hubbardQMCMeasure Γ k]
      fun ω ↦ Matrix.trace (hubbardH ε μ r s u *
        hubbardFockEvolution ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) := by
    filter_upwards [ae_det_one_add_hubbardThermoEvolution_ne_zero ε μ r s sqrtU ν₁ ν₂ ν₃
      ε₁ ε₂ ε₃ (β / k) k] with ω hdet
    have hskew := hubbardMatrixList_skew ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
    have hZ : hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω ≠ 0 :=
      (fockPartition_ne_zero_iff_det_ne_zero hskew).mpr hdet
    have hcorr : hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω =
        majoranaCorrMat (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) :=
      (theorem_5_1_corrMat hskew hZ hdet).1.symm
    change _ = Matrix.trace (hubbardH ε μ r s u *
      fockEvolution (hubbardMatrixList ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω))
    rw [hcorr, ← fock_energy_wick_identity hε μ r s u hskew hZ hdet]
    exact div_mul_cancel₀ _ hZ
  have hpart := theorem_5_2_partition_discrete ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β sqrtU ν₁ ν₂ ν₃ k
    hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃
  refine ⟨by rw [hpart]; exact hZk, ?_⟩
  rw [integral_congr_ae hae, trace_integral_hubbardFockEvolution ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
      sqrtU ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃, hpart]

/-- Exact Lie–Trotter PfQMC convergence of the grand canonical energy expectation:
$(\int W(i G_k) Z_k\,dP_k) / (\int Z_k\,dP_k) \to \langle H \rangle_\beta$ as $k \to \infty$. -/
theorem pfqmc_energy_tendsto {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    Tendsto (fun k : ℕ ↦
        (∫ ω, energyW ε μ r s u (Complex.I •
            hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (grandCanonicalExpect β (hubbardH ε μ r s u) (hubbardH ε μ r s u))) := by
  obtain ⟨hev, hlim⟩ := tendsto_trace_hubbardTrotterOp_div ε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    hw h1 h2 h3 (hubbardH ε μ r s u)
  exact hlim.congr' (hev.mono fun k hk ↦ (pfqmc_energy_discrete hε μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β
    sqrtU ν₁ ν₂ ν₃ k hβ h1 h2 h3 hsqrtU hν₁ hν₂ hν₃ hk).2.symm)

end GrandCanonicalObservablesAndEnergy

/-! ### Section 2: Main Theorem Packaging (Section 2.3 & Section 5.3–5.4 Bridge) -/

section MainTheoremPackaging

/-- Pfaffian QMC Lie–Trotter convergence limits: for any finite ordered lattice `Γ`, real symmetric
hopping `ε`, couplings `μ, r, s, u`, inverse temperature `β ≥ 0`, and Hubbard–Stratonovich
parameters `(w₁, w₂, w₃, ε₁, ε₂, ε₃)` with `w₁ + w₂ + w₃ = 1` and `ε_m^2 = 1`:
1. `hubbardCorrWeight` converges entrywise as `k → ∞` (`dt = β / k`) to `majoranaCorrBeta`;
2. the normalized partition integral times $\exp(-\beta\frac{u}{4}(w\varepsilon)|\Gamma|)$
   converges to $\mathrm{Tr}_{\mathcal{F}}(e^{-\beta H})$, with $\mathrm{Tr}_{\mathcal{F}}(1) =
   4^{|\Gamma|}$;
3. the energy ratio $\langle W(i G_k) \rangle$ converges to $\langle H \rangle_\beta$;
4. site density, spin-flip, and pairing observables equal the exact blocks of `mainCorrBeta`. -/
theorem main_theorem_pfqmc_limits {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (sqrtU ν₁ ν₂ ν₃ : ℂ) (hβ : 0 ≤ β) (hw : w₁ + w₂ + w₃ = 1)
    (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) (hsqrtU : sqrtU ^ 2 = (u : ℂ))
    (hν₁ : ν₁ ^ 2 = ((w₁ * ε₁ : ℝ) : ℂ)) (hν₂ : ν₂ ^ 2 = ((w₂ * ε₂ : ℝ) : ℂ))
    (hν₃ : ν₃ ^ 2 = ((w₃ * ε₃ : ℝ) : ℂ)) :
    (∀ x y : MajoranaIdx Γ, Tendsto (fun k : ℕ ↦
        (∫ ω, hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω x y *
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (majoranaCorrBeta ε μ r s u β x y))) ∧
    (Matrix.trace (1 : FockMat Γ) = (4 : ℂ) ^ Fintype.card Γ ∧
      Tendsto (fun k : ℕ ↦
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) *
        Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
          (Fintype.card Γ : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u))))) ∧
    Tendsto (fun k : ℕ ↦
        (∫ ω, energyW ε μ r s u (Complex.I •
            hubbardCorrWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω) *
          hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, hubbardPartitionWeight ε μ r s sqrtU ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (β / k) ω
          ∂(hubbardQMCMeasure Γ k)))
      atTop (𝓝 (grandCanonicalExpect β (hubbardH ε μ r s u) (hubbardH ε μ r s u))) ∧
    (∀ σ j, grandCanonicalExpect β (hubbardH ε μ r s u) (numberMat (σ, j)) - (1 / 2 : ℂ) =
      (1 / 2 : ℂ) * subBlock (mainCorrBeta ε μ r s u β) 0 σ 1 σ j j) ∧
    (∀ i j, grandCanonicalExpect β (hubbardH ε μ r s u)
        (createMat (.up, i) * annihilMat (.down, j) +
          createMat (.down, j) * annihilMat (.up, i)) =
      (1 / 2 : ℂ) * (subBlock (mainCorrBeta ε μ r s u β) 0 .up 1 .down i j +
        subBlock (mainCorrBeta ε μ r s u β) 0 .down 1 .up j i)) ∧
    (∀ i j, grandCanonicalExpect β (hubbardH ε μ r s u)
        (createMat (.up, i) * createMat (.down, j) +
          annihilMat (.down, j) * annihilMat (.up, i)) =
      -(1 / 2 : ℂ) * (subBlock (mainCorrBeta ε μ r s u β) 0 .up 1 .down i j -
        subBlock (mainCorrBeta ε μ r s u β) 0 .down 1 .up j i)) :=
  ⟨theorem_5_2_corr_tendsto _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hβ hw h1 h2 h3 hsqrtU hν₁ hν₂ hν₃,
    ⟨fock_trace_one, theorem_5_2_partition_tendsto _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hβ hw h1 h2 h3 hsqrtU hν₁ hν₂ hν₃⟩,
    pfqmc_energy_tendsto hε _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hβ hw h1 h2 h3 hsqrtU hν₁ hν₂ hν₃,
    grandCanonical_numberMat_eq_mainCorrBeta ε μ r s u β,
    grandCanonical_hopping_eq_mainCorrBeta ε μ r s u β,
    grandCanonical_pairing_eq_mainCorrBeta ε μ r s u β⟩

/-- Real-weighted PfQMC limits at half-filling on a bipartite lattice (`Theorems 4.3–4.4`):
combines exact real/nonnegative PfQMC partition weights in the $w_1 = 1$ and $w_2 = 1$ channels
with $k \to \infty$ convergence to `spinCorrBeta` and `pairCorrBeta`, including antiferromagnetic
signs for $u > 0$ and nonnegative pairing correlations for $u < 0$. -/
theorem main_theorem_pfqmc_real_limits {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (u εu β : ℝ) (sqrtU ν : ℂ) (hβ : 0 ≤ β) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hsqrtU : sqrtU ^ 2 = (u : ℂ)) (hν : ν ^ 2 = (εu : ℂ)) :
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω).re)
        (fun ω ↦ spinCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω) i j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω).re)
        (fun ω ↦ spinCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω) j j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 u β j j))) ∧
    (∀ {i j : Γ}, i ≠ j → Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω).re)
        (fun ω ↦ pairCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω) i j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β i j))) ∧
    (∀ j : Γ, Tendsto (fun k : ℕ ↦ complexMCExpect (hubbardQMCMeasure Γ k)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω).re)
        (fun ω ↦ pairCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtU ν 0 0 εu εu 0 (β / (k : ℝ)) ω) j j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 u β j j))) ∧
    (0 < u → ∀ {i j : Γ}, i ≠ j → (spinCorrBeta ε 0 0 0 u β i j).im = 0 ∧
      ((P.isA i ↔ P.isA j) → 0 ≤ (spinCorrBeta ε 0 0 0 u β i j).re) ∧
      (¬ (P.isA i ↔ P.isA j) → (spinCorrBeta ε 0 0 0 u β i j).re ≤ 0)) ∧
    (u < 0 → ∀ i j : Γ, (pairCorrBeta ε 0 0 0 u β i j).im = 0 ∧
      0 ≤ (pairCorrBeta ε 0 0 0 u β i j).re) := by
  obtain ⟨_, _, _, _, hsNe, hsDiag⟩ :=
    theorem_4_3_a_pfqmc_expect_tendsto P hε hε_off u εu β sqrtU ν hβ hεu hu hsqrtU hν
  obtain ⟨_, _, _, _, hpNe, hpDiag⟩ :=
    theorem_4_4_a_pfqmc_expect_tendsto P hε hε_off u εu β sqrtU ν hβ hεu hu hsqrtU hν
  refine ⟨hsNe, hsDiag, hpNe, hpDiag, fun hu_pos {i j} hij ↦
      theorem_4_3_b_antiferro_beta P hε hε_off hu_pos hβ hij,
    fun hu_neg ↦ theorem_4_4_a_attractive_beta P hε hε_off hu_neg hβ⟩

/-- Single-shift Girsanov SDE and Boltzmann-weight bridge (guarded by integrability and nonzero
denominator): `mainSDETraj` preserves skew-symmetry, coincides with `realPack` of
`mainRealBlocksPrefix`, matches `untransformedSDETraj` evaluated at `hubbardGirsanovInv b_untr dt`,
and maps `prop51ItoWeight` to `mainBoltzmannWeight`. -/
theorem main_theorem_girsanov_sde_and_boltzmann {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {k : ℕ}
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u w₁ w₂ εu dt : ℝ)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hεu : εu ^ 2 = 1) (hu : u = εu * |u|)
    (hdt : 0 ≤ dt) (ε₃ : ℂ) (F : HubbardPathNoise Γ k → ℂ)
    (hIntNum : Integrable (fun ωt : HubbardPathNoise Γ k ↦
      F (hubbardGirsanovInv (prop51RealDrift u w₁ w₂ εu
        (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)) dt ωt) *
        mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
          (εu : ℂ) (εu : ℂ) ε₃ ωt) (hubbardQMCMeasure Γ k))
    (hIntDen : Integrable (mainBoltzmannWeight (Γ := Γ) (k := k) ε μ r s u dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃)
      (hubbardQMCMeasure Γ k))
    (hDenNe : ∫ ωt : HubbardPathNoise Γ k, mainBoltzmannWeight ε μ r s u dt
      (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ ωt
      ∂(hubbardQMCMeasure Γ k) ≠ 0) :
    let Gtraj := mainSDETraj ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃
    let Guntr := untransformedSDETraj ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    let W_ito := prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    let boltz := mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃
    (∀ (ω : HubbardPathNoise Γ k) (m : ℕ), (Gtraj ω m)ᵀ = -Gtraj ω m) ∧
    (∀ (ω : HubbardPathNoise Γ k) (m : ℕ) (hm : m ≤ k),
      Gtraj ω m = realPack (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).rho
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).fa
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).fb) ∧
    (∀ (ωt : HubbardPathNoise Γ k) (m : ℕ), m ≤ k →
      Guntr (hubbardGirsanovInv b_untr dt ωt) m = Gtraj ωt m) ∧
    (∀ ω : HubbardPathNoise Γ k,
      boltz ω = Complex.exp (∑ ℓ : Fin k, -(dt : ℂ) *
        (realEnergyW ε μ r s u
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).rho
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).fa
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).fb : ℂ))) ∧
    Integrable (fun ω ↦ F ω * W_ito ω) (hubbardQMCMeasure Γ k) ∧
    Integrable W_ito (hubbardQMCMeasure Γ k) ∧
    (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k) ≠ 0) ∧
    (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt, boltz ωt ∂(hubbardQMCMeasure Γ k)) ∧
    ((∫ ω, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω, W_ito ω ∂(hubbardQMCMeasure Γ k)) =
      (∫ ωt, F (hubbardGirsanovInv b_untr dt ωt) * boltz ωt ∂(hubbardQMCMeasure Γ k)) /
        (∫ ωt, boltz ωt ∂(hubbardQMCMeasure Γ k))) := by
  intro Gtraj Guntr b_untr W_ito boltz
  have hG_pref (ω : HubbardPathNoise Γ k) (m : ℕ) (hm : m ≤ k) :
      Gtraj ω m = realPack (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).rho
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).fa
        (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt m (pathPrefix ω m hm)).fb :=
    mainSDETraj_eq_realPack ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hεu hu ε₃ ω m hm
  have hboltz (ω : HubbardPathNoise Γ k) :
      boltz ω = Complex.exp (∑ ℓ : Fin k, -(dt : ℂ) *
        (realEnergyW ε μ r s u
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).rho
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).fa
          (mainRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 (pathPrefix ω ℓ.1 ℓ.2.le)).fb :
            ℂ)) := by
    dsimp only [boltz]; rw [mainBoltzmannWeight_apply]; congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      have hG := hG_pref ω ℓ.1 ℓ.2.le; dsimp only [Gtraj] at hG
      rw [hG, energyW_realPack]; ring
  have hp51 := proposition_5_1_real_boltzmann hε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃
    F hIntNum hIntDen hDenNe
  exact ⟨fun ω m ↦ mainSDETraj_transpose ε μ r s u dt _ _ _ 0 (εu : ℂ) (εu : ℂ) ε₃ ω m,
    hG_pref,
    fun ωt m hm ↦ untransformedSDETraj_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃
      ωt m hm,
    hboltz, hp51.1, hp51.2.1, hp51.2.2.1, hp51.2.2.2.2.1, hp51.2.2.2.2.2⟩

/-- Unconditional box-cutoff Girsanov SDE and Boltzmann-weight bridge for arbitrary `k : ℕ`,
`R > 0`, and `F` continuous on the Girsanov image of `hubbardPathBox Γ k R`. -/
theorem main_theorem_girsanov_sde_and_boltzmann_box {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (k : ℕ) {R : ℝ} (hR : 0 < R) {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε)
    (μ r s u w₁ w₂ εu dt : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hεu : εu ^ 2 = 1) (hu : u = εu * |u|) (hdt : 0 ≤ dt) (ε₃ : ℂ)
    (F : HubbardPathNoise Γ k → ℂ)
    (hF : ContinuousOn F (hubbardGirsanovInv (prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)) dt ''
      hubbardPathBox Γ k R)) :
    let Gtraj := mainSDETraj ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃
    let Guntr := untransformedSDETraj ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃
    let b_untr := prop51RealDrift u w₁ w₂ εu
      (fun ℓ pref ↦ untransformedRealBlocksPrefix ε μ r s u w₁ w₂ εu dt ℓ.1 pref)
    let box := hubbardPathBox Γ k R
    let boxSrc := hubbardGirsanovInv b_untr dt '' box
    let W_ito := prop51ItoWeight ε μ r s u w₁ w₂ 0 dt (hsSqrtU u εu) (hsNu w₁ εu)
      (hsNu w₂ εu) 0 (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    let boltz := mainBoltzmannWeight ε μ r s u dt (hsSqrtU u εu) (hsNu w₁ εu) (hsNu w₂ εu) 0
      (εu : ℂ) (εu : ℂ) ε₃ (k := k)
    (∀ (ω : HubbardPathNoise Γ k) (m : ℕ), (Gtraj ω m)ᵀ = -Gtraj ω m) ∧
    (∀ (ωt : HubbardPathNoise Γ k) (m : ℕ), m ≤ k →
      Guntr (hubbardGirsanovInv b_untr dt ωt) m = Gtraj ωt m) ∧
    IntegrableOn (fun ω ↦ F ω * W_ito ω) boxSrc (hubbardQMCMeasure Γ k) ∧
    IntegrableOn W_ito boxSrc (hubbardQMCMeasure Γ k) ∧
    (0 < ∫ ωt in box, (boltz ωt).re ∂(hubbardQMCMeasure Γ k)) ∧
    (∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k) =
      ∫ ωt in box, boltz ωt ∂(hubbardQMCMeasure Γ k)) ∧
    ((∫ ω in boxSrc, F ω * W_ito ω ∂(hubbardQMCMeasure Γ k)) /
        (∫ ω in boxSrc, W_ito ω ∂(hubbardQMCMeasure Γ k)) =
      (∫ ωt in box, F (hubbardGirsanovInv b_untr dt ωt) * boltz ωt
          ∂(hubbardQMCMeasure Γ k)) /
        (∫ ωt in box, boltz ωt ∂(hubbardQMCMeasure Γ k))) := by
  have hp51 := proposition_5_1_real_boltzmann_box hε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃
    k hR F hF
  exact ⟨fun ω m ↦ mainSDETraj_transpose ε μ r s u dt _ _ _ 0 (εu : ℂ) (εu : ℂ) ε₃ ω m,
    fun ωt m hm ↦ untransformedSDETraj_girsanovInv ε μ r s u w₁ w₂ εu dt hw₁ hw₂ hw hεu hu hdt ε₃
      ωt m hm,
    hp51.2.1, hp51.2.2.1, hp51.2.2.2.2.2.1,
    hp51.2.2.2.2.2.2.2.2.2.1, hp51.2.2.2.2.2.2.2.2.2.2⟩

/-- $(w_i, \varepsilon_i)$-invariance of drift and energy potential: for arbitrary complex
Hubbard–Stratonovich weights and signs `w₁ + w₂ + w₃ = 1`, `ε_m^2 = 1`, `ν_m^2 = w_m ε_m`, both
the Girsanov drift `girsanovNewDrift` and the Boltzmann energy functional
`energyW = -potentialV (-i ·)` are strictly independent of `(w₁, w₂, w₃, ε₁, ε₂, ε₃)`. -/
theorem main_theorem_hs_invariance {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ r s u : ℝ) {w₁ w₂ w₃ ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ : ℂ}
    (hε₁ : ε₁ ^ 2 = 1) (hε₂ : ε₂ ^ 2 = 1) (hε₃ : ε₃ ^ 2 = 1)
    (hν₁ : ν₁ ^ 2 = w₁ * ε₁) (hν₂ : ν₂ ^ 2 = w₂ * ε₂) (hν₃ : ν₃ ^ 2 = w₃ * ε₃)
    (hw : w₁ + w₂ + w₃ = 1) {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    girsanovNewDrift u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ G = ((u : ℂ) / 2) • DG G ∧
      energyW ε μ r s u G = -potentialV ε μ r s u ν₁ ν₂ ν₃ ε₁ ε₂ ε₃ (-Complex.I • G) :=
  ⟨girsanovNewDrift_eq_DG u hε₁ hε₂ hε₃ hν₁ hν₂ hν₃ hw hG,
    energyW_eq_neg_potentialV hε μ r s u hε₁ hε₂ hε₃ hν₁ hν₂ hν₃ hw hG⟩

/-- Unconditional proof of Lehmann's Section 5.3 general HS drift conjecture for any exponential
factorization satisfying `o(dt)` agreement as `dt → 0⁺` with exponential-moment integrability. -/
theorem main_theorem_general_hs_drift {Γ Ω : Type*} [Fintype Γ] [LinearOrder Γ]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {B₀ : Ω → Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ}
    (hB_meas : AEStronglyMeasurable B₀ P)
    (hB_exp : ∃ c : ℝ, 0 < c ∧ Integrable (fun ω ↦ Real.exp (c * ‖B₀ ω‖)) P)
    (hskew : ∀ ω, (B₀ ω)ᵀ = -B₀ ω)
    {u : ℝ} (hu : u ≠ 0) {sqrtU c₀ : ℂ} (hsu : sqrtU ^ 2 = (u : ℂ))
    (hlim : let dQ₀ : Ω → FockMat Γ := fun ω ↦ (Complex.I * sqrtU) • majoranaQuadRaw (B₀ ω)
      Tendsto (fun dt : ℝ ↦ (dt : ℂ)⁻¹ •
          (∫ ω, NormedSpace.exp (-((Real.sqrt dt : ℂ) • dQ₀ ω)) ∂P -
            Complex.exp (c₀ * (dt : ℂ)) • NormedSpace.exp (-(dt : ℂ) • hubbardInt u)))
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {G : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ} (hG : Gᵀ = -G) :
    ∫ ω, (B₀ ω * G * B₀ ω - (1 / 2 : ℂ) • (G * B₀ ω).trace • B₀ ω) ∂P = DG G :=
  lehmann_general_hs_drift_of_exp_factorization P hB_meas hB_exp hskew hu hsu hlim hG

end MainTheoremPackaging

/-! ### Section 3: Section 4.2 $3 \times 2$ Open-Boundary Bipartite Lattice Witness -/

section Lattice3x2Witness

/-- Site type of the $3 \times 2$ open-boundary 2D Hubbard lattice. -/
@[ext] structure Lattice3x2 : Type where
  /-- Horizontal lattice coordinate $x \in \{0, 1, 2\}$. -/
  x : Fin 3
  /-- Vertical lattice coordinate $y \in \{0, 1\}$. -/
  y : Fin 2
  deriving Repr, Nonempty

/-- Bijection between the $3 \times 2$ lattice `Lattice3x2` and `Fin 6`. -/
def lattice3x2EquivFin6 : Lattice3x2 ≃ Fin 6 where
  toFun p := ⟨2 * p.x.1 + p.y.1, by omega⟩
  invFun n := ⟨⟨n.1 / 2, by omega⟩, ⟨n.1 % 2, by omega⟩⟩
  left_inv p := by ext <;> simp <;> omega
  right_inv n := by ext; simp; omega

/-- Finite enumeration of the six sites in `Lattice3x2`. -/
instance instFintypeLattice3x2 : Fintype Lattice3x2 :=
  Fintype.ofEquiv (Fin 6) lattice3x2EquivFin6.symm

/-- Linear order on `Lattice3x2` induced by `lattice3x2EquivFin6`. -/
noncomputable instance instLinearOrderLattice3x2 : LinearOrder Lattice3x2 :=
  LinearOrder.lift' lattice3x2EquivFin6 lattice3x2EquivFin6.injective

/-- Decidable equality on `Lattice3x2` induced by its linear order. -/
noncomputable instance instDecidableEqLattice3x2 : DecidableEq Lattice3x2 :=
  LinearOrder.toDecidableEq

/-- Number of lattice sites $|\Gamma| = 6$ on the $3 \times 2$ lattice. -/
theorem lattice3x2_card : Fintype.card Lattice3x2 = 6 := by
  simpa using Fintype.card_congr lattice3x2EquivFin6

/-- Checkerboard bipartite partition $\Gamma = \Gamma_A \sqcup \Gamma_B$ on `Lattice3x2`. -/
def bipartite3x2 : BipartitePartition Lattice3x2 where
  isA p := (p.x.1 + p.y.1) % 2 = 0

/-- Nearest-neighbor open-boundary hopping matrix $\varepsilon$ on `Lattice3x2` with hopping
amplitude `t` (`-t` on nearest neighbors, `0` elsewhere; `t = 1` gives $\varepsilon_{ij} = -1$). -/
def hopping3x2 (t : ℝ) : Matrix Lattice3x2 Lattice3x2 ℝ := Matrix.of fun p q ↦
  if Int.natAbs ((p.x.1 : ℤ) - q.x.1) + Int.natAbs ((p.y.1 : ℤ) - q.y.1) = 1 then -t else 0
@[simp] theorem hopping3x2_apply (t : ℝ) (p q : Lattice3x2) : hopping3x2 t p q =
    if Int.natAbs ((p.x.1 : ℤ) - q.x.1) + Int.natAbs ((p.y.1 : ℤ) - q.y.1) = 1 then -t else 0 :=
  by unfold hopping3x2; rfl

theorem hopping3x2_transpose (t : ℝ) : (hopping3x2 t)ᵀ = hopping3x2 t := by
  ext p q; have habs (a b : ℤ) : Int.natAbs (b - a) = Int.natAbs (a - b) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [Matrix.transpose_apply, hopping3x2_apply, hopping3x2_apply, habs p.x.1, habs p.y.1]

theorem hopping3x2_isOffMatrix (t : ℝ) : bipartite3x2.IsOffMatrix (hopping3x2 t) := by
  intro p q hpq; rw [hopping3x2_apply]; split_ifs with h
  · exfalso; rcases p with ⟨⟨px, _⟩, ⟨py, _⟩⟩; rcases q with ⟨⟨qx, _⟩, ⟨qy, _⟩⟩
    have hpq' : (px + py) % 2 = 0 ↔ (qx + qy) % 2 = 0 := hpq; dsimp at h; omega
  · rfl

theorem hopping3x2_ne_zero : hopping3x2 1 ≠ 0 := by
  intro h; have h01 := congr_fun (congr_fun h ⟨0, 0⟩) ⟨0, 1⟩; simp [hopping3x2_apply] at h01

/-- Joint instantiation of the $3 \times 2$ open-boundary bipartite Hubbard witness
`(Lattice3x2, bipartite3x2, hopping3x2 1)` across the PfQMC convergence limits, SDE
skew-symmetry, HS invariance, real-block symmetry reductions, bipartite half-filling block
vanishing, Lieb–Loss–McCann constant density, and pathwise $|u|$-invariance for $u = \pm 4$. -/
theorem lattice3x2_joint_instantiation (β : ℝ) (hβ : 0 ≤ β) {k : ℕ}
    (dx dy : ℕ → Lattice3x2 → ℝ) (σ : Spin) (j : Lattice3x2) :
    let ε := hopping3x2 1
    let dt := β / (k : ℝ)
    (Fintype.card Lattice3x2 = 6 ∧ εᵀ = ε ∧ bipartite3x2.IsOffMatrix ε ∧ ε ≠ 0) ∧
    (Tendsto (fun n : ℕ ↦
        (∫ ω, energyW ε 0 0 0 4 (Complex.I •
            hubbardCorrWeight ε 0 0 0 (hsSqrtU 4 1) (hsNu 1 1) 0 0 1 1 1 (β / n) ω) *
          hubbardPartitionWeight ε 0 0 0 (hsSqrtU 4 1) (hsNu 1 1) 0 0 1 1 1 (β / n) ω
          ∂(hubbardQMCMeasure Lattice3x2 n)) /
        (∫ ω, hubbardPartitionWeight ε 0 0 0 (hsSqrtU 4 1) (hsNu 1 1) 0 0 1 1 1 (β / n) ω
          ∂(hubbardQMCMeasure Lattice3x2 n)))
      atTop (𝓝 (grandCanonicalExpect β (hubbardH ε 0 0 0 4) (hubbardH ε 0 0 0 4)))) ∧
    (∀ ω : HubbardPathNoise Lattice3x2 k,
      (mainSDETraj ε 0 0 0 4 dt (hsSqrtU 4 1) (hsNu 1 1) 0 0 1 1 1 ω k)ᵀ =
        -mainSDETraj ε 0 0 0 4 dt (hsSqrtU 4 1) (hsNu 1 1) 0 0 1 1 1 ω k) ∧
    (∀ {G : Matrix (MajoranaIdx Lattice3x2) (MajoranaIdx Lattice3x2) ℂ}, Gᵀ = -G →
      girsanovNewDrift 4 (hsNu (1 / 2) 1) (hsNu (1 / 2) 1) 0 1 1 1 G =
        ((4 : ℝ) / 2 : ℂ) • DG G) ∧
    ((realEulerSeq ε 0 0 0 4 1 0 1 dt dx dy k).fb =
      (realEulerSeq ε 0 0 0 4 1 0 1 dt dx dy k).fa) ∧
    ((realEulerSeq ε 0 0 0 4 0 1 1 dt dx dy k).fb =
      swapP * (realEulerSeq ε 0 0 0 4 0 1 1 dt dx dy k).fa * swapP) ∧
    (spinBlock (w2ReducedSeq ε 0 0 0 4 (-1) dt dy k).rho σ σ j j = 0) ∧
    ((∫ ω : HubbardPathNoise Lattice3x2 k, ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
        spinBlock (w2ReducedSeq ε 0 0 0 4 (-1) dt
          (fun n j ↦ if h : n < k then (ω ⟨n, h⟩).2.1 j else 0) k).rho σ σ j j) *
        (1 : ℝ) ∂(hubbardQMCMeasure Lattice3x2 k)) /
      (∫ _ : HubbardPathNoise Lattice3x2 k, (1 : ℝ) ∂(hubbardQMCMeasure Lattice3x2 k)) =
      1 / 2) ∧
    (w1ReducedEnergyW ε 0 (-4) (w1ReducedSeq ε 0 (-4) (-1) dt dx k).rhoUp
        (w1ReducedSeq ε 0 (-4) (-1) dt dx k).rhoDown =
      w1ReducedEnergyW ε 0 4 (w1ReducedSeq ε 0 4 1 dt dx k).rhoUp
        (w1ReducedSeq ε 0 4 1 dt dx k).rhoDown) ∧
    (spinBlock (w2ReducedSeq ε 0 0 0 (-4) (-1) dt dy k).rho .down .up =
      (-1 : ℝ) • spinBlock (w2ReducedSeq ε 0 0 0 (-4) (-1) dt dy k).rho .up .down) := by
  dsimp only; have hεT := hopping3x2_transpose 1; have hεoff := hopping3x2_isOffMatrix 1
  have h1sq : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hsu : hsSqrtU 4 1 ^ 2 = ((4 : ℝ) : ℂ) := hsSqrtU_sq h1sq (by norm_num)
  have hnu1 : hsNu 1 1 ^ 2 = ((1 * 1 : ℝ) : ℂ) := hsNu_sq (by norm_num) h1sq
  have hnu : hsNu (1 / 2) 1 ^ 2 = (1 / 2 : ℂ) * 1 := by
    simpa using hsNu_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) h1sq
  exact ⟨⟨lattice3x2_card, hεT, hεoff, hopping3x2_ne_zero⟩,
    pfqmc_energy_tendsto hεT 0 0 0 4 1 0 0 1 1 1 β (hsSqrtU 4 1) (hsNu 1 1) 0 0
      hβ (by norm_num) h1sq h1sq h1sq hsu hnu1 (by simp) (by simp),
    fun ω ↦ mainSDETraj_transpose _ 0 0 0 4 _ _ _ _ 0 1 1 1 ω k, fun {G} hG ↦
      (main_theorem_hs_invariance hεT 0 0 0 4 (w₁ := (1 / 2 : ℂ)) (w₂ := (1 / 2 : ℂ)) (w₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) hnu hnu (by norm_num) (by norm_num) hG).1,
    (theorem_3_2_a_rs_zero (hopping3x2 1) 0 4 1 (β / k) hεT dx dy k).1,
    (theorem_3_2_b (hopping3x2 1) 0 0 0 4 1 (β / k) hεT dx dy k).1,
    (theorem_4_1 bipartite3x2 hεT hεoff 0 0 4 (-1) (β / k) dy k).2.2.2.2.2.2.2.2.2.1 σ j,
    constant_density_theorem (P := bipartite3x2) (hubbardQMCMeasure Lattice3x2 k) hεT
      hεoff 0 0 4 (-1) (β / k) (fun ω n j' ↦ if h : n < k then (ω ⟨n, h⟩).2.1 j' else 0) k σ j
      (fun _ ↦ 1) (by rw [integral_const, probReal_univ, one_smul]; exact one_ne_zero),
    w1ReducedEnergyW_halfFilling_neg_u bipartite3x2 hεT hεoff (by norm_num) (by norm_num) _ dx k,
    (theorem_4_2_b bipartite3x2 hεT hεoff (by norm_num) (by norm_num) (β / k) dy k).2.2.1⟩

/-- Joint witness instantiation on `(Lattice3x2, bipartite3x2, hopping3x2 1)` across the real
PfQMC correlation limits, unconditional box-cutoff Girsanov bridge, box-cutoff and $k = 2$
Theorems 4.3–4.4, Gaussian exponential-moment HS drift, and $k = 1$ / $k \ge 3$ forward-Euler
counterexamples. -/
theorem lattice3x2_boltzmann_and_counterexample_instantiation (β : ℝ) (hβ : 0 ≤ β)
    (k : ℕ) {R dt : ℝ} (hR : 0 < R) (hdt : 0 < dt) {i j : Lattice3x2} (hij : i ≠ j) :
    let ε := hopping3x2 1
    let sqrtUp : ℂ := hsSqrtU 4 1
    let nu1p : ℂ := hsNu 1 1
    let sqrtUm : ℂ := hsSqrtU (-4) (-1)
    let nu1m : ℂ := hsNu 1 (-1)
    (Tendsto (fun n : ℕ ↦ complexMCExpect (hubbardQMCMeasure Lattice3x2 n)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtUp 0 nu1p 0 1 1 0 (β / (n : ℝ)) ω).re)
        (fun ω ↦ spinCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtUp 0 nu1p 0 1 1 0 (β / (n : ℝ)) ω) i j)) atTop
      (𝓝 (spinCorrBeta ε 0 0 0 4 β i j)) ∧
      ((bipartite3x2.isA i ↔ bipartite3x2.isA j) →
        0 ≤ (spinCorrBeta ε 0 0 0 4 β i j).re) ∧
      (¬ (bipartite3x2.isA i ↔ bipartite3x2.isA j) →
        (spinCorrBeta ε 0 0 0 4 β i j).re ≤ 0)) ∧
    (Tendsto (fun n : ℕ ↦ complexMCExpect (hubbardQMCMeasure Lattice3x2 n)
        (fun ω ↦ (hubbardPartitionWeight ε 0 0 0 sqrtUm nu1m 0 0 (-1) (-1) 0 (β / (n : ℝ)) ω).re)
        (fun ω ↦ pairCorrWick (Complex.I •
          hubbardCorrWeight ε 0 0 0 sqrtUm nu1m 0 0 (-1) (-1) 0 (β / (n : ℝ)) ω) i j)) atTop
      (𝓝 (pairCorrBeta ε 0 0 0 (-4) β i j)) ∧
      0 ≤ (pairCorrBeta ε 0 0 0 (-4) β i j).re) ∧
    (0 < ∫ ωt in hubbardPathBox Lattice3x2 k R,
      (mainBoltzmannWeight ε 0 0 0 4 dt (hsSqrtU 4 1) (hsNu (1 / 2) 1) (hsNu (1 / 2) 1)
        0 1 1 1 (k := k) ωt).re ∂(hubbardQMCMeasure Lattice3x2 k)) ∧
    (∀ k' : ℕ, 0 < ∫ φ : Fin k' → Lattice3x2 → ℝ,
      w1BoltzmannBoxWeight ε (-4) dt R φ ∂(reducedGaussianMeasure Lattice3x2 k')) ∧
    (|(4 : ℝ)| * (1 / 2 : ℝ) < Real.sqrt 8 →
      Integrable (w2BoltzmannWeight ε 4 1 (1 / 2) : (Fin 2 → Lattice3x2 → ℝ) → ℝ)
        (reducedGaussianMeasure Lattice3x2 2)) ∧
    (Matrix.trace (NormedSpace.exp (-(1 : ℂ) • hubbardH (Γ := Lattice3x2) ε 0 0 0 4)) /
        (4 : ℂ) ^ Fintype.card Lattice3x2 ≠
      ∫ ω : HubbardPathNoise Lattice3x2 1, mainBoltzmannWeight ε 0 0 0 4 1 (hsSqrtU 4 1)
        (hsNu 1 1) 0 0 1 1 1 ω ∂(hubbardQMCMeasure Lattice3x2 1)) ∧
    (∀ k3 : ℕ, 3 ≤ k3 →
      ¬ Integrable (w1BoltzmannWeight ε 4 dt : (Fin k3 → Lattice3x2 → ℝ) → ℝ)
        (reducedGaussianMeasure Lattice3x2 k3)) := by
  dsimp only; have hεT := hopping3x2_transpose 1; have hεoff := hopping3x2_isOffMatrix 1
  have h1sq : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1sq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h4eq : (4 : ℝ) = 1 * |(4 : ℝ)| := by norm_num
  have hm4eq : (-4 : ℝ) = (-1) * |(-4 : ℝ)| := by norm_num
  have hsup : (hsSqrtU 4 1) ^ 2 = ((4 : ℝ) : ℂ) := hsSqrtU_sq h1sq h4eq
  have hsum : (hsSqrtU (-4) (-1)) ^ 2 = ((-4 : ℝ) : ℂ) := hsSqrtU_sq hm1sq hm4eq
  have hnup : (hsNu 1 1) ^ 2 = (1 : ℂ) := by rw [hsNu_sq (by norm_num) h1sq]; norm_num
  have hnum : (hsNu 1 (-1)) ^ 2 = (-1 : ℂ) := by rw [hsNu_sq (by norm_num) hm1sq]; norm_num
  have hspin := theorem_4_3_b_antiferro_pfqmc_expect_tendsto bipartite3x2 hεT hεoff
    (by norm_num : (0 : ℝ) < 4) β hβ (hsSqrtU 4 1) (hsNu 1 1) hsup hnup hij
  have hpair := theorem_4_4_a_attractive_pfqmc_expect_tendsto bipartite3x2 hεT hεoff
    (by norm_num : (-4 : ℝ) < 0) β hβ (hsSqrtU (-4) (-1)) (hsNu 1 (-1)) hsum hnum
  have hbox := main_theorem_girsanov_sde_and_boltzmann_box k hR hεT 0 0 0 4 (1 / 2) (1 / 2) 1 dt
    (by norm_num) (by norm_num) (by norm_num) h1sq h4eq hdt.le 1 (fun _ ↦ 1) continuousOn_const
  have hk1 := (forwardEuler_k1_partition_counterexample (hopping3x2 1) 0 0 0
    (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) < 1) 1 0 0 (hsSqrtU 4 1) (hsNu 1 1)
    0 0 1 1 1).2.1
  exact ⟨⟨hspin.2.2.2.1, hspin.2.2.2.2.2.1, hspin.2.2.2.2.2.2⟩,
    ⟨hpair.2.2.2.2.1 hij, (hpair.2.2.2.2.2.2 i j).2⟩,
    hbox.2.2.2.2.1,
    fun k' ↦ integral_w1BoltzmannBoxWeight_pos (hopping3x2 1) (-4) dt hR,
    fun hb ↦ integrable_w2BoltzmannWeight_k2 (hopping3x2 1) (by norm_num) hb,
    hk1,
    fun k3 hk3 ↦ not_integrable_w1BoltzmannWeight hk3 (hopping3x2 1)
      (by norm_num : (4 : ℝ) ≠ 0) hdt⟩

end Lattice3x2Witness
end Papers.arxiv_2511_13581
