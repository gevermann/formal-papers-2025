module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abay Zhakenov, Pradip Kattel, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of the Heisenberg
   chain", arXiv:2508.19334 (v1), https://arxiv.org/abs/2508.19334v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2508_19334.KernelsAndTBA
public import Papers.arxiv_2508_19334.Model

/-!
# Numerical TBA Iteration, Finite-Temperature MPO/ED Thermodynamics, and Impurity Spectra

Formalizes the numerical discretization, truncated fixed-point iteration, and asymptotic closure
condition for the Thermodynamic Bethe Ansatz (TBA) equations, the finite-temperature thermal
density operator $\rho(\beta) = e^{-\beta H}$ and Suzuki–Trotter two-site gates used in the
purification MPO simulation, the adiabatic projector continuation maximizing
$\mathrm{Tr}[P(J_{\mathrm{prev}}) P(J)]$ in each $S^z$ sector, and the dynamical impurity
spin-flip autocorrelation $C(t)$, retarded Green's function $G_{\mathrm{imp}}^R(\omega)$, and
Lehmann spectral function $A(\omega)$ across the four boundary phases.

## Main declarations

* `Papers.arxiv_2508_19334.tbaGridSpacing`, `Papers.arxiv_2508_19334.tbaGridPoint`,
  `Papers.arxiv_2508_19334.tbaBracketOp`, `Papers.arxiv_2508_19334.tbaClosureLogOneAdd`,
  `Papers.arxiv_2508_19334.tbaIterStep`, `Papers.arxiv_2508_19334.tbaMaxDiff`:
  numerical TBA rapidity grid, convolution operator $[n]f$, asymptotic closure condition at
  $n_{\max} + 1$, iterative update, and $L^\infty$ convergence criterion.
* `Papers.arxiv_2508_19334.thermalDensityOp`, `Papers.arxiv_2508_19334.trotterTwoSiteGate`,
  `Papers.arxiv_2508_19334.thermalPartitionFunction`,
  `Papers.arxiv_2508_19334.mpoImpurityEntropy`: unnormalized thermal density matrix,
  Suzuki–Trotter gates, thermodynamic entropy relations, and infinite-temperature impurity
  entropy $S_{\mathrm{imp}}(\beta = 0) = \ln 2$.
* `Papers.arxiv_2508_19334.projectorEigenstateOverlap`,
  `Papers.arxiv_2508_19334.projectorFrobeniusOverlap`,
  `Papers.arxiv_2508_19334.projectorFrobeniusOverlap_eq_sum_overlaps`: adiabatic projector
  continuation identity $\mathrm{Tr}[P_{\mathrm{prev}} P(J)] = \sum_{n \in S} p_n(J)$.
* `Papers.arxiv_2508_19334.impuritySpinPlus`, `Papers.arxiv_2508_19334.impuritySpinMinus`,
  `Papers.arxiv_2508_19334.impurityAutocorrelation`,
  `Papers.arxiv_2508_19334.retardedImpurityGreensDiscrete`,
  `Papers.arxiv_2508_19334.impuritySpectralFunctionDiscrete`,
  `Papers.arxiv_2508_19334.lehmannSpectralFunction`: dynamical impurity spin-flip operators,
  discrete-time Fourier-Laplace Green's function, nonnegativity, exact spectral sum rule, and
  continuum / bound-mode peak frequencies.

## Source correspondence

* `main.tex` (`arXiv:2508.19334v1`):
  - Eqs. (837)–(867) (Section `Numerical Solution of the TBA Equations`): `tbaGridSpacing`,
    `tbaGridPoint`, `tbaDrivingTerm`, `tbaBracketOp`, `tbaClosureLogOneAdd`, `tbaIterStep`,
    and `tbaMaxDiff`.
  - Eqs. (879)–(925) (Section `Finite-Temperature MPO Simulation`): `thermalDensityOp`,
    `trotterTwoSiteGate`, `thermalPartitionFunction`, `thermalInternalEnergy`, `thermalEntropy`,
    and `mpoImpurityEntropy`.
  - Eqs. (1015)–(1023) (Section `Results from TBA and Exact Diagonalization`):
    `projectorEigenstateOverlap`, `projectorFrobeniusOverlap`, and
    `projectorFrobeniusOverlap_eq_sum_overlaps`.
  - Eqs. (1122)–(1185) (Section `impurity spectral function`): `impuritySpinPlus`,
    `impuritySpinMinus`, `impurityAutocorrelation`, `retardedImpurityGreensDiscrete`,
    `impuritySpectralFunctionDiscrete`, `lehmannSpectralFunction`, `spinonContinuumUpperEdge`,
    and `boundStatePeakFrequency`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix BigOperators

namespace Papers.arxiv_2508_19334

/-! ### Numerical Solution of the Truncated TBA Equations (Eqs. (837)–(867)) -/

/-- Uniform rapidity grid spacing $d\lambda = \frac{2L}{N_\lambda - 1}$ on $[-L, L]$
(Eq. (837)). -/
noncomputable def tbaGridSpacing (L : ℝ) (N_lam : ℕ) : ℝ :=
  2 * L / ((N_lam : ℝ) - 1)

theorem tbaGridSpacing_def (L : ℝ) (N_lam : ℕ) :
    tbaGridSpacing L N_lam = 2 * L / ((N_lam : ℝ) - 1) := by
  unfold tbaGridSpacing; exact (zero_add _).symm.trans (zero_add _)

/-- Uniform rapidity grid point $\lambda_j = -L + j \, d\lambda$ for $j = 0, \dots, N_\lambda - 1$
(line 835). -/
noncomputable def tbaGridPoint (L : ℝ) (N_lam j : ℕ) : ℝ :=
  -L + (j : ℝ) * tbaGridSpacing L N_lam

theorem tbaGridPoint_def (L : ℝ) (N_lam j : ℕ) :
    tbaGridPoint L N_lam j = -L + (j : ℝ) * tbaGridSpacing L N_lam := by
  unfold tbaGridPoint; exact (zero_add _).symm.trans (zero_add _)

@[simp]
theorem tbaGridPoint_zero (L : ℝ) (N_lam : ℕ) :
    tbaGridPoint L N_lam 0 = -L := by
  rw [tbaGridPoint_def]
  simp

theorem tbaGridPoint_last (L : ℝ) {N_lam : ℕ} (hN : 2 ≤ N_lam) :
    tbaGridPoint L N_lam (N_lam - 1) = L := by
  rw [tbaGridPoint_def, tbaGridSpacing_def]
  have hcast : ((N_lam - 1 : ℕ) : ℝ) = (N_lam : ℝ) - 1 := by
    have : ((N_lam - 1 : ℕ) : ℤ) = (N_lam : ℤ) - 1 := Int.ofNat_sub (by omega)
    exact_mod_cast this
  have hne : (N_lam : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_lam : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  rw [hcast]
  field_simp [hne]
  ring

theorem tbaGridPoint_mem_Icc {L : ℝ} (hL : 0 < L) {N_lam j : ℕ}
    (hN : 2 ≤ N_lam) (hj : j ≤ N_lam - 1) :
    tbaGridPoint L N_lam j ∈ Set.Icc (-L) L := by
  have hden : 0 < (N_lam : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N_lam : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hd_pos : 0 < tbaGridSpacing L N_lam := by
    rw [tbaGridSpacing_def]; positivity
  refine ⟨?_, ?_⟩
  · rw [tbaGridPoint_def]
    have hnonneg : 0 ≤ (j : ℝ) * tbaGridSpacing L N_lam :=
      mul_nonneg (Nat.cast_nonneg j) hd_pos.le
    linarith
  · have hj_le : (j : ℝ) ≤ ((N_lam - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj
    have hmono : tbaGridPoint L N_lam j ≤ tbaGridPoint L N_lam (N_lam - 1) := by
      rw [tbaGridPoint_def, tbaGridPoint_def]
      nlinarith
    rwa [tbaGridPoint_last L hN] at hmono

/-- Numerical TBA driving term $D(\lambda) = -\frac{2\pi}{T} \frac{1}{\cosh(\pi\lambda)}$
(line 839). -/
noncomputable def tbaDrivingTerm (T lam : ℝ) : ℝ :=
  -(2 * Real.pi / T) * (1 / Real.cosh (Real.pi * lam))

theorem tbaDrivingTerm_def (T lam : ℝ) :
    tbaDrivingTerm T lam = -(2 * Real.pi / T) * (1 / Real.cosh (Real.pi * lam)) := by
  unfold tbaDrivingTerm; exact (zero_add _).symm.trans (zero_add _)

theorem tbaDrivingTerm_eq_sechKernel (T lam : ℝ) :
    tbaDrivingTerm T lam = -(4 * Real.pi / T) * sechKernel lam := by
  rw [tbaDrivingTerm_def, sechKernel_def]
  ring

/-- Truncated convolution operator $[n]f(\lambda) = \int_{-L}^L K_n(\lambda - \lambda')
f(\lambda')\,d\lambda'$ on $[-L, L]$ (Eq. (849)). -/
noncomputable def tbaBracketOp (L : ℝ) (n : ℕ) (f : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ lam' in Set.Icc (-L) L, cauchyKernel n (lam - lam') * f lam'

theorem tbaBracketOp_def (L : ℝ) (n : ℕ) (f : ℝ → ℝ) (lam : ℝ) :
    tbaBracketOp L n f lam =
      ∫ lam' in Set.Icc (-L) L, cauchyKernel n (lam - lam') * f lam' := by
  unfold tbaBracketOp; exact (zero_add _).symm.trans (zero_add _)

/-- Pointwise asymptotic closure condition for $\log(1 + \eta_{n_{\max}+1}(\lambda))$
(Eq. (853)). -/
noncomputable def tbaClosureLogOneAdd (H T L : ℝ) (n_max : ℕ)
    (eta_prev eta_curr : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (-H / T +
      tbaBracketOp L (n_max + 1) (fun x ↦ Real.log (1 + eta_curr x)) lam -
      tbaBracketOp L n_max (fun x ↦ Real.log (1 + eta_prev x)) lam) /
    tbaBracketOp L (n_max + 1) (fun _ ↦ 1) lam

theorem tbaClosureLogOneAdd_def (H T L : ℝ) (n_max : ℕ)
    (eta_prev eta_curr : ℝ → ℝ) (lam : ℝ) :
    tbaClosureLogOneAdd H T L n_max eta_prev eta_curr lam =
      (-H / T +
          tbaBracketOp L (n_max + 1) (fun x ↦ Real.log (1 + eta_curr x)) lam -
          tbaBracketOp L n_max (fun x ↦ Real.log (1 + eta_prev x)) lam) /
        tbaBracketOp L (n_max + 1) (fun _ ↦ 1) lam := by
  unfold tbaClosureLogOneAdd; exact (zero_add _).symm.trans (zero_add _)

/-- One Jacobi/Picard iteration step of the truncated TBA hierarchy $n = 0, 1, \dots, n_{\max} + 1$
with driving channel $n_{\mathrm{imp}}$ (lines 859–864). -/
noncomputable def tbaIterStep (n_max n_imp : ℕ) (T L H : ℝ)
    (eta : ℕ → ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  if n = 0 then 0
  else if n ≤ n_max then
    Real.exp
      ((if n = n_imp then tbaDrivingTerm T lam else 0) +
        ∫ lam' in Set.Icc (-L) L,
          sechKernel (lam - lam') *
            (Real.log (1 + eta (n - 1) lam') + Real.log (1 + eta (n + 1) lam')))
  else if n = n_max + 1 then
    Real.exp (tbaClosureLogOneAdd H T L n_max (eta (n_max - 1)) (eta n_max) lam) - 1
  else eta n lam

theorem tbaIterStep_zero (n_max n_imp : ℕ) (T L H : ℝ)
    (eta : ℕ → ℝ → ℝ) (lam : ℝ) :
    tbaIterStep n_max n_imp T L H eta 0 lam = 0 := by
  unfold tbaIterStep
  simp

/-- Maximum grid residual $\max_{1 \le n \le n_{\max}} \max_{0 \le j < N_\lambda}
|\eta_n^{(k+1)}(\lambda_j) - \eta_n^{(k)}(\lambda_j)|$ (Eq. (867)). -/
noncomputable def tbaMaxDiff (n_max N_lam : ℕ) (L : ℝ)
    (eta_next eta_curr : ℕ → ℝ → ℝ) : ℝ :=
  ((Finset.Icc 1 n_max) ×ˢ (Finset.range N_lam)).fold max 0 fun p ↦
    |eta_next p.1 (tbaGridPoint L N_lam p.2) - eta_curr p.1 (tbaGridPoint L N_lam p.2)|

theorem tbaMaxDiff_def (n_max N_lam : ℕ) (L : ℝ)
    (eta_next eta_curr : ℕ → ℝ → ℝ) :
    tbaMaxDiff n_max N_lam L eta_next eta_curr =
      ((Finset.Icc 1 n_max) ×ˢ (Finset.range N_lam)).fold max 0 fun p ↦
        |eta_next p.1 (tbaGridPoint L N_lam p.2) - eta_curr p.1 (tbaGridPoint L N_lam p.2)| := by
  unfold tbaMaxDiff; exact (zero_add _).symm.trans (zero_add _)

theorem tbaMaxDiff_nonneg (n_max N_lam : ℕ) (L : ℝ)
    (eta_next eta_curr : ℕ → ℝ → ℝ) :
    0 ≤ tbaMaxDiff n_max N_lam L eta_next eta_curr := by
  rw [tbaMaxDiff_def]
  induction ((Finset.Icc 1 n_max) ×ˢ (Finset.range N_lam)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_max_of_le_right ih

/-! ### Finite-Temperature Thermal Density Operator and MPO/ED Thermodynamics -/

/-- Unnormalized finite-temperature density matrix $\rho(\beta) = e^{-\beta H}$ on the
$(N + 1)$-site spin-$1/2$ Hilbert space (Eq. (875)). -/
noncomputable def thermalDensityOp (N : ℕ) (H : SpinOp N) (β : ℝ) : SpinOp N :=
  NormedSpace.exp ((-β : ℂ) • H)

theorem thermalDensityOp_def (N : ℕ) (H : SpinOp N) (β : ℝ) :
    thermalDensityOp N H β = NormedSpace.exp ((-β : ℂ) • H) := by
  unfold thermalDensityOp; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature ($\beta = 0$) initial density operator $\rho(0) = \mathbb{I}$
(Eq. (879)). -/
@[simp]
theorem thermalDensityOp_zero (N : ℕ) (H : SpinOp N) :
    thermalDensityOp N H 0 = 1 := by
  rw [thermalDensityOp_def]
  simp

/-- Imaginary-time semigroup composition $\rho(\beta_1 + \beta_2) = \rho(\beta_1) \rho(\beta_2)$
(Eq. (897)). -/
theorem thermalDensityOp_add (N : ℕ) (H : SpinOp N) (β₁ β₂ : ℝ) :
    thermalDensityOp N H (β₁ + β₂) =
      thermalDensityOp N H β₁ * thermalDensityOp N H β₂ := by
  rw [thermalDensityOp_def, thermalDensityOp_def, thermalDensityOp_def]
  have hsmul : (-((β₁ + β₂ : ℝ) : ℂ)) • H = (-β₁ : ℂ) • H + (-β₂ : ℂ) • H := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [hsmul]
  have hcomm : Commute ((-β₁ : ℂ) • H) ((-β₂ : ℂ) • H) := by
    change ((-β₁ : ℂ) • H) * ((-β₂ : ℂ) • H) = ((-β₂ : ℂ) • H) * ((-β₁ : ℂ) • H)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  exact Matrix.exp_add_of_commute ((-β₁ : ℂ) • H) ((-β₂ : ℂ) • H) hcomm

/-- Local two-site Suzuki–Trotter gate $G_{ij}(\tau) = e^{\tau h_{ij}}$ (Eq. (892)). -/
noncomputable def trotterTwoSiteGate (N : ℕ) (h_bond : SpinOp N) (τ : ℂ) : SpinOp N :=
  NormedSpace.exp (τ • h_bond)

theorem trotterTwoSiteGate_def (N : ℕ) (h_bond : SpinOp N) (τ : ℂ) :
    trotterTwoSiteGate N h_bond τ = NormedSpace.exp (τ • h_bond) := by
  unfold trotterTwoSiteGate; exact (zero_add _).symm.trans (zero_add _)

@[simp]
theorem trotterTwoSiteGate_zero (N : ℕ) (h_bond : SpinOp N) :
    trotterTwoSiteGate N h_bond 0 = 1 := by
  rw [trotterTwoSiteGate_def]
  simp

/-- Partition function $Z(\beta) = \mathrm{Tr}(\rho(\beta)) = \mathrm{Tr}(e^{-\beta H})$
(Eq. (904)). -/
noncomputable def thermalPartitionFunction (N : ℕ) (H : SpinOp N) (β : ℝ) : ℂ :=
  Matrix.trace (thermalDensityOp N H β)

theorem thermalPartitionFunction_def (N : ℕ) (H : SpinOp N) (β : ℝ) :
    thermalPartitionFunction N H β = Matrix.trace (thermalDensityOp N H β) := by
  unfold thermalPartitionFunction; exact (zero_add _).symm.trans (zero_add _)

/-- Infinite-temperature partition function $Z(0) = \mathrm{Tr}(\mathbb{I}) = 2^{N+1}$ on
$N$ bulk sites plus one impurity site (Eq. (908)). -/
@[simp]
theorem thermalPartitionFunction_zero (N : ℕ) (H : SpinOp N) :
    thermalPartitionFunction N H 0 = (2 : ℂ) ^ (N + 1) := by
  rw [thermalPartitionFunction_def, thermalDensityOp_zero, Matrix.trace_one, card_spinConfig]
  norm_num

/-- Total internal energy $E_{\mathrm{tot}}(\beta) =
\frac{\mathrm{Tr}(\rho(\beta) H)}{\mathrm{Tr}(\rho(\beta))}$ (Eq. (912)). -/
noncomputable def thermalInternalEnergy (N : ℕ) (H : SpinOp N) (β : ℝ) : ℂ :=
  Matrix.trace (thermalDensityOp N H β * H) / thermalPartitionFunction N H β

theorem thermalInternalEnergy_def (N : ℕ) (H : SpinOp N) (β : ℝ) :
    thermalInternalEnergy N H β =
      Matrix.trace (thermalDensityOp N H β * H) / thermalPartitionFunction N H β := by
  unfold thermalInternalEnergy; exact (zero_add _).symm.trans (zero_add _)

/-- Thermodynamic entropy $S(\beta) = \beta E_{\mathrm{tot}}(\beta) + \log Z(\beta)$
(Eq. (916)). -/
noncomputable def thermalEntropy (N : ℕ) (H : SpinOp N) (β : ℝ) : ℝ :=
  β * (thermalInternalEnergy N H β).re + Real.log (thermalPartitionFunction N H β).re

theorem thermalEntropy_def (N : ℕ) (H : SpinOp N) (β : ℝ) :
    thermalEntropy N H β =
      β * (thermalInternalEnergy N H β).re + Real.log (thermalPartitionFunction N H β).re := by
  unfold thermalEntropy; exact (zero_add _).symm.trans (zero_add _)

/-- Impurity entropy $S_{\mathrm{imp}}(\beta) = S_{\mathrm{bulk+imp}}(\beta) -
S_{\mathrm{bulk}}(\beta)$ defined by subtracting the clean $N$-site bulk chain entropy from the
$(N + 1)$-site impurity chain entropy (Eqs. (925), (1051)). -/
noncomputable def mpoImpurityEntropy (N : ℕ) (H_tot : SpinOp N)
    (S_bulk : ℝ → ℝ) (β : ℝ) : ℝ :=
  thermalEntropy N H_tot β - S_bulk β

theorem mpoImpurityEntropy_def (N : ℕ) (H_tot : SpinOp N)
    (S_bulk : ℝ → ℝ) (β : ℝ) :
    mpoImpurityEntropy N H_tot S_bulk β = thermalEntropy N H_tot β - S_bulk β := by
  unfold mpoImpurityEntropy; exact (zero_add _).symm.trans (zero_add _)

/-- At $\beta = 0$ ($T = \infty$), where the clean $N$-site chain has entropy
$S_{\mathrm{bulk}}(0) = N \ln 2$, the impurity entropy evaluates identically to
$S_{\mathrm{imp}}(0) = \ln 2$. -/
theorem mpoImpurityEntropy_zero (N : ℕ) (H_tot : SpinOp N)
    (S_bulk : ℝ → ℝ) (hbulk : S_bulk 0 = (N : ℝ) * Real.log 2) :
    mpoImpurityEntropy N H_tot S_bulk 0 = Real.log 2 := by
  rw [mpoImpurityEntropy_def, thermalEntropy_def, thermalPartitionFunction_zero, hbulk]
  have hre : (((2 : ℂ) ^ (N + 1)).re) = (2 : ℝ) ^ (N + 1) := by
    norm_cast
  rw [zero_mul, zero_add, hre, Real.log_pow]
  push_cast
  ring

/-! ### Adiabatic Projector Continuation Across $S^z$ Sectors (Eqs. (1015)–(1023)) -/

/-- Eigenstate overlap $p_n(J) = \langle \psi_n(J) | P(J_{\mathrm{prev}}) | \psi_n(J) \rangle$
with the previously defined tower subspace projector (Eq. (1015)). -/
noncomputable def projectorEigenstateOverlap (N : ℕ) (P : SpinOp N)
    (ψ : SpinConfig N → ℂ) : ℂ :=
  star ψ ⬝ᵥ (P.mulVec ψ)

theorem projectorEigenstateOverlap_def (N : ℕ) (P : SpinOp N)
    (ψ : SpinConfig N → ℂ) :
    projectorEigenstateOverlap N P ψ = star ψ ⬝ᵥ (P.mulVec ψ) := by
  unfold projectorEigenstateOverlap; exact (zero_add _).symm.trans (zero_add _)

/-- Frobenius-norm overlap $\mathrm{Tr}[P(J_{\mathrm{prev}}) P(J)]$ between successive tower
projectors (line 1022). -/
noncomputable def projectorFrobeniusOverlap (N : ℕ) (P_prev P_curr : SpinOp N) : ℂ :=
  Matrix.trace (P_prev * P_curr)

theorem projectorFrobeniusOverlap_def (N : ℕ) (P_prev P_curr : SpinOp N) :
    projectorFrobeniusOverlap N P_prev P_curr = Matrix.trace (P_prev * P_curr) := by
  unfold projectorFrobeniusOverlap; exact (zero_add _).symm.trans (zero_add _)

/-- Rank-one projector $|\psi\rangle\langle\psi|$ onto a state vector $\psi$. -/
def rankOneProjector (N : ℕ) (ψ : SpinConfig N → ℂ) : SpinOp N :=
  Matrix.of fun σ σ' ↦ ψ σ * star (ψ σ')

/-- Orthogonal projector $P(J) = \sum_{n \in S} |\psi_n\rangle\langle\psi_n|$ onto a selected
set $S$ of orthonormal eigenstates. -/
def subspaceProjector (N : ℕ) {ι : Type*} (s : Finset ι)
    (ψ : ι → SpinConfig N → ℂ) : SpinOp N :=
  ∑ n ∈ s, rankOneProjector N (ψ n)

/-- Trace against a rank-one projector equals the state expectation value:
$\mathrm{Tr}\bigl(P |\psi\rangle\langle\psi|\bigr) = \langle\psi | P | \psi\rangle$. -/
theorem trace_mul_rankOneProjector (N : ℕ) (P : SpinOp N) (ψ : SpinConfig N → ℂ) :
    Matrix.trace (P * rankOneProjector N ψ) = projectorEigenstateOverlap N P ψ := by
  rw [projectorEigenstateOverlap_def, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, rankOneProjector, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  ring

/-- **Adiabatic projector overlap decomposition** (lines 1015–1023):
for any projector $P(J) = \sum_{n \in S} |\psi_n(J)\rangle\langle\psi_n(J)|$,
$$\mathrm{Tr}\bigl[P(J_{\mathrm{prev}}) P(J)\bigr] =
\sum_{n \in S} \langle \psi_n(J) | P(J_{\mathrm{prev}}) | \psi_n(J) \rangle,$$
so selecting the states with largest overlaps $p_n(J)$ in each $S^z$ sector maximizes
$\mathrm{Tr}[P(J_{\mathrm{prev}}) P(J)]$. -/
theorem projectorFrobeniusOverlap_eq_sum_overlaps (N : ℕ) {ι : Type*} (s : Finset ι)
    (P_prev : SpinOp N) (ψ : ι → SpinConfig N → ℂ) :
    projectorFrobeniusOverlap N P_prev (subspaceProjector N s ψ) =
      ∑ n ∈ s, projectorEigenstateOverlap N P_prev (ψ n) := by
  rw [projectorFrobeniusOverlap_def, subspaceProjector, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact trace_mul_rankOneProjector N P_prev (ψ n)

/-! ### Impurity Spin-Flip Operators, Autocorrelation, and Spectral Function $A(\omega)$ -/

/-- Single-site spin raising operator $S^+ = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$. -/
def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 0
  | 1, 1 => 0

/-- Single-site spin lowering operator $S^- = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$. -/
def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => 0
  | 0, 1 => 0
  | 1, 0 => 1
  | 1, 1 => 0

/-- Impurity spin raising operator $S_0^+$ acting at boundary site $0$ (Eq. (1122)). -/
noncomputable def impuritySpinPlus (N : ℕ) : SpinOp N :=
  siteOp 0 pauliPlus

/-- Impurity spin lowering operator $S_0^-$ acting at boundary site $0$ (line 1118). -/
noncomputable def impuritySpinMinus (N : ℕ) : SpinOp N :=
  siteOp 0 pauliMinus

theorem pauliPlus_conjTranspose : pauliPlusᴴ = pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, pauliMinus, Matrix.conjTranspose]

theorem pauliMinus_conjTranspose : pauliMinusᴴ = pauliPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, pauliMinus, Matrix.conjTranspose]

@[simp]
theorem impuritySpinPlus_conjTranspose (N : ℕ) :
    (impuritySpinPlus N)ᴴ = impuritySpinMinus N := by
  unfold impuritySpinPlus impuritySpinMinus
  rw [siteOp_conjTranspose, pauliPlus_conjTranspose]

@[simp]
theorem impuritySpinMinus_conjTranspose (N : ℕ) :
    (impuritySpinMinus N)ᴴ = impuritySpinPlus N := by
  unfold impuritySpinPlus impuritySpinMinus
  rw [siteOp_conjTranspose, pauliMinus_conjTranspose]

/-- Real-time impurity spin-flip autocorrelation
$C(t) = \langle \Psi_0 | S_0^+ e^{-i H t} S_0^- | \Psi_0 \rangle$ (Eq. (1122)). -/
noncomputable def impurityAutocorrelation (N : ℕ) (H : SpinOp N)
    (ψ₀ : SpinConfig N → ℂ) (t : ℝ) : ℂ :=
  star ψ₀ ⬝ᵥ
    ((impuritySpinPlus N * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
      impuritySpinMinus N).mulVec ψ₀)

theorem impurityAutocorrelation_def (N : ℕ) (H : SpinOp N)
    (ψ₀ : SpinConfig N → ℂ) (t : ℝ) :
    impurityAutocorrelation N H ψ₀ t =
      star ψ₀ ⬝ᵥ
        ((impuritySpinPlus N * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
          impuritySpinMinus N).mulVec ψ₀) := by
  unfold impurityAutocorrelation; exact (zero_add _).symm.trans (zero_add _)

/-- Discrete-time Fourier-Laplace retarded impurity Green's function
$G_{\mathrm{imp}}^R(\omega) = -i \sum_{j=0}^{M-1} \Delta t \,
e^{i(\omega + i\eta) t_j} C(t_j)$ (Eq. (1128)). -/
noncomputable def retardedImpurityGreensDiscrete (M : ℕ) (dt η ω : ℝ)
    (C_samples : ℕ → ℂ) : ℂ :=
  -Complex.I * ∑ j ∈ Finset.range M,
    (dt : ℂ) *
      Complex.exp (Complex.I * ((ω : ℂ) + Complex.I * (η : ℂ)) * (((j : ℝ) * dt : ℝ) : ℂ)) *
      C_samples j

theorem retardedImpurityGreensDiscrete_def (M : ℕ) (dt η ω : ℝ)
    (C_samples : ℕ → ℂ) :
    retardedImpurityGreensDiscrete M dt η ω C_samples =
      -Complex.I * ∑ j ∈ Finset.range M,
        (dt : ℂ) *
          Complex.exp (Complex.I * ((ω : ℂ) + Complex.I * (η : ℂ)) * (((j : ℝ) * dt : ℝ) : ℂ)) *
          C_samples j := by
  unfold retardedImpurityGreensDiscrete; exact (zero_add _).symm.trans (zero_add _)

/-- Impurity spectral function $A(\omega) = -\frac{1}{\pi} \mathrm{Im}
G_{\mathrm{imp}}^R(\omega)$ extracted from the retarded Green's function (Eq. (1133)). -/
noncomputable def impuritySpectralFunctionDiscrete (M : ℕ) (dt η ω : ℝ)
    (C_samples : ℕ → ℂ) : ℝ :=
  -(1 / Real.pi) * (retardedImpurityGreensDiscrete M dt η ω C_samples).im

theorem impuritySpectralFunctionDiscrete_def (M : ℕ) (dt η ω : ℝ)
    (C_samples : ℕ → ℂ) :
    impuritySpectralFunctionDiscrete M dt η ω C_samples =
      -(1 / Real.pi) * (retardedImpurityGreensDiscrete M dt η ω C_samples).im := by
  unfold impuritySpectralFunctionDiscrete; exact (zero_add _).symm.trans (zero_add _)

/-- Exact Lorentzian-broadened Lehmann representation of the impurity spectral function
$A_{\mathrm{Lehmann}}(\omega) = \sum_{n \in S} w_n \,
\frac{1}{\pi} \frac{\eta}{(\omega - \Delta E_n)^2 + \eta^2}$, where
$w_n = |\langle n | S_0^- | \Psi_0 \rangle|^2 \ge 0$ and $\Delta E_n = E_n - E_0$. -/
noncomputable def lehmannSpectralFunction {ι : Type*} (s : Finset ι)
    (weight ΔE : ι → ℝ) (η ω : ℝ) : ℝ :=
  ∑ n ∈ s, weight n * (1 / Real.pi * η / (η ^ 2 + (ω - ΔE n) ^ 2))

theorem lehmannSpectralFunction_def {ι : Type*} (s : Finset ι)
    (weight ΔE : ι → ℝ) (η ω : ℝ) :
    lehmannSpectralFunction s weight ΔE η ω =
      ∑ n ∈ s, weight n * (1 / Real.pi * η / (η ^ 2 + (ω - ΔE n) ^ 2)) := by
  unfold lehmannSpectralFunction; exact (zero_add _).symm.trans (zero_add _)

/-- Nonnegativity $A_{\mathrm{Lehmann}}(\omega) \ge 0$ for nonnegative transition weights
$w_n \ge 0$ and positive broadening $\eta > 0$. -/
theorem lehmannSpectralFunction_nonneg {ι : Type*} (s : Finset ι)
    {weight ΔE : ι → ℝ} (hw : ∀ n ∈ s, 0 ≤ weight n) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    0 ≤ lehmannSpectralFunction s weight ΔE η ω := by
  rw [lehmannSpectralFunction_def]
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < η ^ 2 + (ω - ΔE n) ^ 2 := by positivity
  exact mul_nonneg (hw n hn) (by positivity)

/-- **Exact spectral sum rule**: integrating the Lehmann spectral function over all frequencies
$\omega \in (-\infty, \infty)$ yields the total transition weight $\sum_{n \in S} w_n$. -/
theorem lehmannSpectralFunction_integral {ι : Type*} (s : Finset ι)
    (weight ΔE : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ ω : ℝ, lehmannSpectralFunction s weight ΔE η ω) = ∑ n ∈ s, weight n := by
  classical
  have hlor : ∀ c : ℝ,
      (fun ω : ℝ ↦ 1 / Real.pi * η / (η ^ 2 + (ω - c) ^ 2)) =
      fun ω : ℝ ↦ (1 / (2 * η)) * cauchyKernel 1 ((ω - c) / (2 * η)) := by
    intro c
    ext ω
    rw [cauchyKernel_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : (2 * η) ≠ 0 := by positivity
    have hden : η ^ 2 + (ω - c) ^ 2 ≠ 0 := by positivity
    have hden' : ((1 : ℝ) / 2) ^ 2 + ((ω - c) / (2 * η)) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h2, hden, hden']
    ring
  have hint_lor : ∀ c : ℝ,
      Integrable (fun ω : ℝ ↦ 1 / Real.pi * η / (η ^ 2 + (ω - c) ^ 2)) := by
    intro c
    rw [hlor c]
    have hcomp : Integrable (fun ω : ℝ ↦ cauchyKernel 1 ((ω - c) * (2 * η)⁻¹)) :=
      ((integrable_cauchyKernel le_rfl).comp_mul_right'
        (inv_ne_zero (by positivity))).comp_sub_right c
    simpa only [div_eq_mul_inv] using hcomp.const_mul (1 / (2 * η))
  have hval_lor : ∀ c : ℝ,
      (∫ ω : ℝ, 1 / Real.pi * η / (η ^ 2 + (ω - c) ^ 2)) = 1 := by
    intro c
    rw [hlor c, integral_const_mul]
    simp only [div_eq_mul_inv]
    rw [MeasureTheory.integral_sub_right_eq_self
        (fun x : ℝ ↦ cauchyKernel 1 (x * (2 * η)⁻¹)) c,
      Measure.integral_comp_mul_right (cauchyKernel 1) (2 * η)⁻¹,
      integral_cauchyKernel le_rfl]
    simp only [abs_of_pos (by positivity : 0 < 2 * η), smul_eq_mul, mul_one, inv_inv]
    field_simp [hη.ne']
  simp_rw [lehmannSpectralFunction_def]
  suffices hsum : ∀ t : Finset ι,
      (∫ ω : ℝ, ∑ n ∈ t, weight n * (1 / Real.pi * η / (η ^ 2 + (ω - ΔE n) ^ 2))) =
        ∑ n ∈ t, weight n by
    exact hsum s
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hint_t :
        Integrable
          (fun ω : ℝ ↦ ∑ n ∈ t, weight n * (1 / Real.pi * η / (η ^ 2 + (ω - ΔE n) ^ 2))) := by
      clear ih ha a
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact ((hint_lor (ΔE b)).const_mul (weight b)).add iht
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ((hint_lor (ΔE a)).const_mul (weight a)) hint_t,
      integral_const_mul, hval_lor (ΔE a), mul_one, ih]

/-- Upper band edge $2\pi g$ of the two-spinon continuum $0 < \omega < 2\pi g$ in the Kondo
phase (Eq. (1179)). -/
noncomputable def spinonContinuumUpperEdge (g : ℝ) : ℝ :=
  2 * Real.pi * g

theorem spinonContinuumUpperEdge_def (g : ℝ) :
    spinonContinuumUpperEdge g = 2 * Real.pi * g := by
  unfold spinonContinuumUpperEdge; exact (zero_add _).symm.trans (zero_add _)

/-- Bound-state peak frequency $\omega_\gamma = \left|\frac{2\pi g}{\sin(\pi\gamma)}\right|
= E_\gamma$ in the ABM and FBM spectral functions (Eq. (1185)), lying strictly above the
spinon continuum upper edge $2\pi g$ whenever $\sin(\pi\gamma) \notin \{0, 1, -1\}$. -/
noncomputable def boundStatePeakFrequency (g γ : ℝ) : ℝ :=
  boundModeGap g γ

theorem boundStatePeakFrequency_def (g γ : ℝ) :
    boundStatePeakFrequency g γ = boundModeGap g γ := by
  unfold boundStatePeakFrequency; exact (zero_add _).symm.trans (zero_add _)

theorem spinonContinuumUpperEdge_lt_boundStatePeakFrequency {g γ : ℝ} (hg : 0 < g)
    (hsin_ne : Real.sin (Real.pi * γ) ≠ 0)
    (hsin_lt : |Real.sin (Real.pi * γ)| < 1) :
    spinonContinuumUpperEdge g < boundStatePeakFrequency g γ := by
  rw [spinonContinuumUpperEdge_def, boundStatePeakFrequency_def, boundModeGap_def]
  have habs_pos : 0 < |Real.sin (Real.pi * γ)| := abs_pos.mpr hsin_ne
  rw [lt_div_iff₀ habs_pos]
  have h2pg : 0 < 2 * Real.pi * g := by positivity
  nlinarith

end Papers.arxiv_2508_19334
