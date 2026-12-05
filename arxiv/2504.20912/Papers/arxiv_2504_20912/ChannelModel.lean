module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe,
   Ali Ghrayeb, "On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated
   Sensing and Communication Network", arXiv:2504.20912 (v1), https://arxiv.org/abs/2504.20912.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# System and Channel Models for RIS-Assisted Full-Duplex ISAC

Formalizes Section II-A of Elmehdi Illi, Ahmad Bazzi, Marwa Qaraqe, and Ali Ghrayeb,
*On the Secrecy-Sensing Optimization of RIS-assisted Full-Duplex Integrated Sensing and
Communication Network* (`arXiv:2504.20912v1`).

## Main declarations

- `Papers.«arxiv-2504.20912».ulaSteering`, `Papers.«arxiv-2504.20912».risSteering`:
  uniform linear array steering vector and two-dimensional RIS Kronecker array response.
- `Papers.«arxiv-2504.20912».losOuterMatrix`, `Papers.«arxiv-2504.20912».risNodeLoS`,
  `Papers.«arxiv-2504.20912».ricianChannel`:
  rank-one line-of-sight channel matrices/vectors and Rician K-factor channel combination.
- `Papers.«arxiv-2504.20912».risPhaseMatrix`, `Papers.«arxiv-2504.20912».IsUnitModulusPhase`:
  diagonal RIS reflection matrix $\mathbf{\Phi} = \mathrm{diag}(\mathbf{q})$ and unit-modulus
  phase-shift constraint $|[\mathbf{\Phi}]_{n,n}| = 1$.
- `Papers.«arxiv-2504.20912».risPathLoss`, `Papers.«arxiv-2504.20912».dlCascadedChannel`,
  `Papers.«arxiv-2504.20912».ulCascadedChannel`, `Papers.«arxiv-2504.20912».siDirectChannel`,
  `Papers.«arxiv-2504.20912».siChannel`, `Papers.«arxiv-2504.20912».echoPathLoss`,
  `Papers.«arxiv-2504.20912».targetEchoChannel`, `Papers.«arxiv-2504.20912».totalEchoChannel`:
  free-space and radar two-way path-loss coefficients, cascaded RIS channels, full-duplex
  self-interference channel, and monostatic target echo channel matrices.
- `Papers.«arxiv-2504.20912».txSignalCov`, `Papers.«arxiv-2504.20912».outerCol`,
  `Papers.«arxiv-2504.20912».outerRow`, `Papers.«arxiv-2504.20912».hermQuadForm`:
  transmit signal covariance $\mathbf{C}_s = \mathbf{C}_z + \sum_j \mathbf{W}_j$, Hermitian
  rank-one channel outer products, and Hermitian quadratic forms.

## Source correspondence

- `Paper_VF.tex` `\label{rxsig1}`–`\label{A}` (lines 329–445): `dlReceivedSignal`,
  `dlCascadedChannel`, `risPathLoss`, `ricianChannel`, `losOuterMatrix`, `risNodeLoS`,
  `risSteering`, `ulaSteering`, `risPhaseMatrix`, `IsUnitModulusPhase`.
- `Paper_VF.tex` `\label{snruj}`–`\label{rhoo}` (lines 480–598): `outerRow`, `outerCol`,
  `ulReceivedSignalBs`, `ulCascadedChannel`, `siDirectChannel`, `siChannel`, `echoPathLoss`,
  `targetEchoChannel`, `totalEchoChannel`.
- `Paper_VF.tex` `\label{Cs}` (lines 702–704): `txSignalCov`.
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_20912

/-! ### Array Steering Vectors and Rician Channel Components -/

/-- Complex unit-modulus exponential $e^{i\theta}$ for a real phase angle
$\theta \in \mathbb{R}$. -/
noncomputable def unitPhase (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

lemma unitPhase_def (θ : ℝ) : unitPhase θ = Complex.exp (θ * Complex.I) := by
  rfl

@[simp]
lemma norm_unitPhase (θ : ℝ) : ‖unitPhase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

@[simp]
lemma star_unitPhase (θ : ℝ) : star (unitPhase θ) = Complex.exp ((-θ : ℝ) * Complex.I) := by
  rw [unitPhase_def, Complex.star_def, ← Complex.exp_conj]
  simp

@[simp]
lemma unitPhase_zero : unitPhase 0 = 1 := by
  simp [unitPhase_def]

/-- Uniform linear array (ULA) steering vector $\mathbf{a}(\theta, \varphi, \Delta, M) \in
\mathbb{C}^M$ with $m$-th entry $\exp(-i 2\pi \Delta m \cos(\theta)\sin(\varphi) / \lambda)$. -/
noncomputable def ulaSteering (θ φ Δ wavelength : ℝ) (M : ℕ) : Fin M → ℂ :=
  fun m ↦ unitPhase (-(2 * Real.pi * Δ * (m : ℝ) * Real.cos θ * Real.sin φ / wavelength))

lemma ulaSteering_def (θ φ Δ wavelength : ℝ) (M : ℕ) (m : Fin M) :
    ulaSteering θ φ Δ wavelength M m =
      unitPhase (-(2 * Real.pi * Δ * (m : ℝ) * Real.cos θ * Real.sin φ / wavelength)) := by
  rfl

@[simp]
lemma ulaSteering_apply (θ φ Δ wavelength : ℝ) (M : ℕ) (m : Fin M) :
    ulaSteering θ φ Δ wavelength M m =
      unitPhase (-(2 * Real.pi * Δ * (m : ℝ) * Real.cos θ * Real.sin φ / wavelength)) := by
  rfl

/-- Every entry of `ulaSteering` has unit modulus. -/
lemma norm_ulaSteering_apply (θ φ Δ wavelength : ℝ) (M : ℕ) (m : Fin M) :
    ‖ulaSteering θ φ Δ wavelength M m‖ = 1 :=
  norm_unitPhase _

/-- The initial reference antenna element ($m = 0$) of `ulaSteering` has unit response $1$. -/
lemma ulaSteering_zero (θ φ Δ wavelength : ℝ) (M : ℕ) [NeZero M] :
    ulaSteering θ φ Δ wavelength (M := M) 0 = 1 := by
  simp

/-- Planar RIS steering vector $\mathbf{a}_R(\theta, \varphi) =
\mathbf{a}(0, \theta, \Delta_r, N_V) \otimes \mathbf{a}(\theta, \varphi, \Delta_r, N_H)$ indexed
over the Cartesian grid $\mathrm{Fin}\,N_V \times \mathrm{Fin}\,N_H$. -/
noncomputable def risSteering (θ φ Δr wavelength : ℝ) (NV NH : ℕ) :
    Fin NV × Fin NH → ℂ :=
  fun p ↦ ulaSteering 0 θ Δr wavelength NV p.1 * ulaSteering θ φ Δr wavelength NH p.2

lemma risSteering_def (θ φ Δr wavelength : ℝ) (NV NH : ℕ) (p : Fin NV × Fin NH) :
    risSteering θ φ Δr wavelength NV NH p =
      ulaSteering 0 θ Δr wavelength NV p.1 * ulaSteering θ φ Δr wavelength NH p.2 := by
  rfl

@[simp]
lemma risSteering_apply (θ φ Δr wavelength : ℝ) (NV NH : ℕ) (v : Fin NV) (h : Fin NH) :
    risSteering θ φ Δr wavelength NV NH (v, h) =
      ulaSteering 0 θ Δr wavelength NV v * ulaSteering θ φ Δr wavelength NH h := by
  rfl

/-- `risSteering` as a `1 × (Fin NV × Fin NH)` row matrix equals the Kronecker product of the
vertical and horizontal `1 × N` steering row matrices. -/
theorem row_risSteering_eq_kronecker (θ φ Δr wavelength : ℝ) (NV NH : ℕ) :
    Matrix.replicateRow (Fin 1) (risSteering θ φ Δr wavelength NV NH) =
      Matrix.reindex (Equiv.uniqueProd (Fin 1) (Fin 1)) (Equiv.refl _)
        (Matrix.kroneckerMap (· * ·)
          (Matrix.replicateRow (Fin 1) (ulaSteering 0 θ Δr wavelength NV))
          (Matrix.replicateRow (Fin 1) (ulaSteering θ φ Δr wavelength NH))) := by
  ext i ⟨v, h⟩
  simp [risSteering_def]

/-- Every entry of `risSteering` has unit modulus. -/
lemma norm_risSteering_apply (θ φ Δr wavelength : ℝ) (NV NH : ℕ) (p : Fin NV × Fin NH) :
    ‖risSteering θ φ Δr wavelength NV NH p‖ = 1 := by
  rw [risSteering_def, norm_mul, norm_ulaSteering_apply, norm_ulaSteering_apply, mul_one]

/-- Rank-one outer-product line-of-sight channel matrix $\mathbf{a}_1 \mathbf{a}_2^T$ formed from
two array steering vectors (modeling $\mathbf{H}_{BR}^{(\mathrm{LoS})}$ and
$\mathbf{H}_{RB}^{(\mathrm{LoS})}$ in equations `\label{Hbrlos}` and line 516). -/
def losOuterMatrix {ι₁ ι₂ : Type*} (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ) : Matrix ι₁ ι₂ ℂ :=
  Matrix.vecMulVec a₁ a₂

lemma losOuterMatrix_def {ι₁ ι₂ : Type*} (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ) :
    losOuterMatrix a₁ a₂ = Matrix.vecMulVec a₁ a₂ := by
  rfl

@[simp]
lemma losOuterMatrix_apply {ι₁ ι₂ : Type*} (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ) (i : ι₁) (j : ι₂) :
    losOuterMatrix a₁ a₂ i j = a₁ i * a₂ j := by
  exact Matrix.vecMulVec_apply a₁ a₂ i j

/-- Every line-of-sight outer-product matrix $\mathbf{a}_1 \mathbf{a}_2^T$ has rank at most $1$. -/
theorem rank_losOuterMatrix_le_one {ι₁ ι₂ : Type*} [Fintype ι₂]
    (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ) :
    (losOuterMatrix a₁ a₂).rank ≤ 1 := by
  exact Matrix.rank_vecMulVec_le a₁ a₂

/-- Line-of-sight RIS-to-node channel vector $\mathbf{h}_{RZ}^{(\mathrm{LoS})} =
\mathbf{a}_R(\theta_{RZ}, \varphi_{RZ})$. -/
noncomputable def risNodeLoS (θRZ φRZ Δr wavelength : ℝ) (NV NH : ℕ) :
    Fin NV × Fin NH → ℂ :=
  risSteering θRZ φRZ Δr wavelength NV NH

@[simp]
lemma risNodeLoS_apply (θRZ φRZ Δr wavelength : ℝ) (NV NH : ℕ) (p : Fin NV × Fin NH) :
    risNodeLoS θRZ φRZ Δr wavelength NV NH p = risSteering θRZ φRZ Δr wavelength NV NH p := by
  rfl

/-- Rician fading combination $\sqrt{\frac{\kappa}{\kappa + 1}} X_{\mathrm{LoS}} +
\sqrt{\frac{1}{\kappa + 1}} X_{\mathrm{NLoS}}$ on any complex vector/matrix module. -/
noncomputable def ricianChannel {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (κ : ℝ) (xLoS xNLoS : E) : E :=
  (Real.sqrt (κ / (κ + 1)) : ℂ) • xLoS + (Real.sqrt (1 / (κ + 1)) : ℂ) • xNLoS

lemma ricianChannel_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (κ : ℝ) (xLoS xNLoS : E) :
    ricianChannel κ xLoS xNLoS =
      (Real.sqrt (κ / (κ + 1)) : ℂ) • xLoS + (Real.sqrt (1 / (κ + 1)) : ℂ) • xNLoS := by
  rfl

/-- For non-negative Rician K-factor $\kappa \ge 0$, the squared LoS and NLoS power weights sum to
unity: $(\sqrt{\kappa/(\kappa+1)})^2 + (\sqrt{1/(\kappa+1)})^2 = 1$. -/
theorem ricianChannel_weights_sq_sum {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.sqrt (κ / (κ + 1)) ^ 2 + Real.sqrt (1 / (κ + 1)) ^ 2 = 1 := by
  have hden : 0 < κ + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hκ hden.le), Real.sq_sqrt (div_nonneg zero_le_one hden.le)]
  field_simp

/-- At $\kappa = 0$ (Rayleigh fading), `ricianChannel` reduces to the pure NLoS component. -/
@[simp]
theorem ricianChannel_zero {E : Type*} [AddCommMonoid E] [Module ℂ E] (xLoS xNLoS : E) :
    ricianChannel 0 xLoS xNLoS = xNLoS := by
  simp [ricianChannel_def]

/-! ### RIS Phase-Shift Matrix and Cascaded Channels -/

/-- Diagonal RIS reflection matrix $\mathbf{\Phi} = \mathrm{diag}(\mathbf{q}) \in
\mathbb{C}^{N \times N}$ associated with a reflection vector $\mathbf{q} \in \mathbb{C}^N$. -/
def risPhaseMatrix {ιR : Type*} [DecidableEq ιR] (q : ιR → ℂ) : Matrix ιR ιR ℂ :=
  Matrix.diagonal q

lemma risPhaseMatrix_def {ιR : Type*} [DecidableEq ιR] (q : ιR → ℂ) :
    risPhaseMatrix q = Matrix.diagonal q := by
  rfl

@[simp]
lemma risPhaseMatrix_apply_same {ιR : Type*} [DecidableEq ιR] (q : ιR → ℂ) (n : ιR) :
    risPhaseMatrix q n n = q n := by
  exact Matrix.diagonal_apply_eq q n

@[simp]
lemma risPhaseMatrix_apply_ne {ιR : Type*} [DecidableEq ιR] (q : ιR → ℂ) {m n : ιR} (h : m ≠ n) :
    risPhaseMatrix q m n = 0 := by
  exact Matrix.diagonal_apply_ne q h

/-- Unit-modulus RIS phase-shift constraint (C7): $|q_n| = 1$ for every reflecting element $n$. -/
def IsUnitModulusPhase {ιR : Type*} (q : ιR → ℂ) : Prop :=
  ∀ n : ιR, ‖q n‖ = 1

@[simp]
lemma isUnitModulusPhase_iff {ιR : Type*} {q : ιR → ℂ} :
    IsUnitModulusPhase q ↔ ∀ n : ιR, ‖q n‖ = 1 := by
  rfl

/-- Any phase vector parameterized by real phase shifts $q_n = e^{i\theta_n}$ satisfies
`IsUnitModulusPhase`. -/
theorem isUnitModulusPhase_unitPhase {ιR : Type*} (θ : ιR → ℝ) :
    IsUnitModulusPhase (fun n ↦ unitPhase (θ n)) :=
  fun n ↦ norm_unitPhase (θ n)

/-- Under `IsUnitModulusPhase q`, the diagonal RIS matrix
$\mathbf{\Phi} = \mathrm{diag}(\mathbf{q})$ is unitary
($\mathbf{\Phi}^H \mathbf{\Phi} = \mathbf{I}$). -/
theorem conjTranspose_mul_risPhaseMatrix_of_unitModulus {ιR : Type*} [Fintype ιR] [DecidableEq ιR]
    {q : ιR → ℂ} (hq : IsUnitModulusPhase q) :
    (risPhaseMatrix q)ᴴ * risPhaseMatrix q = 1 := by
  ext m n
  rw [risPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases hmn : m = n
  · subst hmn
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    rw [RCLike.star_def, Complex.conj_mul', hq m]
    norm_num
  · simp [hmn]

/-- Free-space cascaded RIS path-loss attenuation
$\mathcal{L}_{BRZ} = \frac{G_{T,B} G_{R,Z} \Delta_r^4}{d_{BR}^2 d_{RZ}^2 (4\pi)^2}$. -/
noncomputable def risPathLoss (GT GR Δr d₁ d₂ : ℝ) : ℝ :=
  GT * GR * Δr ^ 4 / (d₁ ^ 2 * d₂ ^ 2 * (4 * Real.pi) ^ 2)

lemma risPathLoss_def (GT GR Δr d₁ d₂ : ℝ) :
    risPathLoss GT GR Δr d₁ d₂ = GT * GR * Δr ^ 4 / (d₁ ^ 2 * d₂ ^ 2 * (4 * Real.pi) ^ 2) := by
  rfl

/-- `risPathLoss` is strictly positive when antenna gains, element size, and link distances are
strictly positive. -/
theorem risPathLoss_pos {GT GR Δr d₁ d₂ : ℝ}
    (hGT : 0 < GT) (hGR : 0 < GR) (hΔr : 0 < Δr) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    0 < risPathLoss GT GR Δr d₁ d₂ := by
  rw [risPathLoss_def]
  positivity

/-- Cascaded BS-to-node downlink channel vector (represented as a coordinate vector in
$\mathbb{C}^{N_t}$ matching the row vector $\mathbf{h}_{BZ} = \sqrt{\mathcal{L}_{BRZ}}
\mathbf{h}_{RZ} \mathbf{\Phi} \mathbf{H}_{BR} \in \mathbb{C}^{1 \times N_t}$):
$(\mathbf{h}_{BZ})_m = \sqrt{\mathcal{L}_{BRZ}} \sum_n h_{RZ,n} q_n [\mathbf{H}_{BR}]_{n,m}$. -/
noncomputable def dlCascadedChannel {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) : ιT → ℂ :=
  (Real.sqrt LBRZ : ℂ) • Matrix.vecMul hRZ (risPhaseMatrix q * HBR)

lemma dlCascadedChannel_def {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) :
    dlCascadedChannel LBRZ hRZ q HBR =
      (Real.sqrt LBRZ : ℂ) • Matrix.vecMul hRZ (risPhaseMatrix q * HBR) := by
  rfl

@[simp]
lemma dlCascadedChannel_apply {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (LBRZ : ℝ) (hRZ : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) (m : ιT) :
    dlCascadedChannel LBRZ hRZ q HBR m =
      (Real.sqrt LBRZ : ℂ) * ∑ n : ιR, hRZ n * (q n * HBR n m) := by
  simp [dlCascadedChannel_def, risPhaseMatrix_def, Matrix.vecMul, dotProduct]

/-- Cascaded uplink user-to-BS channel column vector
$\mathbf{h}_{V_k B} = \sqrt{\mathcal{L}_{V_k RB}} \mathbf{H}_{RB} \mathbf{\Phi} \mathbf{h}_{V_k R}
\in \mathbb{C}^{N_r}$. -/
noncomputable def ulCascadedChannel {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hVkR : ιR → ℂ) : ιRx → ℂ :=
  (Real.sqrt LVkRB : ℂ) • Matrix.mulVec (HRB * risPhaseMatrix q) hVkR

lemma ulCascadedChannel_def {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hVkR : ιR → ℂ) :
    ulCascadedChannel LVkRB HRB q hVkR =
      (Real.sqrt LVkRB : ℂ) • Matrix.mulVec (HRB * risPhaseMatrix q) hVkR := by
  rfl

@[simp]
lemma ulCascadedChannel_apply {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (LVkRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hVkR : ιR → ℂ) (r : ιRx) :
    ulCascadedChannel LVkRB HRB q hVkR r =
      (Real.sqrt LVkRB : ℂ) * ∑ n : ιR, HRB r n * q n * hVkR n := by
  simp [ulCascadedChannel_def, risPhaseMatrix_def, Matrix.mulVec, dotProduct, mul_assoc]

/-- Direct-loop self-interference matrix $\mathbf{H}_{BB}^{(\mathrm{DL})} \in
\mathbb{C}^{N_r \times N_t}$ with $(m, n)$-th entry
$\exp(-i 2\pi \Delta_a m n \sin(\varphi_0) / \lambda)$. -/
noncomputable def siDirectChannel (Δa φ₀ wavelength : ℝ) (Nr Nt : ℕ) :
    Matrix (Fin Nr) (Fin Nt) ℂ :=
  Matrix.of fun m n ↦
    unitPhase (-(2 * Real.pi * Δa * (m : ℝ) * (n : ℝ) * Real.sin φ₀ / wavelength))

@[simp]
lemma siDirectChannel_apply (Δa φ₀ wavelength : ℝ) (Nr Nt : ℕ) (m : Fin Nr) (n : Fin Nt) :
    siDirectChannel Δa φ₀ wavelength Nr Nt m n =
      unitPhase (-(2 * Real.pi * Δa * (m : ℝ) * (n : ℝ) * Real.sin φ₀ / wavelength)) := by
  rfl

/-- Full-duplex BS self-interference channel matrix
$\mathbf{H}_{BB} = \mathbf{H}_{BB}^{(\mathrm{DL})} + \sqrt{\mathcal{L}_{BRB}}
\mathbf{H}_{RB} \mathbf{\Phi} \mathbf{H}_{BR}$. -/
noncomputable def siChannel {ιR ιRx ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) : Matrix ιRx ιT ℂ :=
  HBBDL + (Real.sqrt LBRB : ℂ) • (HRB * risPhaseMatrix q * HBR)

lemma siChannel_def {ιR ιRx ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (HBBDL : Matrix ιRx ιT ℂ) (LBRB : ℝ) (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ)
    (HBR : Matrix ιR ιT ℂ) :
    siChannel HBBDL LBRB HRB q HBR =
      HBBDL + (Real.sqrt LBRB : ℂ) • (HRB * risPhaseMatrix q * HBR) := by
  rfl

/-- Two-way radar echo path-loss coefficient for the $l$-th target:
$\rho_l = \left(\frac{(\Delta_r \lambda)^2}{d_{BR} d_{RE_l}}\right)^2
\frac{G_{T,B} G_{R,B} \sigma_{\mathrm{RCS}}^{(l)}}{(4\pi)^5}$. -/
noncomputable def echoPathLoss (Δr wavelength dBR dREl GTB GRB σRCS : ℝ) : ℝ :=
  ((Δr * wavelength) ^ 2 / (dBR * dREl)) ^ 2 * (GTB * GRB * σRCS / (4 * Real.pi) ^ 5)

lemma echoPathLoss_def (Δr wavelength dBR dREl GTB GRB σRCS : ℝ) :
    echoPathLoss Δr wavelength dBR dREl GTB GRB σRCS =
      ((Δr * wavelength) ^ 2 / (dBR * dREl)) ^ 2 * (GTB * GRB * σRCS / (4 * Real.pi) ^ 5) := by
  rfl

/-- `echoPathLoss` is strictly positive when physical lengths, gains, and target RCS are strictly
positive. -/
theorem echoPathLoss_pos {Δr wavelength dBR dREl GTB GRB σRCS : ℝ}
    (hΔr : 0 < Δr) (hw : 0 < wavelength) (hdBR : 0 < dBR) (hdRE : 0 < dREl)
    (hGT : 0 < GTB) (hGR : 0 < GRB) (hσ : 0 < σRCS) :
    0 < echoPathLoss Δr wavelength dBR dREl GTB GRB σRCS := by
  rw [echoPathLoss_def]
  positivity

/-- Monostatic monotonic scaling of `echoPathLoss` with respect to radar cross section
$\sigma_{\mathrm{RCS}}$. -/
theorem echoPathLoss_mono_rcs (Δr wavelength dBR dREl GTB GRB : ℝ)
    (hGT : 0 ≤ GTB) (hGR : 0 ≤ GRB) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    echoPathLoss Δr wavelength dBR dREl GTB GRB σ₁ ≤
      echoPathLoss Δr wavelength dBR dREl GTB GRB σ₂ := by
  rw [echoPathLoss_def, echoPathLoss_def]
  gcongr

/-- Path-loss-normalized BS-to-target cascaded channel row vector
$\widetilde{\mathbf{h}}_{BE_l} = \mathbf{h}_{RE_l} \mathbf{\Phi} \mathbf{H}_{BR}$. -/
def normDlTargetChannel {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (hREl : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) : ιT → ℂ :=
  Matrix.vecMul hREl (risPhaseMatrix q * HBR)

lemma normDlTargetChannel_def {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (hREl : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) :
    normDlTargetChannel hREl q HBR = Matrix.vecMul hREl (risPhaseMatrix q * HBR) := by
  rfl

/-- Relation $\mathbf{h}_{BE_l} = \sqrt{\mathcal{L}_{BRE_l}} \widetilde{\mathbf{h}}_{BE_l}$ used in
Remark 4 (`\label{snrecho2}`). -/
theorem dlCascadedChannel_eq_sqrt_smul_normDlTargetChannel
    {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR]
    (LBREl : ℝ) (hREl : ιR → ℂ) (q : ιR → ℂ) (HBR : Matrix ιR ιT ℂ) :
    dlCascadedChannel LBREl hREl q HBR =
      (Real.sqrt LBREl : ℂ) • normDlTargetChannel hREl q HBR := by
  rfl

/-- Path-loss-normalized target-to-BS cascaded channel column vector
$\widetilde{\mathbf{h}}_{E_l B} = \mathbf{H}_{RB} \mathbf{\Phi} \mathbf{h}_{E_l R}$. -/
def normUlTargetChannel {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hElR : ιR → ℂ) : ιRx → ℂ :=
  Matrix.mulVec (HRB * risPhaseMatrix q) hElR

lemma normUlTargetChannel_def {ιR ιRx : Type*} [Fintype ιR] [DecidableEq ιR]
    (HRB : Matrix ιRx ιR ℂ) (q : ιR → ℂ) (hElR : ιR → ℂ) :
    normUlTargetChannel HRB q hElR = Matrix.mulVec (HRB * risPhaseMatrix q) hElR := by
  rfl

/-- Single-target two-way echo channel matrix
$\mathbf{H}_{BE_l B} = \rho_l \widetilde{\mathbf{h}}_{E_l B} \widetilde{\mathbf{h}}_{BE_l}
\in \mathbb{C}^{N_r \times N_t}$. -/
def targetEchoChannel {ιRx ιT : Type*} (ρl : ℝ) (hElB : ιRx → ℂ) (hBEl : ιT → ℂ) :
    Matrix ιRx ιT ℂ :=
  (ρl : ℂ) • Matrix.vecMulVec hElB hBEl

lemma targetEchoChannel_def {ιRx ιT : Type*} (ρl : ℝ) (hElB : ιRx → ℂ) (hBEl : ιT → ℂ) :
    targetEchoChannel ρl hElB hBEl = (ρl : ℂ) • Matrix.vecMulVec hElB hBEl := by
  rfl

@[simp]
lemma targetEchoChannel_apply {ιRx ιT : Type*} (ρl : ℝ) (hElB : ιRx → ℂ) (hBEl : ιT → ℂ)
    (r : ιRx) (t : ιT) :
    targetEchoChannel ρl hElB hBEl r t = (ρl : ℂ) * (hElB r * hBEl t) := by
  simp [targetEchoChannel_def, Matrix.vecMulVec_apply]

/-- Combined two-way target echo channel matrix
$\mathbf{H}_{BEB} = \widetilde{\mathbf{F}}_{EB} \mathrm{diag}(\boldsymbol{\rho})
\widetilde{\mathbf{F}}_{BE}$. -/
def totalEchoChannel {ιRx ιT ιE : Type*} [Fintype ιE] [DecidableEq ιE]
    (FEB : Matrix ιRx ιE ℂ) (ρ : ιE → ℝ) (FBE : Matrix ιE ιT ℂ) : Matrix ιRx ιT ℂ :=
  FEB * Matrix.diagonal (fun l ↦ (ρ l : ℂ)) * FBE

lemma totalEchoChannel_def {ιRx ιT ιE : Type*} [Fintype ιE] [DecidableEq ιE]
    (FEB : Matrix ιRx ιE ℂ) (ρ : ιE → ℝ) (FBE : Matrix ιE ιT ℂ) :
    totalEchoChannel FEB ρ FBE = FEB * Matrix.diagonal (fun l ↦ (ρ l : ℂ)) * FBE := by
  rfl

/-- Exact equivalence between the matrix-product form
$\widetilde{\mathbf{F}}_{EB}\mathrm{diag}(\boldsymbol{\rho})\widetilde{\mathbf{F}}_{BE}$ and the
sum of per-target rank-one echo channels $\sum_{l} \rho_l \widetilde{\mathbf{h}}_{E_l B}
\widetilde{\mathbf{h}}_{BE_l}$. -/
theorem totalEchoChannel_eq_sum_targetEchoChannel
    {ιRx ιT ιE : Type*} [Fintype ιE] [DecidableEq ιE]
    (FEB : Matrix ιRx ιE ℂ) (ρ : ιE → ℝ) (FBE : Matrix ιE ιT ℂ) :
    totalEchoChannel FEB ρ FBE =
      ∑ l : ιE, targetEchoChannel (ρ l) (fun r ↦ FEB r l) (fun t ↦ FBE l t) := by
  rw [totalEchoChannel_def]
  ext r t
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, targetEchoChannel_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Signal Models, Outer Products, and Hermitian Quadratic Forms -/

/-- Downlink transmit beamformed signal vector $\mathbf{s} = \mathbf{W}\mathbf{x} + \mathbf{z}$
(equation `\label{sig}`). -/
def txSignal {ιT ιDL : Type*} [Fintype ιDL]
    (W : Matrix ιT ιDL ℂ) (x : ιDL → ℂ) (z : ιT → ℂ) : ιT → ℂ :=
  Matrix.mulVec W x + z

/-- Received downlink scalar signal $y_Z = \mathbf{h}_{BZ}\mathbf{s} +
\sum_{k=1}^K \sqrt{p_k} h_{V_k Z} v_k + n_Z$ at node $Z \in \{U_j, E_l\}$
(equations `\label{rxsig1}` and `\label{rxsigeveul}`). -/
noncomputable def dlReceivedSignal {ιT ιUL : Type*} [Fintype ιT] [Fintype ιUL]
    (hBZ : ιT → ℂ) (s : ιT → ℂ) (p : ιUL → ℝ) (hVZ : ιUL → ℂ) (v : ιUL → ℂ) (nZ : ℂ) : ℂ :=
  dotProduct hBZ s + ∑ k : ιUL, (Real.sqrt (p k) : ℂ) * hVZ k * v k + nZ

/-- Received uplink vector signal at the full-duplex BS:
$\mathbf{y}_B = \sum_{k=1}^K \sqrt{p_k}\mathbf{h}_{V_k B} v_k +
\sqrt{\xi_{\mathrm{SI}}}\mathbf{H}_{BB}\mathbf{s} +
\sum_{l=1}^L \mathbf{H}_{BE_l B}\mathbf{s} + \mathbf{c} + \mathbf{n}_B$
(equation `\label{rxsigbs}`). -/
noncomputable def ulReceivedSignalBs {ιRx ιT ιUL ιE : Type*}
    [Fintype ιT] [Fintype ιUL] [Fintype ιE]
    (p : ιUL → ℝ) (hVB : ιUL → ιRx → ℂ) (v : ιUL → ℂ) (ξSI : ℝ)
    (HBB : Matrix ιRx ιT ℂ) (HBElB : ιE → Matrix ιRx ιT ℂ) (s : ιT → ℂ)
    (c nB : ιRx → ℂ) : ιRx → ℂ :=
  (∑ k : ιUL, ((Real.sqrt (p k) : ℂ) * v k) • hVB k) +
    (Real.sqrt ξSI : ℂ) • Matrix.mulVec HBB s +
    (∑ l : ιE, Matrix.mulVec (HBElB l) s) + c + nB

/-- Transmit signal covariance matrix $\mathbf{C}_s = \mathbf{C}_z + \sum_{j=1}^J \mathbf{W}_j$
(equation `\label{Cs}`). -/
def txSignalCov {ιT ιDL : Type*} [Fintype ιDL]
    (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) : Matrix ιT ιT ℂ :=
  Cz + ∑ j : ιDL, W j

lemma txSignalCov_def {ιT ιDL : Type*} [Fintype ιDL]
    (W : ιDL → Matrix ιT ιT ℂ) (Cz : Matrix ιT ιT ℂ) :
    txSignalCov W Cz = Cz + ∑ j : ιDL, W j := by
  rfl

/-- Positive semidefiniteness of $\mathbf{C}_s = \mathbf{C}_z + \sum_j \mathbf{W}_j$ when
$\mathbf{C}_z \succeq 0$ and $\mathbf{W}_j \succeq 0$ for all $j$. -/
theorem posSemidef_txSignalCov {ιT ιDL : Type*} [Fintype ιDL]
    {W : ιDL → Matrix ιT ιT ℂ} {Cz : Matrix ιT ιT ℂ}
    (hW : ∀ j, (W j).PosSemidef) (hCz : Cz.PosSemidef) :
    (txSignalCov W Cz).PosSemidef := by
  exact hCz.add (Matrix.posSemidef_sum Finset.univ fun j _ ↦ hW j)

/-- Column-vector Hermitian rank-one outer product $\mathbf{v}\mathbf{v}^H \in
\mathbb{C}^{n \times n}$ (modeling $\mathbf{W}_j = \mathbf{w}_j \mathbf{w}_j^H$ and
$\mathbf{h}_{V_k B}\mathbf{h}_{V_k B}^H$). -/
def outerCol {n : Type*} (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

lemma outerCol_def {n : Type*} (v : n → ℂ) : outerCol v = Matrix.vecMulVec v (star v) := by
  rfl

@[simp]
lemma outerCol_apply {n : Type*} (v : n → ℂ) (i j : n) :
    outerCol v i j = v i * star (v j) := by
  exact Matrix.vecMulVec_apply v (star v) i j

theorem isHermitian_outerCol {n : Type*} (v : n → ℂ) : (outerCol v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

theorem posSemidef_outerCol {n : Type*} [Finite n] (v : n → ℂ) : (outerCol v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

theorem rank_outerCol_le_one {n : Type*} [Fintype n] (v : n → ℂ) : (outerCol v).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le v (star v)

/-- If $\mathbf{v} \neq 0$, the rank-one outer product $\mathbf{v}\mathbf{v}^H$ has exact rank
$1$. -/
theorem rank_outerCol_eq_one {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    (outerCol v).rank = 1 := by
  have hle : (outerCol v).rank ≤ 1 := rank_outerCol_le_one v
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  have hne : outerCol v i i ≠ 0 := by
    rw [outerCol_apply]
    exact mul_ne_zero hi (star_ne_zero.mpr hi)
  have hpos : 0 < (outerCol v).rank := by
    classical
    by_contra h0
    push Not at h0
    have hzero : (outerCol v).rank = 0 := Nat.le_zero.mp h0
    have hlin : (outerCol v).mulVecLin = 0 := by
      have hfr : Module.finrank ℂ (LinearMap.range (outerCol v).mulVecLin) = 0 := hzero
      have hbot : LinearMap.range (outerCol v).mulVecLin = ⊥ :=
        (Submodule.finrank_eq_zero).mp hfr
      exact LinearMap.range_eq_bot.mp hbot
    have hcol : Matrix.mulVec (outerCol v) (Pi.single i 1) i = 0 := by
      change (outerCol v).mulVecLin (Pi.single i 1) i = 0
      rw [hlin]
      rfl
    rw [Matrix.mulVec_single_one] at hcol
    exact hne hcol
  omega

/-- Row-vector Hermitian rank-one outer product $\mathbf{h}^H \mathbf{h} \in
\mathbb{C}^{n \times n}$ (modeling $\mathbf{H}_{BZ} = \mathbf{h}_{BZ}^H \mathbf{h}_{BZ}$ and
$\mathbf{H}_B(\varphi_0, \theta_0) = \mathbf{h}_B^H \mathbf{h}_B$ for row vectors
$\mathbf{h} \in \mathbb{C}^{1 \times n}$): $(i, j) \mapsto \overline{h_i}\, h_j$. -/
def outerRow {n : Type*} (h : n → ℂ) : Matrix n n ℂ :=
  outerCol (star h)

lemma outerRow_def {n : Type*} (h : n → ℂ) : outerRow h = outerCol (star h) := by
  rfl

@[simp]
lemma outerRow_apply {n : Type*} (h : n → ℂ) (i j : n) :
    outerRow h i j = star (h i) * h j := by
  simp [outerRow_def]

theorem isHermitian_outerRow {n : Type*} (h : n → ℂ) : (outerRow h).IsHermitian :=
  isHermitian_outerCol (star h)

theorem posSemidef_outerRow {n : Type*} [Finite n] (h : n → ℂ) : (outerRow h).PosSemidef :=
  posSemidef_outerCol (star h)

@[simp]
lemma outerRow_smul {n : Type*} (c : ℝ) (h : n → ℂ) :
    outerRow (c • h) = (c ^ 2 : ℝ) • outerRow h := by
  ext i j
  simp only [outerRow_apply, Pi.smul_apply, Complex.real_smul, star_mul', RCLike.star_def,
    Complex.conj_ofReal, Matrix.smul_apply, Complex.ofReal_pow]
  ring

/-- Real-valued Hermitian quadratic form $\mathrm{Re}(\mathbf{x}^H \mathbf{A} \mathbf{x})$ for a
complex vector $\mathbf{x} \in \mathbb{C}^n$ and matrix $\mathbf{A} \in \mathbb{C}^{n \times n}$. -/
def hermQuadForm {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) : ℝ :=
  (dotProduct (star x) (Matrix.mulVec A x)).re

lemma hermQuadForm_def {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    hermQuadForm A x = (dotProduct (star x) (Matrix.mulVec A x)).re := by
  rfl

@[simp]
lemma hermQuadForm_zero_left {n : Type*} [Fintype n] (x : n → ℂ) :
    hermQuadForm (0 : Matrix n n ℂ) x = 0 := by
  simp [hermQuadForm_def]

@[simp]
lemma hermQuadForm_zero_right {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    hermQuadForm A (0 : n → ℂ) = 0 := by
  simp [hermQuadForm_def]

@[simp]
lemma hermQuadForm_add_left {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (x : n → ℂ) :
    hermQuadForm (A + B) x = hermQuadForm A x + hermQuadForm B x := by
  simp [hermQuadForm_def, Matrix.add_mulVec, dotProduct_add]

@[simp]
lemma hermQuadForm_smul_left {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℂ) (x : n → ℂ) :
    hermQuadForm (c • A) x = c * hermQuadForm A x := by
  have hc : (c : ℝ) • A = (c : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hermQuadForm_def, hermQuadForm_def, hc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- Non-negativity of `hermQuadForm` for positive semidefinite matrices. -/
theorem hermQuadForm_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (x : n → ℂ) :
    0 ≤ hermQuadForm A x := by
  have h := hA.dotProduct_mulVec_nonneg x
  rw [Complex.nonneg_iff] at h
  exact h.1

/-- Strict positivity of `hermQuadForm` for positive definite matrices at nonzero vectors. -/
theorem hermQuadForm_pos_of_posDef {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {x : n → ℂ} (hx : x ≠ 0) :
    0 < hermQuadForm A x := by
  have h := hA.dotProduct_mulVec_pos hx
  rw [Complex.pos_iff] at h
  exact h.1

/-- Trace-to-quadratic-form identity $\mathrm{Re}\,\mathrm{Tr}[(\mathbf{v}\mathbf{v}^H)\mathbf{A}]
= \mathrm{Re}(\mathbf{v}^H \mathbf{A} \mathbf{v})$. -/
theorem hermTraceInner_outerCol_left {n : Type*} [Fintype n] (v : n → ℂ) (A : Matrix n n ℂ) :
    Matrix.hermTraceInner (outerCol v) A = hermQuadForm A v := by
  rw [Matrix.hermTraceInner_def, hermQuadForm_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerCol_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Row-vector trace identity $\mathrm{Re}\,\mathrm{Tr}[(\mathbf{h}^H\mathbf{h})\mathbf{C}] =
\mathrm{Re}(\mathbf{h} \mathbf{C} \mathbf{h}^H)$, matching equations `\label{snruj}`,
`\label{snrevedl}`, `\label{snreveul}`, `\label{beampattern}`, and `\label{beampattern2}`. -/
theorem hermTraceInner_outerRow_left {n : Type*} [Fintype n] (h : n → ℂ) (C : Matrix n n ℂ) :
    Matrix.hermTraceInner (outerRow h) C = (dotProduct h (Matrix.mulVec C (star h))).re := by
  rw [outerRow_def, hermTraceInner_outerCol_left, hermQuadForm_def, star_star]

/-- Quadratic form of a rank-one column outer product:
$\mathbf{x}^H (\mathbf{v}\mathbf{v}^H) \mathbf{x} = |\mathbf{x}^H \mathbf{v}|^2$. -/
theorem hermQuadForm_outerCol {n : Type*} [Fintype n] (v x : n → ℂ) :
    hermQuadForm (outerCol v) x = ‖dotProduct (star x) v‖ ^ 2 := by
  rw [hermQuadForm_def]
  have hmul : dotProduct (star x) (Matrix.mulVec (outerCol v) x) =
      dotProduct (star x) v * star (dotProduct (star x) v) := by
    calc
      dotProduct (star x) (Matrix.mulVec (outerCol v) x)
          = ∑ i, star (x i) * ∑ j, v i * star (v j) * x j := by
              simp [dotProduct, Matrix.mulVec]
      _ = ∑ i, (star (x i) * v i) * ∑ j, star (v j) * x j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i, star (x i) * v i) * ∑ j, star (v j) * x j := by
            rw [← Finset.sum_mul]
      _ = dotProduct (star x) v * star (dotProduct (star x) v) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hmul, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Conjugate-transpose quadratic-form identity
$\mathbf{x}^H (\mathbf{H} \mathbf{C} \mathbf{H}^H) \mathbf{x} =
(\mathbf{H}^H \mathbf{x})^H \mathbf{C} (\mathbf{H}^H \mathbf{x})$. -/
theorem hermQuadForm_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℂ) (C : Matrix n n ℂ) (x : m → ℂ) :
    hermQuadForm (H * C * Hᴴ) x = hermQuadForm C (Matrix.mulVec Hᴴ x) := by
  rw [hermQuadForm_def, hermQuadForm_def]
  congr 1
  have h1 : (H * C * Hᴴ) *ᵥ x = H *ᵥ (C *ᵥ (Hᴴ *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : star x ᵥ* H = star (Hᴴ *ᵥ x) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [h1, Matrix.dotProduct_mulVec, h2]

/-- Congruence preserves positive semidefiniteness: if $\mathbf{C} \succeq 0$, then
$\mathbf{H}\mathbf{C}\mathbf{H}^H \succeq 0$. -/
theorem posSemidef_mul_conjTranspose {m n : Type*} [Finite m] [Fintype n]
    (H : Matrix m n ℂ) {C : Matrix n n ℂ} (hC : C.PosSemidef) :
    (H * C * Hᴴ).PosSemidef := by
  have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hC Hᴴ
  simpa using h

end Papers.arxiv_2504_20912
