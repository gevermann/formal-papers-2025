module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03343.SpectralContinuous
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

/-!
# Discrete Spectral Isovelocity Helmholtz Operators via DFT, DST-I, and DCT-II

This module formalizes the discrete spectral Helmholtz operators $\hat{L}_j$, their bounded
inverses $\hat{L}_j^{-1}$ on finite-dimensional complex Euclidean spaces via unitary DFT, DST-I,
and DCT-II transforms, exact commutation with equidistant grid sampling of resolved eigenmodes,
and uniform operator-norm bounds for `euclideanDiagOp` and `dstIsovelInv` used in discrete
convergence proofs (`paper.tex`, Section 3 Eqs. (9)–(10b),
Subsection 3.1 Eqs. (13)–(15), and Subsection 4.3). All proofs use only standard Lean axioms.

## Main declarations (`namespace Papers.«arxiv-2511.03343»`)

* **Finite diagonal multipliers and unitary equivalences**:
  `Papers.«arxiv-2511.03343».euclideanDiagOp`, `Papers.«arxiv-2511.03343».euclideanDiagOp_def`,
  `Papers.«arxiv-2511.03343».euclideanDiagOp_apply`,
  `Papers.«arxiv-2511.03343».euclideanDiagOp_comp`,
  `Papers.«arxiv-2511.03343».euclideanDiagOp_one`,
  `Papers.«arxiv-2511.03343».norm_euclideanDiagOp_le`,
  `Papers.«arxiv-2511.03343».unitaryMatrixToEuclideanEquiv`,
  `Papers.«arxiv-2511.03343».unitaryMatrixToEuclideanEquiv_apply`,
  `Papers.«arxiv-2511.03343».unitaryMatrixToEuclideanEquiv_symm_apply`.
* **Discrete periodic DFT operators and grid sampling** (Section 3, Eqs. (9)–(10b),
  `\label{eq:inverse_isovel}`; Subsection 3.1):
  `Papers.«arxiv-2511.03343».centeredFreq`, `Papers.«arxiv-2511.03343».centeredFreq_def`,
  `Papers.«arxiv-2511.03343».centeredFreq_zero`, `Papers.«arxiv-2511.03343».centeredFreq_bounds`,
  `Papers.«arxiv-2511.03343».centeredFreq_coe_eq`, `Papers.«arxiv-2511.03343».dftIsovelOp`,
  `Papers.«arxiv-2511.03343».dftIsovelOp_def`, `Papers.«arxiv-2511.03343».dftIsovelInv`,
  `Papers.«arxiv-2511.03343».dftIsovelInv_def`, `Papers.«arxiv-2511.03343».dftIsovelInvVec`,
  `Papers.«arxiv-2511.03343».dftIsovelInvVec_def`,
  `Papers.«arxiv-2511.03343».dftIsovelInvVec_apply`,
  `Papers.«arxiv-2511.03343».dftIsovelInv_eq_dft`,
  `Papers.«arxiv-2511.03343».dftIsovelOp_comp_inv`,
  `Papers.«arxiv-2511.03343».dftIsovelInv_comp_op`,
  `Papers.«arxiv-2511.03343».periodicGridPoint`, `Papers.«arxiv-2511.03343».periodicGridPoint_def`,
  `Papers.«arxiv-2511.03343».periodicSample`, `Papers.«arxiv-2511.03343».periodicSample_def`,
  `Papers.«arxiv-2511.03343».periodicSample_apply`,
  `Papers.«arxiv-2511.03343».periodicSample_periodicModeFun`,
  `Papers.«arxiv-2511.03343».dftIsovelOp_periodicSample_eq_helmholtz`.
* **Discrete Dirichlet DST-I operators, grid sampling, and norm bounds** (Subsection 3.1,
  Eqs. (13)–(14); Subsection 4.3 `Coarse Grid Propagation`):
  `Papers.«arxiv-2511.03343».dstOneMatrixC`, `Papers.«arxiv-2511.03343».dstOneMatrixC_def`,
  `Papers.«arxiv-2511.03343».dstOneMatrixC_apply`,
  `Papers.«arxiv-2511.03343».isSymm_dstOneMatrixC`,
  `Papers.«arxiv-2511.03343».dstOneMatrixC_conjTranspose`,
  `Papers.«arxiv-2511.03343».dstOneMatrixC_mul_self`,
  `Papers.«arxiv-2511.03343».dstOneMatrixC_mem_unitaryGroup`,
  `Papers.«arxiv-2511.03343».dstOneUnitary`, `Papers.«arxiv-2511.03343».dstOneUnitary_def`,
  `Papers.«arxiv-2511.03343».dstOneUnitary_apply`,
  `Papers.«arxiv-2511.03343».dstOneUnitary_symm_apply`,
  `Papers.«arxiv-2511.03343».dstIsovelOp`, `Papers.«arxiv-2511.03343».dstIsovelOp_def`,
  `Papers.«arxiv-2511.03343».dstIsovelInv`, `Papers.«arxiv-2511.03343».dstIsovelInv_def`,
  `Papers.«arxiv-2511.03343».dstIsovelOp_comp_inv`,
  `Papers.«arxiv-2511.03343».dstIsovelInv_comp_op`,
  `Papers.«arxiv-2511.03343».norm_dstIsovelInv_le_of_re_nonpos`,
  `Papers.«arxiv-2511.03343».norm_dstIsovelInv_le_of_im_ne_zero`,
  `Papers.«arxiv-2511.03343».dirichletGridPoint`,
  `Papers.«arxiv-2511.03343».dirichletGridPoint_def`,
  `Papers.«arxiv-2511.03343».dirichletGridPoint_mem_Ioo`,
  `Papers.«arxiv-2511.03343».dirichletSample`, `Papers.«arxiv-2511.03343».dirichletSample_def`,
  `Papers.«arxiv-2511.03343».dirichletSample_apply`,
  `Papers.«arxiv-2511.03343».dirichletSample_dirichletSineModeFun`,
  `Papers.«arxiv-2511.03343».dstOneUnitary_dirichletSample_mode`,
  `Papers.«arxiv-2511.03343».dstIsovelOp_dirichletSample_mode`,
  `Papers.«arxiv-2511.03343».dstIsovelOp_dirichletSample_eq_helmholtz`,
  `Papers.«arxiv-2511.03343».dstIsovelInv_dirichletSample_mode`.
* **Discrete Neumann DCT-II operators and cell-centered grid sampling** (Subsection 3.1,
  Eq. (15)):
  `Papers.«arxiv-2511.03343».dctTwoMatrixC`, `Papers.«arxiv-2511.03343».dctTwoMatrixC_def`,
  `Papers.«arxiv-2511.03343».dctTwoMatrixC_apply`,
  `Papers.«arxiv-2511.03343».dctTwoMatrixC_conjTranspose`,
  `Papers.«arxiv-2511.03343».dctTwoMatrixC_conjTranspose_mul_self`,
  `Papers.«arxiv-2511.03343».dctTwoMatrixC_mul_conjTranspose`,
  `Papers.«arxiv-2511.03343».dctTwoMatrixC_mem_unitaryGroup`,
  `Papers.«arxiv-2511.03343».dctTwoUnitary`, `Papers.«arxiv-2511.03343».dctTwoUnitary_def`,
  `Papers.«arxiv-2511.03343».dctTwoUnitary_apply`,
  `Papers.«arxiv-2511.03343».dctTwoUnitary_symm_apply`,
  `Papers.«arxiv-2511.03343».dctIsovelOp`, `Papers.«arxiv-2511.03343».dctIsovelOp_def`,
  `Papers.«arxiv-2511.03343».dctIsovelInv`, `Papers.«arxiv-2511.03343».dctIsovelInv_def`,
  `Papers.«arxiv-2511.03343».dctIsovelOp_comp_inv`,
  `Papers.«arxiv-2511.03343».dctIsovelInv_comp_op`,
  `Papers.«arxiv-2511.03343».neumannGridPoint`, `Papers.«arxiv-2511.03343».neumannGridPoint_def`,
  `Papers.«arxiv-2511.03343».neumannSample`, `Papers.«arxiv-2511.03343».neumannSample_def`,
  `Papers.«arxiv-2511.03343».neumannSample_apply`,
  `Papers.«arxiv-2511.03343».neumannSample_neumannCosineModeFun`,
  `Papers.«arxiv-2511.03343».dctTwoUnitary_symm_neumannSample_mode`,
  `Papers.«arxiv-2511.03343».dctIsovelOp_neumannSample_eq_helmholtz`.

## Source correspondence & errata (`arXiv:2511.03343v1`)

Corresponds to `paper.tex`:
* Section 3, Eqs. (9)–(10b) (`\label{eq:inverse_isovel}`): discrete Fourier realization of
  $\hat{L}_j$ and $\hat{L}_j^{-1}$ (`dftIsovelOp`, `dftIsovelInv`, `dftIsovelInvVec`,
  `dftIsovelInv_eq_dft`). In `paper.tex`, Eqs. (9)–(10b) omit $\tilde{b}_j$; we include `bTilde`
  in `dftIsovelOp`, `dftIsovelInv`, and `dftIsovelInvVec`.
* Subsection 3.1, Eqs. (13)–(15) (`Boundary Conditions`): periodic, homogeneous Dirichlet
  (DST-I: `dstOneMatrixC`, `dstOneUnitary`, `dstIsovelOp`, `dstIsovelInv`), and homogeneous
  Neumann (DCT-II: `dctTwoMatrixC`, `dctTwoUnitary`, `dctIsovelOp`, `dctIsovelInv`) boundary
  conditions.
* Subsection 4.3 (`Coarse Grid Propagation`): discrete spectral Helmholtz inverse stability bounds
  (`norm_euclideanDiagOp_le`, `norm_dstIsovelInv_le_of_re_nonpos`,
  `norm_dstIsovelInv_le_of_im_ne_zero`).
-/

public section

namespace Papers.arxiv_2511_03343

open scoped BigOperators InnerProductSpace ComplexConjugate Real ZMod Matrix

/-! ### 1. Finite Diagonal Multipliers and Unitary Equivalences -/

section FiniteDiagAndUnitary

/-- Coordinatewise diagonal multiplier on `EuclideanSpace ℂ ι` for a finite index type `ι`. -/
noncomputable def euclideanDiagOp {ι : Type*} [Fintype ι] (μ : ι → ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ μ i * v i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }

/-- Definitional unfolding of `euclideanDiagOp`. -/
theorem euclideanDiagOp_def {ι : Type*} [Fintype ι] (μ : ι → ℂ) (v : EuclideanSpace ℂ ι) :
    euclideanDiagOp μ v = WithLp.toLp 2 fun i ↦ μ i * v i := by rfl

/-- Coordinate evaluation of `euclideanDiagOp`. -/
@[simp, grind =]
theorem euclideanDiagOp_apply {ι : Type*} [Fintype ι] (μ : ι → ℂ)
    (v : EuclideanSpace ℂ ι) (i : ι) : euclideanDiagOp μ v i = μ i * v i := by rfl

/-- Composition of finite-dimensional diagonal multipliers multiplies symbols pointwise. -/
theorem euclideanDiagOp_comp {ι : Type*} [Fintype ι] (μ ν : ι → ℂ) :
    (euclideanDiagOp μ).comp (euclideanDiagOp ν) = euclideanDiagOp (fun i ↦ μ i * ν i) := by
  ext v i; simp [mul_assoc]

/-- The diagonal multiplier with constant symbol `1` is the identity operator. -/
@[simp]
theorem euclideanDiagOp_one {ι : Type*} [Fintype ι] :
    euclideanDiagOp (fun _ : ι ↦ (1 : ℂ)) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext v i; simp

/-- Operator-norm bound for `euclideanDiagOp μ` when every symbol entry satisfies `‖μ i‖ ≤ C`. -/
theorem norm_euclideanDiagOp_le {ι : Type*} [Fintype ι] (μ : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ i, ‖μ i‖ ≤ C) : ‖euclideanDiagOp μ‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hsq : ‖euclideanDiagOp μ v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [euclideanDiagOp_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hμ i) 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma euclideanDiagOp_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (c : ℂ) (k : ι) :
    euclideanDiagOp μ (c • EuclideanSpace.single k 1) =
      μ k • (c • EuclideanSpace.single k 1) := by
  ext j; simp only [euclideanDiagOp_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hjk : j = k <;> simp [hjk]

private lemma unitary_conjugate_comp_inv {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) {μ ν : ι → ℂ} (hμν : ∀ i, μ i * ν i = 1) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (euclideanDiagOp μ ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).comp
      (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (euclideanDiagOp ν ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]
  have hdiag : euclideanDiagOp μ (euclideanDiagOp ν (U.symm v)) = U.symm v := by
    ext j; simp [← mul_assoc, hμν j]
  rw [hdiag, U.apply_symm_apply]

private lemma unitary_conj_diag_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (μ : ι → ℂ) (v : EuclideanSpace ℂ ι)
    {c : ℂ} {k : ι} (hU : U.symm v = c • EuclideanSpace.single k 1) :
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp μ ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) v =
      μ k • v := by
  change U (euclideanDiagOp μ (U.symm v)) = μ k • v
  rw [hU, euclideanDiagOp_smul_single, map_smul, ← hU, U.apply_symm_apply]

private lemma norm_unitary_conj_diag_le {ι : Type*} [Fintype ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (μ : ι → ℂ) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp μ ∘L U.symm.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤
      ‖euclideanDiagOp μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, U.norm_map]
  calc
    ‖euclideanDiagOp μ (U.symm v)‖ ≤ ‖euclideanDiagOp μ‖ * ‖U.symm v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖euclideanDiagOp μ‖ * ‖v‖ := by rw [U.symm.norm_map]

/-- A complex unitary matrix `U ∈ Matrix.unitaryGroup ι ℂ` induces a linear isometric
equivalence on `EuclideanSpace ℂ ι` sending `x ↦ U *ᵥ x`. -/
noncomputable def unitaryMatrixToEuclideanEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 (U *ᵥ WithLp.ofLp x)
      invFun := fun y ↦ WithLp.toLp 2 (Uᴴ *ᵥ WithLp.ofLp y)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        ext i; simpa using congr_fun (by
          rw [Matrix.mulVec_mulVec, show Uᴴ = star U from rfl, hU.1, Matrix.one_mulVec] :
            Uᴴ *ᵥ (U *ᵥ WithLp.ofLp x) = WithLp.ofLp x) i
      right_inv := fun y ↦ by
        ext i; simpa using congr_fun (by
          rw [Matrix.mulVec_mulVec, show Uᴴ = star U from rfl, hU.2, Matrix.one_mulVec] :
            U *ᵥ (Uᴴ *ᵥ WithLp.ofLp y) = WithLp.ofLp y) i }
  LinearEquiv.isometryOfInner e fun x y ↦ by
    have he : ∀ z : EuclideanSpace ℂ ι, e z = U.toEuclideanLin z := fun _ ↦ rfl
    rw [he x, he y, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪x, (Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin) y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [← Matrix.toLpLin_mul, show Uᴴ = star U from rfl, hU.1, Matrix.toLpLin_one,
      LinearMap.id_apply]

/-- Forward coordinate evaluation of `unitaryMatrixToEuclideanEquiv`. -/
@[simp, grind =]
theorem unitaryMatrixToEuclideanEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) (i : ι) :
    unitaryMatrixToEuclideanEquiv U hU x i = (U *ᵥ WithLp.ofLp x) i := by rfl

/-- Inverse coordinate evaluation of `unitaryMatrixToEuclideanEquiv`. -/
@[simp, grind =]
theorem unitaryMatrixToEuclideanEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (y : EuclideanSpace ℂ ι) (i : ι) :
    (unitaryMatrixToEuclideanEquiv U hU).symm y i = (Uᴴ *ᵥ WithLp.ofLp y) i := by rfl

private lemma unitary_symm_col_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M ∈ Matrix.unitaryGroup ι ℂ) (c : ℂ) (k : ι) :
    (unitaryMatrixToEuclideanEquiv M hM).symm (WithLp.toLp 2 fun j : ι ↦ c * M j k) =
      c • EuclideanSpace.single k 1 := by
  ext i
  have hcol : (Mᴴ *ᵥ fun j ↦ M j k) i = (Mᴴ * M) i k := rfl
  have hsmul : (fun j : ι ↦ c * M j k) = c • fun j ↦ M j k := rfl
  rw [unitaryMatrixToEuclideanEquiv_symm_apply, WithLp.ofLp_toLp, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcol,
    show Mᴴ = star M from rfl, hM.1, Matrix.one_apply]

end FiniteDiagAndUnitary

/-! ### 2. Discrete Periodic Spectral Helmholtz Operators via Unitary DFT -/

section DiscretePeriodicDFT

/-- Centered signed Fourier frequency index in `(-N / 2, N / 2]` associated to `l : ZMod N`. -/
def centeredFreq (N : ℕ) (l : ZMod N) : ℤ :=
  if 2 * l.val < N then (l.val : ℤ) else (l.val : ℤ) - N

/-- Definitional unfolding of `centeredFreq`. -/
theorem centeredFreq_def (N : ℕ) (l : ZMod N) : centeredFreq N l =
    if 2 * l.val < N then (l.val : ℤ) else (l.val : ℤ) - N := by rfl

/-- The zero residue class has centered frequency `0`. -/
@[simp] theorem centeredFreq_zero (N : ℕ) [NeZero N] : centeredFreq N 0 = 0 := by
  simp [centeredFreq_def, NeZero.pos N]

/-- Centered frequencies lie in `[-(N : ℤ), N)` (`-N ≤ 2 * centeredFreq N l < N`). -/
theorem centeredFreq_bounds (N : ℕ) [NeZero N] (l : ZMod N) :
    -(N : ℤ) ≤ 2 * centeredFreq N l ∧ 2 * centeredFreq N l < (N : ℤ) := by
  rw [centeredFreq_def]; have hl : l.val < N := ZMod.val_lt l; split_ifs <;> omega

/-- Casting `centeredFreq N l` back to `ZMod N` recovers `l`. -/
@[simp] theorem centeredFreq_coe_eq (N : ℕ) [NeZero N] (l : ZMod N) :
    ((centeredFreq N l : ℤ) : ZMod N) = l := by
  rw [centeredFreq_def]; split_ifs <;> simp

/-- Discrete periodic spectral Helmholtz operator `L̂` on `EuclideanSpace ℂ (ZMod N)` realized
via conjugation by `ZMod.unitaryDFT N`. -/
noncomputable def dftIsovelOp (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  (ZMod.unitaryDFT N).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun l : ZMod N ↦ periodicSymbol H bTilde (centeredFreq N l)) ∘L
      (ZMod.unitaryDFT N).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dftIsovelOp`. -/
theorem dftIsovelOp_def (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ) : dftIsovelOp N H bTilde =
    (ZMod.unitaryDFT N).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun l : ZMod N ↦ periodicSymbol H bTilde (centeredFreq N l)) ∘L
        (ZMod.unitaryDFT N).toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Discrete inverse periodic spectral Helmholtz operator `L̂⁻¹` on `EuclideanSpace ℂ (ZMod N)`
realized via conjugation by `ZMod.unitaryDFT N`. -/
noncomputable def dftIsovelInv (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) :=
  (ZMod.unitaryDFT N).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun l : ZMod N ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹) ∘L
      (ZMod.unitaryDFT N).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dftIsovelInv`. -/
theorem dftIsovelInv_def (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ) : dftIsovelInv N H bTilde =
    (ZMod.unitaryDFT N).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun l : ZMod N ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹) ∘L
        (ZMod.unitaryDFT N).toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Explicit `ZMod.dft` vector formula for the inverse periodic Helmholtz operator with
parameter `b̃`. -/
noncomputable def dftIsovelInvVec (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ)
    (v : ZMod N → ℂ) : ZMod N → ℂ :=
  𝓕⁻ (fun l ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹ * 𝓕 v l)

/-- Definitional unfolding of `dftIsovelInvVec`. -/
theorem dftIsovelInvVec_def (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ) (v : ZMod N → ℂ) :
    dftIsovelInvVec N H bTilde v =
      𝓕⁻ (fun l ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹ * 𝓕 v l) := by rfl

/-- Pointwise evaluation of `dftIsovelInvVec`. -/
@[simp, grind =] theorem dftIsovelInvVec_apply (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ)
    (v : ZMod N → ℂ) (j : ZMod N) :
    dftIsovelInvVec N H bTilde v j =
      𝓕⁻ (fun l ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹ * 𝓕 v l) j := by rfl

/-- Exact identification of `dftIsovelInv` with the unnormalized `ZMod.dft` formula
`dftIsovelInvVec`. -/
theorem dftIsovelInv_eq_dft (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ)
    (v : EuclideanSpace ℂ (ZMod N)) :
    WithLp.ofLp (dftIsovelInv N H bTilde v) = dftIsovelInvVec N H bTilde (WithLp.ofLp v) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  ext j; rw [dftIsovelInv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ((ZMod.unitaryDFT N).symm (euclideanDiagOp
    (fun l : ZMod N ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹)
    ((ZMod.unitaryDFT N) v))) j = dftIsovelInvVec N H bTilde (WithLp.ofLp v) j
  rw [ZMod.unitaryDFT_symm_apply, dftIsovelInvVec_apply]
  have harg : WithLp.ofLp (euclideanDiagOp
      (fun l : ZMod N ↦ (periodicSymbol H bTilde (centeredFreq N l))⁻¹) ((ZMod.unitaryDFT N) v)) =
      (Real.sqrt N : ℂ)⁻¹ • fun l ↦
        (periodicSymbol H bTilde (centeredFreq N l))⁻¹ * 𝓕 (WithLp.ofLp v) l := by
    ext l
    change (periodicSymbol H bTilde (centeredFreq N l))⁻¹ * (ZMod.unitaryDFT N v l) =
      (Real.sqrt N : ℂ)⁻¹ * ((periodicSymbol H bTilde (centeredFreq N l))⁻¹ * 𝓕 (WithLp.ofLp v) l)
    rw [ZMod.unitaryDFT_apply]; ring
  rw [harg, ZMod.dft.symm.map_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hsqrt]

/-- Right-inverse identity `dftIsovelOp ∘L dftIsovelInv = id` under periodic non-resonance. -/
theorem dftIsovelOp_comp_inv (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ)
    (hb : ∀ l : ZMod N, periodicSymbol H bTilde (centeredFreq N l) ≠ 0) :
    (dftIsovelOp N H bTilde).comp (dftIsovelInv N H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (ZMod N)) := by
  simpa only [dftIsovelOp_def, dftIsovelInv_def, LinearIsometryEquiv.symm_symm] using
    unitary_conjugate_comp_inv (ZMod.unitaryDFT N).symm (fun l ↦ mul_inv_cancel₀ (hb l))

/-- Left-inverse identity `dftIsovelInv ∘L dftIsovelOp = id` under periodic non-resonance. -/
theorem dftIsovelInv_comp_op (N : ℕ) [NeZero N] (H : ℝ) (bTilde : ℂ)
    (hb : ∀ l : ZMod N, periodicSymbol H bTilde (centeredFreq N l) ≠ 0) :
    (dftIsovelInv N H bTilde).comp (dftIsovelOp N H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (ZMod N)) := by
  simpa only [dftIsovelOp_def, dftIsovelInv_def, LinearIsometryEquiv.symm_symm] using
    unitary_conjugate_comp_inv (ZMod.unitaryDFT N).symm (fun l ↦ inv_mul_cancel₀ (hb l))

/-- Equidistant periodic grid point `z_j = j H / N` on `[0, H)`. -/
noncomputable def periodicGridPoint (N : ℕ) (H : ℝ) (j : ZMod N) : ℝ := (j.val : ℝ) * H / N

/-- Definitional unfolding of `periodicGridPoint`. -/
theorem periodicGridPoint_def (N : ℕ) (H : ℝ) (j : ZMod N) :
    periodicGridPoint N H j = (j.val : ℝ) * H / N := by rfl

/-- Sampling a function `f : ℝ → ℂ` at the `N` equidistant periodic grid points `z_j = j H / N`. -/
noncomputable def periodicSample (N : ℕ) (H : ℝ) (f : ℝ → ℂ) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun j : ZMod N ↦ f (periodicGridPoint N H j)

/-- Definitional unfolding of `periodicSample`. -/
theorem periodicSample_def (N : ℕ) (H : ℝ) (f : ℝ → ℂ) :
    periodicSample N H f = WithLp.toLp 2 fun j : ZMod N ↦ f (periodicGridPoint N H j) := by rfl

/-- Coordinate evaluation of `periodicSample`. -/
@[simp, grind =] theorem periodicSample_apply (N : ℕ) (H : ℝ) (f : ℝ → ℂ) (j : ZMod N) :
    periodicSample N H f j = f (periodicGridPoint N H j) := by rfl

/-- Sampling `periodicModeFun H (centeredFreq N k)` gives `j ↦ ZMod.stdAddChar (j * k)`. -/
theorem periodicSample_periodicModeFun (N : ℕ) [NeZero N] {H : ℝ} (hH : H ≠ 0) (k : ZMod N) :
    periodicSample N H (periodicModeFun H (centeredFreq N k)) =
      WithLp.toLp 2 fun j : ZMod N ↦ ZMod.stdAddChar (j * k) := by
  ext j; rw [periodicSample_apply, periodicModeFun_apply, periodicGridPoint_def, PiLp.toLp_apply]
  have hcast : (((j.val : ℤ) * centeredFreq N k : ℤ) : ZMod N) = j * k := by
    push_cast; simp [centeredFreq_coe_eq]
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1; have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH; push_cast; field_simp

/-- Exact commutation of `dftIsovelOp` with equidistant grid sampling of `1 + b̃ ∂_z²` on every
resolved periodic mode `periodicModeFun H (centeredFreq N k)`. -/
theorem dftIsovelOp_periodicSample_eq_helmholtz (N : ℕ) [NeZero N] {H : ℝ} (hH : H ≠ 0)
    (bTilde : ℂ) (k : ZMod N) :
    dftIsovelOp N H bTilde (periodicSample N H (periodicModeFun H (centeredFreq N k))) =
      periodicSample N H (fun z ↦ periodicModeFun H (centeredFreq N k) z +
        bTilde * iteratedDeriv 2 (periodicModeFun H (centeredFreq N k)) z) := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'
  have hU : ZMod.unitaryDFT N (periodicSample N H (periodicModeFun H (centeredFreq N k))) =
      (Real.sqrt N : ℂ) • EuclideanSpace.single k 1 := by
    ext l
    rw [ZMod.unitaryDFT_apply, periodicSample_periodicModeFun N hH k, WithLp.ofLp_toLp,
      ZMod.dft_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    have hsum : (∑ j : ZMod N, ZMod.stdAddChar (-(j * l)) • ZMod.stdAddChar (j * k)) =
        ∑ j : ZMod N, ZMod.stdAddChar ((k - l) * j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hsum]
    by_cases hlk : l = k
    · subst hlk
      have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
      simp only [sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
      rw [← hsq, inv_mul_cancel_left₀ hsqrt]
    · have hortho : (∑ j : ZMod N, ZMod.stdAddChar ((k - l) * j)) = 0 := by
        simpa only [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one
          ((ZMod.isPrimitive_stdAddChar N) (sub_ne_zero.mpr (Ne.symm hlk)))
      simp [hortho, hlk]
  rw [dftIsovelOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (ZMod.unitaryDFT N).symm (euclideanDiagOp
    (fun l : ZMod N ↦ periodicSymbol H bTilde (centeredFreq N l))
    (ZMod.unitaryDFT N (periodicSample N H (periodicModeFun H (centeredFreq N k))))) = _
  rw [hU, euclideanDiagOp_smul_single, map_smul, ← hU, (ZMod.unitaryDFT N).symm_apply_apply]
  ext j; rw [PiLp.smul_apply, periodicSample_apply, periodicSample_apply, smul_eq_mul,
    periodicModeFun_helmholtz_eq]

end DiscretePeriodicDFT

/-! ### 3. Discrete Dirichlet Spectral Helmholtz Operators via Orthonormal DST-I -/

section DiscreteDirichletDST

/-- Complex-valued `m × m` orthonormal DST-I matrix lifted from `Matrix.dstOneMatrix m`. -/
noncomputable def dstOneMatrixC (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.dstOneMatrix m).map Complex.ofReal

/-- Definitional unfolding of `dstOneMatrixC`. -/
theorem dstOneMatrixC_def (m : ℕ) :
    dstOneMatrixC m = (Matrix.dstOneMatrix m).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `dstOneMatrixC`. -/
@[simp, grind =] theorem dstOneMatrixC_apply (m : ℕ) (i j : Fin m) :
    dstOneMatrixC m i j = (Matrix.dstOneMatrix m i j : ℂ) := by rfl

/-- `dstOneMatrixC m` is symmetric. -/
theorem isSymm_dstOneMatrixC (m : ℕ) : (dstOneMatrixC m).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [dstOneMatrixC_apply, (Matrix.isSymm_dstOneMatrix m).apply]

/-- `dstOneMatrixC m` is self-adjoint (equal to its conjugate transpose). -/
@[simp] theorem dstOneMatrixC_conjTranspose (m : ℕ) : (dstOneMatrixC m)ᴴ = dstOneMatrixC m := by
  ext i j; simp only [Matrix.conjTranspose_apply, dstOneMatrixC_apply, Complex.star_def,
    Complex.conj_ofReal, (Matrix.isSymm_dstOneMatrix m).apply]

/-- `dstOneMatrixC m` is an involution: `dstOneMatrixC m * dstOneMatrixC m = 1`. -/
@[simp] theorem dstOneMatrixC_mul_self (m : ℕ) : dstOneMatrixC m * dstOneMatrixC m = 1 := by
  have h : dstOneMatrixC m = Complex.ofRealHom.mapMatrix (Matrix.dstOneMatrix m) := rfl
  rw [h, ← map_mul, Matrix.dstOneMatrix_mul_self, map_one]

/-- `dstOneMatrixC m` belongs to the complex unitary group `U(m)`. -/
theorem dstOneMatrixC_mem_unitaryGroup (m : ℕ) :
    dstOneMatrixC m ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; change dstOneMatrixC m * (dstOneMatrixC m)ᴴ = 1
  rw [dstOneMatrixC_conjTranspose, dstOneMatrixC_mul_self]

/-- Orthonormal DST-I unitary equivalence on `EuclideanSpace ℂ (Fin m)`. -/
noncomputable def dstOneUnitary (m : ℕ) :
    EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
  unitaryMatrixToEuclideanEquiv (dstOneMatrixC m) (dstOneMatrixC_mem_unitaryGroup m)

/-- Definitional unfolding of `dstOneUnitary`. -/
theorem dstOneUnitary_def (m : ℕ) : dstOneUnitary m =
    unitaryMatrixToEuclideanEquiv (dstOneMatrixC m) (dstOneMatrixC_mem_unitaryGroup m) := by rfl

/-- Forward coordinate evaluation of `dstOneUnitary`. -/
@[simp, grind =] theorem dstOneUnitary_apply (m : ℕ) (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    dstOneUnitary m x i = (dstOneMatrixC m *ᵥ WithLp.ofLp x) i := by rfl

/-- Inverse coordinate evaluation of `dstOneUnitary`. -/
@[simp, grind =] theorem dstOneUnitary_symm_apply (m : ℕ) (y : EuclideanSpace ℂ (Fin m))
    (i : Fin m) : (dstOneUnitary m).symm y i = (dstOneMatrixC m *ᵥ WithLp.ofLp y) i := by
  rw [dstOneUnitary_def, unitaryMatrixToEuclideanEquiv_symm_apply, dstOneMatrixC_conjTranspose]

/-- Discrete Dirichlet spectral Helmholtz operator `L̂` on `EuclideanSpace ℂ (Fin m)`. -/
noncomputable def dstIsovelOp (m : ℕ) (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (dstOneUnitary m).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun k : Fin m ↦ dirichletSymbol H bTilde k.1) ∘L
      (dstOneUnitary m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dstIsovelOp`. -/
theorem dstIsovelOp_def (m : ℕ) (H : ℝ) (bTilde : ℂ) : dstIsovelOp m H bTilde =
    (dstOneUnitary m).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun k : Fin m ↦ dirichletSymbol H bTilde k.1) ∘L
        (dstOneUnitary m).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Discrete inverse Dirichlet spectral Helmholtz operator `L̂⁻¹` on `EuclideanSpace ℂ (Fin m)`. -/
noncomputable def dstIsovelInv (m : ℕ) (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (dstOneUnitary m).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun k : Fin m ↦ (dirichletSymbol H bTilde k.1)⁻¹) ∘L
      (dstOneUnitary m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dstIsovelInv`. -/
theorem dstIsovelInv_def (m : ℕ) (H : ℝ) (bTilde : ℂ) : dstIsovelInv m H bTilde =
    (dstOneUnitary m).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun k : Fin m ↦ (dirichletSymbol H bTilde k.1)⁻¹) ∘L
        (dstOneUnitary m).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Right-inverse identity `dstIsovelOp ∘L dstIsovelInv = id` under Dirichlet non-resonance. -/
theorem dstIsovelOp_comp_inv (m : ℕ) (H : ℝ) (bTilde : ℂ)
    (hb : ∀ k : Fin m, dirichletSymbol H bTilde k.1 ≠ 0) :
    (dstIsovelOp m H bTilde).comp (dstIsovelInv m H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) := by
  simpa only [dstIsovelOp_def, dstIsovelInv_def] using
    unitary_conjugate_comp_inv (dstOneUnitary m) (fun k ↦ mul_inv_cancel₀ (hb k))

/-- Left-inverse identity `dstIsovelInv ∘L dstIsovelOp = id` under Dirichlet non-resonance. -/
theorem dstIsovelInv_comp_op (m : ℕ) (H : ℝ) (bTilde : ℂ)
    (hb : ∀ k : Fin m, dirichletSymbol H bTilde k.1 ≠ 0) :
    (dstIsovelInv m H bTilde).comp (dstIsovelOp m H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) := by
  simpa only [dstIsovelOp_def, dstIsovelInv_def] using
    unitary_conjugate_comp_inv (dstOneUnitary m) (fun k ↦ inv_mul_cancel₀ (hb k))

/-- Uniform operator-norm bound `‖dstIsovelInv m H bTilde‖ ≤ 1` whenever `bTilde.re ≤ 0`. -/
theorem norm_dstIsovelInv_le_of_re_nonpos (m : ℕ) (H : ℝ) {bTilde : ℂ}
    (hre : bTilde.re ≤ 0) : ‖dstIsovelInv m H bTilde‖ ≤ 1 := by
  rw [dstIsovelInv_def]
  refine (norm_unitary_conj_diag_le (dstOneUnitary m) _).trans
    (norm_euclideanDiagOp_le _ zero_le_one fun k ↦ ?_)
  let ξ : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / H
  have hcast : ((ξ : ℂ) ^ 2) = (((ξ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  have hsym_re : 1 ≤ (dirichletSymbol H bTilde k.1).re := by
    rw [dirichletSymbol_def, show (((((k.1 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) =
      (((ξ ^ 2 : ℝ) : ℂ)) from hcast]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    linarith [mul_nonpos_of_nonpos_of_nonneg hre (sq_nonneg ξ)]
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (hsym_re.trans (Complex.re_le_norm _))

/-- Uniform operator-norm bound `‖dstIsovelInv m H bTilde‖ ≤ ‖bTilde‖ / |bTilde.im|` whenever
`bTilde.im ≠ 0`. -/
theorem norm_dstIsovelInv_le_of_im_ne_zero (m : ℕ) (H : ℝ) {bTilde : ℂ}
    (him : bTilde.im ≠ 0) : ‖dstIsovelInv m H bTilde‖ ≤ ‖bTilde‖ / |bTilde.im| := by
  have hb_pos : 0 < ‖bTilde‖ := norm_pos_iff.mpr fun hz ↦ him (by rw [hz]; simp)
  have him_pos : 0 < |bTilde.im| := abs_pos.mpr him
  rw [dstIsovelInv_def]
  refine (norm_unitary_conj_diag_le (dstOneUnitary m) _).trans
    (norm_euclideanDiagOp_le _ (by positivity) fun k ↦ ?_)
  let ξ : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / H
  let t : ℝ := ξ ^ 2
  have hcast : (((((k.1 + 1 : ℕ) : ℝ) * Real.pi / H : ℝ) : ℂ) ^ 2) = ((t : ℝ) : ℂ) := by
    dsimp [t, ξ]; push_cast; rfl
  have hsym_sq : ‖dirichletSymbol H bTilde k.1‖ ^ 2 =
      (1 - bTilde.re * t) ^ 2 + (bTilde.im * t) ^ 2 := by
    rw [dirichletSymbol_def, hcast, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub]
    ring
  have hbnorm_sq : ‖bTilde‖ ^ 2 = bTilde.re ^ 2 + bTilde.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiff : ((1 - bTilde.re * t) ^ 2 + (bTilde.im * t) ^ 2) *
        (bTilde.re ^ 2 + bTilde.im ^ 2) - bTilde.im ^ 2 =
      (bTilde.re - t * (bTilde.re ^ 2 + bTilde.im ^ 2)) ^ 2 := by ring
  have hmul_ge : bTilde.im ^ 2 ≤ ‖dirichletSymbol H bTilde k.1‖ ^ 2 * ‖bTilde‖ ^ 2 := by
    rw [hsym_sq, hbnorm_sq]
    linarith [sq_nonneg (bTilde.re - t * (bTilde.re ^ 2 + bTilde.im ^ 2))]
  have hprod_ge : |bTilde.im| ≤ ‖dirichletSymbol H bTilde k.1‖ * ‖bTilde‖ := by
    rw [← sq_abs bTilde.im, ← mul_pow] at hmul_ge
    exact (abs_le_of_sq_le_sq' hmul_ge (by positivity)).2
  have hsym_pos : 0 < ‖dirichletSymbol H bTilde k.1‖ := by
    by_contra hle; push Not at hle
    have hnonpos : ‖dirichletSymbol H bTilde k.1‖ * ‖bTilde‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ hsym_pos him_pos, one_mul, mul_comm]
  exact hprod_ge

/-- Interior uniform grid point `z_j = (j + 1) H / (m + 1)` on `(0, H)`. -/
noncomputable def dirichletGridPoint (m : ℕ) (H : ℝ) (j : Fin m) : ℝ :=
  ((j.1 + 1 : ℕ) : ℝ) * H / ((m : ℝ) + 1)

/-- Definitional unfolding of `dirichletGridPoint`. -/
theorem dirichletGridPoint_def (m : ℕ) (H : ℝ) (j : Fin m) :
    dirichletGridPoint m H j = ((j.1 + 1 : ℕ) : ℝ) * H / ((m : ℝ) + 1) := by rfl

/-- Every interior Dirichlet grid point lies strictly inside `(0, H)` whenever `0 < H`. -/
theorem dirichletGridPoint_mem_Ioo (m : ℕ) {H : ℝ} (hH : 0 < H) (j : Fin m) :
    dirichletGridPoint m H j ∈ Set.Ioo 0 H := by
  rw [dirichletGridPoint_def, Set.mem_Ioo]; refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hj : ((j.1 + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  nlinarith

/-- Sampling a function `f : ℝ → ℂ` at the `m` interior Dirichlet grid points. -/
noncomputable def dirichletSample (m : ℕ) (H : ℝ) (f : ℝ → ℂ) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ f (dirichletGridPoint m H j)

/-- Definitional unfolding of `dirichletSample`. -/
theorem dirichletSample_def (m : ℕ) (H : ℝ) (f : ℝ → ℂ) :
    dirichletSample m H f = WithLp.toLp 2 fun j : Fin m ↦ f (dirichletGridPoint m H j) := by rfl

/-- Coordinate evaluation of `dirichletSample`. -/
@[simp, grind =] theorem dirichletSample_apply (m : ℕ) (H : ℝ) (f : ℝ → ℂ) (j : Fin m) :
    dirichletSample m H f j = f (dirichletGridPoint m H j) := by rfl

/-- Sampling the `k`-th Dirichlet sine mode equals `√((m + 1) / H)` times the `k`-th column of
`dstOneMatrixC m`. -/
theorem dirichletSample_dirichletSineModeFun (m : ℕ) {H : ℝ} (hH : 0 < H) (k : Fin m) :
    dirichletSample m H (dirichletSineModeFun H k.1) =
      WithLp.toLp 2 fun j : Fin m ↦
        ((Real.sqrt (((m : ℝ) + 1) / H) : ℝ) : ℂ) * dstOneMatrixC m j k := by
  ext j; rw [dirichletSample_apply, dirichletSineModeFun_apply, dirichletGridPoint_def,
    PiLp.toLp_apply, dstOneMatrixC_apply, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
  have harg : ((k.1 + 1 : ℕ) : ℝ) * Real.pi * (((j.1 + 1 : ℕ) : ℝ) * H / ((m : ℝ) + 1)) / H =
      (((j.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1) := by
    push_cast; field_simp [hH.ne']
  have hsqrt : Real.sqrt (((m : ℝ) + 1) / H) * Real.sqrt (2 / ((m : ℝ) + 1)) =
      Real.sqrt (2 / H) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [harg, ← Complex.ofReal_mul, ← mul_assoc, hsqrt]

/-- Applying `(dstOneUnitary m).symm` to the sampled `k`-th Dirichlet sine mode yields
`√((m + 1) / H) • EuclideanSpace.single k 1`. -/
theorem dstOneUnitary_dirichletSample_mode (m : ℕ) {H : ℝ} (hH : 0 < H) (k : Fin m) :
    (dstOneUnitary m).symm (dirichletSample m H (dirichletSineModeFun H k.1)) =
      ((Real.sqrt (((m : ℝ) + 1) / H) : ℝ) : ℂ) • EuclideanSpace.single k 1 := by
  rw [dstOneUnitary_def, dirichletSample_dirichletSineModeFun m hH k]
  exact unitary_symm_col_smul (dstOneMatrixC m) (dstOneMatrixC_mem_unitaryGroup m) _ k

/-- `dirichletSample m H (dirichletSineModeFun H k.1)` is an exact eigenvector of
`dstIsovelOp m H b̃` with eigenvalue `dirichletSymbol H b̃ k.1`. -/
theorem dstIsovelOp_dirichletSample_mode (m : ℕ) {H : ℝ} (hH : 0 < H) (bTilde : ℂ) (k : Fin m) :
    dstIsovelOp m H bTilde (dirichletSample m H (dirichletSineModeFun H k.1)) =
      dirichletSymbol H bTilde k.1 • dirichletSample m H (dirichletSineModeFun H k.1) := by
  rw [dstIsovelOp_def]
  exact unitary_conj_diag_eq_smul (dstOneUnitary m) _ _ (dstOneUnitary_dirichletSample_mode m hH k)

/-- Exact commutation of `dstIsovelOp` with interior grid sampling of `1 + b̃ ∂_z²` on every
resolved Dirichlet sine mode `dirichletSineModeFun H k.1`. -/
theorem dstIsovelOp_dirichletSample_eq_helmholtz (m : ℕ) {H : ℝ} (hH : 0 < H) (bTilde : ℂ)
    (k : Fin m) :
    dstIsovelOp m H bTilde (dirichletSample m H (dirichletSineModeFun H k.1)) =
      dirichletSample m H (fun z ↦ dirichletSineModeFun H k.1 z +
        bTilde * iteratedDeriv 2 (dirichletSineModeFun H k.1) z) := by
  rw [dstIsovelOp_dirichletSample_mode m hH bTilde k]
  ext j; rw [PiLp.smul_apply, dirichletSample_apply, dirichletSample_apply, smul_eq_mul,
    dirichletSineModeFun_helmholtz_eq]

/-- Exact spectral action of `dstIsovelInv` on sampled Dirichlet sine modes, agreeing with grid
sampling of `(dirichletSymbol H b̃ k.1)⁻¹ • dirichletSineModeFun H k.1`. -/
theorem dstIsovelInv_dirichletSample_mode (m : ℕ) {H : ℝ} (hH : 0 < H) (bTilde : ℂ) (k : Fin m) :
    dstIsovelInv m H bTilde (dirichletSample m H (dirichletSineModeFun H k.1)) =
      dirichletSample m H (fun z ↦ (dirichletSymbol H bTilde k.1)⁻¹ *
        dirichletSineModeFun H k.1 z) := by
  rw [dstIsovelInv_def, unitary_conj_diag_eq_smul (dstOneUnitary m) _ _
    (dstOneUnitary_dirichletSample_mode m hH k)]
  ext j; simp

end DiscreteDirichletDST

/-! ### 4. Discrete Neumann Spectral Helmholtz Operators via Orthonormal DCT-II -/

section DiscreteNeumannDCT

/-- Complex-valued `N × N` orthonormal DCT-II matrix lifted from `Matrix.dctTwoMatrix N`. -/
noncomputable def dctTwoMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.dctTwoMatrix N).map Complex.ofReal

/-- Definitional unfolding of `dctTwoMatrixC`. -/
theorem dctTwoMatrixC_def (N : ℕ) :
    dctTwoMatrixC N = (Matrix.dctTwoMatrix N).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `dctTwoMatrixC`. -/
@[simp, grind =] theorem dctTwoMatrixC_apply (N : ℕ) (j k : Fin N) :
    dctTwoMatrixC N j k = (Matrix.dctTwoMatrix N j k : ℂ) := by rfl

/-- Conjugate transpose of `dctTwoMatrixC N` is the lifted real transpose. -/
theorem dctTwoMatrixC_conjTranspose (N : ℕ) :
    (dctTwoMatrixC N)ᴴ = (Matrix.dctTwoMatrix N)ᵀ.map Complex.ofReal := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Left orthogonality `(dctTwoMatrixC N)ᴴ * dctTwoMatrixC N = 1`. -/
@[simp] theorem dctTwoMatrixC_conjTranspose_mul_self (N : ℕ) :
    (dctTwoMatrixC N)ᴴ * dctTwoMatrixC N = 1 := by
  rw [dctTwoMatrixC_conjTranspose]
  change (Complex.ofRealHom.mapMatrix (Matrix.dctTwoMatrix N)ᵀ) *
    (Complex.ofRealHom.mapMatrix (Matrix.dctTwoMatrix N)) = 1
  rw [← map_mul, Matrix.dctTwoMatrix_transpose_mul_self, map_one]

/-- Right orthogonality `dctTwoMatrixC N * (dctTwoMatrixC N)ᴴ = 1`. -/
@[simp] theorem dctTwoMatrixC_mul_conjTranspose (N : ℕ) :
    dctTwoMatrixC N * (dctTwoMatrixC N)ᴴ = 1 := by
  rw [dctTwoMatrixC_conjTranspose]
  change (Complex.ofRealHom.mapMatrix (Matrix.dctTwoMatrix N)) *
    (Complex.ofRealHom.mapMatrix (Matrix.dctTwoMatrix N)ᵀ) = 1
  rw [← map_mul, Matrix.dctTwoMatrix_mul_transpose, map_one]

/-- `dctTwoMatrixC N` belongs to the complex unitary group `U(N)`. -/
theorem dctTwoMatrixC_mem_unitaryGroup (N : ℕ) :
    dctTwoMatrixC N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; exact dctTwoMatrixC_mul_conjTranspose N

/-- Orthonormal DCT-II unitary equivalence on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def dctTwoUnitary (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  unitaryMatrixToEuclideanEquiv (dctTwoMatrixC N) (dctTwoMatrixC_mem_unitaryGroup N)

/-- Definitional unfolding of `dctTwoUnitary`. -/
theorem dctTwoUnitary_def (N : ℕ) : dctTwoUnitary N =
    unitaryMatrixToEuclideanEquiv (dctTwoMatrixC N) (dctTwoMatrixC_mem_unitaryGroup N) := by rfl

/-- Forward coordinate evaluation of `dctTwoUnitary`. -/
@[simp, grind =] theorem dctTwoUnitary_apply (N : ℕ) (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    dctTwoUnitary N x j = (dctTwoMatrixC N *ᵥ WithLp.ofLp x) j := by rfl

/-- Inverse coordinate evaluation of `dctTwoUnitary`. -/
@[simp, grind =] theorem dctTwoUnitary_symm_apply (N : ℕ) (y : EuclideanSpace ℂ (Fin N))
    (k : Fin N) : (dctTwoUnitary N).symm y k = ((dctTwoMatrixC N)ᴴ *ᵥ WithLp.ofLp y) k := by rfl

/-- Discrete Neumann spectral Helmholtz operator `L̂` on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def dctIsovelOp (N : ℕ) (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (dctTwoUnitary N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun k : Fin N ↦ neumannSymbol H bTilde k.1) ∘L
      (dctTwoUnitary N).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dctIsovelOp`. -/
theorem dctIsovelOp_def (N : ℕ) (H : ℝ) (bTilde : ℂ) : dctIsovelOp N H bTilde =
    (dctTwoUnitary N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun k : Fin N ↦ neumannSymbol H bTilde k.1) ∘L
        (dctTwoUnitary N).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Discrete inverse Neumann spectral Helmholtz operator `L̂⁻¹` on `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def dctIsovelInv (N : ℕ) (H : ℝ) (bTilde : ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  (dctTwoUnitary N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (euclideanDiagOp (fun k : Fin N ↦ (neumannSymbol H bTilde k.1)⁻¹) ∘L
      (dctTwoUnitary N).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `dctIsovelInv`. -/
theorem dctIsovelInv_def (N : ℕ) (H : ℝ) (bTilde : ℂ) : dctIsovelInv N H bTilde =
    (dctTwoUnitary N).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (euclideanDiagOp (fun k : Fin N ↦ (neumannSymbol H bTilde k.1)⁻¹) ∘L
        (dctTwoUnitary N).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Right-inverse identity `dctIsovelOp ∘L dctIsovelInv = id` under Neumann non-resonance. -/
theorem dctIsovelOp_comp_inv (N : ℕ) (H : ℝ) (bTilde : ℂ)
    (hb : ∀ k : Fin N, neumannSymbol H bTilde k.1 ≠ 0) :
    (dctIsovelOp N H bTilde).comp (dctIsovelInv N H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) := by
  simpa only [dctIsovelOp_def, dctIsovelInv_def] using
    unitary_conjugate_comp_inv (dctTwoUnitary N) (fun k ↦ mul_inv_cancel₀ (hb k))

/-- Left-inverse identity `dctIsovelInv ∘L dctIsovelOp = id` under Neumann non-resonance. -/
theorem dctIsovelInv_comp_op (N : ℕ) (H : ℝ) (bTilde : ℂ)
    (hb : ∀ k : Fin N, neumannSymbol H bTilde k.1 ≠ 0) :
    (dctIsovelInv N H bTilde).comp (dctIsovelOp N H bTilde) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) := by
  simpa only [dctIsovelOp_def, dctIsovelInv_def] using
    unitary_conjugate_comp_inv (dctTwoUnitary N) (fun k ↦ inv_mul_cancel₀ (hb k))

/-- Cell-centered uniform Neumann grid point `z_j = (2 j + 1) H / (2 N)` on `(0, H)`. -/
noncomputable def neumannGridPoint (N : ℕ) (H : ℝ) (j : Fin N) : ℝ :=
  ((2 * (j.1 : ℝ) + 1) * H) / (2 * (N : ℝ))

/-- Definitional unfolding of `neumannGridPoint`. -/
theorem neumannGridPoint_def (N : ℕ) (H : ℝ) (j : Fin N) :
    neumannGridPoint N H j = ((2 * (j.1 : ℝ) + 1) * H) / (2 * (N : ℝ)) := by rfl

/-- Sampling a function `f : ℝ → ℂ` at the `N` cell-centered Neumann grid points. -/
noncomputable def neumannSample (N : ℕ) (H : ℝ) (f : ℝ → ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ f (neumannGridPoint N H j)

/-- Definitional unfolding of `neumannSample`. -/
theorem neumannSample_def (N : ℕ) (H : ℝ) (f : ℝ → ℂ) :
    neumannSample N H f = WithLp.toLp 2 fun j : Fin N ↦ f (neumannGridPoint N H j) := by rfl

/-- Coordinate evaluation of `neumannSample`. -/
@[simp, grind =] theorem neumannSample_apply (N : ℕ) (H : ℝ) (f : ℝ → ℂ) (j : Fin N) :
    neumannSample N H f j = f (neumannGridPoint N H j) := by rfl

/-- Sampling the `k`-th Neumann cosine mode at cell-centered nodes equals `√(N / H)` times the
`k`-th column of `dctTwoMatrixC N`. -/
theorem neumannSample_neumannCosineModeFun (N : ℕ) {H : ℝ} (hH : 0 < H) (k : Fin N) :
    neumannSample N H (neumannCosineModeFun H k.1) =
      WithLp.toLp 2 fun j : Fin N ↦
        ((Real.sqrt ((N : ℝ) / H) : ℝ) : ℂ) * dctTwoMatrixC N j k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  ext j; rw [neumannSample_apply, neumannCosineModeFun_apply, neumannGridPoint_def, PiLp.toLp_apply,
    dctTwoMatrixC_apply, Matrix.dctTwoMatrix_apply, Matrix.discreteCosineMode_apply]
  have harg : (k.1 : ℝ) * Real.pi * (((2 * (j.1 : ℝ) + 1) * H) / (2 * (N : ℝ))) / H =
      ((2 * (j.1 : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ)) := by
    field_simp [hH.ne', hN_pos.ne']
  have hwt : Real.sqrt ((N : ℝ) / H) *
      (if k.1 = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) =
      neumannCosineWeight H k.1 := by
    rw [neumannCosineWeight_def]
    split_ifs <;> · rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [harg, ← Complex.ofReal_mul, ← mul_assoc, hwt]

/-- Applying `(dctTwoUnitary N).symm` to the sampled `k`-th Neumann cosine mode yields
`√(N / H) • EuclideanSpace.single k 1`. -/
theorem dctTwoUnitary_symm_neumannSample_mode (N : ℕ) {H : ℝ} (hH : 0 < H) (k : Fin N) :
    (dctTwoUnitary N).symm (neumannSample N H (neumannCosineModeFun H k.1)) =
      ((Real.sqrt ((N : ℝ) / H) : ℝ) : ℂ) • EuclideanSpace.single k 1 := by
  rw [dctTwoUnitary_def, neumannSample_neumannCosineModeFun N hH k]
  exact unitary_symm_col_smul (dctTwoMatrixC N) (dctTwoMatrixC_mem_unitaryGroup N) _ k

/-- Exact commutation of `dctIsovelOp` with cell-centered grid sampling of `1 + b̃ ∂_z²` on every
resolved Neumann cosine mode `neumannCosineModeFun H k.1`. -/
theorem dctIsovelOp_neumannSample_eq_helmholtz (N : ℕ) {H : ℝ} (hH : 0 < H) (bTilde : ℂ)
    (k : Fin N) :
    dctIsovelOp N H bTilde (neumannSample N H (neumannCosineModeFun H k.1)) =
      neumannSample N H (fun z ↦ neumannCosineModeFun H k.1 z +
        bTilde * iteratedDeriv 2 (neumannCosineModeFun H k.1) z) := by
  rw [dctIsovelOp_def, unitary_conj_diag_eq_smul (dctTwoUnitary N) _ _
    (dctTwoUnitary_symm_neumannSample_mode N hH k)]
  ext j; rw [PiLp.smul_apply, neumannSample_apply, neumannSample_apply, smul_eq_mul,
    neumannCosineModeFun_helmholtz_eq]

end DiscreteNeumannDCT

end Papers.arxiv_2511_03343
