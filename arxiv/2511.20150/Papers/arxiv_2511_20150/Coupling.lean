module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Michael Günther, Daniel
   Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems",
   arXiv:2511.20150v1, https://arxiv.org/abs/2511.20150. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20150.Defs

import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# Structure-Preserving Coupling of Port-Hamiltonian ODE Systems (Section 3)

Formalizes Section 3 (`\label{sec:coupling}`) of Ehrhardt, Günther, and Ševčovič,
"Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems" (`arXiv:2511.20150v1`),
under standard Lean axioms.

## Main declarations

- **Block-indexed slicing and concatenation**: `Papers.«arxiv-2511.20150».sigmaSlice`,
  `Papers.«arxiv-2511.20150».sigmaConcat`,
  `Papers.«arxiv-2511.20150».posSemidef_blockDiagonal'_iff`,
  `Papers.«arxiv-2511.20150».blockDiagonal'_transpose_eq_neg_iff`.
- **Coupled pHODE subsystems and monolithic condensation (`\eqref{cond.ph.dae}`)**:
  `Papers.«arxiv-2511.20150».coupledDomain`, `Papers.«arxiv-2511.20150».coupledE`,
  `Papers.«arxiv-2511.20150».coupledJ`, `Papers.«arxiv-2511.20150».coupledR`,
  `Papers.«arxiv-2511.20150».coupledBHat`, `Papers.«arxiv-2511.20150».coupledBBar`,
  `Papers.«arxiv-2511.20150».coupledH`, `Papers.«arxiv-2511.20150».coupledZ`,
  `Papers.«arxiv-2511.20150».coupledGradH`,
  `Papers.«arxiv-2511.20150».coupled_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».coupledJ_offDiag_block`,
  `Papers.«arxiv-2511.20150».IsCoupledSubsystemTrajectoryOn`,
  `Papers.«arxiv-2511.20150».coupled_trajectory_iff`,
  `Papers.«arxiv-2511.20150».coupled_internal_power_eq_zero`,
  `Papers.«arxiv-2511.20150».coupled_residual_erratum`.
- **Symmetric/skew-symmetric splitting (`\label{remark1}`)**: `Papers.«arxiv-2511.20150».symPart`,
  `Papers.«arxiv-2511.20150».skewPart`, `Papers.«arxiv-2511.20150».coupledJSymmSkew`,
  `Papers.«arxiv-2511.20150».coupledRSymmSkew`,
  `Papers.«arxiv-2511.20150».coupledJSymmSkew_sub_coupledRSymmSkew`,
  `Papers.«arxiv-2511.20150».coupledSymmSkew_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».coupledSymmSkew_isSpecialPHSystem_of_posSemidef`,
  `Papers.«arxiv-2511.20150».coupledSymmSkew_trajectory_iff`,
  `Papers.«arxiv-2511.20150».not_posSemidef_coupledRSymmSkew_witness`.
- **General linear coupling DAE lifting (`\label{remark2}`, `\eqref{eq.equiv.dae}`)**:
  `Papers.«arxiv-2511.20150».equivDaeJ`, `Papers.«arxiv-2511.20150».equivDaeR`,
  `Papers.«arxiv-2511.20150».equivDaeB`, `Papers.«arxiv-2511.20150».equivDaeB_def`,
  `Papers.«arxiv-2511.20150».equivDaeB_mulVec`,
  `Papers.«arxiv-2511.20150».equivDaeB_transpose_mulVec`,
  `Papers.«arxiv-2511.20150».equivDaeJ_transpose_eq_neg`,
  `Papers.«arxiv-2511.20150».equivDaeR_posSemidef`,
  `Papers.«arxiv-2511.20150».equivDae_eq_iff`,
  `Papers.«arxiv-2511.20150».equivDae_eq_iff_port`,
  `Papers.«arxiv-2511.20150».equivDae_of_remark1`.

## Source correspondence

From `arXiv_preprint.tex` (Section `\label{sec:coupling}`):
- `\eqref{eq:split-input-output}` and `\eqref{cond.ph.dae}` (lines 225–266):
  `coupled_isSpecialPHSystem`, `coupledJ_offDiag_block`, `coupled_trajectory_iff`,
  `coupled_internal_power_eq_zero`.
- Remark `\label{remark1}` (lines 268–280): `symPart`, `skewPart`, `coupledJSymmSkew`,
  `coupledRSymmSkew`, `coupledSymmSkew_isSpecialPHSystem`,
  `coupledSymmSkew_isSpecialPHSystem_of_posSemidef`, `coupledSymmSkew_trajectory_iff`.
- Remark `\label{remark2}` and `\eqref{eq.equiv.dae}` (lines 282–311): `equivDaeJ`, `equivDaeR`,
  `equivDaeB`, `equivDaeJ_transpose_eq_neg`, `equivDaeR_posSemidef`, `equivDae_eq_iff`,
  `equivDae_eq_iff_port`, `equivDae_of_remark1`.

## Formalization notes

- At `arXiv_preprint.tex:228`, the subsystem equation includes an additive term `+ r_i(x_i)`
  even though `\eqref{pHODE.special}` and `\eqref{cond.ph.dae}` have no time-flow vector `r`;
  for `r_i ≠ 0` the condensed system differs by `r` (`coupled_residual_erratum`), so `r_i = 0`.
- At `arXiv_preprint.tex:244,248`, `\hat{u}_k, \hat{y}_k` denotes `\hat{u}_s, \hat{y}_s`; at
  `arXiv_preprint.tex:263`, `\hat{B}` denotes `\diag(\hat{B}_1,...,\hat{B}_s)`; at
  `arXiv_preprint.tex:266`, "Schur complement B C Bᵀ" refers to the off-diagonal coupling block
  `-\hat{B}\hat{C}\hat{B}ᵀ`. See `Papers/arxiv-2511.20150/README.md`.
-/

public section

namespace Papers.arxiv_2511_20150

open Matrix
open scoped Matrix

/-! ### 1. Block-indexed vector slicing, concatenation, and matrix algebra -/

section SigmaBlocks

variable {ι : Type*} {n : ι → Type*}

/-- Extract the `i`-th subsystem slice `a ↦ x ⟨i, a⟩` from a stacked vector on `Σ i, n i`. -/
@[expose] def sigmaSlice (x : (Σ i, n i) → ℝ) (i : ι) : n i → ℝ :=
  fun a ↦ x ⟨i, a⟩

/-- Definitional expansion of `sigmaSlice`. -/
theorem sigmaSlice_def (x : (Σ i, n i) → ℝ) (i : ι) :
    sigmaSlice x i = fun a ↦ x ⟨i, a⟩ := rfl

@[simp, grind =]
theorem sigmaSlice_apply (x : (Σ i, n i) → ℝ) (i : ι) (a : n i) :
    sigmaSlice x i a = x ⟨i, a⟩ := rfl

/-- Concatenate a family of subsystem vectors `v i : n i → ℝ` into a vector on `Σ i, n i`. -/
@[expose] def sigmaConcat (v : ∀ i, n i → ℝ) : (Σ i, n i) → ℝ :=
  fun p ↦ v p.1 p.2

/-- Definitional expansion of `sigmaConcat`. -/
theorem sigmaConcat_def (v : ∀ i, n i → ℝ) :
    sigmaConcat v = fun p ↦ v p.1 p.2 := rfl

@[simp, grind =]
theorem sigmaConcat_apply (v : ∀ i, n i → ℝ) (p : Σ i, n i) :
    sigmaConcat v p = v p.1 p.2 := rfl

@[simp, grind =]
theorem sigmaSlice_sigmaConcat (v : ∀ i, n i → ℝ) (i : ι) :
    sigmaSlice (sigmaConcat v) i = v i := rfl

@[simp, grind =]
theorem sigmaConcat_sigmaSlice (x : (Σ i, n i) → ℝ) :
    sigmaConcat (sigmaSlice x) = x := rfl

/-- Dot product of two stacked vectors decomposes as the sum of subsystem dot products. -/
theorem dotProduct_sigmaConcat [Fintype ι] [∀ i, Fintype (n i)]
    (u v : ∀ i, n i → ℝ) :
    sigmaConcat u ⬝ᵥ sigmaConcat v = ∑ i : ι, u i ⬝ᵥ v i := by
  simp only [dotProduct, sigmaConcat_apply, Fintype.sum_sigma]

/-- Block-diagonal matrix-vector multiplication acts componentwise on each subsystem slice. -/
theorem blockDiagonal'_mulVec [Fintype ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℝ) (v : (Σ i, n i) → ℝ) :
    (Matrix.blockDiagonal' M) *ᵥ v = sigmaConcat (fun i ↦ M i *ᵥ sigmaSlice v i) := by
  ext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, sigmaConcat_apply, sigmaSlice_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply]
    simp only [↓reduceDIte, cast_eq]
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply]
    have hne : i ≠ j := hji.symm
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-diagonal matrix-vector multiplication on `sigmaConcat`. -/
@[simp, grind =]
theorem blockDiagonal'_mulVec_sigmaConcat [Fintype ι] [DecidableEq ι] {m : ι → Type*}
    [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℝ) (v : ∀ i, n i → ℝ) :
    (Matrix.blockDiagonal' M) *ᵥ sigmaConcat v = sigmaConcat (fun i ↦ M i *ᵥ v i) := by
  rw [blockDiagonal'_mulVec]
  rfl

/-- Skew-symmetry of a block-diagonal matrix is equivalent to skew-symmetry of every block. -/
theorem blockDiagonal'_transpose_eq_neg_iff [DecidableEq ι]
    (J : ∀ i, Matrix (n i) (n i) ℝ) :
    (Matrix.blockDiagonal' J)ᵀ = -Matrix.blockDiagonal' J ↔ ∀ i, (J i)ᵀ = -J i := by
  constructor
  · intro h i
    ext a b
    have hij := congrArg (fun M : Matrix (Σ k, n k) (Σ k, n k) ℝ ↦ M ⟨i, a⟩ ⟨i, b⟩) h
    simpa [Matrix.blockDiagonal'_apply] using hij
  · intro hJ
    rw [Matrix.blockDiagonal'_transpose]
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.blockDiagonal'_apply] using
        congrArg (fun M : Matrix (n i) (n i) ℝ ↦ M a b) (hJ i)
    · simp [Matrix.blockDiagonal'_apply, hij]

/-- Positive semidefiniteness of a block-diagonal matrix is equivalent to positive
semidefiniteness of every diagonal block. -/
theorem posSemidef_blockDiagonal'_iff [Finite ι] [DecidableEq ι] [∀ i, Finite (n i)]
    (R : ∀ i, Matrix (n i) (n i) ℝ) :
    (Matrix.blockDiagonal' R).PosSemidef ↔ ∀ i, (R i).PosSemidef := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (n i)
  constructor
  · intro hR i
    have hsub := hR.submatrix (Sigma.mk i)
    have heq : (Matrix.blockDiagonal' R).submatrix (Sigma.mk i) (Sigma.mk i) = R i := by
      ext a b
      simp [Matrix.blockDiagonal'_apply]
    rwa [heq] at hsub
  · intro hR
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
        Matrix.blockDiagonal'_transpose]
      congr 1
      ext i a b
      have hsym : (R i)ᵀ = R i := by
        simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using (hR i).isHermitian
      exact congrArg (fun M : Matrix (n i) (n i) ℝ ↦ M a b) hsym
    · simp only [star_trivial]
      have hx : x = sigmaConcat (sigmaSlice x) := rfl
      rw [hx, blockDiagonal'_mulVec_sigmaConcat, dotProduct_sigmaConcat]
      exact Finset.sum_nonneg fun i _ ↦ by
        simpa only [star_trivial] using (hR i).dotProduct_mulVec_nonneg (sigmaSlice x i)

/-- A continuous linear projection extracting the `i`-th slice from `(Σ i, n i) → ℝ`. -/
private noncomputable def sigmaSliceCLM [Fintype ι] [∀ i, Fintype (n i)] (i : ι) :
    ((Σ k, n k) → ℝ) →L[ℝ] (n i → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ sigmaSlice x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasFDerivAt_sum_sigma [Fintype ι] [∀ i, Fintype (n i)]
    {H : ∀ i, (n i → ℝ) → ℝ} {gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {x : (Σ i, n i) → ℝ}
    (hH : ∀ i, HasFDerivAt (H i) (Dynamics.dotProductCLM (gradH i (sigmaSlice x i)))
      (sigmaSlice x i)) :
    HasFDerivAt (fun y : (Σ i, n i) → ℝ ↦ ∑ i : ι, H i (sigmaSlice y i))
      (Dynamics.dotProductCLM (sigmaConcat (fun i ↦ gradH i (sigmaSlice x i)))) x := by
  have hterm : ∀ i : ι,
      HasFDerivAt (fun y : (Σ k, n k) → ℝ ↦ H i (sigmaSlice y i))
        ((Dynamics.dotProductCLM (gradH i (sigmaSlice x i))).comp (sigmaSliceCLM i)) x :=
    fun i ↦ (hH i).comp x (sigmaSliceCLM i).hasFDerivAt
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext h
  simp only [sum_apply, ContinuousLinearMap.comp_apply, Dynamics.dotProductCLM_apply]
  change (∑ i : ι, gradH i (sigmaSlice x i) ⬝ᵥ sigmaSlice h i) =
    sigmaConcat (fun i ↦ gradH i (sigmaSlice x i)) ⬝ᵥ h
  conv_rhs => rw [show h = sigmaConcat (sigmaSlice h) from rfl, dotProduct_sigmaConcat]

end SigmaBlocks

/-! ### 2. Coupled pHODE subsystems and monolithic condensation (`\eqref{cond.ph.dae}`) -/

section Coupling

variable {ι : Type*} {n mHat mBar : ι → Type*}

/-- Stacked state domain `{x | ∀ i, sigmaSlice x i ∈ X i}` for coupled subsystems. -/
def coupledDomain (X : ∀ i, Set (n i → ℝ)) : Set ((Σ i, n i) → ℝ) :=
  {x | ∀ i, sigmaSlice x i ∈ X i}

@[simp, grind =]
theorem mem_coupledDomain_iff {X : ∀ i, Set (n i → ℝ)} {x : (Σ i, n i) → ℝ} :
    x ∈ coupledDomain X ↔ ∀ i, sigmaSlice x i ∈ X i := Iff.rfl

/-- Block-diagonal flow matrix `E(x) = diag(E₁(x₁), ..., E_s(x_s))`. -/
def coupledE [DecidableEq ι] (E : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ E i (sigmaSlice x i))

/-- Definitional expansion of `coupledE`. -/
theorem coupledE_def [DecidableEq ι] (E : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledE E x = Matrix.blockDiagonal' (fun i ↦ E i (sigmaSlice x i)) := by rfl

/-- Block-diagonal dissipation matrix `R(x) = diag(R₁(x₁), ..., R_s(x_s))`. -/
def coupledR [DecidableEq ι] (R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ R i (sigmaSlice x i))

/-- Definitional expansion of `coupledR`. -/
theorem coupledR_def [DecidableEq ι] (R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledR R x = Matrix.blockDiagonal' (fun i ↦ R i (sigmaSlice x i)) := by rfl

/-- Block-diagonal internal coupling port matrix `B_hat(x) = diag(B_hat₁(x₁), ..., B_hat_s(x_s))`.
-/
def coupledBHat [DecidableEq ι] (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, mHat i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ BHat i (sigmaSlice x i))

/-- Definitional expansion of `coupledBHat`. -/
theorem coupledBHat_def [DecidableEq ι] (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledBHat BHat x = Matrix.blockDiagonal' (fun i ↦ BHat i (sigmaSlice x i)) := by rfl

/-- Block-diagonal external port matrix `B_bar(x) = diag(B_bar₁(x₁), ..., B_bar_s(x_s))`. -/
def coupledBBar [DecidableEq ι] (BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, mBar i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ BBar i (sigmaSlice x i))

/-- Definitional expansion of `coupledBBar`. -/
theorem coupledBBar_def [DecidableEq ι] (BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledBBar BBar x = Matrix.blockDiagonal' (fun i ↦ BBar i (sigmaSlice x i)) := by rfl

/-- Condensed interconnection matrix
`J(x) = diag(J₁(x₁), ..., J_s(x_s)) - B_hat(x) C_hat B_hat(x)ᵀ`. -/
def coupledJ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (mHat i)]
    (J : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) -
    coupledBHat BHat x * CHat * (coupledBHat BHat x)ᵀ

/-- Definitional expansion of `coupledJ`. -/
theorem coupledJ_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (mHat i)]
    (J : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledJ J BHat CHat x =
      Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) -
        coupledBHat BHat x * CHat * (coupledBHat BHat x)ᵀ := by rfl

/-- Total Hamiltonian `H(x) = ∑ i, H_i(x_i)` of the coupled system. -/
def coupledH [Fintype ι] (H : ∀ i, (n i → ℝ) → ℝ) (x : (Σ i, n i) → ℝ) : ℝ :=
  ∑ i : ι, H i (sigmaSlice x i)

/-- Definitional expansion of `coupledH`. -/
theorem coupledH_def [Fintype ι] (H : ∀ i, (n i → ℝ) → ℝ) (x : (Σ i, n i) → ℝ) :
    coupledH H x = ∑ i : ι, H i (sigmaSlice x i) := by rfl

/-- Stacked effort vector `z(x)` built from subsystem efforts `z_i(x_i)`. -/
def coupledZ (z : ∀ i, (n i → ℝ) → (n i → ℝ)) (x : (Σ i, n i) → ℝ) :
    (Σ i, n i) → ℝ :=
  sigmaConcat (fun i ↦ z i (sigmaSlice x i))

/-- Definitional expansion of `coupledZ`. -/
theorem coupledZ_def (z : ∀ i, (n i → ℝ) → (n i → ℝ)) (x : (Σ i, n i) → ℝ) :
    coupledZ z x = sigmaConcat (fun i ↦ z i (sigmaSlice x i)) := by rfl

/-- Stacked gradient vector `gradH(x)` built from subsystem gradients `gradH_i(x_i)`. -/
def coupledGradH (gradH : ∀ i, (n i → ℝ) → (n i → ℝ)) (x : (Σ i, n i) → ℝ) :
    (Σ i, n i) → ℝ :=
  sigmaConcat (fun i ↦ gradH i (sigmaSlice x i))

/-- Definitional expansion of `coupledGradH`. -/
theorem coupledGradH_def (gradH : ∀ i, (n i → ℝ) → (n i → ℝ)) (x : (Σ i, n i) → ℝ) :
    coupledGradH gradH x = sigmaConcat (fun i ↦ gradH i (sigmaSlice x i)) := by rfl

/-- Skew-symmetric coupling (`CHatᵀ = -CHat`) of special pHODE subsystems yields a special pHODE
system on the joint state space `Σ i, n i`. -/
theorem coupled_isSpecialPHSystem [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)]
    {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {z gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hSub : ∀ i, IsSpecialPHSystem (X i) (E i) (J i) (R i) (H i) (z i) (gradH i))
    (hC : CHatᵀ = -CHat) :
    IsSpecialPHSystem (coupledDomain X)
      (coupledE E) (coupledJ J BHat CHat) (coupledR R)
      (coupledH H) (coupledZ z) (coupledGradH gradH) := by
  have hSub' := fun i ↦ isSpecialPHSystem_iff.mp (hSub i)
  refine isSpecialPHSystem_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coupledJ_def, transpose_sub, neg_sub]
    have hJdiag : (Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)))ᵀ =
        -Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) :=
      (blockDiagonal'_transpose_eq_neg_iff _).mpr fun i ↦ (hSub' i).1 _ (hx i)
    have hB := Dynamics.congruence_skewSymm hC (coupledBHat BHat x)ᵀ
    rw [transpose_transpose] at hB
    rw [hJdiag, hB]
    abel
  · rw [coupledR_def]
    exact (posSemidef_blockDiagonal'_iff _).mpr fun i ↦ (hSub' i).2.1 _ (hx i)
  · have heq : coupledH H = fun y ↦ ∑ i : ι, H i (sigmaSlice y i) := funext (coupledH_def H)
    rw [heq, coupledGradH_def]
    exact hasFDerivAt_sum_sigma fun i ↦ (hSub' i).2.2.1 _ (hx i)
  · rw [coupledE_def, coupledZ_def, coupledGradH_def, Matrix.blockDiagonal'_transpose,
      blockDiagonal'_mulVec_sigmaConcat]
    congr 1
    ext i a
    exact congrFun ((hSub' i).2.2.2 _ (hx i)) a

/-- For distinct blocks `i ≠ j`, the `(i, j)` off-diagonal block of `coupledJ` equals
`-BHat_i(x_i) * CHat_{i,j} * BHat_j(x_j)ᵀ`. -/
theorem coupledJ_offDiag_block [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (mHat i)]
    (J : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) {i j : ι} (hij : i ≠ j) :
    (coupledJ J BHat CHat x).submatrix (Sigma.mk i) (Sigma.mk j) =
      -(BHat i (sigmaSlice x i) *
        (CHat.submatrix (Sigma.mk i) (Sigma.mk j)) *
        (BHat j (sigmaSlice x j))ᵀ) := by
  rw [coupledJ_def, coupledBHat_def]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.blockDiagonal'_apply, hij, ↓reduceDIte, zero_sub]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.blockDiagonal'_transpose]
  conv_lhs => rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    · intro k _ hki
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hne : i ≠ k := hki.symm
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlj
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply, hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Trajectory predicate for `s` coupled special pHODE subsystems with internal coupling
`uHat + CHat *ᵥ yHat = 0`. -/
def IsCoupledSubsystemTrajectoryOn [Fintype ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [∀ i, Fintype (mBar i)]
    (I : Set ℝ) (X : ∀ i, Set (n i → ℝ))
    (E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (z : ∀ i, (n i → ℝ) → (n i → ℝ))
    (xSub : ∀ i, ℝ → n i → ℝ)
    (uHat yHat : ℝ → (Σ i, mHat i) → ℝ)
    (uBar yBar : ℝ → (Σ i, mBar i) → ℝ) : Prop :=
  (∀ i, ∀ t ∈ I, xSub i t ∈ X i) ∧
  (∀ i, ∀ t ∈ I, DifferentiableAt ℝ (xSub i) t) ∧
  (∀ i, ∀ t ∈ I,
    E i (xSub i t) *ᵥ deriv (xSub i) t =
      (J i (xSub i t) - R i (xSub i t)) *ᵥ z i (xSub i t) +
      BHat i (xSub i t) *ᵥ sigmaSlice (uHat t) i +
      BBar i (xSub i t) *ᵥ sigmaSlice (uBar t) i) ∧
  (∀ i, ∀ t ∈ I, sigmaSlice (yHat t) i = (BHat i (xSub i t))ᵀ *ᵥ z i (xSub i t)) ∧
  (∀ i, ∀ t ∈ I, sigmaSlice (yBar t) i = (BBar i (xSub i t))ᵀ *ᵥ z i (xSub i t)) ∧
  (∀ t ∈ I, uHat t + CHat *ᵥ yHat t = 0)

@[simp, grind =]
theorem isCoupledSubsystemTrajectoryOn_iff [Fintype ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [∀ i, Fintype (mBar i)]
    {I : Set ℝ} {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {xSub : ∀ i, ℝ → n i → ℝ}
    {uHat yHat : ℝ → (Σ i, mHat i) → ℝ}
    {uBar yBar : ℝ → (Σ i, mBar i) → ℝ} :
    IsCoupledSubsystemTrajectoryOn I X E J R BHat BBar CHat z xSub uHat yHat uBar yBar ↔
      (∀ i, ∀ t ∈ I, xSub i t ∈ X i) ∧
      (∀ i, ∀ t ∈ I, DifferentiableAt ℝ (xSub i) t) ∧
      (∀ i, ∀ t ∈ I,
        E i (xSub i t) *ᵥ deriv (xSub i) t =
          (J i (xSub i t) - R i (xSub i t)) *ᵥ z i (xSub i t) +
          BHat i (xSub i t) *ᵥ sigmaSlice (uHat t) i +
          BBar i (xSub i t) *ᵥ sigmaSlice (uBar t) i) ∧
      (∀ i, ∀ t ∈ I, sigmaSlice (yHat t) i = (BHat i (xSub i t))ᵀ *ᵥ z i (xSub i t)) ∧
      (∀ i, ∀ t ∈ I, sigmaSlice (yBar t) i = (BBar i (xSub i t))ᵀ *ᵥ z i (xSub i t)) ∧
      (∀ t ∈ I, uHat t + CHat *ᵥ yHat t = 0) := Iff.rfl

private lemma differentiableAt_sigmaConcat_iff
    {xSub : ∀ i, ℝ → n i → ℝ} {t : ℝ} :
    DifferentiableAt ℝ (fun τ ↦ sigmaConcat (fun i ↦ xSub i τ)) t ↔
      ∀ i, DifferentiableAt ℝ (xSub i) t := by
  rw [differentiableAt_pi]
  constructor
  · intro h i
    rw [differentiableAt_pi]
    exact fun a ↦ h ⟨i, a⟩
  · intro h ⟨i, a⟩
    exact (differentiableAt_pi.mp (h i)) a

private lemma hasDerivAt_eval {α : Type*} [Finite α] {g : ℝ → α → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (a : α) :
    HasDerivAt (fun τ ↦ g τ a) (deriv g t a) t := by
  let := Fintype.ofFinite α
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt t
    hg.hasDerivAt

private lemma deriv_sigmaConcat [Finite ι] [∀ i, Finite (n i)]
    {xSub : ∀ i, ℝ → n i → ℝ} {t : ℝ}
    (hDiff : ∀ i, DifferentiableAt ℝ (xSub i) t) :
    deriv (fun τ ↦ sigmaConcat (fun i ↦ xSub i τ)) t =
      sigmaConcat (fun i ↦ deriv (xSub i) t) := by
  have hfull : DifferentiableAt ℝ (fun τ ↦ sigmaConcat (fun i ↦ xSub i τ)) t :=
    differentiableAt_sigmaConcat_iff.mpr hDiff
  ext ⟨i, a⟩
  exact (hasDerivAt_eval hfull ⟨i, a⟩).unique (hasDerivAt_eval (hDiff i) a)

/-- Analytic equivalence between the coupled system of `s` pHODE subsystems and the condensed
monolithic pHODE `\eqref{cond.ph.dae}`:
a curve `x` solves the condensed pHODE if and only if its subsystem slices (with internal port
variables `yHat = B_hatᵀ z` and `uHat = -CHat *ᵥ yHat`) solve the coupled subsystem equations. -/
theorem coupled_trajectory_iff [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [∀ i, Fintype (mBar i)]
    {I : Set ℝ} {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {x : ℝ → (Σ i, n i) → ℝ}
    {uBar yBar : ℝ → (Σ i, mBar i) → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain X)
        (coupledE E) (coupledJ J BHat CHat) (coupledR R) (coupledBBar BBar)
        (coupledZ z) x uBar yBar ↔
      ∃ (uHat yHat : ℝ → (Σ i, mHat i) → ℝ),
        IsCoupledSubsystemTrajectoryOn I X E J R BHat BBar CHat z
          (fun i t ↦ sigmaSlice (x t) i) uHat yHat uBar yBar := by
  constructor
  · intro hTraj
    obtain ⟨hxX, hDiff, hOde, hyBar⟩ := isSpecialPHTrajectoryOn_iff.mp hTraj
    let yHat : ℝ → (Σ i, mHat i) → ℝ :=
      fun t ↦ (coupledBHat BHat (x t))ᵀ *ᵥ coupledZ z (x t)
    let uHat : ℝ → (Σ i, mHat i) → ℝ := fun t ↦ -CHat *ᵥ yHat t
    refine ⟨uHat, yHat, fun i t ht ↦ hxX t ht i, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t ht
      have hds : DifferentiableAt ℝ (fun τ ↦ sigmaConcat (fun j ↦ sigmaSlice (x τ) j)) t :=
        hDiff t ht
      exact (differentiableAt_sigmaConcat_iff.mp hds) i
    · intro i t ht
      have hds : DifferentiableAt ℝ (fun τ ↦ sigmaConcat (fun j ↦ sigmaSlice (x τ) j)) t :=
        hDiff t ht
      have hSubDiff : ∀ j, DifferentiableAt ℝ (fun τ ↦ sigmaSlice (x τ) j) t :=
        differentiableAt_sigmaConcat_iff.mp hds
      have hderiv := deriv_sigmaConcat hSubDiff
      have hOde_t := hOde t ht
      change coupledE E (x t) *ᵥ deriv (fun τ ↦ sigmaConcat (fun j ↦ sigmaSlice (x τ) j)) t =
          (coupledJ J BHat CHat (x t) - coupledR R (x t)) *ᵥ coupledZ z (x t) +
            coupledBBar BBar (x t) *ᵥ uBar t at hOde_t
      rw [hderiv, coupledE_def, coupledJ_def, coupledR_def, coupledBBar_def, coupledZ_def]
        at hOde_t
      have hcongr := congrArg (fun v ↦ sigmaSlice v i) hOde_t
      simp only [blockDiagonal'_mulVec_sigmaConcat, sigmaSlice_sigmaConcat] at hcongr
      rw [sub_right_comm, sub_eq_add_neg (Matrix.blockDiagonal' _ - Matrix.blockDiagonal' _),
        add_mulVec] at hcongr
      have hblockJ : (Matrix.blockDiagonal' (fun j ↦ J j (sigmaSlice (x t) j)) -
            Matrix.blockDiagonal' (fun j ↦ R j (sigmaSlice (x t) j))) *ᵥ
            sigmaConcat (fun j ↦ z j (sigmaSlice (x t) j)) =
          sigmaConcat (fun j ↦
            (J j (sigmaSlice (x t) j) - R j (sigmaSlice (x t) j)) *ᵥ
              z j (sigmaSlice (x t) j)) := by
        rw [sub_mulVec, blockDiagonal'_mulVec_sigmaConcat, blockDiagonal'_mulVec_sigmaConcat]
        ext ⟨j, a⟩
        simp only [Pi.sub_apply, sigmaConcat_apply, sub_mulVec]
      have hu : uHat t = -(CHat *ᵥ yHat t) := by simp only [uHat, neg_mulVec]
      have hC_term :
          -(coupledBHat BHat (x t) * CHat * (coupledBHat BHat (x t))ᵀ) *ᵥ
            sigmaConcat (fun j ↦ z j (sigmaSlice (x t) j)) =
          sigmaConcat (fun j ↦ BHat j (sigmaSlice (x t) j) *ᵥ sigmaSlice (uHat t) j) := by
        rw [neg_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        have hy_eq : (coupledBHat BHat (x t))ᵀ *ᵥ
            sigmaConcat (fun j ↦ z j (sigmaSlice (x t) j)) = yHat t := rfl
        rw [hy_eq, ← mulVec_neg, ← hu, coupledBHat_def]
        exact blockDiagonal'_mulVec _ _
      have hB' : Matrix.blockDiagonal' (fun j ↦ BBar j (sigmaSlice (x t) j)) *ᵥ uBar t =
          sigmaConcat (fun j ↦ BBar j (sigmaSlice (x t) j) *ᵥ sigmaSlice (uBar t) j) :=
        blockDiagonal'_mulVec _ _
      rw [hblockJ, hC_term, hB'] at hcongr
      ext a
      simpa only [sigmaConcat_apply, sigmaSlice_apply, Pi.add_apply] using congrFun hcongr a
    · intro i t ht
      have hy : yHat t = (coupledBHat BHat (x t))ᵀ *ᵥ coupledZ z (x t) := rfl
      rw [hy, coupledBHat_def, coupledZ_def, Matrix.blockDiagonal'_transpose,
        blockDiagonal'_mulVec_sigmaConcat]
      rfl
    · intro i t ht
      have hy := hyBar t ht
      rw [coupledBBar_def, coupledZ_def, Matrix.blockDiagonal'_transpose,
        blockDiagonal'_mulVec_sigmaConcat] at hy
      exact congrArg (fun v ↦ sigmaSlice v i) hy
    · intro t _
      simp only [uHat, neg_mulVec, neg_add_cancel]
  · rintro ⟨uHat, yHat, hxX, hDiff, hOdeSub, hyHat, hyBar, hCoup⟩
    refine isSpecialPHTrajectoryOn_iff.mpr
      ⟨fun t ht i ↦ hxX i t ht, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact differentiableAt_sigmaConcat_iff.mpr fun i ↦ hDiff i t ht
    · have hSubDiff : ∀ i, DifferentiableAt ℝ (fun τ ↦ sigmaSlice (x τ) i) t := fun i ↦ hDiff i t ht
      have hderiv := deriv_sigmaConcat hSubDiff
      change coupledE E (x t) *ᵥ deriv (fun τ ↦ sigmaConcat (fun j ↦ sigmaSlice (x τ) j)) t =
          (coupledJ J BHat CHat (x t) - coupledR R (x t)) *ᵥ coupledZ z (x t) +
            coupledBBar BBar (x t) *ᵥ uBar t
      rw [hderiv, coupledE_def, coupledJ_def, coupledR_def, coupledBBar_def, coupledZ_def]
      rw [blockDiagonal'_mulVec_sigmaConcat]
      have hy_eq : (coupledBHat BHat (x t))ᵀ *ᵥ
          sigmaConcat (fun i ↦ z i (sigmaSlice (x t) i)) = yHat t := by
        rw [coupledBHat_def, Matrix.blockDiagonal'_transpose, blockDiagonal'_mulVec_sigmaConcat]
        ext ⟨i, k⟩
        exact congrFun (hyHat i t ht).symm k
      have hu_eq : uHat t = -(CHat *ᵥ yHat t) := eq_neg_of_add_eq_zero_left (hCoup t ht)
      have hC_term :
          -(coupledBHat BHat (x t) * CHat * (coupledBHat BHat (x t))ᵀ) *ᵥ
            sigmaConcat (fun i ↦ z i (sigmaSlice (x t) i)) =
          sigmaConcat (fun i ↦ BHat i (sigmaSlice (x t) i) *ᵥ sigmaSlice (uHat t) i) := by
        rw [neg_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hy_eq, ← mulVec_neg,
          ← hu_eq, coupledBHat_def]
        exact blockDiagonal'_mulVec _ _
      ext ⟨i, a⟩
      have hOde_i := congrFun (hOdeSub i t ht) a
      have hslice : sigmaConcat (fun j ↦ E j (sigmaSlice (x t) j) *ᵥ
          deriv (fun τ ↦ sigmaSlice (x τ) j) t) ⟨i, a⟩ =
          (E i (sigmaSlice (x t) i) *ᵥ deriv (fun τ ↦ sigmaSlice (x τ) i) t) a := rfl
      rw [hslice, hOde_i]
      have hrhs_eq :
          ((Matrix.blockDiagonal' (fun j ↦ J j (sigmaSlice (x t) j)) -
              coupledBHat BHat (x t) * CHat * (coupledBHat BHat (x t))ᵀ -
              Matrix.blockDiagonal' (fun j ↦ R j (sigmaSlice (x t) j))) *ᵥ
              sigmaConcat (fun j ↦ z j (sigmaSlice (x t) j)) +
            Matrix.blockDiagonal' (fun j ↦ BBar j (sigmaSlice (x t) j)) *ᵥ uBar t) ⟨i, a⟩ =
          ((J i (sigmaSlice (x t) i) - R i (sigmaSlice (x t) i)) *ᵥ z i (sigmaSlice (x t) i) +
            BHat i (sigmaSlice (x t) i) *ᵥ sigmaSlice (uHat t) i +
            BBar i (sigmaSlice (x t) i) *ᵥ sigmaSlice (uBar t) i) a := by
        rw [sub_right_comm, sub_eq_add_neg (Matrix.blockDiagonal' _ - Matrix.blockDiagonal' _),
          add_mulVec, sub_mulVec, hC_term, blockDiagonal'_mulVec_sigmaConcat,
          blockDiagonal'_mulVec_sigmaConcat, blockDiagonal'_mulVec]
        simp only [Pi.add_apply, Pi.sub_apply, sigmaConcat_apply, sub_mulVec]
      exact hrhs_eq.symm
    · rw [coupledBBar_def, coupledZ_def, Matrix.blockDiagonal'_transpose,
        blockDiagonal'_mulVec_sigmaConcat]
      ext ⟨i, k⟩
      exact congrFun (hyBar i t ht) k

/-- Power balance across the skew-symmetric internal coupling `\eqref{eq:split-input-output}`:
when `uHat + CHat *ᵥ yHat = 0` and `CHatᵀ = -CHat`, the net internal coupling power vanishes,
`uHat ⬝ᵥ yHat = 0`. -/
theorem coupled_internal_power_eq_zero [Fintype ι] [∀ i, Fintype (mHat i)]
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    (hC : CHatᵀ = -CHat) {uHat yHat : (Σ i, mHat i) → ℝ} (hCoup : uHat + CHat *ᵥ yHat = 0) :
    uHat ⬝ᵥ yHat = 0 := by
  have hu : uHat = -(CHat *ᵥ yHat) := eq_neg_of_add_eq_zero_left hCoup
  have h1 : yHat ⬝ᵥ CHat *ᵥ yHat = 0 := by
    have h2 : yHat ⬝ᵥ CHat *ᵥ yHat = -(yHat ⬝ᵥ CHat *ᵥ yHat) := by
      calc yHat ⬝ᵥ CHat *ᵥ yHat = (yHat ᵥ* CHat) ⬝ᵥ yHat := dotProduct_mulVec _ _ _
        _ = (CHatᵀ *ᵥ yHat) ⬝ᵥ yHat := by rw [← mulVec_transpose]
        _ = ((-CHat) *ᵥ yHat) ⬝ᵥ yHat := by rw [hC]
        _ = -(yHat ⬝ᵥ CHat *ᵥ yHat) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
    linarith
  rw [hu, neg_dotProduct, dotProduct_comm, h1, neg_zero]

/-- Residual discrepancy (`arXiv_preprint.tex:228`): if a subsystem equation carries a nonzero
time-flow vector `r_i(x_i) ≠ 0`, then the condensed monolithic equation without `r` fails by
`-r(x)`. Thus `r_i = 0` is required for `\eqref{pHODE.special}` to condense to
`\eqref{cond.ph.dae}`. -/
theorem coupled_residual_erratum [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (n i)] [∀ i, Fintype (mHat i)] [∀ i, Fintype (mBar i)]
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {r : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {x dx : (Σ i, n i) → ℝ}
    {uHat yHat : (Σ i, mHat i) → ℝ}
    {uBar : (Σ i, mBar i) → ℝ}
    (hSub : ∀ i,
      E i (sigmaSlice x i) *ᵥ sigmaSlice dx i + r i (sigmaSlice x i) =
        (J i (sigmaSlice x i) - R i (sigmaSlice x i)) *ᵥ z i (sigmaSlice x i) +
        BHat i (sigmaSlice x i) *ᵥ sigmaSlice uHat i +
        BBar i (sigmaSlice x i) *ᵥ sigmaSlice uBar i)
    (hyHat : ∀ i, sigmaSlice yHat i = (BHat i (sigmaSlice x i))ᵀ *ᵥ z i (sigmaSlice x i))
    (hCoup : uHat + CHat *ᵥ yHat = 0)
    (hr_ne : ∃ i, r i (sigmaSlice x i) ≠ 0) :
    coupledE E x *ᵥ dx ≠
      (coupledJ J BHat CHat x - coupledR R x) *ᵥ coupledZ z x + coupledBBar BBar x *ᵥ uBar := by
  intro heq
  obtain ⟨i, hi⟩ := hr_ne
  apply hi
  have hy_eq : (coupledBHat BHat x)ᵀ *ᵥ coupledZ z x = yHat := by
    rw [coupledBHat_def, coupledZ_def, Matrix.blockDiagonal'_transpose,
      blockDiagonal'_mulVec_sigmaConcat]
    ext ⟨j, k⟩; exact (congrFun (hyHat j) k).symm
  have hu_eq : uHat = -(CHat *ᵥ yHat) := eq_neg_of_add_eq_zero_left hCoup
  have hC_term : -(coupledBHat BHat x * CHat * (coupledBHat BHat x)ᵀ) *ᵥ coupledZ z x =
      sigmaConcat (fun j ↦ BHat j (sigmaSlice x j) *ᵥ sigmaSlice uHat j) := by
    rw [neg_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hy_eq, ← mulVec_neg,
      ← hu_eq, coupledBHat_def]
    exact blockDiagonal'_mulVec _ _
  have hrow := congrArg (fun v ↦ sigmaSlice v i) heq
  rw [coupledE_def, coupledJ_def, coupledR_def, coupledBBar_def, coupledZ_def] at hrow
  have hL : sigmaSlice (Matrix.blockDiagonal' (fun j ↦ E j (sigmaSlice x j)) *ᵥ dx) i =
      E i (sigmaSlice x i) *ᵥ sigmaSlice dx i := by
    rw [blockDiagonal'_mulVec]; rfl
  have hR :
      sigmaSlice
        ((Matrix.blockDiagonal' (fun j ↦ J j (sigmaSlice x j)) -
            coupledBHat BHat x * CHat * (coupledBHat BHat x)ᵀ -
            Matrix.blockDiagonal' (fun j ↦ R j (sigmaSlice x j))) *ᵥ
            sigmaConcat (fun j ↦ z j (sigmaSlice x j)) +
          Matrix.blockDiagonal' (fun j ↦ BBar j (sigmaSlice x j)) *ᵥ uBar) i =
        (J i (sigmaSlice x i) - R i (sigmaSlice x i)) *ᵥ z i (sigmaSlice x i) +
          BHat i (sigmaSlice x i) *ᵥ sigmaSlice uHat i +
          BBar i (sigmaSlice x i) *ᵥ sigmaSlice uBar i := by
    rw [sub_right_comm, sub_eq_add_neg (Matrix.blockDiagonal' _ - Matrix.blockDiagonal' _),
      add_mulVec, sub_mulVec, ← coupledZ_def, hC_term, coupledZ_def,
      blockDiagonal'_mulVec_sigmaConcat, blockDiagonal'_mulVec_sigmaConcat, blockDiagonal'_mulVec]
    ext a
    simp only [sigmaSlice_apply, Pi.add_apply, Pi.sub_apply, sigmaConcat_apply, sub_mulVec]
  rw [hL, hR, ← hSub i] at hrow
  exact add_eq_left.mp hrow.symm

end Coupling

/-! ### 3. Symmetric/skew-symmetric coupling splitting (`\label{remark1}`) -/

section Remark1

variable {k : Type*}

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a square real matrix `M`. -/
noncomputable def symPart (M : Matrix k k ℝ) : Matrix k k ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional expansion of `symPart`. -/
theorem symPart_def (M : Matrix k k ℝ) : symPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =]
theorem symPart_apply (M : Matrix k k ℝ) (i j : k) :
    symPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  rw [symPart_def]; rfl

/-- Skew-symmetric part `(1 / 2) • (M - Mᵀ)` of a square real matrix `M`. -/
noncomputable def skewPart (M : Matrix k k ℝ) : Matrix k k ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def (M : Matrix k k ℝ) : skewPart M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

@[simp, grind =]
theorem skewPart_apply (M : Matrix k k ℝ) (i j : k) :
    skewPart M i j = (1 / 2 : ℝ) * (M i j - M j i) := by
  rw [skewPart_def]; rfl

/-- Decomposition `symPart M + skewPart M = M`. -/
@[simp]
theorem symPart_add_skewPart (M : Matrix k k ℝ) : symPart M + skewPart M = M := by
  ext i j
  simp only [Matrix.add_apply, symPart_apply, skewPart_apply]
  ring

/-- Symmetry of `symPart M`: `(symPart M)ᵀ = symPart M`. -/
@[simp]
theorem transpose_symPart (M : Matrix k k ℝ) : (symPart M)ᵀ = symPart M := by
  ext i j
  simp only [Matrix.transpose_apply, symPart_apply]
  ring

/-- Skew-symmetry of `skewPart M`: `(skewPart M)ᵀ = -skewPart M`. -/
@[simp]
theorem transpose_skewPart (M : Matrix k k ℝ) : (skewPart M)ᵀ = -skewPart M := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPart_apply]
  ring

/-- Skew-symmetry characterization: `symPart M = 0` iff `Mᵀ = -M`. -/
theorem symPart_eq_zero_iff (M : Matrix k k ℝ) : symPart M = 0 ↔ Mᵀ = -M := by
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun A : Matrix k k ℝ ↦ A i j) h
    simp only [symPart_apply, Matrix.zero_apply] at hij
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linarith
  · intro h
    ext i j
    have hij := congrArg (fun A : Matrix k k ℝ ↦ A i j) h
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    simp only [symPart_apply, Matrix.zero_apply]
    linarith

/-- Symmetry characterization: `skewPart M = 0` iff `Mᵀ = M`. -/
theorem skewPart_eq_zero_iff (M : Matrix k k ℝ) : skewPart M = 0 ↔ Mᵀ = M := by
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun A : Matrix k k ℝ ↦ A i j) h
    simp only [skewPart_apply, Matrix.zero_apply] at hij
    simp only [Matrix.transpose_apply]
    linarith
  · intro h
    ext i j
    have hij := congrArg (fun A : Matrix k k ℝ ↦ A i j) h
    simp only [Matrix.transpose_apply] at hij
    simp only [skewPart_apply, Matrix.zero_apply]
    linarith

section CoupledRemark1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n mHat : ι → Type*} [∀ i, Fintype (mHat i)]

/-- Modified interconnection matrix `J(x) = diag(J_i) - B_hat * skewPart(CHat) * B_hatᵀ` for
non-skew-symmetric coupling (`\label{remark1}`). -/
noncomputable def coupledJSymmSkew (J : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) -
    coupledBHat BHat x * skewPart CHat * (coupledBHat BHat x)ᵀ

/-- Definitional expansion of `coupledJSymmSkew`. -/
theorem coupledJSymmSkew_def (J : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledJSymmSkew J BHat CHat x =
      Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) -
        coupledBHat BHat x * skewPart CHat * (coupledBHat BHat x)ᵀ := by rfl

/-- Modified dissipation matrix `R(x) = diag(R_i) + B_hat * symPart(CHat) * B_hatᵀ` for
non-skew-symmetric coupling (`\label{remark1}`). -/
noncomputable def coupledRSymmSkew (R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) : Matrix (Σ i, n i) (Σ i, n i) ℝ :=
  Matrix.blockDiagonal' (fun i ↦ R i (sigmaSlice x i)) +
    coupledBHat BHat x * symPart CHat * (coupledBHat BHat x)ᵀ

/-- Definitional expansion of `coupledRSymmSkew`. -/
theorem coupledRSymmSkew_def (R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledRSymmSkew R BHat CHat x =
      Matrix.blockDiagonal' (fun i ↦ R i (sigmaSlice x i)) +
        coupledBHat BHat x * symPart CHat * (coupledBHat BHat x)ᵀ := by rfl

/-- Exact algebraic equivalence of `(J_eff - R_eff)` and `(coupledJ - coupledR)` for general
non-skew-symmetric coupling matrix `CHat`. -/
theorem coupledJSymmSkew_sub_coupledRSymmSkew
    (J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ)
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    (x : (Σ i, n i) → ℝ) :
    coupledJSymmSkew J BHat CHat x - coupledRSymmSkew R BHat CHat x =
      coupledJ J BHat CHat x - coupledR R x := by
  rw [coupledJSymmSkew_def, coupledRSymmSkew_def, coupledJ_def, coupledR_def]
  have hsplit : coupledBHat BHat x * CHat * (coupledBHat BHat x)ᵀ =
      coupledBHat BHat x * symPart CHat * (coupledBHat BHat x)ᵀ +
        coupledBHat BHat x * skewPart CHat * (coupledBHat BHat x)ᵀ := by
    conv_lhs => rw [← symPart_add_skewPart CHat]
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [hsplit]
  abel

/-- Remark 1 (`\label{remark1}`): splitting `CHat = symPart CHat + skewPart CHat` yields a valid
special pHODE system whenever `coupledRSymmSkew` remains positive semidefinite. -/
theorem coupledSymmSkew_isSpecialPHSystem [∀ i, Fintype (n i)]
    {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {z gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hSub : ∀ i, IsSpecialPHSystem (X i) (E i) (J i) (R i) (H i) (z i) (gradH i))
    (hPsd : ∀ x ∈ coupledDomain X, (coupledRSymmSkew R BHat CHat x).PosSemidef) :
    IsSpecialPHSystem (coupledDomain X)
      (coupledE E) (coupledJSymmSkew J BHat CHat) (coupledRSymmSkew R BHat CHat)
      (coupledH H) (coupledZ z) (coupledGradH gradH) := by
  have hSub' := fun i ↦ isSpecialPHSystem_iff.mp (hSub i)
  refine isSpecialPHSystem_iff.mpr ⟨fun x hx ↦ ?_, hPsd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [coupledJSymmSkew_def, transpose_sub, neg_sub]
    have hJdiag : (Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)))ᵀ =
        -Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)) :=
      (blockDiagonal'_transpose_eq_neg_iff _).mpr fun i ↦ (hSub' i).1 _ (hx i)
    have hB := Dynamics.congruence_skewSymm (transpose_skewPart CHat) (coupledBHat BHat x)ᵀ
    rw [transpose_transpose] at hB
    rw [hJdiag, hB]
    abel
  · have heq : coupledH H = fun y ↦ ∑ i : ι, H i (sigmaSlice y i) := funext (coupledH_def H)
    rw [heq, coupledGradH_def]
    exact hasFDerivAt_sum_sigma fun i ↦ (hSub' i).2.2.1 _ (hx i)
  · rw [coupledE_def, coupledZ_def, coupledGradH_def, Matrix.blockDiagonal'_transpose,
      blockDiagonal'_mulVec_sigmaConcat]
    congr 1
    ext i a
    exact congrFun ((hSub' i).2.2.2 _ (hx i)) a

/-- Sufficient condition for Remark 1: if `symPart CHat` is positive semidefinite, then
`coupledRSymmSkew` is automatically positive semidefinite and preserves the pHODE structure. -/
theorem coupledSymmSkew_isSpecialPHSystem_of_posSemidef [∀ i, Fintype (n i)]
    {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    (BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ)
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {H : ∀ i, (n i → ℝ) → ℝ}
    {z gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hSub : ∀ i, IsSpecialPHSystem (X i) (E i) (J i) (R i) (H i) (z i) (gradH i))
    (hCsymm : (symPart CHat).PosSemidef) :
    IsSpecialPHSystem (coupledDomain X)
      (coupledE E) (coupledJSymmSkew J BHat CHat) (coupledRSymmSkew R BHat CHat)
      (coupledH H) (coupledZ z) (coupledGradH gradH) := by
  have hSub' := fun i ↦ isSpecialPHSystem_iff.mp (hSub i)
  refine coupledSymmSkew_isSpecialPHSystem BHat hSub fun x hx ↦ ?_
  rw [coupledRSymmSkew_def]
  have hRdiag : (Matrix.blockDiagonal' (fun i ↦ R i (sigmaSlice x i))).PosSemidef :=
    (posSemidef_blockDiagonal'_iff _).mpr fun i ↦ (hSub' i).2.1 _ (hx i)
  have hCong : (coupledBHat BHat x * symPart CHat * (coupledBHat BHat x)ᵀ).PosSemidef := by
    simpa only [transpose_transpose] using
      Dynamics.congruence_posSemidef hCsymm (coupledBHat BHat x)ᵀ
  exact hRdiag.add hCong

/-- Remark 1 trajectory equivalence (`\label{remark1}`): replacing `J` and `R` in
`\eqref{cond.ph.dae}` by `coupledJSymmSkew` and `coupledRSymmSkew` preserves exact solution
trajectories of the coupled subsystems. -/
theorem coupledSymmSkew_trajectory_iff
    {mBar : ι → Type*} [∀ i, Fintype (n i)] [∀ i, Fintype (mBar i)]
    {I : Set ℝ} {X : ∀ i, Set (n i → ℝ)}
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    {BBar : ∀ i, (n i → ℝ) → Matrix (n i) (mBar i) ℝ}
    {CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ}
    {z : ∀ i, (n i → ℝ) → (n i → ℝ)}
    {x : ℝ → (Σ i, n i) → ℝ}
    {uBar yBar : ℝ → (Σ i, mBar i) → ℝ} :
    IsSpecialPHTrajectoryOn I (coupledDomain X)
        (coupledE E) (coupledJSymmSkew J BHat CHat) (coupledRSymmSkew R BHat CHat)
        (coupledBBar BBar) (coupledZ z) x uBar yBar ↔
      ∃ (uHat yHat : ℝ → (Σ i, mHat i) → ℝ),
        IsCoupledSubsystemTrajectoryOn I X E J R BHat BBar CHat z
          (fun i t ↦ sigmaSlice (x t) i) uHat yHat uBar yBar := by
  have h1 :
      IsSpecialPHTrajectoryOn I (coupledDomain X)
        (coupledE E) (coupledJSymmSkew J BHat CHat) (coupledRSymmSkew R BHat CHat)
        (coupledBBar BBar) (coupledZ z) x uBar yBar ↔
      IsSpecialPHTrajectoryOn I (coupledDomain X)
        (coupledE E) (coupledJ J BHat CHat) (coupledR R)
        (coupledBBar BBar) (coupledZ z) x uBar yBar := by
    simp only [isSpecialPHTrajectoryOn_iff, coupledJSymmSkew_sub_coupledRSymmSkew]
  exact h1.trans coupled_trajectory_iff

/-- Obstruction witness for Remark 1: when `R_i = 0`, `BHat = 1`, and `CHat = -1`,
`coupledRSymmSkew` fails to be positive semidefinite (requiring the pHDAE lift of Remark 2). -/
theorem not_posSemidef_coupledRSymmSkew_witness :
    let R : Fin 1 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let BHat : Fin 1 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let CHat : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ := -1
    ¬ (coupledRSymmSkew R BHat CHat 0).PosSemidef := by
  dsimp only
  intro hpsd
  have hneg := hpsd.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  have hB : Matrix.blockDiagonal' (fun (_ : Fin 1) ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [Matrix.blockDiagonal'_apply, Matrix.one_apply]
  have hM : coupledRSymmSkew
      (fun (_ : Fin 1) (_ : Fin 1 → ℝ) ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun (_ : Fin 1) (_ : Fin 1 → ℝ) ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (-1 : Matrix (Σ _ : Fin 1, Fin 1) (Σ _ : Fin 1, Fin 1) ℝ) 0 = -1 := by
    rw [coupledRSymmSkew_def, coupledBHat_def, hB, transpose_one, Matrix.one_mul, Matrix.mul_one,
      symPart_def]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [Matrix.blockDiagonal'_apply]
    norm_num
  rw [hM, star_trivial, neg_mulVec, one_mulVec, dotProduct_neg] at hneg
  have hval : (fun _ : Σ _ : Fin 1, Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  rw [hval] at hneg
  linarith

end CoupledRemark1

end Remark1

/-! ### 4. General linear coupling DAE lifting (`\label{remark2}`, `\eqref{eq.equiv.dae}`) -/

section Remark2

variable {n m q : Type*}

/-- Expanded skew-symmetric DAE block matrix `𝒥` of `\eqref{eq.equiv.dae}` on `(n ⊕ m) ⊕ (m ⊕ q)`.
-/
@[expose] def equivDaeJ [DecidableEq m]
    (J : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : Matrix q m ℝ) :
    Matrix ((n ⊕ m) ⊕ (m ⊕ q)) ((n ⊕ m) ⊕ (m ⊕ q)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks J B (-Bᵀ) 0)
    (Matrix.fromBlocks 0 0 (1 : Matrix m m ℝ) (-Mᵀ))
    (Matrix.fromBlocks 0 (-(1 : Matrix m m ℝ)) 0 M)
    (Matrix.fromBlocks 0 (-Nᵀ) N 0)

/-- Definitional expansion of `equivDaeJ`. -/
theorem equivDaeJ_def [DecidableEq m]
    (J : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : Matrix q m ℝ) :
    equivDaeJ J B M N =
      Matrix.fromBlocks
        (Matrix.fromBlocks J B (-Bᵀ) 0)
        (Matrix.fromBlocks 0 0 (1 : Matrix m m ℝ) (-Mᵀ))
        (Matrix.fromBlocks 0 (-(1 : Matrix m m ℝ)) 0 M)
        (Matrix.fromBlocks 0 (-Nᵀ) N 0) := rfl

/-- Expanded dissipation block matrix `ℛ` of `\eqref{eq.equiv.dae}` on `(n ⊕ m) ⊕ (m ⊕ q)`. -/
@[expose] def equivDaeR (R : Matrix n n ℝ) :
    Matrix ((n ⊕ m) ⊕ (m ⊕ q)) ((n ⊕ m) ⊕ (m ⊕ q)) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks R 0 0 0) 0 0 0

/-- Definitional expansion of `equivDaeR`. -/
theorem equivDaeR_def (R : Matrix n n ℝ) :
    equivDaeR (m := m) (q := q) R = Matrix.fromBlocks (Matrix.fromBlocks R 0 0 0) 0 0 0 := rfl

/-- Expanded external port matrix `ℬ = [0; 0; I; 0]` of `\eqref{eq.equiv.dae}` on
`((n ⊕ m) ⊕ (m ⊕ q)) × m`. -/
@[expose] def equivDaeB [DecidableEq m] :
    Matrix ((n ⊕ m) ⊕ (m ⊕ q)) m ℝ :=
  Matrix.fromRows (0 : Matrix (n ⊕ m) m ℝ)
    (Matrix.fromRows (1 : Matrix m m ℝ) (0 : Matrix q m ℝ))

/-- Definitional expansion of `equivDaeB`. -/
theorem equivDaeB_def [DecidableEq m] :
    (equivDaeB (n := n) (q := q) : Matrix ((n ⊕ m) ⊕ (m ⊕ q)) m ℝ) =
      Matrix.fromRows (0 : Matrix (n ⊕ m) m ℝ)
        (Matrix.fromRows (1 : Matrix m m ℝ) (0 : Matrix q m ℝ)) := rfl

/-- Action of `equivDaeB` on an input vector `u : m → ℝ`. -/
theorem equivDaeB_mulVec [Fintype m] [DecidableEq m] (u : m → ℝ) :
    (equivDaeB (n := n) (q := q)) *ᵥ u =
      Sum.elim (Sum.elim (0 : n → ℝ) (0 : m → ℝ)) (Sum.elim u (0 : q → ℝ)) := by
  ext ((i | j) | (k | l)) <;>
    simp [equivDaeB_def, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- Port output `(equivDaeB)ᵀ *ᵥ [z; uHat; yHat; 0] = yHat` of `\eqref{eq.equiv.dae}`. -/
theorem equivDaeB_transpose_mulVec [Fintype n] [Fintype m] [Fintype q] [DecidableEq m]
    (z : n → ℝ) (uHat yHat : m → ℝ) :
    (equivDaeB (n := n) (q := q))ᵀ *ᵥ
        Sum.elim (Sum.elim z uHat) (Sum.elim yHat (0 : q → ℝ)) = yHat := by
  ext k
  simp [equivDaeB_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- The lifted DAE interconnection matrix `equivDaeJ J B M N` is skew-symmetric whenever
`Jᵀ = -J`. -/
theorem equivDaeJ_transpose_eq_neg [DecidableEq m]
    {J : Matrix n n ℝ} (hJ : Jᵀ = -J) (B : Matrix n m ℝ) (M N : Matrix q m ℝ) :
    (equivDaeJ J B M N)ᵀ = -equivDaeJ J B M N := by
  rw [equivDaeJ_def, fromBlocks_transpose, fromBlocks_neg]
  congr 1 <;>
    simp only [fromBlocks_transpose, fromBlocks_neg, hJ, transpose_neg, transpose_transpose,
      transpose_zero, transpose_one, neg_neg, neg_zero]

/-- The lifted DAE dissipation matrix `equivDaeR R` is positive semidefinite whenever
`R.PosSemidef`. -/
theorem equivDaeR_posSemidef [Finite n] [Finite m] [Finite q]
    {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    (equivDaeR (m := m) (q := q) R).PosSemidef := by
  rw [equivDaeR_def]
  exact Matrix.posSemidef_fromBlocks_zero_iff.mpr
    ⟨Matrix.posSemidef_fromBlocks_zero_iff.mpr ⟨hR, Matrix.PosSemidef.zero⟩,
      Matrix.PosSemidef.zero⟩

private lemma fromBlocks_sub_fromBlocks {a b c d : Type*}
    (A₁ A₂ : Matrix a c ℝ) (B₁ B₂ : Matrix a d ℝ) (C₁ C₂ : Matrix b c ℝ) (D₁ D₂ : Matrix b d ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | j) (k | l) <;> rfl

/-- Algebraic equivalence (`\label{remark2}`, `\eqref{eq.equiv.dae}`): the lifted pHDAE equations
on `(z, uHat, yHat, 0)` with auxiliary input `u` and `y = yHat` hold if and only if
`E *ᵥ dx = (J - R) *ᵥ z + B *ᵥ u`, `y = Bᵀ *ᵥ z`, `M *ᵥ u + N *ᵥ y = 0`, and `uHat = u`,
`yHat = y`. -/
theorem equivDae_eq_iff [Fintype n] [Fintype m] [Fintype q] [DecidableEq m]
    (E J R : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : Matrix q m ℝ)
    (z dx : n → ℝ) (u y uHat yHat : m → ℝ) :
    ((equivDaeJ J B M N - equivDaeR R) *ᵥ
        Sum.elim (Sum.elim z uHat) (Sum.elim yHat (0 : q → ℝ)) +
        Sum.elim (Sum.elim (0 : n → ℝ) (0 : m → ℝ)) (Sum.elim u (0 : q → ℝ)) =
      Sum.elim (Sum.elim (E *ᵥ dx) (0 : m → ℝ)) (Sum.elim (0 : m → ℝ) (0 : q → ℝ)) ∧
      y = yHat) ↔
      (E *ᵥ dx = (J - R) *ᵥ z + B *ᵥ u ∧
        y = Bᵀ *ᵥ z ∧
        M *ᵥ u + N *ᵥ y = 0 ∧
        uHat = u ∧
        yHat = y) := by
  have hblock :
      (equivDaeJ J B M N - equivDaeR R) *ᵥ
        Sum.elim (Sum.elim z uHat) (Sum.elim yHat (0 : q → ℝ)) +
        Sum.elim (Sum.elim (0 : n → ℝ) (0 : m → ℝ)) (Sum.elim u (0 : q → ℝ)) =
      Sum.elim
        (Sum.elim ((J - R) *ᵥ z + B *ᵥ uHat) (-(Bᵀ *ᵥ z) + yHat))
        (Sum.elim (-uHat + u) (M *ᵥ uHat + N *ᵥ yHat)) := by
    rw [equivDaeJ_def, equivDaeR_def, fromBlocks_sub_fromBlocks, sub_zero, sub_zero, sub_zero,
      fromBlocks_sub_fromBlocks, sub_zero, sub_zero, sub_zero]
    rw [fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, fromBlocks_mulVec,
      zero_mulVec, mulVec_zero, add_zero, zero_add, one_mulVec, neg_mulVec]
    ext ((i | j) | (k | l)) <;> simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Pi.neg_apply, add_zero]
  rw [hblock]
  constructor
  · rintro ⟨heq, hy⟩
    have h1 : (J - R) *ᵥ z + B *ᵥ uHat = E *ᵥ dx :=
      congrArg (fun v ↦ (v ∘ Sum.inl) ∘ Sum.inl) heq
    have h2 : -(Bᵀ *ᵥ z) + yHat = 0 :=
      congrArg (fun v ↦ (v ∘ Sum.inl) ∘ Sum.inr) heq
    have h3 : -uHat + u = 0 :=
      congrArg (fun v ↦ (v ∘ Sum.inr) ∘ Sum.inl) heq
    have h4 : M *ᵥ uHat + N *ᵥ yHat = 0 :=
      congrArg (fun v ↦ (v ∘ Sum.inr) ∘ Sum.inr) heq
    have hu : uHat = u := neg_add_eq_zero.mp h3
    have hyhat : yHat = Bᵀ *ᵥ z := by
      rw [← sub_eq_zero]
      simpa only [neg_add_eq_sub, sub_eq_add_neg, add_comm] using h2
    refine ⟨?_, ?_, ?_, hu, hy.symm⟩
    · rw [← h1, hu]
    · rw [hy, hyhat]
    · rw [← h4, hu, hy]
  · rintro ⟨h1, h2, h3, hu, hyhat⟩
    subst hu
    rw [hyhat]
    refine ⟨?_, rfl⟩
    rw [← h1, ← h2, h3]
    ext ((i | j) | (k | l)) <;> simp [Sum.elim]

/-- Port-matrix form of `equivDae_eq_iff` (`\label{remark2}`, `\eqref{eq.equiv.dae}`): writes the
lifted pHDAE input injection `+ equivDaeB *ᵥ u` and output equation
`y = (equivDaeB)ᵀ *ᵥ [z; uHat; yHat; 0]` explicitly using `equivDaeB`. -/
theorem equivDae_eq_iff_port [Fintype n] [Fintype m] [Fintype q] [DecidableEq m]
    (E J R : Matrix n n ℝ) (B : Matrix n m ℝ) (M N : Matrix q m ℝ)
    (z dx : n → ℝ) (u y uHat yHat : m → ℝ) :
    ((equivDaeJ J B M N - equivDaeR R) *ᵥ
        Sum.elim (Sum.elim z uHat) (Sum.elim yHat (0 : q → ℝ)) +
        (equivDaeB (n := n) (q := q)) *ᵥ u =
      Sum.elim (Sum.elim (E *ᵥ dx) (0 : m → ℝ)) (Sum.elim (0 : m → ℝ) (0 : q → ℝ)) ∧
      y = (equivDaeB (n := n) (q := q))ᵀ *ᵥ
        Sum.elim (Sum.elim z uHat) (Sum.elim yHat (0 : q → ℝ))) ↔
      (E *ᵥ dx = (J - R) *ᵥ z + B *ᵥ u ∧
        y = Bᵀ *ᵥ z ∧
        M *ᵥ u + N *ᵥ y = 0 ∧
        uHat = u ∧
        yHat = y) := by
  rw [equivDaeB_mulVec, equivDaeB_transpose_mulVec]
  exact equivDae_eq_iff E J R B M N z dx u y uHat yHat

/-- Connecting Remark 1 and Remark 2: when `symPart CHat` fails positive semidefiniteness, the
coupled subsystems with `uHat + CHat *ᵥ yHat = 0` lift via `M = 1, N = CHat` to a skew-symmetric,
positive semidefinite pHDAE on `(Σ i, n i) ⊕ (Σ i, mHat i)` doubled with `(uHat, yHat)`. -/
theorem equivDae_of_remark1 {ι : Type*} [Finite ι] [DecidableEq ι]
    {n mHat : ι → Type*} [∀ i, Fintype (n i)] [∀ i, Finite (mHat i)]
    [∀ i, DecidableEq (mHat i)]
    {E J R : ∀ i, (n i → ℝ) → Matrix (n i) (n i) ℝ}
    {BHat : ∀ i, (n i → ℝ) → Matrix (n i) (mHat i) ℝ}
    (CHat : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ)
    {X : ∀ i, Set (n i → ℝ)} {H : ∀ i, (n i → ℝ) → ℝ}
    {z gradH : ∀ i, (n i → ℝ) → (n i → ℝ)}
    (hSub : ∀ i, IsSpecialPHSystem (X i) (E i) (J i) (R i) (H i) (z i) (gradH i))
    {x : (Σ i, n i) → ℝ} (hx : x ∈ coupledDomain X) :
    (equivDaeJ (Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)))
      (coupledBHat BHat x) (1 : Matrix (Σ i, mHat i) (Σ i, mHat i) ℝ) CHat)ᵀ =
      -equivDaeJ (Matrix.blockDiagonal' (fun i ↦ J i (sigmaSlice x i)))
        (coupledBHat BHat x) 1 CHat ∧
    (equivDaeR (m := Σ i, mHat i) (q := Σ i, mHat i) (coupledR R x)).PosSemidef := by
  have hSub' := fun i ↦ isSpecialPHSystem_iff.mp (hSub i)
  refine ⟨equivDaeJ_transpose_eq_neg ?_ _ _ _, equivDaeR_posSemidef ?_⟩
  · exact (blockDiagonal'_transpose_eq_neg_iff _).mpr fun i ↦ (hSub' i).1 _ (hx i)
  · rw [coupledR_def]
    exact (posSemidef_blockDiagonal'_iff _).mpr fun i ↦ (hSub' i).2.1 _ (hx i)

end Remark2

end Papers.arxiv_2511_20150
