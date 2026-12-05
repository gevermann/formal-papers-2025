module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02681.IterativeSolversAndFANS
public import Papers.arxiv_2508_02681.UnitaryPreconditioner
public import Papers.arxiv_2508_02681.HomogenizationPDE

/-!
# UNO-CG Hybrid Solver Synthesis, Semidefinite Range Convergence, and Homogenization Integration

Formalization of Section 4.2.4, Algorithm 2, Remark 2, Dirac delta fundamental-solution
extraction, and the Sections 5–6 homogenization PDE + FEM + UNO-CG synthesis of Julius Herb and
Felix Fritzen, *Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary
Neural Operators* (`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.

## Main declarations

* **Exact FANS reproduction by UNO**: `unoPrecondComplex_dft2D_eq_fansPrecondMatrix2D`,
  `unoHilbertOp_fourier2D_eq_fansPrecond2D`.
* **Algorithm 2 (`alg:unocg`) and equivalence with Algorithm 1 (`alg:pcg`)**: `unoCGStep`,
  `unoCGRunIter`, `unoCGRunTol`, `unoCGStep_eq_pcgStep`, `unoCGRunIter_eq_pcgRunIter`,
  `unoCGRunTol_eq_pcgRunTol`, `norm_unoCGRunTol_res_le_of_card_le`, `unoCGStepComplex`,
  `unoCGRunIterComplex`, `unoCGRunTolComplex`, `unoCGStepComplex_eq_pcgStep`,
  `unoCGRunIterComplex_eq_pcgRunIter`, `unoCGRunTolComplex_eq_pcgRunTol`,
  `norm_unoCGRunTolComplex_res_le_of_card_le`.
* **FLOP decomposition (`eq:fno-flops`)**: `unoApplyFlops`, `unoApplyFlops_eq`,
  `unoApplyFlops_nonneg`.
* **Guaranteed convergence of UNO-CG**: `unoCGRunIter_sol_eq_of_card_le`,
  `unoCGRunIter_converges_of_posDef`, `unoCGRunIter_converges_localParam1`,
  `unoCGRunIter_converges_localParam2`, `unoCGRunIter_converges_localParam3`,
  `unoCGRunIterComplex_sol_eq_of_card_le`, `unoCGRunIterComplex_converges_of_posDef`,
  `unoCGRunIterComplex_converges_dft2D`.
* **Semidefinite range convergence (Remark 2, Kaasschieter 1988)**:
  `pcgRunIter_semidefinite_converges`, `pcgRunIter_semidefinite_range_converges`,
  `unoCGRunIter_semidefinite_range_converges`, `unoCGRunIterComplex_semidefinite_range_converges`.
* **Dirac delta fundamental solution extraction**: `unoPrecondReal_mulVec_single`,
  `unoPrecondFromComplex_mulVec_single`, `unoPrecondFromComplex_dft2D_mulVec_single`.
* **End-to-end homogenization PDE + FEM + UNO-CG synthesis**:
  `endToEnd_thermal2D_q1_unocg`, `endToEnd_coercive_galerkin_unocg`,
  `endToEnd_elastic3D_dst2D_unocg_sylvester`, `exists_unocg_and_semidefinite_witness`,
  `exists_periodic_dft2D_unocg_witness`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * Section 4.2.4: `unoPrecondComplex_dft2D_eq_fansPrecondMatrix2D` through
    `unoCGRunIterComplex_semidefinite_range_converges`.
  * Sections 5 & 6:
    `unoPrecondReal_mulVec_single` through `exists_periodic_dft2D_unocg_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02681

open scoped BigOperators InnerProductSpace Kronecker Matrix

/-! ### Section 4.2.4: Exact FANS Reproduction by UNO -/

section ExactFANSReproduction

/-- Exact discrete FANS reproduction: instantiating `unoPrecondComplex` with the channelwise 2D
unitary DFT $T = I_c \otimes F_{n_r, n_c}$ and modewise blocks $\Phi(\xi)_{ij}$ reproduces the
assembled 2D FANS preconditioner matrix `fansPrecondMatrix2D`. -/
theorem unoPrecondComplex_dft2D_eq_fansPrecondMatrix2D (nr nc c : ℕ)
    (Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ) :
    unoPrecondComplex
      ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal ⊗ₖ Matrix.unitaryDFT2D nr nc) Φ =
      fansPrecondMatrix2D nr nc c (fun i j ξ ↦ (Φ ξ i j : ℂ)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  rw [← unoTransformDFT2D_def, unoPrecondComplex_dft2D_entry, fansPrecondMatrix2D_apply]

/-- Exact continuous/operator-level FANS reproduction: a Hilbert-space UNO with zero bypass
$\widetilde{W} = 0$ and real spectral kernel
$\widetilde{K}(\xi)_{ij} = \mathrm{Re}\,\widehat{\Phi}_{ij}(\xi)$
matching a real-valued Fourier symbol $\widehat{\Phi}_{ij}(\xi)$ reproduces `fansPrecond2D`
both in Fourier space and via inverse 2D unitary DFT in physical space. -/
theorem unoHilbertOp_fourier2D_eq_fansPrecond2D {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {nr nc c : ℕ} [NeZero nr] [NeZero nc]
    (T : H ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin nr × Fin nc ↦ EuclideanSpace ℝ (Fin c)))
    (ΦHat : Fin c → Fin c → Fin nr × Fin nc → ℂ) (hΦ : ∀ i j ξ, (ΦHat i j ξ).im = 0)
    (r_H : H) (r_C : Fin c → Fin nr × Fin nc → ℂ)
    (hr : ∀ j ξ, (((T r_H) ξ).ofLp j : ℂ) = (Matrix.unitaryDFT2D nr nc *ᵥ r_C j) ξ) :
    let K_tilde : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ :=
      fun ξ ↦ Matrix.of fun i j ↦ (ΦHat i j ξ).re
    (∀ (i : Fin c) (ξ : Fin nr × Fin nc),
      (((T (unoHilbertOp T 0 K_tilde r_H) ξ).ofLp i : ℝ) : ℂ) =
        (Matrix.unitaryDFT2D nr nc *ᵥ fansPrecond2D nr nc c ΦHat r_C i) ξ) ∧
    (∀ (i : Fin c) (p : Fin nr × Fin nc),
      fansPrecond2D nr nc c ΦHat r_C i p =
        ((Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ fun ξ ↦
          (((T (unoHilbertOp T 0 K_tilde r_H) ξ).ofLp i : ℝ) : ℂ)) p) := by
  intro K_tilde
  have hfreq : ∀ (i : Fin c) (ξ : Fin nr × Fin nc),
      (((T (unoHilbertOp T 0 K_tilde r_H) ξ).ofLp i : ℝ) : ℂ) =
        (Matrix.unitaryDFT2D nr nc *ᵥ fansPrecond2D nr nc c ΦHat r_C i) ξ := fun i ξ ↦ by
    rw [map_unoHilbertOp, Matrix.zero_mulVec, zero_add, Matrix.mulVec, dotProduct]
    simp only [K_tilde, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul, hr]
    rw [fansPrecond2D_apply, Matrix.unitaryDFT2D_mulVec_conjTranspose_self, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show ((ΦHat i j ξ).re : ℂ) = ΦHat i j ξ from Complex.ext rfl (hΦ i j ξ).symm]
  refine ⟨hfreq, fun i p ↦ ?_⟩
  rw [show (fun ξ ↦ (((T (unoHilbertOp T 0 K_tilde r_H) ξ).ofLp i : ℝ) : ℂ)) =
      Matrix.unitaryDFT2D nr nc *ᵥ fansPrecond2D nr nc c ΦHat r_C i from funext (hfreq i),
    Matrix.unitaryDFT2D_conjTranspose_mulVec_self]

end ExactFANSReproduction

/-! ### Section 4.2.4: Algorithm 2 (UNO-CG) and Equivalence with Algorithm 1 (PCG) -/

section Algorithm2UNOCG

variable {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Single iteration body of real-transform UNO-CG: applies the 3-stage matrix-free UNO
preconditioner $\hat{r} = T r$, $\hat{s} = Q \hat{r}$, $s = T^\top \hat{s}$ followed by the
Hestenes–Stiefel CG update. -/
noncomputable def unoCGStep (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T : Matrix (Fin c × I) (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (st : PCGState (Fin c × I)) : PCGState (Fin c × I) :=
  let s := Tᵀ *ᵥ (unoSparseMatrix Φ *ᵥ (T *ᵥ st.res))
  let γ₁ := st.res ⬝ᵥ s
  let d' := s + (γ₁ / st.gamma) • st.searchDir
  let p := A *ᵥ d'
  ⟨st.sol + (γ₁ / (d' ⬝ᵥ p)) • d', st.res - (γ₁ / (d' ⬝ᵥ p)) • p, d', γ₁⟩

theorem unoCGStep_def (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (st : PCGState (Fin c × I)) :
    unoCGStep A T Φ st =
      let s := Tᵀ *ᵥ (unoSparseMatrix Φ *ᵥ (T *ᵥ st.res))
      let γ₁ := st.res ⬝ᵥ s
      let d' := s + (γ₁ / st.gamma) • st.searchDir
      ⟨st.sol + (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • d',
        st.res - (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • (A *ᵥ d'), d', γ₁⟩ := by rfl

/-- Exact algebraic equivalence between one step of `unoCGStep` and `pcgStep` with
`unoPrecondReal T Φ`. -/
@[simp] theorem unoCGStep_eq_pcgStep (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (st : PCGState (Fin c × I)) :
    unoCGStep A T Φ st = pcgStep A (unoPrecondReal T Φ) st := by
  have hs : Tᵀ *ᵥ (unoSparseMatrix Φ *ᵥ (T *ᵥ st.res)) = unoPrecondReal T Φ *ᵥ st.res := by
    rw [unoPrecondReal_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [unoCGStep_def, pcgStep_def]; dsimp only; rw [hs]

/-- Exact-arithmetic `m`-step trajectory of real-transform UNO-CG (`unoCGRunIter`). -/
noncomputable def unoCGRunIter (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) : ℕ → PCGState (Fin c × I)
  | 0 => pcgInit A f u₀
  | m + 1 =>
      let st := unoCGRunIter A T Φ f u₀ m
      if ‖st.res‖ = 0 then st else unoCGStep A T Φ st

@[simp, grind =] theorem unoCGRunIter_zero (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) :
    unoCGRunIter A T Φ f u₀ 0 = pcgInit A f u₀ := by rfl

theorem unoCGRunIter_succ (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (m : ℕ) :
    unoCGRunIter A T Φ f u₀ (m + 1) =
      if ‖(unoCGRunIter A T Φ f u₀ m).res‖ = 0 then unoCGRunIter A T Φ f u₀ m
      else unoCGStep A T Φ (unoCGRunIter A T Φ f u₀ m) := by rfl

/-- Exact trajectory agreement between `unoCGRunIter` and `pcgRunIter` at every step `m : ℕ`. -/
theorem unoCGRunIter_eq_pcgRunIter (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (m : ℕ) :
    unoCGRunIter A T Φ f u₀ m = pcgRunIter A (unoPrecondReal T Φ) f u₀ m := by
  induction m with
  | zero => rw [unoCGRunIter_zero, pcgRunIter_zero]
  | succ m ih => rw [unoCGRunIter_succ, pcgRunIter_succ, ih, unoCGStep_eq_pcgStep]

/-- Tolerance-halting trajectory of real-transform UNO-CG (`unoCGRunTol`), stopping once
`‖r‖_∞ ≤ ε`. -/
noncomputable def unoCGRunTol (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (ε : ℝ) : ℕ → PCGState (Fin c × I)
  | 0 => pcgInit A f u₀
  | m + 1 =>
      let st := unoCGRunTol A T Φ f u₀ ε m
      if ‖st.res‖ ≤ ε then st else unoCGStep A T Φ st

@[simp, grind =] theorem unoCGRunTol_zero_step (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (ε : ℝ) :
    unoCGRunTol A T Φ f u₀ ε 0 = pcgInit A f u₀ := by rfl

theorem unoCGRunTol_succ (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (ε : ℝ) (m : ℕ) :
    unoCGRunTol A T Φ f u₀ ε (m + 1) =
      if ‖(unoCGRunTol A T Φ f u₀ ε m).res‖ ≤ ε then unoCGRunTol A T Φ f u₀ ε m
      else unoCGStep A T Φ (unoCGRunTol A T Φ f u₀ ε m) := by rfl

/-- Exact trajectory agreement between `unoCGRunTol` and `pcgRunTol` at every step `m : ℕ`. -/
theorem unoCGRunTol_eq_pcgRunTol (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (f u₀ : Fin c × I → ℝ) (ε : ℝ) (m : ℕ) :
    unoCGRunTol A T Φ f u₀ ε m = pcgRunTol A (unoPrecondReal T Φ) f u₀ ε m := by
  induction m with
  | zero => rw [unoCGRunTol_zero_step, pcgRunTol_zero_step]
  | succ m ih => rw [unoCGRunTol_succ, pcgRunTol_succ, ih, unoCGStep_eq_pcgStep]

/-- Finite-step stopping guarantee for `unoCGRunTol` when `0 < ε` and `c * Fintype.card I ≤ m`. -/
theorem norm_unoCGRunTol_res_le_of_card_le {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin c × I) (Fin c × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).PosDef)
    (f u₀ : Fin c × I → ℝ) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : c * Fintype.card I ≤ m) :
    ‖(unoCGRunTol A T Φ f u₀ ε m).res‖ ≤ ε := by
  rw [unoCGRunTol_eq_pcgRunTol]
  exact norm_pcgRunTol_res_le_of_card_le hA ((posDef_unoPrecondReal_iff hT Φ).mpr hΦ) f u₀ hε
    (by simpa [Fintype.card_prod] using hm)

/-- Single iteration body of complex-unitary UNO-CG (encompassing periodic DFT and mixed FFT/DST
transforms): applies the 3-stage transform $\hat{r} = T_U r$, $\hat{s} = Q \hat{r}$,
$s = \mathrm{Re}(T_U^{\mathrm{H}} \hat{s})$ followed by the Hestenes–Stiefel CG update. -/
noncomputable def unoCGStepComplex (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (st : PCGState (Fin c × I)) : PCGState (Fin c × I) :=
  let s : Fin c × I → ℝ := fun p ↦
    ((T_Uᴴ *ᵥ ((unoSparseMatrix Φ).map Complex.ofReal *ᵥ
      (T_U *ᵥ fun q ↦ (st.res q : ℂ)))) p).re
  let γ₁ := st.res ⬝ᵥ s
  let d' := s + (γ₁ / st.gamma) • st.searchDir
  let p := A *ᵥ d'
  ⟨st.sol + (γ₁ / (d' ⬝ᵥ p)) • d', st.res - (γ₁ / (d' ⬝ᵥ p)) • p, d', γ₁⟩

theorem unoCGStepComplex_def (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (st : PCGState (Fin c × I)) :
    unoCGStepComplex A T_U Φ st =
      let s : Fin c × I → ℝ := fun p ↦
        ((T_Uᴴ *ᵥ ((unoSparseMatrix Φ).map Complex.ofReal *ᵥ
          (T_U *ᵥ fun q ↦ (st.res q : ℂ)))) p).re
      let γ₁ := st.res ⬝ᵥ s
      let d' := s + (γ₁ / st.gamma) • st.searchDir
      ⟨st.sol + (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • d',
        st.res - (γ₁ / (d' ⬝ᵥ (A *ᵥ d'))) • (A *ᵥ d'), d', γ₁⟩ := by rfl

/-- Exact algebraic equivalence between one step of `unoCGStepComplex` and `pcgStep` with
`unoPrecondFromComplex T_U Φ`. -/
@[simp] theorem unoCGStepComplex_eq_pcgStep (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (st : PCGState (Fin c × I)) :
    unoCGStepComplex A T_U Φ st = pcgStep A (unoPrecondFromComplex T_U Φ) st := by
  rw [unoCGStepComplex_def, pcgStep_def]; dsimp only; rw [← unoPrecondFromComplex_mulVec]

/-- On a complexified real transform `T.map Complex.ofReal`, `unoCGStepComplex` reduces to
`unoCGStep`. -/
theorem unoCGStepComplex_map_ofReal (A T : Matrix (Fin c × I) (Fin c × I) ℝ)
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (st : PCGState (Fin c × I)) :
    unoCGStepComplex A (T.map Complex.ofReal) Φ st = unoCGStep A T Φ st := by
  rw [unoCGStepComplex_eq_pcgStep, unoPrecondFromComplex_map_ofReal, unoCGStep_eq_pcgStep]

/-- Exact-arithmetic `m`-step trajectory of complex-unitary UNO-CG (`unoCGRunIterComplex`). -/
noncomputable def unoCGRunIterComplex (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) : ℕ → PCGState (Fin c × I)
  | 0 => pcgInit A f u₀
  | m + 1 =>
      let st := unoCGRunIterComplex A T_U Φ f u₀ m
      if ‖st.res‖ = 0 then st else unoCGStepComplex A T_U Φ st

@[simp, grind =] theorem unoCGRunIterComplex_zero (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) :
    unoCGRunIterComplex A T_U Φ f u₀ 0 = pcgInit A f u₀ := by rfl

theorem unoCGRunIterComplex_succ (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (m : ℕ) :
    unoCGRunIterComplex A T_U Φ f u₀ (m + 1) =
      if ‖(unoCGRunIterComplex A T_U Φ f u₀ m).res‖ = 0 then unoCGRunIterComplex A T_U Φ f u₀ m
      else unoCGStepComplex A T_U Φ (unoCGRunIterComplex A T_U Φ f u₀ m) := by rfl

/-- Exact trajectory agreement between `unoCGRunIterComplex` and `pcgRunIter` with
`unoPrecondFromComplex T_U Φ` at every step `m : ℕ`. -/
theorem unoCGRunIterComplex_eq_pcgRunIter (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (m : ℕ) :
    unoCGRunIterComplex A T_U Φ f u₀ m = pcgRunIter A (unoPrecondFromComplex T_U Φ) f u₀ m := by
  induction m with
  | zero => rw [unoCGRunIterComplex_zero, pcgRunIter_zero]
  | succ m ih => rw [unoCGRunIterComplex_succ, pcgRunIter_succ, ih, unoCGStepComplex_eq_pcgStep]

/-- Trajectory agreement between `unoCGRunIterComplex` and `pcgRunIter A P` whenever
`P.map Complex.ofReal = unoPrecondComplex T_U Φ`. -/
theorem unoCGRunIterComplex_eq_pcgRunIter_of_map_eq {A P : Matrix (Fin c × I) (Fin c × I) ℝ}
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hP : P.map Complex.ofReal = unoPrecondComplex T_U Φ)
    (f u₀ : Fin c × I → ℝ) (m : ℕ) :
    unoCGRunIterComplex A T_U Φ f u₀ m = pcgRunIter A P f u₀ m := by
  rw [eq_unoPrecondFromComplex_of_map_ofReal_eq hP, unoCGRunIterComplex_eq_pcgRunIter]

/-- Tolerance-halting trajectory of complex-unitary UNO-CG (`unoCGRunTolComplex`), stopping once
`‖r‖_∞ ≤ ε`. -/
noncomputable def unoCGRunTolComplex (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (ε : ℝ) : ℕ → PCGState (Fin c × I)
  | 0 => pcgInit A f u₀
  | m + 1 =>
      let st := unoCGRunTolComplex A T_U Φ f u₀ ε m
      if ‖st.res‖ ≤ ε then st else unoCGStepComplex A T_U Φ st

@[simp, grind =] theorem unoCGRunTolComplex_zero_step (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (ε : ℝ) :
    unoCGRunTolComplex A T_U Φ f u₀ ε 0 = pcgInit A f u₀ := by rfl

theorem unoCGRunTolComplex_succ (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (ε : ℝ) (m : ℕ) :
    unoCGRunTolComplex A T_U Φ f u₀ ε (m + 1) =
      if ‖(unoCGRunTolComplex A T_U Φ f u₀ ε m).res‖ ≤ ε then unoCGRunTolComplex A T_U Φ f u₀ ε m
      else unoCGStepComplex A T_U Φ (unoCGRunTolComplex A T_U Φ f u₀ ε m) := by rfl

/-- Exact trajectory agreement between `unoCGRunTolComplex` and `pcgRunTol` with
`unoPrecondFromComplex T_U Φ` at every step `m : ℕ`. -/
theorem unoCGRunTolComplex_eq_pcgRunTol (A : Matrix (Fin c × I) (Fin c × I) ℝ)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (f u₀ : Fin c × I → ℝ) (ε : ℝ) (m : ℕ) :
    unoCGRunTolComplex A T_U Φ f u₀ ε m = pcgRunTol A (unoPrecondFromComplex T_U Φ) f u₀ ε m := by
  induction m with
  | zero => rw [unoCGRunTolComplex_zero_step, pcgRunTol_zero_step]
  | succ m ih => rw [unoCGRunTolComplex_succ, pcgRunTol_succ, ih, unoCGStepComplex_eq_pcgStep]

/-- Finite-step stopping guarantee for `unoCGRunTolComplex` over complex unitary `T_U` when
`unoPrecondComplex T_U Φ` is real-valued (`hReal`), `0 < ε`, and `c * Fintype.card I ≤ m`. -/
theorem norm_unoCGRunTolComplex_res_le_of_card_le {A : Matrix (Fin c × I) (Fin c × I) ℝ}
    (hA : A.PosDef) {T_U : Matrix (Fin c × I) (Fin c × I) ℂ}
    (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ) {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hΦ : ∀ i : I, (Φ i).PosDef)
    (hReal : (unoPrecondFromComplex T_U Φ).map Complex.ofReal = unoPrecondComplex T_U Φ)
    (f u₀ : Fin c × I → ℝ) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : c * Fintype.card I ≤ m) :
    ‖(unoCGRunTolComplex A T_U Φ f u₀ ε m).res‖ ≤ ε := by
  rw [unoCGRunTolComplex_eq_pcgRunTol]
  exact norm_pcgRunTol_res_le_of_card_le hA
    ((posDef_of_map_eq_unoPrecondComplex_iff hT hReal).mpr hΦ) f u₀ hε
    (by simpa [Fintype.card_prod] using hm)

end Algorithm2UNOCG

/-! ### Section 4.2.4: FLOP Decomposition (`eq:fno-flops`) -/

section FlopDecomposition

/-- Approximate floating-point operation count $c n \log n + c^2 n + c n \log n$ for one
application of the discrete UNO preconditioner $\mathcal{T}^{-1}(Q\,\mathcal{T}(\bullet))$. -/
def unoApplyFlops (c n : ℕ) (logn : ℝ) : ℝ :=
  (c : ℝ) * (n : ℝ) * logn + (c : ℝ) ^ 2 * (n : ℝ) + (c : ℝ) * (n : ℝ) * logn

theorem unoApplyFlops_def (c n : ℕ) (logn : ℝ) : unoApplyFlops c n logn =
    (c : ℝ) * (n : ℝ) * logn + (c : ℝ) ^ 2 * (n : ℝ) + (c : ℝ) * (n : ℝ) * logn := by rfl

@[simp, grind =] theorem unoApplyFlops_apply (c n : ℕ) (logn : ℝ) : unoApplyFlops c n logn =
    (c : ℝ) * (n : ℝ) * logn + (c : ℝ) ^ 2 * (n : ℝ) + (c : ℝ) * (n : ℝ) * logn := by rfl

/-- Simplified two-term form $2 c n \log n + c^2 n$ of `unoApplyFlops`. -/
theorem unoApplyFlops_eq (c n : ℕ) (logn : ℝ) :
    unoApplyFlops c n logn = 2 * (c : ℝ) * (n : ℝ) * logn + (c : ℝ) ^ 2 * (n : ℝ) := by
  rw [unoApplyFlops_def]; ring

/-- Nonnegativity of `unoApplyFlops c n logn` whenever `0 ≤ logn`. -/
theorem unoApplyFlops_nonneg (c n : ℕ) {logn : ℝ} (hlog : 0 ≤ logn) :
    0 ≤ unoApplyFlops c n logn := by rw [unoApplyFlops_def]; positivity

end FlopDecomposition

/-! ### Section 4.2.4: Guaranteed Convergence of UNO-CG and Local-Parametrization Specializations -/

section UNOConvergence

variable {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact convergence of `unoCGRunIter` in at most `c * Fintype.card I` steps when `A.PosDef`,
`T` is orthogonal, and every mode block `Φ i` is positive definite. -/
theorem unoCGRunIter_sol_eq_of_card_le {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin c × I) (Fin c × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).PosDef)
    (f u₀ : Fin c × I → ℝ) {m : ℕ} (hm : c * Fintype.card I ≤ m) :
    (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0 := by
  rw [unoCGRunIter_eq_pcgRunIter]
  exact pcgRunIter_sol_eq_of_card_le hA ((posDef_unoPrecondReal_iff hT Φ).mpr hΦ) f u₀
    (by simpa [Fintype.card_prod] using hm)

/-- Guaranteed convergence of UNO-CG: finite-step exact convergence in at most `c * Fintype.card I`
steps together with the Chebyshev energy-norm contraction bound at every step `m : ℕ`. -/
theorem unoCGRunIter_converges_of_posDef [Nonempty (Fin c × I)]
    {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin c × I) (Fin c × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).PosDef) (f u₀ : Fin c × I → ℝ) :
    (∀ m : ℕ, c * Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ, let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA ((posDef_unoPrecondReal_iff hT Φ).mpr hΦ)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  refine ⟨fun m hm ↦ unoCGRunIter_sol_eq_of_card_le hA hT hΦ f u₀ hm, fun m ↦ ?_⟩
  dsimp only; rw [unoCGRunIter_eq_pcgRunIter]
  exact energyNorm_pcgRunIter_sub_le hA ((posDef_unoPrecondReal_iff hT Φ).mpr hΦ) f u₀ m

private lemma unoCGRunIter_converges_localParam_aux [Nonempty (Fin c × I)]
    {Θ : Type*} {k_max : ℕ} (conjOp : I → I) (modes : Fin k_max ↪ I)
    (ψ : Θ → Matrix (Fin c) (Fin c) ℝ) {θ₀ : Θ} (hθ₀ : (ψ θ₀).PosDef)
    (hψ : ∀ θ : Θ, (ψ θ).PosSemidef) (θ_modes : Fin k_max → Θ)
    {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin c × I) (Fin c × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ)
    (f u₀ : Fin c × I → ℝ) :
    let Φ := unoModeFundSol (ψ θ₀) (unoParamKernel conjOp modes ψ θ_modes)
    (unoPrecondReal T Φ).PosDef ∧
    (∀ m : ℕ, c * Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ, let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA ((posDef_unoPrecondReal_iff hT Φ).mpr fun i ↦
        posDef_unoModeFundSol_unoParamKernel conjOp modes hθ₀ hψ θ_modes i)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  have hΦ := posDef_unoModeFundSol_unoParamKernel conjOp modes hθ₀ hψ θ_modes
  obtain ⟨hconv, hrate⟩ := unoCGRunIter_converges_of_posDef hA hT hΦ f u₀
  exact ⟨(posDef_unoPrecondReal_iff hT _).mpr hΦ, hconv, hrate⟩

/-- Convergence specialization of `unoCGRunIter` to scalar (`c = 1`) Cholesky-like local
parametrization `localParam1` when `θ 0 0 ≠ 0`. -/
theorem unoCGRunIter_converges_localParam1 [Nonempty I] {k_max : ℕ}
    (conjOp : I → I) (modes : Fin k_max ↪ I)
    {A : Matrix (Fin 1 × I) (Fin 1 × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin 1 × I) (Fin 1 × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin 1 × I) ℝ)
    (θ : Fin (k_max + 1) → Fin 1 → ℝ) (h0 : θ 0 0 ≠ 0) (f u₀ : Fin 1 × I → ℝ) :
    let Φ := unoModeFundSol (localParam1 (θ 0))
      (unoParamKernel conjOp modes localParam1 (fun r ↦ θ r.succ))
    (unoPrecondReal T Φ).PosDef ∧
    (∀ m : ℕ, Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ,
      let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA
        ((posDef_unoPrecondReal_iff hT Φ).mpr fun i ↦ posDef_unoModeFundSol_unoParamKernel
          conjOp modes ((posDef_localParam1_iff (θ 0)).mpr h0) posSemidef_localParam1 _ i)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  obtain ⟨hP, hconv, hrate⟩ := unoCGRunIter_converges_localParam_aux conjOp modes localParam1
    ((posDef_localParam1_iff (θ 0)).mpr h0) posSemidef_localParam1 (fun r ↦ θ r.succ) hA hT f u₀
  exact ⟨hP, fun m hm ↦ hconv m (by simpa using hm), hrate⟩

/-- Convergence specialization of `unoCGRunIter` to 2-component (`c = 2`) Cholesky-like local
parametrization `localParam2` when `θ 0 0 ≠ 0` and `θ 0 1 ≠ 0`. -/
theorem unoCGRunIter_converges_localParam2 [Nonempty I] {k_max : ℕ}
    (conjOp : I → I) (modes : Fin k_max ↪ I)
    {A : Matrix (Fin 2 × I) (Fin 2 × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin 2 × I) (Fin 2 × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin 2 × I) ℝ)
    (θ : Fin (k_max + 1) → Fin 3 → ℝ) (h0 : θ 0 0 ≠ 0) (h1 : θ 0 1 ≠ 0) (f u₀ : Fin 2 × I → ℝ) :
    let Φ := unoModeFundSol (localParam2 (θ 0))
      (unoParamKernel conjOp modes localParam2 (fun r ↦ θ r.succ))
    (unoPrecondReal T Φ).PosDef ∧
    (∀ m : ℕ, 2 * Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ,
      let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA
        ((posDef_unoPrecondReal_iff hT Φ).mpr fun i ↦ posDef_unoModeFundSol_unoParamKernel
          conjOp modes ((posDef_localParam2_iff (θ 0)).mpr ⟨h0, h1⟩) posSemidef_localParam2 _ i)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) :=
  unoCGRunIter_converges_localParam_aux conjOp modes localParam2
    ((posDef_localParam2_iff (θ 0)).mpr ⟨h0, h1⟩) posSemidef_localParam2 (fun r ↦ θ r.succ)
    hA hT f u₀

/-- Convergence specialization of `unoCGRunIter` to 3-component (`c = 3`) Cholesky-like local
parametrization `localParam3` when `θ 0 0 ≠ 0`, `θ 0 1 ≠ 0`, and `θ 0 3 ≠ 0`. -/
theorem unoCGRunIter_converges_localParam3 [Nonempty I] {k_max : ℕ}
    (conjOp : I → I) (modes : Fin k_max ↪ I)
    {A : Matrix (Fin 3 × I) (Fin 3 × I) ℝ} (hA : A.PosDef)
    {T : Matrix (Fin 3 × I) (Fin 3 × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin 3 × I) ℝ)
    (θ : Fin (k_max + 1) → Fin 6 → ℝ) (h0 : θ 0 0 ≠ 0) (h1 : θ 0 1 ≠ 0) (h3 : θ 0 3 ≠ 0)
    (f u₀ : Fin 3 × I → ℝ) :
    let Φ := unoModeFundSol (localParam3 (θ 0))
      (unoParamKernel conjOp modes localParam3 (fun r ↦ θ r.succ))
    (unoPrecondReal T Φ).PosDef ∧
    (∀ m : ℕ, 3 * Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ,
      let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA
        ((posDef_unoPrecondReal_iff hT Φ).mpr fun i ↦ posDef_unoModeFundSol_unoParamKernel
          conjOp modes ((posDef_localParam3_iff (θ 0)).mpr ⟨h0, h1, h3⟩)
          posSemidef_localParam3 _ i)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) :=
  unoCGRunIter_converges_localParam_aux conjOp modes localParam3
    ((posDef_localParam3_iff (θ 0)).mpr ⟨h0, h1, h3⟩) posSemidef_localParam3 (fun r ↦ θ r.succ)
    hA hT f u₀

/-- Exact convergence of `unoCGRunIterComplex` in at most `c * Fintype.card I` steps when
`A.PosDef`, `T_U` is complex unitary, `unoPrecondComplex T_U Φ` is real-valued, and every mode
block `Φ i` is positive definite. -/
theorem unoCGRunIterComplex_sol_eq_of_card_le {A : Matrix (Fin c × I) (Fin c × I) ℝ}
    (hA : A.PosDef) {T_U : Matrix (Fin c × I) (Fin c × I) ℂ}
    (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ) {Φ : I → Matrix (Fin c) (Fin c) ℝ}
    (hΦ : ∀ i : I, (Φ i).PosDef)
    (hReal : (unoPrecondFromComplex T_U Φ).map Complex.ofReal = unoPrecondComplex T_U Φ)
    (f u₀ : Fin c × I → ℝ) {m : ℕ} (hm : c * Fintype.card I ≤ m) :
    (unoCGRunIterComplex A T_U Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧
      (unoCGRunIterComplex A T_U Φ f u₀ m).res = 0 := by
  rw [unoCGRunIterComplex_eq_pcgRunIter]
  exact pcgRunIter_sol_eq_of_card_le hA
    ((posDef_of_map_eq_unoPrecondComplex_iff hT hReal).mpr hΦ) f u₀
    (by simpa [Fintype.card_prod] using hm)

/-- Guaranteed convergence of complex-unitary UNO-CG: finite-step exact convergence in at most
`c * Fintype.card I` steps together with the Chebyshev energy-norm contraction bound at every step
`m : ℕ`. -/
theorem unoCGRunIterComplex_converges_of_posDef [Nonempty (Fin c × I)]
    {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosDef)
    {T_U : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T_U ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).PosDef)
    (hReal : (unoPrecondFromComplex T_U Φ).map Complex.ofReal = unoPrecondComplex T_U Φ)
    (f u₀ : Fin c × I → ℝ) :
    (∀ m : ℕ, c * Fintype.card I ≤ m →
      (unoCGRunIterComplex A T_U Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧
        (unoCGRunIterComplex A T_U Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ, let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA
        ((posDef_of_map_eq_unoPrecondComplex_iff hT hReal).mpr hΦ)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIterComplex A T_U Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  refine ⟨fun m hm ↦ unoCGRunIterComplex_sol_eq_of_card_le hA hT hΦ hReal f u₀ hm, fun m ↦ ?_⟩
  dsimp only; rw [unoCGRunIterComplex_eq_pcgRunIter]
  exact energyNorm_pcgRunIter_sub_le hA
    ((posDef_of_map_eq_unoPrecondComplex_iff hT hReal).mpr hΦ) f u₀ m

/-- Periodic 2D DFT UNO-CG convergence: under mode negation symmetry
$\Phi(-\xi_1, -\xi_2) = \Phi(\xi_1, \xi_2)$ and modewise positive definiteness, the real periodic
preconditioner `unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ` is positive definite and
`unoCGRunIterComplex` converges in at most `c * (nr * nc)` steps with the Chebyshev energy-norm
bound. -/
theorem unoCGRunIterComplex_converges_dft2D {c nr nc : ℕ} [NeZero c] [NeZero nr] [NeZero nc]
    {A : Matrix (Fin c × (Fin nr × Fin nc)) (Fin c × (Fin nr × Fin nc)) ℝ} (hA : A.PosDef)
    {Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ}
    (hSymm : ∀ ξ : Fin nr × Fin nc, Φ (-ξ.1, -ξ.2) = Φ ξ)
    (hΦ : ∀ ξ : Fin nr × Fin nc, (Φ ξ).PosDef)
    (f u₀ : Fin c × (Fin nr × Fin nc) → ℝ) :
    let T_U := unoTransformDFT2D c nr nc
    (unoPrecondFromComplex T_U Φ).PosDef ∧
    (∀ m : ℕ, c * (nr * nc) ≤ m →
      (unoCGRunIterComplex A T_U Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧
        (unoCGRunIterComplex A T_U Φ f u₀ m).res = 0) ∧
    (∀ m : ℕ, let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix hA
        ((posDef_unoPrecondFromComplex_dft2D_iff hSymm).mpr hΦ)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIterComplex A T_U Φ f u₀ m).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ m * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  intro T_U
  have hT := unoTransformDFT2D_mem_unitaryGroup c nr nc
  have hReal := map_ofReal_unoPrecondFromComplex_dft2D hSymm
  obtain ⟨hconv, hrate⟩ := unoCGRunIterComplex_converges_of_posDef hA hT hΦ hReal f u₀
  refine ⟨(posDef_unoPrecondFromComplex_dft2D_iff hSymm).mpr hΦ, fun m hm ↦ hconv m ?_, hrate⟩
  simpa [Fintype.card_prod] using hm

end UNOConvergence

/-! ### Remark 2 (Kaasschieter 1988): Semidefinite Preconditioned CG on `range(A)` -/

section SemidefiniteRangeConvergence

variable {I : Type*} [Fintype I]

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {A : Matrix I I ℝ}
    (hA : A.PosSemidef) {v : I → ℝ} (hv : v ⬝ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  have hAsym : A.IsSymm := hA.isHermitian.isSymm
  have horth : ∀ w : I → ℝ, w ⬝ᵥ (A *ᵥ v) = 0 := fun w ↦ by
    set a := w ⬝ᵥ (A *ᵥ v); set b := w ⬝ᵥ (A *ᵥ w)
    have hb_nonneg : 0 ≤ b := by simpa [b, star_trivial] using hA.dotProduct_mulVec_nonneg w
    set t := -a / (b + 1)
    have hquad : 0 ≤ (v + t • w) ⬝ᵥ (A *ᵥ (v + t • w)) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (v + t • w)
    have hexp : (v + t • w) ⬝ᵥ (A *ᵥ (v + t • w)) = v ⬝ᵥ (A *ᵥ v) + 2 * t * a + t ^ 2 * b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, ← hAsym.dotProduct_mulVec_comm (x := w) (y := v)]
      dsimp only [a, b]; ring
    rw [hexp, hv, zero_add] at hquad
    have hden : 0 < b + 1 := by linarith
    have hmul : 0 ≤ (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 := mul_nonneg hquad (sq_nonneg _)
    have hident : (2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 = -(a ^ 2 * (b + 2)) := by
      dsimp only [t]; field_simp [hden.ne']; ring
    rw [hident] at hmul; exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a])
  ext i; exact (dotProduct_self_eq_zero.mp (horth (A *ᵥ v))) ▸ rfl

private lemma dotProduct_mulVec_pos_of_posSemidef_mem_range {A : Matrix I I ℝ}
    (hA : A.PosSemidef) {v : I → ℝ} (hv : v ∈ LinearMap.range A.mulVecLin) (hne : v ≠ 0) :
    0 < v ⬝ᵥ (A *ᵥ v) := by
  refine lt_of_le_of_ne (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v)
    fun heq ↦ hne ?_
  have hAv : A *ᵥ v = 0 := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hA heq.symm
  rcases hv with ⟨x, hx⟩; change A *ᵥ x = v at hx
  exact dotProduct_self_eq_zero.mp (by
    rw [← hx, hA.isHermitian.isSymm.dotProduct_mulVec_comm, hx, hAv, dotProduct_zero])

private lemma semidef_pcgStep_nonbreakdown {A P : Matrix I I ℝ} (hA : A.PosSemidef)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (P *ᵥ v))
    {st : PCGState I} (hr_mem : st.res ∈ LinearMap.range A.mulVecLin) (hres : st.res ≠ 0)
    (_ : 0 < st.gamma) (horth : st.res ⬝ᵥ st.searchDir = 0) :
    let γ₁ := st.res ⬝ᵥ (P *ᵥ st.res); let d' := (pcgStep A P st).searchDir
    0 < γ₁ ∧ 0 < d' ⬝ᵥ (A *ᵥ d') := by
  intro γ₁ d'
  have hγ₁ : 0 < γ₁ := hP_range st.res hr_mem hres
  have hrd' : st.res ⬝ᵥ d' = γ₁ := by
    dsimp only [d', γ₁]
    rw [pcgStep_searchDir, dotProduct_add, dotProduct_smul, horth, smul_eq_mul, mul_zero, add_zero]
  have hAd'_ne : A *ᵥ d' ≠ 0 := fun h0 ↦ by
    rcases hr_mem with ⟨x, hx⟩; change A *ᵥ x = st.res at hx
    have hzero : st.res ⬝ᵥ d' = 0 := by
      rw [← hx, dotProduct_comm, hA.isHermitian.isSymm.dotProduct_mulVec_comm, h0, dotProduct_zero]
    linarith
  have hd'Ad' : 0 ≤ d' ⬝ᵥ (A *ᵥ d') := by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg d'
  exact ⟨hγ₁, lt_of_le_of_ne hd'Ad' fun heq ↦
    hAd'_ne (mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hA heq.symm)⟩

private lemma semidef_pcgRunIter_step_fields (A P : Matrix I I ℝ) (f u₀ : I → ℝ) {m : ℕ}
    (h : (pcgRunIter A P f u₀ m).res ≠ 0) :
    let st := pcgRunIter A P f u₀
    (st (m + 1)).gamma = (st m).res ⬝ᵥ (P *ᵥ (st m).res) ∧
      (st (m + 1)).searchDir =
        P *ᵥ (st m).res + ((st (m + 1)).gamma / (st m).gamma) • (st m).searchDir ∧
      (st (m + 1)).sol = (st m).sol + ((st (m + 1)).gamma /
        ((st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir))) • (st (m + 1)).searchDir ∧
      (st (m + 1)).res = (st m).res - ((st (m + 1)).gamma /
        ((st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir))) •
        (A *ᵥ (st (m + 1)).searchDir) := by
  intro st
  have hs : st (m + 1) = pcgStep A P (st m) := pcgRunIter_succ_of_res_ne_zero A P f u₀ h
  have hγ : (st (m + 1)).gamma = (st m).res ⬝ᵥ (P *ᵥ (st m).res) := by rw [hs, pcgStep_gamma]
  have hd : (st (m + 1)).searchDir =
      P *ᵥ (st m).res + ((st (m + 1)).gamma / (st m).gamma) • (st m).searchDir := by
    conv_lhs => rw [hs, pcgStep_searchDir]; rw [← hγ]
  refine ⟨hγ, hd, ?_, ?_⟩
  · conv_lhs => rw [hs, pcgStep_def]; dsimp only; rw [← hγ, ← hd]
  · conv_lhs => rw [hs, pcgStep_def]; dsimp only; rw [← hγ, ← hd]

private lemma semidef_dotProduct_eq_zero_of_mem_span {r v : I → ℝ} {S : Set (I → ℝ)}
    (hv : v ∈ Submodule.span ℝ S) (h : ∀ w ∈ S, r ⬝ᵥ w = 0) : r ⬝ᵥ v = 0 :=
  Submodule.span_induction h (by simp)
    (fun x y _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [dotProduct_smul, hx, smul_eq_mul, mul_zero]) hv

private noncomputable def semidefDirSpan (A P : Matrix I I ℝ) (f u₀ : I → ℝ) (m : ℕ) :
    Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ ((fun j ↦ (pcgRunIter A P f u₀ (j + 1)).searchDir) '' Set.Iio m)

private lemma semidefDirSpan_mono (A P : Matrix I I ℝ) (f u₀ : I → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    semidefDirSpan A P f u₀ k ≤ semidefDirSpan A P f u₀ m :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hkm))

private lemma semidef_searchDir_mem (A P : Matrix I I ℝ) (f u₀ : I → ℝ) (m : ℕ) :
    (pcgRunIter A P f u₀ m).searchDir ∈ semidefDirSpan A P f u₀ m := by
  cases m with
  | zero => simp [pcgInit_def]
  | succ k => exact Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩

private lemma semidef_preRes_mem (A P : Matrix I I ℝ) (f u₀ : I → ℝ) {j m : ℕ} (hjm : j < m)
    (hrj : (pcgRunIter A P f u₀ j).res ≠ 0) :
    P *ᵥ (pcgRunIter A P f u₀ j).res ∈ semidefDirSpan A P f u₀ m := by
  rw [eq_sub_of_add_eq (semidef_pcgRunIter_step_fields A P f u₀ hrj).2.1.symm]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, hjm, rfl⟩) (Submodule.smul_mem _ _
    (semidefDirSpan_mono A P f u₀ hjm.le (semidef_searchDir_mem A P f u₀ j)))

private lemma semidef_pcgRunIter_invariants {A P : Matrix I I ℝ} (hA : A.PosSemidef)
    (hPsym : P.IsSymm)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (P *ᵥ v))
    {f : I → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin) (u₀ : I → ℝ) :
    ∀ m : ℕ, (∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0) →
      (∀ k ≤ m, 0 < (pcgRunIter A P f u₀ k).gamma) ∧
      (∀ j < m, (pcgRunIter A P f u₀ m).res ⬝ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir = 0) ∧
      (∀ i j, i < j → j < m → (pcgRunIter A P f u₀ (i + 1)).searchDir ⬝ᵥ
          (A *ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir) = 0) ∧
      (∀ j < m, 0 < (pcgRunIter A P f u₀ (j + 1)).searchDir ⬝ᵥ
        (A *ᵥ (pcgRunIter A P f u₀ (j + 1)).searchDir)) := by
  have hAsym : A.IsSymm := hA.isHermitian.isSymm
  have hr_mem : ∀ k : ℕ, (pcgRunIter A P f u₀ k).res ∈ LinearMap.range A.mulVecLin := fun k ↦ by
    rw [pcgRunIter_res_eq]; exact Submodule.sub_mem _ hf ⟨_, rfl⟩
  let st := pcgRunIter A P f u₀
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun k hk ↦ ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _), fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    rw [Nat.eq_zero_of_le_zero hk, pcgRunIter_zero, pcgInit_def]; exact zero_lt_one
  | succ m ih =>
    intro hne
    have hne_m : ∀ k < m, (st k).res ≠ 0 := fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    have hrm_ne : (st m).res ≠ 0 := hne m (Nat.lt_succ_self m)
    obtain ⟨hγ_m, horth_d_m, hconj_m, hpos_m⟩ := ih hne_m
    obtain ⟨hγ_succ_eq, hd_succ_eq, _, hres_eq⟩ := semidef_pcgRunIter_step_fields A P f u₀ hrm_ne
    have horth_m : ∀ j < m, (st m).res ⬝ᵥ (P *ᵥ (st j).res) = 0 := fun j hj ↦
      semidef_dotProduct_eq_zero_of_mem_span (semidef_preRes_mem A P f u₀ hj (hne_m j hj))
        fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ horth_d_m k hk
    have hrd_m : (st m).res ⬝ᵥ (st m).searchDir = 0 :=
      semidef_dotProduct_eq_zero_of_mem_span (semidef_searchDir_mem A P f u₀ m)
        fun _ ⟨k, hk, hEq⟩ ↦ hEq ▸ horth_d_m k hk
    have hγ_m_pos : 0 < (st m).gamma := hγ_m m le_rfl
    obtain ⟨hγ_succ_pos_step, hd_succ_pos_step⟩ :=
      semidef_pcgStep_nonbreakdown hA hP_range (hr_mem m) hrm_ne hγ_m_pos hrd_m
    have hγ_succ_pos : 0 < (st (m + 1)).gamma := by
      simpa only [st, pcgRunIter_succ_of_res_ne_zero A P f u₀ hrm_ne, pcgStep_gamma]
        using hγ_succ_pos_step
    have hd_succ_pos : 0 < (st (m + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir) := by
      simpa only [st, pcgRunIter_succ_of_res_ne_zero A P f u₀ hrm_ne] using hd_succ_pos_step
    have hrd_succ : (st m).res ⬝ᵥ (st (m + 1)).searchDir = (st (m + 1)).gamma := by
      change (st m).res ⬝ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir = _
      rw [hd_succ_eq, dotProduct_add, dotProduct_smul, hrd_m, smul_eq_mul, mul_zero, add_zero,
        hγ_succ_eq]
    have hAd_formula : ∀ j < m, let αj := (st (j + 1)).gamma /
          ((st (j + 1)).searchDir ⬝ᵥ (A *ᵥ (st (j + 1)).searchDir))
        A *ᵥ (st (j + 1)).searchDir = αj⁻¹ • ((st j).res - (st (j + 1)).res) := by
      intro j hj αj
      have hαj_pos : 0 < αj := div_pos (hγ_m (j + 1) (Nat.succ_le_of_lt hj)) (hpos_m j hj)
      rw [show (st j).res - (st (j + 1)).res = αj • (A *ᵥ (st (j + 1)).searchDir) by
        change _ - (pcgRunIter A P f u₀ (j + 1)).res = _
        rw [(semidef_pcgRunIter_step_fields A P f u₀ (hne_m j hj)).2.2.2]
        dsimp only [αj, st]; abel, smul_smul, inv_mul_cancel₀ hαj_pos.ne', one_smul]
    have hconj_new : ∀ i < m, (st (i + 1)).searchDir ⬝ᵥ (A *ᵥ (st (m + 1)).searchDir) = 0 := by
      intro i hi; rw [← hAsym.dotProduct_mulVec_comm]
      change (pcgRunIter A P f u₀ (m + 1)).searchDir ⬝ᵥ _ = 0
      rw [hd_succ_eq, add_dotProduct, smul_dotProduct, smul_eq_mul]
      set αi := (st (i + 1)).gamma / ((st (i + 1)).searchDir ⬝ᵥ (A *ᵥ (st (i + 1)).searchDir))
      have hterm1 : (P *ᵥ (st m).res) ⬝ᵥ (A *ᵥ (st (i + 1)).searchDir) =
          -(αi⁻¹ * ((st m).res ⬝ᵥ (P *ᵥ (st (i + 1)).res))) := by
        have hsymP : ∀ x y : I → ℝ, (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P *ᵥ y) := fun x y ↦ by
          rw [← Matrix.vecMul_transpose, hPsym.eq, Matrix.dotProduct_mulVec]
        rw [hAd_formula i hi, dotProduct_smul, smul_eq_mul, dotProduct_sub, hsymP, hsymP,
          horth_m i hi, zero_sub, mul_neg]
      change (P *ᵥ (st m).res) ⬝ᵥ _ + _ = 0; rw [hterm1]
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ m from hi) with hi1_lt | hi1_eq
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [horth_m (i + 1) hi1_lt, mul_zero, neg_zero, zero_add,
          ← hAsym.dotProduct_mulVec_comm, hconj_m i k (by omega) (Nat.lt_succ_self k), mul_zero]
      · rw [hi1_eq, show αi⁻¹ = ((st m).searchDir ⬝ᵥ (A *ᵥ (st m).searchDir)) / (st m).gamma by
          simp only [αi, hi1_eq, inv_div]]; dsimp only [st] at hγ_m_pos ⊢; rw [← hγ_succ_eq]
        field_simp [hγ_m_pos.ne']; ring
    have horth_d_succ : ∀ j < m + 1, (st (m + 1)).res ⬝ᵥ (st (j + 1)).searchDir = 0 := by
      intro j hj; dsimp only [st]
      rw [hres_eq, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (A *ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir)]
      change (st m).res ⬝ᵥ (st (j + 1)).searchDir - _ = 0
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjm | hlt
      · rw [hjm, hrd_succ, div_mul_cancel₀ _ hd_succ_pos.ne', sub_self]
      · rw [horth_d_m j hlt, hconj_new j hlt, mul_zero, sub_zero]
    refine ⟨fun k hk ↦ (Nat.lt_or_eq_of_le (show k ≤ m + 1 from hk)).elim
        (fun hlt ↦ hγ_m k (Nat.lt_succ_iff.mp hlt)) (fun heq ↦ heq ▸ hγ_succ_pos),
      horth_d_succ, fun i j hij hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
        (fun hjm ↦ hjm ▸ hconj_new i (hjm ▸ hij)) (hconj_m i j hij),
      fun j hj ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
        (fun hjm ↦ hjm ▸ hd_succ_pos) (hpos_m j)⟩

private lemma mapsTo_range_of_ker_le {A P : Matrix I I ℝ} (hAsym : A.IsSymm)
    (hPsym : P.IsSymm) (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    {v : I → ℝ} (_ : v ∈ LinearMap.range A.mulVecLin) :
    P *ᵥ v ∈ LinearMap.range A.mulVecLin := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ I) := LinearMap.range A.toEuclideanLin
  have horth_ker : ∀ y : EuclideanSpace ℝ I, y ∈ Wᗮ → A *ᵥ y.ofLp = 0 := fun y hy ↦ by
    ext i
    have h1 := hy (A.toEuclideanLin (WithLp.toLp 2 (Pi.single i 1))) ⟨_, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    change (A *ᵥ Pi.single i 1) ⬝ᵥ y.ofLp = 0 at h1
    rw [dotProduct_comm, hAsym.dotProduct_mulVec_comm] at h1; simpa using h1
  have hmemW : (WithLp.toLp 2 (P *ᵥ v) : EuclideanSpace ℝ I) ∈ W := by
    rw [← Submodule.orthogonal_orthogonal W]; intro y hy
    have hPy : P *ᵥ y.ofLp = 0 := hker (horth_ker y hy)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm,
      hPsym.dotProduct_mulVec_comm, hPy, dotProduct_zero]
  rcases hmemW with ⟨x, hx⟩; exact ⟨x.ofLp, congrArg WithLp.ofLp hx⟩

/-- **Kaasschieter (1988) Semidefinite PCG Convergence Theorem**: for symmetric PSD `A` and
symmetric PSD `P` that is strictly positive definite on `LinearMap.range A.mulVecLin`, whenever
`f ∈ LinearMap.range A.mulVecLin`, every PCG residual stays in `LinearMap.range A.mulVecLin`,
non-breakdown holds until `res = 0`, and `pcgRunIter` solves `A *ᵥ u = f` within
`Module.finrank ℝ (LinearMap.range A.mulVecLin)` steps. -/
theorem pcgRunIter_semidefinite_converges {A P : Matrix I I ℝ} (hA : A.PosSemidef)
    (hP : P.PosSemidef)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (P *ᵥ v))
    {f : I → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin) (u₀ : I → ℝ) :
    (∀ m : ℕ, (pcgRunIter A P f u₀ m).res ∈ LinearMap.range A.mulVecLin) ∧
    (∀ m : ℕ, (pcgRunIter A P f u₀ m).res ≠ 0 →
      0 < (pcgRunIter A P f u₀ (m + 1)).gamma ∧
      0 < (pcgRunIter A P f u₀ (m + 1)).searchDir ⬝ᵥ
        (A *ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir)) ∧
    (∀ m : ℕ, Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ m →
      (pcgRunIter A P f u₀ m).res = 0 ∧ A *ᵥ (pcgRunIter A P f u₀ m).sol = f) := by
  have hAsym : A.IsSymm := hA.isHermitian.isSymm
  have hr_mem : ∀ m : ℕ, (pcgRunIter A P f u₀ m).res ∈ LinearMap.range A.mulVecLin := fun m ↦ by
    rw [pcgRunIter_res_eq]; exact Submodule.sub_mem _ hf ⟨_, rfl⟩
  have hnonbreak : ∀ m : ℕ, (pcgRunIter A P f u₀ m).res ≠ 0 →
      0 < (pcgRunIter A P f u₀ (m + 1)).gamma ∧
      0 < (pcgRunIter A P f u₀ (m + 1)).searchDir ⬝ᵥ
        (A *ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir) := by
    intro m hrm
    by_cases hall : ∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0
    · obtain ⟨hγ_all, _, _, hpos_all⟩ := semidef_pcgRunIter_invariants hA hP.isHermitian.isSymm
        hP_range hf u₀ (m + 1) fun k hk ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim
          (hall k) (fun heq ↦ heq ▸ hrm)
      exact ⟨hγ_all (m + 1) le_rfl, hpos_all m (Nat.lt_succ_self m)⟩
    · push Not at hall; obtain ⟨k, hkm, hkr⟩ := hall
      exact absurd (by rw [pcgRunIter_eq_of_res_eq_zero A P f u₀ hkr hkm.le, hkr]) hrm
  have hdim_bound : ∀ m : ℕ, (∀ k < m, (pcgRunIter A P f u₀ k).res ≠ 0) →
      m ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
    intro m hne
    obtain ⟨_, _, hconj, hpos⟩ := semidef_pcgRunIter_invariants hA hP.isHermitian.isSymm
      hP_range hf u₀ m hne
    let w : Fin m → LinearMap.range A.mulVecLin :=
      fun j ↦ ⟨A *ᵥ (pcgRunIter A P f u₀ (j.1 + 1)).searchDir, ⟨_, rfl⟩⟩
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hsum : ∑ j : Fin m, g j • (A *ᵥ (pcgRunIter A P f u₀ (j.1 + 1)).searchDir) = 0 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
          using congrArg Subtype.val hg
      have hdot : (pcgRunIter A P f u₀ (i.1 + 1)).searchDir ⬝ᵥ
          (∑ j : Fin m, g j • (A *ᵥ (pcgRunIter A P f u₀ (j.1 + 1)).searchDir)) = 0 := by
        rw [hsum, dotProduct_zero]
      rw [dotProduct_sum] at hdot; simp_rw [dotProduct_smul, smul_eq_mul] at hdot
      rw [Finset.sum_eq_single i] at hdot
      · exact (mul_eq_zero.mp hdot).resolve_right (hpos i.1 i.2).ne'
      · intro j _ hji
        rcases lt_trichotomy i.1 j.1 with hij | heq | hji'
        · rw [hconj i.1 j.1 hij j.2, mul_zero]
        · exact absurd (Fin.ext heq.symm) hji
        · rw [← hAsym.dotProduct_mulVec_comm, hconj j.1 i.1 hji' i.2, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa using hli.fintype_card_le_finrank
  refine ⟨hr_mem, hnonbreak, fun m hm ↦ ?_⟩
  set r_dim := Module.finrank ℝ (LinearMap.range A.mulVecLin)
  have hex : ∃ k ≤ r_dim, (pcgRunIter A P f u₀ k).res = 0 := by
    by_contra hall; push Not at hall
    have hle := hdim_bound (r_dim + 1) fun k hk ↦ hall k (Nat.lt_succ_iff.mp hk); omega
  obtain ⟨k, hkr, hk0⟩ := hex
  have hres0 : (pcgRunIter A P f u₀ m).res = 0 := by
    rw [pcgRunIter_eq_of_res_eq_zero A P f u₀ hk0 (hkr.trans hm), hk0]
  have hres_eq := pcgRunIter_res_eq A P f u₀ m; rw [hres0] at hres_eq
  exact ⟨hres0, (sub_eq_zero.mp hres_eq.symm).symm⟩

/-- **Subspace-Invariant Semidefinite PCG Convergence**: when `P` also maps
`LinearMap.ker A.mulVecLin` into `LinearMap.ker P.mulVecLin` (sharing the null space of `A`) and
`u₀ ∈ LinearMap.range A.mulVecLin`, every iterate `.sol` and `.res` stays in
`LinearMap.range A.mulVecLin`, non-breakdown holds, and convergence occurs within
`Module.finrank ℝ (LinearMap.range A.mulVecLin)` steps. -/
theorem pcgRunIter_semidefinite_range_converges {A P : Matrix I I ℝ}
    (hA : A.PosSemidef) (hP : P.PosSemidef)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (P *ᵥ v))
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker P.mulVecLin)
    {f u₀ : I → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin)
    (hu₀ : u₀ ∈ LinearMap.range A.mulVecLin) :
    (∀ m : ℕ, (pcgRunIter A P f u₀ m).sol ∈ LinearMap.range A.mulVecLin ∧
      (pcgRunIter A P f u₀ m).res ∈ LinearMap.range A.mulVecLin) ∧
    (∀ m : ℕ, (pcgRunIter A P f u₀ m).res ≠ 0 →
      0 < (pcgRunIter A P f u₀ (m + 1)).gamma ∧
      0 < (pcgRunIter A P f u₀ (m + 1)).searchDir ⬝ᵥ
        (A *ᵥ (pcgRunIter A P f u₀ (m + 1)).searchDir)) ∧
    (∀ m : ℕ, Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ m →
      (pcgRunIter A P f u₀ m).res = 0 ∧ A *ᵥ (pcgRunIter A P f u₀ m).sol = f) := by
  obtain ⟨hr_mem, hnonbreak, hconv⟩ := pcgRunIter_semidefinite_converges hA hP hP_range hf u₀
  have hmaps : ∀ v ∈ LinearMap.range A.mulVecLin, P *ᵥ v ∈ LinearMap.range A.mulVecLin :=
    fun v hv ↦ mapsTo_range_of_ker_le hA.isHermitian.isSymm hP.isHermitian.isSymm hker hv
  have hsol_dir : ∀ m : ℕ, (pcgRunIter A P f u₀ m).sol ∈ LinearMap.range A.mulVecLin ∧
      (pcgRunIter A P f u₀ m).searchDir ∈ LinearMap.range A.mulVecLin := by
    intro m; induction m with
    | zero => rw [pcgRunIter_zero, pcgInit_def]; exact ⟨hu₀, Submodule.zero_mem _⟩
    | succ m ih =>
      by_cases h0 : (pcgRunIter A P f u₀ m).res = 0
      · rw [pcgRunIter_succ_of_res_eq_zero A P f u₀ h0]; exact ih
      · obtain ⟨_, hd_eq, hsol_eq, _⟩ := semidef_pcgRunIter_step_fields A P f u₀ h0
        have hd_mem : (pcgRunIter A P f u₀ (m + 1)).searchDir ∈ LinearMap.range A.mulVecLin := by
          rw [hd_eq]; exact Submodule.add_mem _ (hmaps _ (hr_mem m)) (Submodule.smul_mem _ _ ih.2)
        refine ⟨?_, hd_mem⟩
        rw [hsol_eq]; exact Submodule.add_mem _ ih.1 (Submodule.smul_mem _ _ hd_mem)
  exact ⟨fun m ↦ ⟨(hsol_dir m).1, hr_mem m⟩, hnonbreak, hconv⟩

/-- Subspace-invariant semidefinite range convergence of real-transform `unoCGRunIter` with
`P = unoPrecondReal T Φ` sharing the null space of a positive semidefinite stiffness matrix `A`. -/
theorem unoCGRunIter_semidefinite_range_converges {c : ℕ} [DecidableEq I]
    {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosSemidef)
    (T : Matrix (Fin c × I) (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (hP : (unoPrecondReal T Φ).PosSemidef)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (unoPrecondReal T Φ *ᵥ v))
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (unoPrecondReal T Φ).mulVecLin)
    {f u₀ : Fin c × I → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin)
    (hu₀ : u₀ ∈ LinearMap.range A.mulVecLin) :
    (∀ m : ℕ, (unoCGRunIter A T Φ f u₀ m).sol ∈ LinearMap.range A.mulVecLin ∧
      (unoCGRunIter A T Φ f u₀ m).res ∈ LinearMap.range A.mulVecLin) ∧
    (∀ m : ℕ, (unoCGRunIter A T Φ f u₀ m).res ≠ 0 →
      0 < (unoCGRunIter A T Φ f u₀ (m + 1)).gamma ∧
      0 < (unoCGRunIter A T Φ f u₀ (m + 1)).searchDir ⬝ᵥ
        (A *ᵥ (unoCGRunIter A T Φ f u₀ (m + 1)).searchDir)) ∧
    (∀ m : ℕ, Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ m →
      (unoCGRunIter A T Φ f u₀ m).res = 0 ∧ A *ᵥ (unoCGRunIter A T Φ f u₀ m).sol = f) := by
  simp_rw [unoCGRunIter_eq_pcgRunIter]
  exact pcgRunIter_semidefinite_range_converges hA hP hP_range hker hf hu₀

/-- Subspace-invariant semidefinite range convergence of complex-unitary `unoCGRunIterComplex`
(including periodic DFT transforms under periodic or Neumann boundary conditions) when
`unoPrecondFromComplex T_U Φ` shares the null space of a positive semidefinite stiffness matrix
`A`. -/
theorem unoCGRunIterComplex_semidefinite_range_converges {c : ℕ} [DecidableEq I]
    {A : Matrix (Fin c × I) (Fin c × I) ℝ} (hA : A.PosSemidef)
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (hP : (unoPrecondFromComplex T_U Φ).PosSemidef)
    (hP_range : ∀ v ∈ LinearMap.range A.mulVecLin, v ≠ 0 →
      0 < v ⬝ᵥ (unoPrecondFromComplex T_U Φ *ᵥ v))
    (hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (unoPrecondFromComplex T_U Φ).mulVecLin)
    {f u₀ : Fin c × I → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin)
    (hu₀ : u₀ ∈ LinearMap.range A.mulVecLin) :
    (∀ m : ℕ, (unoCGRunIterComplex A T_U Φ f u₀ m).sol ∈ LinearMap.range A.mulVecLin ∧
      (unoCGRunIterComplex A T_U Φ f u₀ m).res ∈ LinearMap.range A.mulVecLin) ∧
    (∀ m : ℕ, (unoCGRunIterComplex A T_U Φ f u₀ m).res ≠ 0 →
      0 < (unoCGRunIterComplex A T_U Φ f u₀ (m + 1)).gamma ∧
      0 < (unoCGRunIterComplex A T_U Φ f u₀ (m + 1)).searchDir ⬝ᵥ
        (A *ᵥ (unoCGRunIterComplex A T_U Φ f u₀ (m + 1)).searchDir)) ∧
    (∀ m : ℕ, Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ m →
      (unoCGRunIterComplex A T_U Φ f u₀ m).res = 0 ∧
        A *ᵥ (unoCGRunIterComplex A T_U Φ f u₀ m).sol = f) := by
  simp_rw [unoCGRunIterComplex_eq_pcgRunIter]
  exact pcgRunIter_semidefinite_range_converges hA hP hP_range hker hf hu₀

end SemidefiniteRangeConvergence

/-! ### Section 6: Dirac Delta Fundamental Solution Extraction -/

section DiracDeltaExtraction

/-- Applying `unoPrecondReal T Φ` to a discrete unit impulse `Pi.single (j, x₀) 1` extracts the
corresponding column of the preconditioner matrix, and for channel-block transforms
$T = I_c \otimes T_0$ yields the discrete Green's function
$(i, x) \mapsto \sum_{\xi} T_0(\xi, x) \Phi(\xi)_{ij} T_0(\xi, x_0)$. -/
theorem unoPrecondReal_mulVec_single {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix (Fin c × I) (Fin c × I) ℝ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (j : Fin c) (x₀ : I) :
    unoPrecondReal T Φ *ᵥ Pi.single (j, x₀) 1 = (fun k ↦ unoPrecondReal T Φ k (j, x₀)) ∧
    ∀ (T₀ : Matrix I I ℝ), T = (1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀ →
      unoPrecondReal T Φ *ᵥ Pi.single (j, x₀) 1 =
        fun p : Fin c × I ↦ ∑ ξ : I, T₀ ξ p.2 * Φ ξ p.1 j * T₀ ξ x₀ := by
  refine ⟨Matrix.mulVec_single_one (unoPrecondReal T Φ) (j, x₀), fun T₀ hT ↦ ?_⟩
  subst hT; ext ⟨i, x⟩; rw [Matrix.mulVec_single_one]
  change unoPrecondReal ((1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀) Φ (i, x) (j, x₀) = _
  rw [unoPrecondReal_def, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ (k : Fin c) (ξ : I),
      (((1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀)ᵀ * unoSparseMatrix Φ) (i, x) (k, ξ) =
        T₀ ξ x * Φ ξ i k := fun k ξ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ m : Fin c, ∑ η : I, ((1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀)ᵀ (i, x) (m, η) *
        unoSparseMatrix Φ (m, η) (k, ξ) = if m = i then T₀ ξ x * Φ ξ i k else 0 := fun m ↦ by
      rcases eq_or_ne m i with rfl | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single ξ]
        · simp [Matrix.transpose_apply, Matrix.kroneckerMap_apply, unoSparseMatrix_apply]
        · intro η _ hη; simp [unoSparseMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hη]
        · intro hmem; exact absurd (Finset.mem_univ ξ) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; refine Finset.sum_eq_zero fun η _ ↦ ?_
        simp [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have houter : ∀ k : Fin c, ∑ ξ : I,
      (((1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀)ᵀ * unoSparseMatrix Φ) (i, x) (k, ξ) *
      ((1 : Matrix (Fin c) (Fin c) ℝ) ⊗ₖ T₀) (k, ξ) (j, x₀) =
      if k = j then ∑ ξ : I, T₀ ξ x * Φ ξ i j * T₀ ξ x₀ else 0 := fun k ↦ by
    rcases eq_or_ne k j with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [h1 k ξ]; simp [Matrix.kroneckerMap_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Applying `unoPrecondFromComplex T_U Φ` to a discrete unit impulse `Pi.single (j, x₀) 1`
extracts the corresponding column of the complex-unitary real preconditioner, and for channel-block
transforms $T_U = I_c \otimes T_0$ yields the discrete Green's function
$(i, x) \mapsto \mathrm{Re}\,\sum_{\xi} \overline{T_0(\xi, x)} \Phi(\xi)_{ij} T_0(\xi, x_0)$. -/
theorem unoPrecondFromComplex_mulVec_single {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin c × I) (Fin c × I) ℂ) (Φ : I → Matrix (Fin c) (Fin c) ℝ)
    (j : Fin c) (x₀ : I) :
    unoPrecondFromComplex T_U Φ *ᵥ Pi.single (j, x₀) 1 =
      (fun k ↦ unoPrecondFromComplex T_U Φ k (j, x₀)) ∧
    ∀ (T₀ : Matrix I I ℂ),
      T_U = ((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀ →
      unoPrecondFromComplex T_U Φ *ᵥ Pi.single (j, x₀) 1 =
        fun p : Fin c × I ↦ (∑ ξ : I, star (T₀ ξ p.2) * (Φ ξ p.1 j : ℂ) * T₀ ξ x₀).re := by
  refine ⟨Matrix.mulVec_single_one (unoPrecondFromComplex T_U Φ) (j, x₀), fun T₀ hT ↦ ?_⟩
  subst hT; ext ⟨i, x⟩
  rw [Matrix.mulVec_single_one]
  change unoPrecondFromComplex
    (((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀) Φ (i, x) (j, x₀) = _
  rw [unoPrecondFromComplex_apply]
  congr 1
  rw [unoPrecondComplex_def, Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ (k : Fin c) (ξ : I),
      ((((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀)ᴴ *
        (unoSparseMatrix Φ).map Complex.ofReal) (i, x) (k, ξ) =
        star (T₀ ξ x) * (Φ ξ i k : ℂ) := fun k ξ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ m : Fin c, ∑ η : I,
        ((((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀)ᴴ (i, x) (m, η) *
          ((unoSparseMatrix Φ).map Complex.ofReal) (m, η) (k, ξ)) =
        if m = i then star (T₀ ξ x) * (Φ ξ i k : ℂ) else 0 := fun m ↦ by
      rcases eq_or_ne m i with rfl | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single ξ]
        · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, unoSparseMatrix_apply]
        · intro η _ hη
          simp [unoSparseMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hη]
        · intro hmem; exact absurd (Finset.mem_univ ξ) hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; refine Finset.sum_eq_zero fun η _ ↦ ?_
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have houter : ∀ k : Fin c, ∑ ξ : I,
      ((((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀)ᴴ *
        (unoSparseMatrix Φ).map Complex.ofReal) (i, x) (k, ξ) *
      (((1 : Matrix (Fin c) (Fin c) ℝ).map Complex.ofReal) ⊗ₖ T₀) (k, ξ) (j, x₀) =
      if k = j then ∑ ξ : I, star (T₀ ξ x) * (Φ ξ i j : ℂ) * T₀ ξ x₀ else 0 := fun k ↦ by
    rcases eq_or_ne k j with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [h1 k ξ]; simp [Matrix.kroneckerMap_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Periodic 2D DFT Dirac-delta extraction: under mode negation symmetry
$\Phi(-\xi_1, -\xi_2) = \Phi(\xi_1, \xi_2)$, applying the real periodic UNO preconditioner
`unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ` to the unit impulse at `(j, x₀)` (including
at the origin `x₀ = (0, 0)`) matches the discrete FANS fundamental solution
`fansPrecondMatrix2D nr nc c` identically. -/
theorem unoPrecondFromComplex_dft2D_mulVec_single {c nr nc : ℕ} [NeZero nr] [NeZero nc]
    {Φ : Fin nr × Fin nc → Matrix (Fin c) (Fin c) ℝ}
    (hSymm : ∀ ξ : Fin nr × Fin nc, Φ (-ξ.1, -ξ.2) = Φ ξ)
    (j : Fin c) (x₀ : Fin nr × Fin nc) (p : Fin c × (Fin nr × Fin nc)) :
    ((unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ *ᵥ Pi.single (j, x₀) 1) p : ℂ) =
      fansPrecondMatrix2D nr nc c (fun a b ξ ↦ (Φ ξ a b : ℂ)) p (j, x₀) := by
  rw [Matrix.mulVec_single_one]
  change (unoPrecondFromComplex (unoTransformDFT2D c nr nc) Φ p (j, x₀) : ℂ) = _
  simpa only [Matrix.map_apply, unoTransformDFT2D_def,
    unoPrecondComplex_dft2D_eq_fansPrecondMatrix2D] using
    congrFun (congrFun (map_ofReal_unoPrecondFromComplex_dft2D hSymm) p) (j, x₀)

end DiracDeltaExtraction

/-! ### Sections 5 & 6: End-to-End Homogenization PDE + FEM + UNO-CG Synthesis -/

section EndToEndSynthesis

private lemma mem_unitaryGroup_map_ofReal_of_mem_orthogonalGroup {m : Type*} [Fintype m]
    [DecidableEq m] {T : Matrix m m ℝ} (hT : T ∈ Matrix.orthogonalGroup m ℝ) :
    T.map Complex.ofReal ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hT_orth : T * Tᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hT
  rw [show star (T.map Complex.ofReal) = (Tᵀ).map Complex.ofReal by ext i j; simp]; ext i j
  have hij := congrArg Complex.ofReal (congrFun (congrFun hT_orth i) j)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
    Complex.ofReal_mul] at hij ⊢
  split_ifs at hij ⊢ <;> simpa using hij

/-- Congruence reindexing `A.reindex e e` preserves `Matrix.PosDef`. -/
theorem posDef_reindex {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (e : m ≃ n) : (A.reindex e e).PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype n; classical
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨by ext i j; simp [Matrix.reindex_apply, hA.isHermitian.isSymm.apply], fun x hx ↦ ?_⟩
  have hxe : x ∘ e ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa using congr_fun h0 (e.symm i))
  have hdot : x ⬝ᵥ ((A.reindex e e) *ᵥ x) = (x ∘ e) ⬝ᵥ (A *ᵥ (x ∘ e)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [star_trivial, hdot]; simpa only [star_trivial] using hA.dotProduct_mulVec_pos hxe

/-- **End-to-End 2D $Q_1$ Thermal FEM + DST-I UNO-CG Synthesis**: on an $m \times m$ interior grid
($m \ge 1$, mesh size $h > 0$), the $Q_1$ stiffness matrix `Matrix.q1Stiffness2D m h` and the
2D DST-I scalar UNO preconditioner (`localParam1`, $\theta_0^{(0)} \ne 0$) are both symmetric
positive definite, and `unoCGRunIter` converges in at most $m^2$ steps with the Chebyshev
energy-norm contraction bound. -/
theorem endToEnd_thermal2D_q1_unocg (m : ℕ) [NeZero m] {h : ℝ} (hh : 0 < h) {k_max : ℕ}
    (modes : Fin k_max ↪ Fin m × Fin m) (θ : Fin (k_max + 1) → Fin 1 → ℝ) (h0 : θ 0 0 ≠ 0)
    (f u₀ : Fin 1 × (Fin m × Fin m) → ℝ) :
    let e : (Fin m × Fin m) ≃ (Fin 1 × (Fin m × Fin m)) :=
      (Equiv.uniqueProd (Fin m × Fin m) (Fin 1)).symm
    let A := (Matrix.q1Stiffness2D m h).reindex e e
    let T := unoTransformDST2D 1 m
    let Φ := unoModeFundSol (localParam1 (θ 0))
      (unoParamKernel id modes localParam1 (fun r ↦ θ r.succ))
    A.PosDef ∧ (unoPrecondReal T Φ).PosDef ∧
    (∀ k : ℕ, m ^ 2 ≤ k →
      (unoCGRunIter A T Φ f u₀ k).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ k).res = 0) ∧
    (∀ k : ℕ,
      let u_star := A⁻¹ *ᵥ f
      let hPA := Matrix.posDef_pcgPrecondMatrix
        (posDef_reindex (Matrix.posDef_q1Stiffness2D m hh) e)
        ((posDef_unoPrecondReal_iff (unoTransformDST2D_mem_orthogonalGroup 1 m) Φ).mpr fun i ↦
          posDef_unoModeFundSol_unoParamKernel id modes
            ((posDef_localParam1_iff (θ 0)).mpr h0) posSemidef_localParam1 _ i)
      A.energyNorm (WithLp.toLp 2 ((unoCGRunIter A T Φ f u₀ k).sol - u_star)) ≤
        2 * (cgRate hPA.spectralCond) ^ k * A.energyNorm (WithLp.toLp 2 (u₀ - u_star))) := by
  intro e A T Φ
  have hA : A.PosDef := posDef_reindex (Matrix.posDef_q1Stiffness2D m hh) e
  obtain ⟨hP, hconv, hrate⟩ := unoCGRunIter_converges_localParam1 id modes hA
    (unoTransformDST2D_mem_orthogonalGroup 1 m) θ h0 f u₀
  exact ⟨hA, hP, fun k hk ↦ hconv k (by simpa [sq] using hk), hrate⟩

/-- **End-to-End Two-Phase Coercive Galerkin Thermal Homogenization + UNO-CG Synthesis**:
for a two-phase RVE $\Omega = [-L_0/2, L_0/2]^2 = \Omega_0 \sqcup \Omega_1$ with positive phase
conductivities $\kappa_0, \kappa_1 > 0$, any conforming FEM space $V$ satisfying $H^1$ Poincaré
coercivity yields a symmetric positive definite Galerkin stiffness matrix that is solved to
exactness by `unoCGRunIter` in at most `Fintype.card I` steps. -/
theorem endToEnd_coercive_galerkin_unocg {L₀ : ℝ} {Ω₀ Ω₁ : Set (EuclideanSpace ℝ (Fin 2))}
    (hpart : IsTwoPhasePartition (rveDomain 2 L₀) Ω₀ Ω₁)
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (grad : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (hint_grad : ∀ v : V, MeasureTheory.IntegrableOn (fun x ↦ ‖grad v x‖ ^ 2)
      (rveDomain 2 L₀) MeasureTheory.volume)
    (hint_bilin : ∀ v : V, MeasureTheory.IntegrableOn
      (fun x ↦ ⟪grad v x, (twoPhaseConductivity (d := 2) Ω₀ Ω₁ κ₀ κ₁ x).toEuclideanLin
        (grad v x)⟫_ℝ) (rveDomain 2 L₀) MeasureTheory.volume)
    {c_P : ℝ} (hcP : 0 < c_P)
    (hpoinc : ∀ v : V, c_P * ‖v‖ ^ 2 ≤ ∫ x in rveDomain 2 L₀, ‖grad v x‖ ^ 2 ∂MeasureTheory.volume)
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ u w : V, a u w = thermalWeakBilin MeasureTheory.volume (rveDomain 2 L₀)
      (twoPhaseConductivity (d := 2) Ω₀ Ω₁ κ₀ κ₁) (grad u) (grad w))
    {I : Type*} [Fintype I] [DecidableEq I] {φ : I → V} (hli : LinearIndependent ℝ φ)
    (l : V →ₗ[ℝ] ℝ)
    {T : Matrix (Fin 1 × I) (Fin 1 × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin 1 × I) ℝ)
    {Φ : I → Matrix (Fin 1) (Fin 1) ℝ} (hΦ : ∀ i : I, (Φ i).PosDef)
    (u₀ : Fin 1 × I → ℝ) :
    let e : I ≃ (Fin 1 × I) := (Equiv.uniqueProd I (Fin 1)).symm
    let K := Matrix.galerkinStiffness a φ
    let A := K.reindex e e
    let f : Fin 1 × I → ℝ := fun p ↦ galerkinRhs l φ (e.symm p)
    K.IsSymm ∧ K.PosDef ∧ (unoPrecondReal T Φ).PosDef ∧
    (∀ m : ℕ, Fintype.card I ≤ m →
      (unoCGRunIter A T Φ f u₀ m).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ m).res = 0) := by
  intro e K A f
  have hΩ : MeasurableSet (rveDomain 2 L₀) := (isClosed_rveDomain 2 L₀).measurableSet
  have hsym : ∀ u w : V, a u w = a w u := fun u w ↦ by
    rw [ha u w, ha w u]
    exact thermalWeakBilin_comm MeasureTheory.volume hΩ
      (fun x _ ↦ isSymm_twoPhaseConductivity Ω₀ Ω₁ κ₀ κ₁ x) (grad u) (grad w)
  have hcoer : ∀ v : V, (min κ₀ κ₁ * c_P) * ‖v‖ ^ 2 ≤ a v v := fun v ↦ by
    rw [ha v v]
    have h1 := mul_le_mul_of_nonneg_left (hpoinc v) (lt_min hκ₀ hκ₁).le
    have h2 := thermalWeakBilin_twoPhaseConductivity_ge MeasureTheory.volume hΩ hpart κ₀ κ₁
      (hint_grad v) (hint_bilin v)
    linarith
  obtain ⟨hKsymm, hKPD, _⟩ :=
    galerkinStiffness_isSymm_posDef_existsUnique l hli hsym (mul_pos (lt_min hκ₀ hκ₁) hcP) hcoer
  exact ⟨hKsymm, hKPD, (posDef_unoPrecondReal_iff hT Φ).mpr hΦ, fun m hm ↦
    unoCGRunIter_sol_eq_of_card_le (posDef_reindex hKPD e) hT hΦ f u₀ (by simpa using hm)⟩

/-- **End-to-End 3D Elasticity DST-I UNO-CG + Sylvester Safety Synthesis**: when every $3 \times 3$
mode block $\widetilde{\Phi}\langle i \rangle - \varepsilon I_3$ passes the Sylvester minor check
`Elasticity.IsSylvesterPosDef3` for a tolerance $\varepsilon > 0$, the 3D mechanical DST-I UNO
preconditioner is SPD with all eigenvalues strictly exceeding $\varepsilon$, and `unoCGRunIter`
converges in at most $3 m^2$ steps. -/
theorem endToEnd_elastic3D_dst2D_unocg_sylvester (m : ℕ) {k_max : ℕ}
    (modes : Fin k_max ↪ Fin m × Fin m) (θ : Fin (k_max + 1) → Fin 6 → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (hsylv : ∀ i : Fin m × Fin m, Elasticity.IsSylvesterPosDef3
      (unoModeFundSol (localParam3 (θ 0))
        (unoParamKernel id modes localParam3 (fun r ↦ θ r.succ)) i - ε • 1))
    {A : Matrix (Fin 3 × (Fin m × Fin m)) (Fin 3 × (Fin m × Fin m)) ℝ} (hA : A.PosDef)
    (f u₀ : Fin 3 × (Fin m × Fin m) → ℝ) :
    let T := unoTransformDST2D 3 m
    let Φ := unoModeFundSol (localParam3 (θ 0))
      (unoParamKernel id modes localParam3 (fun r ↦ θ r.succ))
    let P := unoPrecondReal T Φ
    P.PosDef ∧ (∀ μ ∈ spectrum ℝ P, ε < μ) ∧
    (∀ k : ℕ, 3 * m ^ 2 ≤ k →
      (unoCGRunIter A T Φ f u₀ k).sol = A⁻¹ *ᵥ f ∧ (unoCGRunIter A T Φ f u₀ k).res = 0) := by
  intro T Φ P
  have hT := unoTransformDST2D_mem_orthogonalGroup 3 m
  have hΦ_symm : ∀ i : Fin m × Fin m, (Φ i).IsSymm := fun i ↦ isSymm_unoModeFundSol
    (isSymm_localParam3 (θ 0)) (isSymm_unoParamKernel id modes isSymm_localParam3 _ i)
  have hspec : ∀ μ ∈ spectrum ℝ P, ε < μ := (forall_gt_spectrum_unoPrecond_iff_isSylvesterPosDef3
    (mem_unitaryGroup_map_ofReal_of_mem_orthogonalGroup hT) hΦ_symm
    (map_ofReal_unoPrecondReal T Φ) ε).mpr hsylv
  have hΦ_pd : ∀ i : Fin m × Fin m, (Φ i).PosDef := fun i ↦ by
    have hsub : (Φ i - ε • 1).PosDef := Elasticity.posDef_iff_isSylvesterPosDef3.mpr (hsylv i)
    simpa only [sub_add_cancel] using hsub.add (Matrix.PosDef.one.smul hε)
  exact ⟨(posDef_unoPrecondReal_iff hT Φ).mpr hΦ_pd, hspec, fun k hk ↦
    unoCGRunIter_sol_eq_of_card_le hA hT hΦ_pd f u₀ (by simpa [sq] using hk)⟩

end EndToEndSynthesis

/-! ### Non-Degenerate Intended-Domain Witness for UNO-CG and Semidefinite Range Convergence -/

section ConcreteWitness

/-- Non-degenerate intended-domain witness verifying:
1. Positive-definite 2D $Q_1$ DST-I UNO-CG convergence on a $2 \times 2$ grid
   ($m = 2$, $4$ DOFs);
2. Semidefinite UNO-CG convergence on a singular rank-1 stiffness matrix
   $A = \mathrm{diag}(2, 0)$ with shared-nullspace PSD UNO preconditioner
   $P = \mathrm{diag}(1/2, 0)$ and nontrivial null space
   $\ker(A) = \ker(P) = \mathrm{span}\{e_2\}$. -/
theorem exists_unocg_and_semidefinite_witness :
    let e : (Fin 2 × Fin 2) ≃ (Fin 1 × (Fin 2 × Fin 2)) :=
      (Equiv.uniqueProd (Fin 2 × Fin 2) (Fin 1)).symm
    let modes0 : Fin 0 ↪ (Fin 2 × Fin 2) := ⟨Fin.elim0, fun a ↦ a.elim0⟩
    let θ0 : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![2]
    let A_spd := (Matrix.q1Stiffness2D 2 (1 / 3)).reindex e e
    let T_dst := unoTransformDST2D 1 2
    let Φ_spd := unoModeFundSol (localParam1 (θ0 0))
      (unoParamKernel id modes0 localParam1 (fun r ↦ θ0 r.succ))
    let A_sing : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      Matrix.diagonal (fun p ↦ if p.2 = 0 then 2 else 0)
    let T_id : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1
    let Φ_sing : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ Matrix.of fun _ _ ↦ if i = 0 then 1 / 2 else 0
    let f_sing : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 6 else 0
    A_spd.PosDef ∧ (unoPrecondReal T_dst Φ_spd).PosDef ∧
    (unoCGRunIter A_spd T_dst Φ_spd 1 0 4).sol = A_spd⁻¹ *ᵥ 1 ∧
    (unoCGRunIter A_spd T_dst Φ_spd 1 0 4).res = 0 ∧
    ¬ A_sing.PosDef ∧ A_sing.PosSemidef ∧
    (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).res = 0 ∧
    A_sing *ᵥ (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).sol = f_sing ∧
    (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).sol (0, 0) = 3 := by
  intro e modes0 θ0 A_spd T_dst Φ_spd A_sing T_id Φ_sing f_sing
  obtain ⟨hA_spd, hP_spd, hconv_spd, _⟩ :=
    endToEnd_thermal2D_q1_unocg 2 (by norm_num : (0 : ℝ) < 1 / 3) modes0 θ0 (by simp [θ0]) 1 0
  obtain ⟨hsol4, hres4⟩ := hconv_spd 4 (by norm_num)
  have hA_sing_psd : A_sing.PosSemidef :=
    Matrix.PosSemidef.diagonal fun p ↦ by fin_cases p <;> norm_num
  have hA_sing_not_pd : ¬ A_sing.PosDef := fun hpd ↦ by
    have hpos := posDef_diag_pos hpd (0, 1); simp [A_sing] at hpos
  have hstep1 : unoCGRunIter A_sing T_id Φ_sing f_sing 0 1 =
      pcgStep A_sing (unoPrecondReal T_id Φ_sing) (pcgInit A_sing f_sing 0) := by
    rw [unoCGRunIter_succ, unoCGRunIter_zero, unoCGStep_eq_pcgStep, ite_eq_right_iff]
    intro h0; have h6 := congr_fun (norm_eq_zero.mp h0) (0, 0); simp [pcgInit_def, f_sing] at h6
  have hsol1 : (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).sol =
      fun p ↦ if p.2 = 0 then 3 else 0 := by
    rw [hstep1, pcgStep_def]; ext ⟨a, i⟩; fin_cases a; fin_cases i <;>
      simp [pcgInit_def, unoPrecondReal_def, unoSparseMatrix_def, A_sing, T_id, Φ_sing, f_sing,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; norm_num
  have hres1 : (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).res = 0 := by
    rw [unoCGRunIter_eq_pcgRunIter, pcgRunIter_res_eq, ← unoCGRunIter_eq_pcgRunIter, hsol1]
    ext ⟨a, i⟩; fin_cases a; fin_cases i <;> simp [A_sing, f_sing, Matrix.mulVec_diagonal]; norm_num
  have hmul1 : A_sing *ᵥ (unoCGRunIter A_sing T_id Φ_sing f_sing 0 1).sol = f_sing := by
    have h := pcgRunIter_res_eq A_sing (unoPrecondReal T_id Φ_sing) f_sing 0 1
    rw [← unoCGRunIter_eq_pcgRunIter, hres1] at h; exact (sub_eq_zero.mp h.symm).symm
  exact ⟨hA_spd, hP_spd, hsol4, hres4, hA_sing_not_pd, hA_sing_psd, hres1, hmul1, by simp [hsol1]⟩

private lemma dotProduct_unoPrecondFromComplex_c1 {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin 1 × I) (Fin 1 × I) ℂ) (d : I → ℝ) (x : Fin 1 × I → ℝ) :
    let y : Fin 1 × I → ℂ := T_U *ᵥ fun q ↦ (x q : ℂ)
    x ⬝ᵥ (unoPrecondFromComplex T_U (fun ξ ↦ Matrix.of fun _ _ ↦ d ξ) *ᵥ x) =
      ∑ ξ : I, d ξ * ((y (0, ξ)).re ^ 2 + (y (0, ξ)).im ^ 2) := by
  intro y
  let Φ : I → Matrix (Fin 1) (Fin 1) ℝ := fun ξ ↦ Matrix.of fun _ _ ↦ d ξ
  let Qℂ : Matrix (Fin 1 × I) (Fin 1 × I) ℂ := (unoSparseMatrix Φ).map Complex.ofReal
  set xℂ : Fin 1 × I → ℂ := fun q ↦ (x q : ℂ)
  rw [unoPrecondFromComplex_mulVec]
  have hre : x ⬝ᵥ (fun p ↦ ((T_Uᴴ *ᵥ (Qℂ *ᵥ y)) p).re) =
      (star xℂ ⬝ᵥ (T_Uᴴ *ᵥ (Qℂ *ᵥ y))).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, xℂ, Complex.star_def,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hadj : star xℂ ⬝ᵥ (T_Uᴴ *ᵥ (Qℂ *ᵥ y)) = star y ⬝ᵥ (Qℂ *ᵥ y) := by
    dsimp only [y]; rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hQmul : ∀ ξ : I, (Qℂ *ᵥ y) (0, ξ) = (d ξ : ℂ) * y (0, ξ) := fun ξ ↦ by
    simp only [Qℂ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Matrix.map_apply, unoSparseMatrix_apply, Φ, Matrix.of_apply]
    rw [Finset.sum_eq_single ξ (fun η _ hη ↦ by simp [Ne.symm hη])
      (fun h ↦ absurd (Finset.mem_univ ξ) h)]
    simp
  rw [hre, hadj]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Pi.star_apply, hQmul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posSemidef_unoPrecondFromComplex_c1 {I : Type*} [Fintype I] [DecidableEq I]
    (T_U : Matrix (Fin 1 × I) (Fin 1 × I) ℂ) (d : I → ℝ) (hd : ∀ ξ : I, 0 ≤ d ξ) :
    (unoPrecondFromComplex T_U (fun ξ ↦ Matrix.of fun _ _ ↦ d ξ)).PosSemidef := by
  let Φ : I → Matrix (Fin 1) (Fin 1) ℝ := fun ξ ↦ Matrix.of fun _ _ ↦ d ξ
  let Qℂ : Matrix (Fin 1 × I) (Fin 1 × I) ℂ := (unoSparseMatrix Φ).map Complex.ofReal
  have hQH : Qℂ.IsHermitian := by
    ext ⟨a, p⟩ ⟨b, q⟩; fin_cases a; fin_cases b
    rcases eq_or_ne p q with rfl | hpq
    · simp [Qℂ, Matrix.conjTranspose_apply, unoSparseMatrix_apply, Φ]
    · simp [Qℂ, hpq, Ne.symm hpq, Matrix.conjTranspose_apply, unoSparseMatrix_apply]
  have hMH : (unoPrecondComplex T_U Φ).IsHermitian := by
    rw [unoPrecondComplex_def]; exact Matrix.isHermitian_conjTranspose_mul_mul T_U hQH
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun p q ↦ ?_), fun x ↦ ?_⟩
  · rw [unoPrecondFromComplex_apply, unoPrecondFromComplex_apply]
    have hqp := congrFun (congrFun hMH p) q
    rw [Matrix.conjTranspose_apply] at hqp
    simpa [Complex.star_def] using congrArg Complex.re hqp
  · rw [star_trivial, dotProduct_unoPrecondFromComplex_c1]
    exact Finset.sum_nonneg fun ξ _ ↦ mul_nonneg (hd ξ) (by positivity)

/-- Non-degenerate periodic 2D DFT witness on `Fin 1 × (Fin 3 × Fin 3)` verifying:
1. `T_dft = unoTransformDFT2D 1 3 3` is unitary with strictly nonzero imaginary part
   `(T_dft (0, (1, 0)) (0, (1, 0))).im ≠ 0`;
2. A learned periodic UNO preconditioner (`localParam1` with active mode `(1, 0)`) satisfies
   `P_per.map Complex.ofReal = unoPrecondComplex T_dft Φ_per`, is positive definite, solves an SPD
   system via `unoCGRunIterComplex` in at most $9$ steps, and matches `fansPrecondMatrix2D` on
   the centered Dirac delta `Pi.single (0, (0, 0)) 1`;
3. On a periodic positive semidefinite stiffness matrix `A_sing` with zero-frequency constant-mode
   null space (`Φ_A (0, 0) = 0`), the shared-nullspace periodic UNO preconditioner `P_sing`
   converges on a nonzero periodic load `f_sing ∈ range(A_sing)` via `unoCGRunIterComplex`. -/
theorem exists_periodic_dft2D_unocg_witness :
    let e3 : (Fin 3 × Fin 3) ≃ (Fin 1 × (Fin 3 × Fin 3)) :=
      (Equiv.uniqueProd (Fin 3 × Fin 3) (Fin 1)).symm
    let T_dft := unoTransformDFT2D 1 3 3
    let modes1 : Fin 1 ↪ (Fin 3 × Fin 3) :=
      ⟨fun _ ↦ (1, 0), fun a b _ ↦ Subsingleton.elim a b⟩
    let θ_per : Fin 2 → Fin 1 → ℝ := ![![2], ![1]]
    let Φ_per := unoModeFundSol (localParam1 (θ_per 0))
      (unoParamKernel (fun p : Fin 3 × Fin 3 ↦ (-p.1, -p.2)) modes1 localParam1
        (fun r ↦ θ_per r.succ))
    let P_per := unoPrecondFromComplex T_dft Φ_per
    let A_spd := (Matrix.q1Stiffness2D 3 (1 / 4)).reindex e3 e3
    let Φ_A : Fin 3 × Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ξ ↦ Matrix.of fun _ _ ↦ if ξ = (0, 0) then 0 else 2
    let Φ_P : Fin 3 × Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ξ ↦ Matrix.of fun _ _ ↦ if ξ = (0, 0) then 0 else 1 / 2
    let A_sing := unoPrecondFromComplex T_dft Φ_A
    let P_sing := unoPrecondFromComplex T_dft Φ_P
    let f_sing := A_sing *ᵥ Pi.single (0, (0, 0)) 1
    T_dft ∈ Matrix.unitaryGroup (Fin 1 × (Fin 3 × Fin 3)) ℂ ∧
    (T_dft (0, (1, 0)) (0, (1, 0))).im ≠ 0 ∧
    P_per.map Complex.ofReal = unoPrecondComplex T_dft Φ_per ∧
    P_per.PosDef ∧
    (unoCGRunIterComplex A_spd T_dft Φ_per 1 0 9).sol = A_spd⁻¹ *ᵥ 1 ∧
    (unoCGRunIterComplex A_spd T_dft Φ_per 1 0 9).res = 0 ∧
    (∀ p, ((P_per *ᵥ Pi.single (0, (0, 0)) 1) p : ℂ) =
      fansPrecondMatrix2D 3 3 1 (fun a b ξ ↦ (Φ_per ξ a b : ℂ)) p (0, (0, 0))) ∧
    ¬ A_sing.PosDef ∧ A_sing.PosSemidef ∧ P_sing.PosSemidef ∧ f_sing ≠ 0 ∧
    (unoCGRunIterComplex A_sing T_dft Φ_P f_sing 0 9).res = 0 ∧
    A_sing *ᵥ (unoCGRunIterComplex A_sing T_dft Φ_P f_sing 0 9).sol = f_sing := by
  intro e3 T_dft modes1 θ_per Φ_per P_per A_spd Φ_A Φ_P A_sing P_sing f_sing
  have hT_unit : T_dft ∈ Matrix.unitaryGroup (Fin 1 × (Fin 3 × Fin 3)) ℂ :=
    unoTransformDFT2D_mem_unitaryGroup 1 3 3
  have hsq : ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = Complex.ofReal (3 : ℝ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
  have hT_im : (T_dft (0, (1, 0)) (0, (1, 0))).im ≠ 0 := by
    have hentry : T_dft (0, (1, 0)) (0, (1, 0)) =
        Complex.ofReal (3 : ℝ)⁻¹ * Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [T_dft]
      rw [unoTransformDFT2D_def, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.ofReal_one, one_mul,
        Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
      simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat,
        mul_one, mul_zero, zero_div, neg_zero, Complex.exp_zero]
      rw [show -(2 * ↑Real.pi * Complex.I / 3) =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      linear_combination Complex.exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) * hsq
    have hsin : Real.sin (-(2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
      rw [Real.sin_neg, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hentry, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, hsin]
    intro h0
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hDisj : ∀ r s : Fin 1, modes1 s ≠ (-(modes1 r).1, -(modes1 r).2) := by
    intro r s; fin_cases r; fin_cases s; decide
  have hSymm_per : ∀ ξ : Fin 3 × Fin 3, Φ_per (-ξ.1, -ξ.2) = Φ_per ξ := fun ξ ↦ by
    simp [Φ_per, unoModeFundSol_def,
      unoParamKernel_neg2D_symm modes1 hDisj localParam1 (fun r ↦ θ_per r.succ) ξ]
  have hP_map : P_per.map Complex.ofReal = unoPrecondComplex T_dft Φ_per :=
    map_ofReal_unoPrecondFromComplex_dft2D hSymm_per
  have hΦ_per_pd : ∀ ξ : Fin 3 × Fin 3, (Φ_per ξ).PosDef :=
    posDef_unoModeFundSol_unoParamKernel _ modes1
      ((posDef_localParam1_iff (θ_per 0)).mpr (by simp [θ_per])) posSemidef_localParam1 _
  have hA_spd : A_spd.PosDef :=
    posDef_reindex (Matrix.posDef_q1Stiffness2D 3 (by norm_num : (0 : ℝ) < 1 / 4)) e3
  obtain ⟨hP_per_pd, hconv_per, _⟩ :=
    unoCGRunIterComplex_converges_dft2D hA_spd hSymm_per hΦ_per_pd 1 0
  obtain ⟨hsol9, hres9⟩ := hconv_per 9 (by norm_num)
  have hdirac := unoPrecondFromComplex_dft2D_mulVec_single hSymm_per 0 (0, 0)
  have hSymm_A : ∀ ξ : Fin 3 × Fin 3, Φ_A (-ξ.1, -ξ.2) = Φ_A ξ := by
    intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have hA_not_pd : ¬ A_sing.PosDef := fun hpd ↦ by
    have h0 := (posDef_unoPrecondFromComplex_dft2D_iff hSymm_A).mp hpd (0, 0)
    have hdiag := posDef_diag_pos h0 0; simp [Φ_A] at hdiag
  have hA_psd : A_sing.PosSemidef := posSemidef_unoPrecondFromComplex_c1 T_dft
    (fun ξ ↦ if ξ = (0, 0) then 0 else 2) fun ξ ↦ by split_ifs <;> norm_num
  have hP_psd : P_sing.PosSemidef := posSemidef_unoPrecondFromComplex_c1 T_dft
    (fun ξ ↦ if ξ = (0, 0) then 0 else 1 / 2) fun ξ ↦ by split_ifs <;> norm_num
  have hP_eq_smul : P_sing = (4 : ℝ)⁻¹ • A_sing := by
    have hQ : (unoSparseMatrix Φ_P).map Complex.ofReal =
        Complex.ofReal (4 : ℝ)⁻¹ • (unoSparseMatrix Φ_A).map Complex.ofReal := by
      ext ⟨a, p⟩ ⟨b, q⟩; fin_cases a; fin_cases b
      by_cases hpq : p = q <;> simp [hpq, unoSparseMatrix_apply, Φ_A, Φ_P]
      split_ifs <;> norm_num
    ext p q
    simp only [P_sing, A_sing, Matrix.smul_apply, smul_eq_mul, unoPrecondFromComplex_apply,
      unoPrecondComplex_def, hQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hP_range : ∀ v ∈ LinearMap.range A_sing.mulVecLin, v ≠ 0 → 0 < v ⬝ᵥ (P_sing *ᵥ v) := by
    intro v hv hne
    rw [hP_eq_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (by norm_num) (dotProduct_mulVec_pos_of_posSemidef_mem_range hA_psd hv hne)
  have hker : LinearMap.ker A_sing.mulVecLin ≤ LinearMap.ker P_sing.mulVecLin := by
    intro v hv; change P_sing *ᵥ v = 0; change A_sing *ᵥ v = 0 at hv
    rw [hP_eq_smul, Matrix.smul_mulVec, hv, smul_zero]
  have hf_ne : f_sing ≠ 0 := by
    intro hf0
    let e0 : Fin 1 × (Fin 3 × Fin 3) := (0, (0, 0))
    let δ0 : Fin 1 × (Fin 3 × Fin 3) → ℝ := Pi.single e0 1
    have hdot0 : δ0 ⬝ᵥ f_sing = 0 := by rw [hf0, dotProduct_zero]
    have hdot_eq := dotProduct_unoPrecondFromComplex_c1 T_dft
      (fun ξ ↦ if ξ = (0, 0) then 0 else 2) δ0
    dsimp only at hdot_eq
    change δ0 ⬝ᵥ f_sing = _ at hdot_eq
    rw [hdot0] at hdot_eq
    set y : Fin 1 × (Fin 3 × Fin 3) → ℂ := T_dft *ᵥ fun q ↦ (δ0 q : ℂ)
    have hy10 : y (0, (1, 0)) = Complex.ofReal (3 : ℝ)⁻¹ := by
      have hsingle : (fun q : Fin 1 × (Fin 3 × Fin 3) ↦ (δ0 q : ℂ)) = Pi.single e0 1 := by
        ext q; by_cases hq : q = e0 <;> simp [δ0, hq]
      dsimp only [y]
      rw [hsingle, Matrix.mulVec_single_one]
      change T_dft (0, (1, 0)) (0, (0, 0)) = _
      dsimp only [T_dft]
      rw [unoTransformDFT2D_def, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.ofReal_one, one_mul,
        Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Matrix.unitaryDFT1D_apply]
      simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, mul_zero, zero_div, neg_zero,
        Complex.exp_zero, mul_one, hsq]
    have hge := Finset.single_le_sum
      (f := fun ξ : Fin 3 × Fin 3 ↦
        (if ξ = (0, 0) then (0 : ℝ) else 2) * ((y (0, ξ)).re ^ 2 + (y (0, ξ)).im ^ 2))
      (fun ξ _ ↦ mul_nonneg (by split_ifs <;> norm_num) (by positivity))
      (Finset.mem_univ ((1, 0) : Fin 3 × Fin 3))
    rw [← hdot_eq, hy10] at hge
    simp only [Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, Complex.ofReal_re,
      Complex.ofReal_im] at hge
    norm_num at hge
  have hrank_le : Module.finrank ℝ (LinearMap.range A_sing.mulVecLin) ≤ 9 :=
    (Submodule.finrank_le _).trans (by simp [Fintype.card_prod])
  obtain ⟨_, _, hconv_sing⟩ := unoCGRunIterComplex_semidefinite_range_converges hA_psd T_dft Φ_P
    hP_psd hP_range hker ⟨Pi.single (0, (0, 0)) 1, rfl⟩ (Submodule.zero_mem _)
  obtain ⟨hres_sing, hmul_sing⟩ := hconv_sing 9 hrank_le
  exact ⟨hT_unit, hT_im, hP_map, hP_per_pd, hsol9, hres9, hdirac, hA_not_pd, hA_psd, hP_psd,
    hf_ne, hres_sing, hmul_sing⟩

end ConcreteWitness

end Papers.arxiv_2508_02681
