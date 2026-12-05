module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemima M. Tabeart, Selime Gürol, John W.
   Pearson, Anthony T. Weaver, "Block Alpha-Circulant Preconditioners for All-at-Once
   Diffusion-Based Covariance Operators", arXiv:2506.03947, https://arxiv.org/abs/2506.03947.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03947.ChebyshevConvergence
public import Papers.arxiv_2506_03947.Defs
public import Papers.arxiv_2506_03947.Diagonalization
public import Papers.arxiv_2506_03947.DiffusionModelAndAlgorithm
public import Papers.arxiv_2506_03947.KroneckerDFT

import Papers.arxiv_2506_03947.SaddlePoint
import Papers.arxiv_2506_03947.SpectralAnalysis

/-!
# Full Spatial-Temporal Spectral Decomposition and Joint Intended-Domain Witness

Formalizes the full simultaneous spatial-plus-temporal Kronecker diagonalization of the block
$\alpha$-circulant preconditioner $\mathcal{P}_\alpha$ (Section 2.2 of `arXiv:2506.03947`,
`Resubmission.tex`, lines 299–303), and establishes a joint intended-domain non-vacuity witness
(`joint_diffusion_intended_domain_witness`) demonstrating that the hypotheses of every main
theorem in Sections 2–5 and Appendix A hold simultaneously on the concrete non-scalar
$4 \times 4$ 2D five-point Dirichlet diffusion operator `diffusionMatrix2D 2 (daleyNu (1/5) 10)
(1/3)` with operational benchmark parameters $\ell = 10$, $D = 0.2$, $\alpha = 0.01$,
$\eta = 0.2$, and $\varepsilon = 10^{-6}$.

## Main declarations

- `Papers.arxiv_2506_03947.blockAlphaPrecond_full_spectral_decomp`: full simultaneous
  spatial-plus-temporal Kronecker diagonalization
  $(\mathcal{P}_\alpha)_{\mathbb{C}} = (\Gamma_\alpha^{-1} U^* \otimes I_n)(I_\ell \otimes
  X_{\mathbb{C}})(I_\ell \otimes \Phi_{\mathbb{C}} - \Lambda \otimes I_n)(I_\ell \otimes
  X_{\mathbb{C}}^\top)(U \Gamma_\alpha \otimes I_n)$ for any SPD matrix $A = X \Phi X^\top$.
- `Papers.arxiv_2506_03947.blockAlphaPrecond_inner_eq_diagonal`: explicit identification of
  $I_\ell \otimes \Phi_{\mathbb{C}} - \Lambda \otimes I_n$ with the diagonal matrix of complex
  eigenvalues $\mu_k - \lambda_j$.
- `Papers.arxiv_2506_03947.joint_diffusion_intended_domain_witness`: joint intended-domain
  witness verifying Lemma 1, Theorem 1, Remark 1 (repaired), Theorem 2, non-diagonalizability of
  $\mathcal{A}$, Corollary 1, Section 2.2/5.1 eigenvector conditioning, Lemma 2, Theorem 3,
  Proposition 1, Lemma 3, Theorem 4, Proposition 2, Theorem 5 (both upper- and lower-half-plane
  blocks), and Algorithm 1 simultaneously on the concrete 2D Dirichlet diffusion operator.

## Source correspondence

- Section 2.2 (`Resubmission.tex`, lines 299–303) and Sections 2–5 / Appendix A of
  `arXiv:2506.03947`.
- All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2506_03947

open Matrix Polynomial Filter
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology

public section

/-! ### Section 2.2: Full spatial-plus-temporal simultaneous Kronecker diagonalization -/

section FullSpectralDecomposition

private lemma map_ofReal_mul {m p q : Type*} [Fintype p] (M : Matrix m p ℝ) (N : Matrix p q ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_ofReal_transpose {m n : Type*} (M : Matrix m n ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by
  ext i j
  rfl

/-- Explicit diagonal form of the inner simultaneous spatial-temporal spectral factor
$I_\ell \otimes \Phi_{\mathbb{C}} - \Lambda \otimes I_n$. -/
theorem blockAlphaPrecond_inner_eq_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (ℓ : ℕ) (α : ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    let Φ : Matrix n n ℂ :=
      Matrix.diagonal fun k ↦ ((hA.isHermitian.eigenvalues k : ℝ) : ℂ)
    (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Φ - scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ) =
      Matrix.diagonal fun jk : Fin ℓ × n ↦
        ((hA.isHermitian.eigenvalues jk.2 : ℝ) : ℂ) - scaledRoot ℓ α jk.1 := by
  dsimp only
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
    scaledRootDiag_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hpq : p = q
  · subst hij; subst hpq; simp
  · simp [hij, hpq]
  · simp [hij, hpq]
  · simp [hij, hpq]

/-- Full simultaneous spatial-plus-temporal Kronecker diagonalization of $\mathcal{P}_\alpha$
for any real SPD matrix $A = X \Phi X^\top$ ($X$ orthogonal), $\ell > 0$, and $\alpha > 0$:
$$(\mathcal{P}_\alpha)_{\mathbb{C}} = (\Gamma_\alpha^{-1} U^* \otimes I_n)(I_\ell \otimes
X_{\mathbb{C}})(I_\ell \otimes \Phi_{\mathbb{C}} - \Lambda \otimes I_n)(I_\ell \otimes
X_{\mathbb{C}}^\top)(U \Gamma_\alpha \otimes I_n).$$ -/
theorem blockAlphaPrecond_full_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef) :
    let X : Matrix n n ℂ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ).map Complex.ofReal
    let Φ : Matrix n n ℂ :=
      Matrix.diagonal fun k ↦ ((hA.isHermitian.eigenvalues k : ℝ) : ℂ)
    (blockAlphaPrecond ℓ α A).map Complex.ofReal =
      (((gammaScaling ℓ α)⁻¹ * (fourierMatrix ℓ)ᴴ) ⊗ₖ (1 : Matrix n n ℂ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ X) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Φ - scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Xᵀ) *
        ((fourierMatrix ℓ * gammaScaling ℓ α) ⊗ₖ (1 : Matrix n n ℂ)) := by
  dsimp only
  set U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  set X : Matrix n n ℂ := U.map Complex.ofReal
  set Φ : Matrix n n ℂ := Matrix.diagonal fun k ↦ ((hA.isHermitian.eigenvalues k : ℝ) : ℂ)
  have hUh : Uᴴ = Uᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hUUt : U * Uᵀ = 1 := by
    rw [← hUh]
    exact Unitary.mul_star_self_of_mem hA.isHermitian.eigenvectorUnitary.2
  have hXXt : X * Xᵀ = 1 := by
    rw [← map_ofReal_transpose, ← map_ofReal_mul, hUUt, map_ofReal_one]
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
    rw [← hUh]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hAmap : A.map Complex.ofReal = X * Φ * Xᵀ := by
    conv_lhs => rw [hspec]
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose]
    congr 2
    ext i j
    simp only [Φ, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hmid1 :
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ X) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Φ) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Xᵀ) := by
    rw [hAmap, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one]
  have hmid2 :
      scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ) =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ X) *
          (scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Xᵀ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, hXXt]
  have hmid :
      (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ A.map Complex.ofReal -
          scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ) =
        ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ X) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Φ - scaledRootDiag ℓ α ⊗ₖ (1 : Matrix n n ℂ)) *
          ((1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) ⊗ₖ Xᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hmid1, ← hmid2]
  rw [blockAlphaPrecond_kronecker_decomp hℓ hα A, hmid]
  simp only [Matrix.mul_assoc]

end FullSpectralDecomposition

/-! ### Joint intended-domain witness on the concrete 2D Dirichlet diffusion benchmark -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity witness** on the concrete non-scalar $4 \times 4$
2D five-point Dirichlet diffusion operator `A = diffusionMatrix2D 2 (daleyNu (1/5) 10) (1/3)`
with operational benchmark parameters $\ell = 10$, $D = 0.2$, $\alpha = 0.01$, $\eta = 0.2$,
$\varepsilon = 10^{-6}$, upper-half-plane root $j_{\mathrm{up}} = 1$, and conjugate
lower-half-plane root $j_{\mathrm{lo}} = 9$. Verifies jointly that all hypotheses and conclusions
of Lemma 1, Theorem 1, Remark 1 (repaired), Theorem 2, non-diagonalizability of $\mathcal{A}$,
Corollary 1, Section 2.2/5.1 eigenvector conditioning, Lemma 2, Theorem 3, Proposition 1,
Lemma 3, Theorem 4, Proposition 2, Theorem 5 (both half-planes), and Algorithm 1 hold
simultaneously on this single concrete operator. -/
theorem joint_diffusion_intended_domain_witness :
    let ν : ℝ := daleyNu (1 / 5) 10
    let h : ℝ := 1 / 3
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := diffusionMatrix2D 2 ν h
    let α : ℝ := 1 / 100
    let η : ℝ := 1 / 5
    let ε : ℝ := 1 / 1000000
    let j_up : Fin 10 := ⟨1, by decide⟩
    let j_lo : Fin 10 := ⟨9, by decide⟩
    ∃ hA : A.PosDef,
      let μmin : ℝ := hA.isHermitian.isSymm.minEigenvalue
      let μmax : ℝ := hA.isHermitian.isSymm.maxEigenvalue
      -- (1) Positive definiteness, strict non-scalarity, and exact Appendix A extreme eigenvalues
      (1 < μmin ∧ μmin < μmax ∧
        μmin = 1 + (8 * ν / h ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 ∧
        μmax = 1 + (8 * ν / h ^ 2) * Real.sin ((2 : ℝ) * Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2) ∧
      -- (2) Parameter regime and spectral separation
      (0 < α ∧ α ≤ η ∧ η < 1 ∧ α < μmin ^ 10 ∧
        ∀ k : Fin 2 × Fin 2, α ≠ (hA.isHermitian.eigenvalues k) ^ 10) ∧
      -- (3) Lemma 1: invertibility of Z_α and P_α, and Woodbury inverse formula
      (IsUnit (woodburyZ 10 α A) ∧ IsUnit (blockAlphaPrecond 10 α A) ∧
        (blockAlphaPrecond 10 α A)⁻¹ =
          (allAtOnceMatrix 10 A)⁻¹ +
            (allAtOnceMatrix 10 A)⁻¹ * blockEmb 10 (Fin 2 × Fin 2) ⟨0, by decide⟩ *
              (woodburyZ 10 α A)⁻¹ *
              (blockEmb 10 (Fin 2 × Fin 2) ⟨9, by decide⟩)ᵀ *
              (allAtOnceMatrix 10 A)⁻¹) ∧
      -- (4) Theorem 1 exact spectrum and Remark 1 (repaired) clustering bound
      ((∀ lam : ℝ,
          lam ∈ spectrum ℝ ((blockAlphaPrecond 10 α A)⁻¹ * allAtOnceMatrix 10 A) ↔
            lam = 1 ∨ ∃ k : Fin 2 × Fin 2,
              lam = (hA.isHermitian.eigenvalues k) ^ 10 /
                ((hA.isHermitian.eigenvalues k) ^ 10 - α)) ∧
        ∀ lam ∈ spectrum ℝ ((blockAlphaPrecond 10 α A)⁻¹ * allAtOnceMatrix 10 A),
          |lam - 1| ≤ α / (1 - η)) ∧
      -- (5) Theorem 2 diagonalizability of P_α⁻¹ A and non-diagonalizability of A
      (PaperLib.Matrix.IsDiagonalizable ((blockAlphaPrecond 10 α A)⁻¹ * allAtOnceMatrix 10 A) ∧
        ¬PaperLib.Matrix.IsDiagonalizable (allAtOnceMatrix 10 A)) ∧
      -- (6) Corollary 1 extreme eigenvalues of P_α⁻¹ A
      (IsLeast (spectrum ℝ ((blockAlphaPrecond 10 α A)⁻¹ * allAtOnceMatrix 10 A)) 1 ∧
        IsGreatest (spectrum ℝ ((blockAlphaPrecond 10 α A)⁻¹ * allAtOnceMatrix 10 A))
          (μmin ^ 10 / (μmin ^ 10 - α))) ∧
      -- (7) Section 2.2 & Section 5.1 eigenvector matrix conditioning
      (((fourierMatrix 10)ᴴ * gammaScaling 10 α).l2CondNumber = α ^ (-((9 : ℝ) / 10))) ∧
      -- (8) Section 3: Lemma 2, Theorem 3, Proposition 1, Lemma 3, Theorem 4, Proposition 2
      (0 < (scaledRoot 10 α j_up).im ∧ (scaledRoot 10 α j_lo).im < 0 ∧
        (∀ k : Fin 2 × Fin 2,
          (((hA.isHermitian.eigenvalues k : ℝ) : ℂ) - scaledRoot 10 α j_up).im =
            -(scaledRoot 10 α j_up).im) ∧
        (axelssonIterBound (μmin + α ^ ((10 : ℝ)⁻¹)) (μmax + α ^ ((10 : ℝ)⁻¹)) ε <
          axelssonIterBound (μmin - α ^ ((10 : ℝ)⁻¹)) (μmax - α ^ ((10 : ℝ)⁻¹)) ε) ∧
        (∀ (p : ℕ),
          axelssonIterBound (μmin - α ^ ((10 : ℝ)⁻¹)) (μmax - α ^ ((10 : ℝ)⁻¹)) ε ≤ p →
          ∀ e₀ : EuclideanSpace ℝ (Fin 2 × Fin 2),
            ‖(Polynomial.aeval (A - (α ^ ((10 : ℝ)⁻¹)) • (1 : Matrix _ _ ℝ))
              (Polynomial.chebyshevResidualPoly p
                (μmin - α ^ ((10 : ℝ)⁻¹)) (μmax - α ^ ((10 : ℝ)⁻¹)))).toEuclideanLin e₀‖ ≤
              ε * ‖e₀‖) ∧
        Tendsto
          (fun p : ℕ ↦ ‖Polynomial.aeval (shiftedBlock 10 α A j_up)
            (complexChebResidualPoly p μmin μmax (scaledRoot 10 α j_up))‖)
          atTop (𝓝 0) ∧
        matrixAsympConvFactor A μmin μmax (scaledRoot 10 α j_up) <
          chebConvFactor μmin μmax (scaledRoot 10 α j_up).re ∧
        ‖((μmax : ℂ) - scaledRoot 10 α j_up) - ((μmin : ℂ) - scaledRoot 10 α j_up)‖ /
          (‖(μmax : ℂ) - scaledRoot 10 α j_up‖ + ‖(μmin : ℂ) - scaledRoot 10 α j_up‖) <
          ‖(Chebyshev.T ℂ 1).eval (complexChebRatio μmin μmax (scaledRoot 10 α j_up))‖⁻¹) ∧
      -- (9) Section 4: Theorem 5 on both j_up (upper half-plane) and j_lo (sign-normalized)
      ((let Φ_up := (scaledRoot 10 α j_up).im • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        let Ψ_up := A - (scaledRoot 10 α j_up).re • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        Φ_up.PosDef ∧ Ψ_up.PosDef ∧
          ∀ ζ ∈ spectrum ℝ ((saddlePrecond Φ_up Ψ_up)⁻¹ * saddleSystem Φ_up Ψ_up),
            ζ ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1) ∧
       (let Φ_lo := |(scaledRoot 10 α j_lo).im| • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        let Ψ_lo := A - (scaledRoot 10 α j_lo).re • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        Φ_lo.PosDef ∧ Ψ_lo.PosDef ∧
          ∀ ζ ∈ spectrum ℝ ((saddlePrecond Φ_lo Ψ_lo)⁻¹ * saddleSystem Φ_lo Ψ_lo),
            ζ ∈ Set.Icc (-1 : ℝ) (-(1 / Real.sqrt 2)) ∪ Set.Icc (1 / Real.sqrt 2) 1)) ∧
      -- (10) Section 5.1: Algorithm 1 normalization, budget bound, and conjugate symmetry
      (∑ j : Fin 10, alg1NormWeight 10 (by decide) μmin μmax α j = 1 ∧
        (∑ j : Fin 10, (alg1Allocation 10 (by decide) 2 μmin μmax α η j : ℝ)) ≤
          (10 : ℝ) * (2 : ℝ) * η ∧
        alg1Allocation 10 (by decide) 2 μmin μmax α η j_lo =
          alg1Allocation 10 (by decide) 2 μmin μmax α η j_up) := by
  dsimp only
  set ν : ℝ := daleyNu (1 / 5) 10
  set h : ℝ := 1 / 3
  set A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := diffusionMatrix2D 2 ν h
  set α : ℝ := 1 / 100
  set η : ℝ := 1 / 5
  set ε : ℝ := 1 / 1000000
  set j_up : Fin 10 := ⟨1, by decide⟩
  set j_lo : Fin 10 := ⟨9, by decide⟩
  have hν : 0 < ν := daleyNu_pos (by norm_num) (by decide)
  have hh : h ≠ 0 := by norm_num [h]
  have hα0 : 0 < α := by norm_num [α]
  have hαη : α ≤ η := by norm_num [α, η]
  have hη1 : η < 1 := by norm_num [η]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hℓ0 : 0 < 10 := by decide
  have hℓ2 : 2 ≤ 10 := by decide
  have hℓ_even : Even 10 := ⟨5, rfl⟩
  let hA : A.PosDef := diffusionMatrix2D_posDef 2 hν hh
  refine ⟨hA, ?_⟩
  set μmin : ℝ := hA.isHermitian.isSymm.minEigenvalue
  set μmax : ℝ := hA.isHermitian.isSymm.maxEigenvalue
  have h1 : 1 < μmin := one_lt_diffusionMatrix2D_minEigenvalue (by decide) hν hh
  have hμmin_pos : 0 < μmin := lt_trans zero_lt_one h1
  have hμ : μmin < μmax := diffusionMatrix2D_minEigenvalue_lt_maxEigenvalue (by decide) hν hh
  have hμmin_eq : μmin = 1 + (8 * ν / h ^ 2) * Real.sin (Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 :=
    diffusionMatrix2D_minEigenvalue (by decide) hν hh
  have hμmax_eq :
      μmax = 1 + (8 * ν / h ^ 2) * Real.sin ((2 : ℝ) * Real.pi / (2 * ((2 : ℝ) + 1))) ^ 2 :=
    diffusionMatrix2D_maxEigenvalue (by decide) hν hh
  have hα_lt : α < μmin ^ 10 := lt_of_le_of_lt hα1 (one_lt_pow₀ h1 (by decide))
  have hα_ne : ∀ k : Fin 2 × Fin 2, α ≠ (hA.isHermitian.eigenvalues k) ^ 10 := fun k ↦ by
    have hk : μmin ≤ hA.isHermitian.eigenvalues k := minEigenvalue_le_eigenvalues hA k
    exact (lt_of_lt_of_le hα_lt (pow_le_pow_left₀ hμmin_pos.le hk 10)).ne
  have hj_up_im : 0 < (scaledRoot 10 α j_up).im :=
    scaledRoot_im_pos_of_lt_half hℓ_even hα0 (by decide) (by decide)
  have hj_lo_im : (scaledRoot 10 α j_lo).im < 0 :=
    scaledRoot_im_neg_of_half_lt hℓ_even hα0 (by decide)
  have hr0_lt : α ^ ((10 : ℝ)⁻¹) < μmin := by
    have hpow := Real.rpow_lt_rpow hα0.le hα_lt (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le,
      show ((10 : ℕ) : ℝ) * (10 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one] at hpow
  have hr_up_lt : (scaledRoot 10 α j_up).re < μmin :=
    lt_of_le_of_lt (norm_scaledRoot hα0 j_up).2 hr0_lt
  have hcond_eq :
      ((fourierMatrix 10)ᴴ * gammaScaling 10 α).l2CondNumber = α ^ (-((9 : ℝ) / 10)) := by
    simpa [show ((10 - 1 : ℕ) : ℝ) / (10 : ℝ) = (9 : ℝ) / 10 by norm_num] using
      l2CondNumber_fourier_mul_gammaScaling hℓ0 hα0 hα1
  have hthm4 := thm_convergence_strict hA hμ hα0 hα_lt hj_up_im.ne'
  have hreal0 := shiftedBlock_real_posDef hA hr0_lt
  refine ⟨⟨h1, hμ, hμmin_eq, hμmax_eq⟩,
    ⟨hα0, hαη, hη1, hα_lt, hα_ne⟩,
    ⟨woodburyZ_isUnit hα0 hA hα_ne,
      blockAlphaPrecond_isUnit hℓ0 hα0 hA hα_ne,
      blockAlphaPrecond_inv_eq hℓ0 hα0 hA hα_ne⟩,
    ⟨fun lam ↦ by
        simpa [hℓ2] using spectrum_precond_mul_allAtOnce hℓ0 hα0 hA hα_ne lam,
      fun lam hlam ↦ abs_sub_one_le_of_mem_spectrum_precond hℓ0 hη1 hα0 hαη hA h1.le hlam⟩,
    ⟨isDiagonalizable_precond_mul_allAtOnce hℓ0 hα0 hA hα_ne,
      not_isDiagonalizable_allAtOnceMatrix hℓ2 A⟩,
    ⟨isLeast_spectrum_precond_mul_allAtOnce hℓ2 hα0 hA hα_lt,
      isGreatest_spectrum_precond_mul_allAtOnce hℓ2 hα0 hA hα_lt⟩,
    hcond_eq,
    ⟨hj_up_im, hj_lo_im,
      fun k ↦ (shiftedBlock_eigenvalue_im_eq hA 10 α j_up k).1,
      axelssonIterBound_real_zero_gt_half hℓ0 hμmin_pos hμ hα0 hα_lt hε0 hε1,
      fun p hp e₀ ↦ by
        obtain ⟨hM, -, -, -, heig⟩ := hreal0
        exact axelsson_chebyshev_iteration_bound hM (sub_pos.mpr hr0_lt) (sub_lt_sub_right hμ _)
          heig hε0 hε1.le hp e₀,
      (prop_errorbound hA hμ hα0 hα_lt j_up).2.2,
      hthm4.2 ▸ hthm4.1,
      (prop_opferSchober_lt_chebyshev1 hμ hr_up_lt hj_up_im.ne').1⟩,
    ⟨saddlePrecond_shiftedBlock_upperHalf_spectrum hA hℓ0 hα0 hα_lt j_up hj_up_im,
      saddlePrecond_shiftedBlock_normalized_spectrum hA hℓ0 hα0 hα_lt j_lo hj_lo_im.ne⟩,
    ⟨sum_alg1NormWeight_eq_one hℓ0 hμmin_pos hμ hα0 hα_lt,
      sum_alg1Allocation_le_budget hℓ0 2 hμmin_pos hμ hα0 hα_lt (by norm_num [η]),
      alg1Allocation_conj hℓ0 2 μmin μmax α η (j := j_up) (by decide)⟩⟩

end IntendedDomainWitness

end

end Papers.arxiv_2506_03947
