module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2504_07497.QDEAlgorithm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalization of QDE to Contractions and Halmos Unitary Block-Encoding

This module formalizes Section 7 (`sec:NON-UNITARY`, `main.tex` lines 302–355, including the
Halmos unitary block-encoding on line 337, Eq. `(U(A)action)` on lines 341–344, Figure 3
`Fig:QDE3` on lines 305–330, and the ancilla post-selection probability analysis on lines
345–354) of *Quantum Determinant Estimation* (`arXiv:2504.07497`):

1. **Halmos unitary dilation (`main.tex:337-339`)**: every contraction $A$ ($\|A\| \le 1$ in the
   $\ell^2$ operator norm) satisfies $I - A^\dagger A \ge 0$ and $I - A A^\dagger \ge 0$, and its
   block-encoding
   $$U(A) = \begin{pmatrix} A & (I - A A^\dagger)^{1/2} \\
     (I - A^\dagger A)^{1/2} & -A^\dagger \end{pmatrix}$$
   is unitary (`halmosMatrix_mem_unitaryGroup`) with $\langle 0 | U(A) | 0 \rangle = A$.
2. **Action on $|\mathrm{ASYM}\rangle$ (`main.tex:341-345`)**:
   - Using a single ancilla qubit for $A^{\otimes N}$ (which is also a contraction),
     $$U(A^{\otimes N}) (|\mathrm{ASYM}\rangle \otimes |0\rangle)
       = \det(A)\, |\mathrm{ASYM}\rangle \otimes |0\rangle
       + \sqrt{1 - |\det(A)|^2}\, |\mathrm{ASYM}\rangle \otimes |1\rangle$$
     (`halmosUnitary_tensorPower_asymState`), giving ancilla-zero probability $P_0 = |\det(A)|^2$
     and normalized post-measurement state $(\det(A)/|\det(A)|)\, |\mathrm{ASYM}\rangle \otimes
     |0\rangle$
     for $\det(A) \ne 0$.
   - Using $N$ ancilla qubits for $U(A)^{\otimes N}$, the $|0\rangle^{\otimes N}$ branch is
     $\det(A)\, |\mathrm{ASYM}\rangle$ (probability $|\det(A)|^2$) and the $|1\rangle^{\otimes N}$
     branch is $\det((I - A^\dagger A)^{1/2})\, |\mathrm{ASYM}\rangle$.
   - For $N = 1$ the two coincide; for $N \ge 2$, the literal RHS of Eq. `(U(A)action)`
     (`main.tex:343`) has squared norm $|\det(A)|^2 + |\det(I - A^\dagger A)| \ne 1$ in general
     (`counterexample_eq_UA_action_norm` at $A = \frac{1}{2} I_2$, giving $5/8 \ne 1$).
3. **Multi-qubit circuit (`Fig:QDE3`, `main.tex:305-330,346-353`)**:
   - The product of uncontrolled probabilities satisfies
     $\prod_{m=0}^{t-1} |\det(A^{2^m})|^2 = |\det(A)|^{2(2^t - 1)} \to 0$ exponentially in $t$
     whenever $|\det(A)| < 1$ (`prod_uncontrolled_prob_zero`,
     `tendsto_prod_uncontrolled_prob_zero`).
   - In the literal controlled circuit of Figure 3, the exact ancilla-zero probability across
     Register 3 is $2^{-t} \sum_{j=0}^{2^t - 1} |\det(A)|^{2j} = \prod_{m=0}^{t-1} \frac{1 +
     |\det(A)|^{2^{m+1}}}{2}$
     and the post-selected Register-1 amplitudes decay as $\det(A)^j$ (`fig3_prob_all_zero`,
     `counterexample_fig3_prob_and_phase`).
   - In the balanced controlled variant applying $|0\rangle$-controlled $U(|A^{2^m}|^{\otimes N})$
     alongside $|1\rangle$-controlled $U((A^{2^m})^{\otimes N})$, the ancilla-zero probability is
     literally $|\det(A)|^{2(2^t - 1)}$ and the normalized post-selected state reproduces exact
     $t$-bit QPE on the phase $\det(A)/|\det(A)|$.

## Main definitions

* `Papers.arxiv_2504_07497.IsContraction`: $\ell^2$ operator-norm contraction ($\|A\| \le 1$).
* `Papers.arxiv_2504_07497.halmosMatrix`, `halmosUnitary`: Halmos unitary block-encoding $U(A)$.

## Main results

* `Papers.arxiv_2504_07497.halmosMatrix_mem_unitaryGroup`: unitarity of $U(A)$ (`main.tex:337`).
* `Papers.arxiv_2504_07497.halmosUnitary_tensorPower_asymState`,
  `halmosUnitary_tensorPower_prob_zero`, `halmosUnitary_tensorPower_postMeasure_zero`: action on
  $|\mathrm{ASYM}\rangle \otimes |0\rangle$, $P_0 = |\det(A)|^2$, and post-measurement phase
  (`main.tex:341-345`).
* `Papers.arxiv_2504_07497.halmosTensorPower_allZero_and_allOne_branches`: $N$-ancilla lifting
  $U(A)^{\otimes N}$ on $|\mathrm{ASYM}\rangle \otimes |0\rangle^{\otimes N}$.
* `Papers.arxiv_2504_07497.prod_uncontrolled_prob_zero` and
  `tendsto_prod_uncontrolled_prob_zero`: Eq. (`main.tex:347-353`).
* `Papers.arxiv_2504_07497.counterexample_eq_UA_action_norm`: compiling witness for
  `README.md ## Formalization Notes` (the controlled Figure 3 analysis and witness live in
  `Papers.arxiv_2504_07497.ContractionCircuit`).
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset Filter
open scoped BigOperators Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Contractions and positive-semidefinite defect operators -/

/-- A square complex matrix `A` is a **contraction** if its `ℓ²` operator norm satisfies `‖A‖ ≤ 1`
(`main.tex:333`). -/
def IsContraction {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ‖A‖ ≤ 1

/-- Contraction characterization via `‖A v‖ ≤ ‖v‖` on `EuclideanSpace ℂ ι`. -/
theorem isContraction_iff_norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    IsContraction A ↔ ∀ v : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖v‖ := by
  rw [IsContraction, ← Matrix.l2_opNorm_toEuclideanCLM]
  constructor
  · intro h v
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simpa only [one_mul] using h v

/-- A diagonal matrix `Matrix.diagonal v` is a contraction iff every entry has norm `≤ 1`. -/
theorem isContraction_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    IsContraction (Matrix.diagonal v) ↔ ∀ i : ι, ‖v i‖ ≤ 1 := by
  rw [IsContraction, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]

/-- The conjugate transpose of a contraction is a contraction. -/
theorem IsContraction.conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsContraction A) : IsContraction Aᴴ := by
  rw [IsContraction, Matrix.l2_opNorm_conjTranspose]
  exact hA

/-- The product of two contractions is a contraction. -/
theorem IsContraction.mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsContraction A) (hB : IsContraction B) :
    IsContraction (A * B) := by
  rw [IsContraction] at hA hB ⊢
  calc ‖A * B‖ ≤ ‖A‖ * ‖B‖ := Matrix.l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul hA hB (norm_nonneg B) zero_le_one
    _ = 1 := one_mul 1

/-- Any natural power of a contraction is a contraction. -/
theorem IsContraction.pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsContraction A) (k : ℕ) : IsContraction (A ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, isContraction_iff_norm_mulVec_le]
    intro v
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix ι ι ℂ) v = v := by
      ext i
      simp
    rw [h1]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

/-- For any contraction `A`, the defect matrix `1 - Aᴴ * A` is positive semidefinite. -/
theorem IsContraction.posSemidef_one_sub_conjTranspose_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsContraction A) :
    (1 - Aᴴ * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  · let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖v‖ :=
      (isContraction_iff_norm_mulVec_le A).mp hA v
    have hquad : star x ⬝ᵥ ((1 - Aᴴ * A) *ᵥ x) =
        ((‖v‖ ^ 2 - ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
      have hv : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
        simp [v]
      have hAv : star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
        simp [v]
      rw [hv, hAv, Complex.ofReal_sub]
    rw [hquad, Complex.zero_le_real]
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith

/-- For any contraction `A`, the defect matrix `1 - A * Aᴴ` is positive semidefinite. -/
theorem IsContraction.posSemidef_one_sub_mul_conjTranspose {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : IsContraction A) :
    (1 - A * Aᴴ).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using
    hA.conjTranspose.posSemidef_one_sub_conjTranspose_mul

/-- The `k`-th tensor power of a contraction is a contraction on `(Fin k → β) → ℂ`. -/
private theorem sum_norm_tensorPowerApply_le {β : Type*} [Fintype β] (A : β → β → ℂ)
    (hcontr : ∀ φ : β → ℂ, ∑ a, ‖∑ b, A a b * φ b‖ ^ 2 ≤ ∑ b, ‖φ b‖ ^ 2) :
    ∀ {k : ℕ} (Φ : (Fin k → β) → ℂ),
      ∑ u, ‖Cslib.Quantum.tensorPowerApply A Φ u‖ ^ 2 ≤ ∑ w, ‖Φ w‖ ^ 2
  | 0, Φ => by
    simp [Cslib.Quantum.tensorPowerApply]
  | n + 1, Φ => by
    rw [← (Fin.insertNthEquiv (fun _ ↦ β) 0).sum_comp, Fintype.sum_prod_type_right,
      ← (Fin.insertNthEquiv (fun _ ↦ β) 0).sum_comp, Fintype.sum_prod_type]
    have hstep1 : (∑ v : Fin n → β, ∑ a : β,
        ‖Cslib.Quantum.tensorPowerApply A Φ ((0 : Fin (n + 1)).insertNth a v)‖ ^ 2) ≤
        ∑ v : Fin n → β, ∑ b : β,
          ‖∑ w : Fin n → β, Φ ((0 : Fin (n + 1)).insertNth b w) * ∏ i, A (v i) (w i)‖ ^ 2 := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simp_rw [Cslib.Quantum.tensorPowerApply_insertNth]
      exact hcontr fun b ↦ ∑ w : Fin n → β, Φ ((0 : Fin (n + 1)).insertNth b w) * ∏ i, A (v i) (w i)
    refine hstep1.trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simpa [Cslib.Quantum.tensorPowerApply] using
      sum_norm_tensorPowerApply_le A hcontr fun w ↦ Φ ((0 : Fin (n + 1)).insertNth b w)

/-- If `A` is a contraction on `ℂ^N`, then its `N`-fold tensor power `A^{⊗ N}` is a contraction
on `(ℂ^N)^{⊗ N}`. -/
theorem IsContraction.tensorPower {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsContraction A) :
    IsContraction (tensorPowerMatrix A) := by
  rw [isContraction_iff_norm_mulVec_le]
  intro Φ
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hcontr : ∀ φ : Fin N → ℂ, ∑ a : Fin N, ‖∑ b : Fin N, A a b * φ b‖ ^ 2 ≤
      ∑ b : Fin N, ‖φ b‖ ^ 2 := by
    intro φ
    have h1 := (isContraction_iff_norm_mulVec_le A).mp hA (WithLp.toLp 2 φ)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct] using hsq
  have htp := sum_norm_tensorPowerApply_le (fun a b ↦ A a b) hcontr Φ.ofLp
  simpa only [Matrix.ofLp_toEuclideanCLM, ← tensorPowerApply_eq_mulVec] using htp

/-- Every contraction `A` on `ℂ^N` satisfies `‖det(A)‖ ≤ 1`. -/
theorem IsContraction.norm_det_le_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsContraction A) : ‖A.det‖ ≤ 1 := by
  have h1 := (isContraction_iff_norm_mulVec_le (tensorPowerMatrix A)).mp hA.tensorPower
    (asymState N)
  have heig : Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorPowerMatrix A) (asymState N) =
      A.det • asymState N := by
    ext j
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using
      congrFun (tensorPowerMatrix_mulVec_asymState A) j
  rw [heig, norm_smul, norm_asymState, mul_one] at h1
  exact h1

/-- The modulus `|A| = CFC.sqrt (Aᴴ * A)` of a contraction is a positive-semidefinite contraction
with `det(|A|) = ‖det(A)‖`. -/
theorem IsContraction.abs_isContraction_and_det {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsContraction A) :
    IsContraction (CFC.sqrt (Aᴴ * A)) ∧ (CFC.sqrt (Aᴴ * A)).det = (‖A.det‖ : ℂ) := by
  have hpsd : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hsqrt_psd : (CFC.sqrt (Aᴴ * A)).PosSemidef := (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef
  have hsq : CFC.sqrt (Aᴴ * A) * CFC.sqrt (Aᴴ * A) = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) hpsd.nonneg
  constructor
  · rw [isContraction_iff_norm_mulVec_le]
    intro v
    have heq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (Aᴴ * A)) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 := by
      have hquad : ∀ M : Matrix (Fin N) (Fin N) ℂ,
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 : ℝ) : ℂ) =
            star v.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ v.ofLp) := fun M ↦ by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
          EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
        simp
      have hC : ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (Aᴴ * A)) v‖ ^ 2 : ℝ) : ℂ) =
          ((‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ^ 2 : ℝ) : ℂ) := by
        rw [hquad, hquad, hsqrt_psd.isHermitian.eq, hsq]
      exact Complex.ofReal_injective hC
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (Aᴴ * A)) v‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
    rw [hnorm_eq]
    exact (isContraction_iff_norm_mulVec_le A).mp hA v
  · rw [Matrix.PosSemidef.det_sqrt hpsd, Matrix.det_mul, Matrix.det_conjTranspose,
      Complex.star_def, Complex.conj_mul', RCLike.sqrt_of_nonneg (by positivity),
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg _)]
    rfl

/-! ### Spectral eigenvector and intertwining lemmas for `CFC.sqrt` -/

/-- If `H` and `S` are positive semidefinite with `S * S = H`, and `H *ᵥ v = (lam : ℂ) • v`,
then `S *ᵥ v = (Real.sqrt lam : ℂ) • v`. -/
theorem posSemidef_sqrt_mulVec_of_mulVec_eq {ι : Type*} [Fintype ι]
    {H S : Matrix ι ι ℂ} (hH : H.PosSemidef) (hS : S.PosSemidef) (hsq : S * S = H)
    {v : ι → ℂ} {lam : ℝ}
    (hv : H *ᵥ v = (lam : ℂ) • v) :
    S *ᵥ v = (Real.sqrt lam : ℂ) • v := by
  classical
  have hHerm : H.IsHermitian := hH.isHermitian
  let U : Matrix ι ι ℂ := hHerm.eigenvectorUnitary
  let μ : ι → ℝ := hHerm.eigenvalues
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    rw [hHerm.spectral_theorem]
    simp only [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  have hS_eq : S = CFC.sqrt H := by
    rw [eq_comm, CFC.sqrt_eq_iff H S hH.nonneg hS.nonneg]
    exact hsq
  have hsqrt : S = U * Matrix.diagonal (fun i ↦ (Real.sqrt (μ i) : ℂ)) * Uᴴ := by
    rw [hS_eq]
    have h0 : 0 ≤ H := hH.nonneg
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ H, hHerm.cfc_eq]
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Real.coe_sqrt, Real.coe_toNNReal', U, μ]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [max_eq_left (hH.eigenvalues_nonneg i)]
    · simp [hij]
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hDw : Matrix.diagonal (fun i ↦ (μ i : ℂ)) *ᵥ w = (lam : ℂ) • w := by
    have h1 := congrArg (Uᴴ *ᵥ ·) hv
    rw [mulVec_smul, hspec, Matrix.mul_assoc, mulVec_mulVec, ← Matrix.mul_assoc Uᴴ U, hU_left,
      Matrix.one_mul, ← mulVec_mulVec] at h1
    exact h1
  have hsqrtDw : Matrix.diagonal (fun i ↦ (Real.sqrt (μ i) : ℂ)) *ᵥ w =
      (Real.sqrt lam : ℂ) • w := by
    funext i
    have hi := congrFun hDw i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hμ_eq : (μ i : ℂ) = (lam : ℂ) := mul_right_cancel₀ hwi hi
      rw [Complex.ofReal_injective hμ_eq]
  rw [hsqrt, ← mulVec_mulVec, ← mulVec_mulVec, hsqrtDw, mulVec_smul, mulVec_mulVec, hU_right,
    one_mulVec]

/-- Intertwining property for positive semidefinite matrix square roots: if `P, Q, SP, SQ` are
positive semidefinite with `SP * SP = P`, `SQ * SQ = Q`, and `A * P = Q * A`, then
`A * SP = SQ * A`. -/
theorem mul_posSemidef_sqrt_eq_sqrt_mul {ι : Type*} [Fintype ι]
    {A P Q SP SQ : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hSP : SP.PosSemidef) (hSQ : SQ.PosSemidef) (hsqP : SP * SP = P) (hsqQ : SQ * SQ = Q)
    (hcomm : A * P = Q * A) :
    A * SP = SQ * A := by
  classical
  have hHerm : P.IsHermitian := hP.isHermitian
  let U : Matrix ι ι ℂ := hHerm.eigenvectorUnitary
  let μ : ι → ℝ := hHerm.eigenvalues
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have hspec : P = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    rw [hHerm.spectral_theorem]
    simp only [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl
  have hmulU : (A * SP) * U = (SQ * A) * U := by
    ext r i
    have hcol_eq : ∀ M : Matrix ι ι ℂ, (M * U) r i = (M *ᵥ (fun k ↦ U k i)) r := fun M ↦ rfl
    rw [hcol_eq, hcol_eq]
    let v : ι → ℂ := fun k ↦ U k i
    have hPv : P *ᵥ v = (μ i : ℂ) • v := by
      have hUcol : Uᴴ *ᵥ v = Pi.single i 1 := by
        funext j
        have h1 := congrFun (congrFun hU_left j) i
        simpa only [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, v,
          eq_comm] using h1
      rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, hUcol]
      funext k
      simp only [mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, v]
      ring
    have hQAv : Q *ᵥ (A *ᵥ v) = (μ i : ℂ) • (A *ᵥ v) := by
      rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hPv, mulVec_smul]
    have hPsqrt := posSemidef_sqrt_mulVec_of_mulVec_eq hP hSP hsqP hPv
    have hQsqrt := posSemidef_sqrt_mulVec_of_mulVec_eq hQ hSQ hsqQ hQAv
    have hvec : (A * SP) *ᵥ v = (SQ * A) *ᵥ v := by
      rw [← mulVec_mulVec, hPsqrt, mulVec_smul, ← mulVec_mulVec, hQsqrt]
    exact congrFun hvec r
  calc A * SP = (A * SP) * (U * Uᴴ) := by rw [hU_right, Matrix.mul_one]
    _ = ((A * SP) * U) * Uᴴ := by rw [← Matrix.mul_assoc]
    _ = ((SQ * A) * U) * Uᴴ := by rw [hmulU]
    _ = (SQ * A) * (U * Uᴴ) := by rw [Matrix.mul_assoc]
    _ = SQ * A := by rw [hU_right, Matrix.mul_one]

/-! ### Halmos unitary block-encoding (`main.tex:337-345`) -/

/-- The Halmos unitary dilation matrix `U(A)` (`main.tex:337`) on `ι × Bool` (system `ι`, ancilla
qubit `Bool` with `false = |0⟩` and `true = |1⟩`):
`U(A) = [[A, (1 - A Aᴴ)^{1/2}], [(1 - Aᴴ A)^{1/2}, -Aᴴ]]`. -/
noncomputable def halmosMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | false, false => A p.1 q.1
    | false, true => CFC.sqrt (1 - A * Aᴴ) p.1 q.1
    | true, false => CFC.sqrt (1 - Aᴴ * A) p.1 q.1
    | true, true => -(Aᴴ p.1 q.1)

/-- **Section 7 (`main.tex:337`)**: for every contraction `A`, the Halmos block-encoding
`halmosMatrix A` is unitary. -/
theorem halmosMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsContraction A) :
    halmosMatrix A ∈ Matrix.unitaryGroup (ι × Bool) ℂ := by
  have hP : (1 - Aᴴ * A).PosSemidef := hA.posSemidef_one_sub_conjTranspose_mul
  have hQ : (1 - A * Aᴴ).PosSemidef := hA.posSemidef_one_sub_mul_conjTranspose
  have hSP_herm : (CFC.sqrt (1 - Aᴴ * A))ᴴ = CFC.sqrt (1 - Aᴴ * A) :=
    (CFC.sqrt_nonneg (1 - Aᴴ * A)).posSemidef.isHermitian.eq
  have hSQ_herm : (CFC.sqrt (1 - A * Aᴴ))ᴴ = CFC.sqrt (1 - A * Aᴴ) :=
    (CFC.sqrt_nonneg (1 - A * Aᴴ)).posSemidef.isHermitian.eq
  have hSP_sq : CFC.sqrt (1 - Aᴴ * A) * CFC.sqrt (1 - Aᴴ * A) = 1 - Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ hP.nonneg
  have hSQ_sq : CFC.sqrt (1 - A * Aᴴ) * CFC.sqrt (1 - A * Aᴴ) = 1 - A * Aᴴ :=
    CFC.sqrt_mul_sqrt_self _ hQ.nonneg
  have hinter : A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A := by
    refine mul_posSemidef_sqrt_eq_sqrt_mul hP hQ
      (CFC.sqrt_nonneg (1 - Aᴴ * A)).posSemidef (CFC.sqrt_nonneg (1 - A * Aᴴ)).posSemidef
      hSP_sq hSQ_sq ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hinter' : CFC.sqrt (1 - Aᴴ * A) * Aᴴ = Aᴴ * CFC.sqrt (1 - A * Aᴴ) := by
    have h := congrArg Matrix.conjTranspose hinter
    rwa [conjTranspose_mul, conjTranspose_mul, hSP_herm, hSQ_herm] at h
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [Matrix.star_apply, halmosMatrix, Matrix.of_apply]
  cases b₁ <;> cases b₂
  · -- Top-left block: `A * Aᴴ + (1 - A Aᴴ)^{1/2} * (1 - A Aᴴ)^{1/2} = 1`
    have hblock : A * Aᴴ + CFC.sqrt (1 - A * Aᴴ) * (CFC.sqrt (1 - A * Aᴴ))ᴴ = 1 := by
      rw [hSQ_herm, hSQ_sq, add_sub_cancel]
    have hij := congrFun (congrFun hblock i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      at hij
    rw [add_comm]
    simpa [Prod.mk.injEq] using hij
  · -- Top-right block: `A * (1 - Aᴴ A)^{1/2} - (1 - A Aᴴ)^{1/2} * A = 0`
    have hblock : A * (CFC.sqrt (1 - Aᴴ * A))ᴴ - CFC.sqrt (1 - A * Aᴴ) * A = 0 := by
      rw [hSP_herm, hinter, sub_self]
    have hij := congrFun (congrFun hblock i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
      at hij
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, ↓reduceIte, star_neg,
      Matrix.conjTranspose_apply, star_star, mul_neg, Finset.sum_neg_distrib]
    rw [add_comm, ← sub_eq_add_neg]
    exact hij
  · -- Bottom-left block: `(1 - Aᴴ A)^{1/2} * Aᴴ - Aᴴ * (1 - A Aᴴ)^{1/2} = 0`
    have hblock : CFC.sqrt (1 - Aᴴ * A) * Aᴴ - Aᴴ * (CFC.sqrt (1 - A * Aᴴ))ᴴ = 0 := by
      rw [hSQ_herm, hinter', sub_self]
    have hij := congrFun (congrFun hblock i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
      at hij
    simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib]
    rw [add_comm, ← sub_eq_add_neg]
    exact hij
  · -- Bottom-right block: `(1 - Aᴴ A)^{1/2} * (1 - Aᴴ A)^{1/2} + Aᴴ * A = 1`
    have hblock : CFC.sqrt (1 - Aᴴ * A) * (CFC.sqrt (1 - Aᴴ * A))ᴴ + Aᴴ * A = 1 := by
      rw [hSP_herm, hSP_sq, sub_add_cancel]
    have hij := congrFun (congrFun hblock i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      at hij
    simp only [Prod.mk.injEq, and_true, star_neg, Matrix.conjTranspose_apply, star_star, neg_mul,
      mul_neg, neg_neg]
    rw [add_comm]
    exact hij

/-- The Halmos unitary dilation `U(A) ∈ U(ι × Bool)` for a contraction `A` (`main.tex:337`). -/
noncomputable def halmosUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : IsContraction A) : Matrix.unitaryGroup (ι × Bool) ℂ :=
  ⟨halmosMatrix A, halmosMatrix_mem_unitaryGroup hA⟩

/-- **Block-encoding property (`main.tex:339`)**: `⟨0| U(A) |0⟩ = A`, and
`U(A) (|ψ⟩ ⊗ |0⟩) = (A |ψ⟩) ⊗ |0⟩ + ((1 - Aᴴ A)^{1/2} |ψ⟩) ⊗ |1⟩`. -/
theorem halmosUnitary_apply_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : IsContraction A) (ψ : EuclideanSpace ℂ ι) :
    Cslib.Quantum.unitaryEquiv (halmosUnitary A hA)
        (Cslib.Quantum.prodState ψ (Cslib.Quantum.ket false)) =
      Cslib.Quantum.prodState (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (Cslib.Quantum.ket false) +
        Cslib.Quantum.prodState (WithLp.toLp 2 (CFC.sqrt (1 - Aᴴ * A) *ᵥ ψ.ofLp))
          (Cslib.Quantum.ket true) := by
  ext ⟨i, b⟩
  rw [Cslib.Quantum.unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type_right,
    Fintype.sum_bool]
  simp only [halmosUnitary, halmosMatrix, Matrix.of_apply, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, Finset.sum_const_zero,
    zero_add, mul_one, WithLp.ofLp_add, Pi.add_apply]
  cases b <;> simp [mulVec, dotProduct]

/-- **Section 7, corrected Eq. `(U(A)action)` (`main.tex:341-345`)**:
Applying the single-ancilla Halmos unitary `U(A^{⊗ N})` to `|ASYM⟩ ⊗ |0⟩` gives
`det(A) |ASYM⟩ ⊗ |0⟩ + √(1 - |det(A)|²) |ASYM⟩ ⊗ |1⟩`. -/
theorem halmosUnitary_tensorPower_asymState {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) :
    Cslib.Quantum.unitaryEquiv (halmosUnitary (tensorPowerMatrix A) hA.tensorPower)
        (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)) =
      A.det • Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false) +
        ((Real.sqrt (1 - ‖A.det‖ ^ 2) : ℝ) : ℂ) •
          Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket true) := by
  rw [halmosUnitary_apply_zero]
  have h1 : WithLp.toLp 2 (tensorPowerMatrix A *ᵥ (asymState N).ofLp) = A.det • asymState N := by
    ext w
    simpa only [WithLp.ofLp_smul] using congrFun (tensorPowerMatrix_mulVec_asymState A) w
  have h2 : WithLp.toLp 2 (CFC.sqrt (1 - (tensorPowerMatrix A)ᴴ * tensorPowerMatrix A) *ᵥ
        (asymState N).ofLp) = ((Real.sqrt (1 - ‖A.det‖ ^ 2) : ℝ) : ℂ) • asymState N := by
    have heig : (1 - (tensorPowerMatrix A)ᴴ * tensorPowerMatrix A) *ᵥ (asymState N).ofLp =
        ((1 - ‖A.det‖ ^ 2 : ℝ) : ℂ) • (asymState N).ofLp := by
      rw [sub_mulVec, one_mulVec, tensorPowerMatrix_conjTranspose, ← tensorPowerMatrix_mul,
        tensorPowerMatrix_mulVec_asymState, Matrix.det_mul, Matrix.det_conjTranspose,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow, sub_smul, one_smul]
    have hpsdA := hA.tensorPower.posSemidef_one_sub_conjTranspose_mul
    have hsqrt := posSemidef_sqrt_mulVec_of_mulVec_eq hpsdA
      (CFC.sqrt_nonneg _).posSemidef (CFC.sqrt_mul_sqrt_self _ hpsdA.nonneg) heig
    ext w
    simpa only [WithLp.ofLp_smul] using congrFun hsqrt w
  rw [h1, h2, Cslib.Quantum.prodState_smul_left, Cslib.Quantum.prodState_smul_left]

/-- **Section 7 (`main.tex:345`)**: the probability of measuring `0` (`false`) on the ancilla qubit
after applying `U(A^{⊗ N})` to `|ASYM⟩ ⊗ |0⟩` is `P_0 = |det(A)|²`. -/
theorem halmosUnitary_tensorPower_prob_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) :
    Cslib.Quantum.measureProb
        (Cslib.Quantum.unitaryEquiv (halmosUnitary (tensorPowerMatrix A) hA.tensorPower)
          (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false)))
        (Finset.univ.filter fun p : (Fin N → Fin N) × Bool ↦ p.2 = false) =
      ‖A.det‖ ^ 2 := by
  rw [halmosUnitary_tensorPower_asymState A hA, Cslib.Quantum.measureProb, Finset.sum_filter,
    Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_add,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, mul_one, mul_zero, add_zero,
    norm_mul, mul_pow, ← Finset.mul_sum]
  rw [← EuclideanSpace.norm_sq_eq, norm_asymState, one_pow, mul_one]

/-- **Section 7 (`main.tex:345`)**: conditioned on measuring `0` (`false`) on the ancilla qubit
when `det(A) ≠ 0`, the unnormalized branch has positive norm `|det(A)| > 0` and the normalized
post-measurement state of Register 2 is `(det(A) / |det(A)|) |ASYM⟩`. -/
theorem halmosUnitary_tensorPower_postMeasure_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsContraction A) (hdet : A.det ≠ 0) :
    let Ψ := Cslib.Quantum.unitaryEquiv (halmosUnitary (tensorPowerMatrix A) hA.tensorPower)
      (Cslib.Quantum.prodState (asymState N) (Cslib.Quantum.ket false))
    let cond0 : EuclideanSpace ℂ (Fin N → Fin N) := WithLp.toLp 2 fun w ↦ Ψ.ofLp (w, false)
    0 < ‖cond0‖ ∧ (((‖cond0‖⁻¹ : ℝ) : ℂ) • cond0) = (A.det / (‖A.det‖ : ℂ)) • asymState N := by
  intro Ψ cond0
  have hcond : cond0 = A.det • asymState N := by
    have hΨ := halmosUnitary_tensorPower_asymState A hA
    ext w
    dsimp only [cond0, Ψ]
    rw [hΨ]
    simp
  have hnorm : ‖cond0‖ = ‖A.det‖ := by
    rw [hcond, norm_smul, norm_asymState, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    exact norm_pos_iff.mpr hdet
  · rw [hnorm, hcond, smul_smul, div_eq_inv_mul, Complex.ofReal_inv]

/-- In the `N`-ancilla tensor power `U(A)^{⊗ N}` applied to `|ASYM⟩ ⊗ |0⟩^{⊗ N}`, the
`|0⟩^{⊗ N}` ancilla branch equals `det(A) |ASYM⟩` and the `|1⟩^{⊗ N}` ancilla branch equals
`det((1 - Aᴴ A)^{1/2}) |ASYM⟩` (`main.tex:343`). -/
theorem halmosTensorPower_allZero_and_allOne_branches {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (∀ u : Fin N → Fin N,
      Cslib.Quantum.tensorPowerApply (fun a b : Fin N × Bool ↦ halmosMatrix A a b)
        (fun w ↦ (asymState N).ofLp (fun k ↦ (w k).1) *
          if ∀ k, (w k).2 = false then 1 else 0)
        (fun k ↦ (u k, false)) =
      A.det * (asymState N).ofLp u) ∧
    (∀ u : Fin N → Fin N,
      Cslib.Quantum.tensorPowerApply (fun a b : Fin N × Bool ↦ halmosMatrix A a b)
        (fun w ↦ (asymState N).ofLp (fun k ↦ (w k).1) *
          if ∀ k, (w k).2 = false then 1 else 0)
        (fun k ↦ (u k, true)) =
      (CFC.sqrt (1 - Aᴴ * A)).det * (asymState N).ofLp u) := by
  have hbranch : ∀ (b : Bool) (M : Matrix (Fin N) (Fin N) ℂ),
      (∀ i j : Fin N, halmosMatrix A (i, b) (j, false) = M i j) →
      ∀ u : Fin N → Fin N,
        Cslib.Quantum.tensorPowerApply (fun a c : Fin N × Bool ↦ halmosMatrix A a c)
          (fun w ↦ (asymState N).ofLp (fun k ↦ (w k).1) *
            if ∀ k, (w k).2 = false then 1 else 0)
          (fun k ↦ (u k, b)) = M.det * (asymState N).ofLp u := by
    intro b M hM u
    rw [Cslib.Quantum.tensorPowerApply]
    let e : (Fin N → Fin N × Bool) ≃ (Fin N → Fin N) × (Fin N → Bool) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hsum : (∑ x : Fin N → Fin N, ∑ y : Fin N → Bool,
        ((asymState N).ofLp x * if ∀ k, y k = false then 1 else 0) *
          ∏ k : Fin N, halmosMatrix A (u k, b) (x k, y k)) =
        ∑ x : Fin N → Fin N, (asymState N).ofLp x * ∏ k : Fin N, M (u k) (x k) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single (fun _ : Fin N ↦ false)]
      · simp only [implies_true, ↓reduceIte, mul_one]
        congr 1
        exact Finset.prod_congr rfl fun k _ ↦ hM (u k) (x k)
      · intro y _ hy
        have hnot : ¬ ∀ k, y k = false := fun h ↦ hy (funext h)
        simp [hnot]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    change (∑ x : Fin N → Fin N, ∑ y : Fin N → Bool,
        ((asymState N).ofLp x * if ∀ k, y k = false then 1 else 0) *
          ∏ k : Fin N, halmosMatrix A (u k, b) (x k, y k)) = _
    rw [hsum]
    have heig := congrFun (tensorPowerMatrix_mulVec_asymState M) u
    simp only [mulVec, dotProduct, tensorPowerMatrix_apply, Pi.smul_apply, smul_eq_mul] at heig
    rw [← heig]
    exact sum_congr rfl fun x _ ↦ mul_comm _ _
  exact ⟨hbranch false A (fun _ _ ↦ rfl), hbranch true (CFC.sqrt (1 - Aᴴ * A)) (fun _ _ ↦ rfl)⟩

/-! ### Uncontrolled probability product & exponential decay (`main.tex:347-353`) -/

/-- **Section 7, Eq. (`main.tex:347-351`)**: the product of single-step uncontrolled ancilla-zero
probabilities `P_0(A^{2^m}) = |det(A^{2^m})|²` over `m = 0, ..., t - 1` equals
`|det(A)|^{2(2^t - 1)}`. -/
theorem prod_uncontrolled_prob_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t : ℕ) :
    ∏ m : Fin t, ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2 = ‖A.det‖ ^ (2 * (2 ^ t - 1)) := by
  have h1 : ∀ m : Fin t, ‖(A ^ (2 ^ (m : ℕ))).det‖ ^ 2 = ‖A.det‖ ^ (2 * 2 ^ (m : ℕ)) := by
    intro m
    rw [Matrix.det_pow, norm_pow, ← pow_mul, mul_comm]
  simp_rw [h1]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  have hgeom : ∀ k : ℕ, ∑ m : Fin k, 2 ^ (m : ℕ) = 2 ^ k - 1 := by
    intro k
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ 2 ^ m) k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
  exact hgeom t

/-- **Section 7 (`main.tex:353`)**: whenever `|det(A)| < 1`, the uncontrolled post-selection
probability `|det(A)|^{2(2^t - 1)}` tends to `0` exponentially in `t`. -/
theorem tendsto_prod_uncontrolled_prob_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hdet : ‖A.det‖ < 1) :
    Tendsto (fun t : ℕ ↦ ‖A.det‖ ^ (2 * (2 ^ t - 1))) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ ‖A.det‖ ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hdet
  have hexp : Tendsto (fun t : ℕ ↦ 2 * (2 ^ t - 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun t ht ↦ ?_⟩
    have hlt : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  exact hpow.comp hexp

/-! ### Compiling witnesses for `README.md ## Formalization Notes` -/

/-- **Formalization Note 1 Counterexample (`main.tex:343`, Eq. `(U(A)action)`)**:
For the `2 × 2` invertible contraction `A = (1 / 2) I_2`, we have `‖A‖ ≤ 1` and
`det(A) = 1 / 4 ≠ 0`, yet `|det(A)|² + |det((I - Aᴴ A)^{1/2})|² = 5 / 8 ≠ 1`. Thus the literal RHS
of Eq. `(U(A)action)` does not have unit norm for `N = 2` (unlike the corrected single-ancilla
coefficient `√(1 - |det(A)|²) = √(15 / 16)`). -/
theorem counterexample_eq_UA_action_norm :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    IsContraction A ∧ A.det ≠ 0 ∧
      ‖A.det‖ ^ 2 + ‖(CFC.sqrt (1 - Aᴴ * A)).det‖ ^ 2 = 5 / 8 ∧
      ‖A.det‖ ^ 2 + ‖(CFC.sqrt (1 - Aᴴ * A)).det‖ ^ 2 ≠ 1 := by
  intro A
  have hA : IsContraction A := by
    rw [isContraction_iff_norm_mulVec_le]
    intro v
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = (1 / 2 : ℂ) • v := by
      ext i
      simp [A]
    rw [hmul, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith [norm_nonneg v]
  have hdetA : A.det = 1 / 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hdef : 1 - Aᴴ * A = ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [A, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hpsd : (1 - Aᴴ * A).PosSemidef := hA.posSemidef_one_sub_conjTranspose_mul
  have hdet_sqrt : (CFC.sqrt (1 - Aᴴ * A)).det = 3 / 4 := by
    rw [Matrix.PosSemidef.det_sqrt hpsd, hdef, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one, ← Complex.ofReal_pow, RCLike.sqrt_of_nonneg (by positivity),
      RCLike.re_to_complex, Complex.ofReal_re, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [hdetA]; norm_num
  · rw [hdetA, hdet_sqrt]
    norm_num
  · rw [hdetA, hdet_sqrt]
    norm_num

end Papers.arxiv_2504_07497
