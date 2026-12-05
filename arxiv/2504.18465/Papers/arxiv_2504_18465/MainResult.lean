module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration", arXiv:2504.18465, https://arxiv.org/abs/2504.18465v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18465.SemiIterative
public import Papers.arxiv_2504_18465.GeneralizedChebyshev
public import Mathlib.Algebra.Star.SelfAdjoint

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Section 4: Main Result (`arXiv:2504.18465v1`)

This module formalizes the general theory of Section 4 (*Main Result*) of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration* (`arXiv:2504.18465v1`, `chebyacc.tex:275–303`):

* The conjugate-eigenvalue companion matrix $\widetilde{M} = P \overline{D}_0 P^{-1}$
  (`conjEigenMatrix`, `conjEigenMatrix_def`) associated with a diagonalizable iteration matrix
  $M = P D_0 P^{-1}$ (`chebyacc.tex:280`), its eigenvector action
  `mulVec_basis_of_eq_conj_diagonal` and `conjEigenMatrix_mulVec_basis`, commutation
  `commute_conjEigenMatrix`, unitary reduction `conjEigenMatrix_eq_conjTranspose_of_unitary`, and
  normal-matrix conjugate-transpose eigenvector property `conjTranspose_mulVec_of_isStarNormal`.
* The unnormalized matrix sequence `chebyshevA2MatrixSeq` (`chebyshevA2MatrixSeq_zero`,
  `chebyshevA2MatrixSeq_one`, `chebyshevA2MatrixSeq_two`, `chebyshevA2MatrixSeq_add_three`,
  `chebyshevA2MatrixSeq_mulVec_eigenvector`) and normalized bivariate generalized Chebyshev matrix
  polynomial operators `genChebyshevMatrixPoly` (`genChebyshevMatrixPoly_def`,
  `genChebyshevMatrixPoly_zero`, `genChebyshevMatrixPoly_one`,
  `genChebyshevMatrixPoly_mulVec_eigenvector`, `genChebyshevMatrixPoly_recurrence`) obtained by
  substituting $(M, \widetilde{M})$ for $(\lambda, \bar{\lambda})$ in Equation `(3.4)`
  (`chebyacc.tex:282–292`).
* The generalized Chebyshev error vector `genChebyshevError` (`genChebyshevError_def`), its
  joint-eigenbasis expansion `genChebyshevError_eq_sum_eigenvectors`, four-term recurrence
  `genChebyshevError_recurrence`, operator-norm bound `norm_genChebyshevError_le`, and
  convergence `tendsto_genChebyshevError_zero` when $\lambda_j / \lambda_1 \in \Delta$.
* Equation `(4.1)` (`\label{main}`, `chebyacc.tex:294–303`): the three-step generalized Chebyshev
  semi-iterative process `genChebyshevAccelIter` (`genChebyshevAccelIter_zero`,
  `genChebyshevAccelIter_one`, `genChebyshevAccelIter_two`, `genChebyshevAccelIter_add_three`,
  `genChebyshevAccelIter_recurrence`), its error recurrence
  `genChebyshevAccelIter_error_recurrence`, fixed-point consistency
  `genChebyshevAccelIter_fixedPoint`, exact error representation
  `sub_genChebyshevAccelIter_eq_genChebyshevMatrixPoly_mulVec`, stationary startup identities
  `stationaryIter_initial_genChebyshevError` and counterexample
  `printed_genChebyshev_m2_counterexample` at $m = 2$, and convergence theorems
  `tendsto_genChebyshevAccelIter`, `tendsto_genChebyshevAccelIter_of_any_init`, and
  `tendsto_genChebyshevAccelIter_of_stationary_init`.
-/

public section

namespace Papers.arxiv_2504_18465

open Matrix Polynomial Complex Filter Topology

/-! ### Conjugate-eigenvalue companion matrix $\widetilde{M} = P \overline{D}_0 P^{-1}$
(`chebyacc.tex:280`) -/

section ConjEigenMatrix

variable {I : Type*} [Fintype I]

/-- The conjugate-eigenvalue companion matrix $\widetilde{M} := P \overline{D}_0 P^{-1}$ associated
with an eigenvector matrix $P$ and eigenvalue tuple $d : I \to \mathbb{C}$, where
$D_0 = \mathrm{diagonal}(d)$ and $\overline{D}_0 = \mathrm{diagonal}(\bar{d})$
(`chebyacc.tex:280`). -/
noncomputable def conjEigenMatrix [DecidableEq I] (P : Matrix I I ℂ) (d : I → ℂ) :
    Matrix I I ℂ :=
  P * diagonal (star d) * P⁻¹

/-- Definitional expansion of `conjEigenMatrix`. -/
theorem conjEigenMatrix_def [DecidableEq I] (P : Matrix I I ℂ) (d : I → ℂ) :
    conjEigenMatrix P d = P * diagonal (star d) * P⁻¹ := by
  rfl

/-- If $M = P D_0 P^{-1}$ with $D_0 = \mathrm{diagonal}(d)$ and $P$ invertible, then the $j$-th
column $\mathbf{v}_j = P e_j$ is an eigenvector of $M$ with eigenvalue $d_j$
(`chebyacc.tex:280`). -/
theorem mulVec_basis_of_eq_conj_diagonal [DecidableEq I] {M P : Matrix I I ℂ} {d : I → ℂ}
    (hM : M = P * diagonal d * P⁻¹) (hP : IsUnit P) (j : I) :
    M *ᵥ (P *ᵥ Pi.single j 1) = d j • (P *ᵥ Pi.single j 1) := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hsingle : Pi.single j (d j) = d j • Pi.single j (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  rw [hM, mulVec_mulVec, mul_assoc, mul_assoc, nonsing_inv_mul P hdet, mul_one, ← mulVec_mulVec,
    diagonal_mulVec_single, mul_one, hsingle, mulVec_smul]

/-- For invertible $P$, the $j$-th column $\mathbf{v}_j = P e_j$ is an eigenvector of
$\widetilde{M} = \mathrm{conjEigenMatrix}(P, d)$ with complex-conjugate eigenvalue $\overline{d_j}$
(`chebyacc.tex:280`). -/
theorem conjEigenMatrix_mulVec_basis [DecidableEq I] {P : Matrix I I ℂ} (hP : IsUnit P)
    (d : I → ℂ) (j : I) :
    conjEigenMatrix P d *ᵥ (P *ᵥ Pi.single j 1) = star (d j) • (P *ᵥ Pi.single j 1) :=
  mulVec_basis_of_eq_conj_diagonal rfl hP j

/-- When $M = P D_0 P^{-1}$ with $P$ invertible, $M$ and $\widetilde{M} = P \overline{D}_0 P^{-1}$
commute (`chebyacc.tex:280`). -/
theorem commute_conjEigenMatrix [DecidableEq I] {M P : Matrix I I ℂ} {d : I → ℂ}
    (hM : M = P * diagonal d * P⁻¹) (hP : IsUnit P) :
    Commute M (conjEigenMatrix P d) := by
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  change M * conjEigenMatrix P d = conjEigenMatrix P d * M
  have hcancel : ∀ A B : Matrix I I ℂ,
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    calc
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * A * (P⁻¹ * P) * B * P⁻¹ := by
        simp only [mul_assoc]
      _ = P * (A * B) * P⁻¹ := by
        rw [nonsing_inv_mul P hdet, mul_one, mul_assoc P A B]
  rw [hM, conjEigenMatrix_def, hcancel, hcancel, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_comm]
  · simp [diagonal_apply_ne _ hij]

/-- Normal-matrix special case (`chebyacc.tex:280`): when $M = P D_0 P^{-1}$ is unitarily
diagonalized by $P \in \mathrm{unitaryGroup}(I, \mathbb{C})$ (so $M$ is normal), the companion
matrix $\widetilde{M} = P \overline{D}_0 P^{-1}$ is the conjugate transpose $M^*$. -/
theorem conjEigenMatrix_eq_conjTranspose_of_unitary [DecidableEq I] {M P : Matrix I I ℂ}
    {d : I → ℂ} (hM : M = P * diagonal d * P⁻¹) (hP : P ∈ Matrix.unitaryGroup I ℂ) :
    conjEigenMatrix P d = Mᴴ := by
  have hP_inv : P⁻¹ = Pᴴ := by
    rw [inv_eq_right_inv (mem_unitaryGroup_iff.mp hP)]
    rfl
  rw [hM, conjEigenMatrix_def, hP_inv, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]

private lemma sum_star_mulVec (A : Matrix I I ℂ) (x y : I → ℂ) :
    (∑ i : I, star (x i) * (A *ᵥ y) i) = ∑ i : I, star ((Aᴴ *ᵥ x) i) * y i := by
  simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For any normal matrix $M \in \mathbb{C}^{I \times I}$ (`IsStarNormal M`), if
$M\mathbf{v} = \lambda\mathbf{v}$, then $M^*\mathbf{v} = \bar{\lambda}\mathbf{v}$
(`chebyacc.tex:280`). -/
theorem conjTranspose_mulVec_of_isStarNormal {M : Matrix I I ℂ} (hM : IsStarNormal M)
    {v : I → ℂ} {μ : ℂ} (hv : M *ᵥ v = μ • v) :
    Mᴴ *ᵥ v = star μ • v := by
  classical
  let N : Matrix I I ℂ := M - μ • (1 : Matrix I I ℂ)
  have hN_mul : N *ᵥ v = 0 := by
    dsimp [N]
    rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]
  have hN_adj : Nᴴ = Mᴴ - star μ • (1 : Matrix I I ℂ) := by
    dsimp [N]
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
    rfl
  have hM_comm : Mᴴ * M = M * Mᴴ := hM.star_comm_self
  have hN_comm : N * Nᴴ = Nᴴ * N := by
    dsimp [N]
    rw [hN_adj]
    simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul]
    rw [hM_comm, mul_comm μ (star μ)]
    abel
  have hsum0 : (∑ i : I, star ((Nᴴ *ᵥ v) i) * (Nᴴ *ᵥ v) i) = 0 := by
    calc
      (∑ i : I, star ((Nᴴ *ᵥ v) i) * (Nᴴ *ᵥ v) i)
        = ∑ i : I, star (v i) * ((N *ᵥ (Nᴴ *ᵥ v)) i) := (sum_star_mulVec N v (Nᴴ *ᵥ v)).symm
      _ = ∑ i : I, star (v i) * (((N * Nᴴ) *ᵥ v) i) := by rw [mulVec_mulVec]
      _ = ∑ i : I, star (v i) * (((Nᴴ * N) *ᵥ v) i) := by rw [hN_comm]
      _ = ∑ i : I, star (v i) * ((Nᴴ *ᵥ (N *ᵥ v)) i) := by rw [← mulVec_mulVec]
      _ = 0 := by simp [hN_mul]
  have hre0 : (∑ i : I, Complex.normSq ((Nᴴ *ᵥ v) i)) = 0 := by
    have hre := congr_arg Complex.re hsum0
    rw [Complex.re_sum, Complex.zero_re] at hre
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hre
    simp [Complex.normSq_apply]
  have hterm0 : ∀ i ∈ (Finset.univ : Finset I), Complex.normSq ((Nᴴ *ᵥ v) i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).mp hre0
  have hN_conj_mul : Nᴴ *ᵥ v = 0 := by
    ext i
    exact Complex.normSq_eq_zero.mp (hterm0 i (Finset.mem_univ i))
  rw [hN_adj, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hN_conj_mul
  exact hN_conj_mul

end ConjEigenMatrix

/-! ### Matrix generalized Chebyshev operators $P_m(M, \widetilde{M}, \lambda_1)$ and error
recurrence (`chebyacc.tex:282–293`) -/

section MatrixGeneralizedChebyshev

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unnormalized bivariate $A_2$ Chebyshev matrix sequence $F_m(A, B)$ defined by substituting
matrices $(A, B)$ for $(x, \bar{x})$ in the three-term recurrence `(3.2)` (`chebyacc.tex:236–245,
282`):
* $F_0(A, B) = I$,
* $F_1(A, B) = A$,
* $F_2(A, B) = 3 A^2 - 2 B$,
* $F_{m+3}(A, B) = 3 A F_{m+2}(A, B) - 3 B F_{m+1}(A, B) + F_m(A, B)$. -/
def chebyshevA2MatrixSeq (A B : Matrix I I ℂ) : ℕ → Matrix I I ℂ
  | 0 => 1
  | 1 => A
  | 2 => (3 : ℂ) • (A * A) - (2 : ℂ) • B
  | m + 3 =>
      (3 : ℂ) • (A * chebyshevA2MatrixSeq A B (m + 2)) -
        (3 : ℂ) • (B * chebyshevA2MatrixSeq A B (m + 1)) +
        chebyshevA2MatrixSeq A B m

@[simp]
theorem chebyshevA2MatrixSeq_zero (A B : Matrix I I ℂ) :
    chebyshevA2MatrixSeq A B 0 = 1 := by
  rfl

@[simp]
theorem chebyshevA2MatrixSeq_one (A B : Matrix I I ℂ) :
    chebyshevA2MatrixSeq A B 1 = A := by
  rfl

@[simp]
theorem chebyshevA2MatrixSeq_two (A B : Matrix I I ℂ) :
    chebyshevA2MatrixSeq A B 2 = (3 : ℂ) • (A * A) - (2 : ℂ) • B := by
  rfl

@[simp]
theorem chebyshevA2MatrixSeq_add_three (A B : Matrix I I ℂ) (m : ℕ) :
    chebyshevA2MatrixSeq A B (m + 3) =
      (3 : ℂ) • (A * chebyshevA2MatrixSeq A B (m + 2)) -
        (3 : ℂ) • (B * chebyshevA2MatrixSeq A B (m + 1)) +
        chebyshevA2MatrixSeq A B m := by
  rfl

private lemma chebyshevA2MatrixSeq_mulVec_triple {A B : Matrix I I ℂ} {v : I → ℂ} {x y : ℂ}
    (hA : A *ᵥ v = x • v) (hB : B *ᵥ v = y • v) :
    ∀ m : ℕ,
      chebyshevA2MatrixSeq A B m *ᵥ v = chebyshevA2Bivar m x y • v ∧
      chebyshevA2MatrixSeq A B (m + 1) *ᵥ v = chebyshevA2Bivar (m + 1) x y • v ∧
      chebyshevA2MatrixSeq A B (m + 2) *ᵥ v = chebyshevA2Bivar (m + 2) x y • v
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simpa using hA
    · rw [chebyshevA2MatrixSeq_two, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, hA,
        mulVec_smul, hA, hB, smul_smul, smul_smul, smul_smul, ← sub_smul, chebyshevA2Bivar_two]
      ring_nf
  | m + 1 => by
    obtain ⟨ih0, ih1, ih2⟩ := chebyshevA2MatrixSeq_mulVec_triple hA hB m
    refine ⟨ih1, ih2, ?_⟩
    change chebyshevA2MatrixSeq A B (m + 3) *ᵥ v = chebyshevA2Bivar (m + 3) x y • v
    rw [chebyshevA2MatrixSeq_add_three, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ih2, ih1, ih0, mulVec_smul, mulVec_smul, hA, hB,
      smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul,
      chebyshevA2Bivar_add_three]
    ring_nf

/-- Action of `chebyshevA2MatrixSeq A B m` on a joint eigenvector $\mathbf{v}$ satisfying
$A\mathbf{v} = x\mathbf{v}$ and $B\mathbf{v} = y\mathbf{v}$ reproduces scalar multiplication by
$f_m(x, y) = \mathrm{chebyshevA2Bivar}(m, x, y)$. -/
theorem chebyshevA2MatrixSeq_mulVec_eigenvector {A B : Matrix I I ℂ} {v : I → ℂ} {x y : ℂ}
    (hA : A *ᵥ v = x • v) (hB : B *ᵥ v = y • v) (m : ℕ) :
    chebyshevA2MatrixSeq A B m *ᵥ v = chebyshevA2Bivar m x y • v :=
  (chebyshevA2MatrixSeq_mulVec_triple hA hB m).1

/-- Normalized generalized Chebyshev matrix polynomial operator
$$P_m(M, \widetilde{M}, \lambda_1) := f_m(1/\lambda_1)^{-1} F_m(\lambda_1^{-1} M,
\bar{\lambda}_1^{-1}\widetilde{M})$$
obtained by substituting $(M, \widetilde{M})$ for $(\lambda, \bar{\lambda})$ in Equation `(3.4)`
(`chebyacc.tex:282–291`). -/
noncomputable def genChebyshevMatrixPoly (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) (m : ℕ) :
    Matrix I I ℂ :=
  (chebyshevA2 m (1 / μ₁))⁻¹ •
    chebyshevA2MatrixSeq (μ₁⁻¹ • M) ((star μ₁)⁻¹ • Mtilde) m

/-- Definitional expansion of `genChebyshevMatrixPoly`. -/
theorem genChebyshevMatrixPoly_def (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) (m : ℕ) :
    genChebyshevMatrixPoly M Mtilde μ₁ m =
      (chebyshevA2 m (1 / μ₁))⁻¹ •
        chebyshevA2MatrixSeq (μ₁⁻¹ • M) ((star μ₁)⁻¹ • Mtilde) m := by
  rfl

/-- At $m = 0$, $P_0(M, \widetilde{M}, \lambda_1) = I$. -/
@[simp]
theorem genChebyshevMatrixPoly_zero (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) :
    genChebyshevMatrixPoly M Mtilde μ₁ 0 = 1 := by
  simp [genChebyshevMatrixPoly_def]

/-- At $m = 1$, for $\lambda_1 \ne 0$, $P_1(M, \widetilde{M}, \lambda_1) = M$. -/
@[simp]
theorem genChebyshevMatrixPoly_one (M Mtilde : Matrix I I ℂ) {μ₁ : ℂ} (hμ₁ : μ₁ ≠ 0) :
    genChebyshevMatrixPoly M Mtilde μ₁ 1 = M := by
  rw [genChebyshevMatrixPoly_def, chebyshevA2_one_left, chebyshevA2MatrixSeq_one, one_div,
    inv_inv, smul_smul, mul_inv_cancel₀ hμ₁, one_smul]

/-- Joint-eigenvector spectral theorem for `genChebyshevMatrixPoly` (`chebyacc.tex:280–282`): if
$M\mathbf{v} = \lambda\mathbf{v}$ and $\widetilde{M}\mathbf{v} = \bar{\lambda}\mathbf{v}$, then
$P_m(M, \widetilde{M}, \lambda_1)\mathbf{v} = p_m(\lambda)\mathbf{v}$. -/
theorem genChebyshevMatrixPoly_mulVec_eigenvector {M Mtilde : Matrix I I ℂ} {v : I → ℂ}
    {μ₁ μ : ℂ} (hv : M *ᵥ v = μ • v) (hv_tilde : Mtilde *ᵥ v = star μ • v) (m : ℕ) :
    genChebyshevMatrixPoly M Mtilde μ₁ m *ᵥ v = genChebyshevScalar μ₁ m μ • v := by
  have hA : (μ₁⁻¹ • M) *ᵥ v = (μ / μ₁) • v := by
    rw [smul_mulVec, hv, smul_smul, inv_mul_eq_div]
  have hB : ((star μ₁)⁻¹ • Mtilde) *ᵥ v = star (μ / μ₁) • v := by
    rw [smul_mulVec, hv_tilde, smul_smul, inv_mul_eq_div, star_div₀]
  rw [genChebyshevMatrixPoly_def, smul_mulVec,
    chebyshevA2MatrixSeq_mulVec_eigenvector hA hB m, smul_smul, ← chebyshevA2_def,
    genChebyshevScalar_def, div_eq_inv_mul (chebyshevA2 m (μ / μ₁))]

/-- The generalized Chebyshev semi-iterative error vector
$\eta^{(m)} := P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ (`chebyacc.tex:282–291`). -/
noncomputable def genChebyshevError (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) (e₀ : I → ℂ) (m : ℕ) :
    I → ℂ :=
  genChebyshevMatrixPoly M Mtilde μ₁ m *ᵥ e₀

/-- Definitional expansion of `genChebyshevError`. -/
theorem genChebyshevError_def (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) (e₀ : I → ℂ) (m : ℕ) :
    genChebyshevError M Mtilde μ₁ e₀ m = genChebyshevMatrixPoly M Mtilde μ₁ m *ᵥ e₀ := by
  rfl

/-- Equation `(1.7)` for the generalized Chebyshev polynomial $p_m$
(`chebyacc.tex:280–282`): when the initial error expands in joint eigenvectors as
$\epsilon^{(0)} = \sum_{j \in s} \alpha_j \mathbf{v}_j$ with $M\mathbf{v}_j = \lambda_j\mathbf{v}_j$
and $\widetilde{M}\mathbf{v}_j = \bar{\lambda}_j\mathbf{v}_j$,
$$\eta^{(m)} = P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)} =
\sum_{j \in s} (\alpha_j p_m(\lambda_j))\mathbf{v}_j.$$ -/
theorem genChebyshevError_eq_sum_eigenvectors {J : Type*} (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ)
    (e₀ : I → ℂ) (s : Finset J) (α μ : J → ℂ) (v : J → I → ℂ)
    (hv : ∀ j ∈ s, M *ᵥ v j = μ j • v j)
    (hv_tilde : ∀ j ∈ s, Mtilde *ᵥ v j = star (μ j) • v j)
    (he₀ : e₀ = ∑ j ∈ s, α j • v j) (m : ℕ) :
    genChebyshevError M Mtilde μ₁ e₀ m =
      ∑ j ∈ s, (α j * genChebyshevScalar μ₁ m (μ j)) • v j := by
  rw [genChebyshevError_def, he₀, mulVec_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mulVec_smul, genChebyshevMatrixPoly_mulVec_eigenvector (hv j hj) (hv_tilde j hj), smul_smul]

/-- Four-term matrix recurrence for $P_m(M, \widetilde{M}, \lambda_1)$ (`chebyacc.tex:282–287`):
for $m \ge 3$ and $0 < \|\lambda_1\| < 1$,
$$P_m = \frac{3 f_{m-1}(1/\lambda_1)}{\lambda_1 f_m(1/\lambda_1)} M P_{m-1} -
\frac{3 f_{m-2}(1/\lambda_1)}{\bar{\lambda}_1 f_m(1/\lambda_1)} \widetilde{M} P_{m-2} +
\frac{f_{m-3}(1/\lambda_1)}{f_m(1/\lambda_1)} P_{m-3}.$$ -/
theorem genChebyshevMatrixPoly_recurrence (M Mtilde : Matrix I I ℂ) {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {m : ℕ} (hm : 3 ≤ m) :
    genChebyshevMatrixPoly M Mtilde μ₁ m =
      genChebyshevCoeff1 μ₁ m • (M * genChebyshevMatrixPoly M Mtilde μ₁ (m - 1)) -
        genChebyshevCoeff2 μ₁ m • (Mtilde * genChebyshevMatrixPoly M Mtilde μ₁ (m - 2)) +
        genChebyshevCoeff3 μ₁ m • genChebyshevMatrixPoly M Mtilde μ₁ (m - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h0 : 3 + k = k + 3 := by omega
  have hfm1 : chebyshevA2 (k + 2) (1 / μ₁) ≠ 0 :=
    chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt (k + 2)
  have hfm2 : chebyshevA2 (k + 1) (1 / μ₁) ≠ 0 :=
    chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt (k + 1)
  have hfm3 : chebyshevA2 k (1 / μ₁) ≠ 0 :=
    chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt k
  rw [h0, genChebyshevCoeff1_def, genChebyshevCoeff2_def, genChebyshevCoeff3_def]
  simp only [Nat.add_sub_cancel, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega]
  rw [genChebyshevMatrixPoly_def, genChebyshevMatrixPoly_def, genChebyshevMatrixPoly_def,
    genChebyshevMatrixPoly_def, chebyshevA2MatrixSeq_add_three, smul_add, smul_sub]
  congr 1
  · congr 1
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        (chebyshevA2 (k + 3) (1 / μ₁))⁻¹ * 3 * μ₁⁻¹ =
            (3 / (μ₁ * chebyshevA2 (k + 3) (1 / μ₁))) * 1 := by ring
        _ = (3 / (μ₁ * chebyshevA2 (k + 3) (1 / μ₁))) *
              (chebyshevA2 (k + 2) (1 / μ₁) * (chebyshevA2 (k + 2) (1 / μ₁))⁻¹) := by
          rw [mul_inv_cancel₀ hfm1]
        _ = 3 * chebyshevA2 (k + 2) (1 / μ₁) / (μ₁ * chebyshevA2 (k + 3) (1 / μ₁)) *
              (chebyshevA2 (k + 2) (1 / μ₁))⁻¹ := by ring
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      calc
        (chebyshevA2 (k + 3) (1 / μ₁))⁻¹ * 3 * (star μ₁)⁻¹ =
            (3 / (star μ₁ * chebyshevA2 (k + 3) (1 / μ₁))) * 1 := by ring
        _ = (3 / (star μ₁ * chebyshevA2 (k + 3) (1 / μ₁))) *
              (chebyshevA2 (k + 1) (1 / μ₁) * (chebyshevA2 (k + 1) (1 / μ₁))⁻¹) := by
          rw [mul_inv_cancel₀ hfm2]
        _ = 3 * chebyshevA2 (k + 1) (1 / μ₁) / (star μ₁ * chebyshevA2 (k + 3) (1 / μ₁)) *
              (chebyshevA2 (k + 1) (1 / μ₁))⁻¹ := by ring
  · rw [smul_smul]
    congr 1
    calc
      (chebyshevA2 (k + 3) (1 / μ₁))⁻¹ =
          (chebyshevA2 (k + 3) (1 / μ₁))⁻¹ *
            (chebyshevA2 k (1 / μ₁) * (chebyshevA2 k (1 / μ₁))⁻¹) := by
        rw [mul_inv_cancel₀ hfm3, mul_one]
      _ = chebyshevA2 k (1 / μ₁) / chebyshevA2 (k + 3) (1 / μ₁) *
            (chebyshevA2 k (1 / μ₁))⁻¹ := by ring

/-- Unnumbered display (`chebyacc.tex:283–287`): for $m \ge 3$ and $0 < \|\lambda_1\| < 1$, the
error vector $\eta^{(m)} = P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ satisfies the four-term
recurrence
$$\eta^{(m)} = \frac{3 f_{m-1}(1/\lambda_1)}{\lambda_1 f_m(1/\lambda_1)} M\eta^{(m-1)} -
\frac{3 f_{m-2}(1/\lambda_1)}{\bar{\lambda}_1 f_m(1/\lambda_1)} \widetilde{M}\eta^{(m-2)} +
\frac{f_{m-3}(1/\lambda_1)}{f_m(1/\lambda_1)} \eta^{(m-3)}.$$ -/
theorem genChebyshevError_recurrence (M Mtilde : Matrix I I ℂ) {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) (e₀ : I → ℂ) {m : ℕ} (hm : 3 ≤ m) :
    genChebyshevError M Mtilde μ₁ e₀ m =
      genChebyshevCoeff1 μ₁ m • (M *ᵥ genChebyshevError M Mtilde μ₁ e₀ (m - 1)) -
        genChebyshevCoeff2 μ₁ m • (Mtilde *ᵥ genChebyshevError M Mtilde μ₁ e₀ (m - 2)) +
        genChebyshevCoeff3 μ₁ m • genChebyshevError M Mtilde μ₁ e₀ (m - 3) := by
  simp only [genChebyshevError_def]
  rw [genChebyshevMatrixPoly_recurrence M Mtilde hpos hlt hm, add_mulVec, sub_mulVec,
    smul_mulVec, smul_mulVec, smul_mulVec, mulVec_mulVec, mulVec_mulVec]

section OperatorNormBound

open scoped Matrix.Norms.Operator

/-- Unnumbered display (`chebyacc.tex:289–291`): operator-norm error bound
$\|\eta^{(m)}\| = \|P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}\| \le
\|P_m(M, \widetilde{M}, \lambda_1)\| \cdot \|\epsilon^{(0)}\|$ for all $m \ge 0$. -/
theorem norm_genChebyshevError_le (M Mtilde : Matrix I I ℂ) (μ₁ : ℂ) (e₀ : I → ℂ) (m : ℕ) :
    ‖genChebyshevError M Mtilde μ₁ e₀ m‖ =
      ‖genChebyshevMatrixPoly M Mtilde μ₁ m *ᵥ e₀‖ ∧
    ‖genChebyshevError M Mtilde μ₁ e₀ m‖ ≤
      ‖genChebyshevMatrixPoly M Mtilde μ₁ m‖ * ‖e₀‖ :=
  ⟨rfl, linfty_opNorm_mulVec (genChebyshevMatrixPoly M Mtilde μ₁ m) e₀⟩

end OperatorNormBound

/-- Under the standing Section 4 hypotheses (`chebyacc.tex:278–292`): $0 < \|\lambda_1\| < 1$, a
joint eigenbasis $\{\mathbf{v}_j\}_{j \in I}$ with $M\mathbf{v}_j = \lambda_j\mathbf{v}_j$ and
$\widetilde{M}\mathbf{v}_j = \bar{\lambda}_j\mathbf{v}_j$, and $\lambda_j / \lambda_1 \in \Delta$
for all $j \in I$, the generalized Chebyshev error vector
$\eta^{(m)} = P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}$ converges to $0$ as $m \to \infty$
for every initial error $\epsilon^{(0)}$. -/
theorem tendsto_genChebyshevError_zero {M Mtilde : Matrix I I ℂ} {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) (v : Module.Basis I ℂ (I → ℂ)) (μ : I → ℂ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j)
    (hv_tilde : ∀ j : I, Mtilde *ᵥ v j = star (μ j) • v j)
    (hΔ : ∀ j : I, μ j / μ₁ ∈ steinerDeltoid) (e₀ : I → ℂ) :
    Tendsto (fun m : ℕ ↦ genChebyshevError M Mtilde μ₁ e₀ m) atTop (nhds 0) := by
  have hcoord :
      Tendsto (fun m : ℕ ↦ fun j : I ↦ v.equivFun e₀ j * genChebyshevScalar μ₁ m (μ j))
        atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro j
    have hscalar :=
      tendsto_genChebyshevScalar_zero_of_div_mem_steinerDeltoid hpos hlt (hΔ j)
    simpa using hscalar.const_mul (v.equivFun e₀ j)
  have hcont : Continuous v.equivFun.symm.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional v.equivFun.symm.toLinearMap
  have hsum :
      Tendsto
        (fun m : ℕ ↦ v.equivFun.symm (fun j : I ↦ v.equivFun e₀ j * genChebyshevScalar μ₁ m (μ j)))
        atTop (nhds 0) := by
    have h0 : v.equivFun.symm 0 = 0 := map_zero _
    rw [← h0]
    exact (hcont.tendsto 0).comp hcoord
  refine hsum.congr fun m ↦ ?_
  rw [Module.Basis.equivFun_symm_apply]
  exact (genChebyshevError_eq_sum_eigenvectors M Mtilde μ₁ e₀ Finset.univ
    (v.equivFun e₀) μ v (fun j _ ↦ hv j) (fun j _ ↦ hv_tilde j)
    (v.sum_equivFun e₀).symm m).symm

end MatrixGeneralizedChebyshev

/-! ### Main Result: Generalized Chebyshev semi-iterative method
(Equation `(4.1)`, `chebyacc.tex:294–303`) -/

section MainMethod

variable {I : Type*} [Fintype I]

/-- Equation `(4.1)` (`\label{main}`, `chebyacc.tex:295–302`): the three-step generalized
Chebyshev semi-iterative sequence $\mathbf{y}^{(m)}$ initialized from
$\mathbf{y}^{(0)}, \mathbf{y}^{(1)}, \mathbf{y}^{(2)}$ and evolving for $m \ge 3$ by
$$\mathbf{y}^{(m)} = \frac{3 f_{m-1}(1/\lambda_1)}{\lambda_1 f_m(1/\lambda_1)}
(M\mathbf{y}^{(m-1)} + \mathbf{g}) -
\frac{3 f_{m-2}(1/\lambda_1)}{\bar{\lambda}_1 f_m(1/\lambda_1)}
(\widetilde{M}\mathbf{y}^{(m-2)} + \widetilde{\mathbf{g}}) +
\frac{f_{m-3}(1/\lambda_1)}{f_m(1/\lambda_1)}\mathbf{y}^{(m-3)}.$$ -/
noncomputable def genChebyshevAccelIter (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) : ℕ → I → ℂ
  | 0 => y₀
  | 1 => y₁
  | 2 => y₂
  | m + 3 =>
      genChebyshevCoeff1 μ₁ (m + 3) •
        (M *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 2) + g) -
      genChebyshevCoeff2 μ₁ (m + 3) •
        (Mtilde *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 1) + gtilde) +
      genChebyshevCoeff3 μ₁ (m + 3) •
        genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m

@[simp]
theorem genChebyshevAccelIter_zero (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ 0 = y₀ := by
  rfl

@[simp]
theorem genChebyshevAccelIter_one (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ 1 = y₁ := by
  rfl

@[simp]
theorem genChebyshevAccelIter_two (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ 2 = y₂ := by
  rfl

@[simp]
theorem genChebyshevAccelIter_add_three (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) (m : ℕ) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 3) =
      genChebyshevCoeff1 μ₁ (m + 3) •
        (M *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 2) + g) -
      genChebyshevCoeff2 μ₁ (m + 3) •
        (Mtilde *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 1) + gtilde) +
      genChebyshevCoeff3 μ₁ (m + 3) •
        genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m := by
  rfl

/-- Equation `(4.1)` (`\label{main}`, `chebyacc.tex:295–301`) indexed by $m \ge 3$. -/
theorem genChebyshevAccelIter_recurrence (μ₁ : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) {m : ℕ} (hm : 3 ≤ m) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m =
      genChebyshevCoeff1 μ₁ m •
        (M *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 1) + g) -
      genChebyshevCoeff2 μ₁ m •
        (Mtilde *ᵥ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 2) + gtilde) +
      genChebyshevCoeff3 μ₁ m •
        genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 3 + k - 1 = k + 2 := by omega
  have h2 : 3 + k - 2 = k + 1 := by omega
  have h3 : 3 + k - 3 = k := by omega
  have h0 : 3 + k = k + 3 := by omega
  rw [h1, h2, h3, h0, genChebyshevAccelIter_add_three]

/-- Error recurrence induced by Equation `(4.1)` (`chebyacc.tex:283–288, 294–301`): when
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$, $\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} =
\mathbf{x}$, and $0 < \|\lambda_1\| < 1$, the iterate error $\eta^{(m)} := \mathbf{x} -
\mathbf{y}^{(m)}$ satisfies the four-term recurrence of `chebyacc.tex:283–287` for all $m \ge 3$. -/
theorem genChebyshevAccelIter_error_recurrence {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {M Mtilde : Matrix I I ℂ} {g gtilde x : I → ℂ}
    (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (y₀ y₁ y₂ : I → ℂ) {m : ℕ} (hm : 3 ≤ m) :
    x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m =
      genChebyshevCoeff1 μ₁ m •
        (M *ᵥ (x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 1))) -
      genChebyshevCoeff2 μ₁ m •
        (Mtilde *ᵥ (x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 2))) +
      genChebyshevCoeff3 μ₁ m •
        (x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m - 3)) := by
  have hsum := genChebyshevCoeff_sum_eq_one hpos hlt hm
  have hx_decomp :
      x = genChebyshevCoeff1 μ₁ m • (M *ᵥ x + g) -
          genChebyshevCoeff2 μ₁ m • (Mtilde *ᵥ x + gtilde) +
          genChebyshevCoeff3 μ₁ m • x := by
    rw [hx, hx_tilde, ← sub_smul, ← add_smul, hsum, one_smul]
  rw [genChebyshevAccelIter_recurrence μ₁ M Mtilde g gtilde y₀ y₁ y₂ hm]
  conv_lhs => rw [hx_decomp]
  simp only [mulVec_sub, smul_sub, smul_add]
  abel

private lemma genChebyshevAccelIter_fixedPoint_triple {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {M Mtilde : Matrix I I ℂ} {g gtilde x : I → ℂ}
    (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x) :
    ∀ m : ℕ,
      genChebyshevAccelIter μ₁ M Mtilde g gtilde x x x m = x ∧
      genChebyshevAccelIter μ₁ M Mtilde g gtilde x x x (m + 1) = x ∧
      genChebyshevAccelIter μ₁ M Mtilde g gtilde x x x (m + 2) = x
  | 0 => ⟨rfl, rfl, rfl⟩
  | m + 1 => by
    obtain ⟨ih0, ih1, ih2⟩ := genChebyshevAccelIter_fixedPoint_triple hpos hlt hx hx_tilde m
    refine ⟨ih1, ih2, ?_⟩
    change genChebyshevAccelIter μ₁ M Mtilde g gtilde x x x (m + 3) = x
    have hm3 : 3 ≤ m + 3 := by omega
    rw [genChebyshevAccelIter_add_three, ih2, ih1, ih0, hx, hx_tilde, ← sub_smul, ← add_smul,
      genChebyshevCoeff_sum_eq_one hpos hlt hm3, one_smul]

/-- Fixed-point consistency of Equation `(4.1)`: if $\mathbf{y}^{(0)} = \mathbf{y}^{(1)} =
\mathbf{y}^{(2)} = \mathbf{x}$ where $M\mathbf{x} + \mathbf{g} = \mathbf{x}$ and
$\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} = \mathbf{x}$, and $0 < \|\lambda_1\| < 1$, then
$\mathbf{y}^{(m)} = \mathbf{x}$ for every $m \in \mathbb{N}$. -/
theorem genChebyshevAccelIter_fixedPoint {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {M Mtilde : Matrix I I ℂ} {g gtilde x : I → ℂ}
    (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x) (m : ℕ) :
    genChebyshevAccelIter μ₁ M Mtilde g gtilde x x x m = x :=
  (genChebyshevAccelIter_fixedPoint_triple hpos hlt hx hx_tilde m).1

private lemma sub_genChebyshevAccelIter_eq_triple [DecidableEq I] {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {M Mtilde : Matrix I I ℂ}
    {g gtilde x y₀ y₁ y₂ e₀ : I → ℂ}
    (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (hy₀ : x - y₀ = genChebyshevError M Mtilde μ₁ e₀ 0)
    (hy₁ : x - y₁ = genChebyshevError M Mtilde μ₁ e₀ 1)
    (hy₂ : x - y₂ = genChebyshevError M Mtilde μ₁ e₀ 2) :
    ∀ m : ℕ,
      x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m =
        genChebyshevError M Mtilde μ₁ e₀ m ∧
      x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 1) =
        genChebyshevError M Mtilde μ₁ e₀ (m + 1) ∧
      x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 2) =
        genChebyshevError M Mtilde μ₁ e₀ (m + 2)
  | 0 => ⟨hy₀, hy₁, hy₂⟩
  | m + 1 => by
    obtain ⟨ih0, ih1, ih2⟩ :=
      sub_genChebyshevAccelIter_eq_triple hpos hlt hx hx_tilde hy₀ hy₁ hy₂ m
    refine ⟨ih1, ih2, ?_⟩
    change x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ (m + 3) =
      genChebyshevError M Mtilde μ₁ e₀ (m + 3)
    have hm3 : 3 ≤ m + 3 := by omega
    rw [genChebyshevAccelIter_error_recurrence hpos hlt hx hx_tilde y₀ y₁ y₂ hm3,
      genChebyshevError_recurrence M Mtilde hpos hlt e₀ hm3]
    simp only [Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega, ih2, ih1, ih0]

/-- Main Result error representation (`chebyacc.tex:282–302`, Equation `(4.1)`): when
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$, $\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} =
\mathbf{x}$, $0 < \|\lambda_1\| < 1$, and the starting vectors $\mathbf{y}^{(0)}, \mathbf{y}^{(1)},
\mathbf{y}^{(2)}$ satisfy $\mathbf{x} - \mathbf{y}^{(j)} = P_j(M, \widetilde{M}, \lambda_1)
\epsilon^{(0)}$ for $j = 0, 1, 2$, every iterate $\mathbf{y}^{(m)}$ of `(4.1)` satisfies
$$\mathbf{x} - \mathbf{y}^{(m)} = P_m(M, \widetilde{M}, \lambda_1)\epsilon^{(0)}.$$ -/
theorem sub_genChebyshevAccelIter_eq_genChebyshevMatrixPoly_mulVec [DecidableEq I] {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {M Mtilde : Matrix I I ℂ}
    {g gtilde x y₀ y₁ y₂ e₀ : I → ℂ}
    (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (hy₀ : x - y₀ = genChebyshevError M Mtilde μ₁ e₀ 0)
    (hy₁ : x - y₁ = genChebyshevError M Mtilde μ₁ e₀ 1)
    (hy₂ : x - y₂ = genChebyshevError M Mtilde μ₁ e₀ 2) (m : ℕ) :
    x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m =
      genChebyshevMatrixPoly M Mtilde μ₁ m *ᵥ e₀ :=
  (sub_genChebyshevAccelIter_eq_triple hpos hlt hx hx_tilde hy₀ hy₁ hy₂ m).1

/-- For $\mathbf{y}^{(0)} = \mathbf{x}^{(0)}$ and $\mathbf{y}^{(1)} = \mathbf{x}^{(1)} =
M\mathbf{x}^{(0)} + \mathbf{g}$ (`chebyacc.tex:302`), the initial error conditions at $j = 0, 1$
hold automatically with $\epsilon^{(0)} = \mathbf{x} - \mathbf{x}^{(0)}$. -/
theorem stationaryIter_initial_genChebyshevError [DecidableEq I] {μ₁ : ℂ} (hμ₁ : μ₁ ≠ 0)
    {M Mtilde : Matrix I I ℂ} {g x : I → ℂ} (hx : M *ᵥ x + g = x) (x₀ : I → ℂ) :
    x - stationaryIter M g x₀ 0 =
      genChebyshevError M Mtilde μ₁ (stationaryError x M g x₀ 0) 0 ∧
    x - stationaryIter M g x₀ 1 =
      genChebyshevError M Mtilde μ₁ (stationaryError x M g x₀ 0) 1 := by
  refine ⟨?_, ?_⟩
  · simp [genChebyshevError_def, stationaryError_def]
  · rw [← stationaryError_def, stationaryError_succ hx, genChebyshevError_def,
      genChebyshevMatrixPoly_one M Mtilde hμ₁]

/-- Counterexample showing that at $m = 2$, the stationary choice
$\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$ (`chebyacc.tex:302`) does not satisfy
$\mathbf{x} - \mathbf{y}^{(2)} = P_2(M, \widetilde{M}, \lambda_1)(\mathbf{x} - \mathbf{x}^{(0)})$
in general: on $\mathbb{C}^1$ with $M = \widetilde{M} = [1/4]$, $\lambda_1 = 1/2$,
$\mathbf{x} = [1]$, $\mathbf{g} = [3/4]$, and $\mathbf{x}^{(0)} = [0]$, all Section 4 hypotheses
hold (including $\lambda / \lambda_1 = 1/2 \in \Delta$) yet
$\mathbf{x} - \mathbf{x}^{(2)} = [1/16] \ne [-1/32] =
P_2(M, \widetilde{M}, \lambda_1)(\mathbf{x} - \mathbf{x}^{(0)})$. -/
theorem printed_genChebyshev_m2_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 4 : ℂ)]
    let Mtilde : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 4 : ℂ)]
    let μ₁ : ℂ := 1 / 2
    let x : Fin 1 → ℂ := ![1]
    let g : Fin 1 → ℂ := ![3 / 4]
    let x₀ : Fin 1 → ℂ := ![0]
    M *ᵥ x + g = x ∧
    Mtilde = Mᴴ ∧
    0 < ‖μ₁‖ ∧ ‖μ₁‖ < 1 ∧
    ((1 / 4 : ℂ) / μ₁) ∈ steinerDeltoid ∧
    x - stationaryIter M g x₀ 2 ≠ genChebyshevError M Mtilde μ₁ (x - x₀) 2 := by
  dsimp only
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨?_, ?_, by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, ?_, ?_⟩
  · ext i
    fin_cases i
    simp
    norm_num
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · rw [mem_steinerDeltoid_iff_quartic_le_four]
    have hdiv : (1 / 4 : ℂ) / (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hdiv, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  · intro h
    have h0 := congr_fun h 0
    revert h0
    simp only [stationaryIter_succ, stationaryIter_zero, genChebyshevError_def,
      genChebyshevMatrixPoly_def, chebyshevA2_two, chebyshevA2MatrixSeq_two, Pi.sub_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.cons_val_zero, star_div₀, star_one, star_ofNat]
    norm_num

/-- Convergence of Equation `(4.1)` (`\label{main}`, `chebyacc.tex:294–302`) when
$\mathbf{x} - \mathbf{y}^{(j)} = P_j(M, \widetilde{M}, \lambda_1)(\mathbf{x} - \mathbf{x}^{(0)})$
for $j = 0, 1, 2$. -/
theorem tendsto_genChebyshevAccelIter [DecidableEq I] {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {M Mtilde : Matrix I I ℂ}
    {g gtilde x : I → ℂ} (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (v : Module.Basis I ℂ (I → ℂ)) (μ : I → ℂ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j)
    (hv_tilde : ∀ j : I, Mtilde *ᵥ v j = star (μ j) • v j)
    (hΔ : ∀ j : I, μ j / μ₁ ∈ steinerDeltoid)
    {y₀ y₁ y₂ x₀ : I → ℂ}
    (hy₀ : x - y₀ = genChebyshevError M Mtilde μ₁ (x - x₀) 0)
    (hy₁ : x - y₁ = genChebyshevError M Mtilde μ₁ (x - x₀) 1)
    (hy₂ : x - y₂ = genChebyshevError M Mtilde μ₁ (x - x₀) 2) :
    Tendsto (fun m : ℕ ↦ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m)
      atTop (nhds x) := by
  have herr :
      Tendsto (fun m : ℕ ↦ x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m)
        atTop (nhds 0) := by
    refine (tendsto_genChebyshevError_zero hpos hlt v μ hv hv_tilde hΔ (x - x₀)).congr fun m ↦ ?_
    exact (sub_genChebyshevAccelIter_eq_genChebyshevMatrixPoly_mulVec
      hpos hlt hx hx_tilde hy₀ hy₁ hy₂ m).symm
  have hsub := tendsto_const_nhds (x := x).sub herr
  simpa using hsub

private lemma steinerCubic_monic_and_natDegree (z : ℂ) :
    (steinerCubic z).Monic ∧ (steinerCubic z).natDegree = 3 := by
  have hc3 : (steinerCubic z).coeff 3 = 1 := by
    rw [steinerCubic_def]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hdeg : (steinerCubic z).natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (hc3 ▸ one_ne_zero))
    rw [steinerCubic_def]
    have hk3 : k ≠ 3 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk1 : 1 ≠ k := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one, hk3, hk2, hk1, hk0,
      ↓reduceIte, mul_zero, sub_zero, add_zero]
  have hmonic : (steinerCubic z).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc3]
  exact ⟨hmonic, hdeg⟩

private lemma cubic_eq_factors_iff {a b u₁ u₂ u₃ : ℂ} :
    Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1 =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) ↔
      u₁ + u₂ + u₃ = a ∧ u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = b ∧ u₁ * u₂ * u₃ = 1 := by
  have hexpand :
      (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) =
        Polynomial.X ^ 3 - Polynomial.C (u₁ + u₂ + u₃) * Polynomial.X ^ 2 +
          Polynomial.C (u₁ * u₂ + u₂ * u₃ + u₃ * u₁) * Polynomial.X -
          Polynomial.C (u₁ * u₂ * u₃) := by
    simp only [map_add, map_mul]
    ring
  rw [hexpand]
  constructor
  · intro h
    have hc2 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 2) h
    have hc1 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 1) h
    have hc0 := congr_arg (fun p : Polynomial ℂ ↦ p.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one,
      Polynomial.coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    exact ⟨by linear_combination hc2, hc1.symm, hc0.symm⟩
  · rintro ⟨rfl, rfl, h₃⟩
    rw [h₃, map_one]

private lemma exists_steinerCubic_factors_of_mem {z : ℂ} (hz : z ∈ steinerDeltoid) :
    ∃ u₁ u₂ u₃ : ℂ,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ‖u₃‖ = 1 ∧
      u₁ + u₂ + u₃ = 3 * z ∧ u₁ * u₂ + u₂ * u₃ + u₃ * u₁ = 3 * star z ∧ u₁ * u₂ * u₃ = 1 := by
  obtain ⟨hm, hd⟩ := steinerCubic_monic_and_natDegree z
  have hsp : (steinerCubic z).Splits := by
    simpa using IsAlgClosed.splits_domain (f := RingHom.id ℂ) (steinerCubic z)
  have hcard : (steinerCubic z).roots.card = 3 := by
    rw [Polynomial.splits_iff_card_roots.mp hsp, hd]
  obtain ⟨u₁, u₂, u₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hfac :
      steinerCubic z =
        (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) *
          (Polynomial.X - Polynomial.C u₃) := by
    have hprod := hsp.eq_prod_roots_of_monic hm
    rw [hroots] at hprod
    simpa [mul_assoc] using hprod
  have hu₁ : ‖u₁‖ = 1 :=
    mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hz u₁
      (by rw [Polynomial.IsRoot.def, hfac]; simp)
  have hu₂ : ‖u₂‖ = 1 :=
    mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hz u₂
      (by rw [Polynomial.IsRoot.def, hfac]; simp)
  have hu₃ : ‖u₃‖ = 1 :=
    mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hz u₃
      (by rw [Polynomial.IsRoot.def, hfac]; simp)
  obtain ⟨h1, h2, h3⟩ := cubic_eq_factors_iff.mp (steinerCubic_def z ▸ hfac)
  exact ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h1, h2, h3⟩

private lemma norm_recurrence_le_of_mem_steinerDeltoid {z : ℂ} (hz : z ∈ steinerDeltoid)
    {w : ℕ → ℂ}
    (hw : ∀ m : ℕ, w (m + 3) = 3 * z * w (m + 2) - 3 * star z * w (m + 1) + w m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖w m‖ ≤ C * ((m : ℝ) + 1) ^ 2 := by
  obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h1, h2, h3⟩ := exists_steinerCubic_factors_of_mem hz
  let d₁ : ℕ → ℂ := fun m ↦ w (m + 1) - u₁ * w m
  let d₂ : ℕ → ℂ := fun m ↦ d₁ (m + 1) - u₂ * d₁ m
  have hd₂_step : ∀ m : ℕ, d₂ (m + 1) = u₃ * d₂ m := by
    intro m
    have hwm := hw m
    dsimp [d₂, d₁]
    linear_combination hwm - w (m + 2) * h1 + w (m + 1) * h2 - w m * h3
  have hd₂_norm : ∀ m : ℕ, ‖d₂ m‖ = ‖d₂ 0‖ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [hd₂_step m, norm_mul, hu₃, one_mul, ih]
  have hd₁_norm : ∀ m : ℕ, ‖d₁ m‖ ≤ ‖d₁ 0‖ + (m : ℝ) * ‖d₂ 0‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : d₁ (m + 1) = u₂ * d₁ m + d₂ m := by dsimp [d₂]; ring
      calc
        ‖d₁ (m + 1)‖ = ‖u₂ * d₁ m + d₂ m‖ := by rw [hstep]
        _ ≤ ‖u₂ * d₁ m‖ + ‖d₂ m‖ := norm_add_le _ _
        _ = ‖d₁ m‖ + ‖d₂ 0‖ := by rw [norm_mul, hu₂, one_mul, hd₂_norm m]
        _ ≤ (‖d₁ 0‖ + (m : ℝ) * ‖d₂ 0‖) + ‖d₂ 0‖ := by linarith
        _ = ‖d₁ 0‖ + ((m + 1 : ℕ) : ℝ) * ‖d₂ 0‖ := by push_cast; ring
  have hw_norm : ∀ m : ℕ, ‖w m‖ ≤ ‖w 0‖ + (m : ℝ) * ‖d₁ 0‖ + (m : ℝ) ^ 2 * ‖d₂ 0‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : w (m + 1) = u₁ * w m + d₁ m := by dsimp [d₁]; ring
      have hd₁m := hd₁_norm m
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hle : (m : ℝ) ^ 2 + (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc
        ‖w (m + 1)‖ = ‖u₁ * w m + d₁ m‖ := by rw [hstep]
        _ ≤ ‖u₁ * w m‖ + ‖d₁ m‖ := norm_add_le _ _
        _ = ‖w m‖ + ‖d₁ m‖ := by rw [norm_mul, hu₁, one_mul]
        _ ≤ (‖w 0‖ + (m : ℝ) * ‖d₁ 0‖ + (m : ℝ) ^ 2 * ‖d₂ 0‖) +
              (‖d₁ 0‖ + (m : ℝ) * ‖d₂ 0‖) := by linarith
        _ = ‖w 0‖ + ((m + 1 : ℕ) : ℝ) * ‖d₁ 0‖ +
              ((m : ℝ) ^ 2 + (m : ℝ)) * ‖d₂ 0‖ := by push_cast; ring
        _ ≤ ‖w 0‖ + ((m + 1 : ℕ) : ℝ) * ‖d₁ 0‖ + ((m + 1 : ℕ) : ℝ) ^ 2 * ‖d₂ 0‖ := by
          gcongr
  let C : ℝ := ‖w 0‖ + ‖d₁ 0‖ + ‖d₂ 0‖
  refine ⟨C, by positivity, fun m ↦ ?_⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1_le : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hm2_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  calc
    ‖w m‖ ≤ 1 * ‖w 0‖ + (m : ℝ) * ‖d₁ 0‖ + (m : ℝ) ^ 2 * ‖d₂ 0‖ := by
      simpa using hw_norm m
    _ ≤ ((m : ℝ) + 1) ^ 2 * ‖w 0‖ + ((m : ℝ) + 1) ^ 2 * ‖d₁ 0‖ +
          ((m : ℝ) + 1) ^ 2 * ‖d₂ 0‖ := by gcongr
    _ = C * ((m : ℝ) + 1) ^ 2 := by dsimp [C]; ring

private lemma tendsto_recurrence_div_chebyshevA2_zero {μ₁ z : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) (hz : z ∈ steinerDeltoid) {w : ℕ → ℂ}
    (hw : ∀ m : ℕ, w (m + 3) = 3 * z * w (m + 2) - 3 * star z * w (m + 1) + w m) :
    Tendsto (fun m : ℕ ↦ w m / chebyshevA2 m (1 / μ₁)) atTop (nhds 0) := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_recurrence_le_of_mem_steinerDeltoid hz hw
  have hnot : 1 / μ₁ ∉ steinerDeltoid := inv_notMem_steinerDeltoid_of_norm_lt_one hpos hlt
  obtain ⟨r₁, r₃, hr₁_gt, hr₃_eq, hfac⟩ := exists_roots_steinerCubic_of_notMem_steinerDeltoid hnot
  obtain ⟨h1, h2, h3⟩ := cubic_eq_factors_iff.mp (steinerCubic_def (1 / μ₁) ▸ hfac)
  have hcheb_ge : ∀ m : ℕ, (‖r₁‖ ^ m - 2) / 3 ≤ ‖chebyshevA2 m (1 / μ₁)‖ := by
    intro m
    have hpow_sum : chebyshevA2 m (1 / μ₁) = (r₁ ^ m + (star r₁)⁻¹ ^ m + r₃ ^ m) / 3 := by
      rw [chebyshevA2_def]
      exact chebyshevA2Bivar_eq_power_sum m h1 h2 h3
    rw [hpow_sum, norm_div, Complex.norm_ofNat]
    have hr₂_le : ‖(star r₁)⁻¹ ^ m‖ ≤ 1 := by
      rw [norm_pow, norm_inv, norm_star]
      exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg r₁)) (inv_le_one_of_one_le₀ hr₁_gt.le)
    have hr₃_eq' : ‖r₃ ^ m‖ = 1 := by rw [norm_pow, hr₃_eq, one_pow]
    have hsum23 : ‖(star r₁)⁻¹ ^ m + r₃ ^ m‖ ≤ 2 := by
      linarith [norm_add_le ((star r₁)⁻¹ ^ m) (r₃ ^ m)]
    have hrev : ‖r₁‖ ^ m - ‖(star r₁)⁻¹ ^ m + r₃ ^ m‖ ≤ ‖r₁ ^ m + (star r₁)⁻¹ ^ m + r₃ ^ m‖ := by
      rw [add_assoc, ← norm_pow r₁ m]
      simpa only [norm_neg, sub_neg_eq_add] using
        norm_sub_norm_le (r₁ ^ m) (-((star r₁)⁻¹ ^ m + r₃ ^ m))
    linarith
  have hpow_top : Tendsto (fun m : ℕ ↦ ‖r₁‖ ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr₁_gt
  have hev_four : ∀ᶠ m : ℕ in atTop, 4 ≤ ‖r₁‖ ^ m := hpow_top.eventually_ge_atTop 4
  have hev_le :
      ∀ᶠ m : ℕ in atTop, ‖w m / chebyshevA2 m (1 / μ₁)‖ ≤
        (6 * C) * (((m : ℝ) + 1) ^ 2 / ‖r₁‖ ^ m) := by
    filter_upwards [hev_four] with m hm4
    have hden_ge : ‖r₁‖ ^ m / 6 ≤ ‖chebyshevA2 m (1 / μ₁)‖ := by linarith [hcheb_ge m]
    have hden_pos : 0 < ‖r₁‖ ^ m / 6 := by linarith
    rw [norm_div]
    calc
      ‖w m‖ / ‖chebyshevA2 m (1 / μ₁)‖
        ≤ (C * ((m : ℝ) + 1) ^ 2) / (‖r₁‖ ^ m / 6) :=
          div_le_div₀ (by positivity) (hC m) hden_pos hden_ge
      _ = (6 * C) * (((m : ℝ) + 1) ^ 2 / ‖r₁‖ ^ m) := by ring
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ‖r₁‖ ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hr₁_gt
  have hshift : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 / ‖r₁‖ ^ (m + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hbase
  have hr₁_ne : ‖r₁‖ ≠ 0 := (zero_lt_one.trans hr₁_gt).ne'
  have hmul :
      Tendsto (fun m : ℕ ↦ (6 * C * ‖r₁‖) * (((m + 1 : ℕ) : ℝ) ^ 2 / ‖r₁‖ ^ (m + 1)))
        atTop (nhds 0) := by
    simpa using hshift.const_mul (6 * C * ‖r₁‖)
  have hlim :
      Tendsto (fun m : ℕ ↦ (6 * C) * (((m : ℝ) + 1) ^ 2 / ‖r₁‖ ^ m)) atTop (nhds 0) := by
    refine hmul.congr fun m ↦ ?_
    push_cast
    rw [pow_succ]
    field_simp [hr₁_ne]
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun m ↦ norm_nonneg _) hev_le hlim

private lemma repr_sum_smul (v : Module.Basis I ℂ (I → ℂ)) (c : I → ℂ) (j : I) :
    (v.repr (∑ k : I, c k • v k)) j = c j := by
  classical
  simp [v.repr_self, Finsupp.single_apply]

/-- Unconditional convergence of Equation `(4.1)` (`\label{main}`, `chebyacc.tex:294–303`) for
arbitrary starting vectors $\mathbf{y}^{(0)}, \mathbf{y}^{(1)}, \mathbf{y}^{(2)}$: under the
standing Section 4 hypotheses ($M\mathbf{x} + \mathbf{g} = \mathbf{x}$,
$\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} = \mathbf{x}$, $0 < \|\lambda_1\| < 1$, joint
eigenbasis $\{\mathbf{v}_j\}_{j \in I}$ with $M\mathbf{v}_j = \lambda_j\mathbf{v}_j$ and
$\widetilde{M}\mathbf{v}_j = \bar{\lambda}_j\mathbf{v}_j$, and $\lambda_j / \lambda_1 \in \Delta$),
the iterate $\mathbf{y}^{(m)}$ converges to $\mathbf{x}$ as $m \to \infty$. -/
theorem tendsto_genChebyshevAccelIter_of_any_init {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {M Mtilde : Matrix I I ℂ}
    {g gtilde x : I → ℂ} (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (v : Module.Basis I ℂ (I → ℂ)) (μ : I → ℂ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j)
    (hv_tilde : ∀ j : I, Mtilde *ᵥ v j = star (μ j) • v j)
    (hΔ : ∀ j : I, μ j / μ₁ ∈ steinerDeltoid)
    (y₀ y₁ y₂ : I → ℂ) :
    Tendsto (fun m : ℕ ↦ genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m)
      atTop (nhds x) := by
  classical
  let η : ℕ → I → ℂ := fun m ↦ x - genChebyshevAccelIter μ₁ M Mtilde g gtilde y₀ y₁ y₂ m
  have hμ₁_ne : μ₁ ≠ 0 := norm_pos_iff.mp hpos
  have hstar_ne : star μ₁ ≠ 0 := star_ne_zero.mpr hμ₁_ne
  have hcoord : ∀ j : I, Tendsto (fun m : ℕ ↦ (v.repr (η m)) j) atTop (nhds 0) := by
    intro j
    let w : ℕ → ℂ := fun m ↦ chebyshevA2 m (1 / μ₁) * (v.repr (η m)) j
    have hw : ∀ m : ℕ,
        w (m + 3) = 3 * (μ j / μ₁) * w (m + 2) - 3 * star (μ j / μ₁) * w (m + 1) + w m := by
      intro m
      have hm3 : 3 ≤ m + 3 := by omega
      have hη := genChebyshevAccelIter_error_recurrence hpos hlt hx hx_tilde y₀ y₁ y₂ hm3
      change η (m + 3) =
        genChebyshevCoeff1 μ₁ (m + 3) • (M *ᵥ η (m + 2)) -
        genChebyshevCoeff2 μ₁ (m + 3) • (Mtilde *ᵥ η (m + 1)) +
        genChebyshevCoeff3 μ₁ (m + 3) • η m at hη
      have hM_coord : (v.repr (M *ᵥ η (m + 2))) j = μ j * (v.repr (η (m + 2))) j := by
        have hexp : M *ᵥ η (m + 2) = ∑ k : I, ((v.repr (η (m + 2))) k * μ k) • v k := by
          conv_lhs => rw [← v.sum_repr (η (m + 2)), mulVec_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mulVec_smul, hv k, smul_smul]
        rw [hexp, repr_sum_smul, mul_comm]
      have hMt_coord :
          (v.repr (Mtilde *ᵥ η (m + 1))) j = star (μ j) * (v.repr (η (m + 1))) j := by
        have hexp :
            Mtilde *ᵥ η (m + 1) = ∑ k : I, ((v.repr (η (m + 1))) k * star (μ k)) • v k := by
          conv_lhs => rw [← v.sum_repr (η (m + 1)), mulVec_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mulVec_smul, hv_tilde k, smul_smul]
        rw [hexp, repr_sum_smul, mul_comm]
      have hrec_coord :
          (v.repr (η (m + 3))) j =
            genChebyshevCoeff1 μ₁ (m + 3) * (μ j * (v.repr (η (m + 2))) j) -
            genChebyshevCoeff2 μ₁ (m + 3) * (star (μ j) * (v.repr (η (m + 1))) j) +
            genChebyshevCoeff3 μ₁ (m + 3) * (v.repr (η m)) j := by
        have hcongr := congr_arg (fun u : I → ℂ ↦ (v.repr u) j) hη
        simp only [map_add, map_sub, map_smul, Finsupp.coe_add, Finsupp.coe_sub,
          Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hM_coord, hMt_coord] at hcongr
        exact hcongr
      have hfm3 : chebyshevA2 (m + 3) (1 / μ₁) ≠ 0 :=
        chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt (m + 3)
      have hstar_div : (starRingEnd ℂ) (μ j / μ₁) = star (μ j) / star μ₁ :=
        map_div₀ (starRingEnd ℂ) (μ j) μ₁
      dsimp [w]
      rw [hstar_div, hrec_coord, genChebyshevCoeff1_def, genChebyshevCoeff2_def,
        genChebyshevCoeff3_def]
      simp only [Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega,
        show m + 3 - 2 = m + 1 by omega]
      field_simp [hfm3, hμ₁_ne, hstar_ne]
    have hdiv := tendsto_recurrence_div_chebyshevA2_zero hpos hlt (hΔ j) hw
    refine hdiv.congr fun m ↦ ?_
    have hfm : chebyshevA2 m (1 / μ₁) ≠ 0 :=
      chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt m
    dsimp [w]
    exact mul_div_cancel_left₀ _ hfm
  have hpi : Tendsto (fun m : ℕ ↦ fun j : I ↦ (v.repr (η m)) j) atTop (nhds 0) :=
    tendsto_pi_nhds.mpr hcoord
  have hcont : Continuous v.equivFun.symm.toLinearMap :=
    LinearMap.continuous_of_finiteDimensional v.equivFun.symm.toLinearMap
  have herr : Tendsto η atTop (nhds 0) := by
    have h0 : v.equivFun.symm 0 = 0 := map_zero _
    have hcomp :
        Tendsto (fun m : ℕ ↦ v.equivFun.symm (fun j : I ↦ (v.repr (η m)) j))
          atTop (nhds 0) := by
      rw [← h0]
      exact (hcont.tendsto 0).comp hpi
    refine hcomp.congr fun m ↦ ?_
    rw [Module.Basis.equivFun_symm_apply]
    exact v.sum_repr (η m)
  have hsub := tendsto_const_nhds (x := x).sub herr
  simpa [η] using hsub

/-- Convergence of Equation `(4.1)` (`\label{main}`, `chebyacc.tex:302`) with the stationary
initialization $\mathbf{y}^{(0)} = \mathbf{x}^{(0)}$, $\mathbf{y}^{(1)} = \mathbf{x}^{(1)}$,
$\mathbf{y}^{(2)} = \mathbf{x}^{(2)}$. -/
theorem tendsto_genChebyshevAccelIter_of_stationary_init {μ₁ : ℂ}
    (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) {M Mtilde : Matrix I I ℂ}
    {g gtilde x : I → ℂ} (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (v : Module.Basis I ℂ (I → ℂ)) (μ : I → ℂ)
    (hv : ∀ j : I, M *ᵥ v j = μ j • v j)
    (hv_tilde : ∀ j : I, Mtilde *ᵥ v j = star (μ j) • v j)
    (hΔ : ∀ j : I, μ j / μ₁ ∈ steinerDeltoid)
    (x₀ : I → ℂ) :
    Tendsto
      (fun m : ℕ ↦
        genChebyshevAccelIter μ₁ M Mtilde g gtilde
          x₀ (stationaryIter M g x₀ 1) (stationaryIter M g x₀ 2) m)
      atTop (nhds x) :=
  tendsto_genChebyshevAccelIter_of_any_init hpos hlt hx hx_tilde v μ hv hv_tilde hΔ
    x₀ (stationaryIter M g x₀ 1) (stationaryIter M g x₀ 2)

end MainMethod

end Papers.arxiv_2504_18465
