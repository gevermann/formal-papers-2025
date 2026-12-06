module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Lanier, Julien Béguinot, Olivier
   Rioul, "From Classical to Quantum: Explicit Classical Distributions Achieving Maximal Quantum
   $f$-Divergence", arXiv:2501.14340 (v1), https://arxiv.org/abs/2501.14340. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixPinching.Pinching
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.OperatorJensen
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Lagrange

/-!
# Simultaneous Diagonalization, Operator Convexity, and Similarity Functional Calculus

This module develops the matrix-analytic and functional-calculus prerequisites for the maximal
quantum $f$-divergence and its data processing inequality under standard Lean axioms:

1. **Simultaneous unitary diagonalization of commuting Hermitian matrices**: Any two commuting
   Hermitian matrices $A, B \in \mathbb{K}^{n \times n}$ over an `RCLike` scalar field share an
   orthonormal basis of eigenvectors in `EuclideanSpace 𝕜 n` with real eigenvalues, and are
   simultaneously diagonalized by a single unitary matrix $U$.
2. **Operator convexity and the finite Hansen–Pedersen inequality**: A real function
   $f : \mathbb{R} \to \mathbb{R}$ is operator convex when $A \mapsto f(A)$ is Loewner-convex on
   positive semidefinite complex matrices of every finite dimension. Using block-diagonal
   isometric compressions, we establish the finite Hansen–Pedersen inequality
   $$f\Bigl(\sum_i A_i^* X_i A_i\Bigr) \le \sum_i A_i^* f(X_i) A_i \qquad
   \Bigl(\sum_i A_i^* A_i = I,\; X_i \ge 0\Bigr),$$
   its specialization to positive operator-valued weights $\Lambda_i \ge 0$ with
   $\sum_i \Lambda_i = I$, and concrete operator convexity for affine functions, $x \mapsto x^2$,
   $x \mapsto x^2 - 1$, and $x \mapsto (x - 1)^2$.
3. **Trace cyclic identities and similarity functional calculus**: For any matrices $A, B, g, h$
   where $A$ commutes with $g$ and $h$, $\mathrm{tr}(g P(A B) h) = \mathrm{tr}(g P(B A) h)$ holds
   for every complex polynomial $P$. For positive definite $A$ and positive semidefinite $B$,
   defining the similarity-conjugated functional calculi
   $$S_L(f; A, B) = A^{1/2} f(A^{1/2} B A^{1/2}) A^{-1/2}, \qquad
   S_R(f; A, B) = A^{-1/2} f(A^{1/2} B A^{1/2}) A^{1/2},$$
   we show that $S_L(P; A, B) = P(A B)$ and $S_R(P; A, B) = P(B A)$ on real polynomials $P$, and
   establish the trace identities $\mathrm{tr}(g(A) S_L(f; A, B) h(A)) =
   \mathrm{tr}(g(A) S_R(f; A, B) h(A))$ and $\mathrm{tr}(A^{-1} S_L(x \varphi(x); A, B)) =
   \mathrm{tr}(B S_L(\varphi; A, B)) = \mathrm{tr}(B S_R(\varphi; A, B)) =
   \mathrm{tr}(B^{1/2} \varphi(B^{1/2} A B^{1/2}) B^{1/2})$ for arbitrary
   $f, g, h, \varphi : \mathbb{R} \to \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2501_14340.exists_orthonormalBasis_eigenvectors_of_commute`,
  `Papers.arxiv_2501_14340.exists_unitary_diagonal_of_commute`.
- `Papers.arxiv_2501_14340.IsOperatorConvex`,
  `Papers.arxiv_2501_14340.isOperatorConvex_iff_convexOn`,
  `Papers.arxiv_2501_14340.IsOperatorConvex.cfc_sum_le`,
  `Papers.arxiv_2501_14340.hansen_pedersen_operator_jensen`,
  `Papers.arxiv_2501_14340.lem_opconvex`.
- `Papers.arxiv_2501_14340.isOperatorConvex_affine`,
  `Papers.arxiv_2501_14340.isOperatorConvex_sq`,
  `Papers.arxiv_2501_14340.IsOperatorConvex.add`,
  `Papers.arxiv_2501_14340.isOperatorConvex_sq_sub_one`,
  `Papers.arxiv_2501_14340.isOperatorConvex_sub_one_sq`.
- `Papers.arxiv_2501_14340.trace_aeval_mul_comm_of_commute`,
  `Papers.arxiv_2501_14340.simCFCLeft`, `Papers.arxiv_2501_14340.simCFCRight`,
  `Papers.arxiv_2501_14340.simCFCLeft_polynomial`,
  `Papers.arxiv_2501_14340.simCFCRight_polynomial`,
  `Papers.arxiv_2501_14340.trace_cfc_mul_simCFCLeft_mul_cfc`,
  `Papers.arxiv_2501_14340.trace_inv_mul_simCFCLeft_mul_self`,
  `Papers.arxiv_2501_14340.trace_mul_simCFCLeft_eq_trace_mul_simCFCRight`,
  `Papers.arxiv_2501_14340.trace_mul_simCFCLeft_eq_trace_sqrt_mul_cfc_mul_sqrt`.

## Source correspondence

- Section I, Definition 2 (i): `exists_orthonormalBasis_eigenvectors_of_commute`,
  `exists_unitary_diagonal_of_commute`.
- Section II.B, Eqs. (18)–(19) (lines 348–362) and Appendix,
  Lemma 1 and Eqs. (57)–(59) (lines 795–823):
  `trace_aeval_mul_comm_of_commute`, `simCFCLeft`, `simCFCRight`, `simCFCLeft_polynomial`,
  `simCFCRight_polynomial`, `trace_cfc_mul_simCFCLeft_mul_cfc`,
  `trace_inv_mul_simCFCLeft_mul_self`, `trace_mul_simCFCLeft_eq_trace_mul_simCFCRight`,
  `trace_mul_simCFCLeft_eq_trace_sqrt_mul_cfc_mul_sqrt`.
- Section II.C, Eqs. (28)–(29) (lines 421–426) and Appendix,
  Lemma 2 and Eqs. (60)–(61) (lines 825–838): `IsOperatorConvex`, `isOperatorConvex_iff_convexOn`,
  `IsOperatorConvex.cfc_sum_le`, `hansen_pedersen_operator_jensen`, `lem_opconvex`.
- Section II.B.2 / Section III.A ($f(x) = x^2 - 1$ and $(x - 1)^2$):
  `isOperatorConvex_affine`, `isOperatorConvex_sq`, `isOperatorConvex_sq_sub_one`,
  `isOperatorConvex_sub_one_sq`.

## Formalization Notes

- Appendix Lemma 1 (`paper.tex:795–816`) is stated in the paper for arbitrary normal operators
  $A, B$ and arbitrary functions $f, g, h : \mathbb{C} \to \mathbb{C}$ by assuming $A B$ admits an
  orthonormal eigenbasis with nonnegative eigenvalues and satisfies $f(A B) = P(A B)$ for a
  Lagrange interpolant on its eigenvalues. This fails in general since the product of two normal
  (even Hermitian) matrices need not be normal, have nonnegative eigenvalues, or be diagonalizable
  (for instance, $A = \mathrm{diag}(1, -1)$ and $B = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1
  \end{smallmatrix}\bigr)$ are Hermitian, while $A B = \bigl(\begin{smallmatrix} 1 & 1 \\ -1 & -1
  \end{smallmatrix}\bigr)$ is nonzero and nilpotent with $(A B)^2 = 0$; see
  `Papers/arxiv_2501_14340/ErrataCounterexamples.lean`). Here we formalize both true versions used
  in the paper: the polynomial identity `trace_aeval_mul_comm_of_commute` for general matrices with
  $A$ commuting with $g$ and $h$, and the functional-calculus identities for `simCFCLeft` and
  `simCFCRight` when $A > 0$ and $B \ge 0$.
-/

public section

namespace Papers.arxiv_2501_14340

open scoped ComplexOrder MatrixOrder Matrix Polynomial

/-! ### Simultaneous Unitary Diagonalization of Commuting Hermitian Matrices -/

section SimultaneousDiagonalization

private lemma mem_spectrum_real_of_toEuclideanLin_eq_smul
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {r : ℝ} {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0)
    (hvec : A.toEuclideanLin v = (r : 𝕜) • v) :
    r ∈ spectrum ℝ A := by
  by_contra hr
  rw [spectrum.mem_iff, not_not] at hr
  obtain ⟨M, hM⟩ := hr.exists_left_inv
  set D : Matrix n n 𝕜 := algebraMap ℝ (Matrix n n 𝕜) r - A
  have hDv : D.toEuclideanLin v = 0 := by
    have halg : (algebraMap ℝ (Matrix n n 𝕜) r).toEuclideanLin v = (r : 𝕜) • v := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply]
    simp only [D, map_sub, LinearMap.sub_apply, halg, hvec, sub_self]
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix n n 𝕜).toEuclideanLin v := by
        ext i
        simp [Matrix.toEuclideanLin]
      _ = (M * D).toEuclideanLin v := by rw [hM]
      _ = M.toEuclideanLin (D.toEuclideanLin v) := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = 0 := by rw [hDv, map_zero]
  exact hv hv0

/-- Any two commuting Hermitian matrices over an `RCLike` scalar field share a common
orthonormal basis of eigenvectors in `EuclideanSpace 𝕜 n` with real eigenvalues. -/
theorem exists_orthonormalBasis_eigenvectors_of_commute
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcomm : Commute A B) :
    ∃ (u : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (a b : n → ℝ),
      (∀ i, A.toEuclideanLin (u i) = (a i : 𝕜) • u i) ∧
      (∀ i, B.toEuclideanLin (u i) = (b i : 𝕜) • u i) := by
  classical
  let SA : Finset ℝ := A.finite_real_spectrum.toFinset
  let SB : Finset ℝ := B.finite_real_spectrum.toFinset
  let bad : Finset ℝ :=
    (SA ×ˢ SA ×ˢ SB ×ˢ SB).image fun q ↦ -(q.1 - q.2.1) / (q.2.2.1 - q.2.2.2)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := Infinite.exists_notMem_finset bad
  have ht_inj : ∀ {l₁ l₂ m₁ m₂ : ℝ},
      l₁ ∈ spectrum ℝ A → l₂ ∈ spectrum ℝ A →
      m₁ ∈ spectrum ℝ B → m₂ ∈ spectrum ℝ B →
      l₁ + t * m₁ = l₂ + t * m₂ → l₁ = l₂ ∧ m₁ = m₂ := by
    intro l₁ l₂ m₁ m₂ hl₁ hl₂ hm₁ hm₂ heq
    by_cases hm : m₁ = m₂
    · subst hm
      exact ⟨add_right_cancel heq, rfl⟩
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(l₁, l₂, m₁, m₂), ?_, ?_⟩
      · simp [SA, SB, hl₁, hl₂, hm₁, hm₂]
      · have hne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
        field_simp
        linarith
  set C : Matrix n n 𝕜 := A + t • B
  have hC : C.IsHermitian :=
    hA.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hB.eq])
  have hCB : Commute C B := Commute.add_left hcomm (Commute.smul_left (Commute.refl B) t)
  let u : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) := hC.eigenvectorBasis
  let γ : n → ℝ := hC.eigenvalues
  let w : n → ℝ → EuclideanSpace 𝕜 n := fun i μ ↦
    (PaperLib.Matrix.eigenspaceProj B μ).toEuclideanLin (u i)
  have hw_sum : ∀ i, ∑ μ ∈ SB, w i μ = u i := by
    intro i
    have hsumP : ∑ μ ∈ SB, PaperLib.Matrix.eigenspaceProj B μ = 1 :=
      PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hB (by simp [SB])
    ext j
    simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_sum,
      Finset.sum_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hrow : ∀ k, (∑ c ∈ SB, PaperLib.Matrix.eigenspaceProj B c j k * (u i).ofLp k) =
        (1 : Matrix n n 𝕜) j k * (u i).ofLp k := fun k ↦ by
      rw [← Finset.sum_mul, ← Matrix.sum_apply, hsumP]
    simp [hrow, Matrix.one_apply]
  have hBw : ∀ i μ, B.toEuclideanLin (w i μ) = (μ : 𝕜) • w i μ := by
    intro i μ
    have hmul : (B * PaperLib.Matrix.eigenspaceProj B μ).toEuclideanLin (u i) =
        B.toEuclideanLin (w i μ) := by
      simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hmul, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hB μ, map_smul,
      LinearMap.smul_apply]
  have hCw : ∀ i μ, C.toEuclideanLin (w i μ) = (γ i : 𝕜) • w i μ := by
    intro i μ
    have hcommP : C * PaperLib.Matrix.eigenspaceProj B μ =
        PaperLib.Matrix.eigenspaceProj B μ * C :=
      (PaperLib.Matrix.commute_eigenspaceProj_of_commute hCB.symm μ).symm.eq
    have hCu : C.toEuclideanLin (u i) = (γ i : 𝕜) • u i := by
      ext j
      have hm := congr_fun (hC.mulVec_eigenvectorBasis i) j
      simpa [u, γ, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        RCLike.real_smul_eq_coe_smul] using hm
    calc
      C.toEuclideanLin (w i μ) =
          (C * PaperLib.Matrix.eigenspaceProj B μ).toEuclideanLin (u i) := by
        simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (PaperLib.Matrix.eigenspaceProj B μ * C).toEuclideanLin (u i) := by rw [hcommP]
      _ = (PaperLib.Matrix.eigenspaceProj B μ).toEuclideanLin (C.toEuclideanLin (u i)) := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (PaperLib.Matrix.eigenspaceProj B μ).toEuclideanLin ((γ i : 𝕜) • u i) := by rw [hCu]
      _ = (γ i : 𝕜) • w i μ := by rw [map_smul]
  have hAw : ∀ i μ, A.toEuclideanLin (w i μ) = ((γ i - t * μ : ℝ) : 𝕜) • w i μ := by
    intro i μ
    have hexpand : C.toEuclideanLin (w i μ) =
        A.toEuclideanLin (w i μ) + (t : 𝕜) • B.toEuclideanLin (w i μ) := by
      have htB : (t • B : Matrix n n 𝕜) = (t : 𝕜) • B :=
        RCLike.real_smul_eq_coe_smul (K := 𝕜) t B
      simp only [C, htB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hCw i μ, hBw i μ, smul_smul] at hexpand
    calc
      A.toEuclideanLin (w i μ) =
          (γ i : 𝕜) • w i μ - ((t : 𝕜) * (μ : 𝕜)) • w i μ :=
        eq_sub_of_add_eq hexpand.symm
      _ = ((γ i - t * μ : ℝ) : 𝕜) • w i μ := by
        push_cast
        rw [← sub_smul]
  have hw_spec : ∀ i μ, w i μ ≠ 0 → μ ∈ spectrum ℝ B ∧ γ i - t * μ ∈ spectrum ℝ A := by
    intro i μ hw_ne
    refine ⟨?_, ?_⟩
    · by_contra hnot
      exact hw_ne (by simp [w, PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hnot])
    · exact mem_spectrum_real_of_toEuclideanLin_eq_smul hw_ne (hAw i μ)
  have hex : ∀ i, ∃ μ₀ : ℝ, u i = w i μ₀ := by
    intro i
    have hui_ne : u i ≠ 0 := u.orthonormal.ne_zero i
    obtain ⟨μ₀, hμ₀_mem, hμ₀_ne⟩ : ∃ μ₀ ∈ SB, w i μ₀ ≠ 0 := by
      by_contra! hall
      exact hui_ne ((hw_sum i).symm.trans (Finset.sum_eq_zero hall))
    refine ⟨μ₀, (hw_sum i).symm.trans (Finset.sum_eq_single μ₀ ?_ ?_)⟩
    · intro μ _ hμ_ne
      by_contra hw_ne
      have h1 := hw_spec i μ hw_ne
      have h2 := hw_spec i μ₀ hμ₀_ne
      have heq : (γ i - t * μ) + t * μ = (γ i - t * μ₀) + t * μ₀ := by ring
      exact hμ_ne (ht_inj h1.2 h2.2 h1.1 h2.1 heq).2
    · intro hnot
      exact False.elim (hnot hμ₀_mem)
  let b : n → ℝ := fun i ↦ (hex i).choose
  let a : n → ℝ := fun i ↦ γ i - t * b i
  have hb_eq : ∀ i, u i = w i (b i) := fun i ↦ (hex i).choose_spec
  refine ⟨u, a, b, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hb_eq i, hAw i (b i)]
  · rw [hb_eq i, hBw i (b i)]

private lemma eq_unitary_mul_diagonal_mul_conjTranspose
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {u : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    {U : Matrix n n 𝕜}
    (hU_def : U = (EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix u.toBasis)
    (hUU₁ : Uᴴ * U = 1) (hUU₂ : U * Uᴴ = 1)
    {M : Matrix n n 𝕜} {d : n → ℝ}
    (hd : ∀ j, M.toEuclideanLin (u j) = (d j : 𝕜) • u j) :
    M = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ := by
  have hU_col : ∀ j : n, U *ᵥ Pi.single j 1 = (u j).ofLp := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one, hU_def]
    rfl
  have hU_star_col : ∀ j : n, Uᴴ *ᵥ (u j).ofLp = Pi.single j 1 := by
    intro j
    rw [← hU_col j, Matrix.mulVec_mulVec, hUU₁, Matrix.one_mulVec]
  have hM_mulVec : ∀ j : n, M *ᵥ (u j).ofLp = (d j : 𝕜) • (u j).ofLp := by
    intro j
    have h := congrArg WithLp.ofLp (hd j)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
  have hdiag : Uᴴ * M * U = Matrix.diagonal (RCLike.ofReal ∘ d) := by
    ext i j
    have hcol : (Uᴴ * M * U) *ᵥ Pi.single j 1 =
        Matrix.diagonal (RCLike.ofReal ∘ d) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hU_col j, ← Matrix.mulVec_mulVec,
        hM_mulVec j, Matrix.mulVec_smul, hU_star_col j, Matrix.diagonal_mulVec_single]
      ext k
      by_cases hk : k = j <;> simp [hk]
    have hi := congr_fun hcol i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hi
  calc
    M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUU₂]
    _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ := by rw [hdiag]

/-- Any two commuting Hermitian matrices over an `RCLike` scalar field are simultaneously
diagonalized by a single unitary matrix with real diagonal entries. -/
theorem exists_unitary_diagonal_of_commute
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcomm : Commute A B) :
    ∃ (U : Matrix n n 𝕜) (a b : n → ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      A = U * Matrix.diagonal (RCLike.ofReal ∘ a) * Uᴴ ∧
      B = U * Matrix.diagonal (RCLike.ofReal ∘ b) * Uᴴ := by
  obtain ⟨u, a, b, ha, hb⟩ := exists_orthonormalBasis_eigenvectors_of_commute hA hB hcomm
  let U : Matrix n n 𝕜 := (EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix u.toBasis
  have hU : U ∈ Matrix.unitaryGroup n 𝕜 :=
    (EuclideanSpace.basisFun n 𝕜).toMatrix_orthonormalBasis_mem_unitary u
  have hUU₁ : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU₂ : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨U, a, b, ⟨hUU₁, hUU₂⟩, ?_, ?_⟩
  · exact eq_unitary_mul_diagonal_mul_conjTranspose rfl hUU₁ hUU₂ ha
  · exact eq_unitary_mul_diagonal_mul_conjTranspose rfl hUU₁ hUU₂ hb

end SimultaneousDiagonalization

/-! ### Operator Convexity and Finite Hansen–Pedersen Inequality -/

section OperatorConvexity

/-- A real-valued function $f : \mathbb{R} \to \mathbb{R}$ is operator convex if the continuous
functional calculus $A \mapsto f(A)$ is convex with respect to the Loewner order on positive
semidefinite complex matrices of every finite dimension. -/
def IsOperatorConvex (f : ℝ → ℝ) : Prop :=
  ∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ),
    A.PosSemidef → B.PosSemidef → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B

/-- Operator convexity of $f$ is equivalent to convexity of $A \mapsto f(A)$ on the cone of
positive semidefinite matrices in every finite dimension. -/
theorem isOperatorConvex_iff_convexOn.{u} (f : ℝ → ℝ) :
    IsOperatorConvex.{u} f ↔
      ∀ {n : Type u} [Fintype n] [DecidableEq n],
        ConvexOn ℝ {A : Matrix n n ℂ | A.PosSemidef} (cfc f) := by
  refine ⟨fun hf n _ _ ↦ ⟨?_, ?_⟩, fun h n _ _ A B hA hB a b ha hb hab ↦ ?_⟩
  · intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  · intro A hA B hB a b ha hb hab
    exact hf A B hA hB a b ha hb hab
  · exact (h (n := n)).2 hA hB ha hb hab

private lemma cfc_sum_le_finset.{u, v} {ι : Type u} {n : Type v} [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : IsOperatorConvex.{v} f) (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {X : ι → Matrix n n ℂ} (hX : ∀ i ∈ s, (X i).PosSemidef) :
    cfc f (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i • cfc f (X i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hw_sum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hXa : (X a).PosSemidef := hX a (Finset.mem_insert_self a s)
    have hXs : ∀ i ∈ s, (X i).PosSemidef := fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    set W : ℝ := ∑ i ∈ s, w i
    have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hws
    rcases eq_or_lt_of_le hW_nonneg with hW0 | hW_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws).mp hW0.symm
      have hwa1 : w a = 1 := by linarith [hW0]
      have hsumX : ∑ i ∈ insert a s, w i • X i = X a := by
        rw [Finset.sum_insert ha, hwa1, one_smul,
          Finset.sum_eq_zero (fun i hi ↦ by simp [hw_zero i hi]), add_zero]
      have hsumF : ∑ i ∈ insert a s, w i • cfc f (X i) = cfc f (X a) := by
        rw [Finset.sum_insert ha, hwa1, one_smul,
          Finset.sum_eq_zero (fun i hi ↦ by simp [hw_zero i hi]), add_zero]
      rw [hsumX, hsumF]
    · let w' : ι → ℝ := fun i ↦ w i / W
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦ div_nonneg (hws i hi) hW_nonneg
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hW_pos.ne'
      let Y : Matrix n n ℂ := ∑ i ∈ s, w' i • X i
      have hY : Y.PosSemidef :=
        Matrix.posSemidef_sum s fun i hi ↦ (hXs i hi).smul (hw' i hi)
      have hWY : W • Y = ∑ i ∈ s, w i • X i := by
        simp only [Y, Finset.smul_sum, smul_smul, w']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_cancel₀ _ hW_pos.ne']
      have hWF : W • (∑ i ∈ s, w' i • cfc f (X i)) = ∑ i ∈ s, w i • cfc f (X i) := by
        simp only [Finset.smul_sum, smul_smul, w']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_cancel₀ _ hW_pos.ne']
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hWY]
      calc
        cfc f (w a • X a + W • Y) ≤ w a • cfc f (X a) + W • cfc f Y :=
          hf (X a) Y hXa hY (w a) W hwa hW_nonneg hw_sum
        _ ≤ w a • cfc f (X a) + W • (∑ i ∈ s, w' i • cfc f (X i)) := by
          refine add_le_add_right ?_ _
          have hih := Matrix.le_iff.mp (ih hw' hw'_sum hXs)
          exact Matrix.le_iff.mpr (by simpa [smul_sub] using hih.smul hW_nonneg)
        _ = w a • cfc f (X a) + ∑ i ∈ s, w i • cfc f (X i) := by rw [hWF]

/-- Finite-sum Jensen inequality for an operator convex function: if $w_i \ge 0$ with
$\sum_i w_i = 1$ and $X_i \ge 0$, then $f(\sum_i w_i X_i) \le \sum_i w_i f(X_i)$. -/
theorem IsOperatorConvex.cfc_sum_le.{u, v} {ι : Type u} {n : Type v}
    [Fintype ι] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : IsOperatorConvex.{v} f) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).PosSemidef) :
    cfc f (∑ i, w i • X i) ≤ ∑ i, w i • cfc f (X i) :=
  cfc_sum_le_finset hf Finset.univ (fun i _ ↦ hw i) hw_sum (fun i _ ↦ hX i)

private lemma cfc_blockDiagonal {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] (f : ℝ → ℝ) (X : ι → Matrix n n ℂ)
    (hX : ∀ i, (X i).IsHermitian) :
    cfc f (Matrix.blockDiagonal X) = Matrix.blockDiagonal (fun i ↦ cfc f (X i)) := by
  classical
  have hB : (Matrix.blockDiagonal X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun i ↦ (hX i).eq)
  let s : Finset ℝ := Finset.univ.biUnion fun i ↦ (X i).finite_real_spectrum.toFinset
  have hspec_sub : spectrum ℝ (Matrix.blockDiagonal X) ⊆ ↑s := by
    intro r hr
    by_contra hnot
    have hunit : ∀ i : ι, IsUnit (algebraMap ℝ (Matrix n n ℂ) r - X i) := by
      intro i
      rw [← spectrum.notMem_iff]
      intro hri
      apply hnot
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, (X i).finite_real_spectrum.mem_toFinset.mpr hri⟩
    let M : ι → Matrix n n ℂ := fun i ↦ algebraMap ℝ (Matrix n n ℂ) r - X i
    let Y : ι → Matrix n n ℂ := fun i ↦ ↑(hunit i).unit⁻¹
    have hMY : Matrix.blockDiagonal M * Matrix.blockDiagonal Y = 1 := by
      rw [← Matrix.blockDiagonal_mul]
      have h1 : (fun i ↦ M i * Y i) = (1 : ι → Matrix n n ℂ) := by
        ext i : 1
        exact (hunit i).mul_val_inv
      rw [h1, Matrix.blockDiagonal_one]
    have hYM : Matrix.blockDiagonal Y * Matrix.blockDiagonal M = 1 := by
      rw [← Matrix.blockDiagonal_mul]
      have h1 : (fun i ↦ Y i * M i) = (1 : ι → Matrix n n ℂ) := by
        ext i : 1
        exact (hunit i).val_inv_mul
      rw [h1, Matrix.blockDiagonal_one]
    have hM_eq : Matrix.blockDiagonal M =
        algebraMap ℝ (Matrix (n × ι) (n × ι) ℂ) r - Matrix.blockDiagonal X := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      simp only [M, Matrix.blockDiagonal_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i₁ = i₂
      · subst hi
        simp
      · simp [hi]
    rw [spectrum.mem_iff, ← hM_eq] at hr
    exact hr ⟨⟨Matrix.blockDiagonal M, Matrix.blockDiagonal Y, hMY, hYM⟩, rfl⟩
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfcB : cfc f (Matrix.blockDiagonal X) = Polynomial.aeval (Matrix.blockDiagonal X) q := by
    rw [← cfc_polynomial q (Matrix.blockDiagonal X) hB.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (hspec_sub ht)).symm
  have hcfcX : ∀ i, cfc f (X i) = Polynomial.aeval (X i) q := by
    intro i
    rw [← cfc_polynomial q (X i) (hX i).isSelfAdjoint]
    refine cfc_congr fun t ht ↦ (hq t ?_).symm
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, Set.Finite.mem_toFinset, true_and]
    exact ⟨i, ht⟩
  have haeval : Polynomial.aeval (Matrix.blockDiagonal X) q =
      Matrix.blockDiagonal (fun i ↦ Polynomial.aeval (X i) q) := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, hp₁, hp₂, ← Matrix.blockDiagonal_add]
      congr 1
      ext i : 1
      exact (map_add _ p₁ p₂).symm
    | monomial k c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, ← Matrix.blockDiagonal_pow,
        ← Matrix.blockDiagonal_smul]
      congr 1
      ext i : 1
      simp [Polynomial.aeval_monomial, ← Algebra.smul_def]
  rw [hcfcB, haeval]
  congr 1
  ext i : 1
  exact (hcfcX i).symm

/-- Finite Hansen–Pedersen operator Jensen inequality: for an operator convex function $f$,
positive semidefinite matrices $X_i \ge 0$, and matrices $A_i$ satisfying $\sum_i A_i^* A_i = I$,
one has $f(\sum_i A_i^* X_i A_i) \le \sum_i A_i^* f(X_i) A_i$. -/
theorem hansen_pedersen_operator_jensen.{u, v}
    {ι : Type u} {n : Type v} [Fintype ι] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {X : ι → Matrix n n ℂ} (hX : ∀ i, (X i).PosSemidef)
    {A : ι → Matrix n n ℂ} (hA : ∑ i, (A i)ᴴ * A i = 1) :
    cfc f (∑ i, (A i)ᴴ * X i * A i) ≤ ∑ i, (A i)ᴴ * cfc f (X i) * A i := by
  classical
  let V : Matrix (n × ι) n ℂ := Matrix.of fun p c ↦ A p.2 p.1 c
  have hV : Vᴴ * V = 1 := by
    ext c₁ c₂
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type_right]
    rw [← hA, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply]
  have hV_conj : ∀ M : ι → Matrix n n ℂ,
      Vᴴ * Matrix.blockDiagonal M * V = ∑ i, (A i)ᴴ * M i * A i := by
    intro M
    ext c₁ c₂
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.blockDiagonal_apply, Fintype.sum_prod_type_right]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [Finset.sum_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · simp [mul_assoc]
    · intro i₁ _ hi
      exact Finset.sum_eq_zero fun r₁ _ ↦ by simp [hi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  let Xblk : Matrix (n × ι) (n × ι) ℂ := Matrix.blockDiagonal X
  have hXblk_herm : Xblk.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun i ↦ (hX i).isHermitian.eq)
  have hXblk_psd : Xblk.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hXblk_herm, fun v ↦ ?_⟩
    let vi : ι → n → ℂ := fun i r ↦ v (r, i)
    let term : ι → ℂ := fun i ↦ star (vi i) ⬝ᵥ (X i *ᵥ vi i)
    have hquad : star v ⬝ᵥ (Xblk *ᵥ v) = ∑ i : ι, term i := by
      simp only [Xblk, term, vi, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type_right, Pi.star_apply]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro i₁ _ hi
        split_ifs with h
        · exact False.elim (hi h.symm)
        · simp
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ (hX i).dotProduct_mulVec_nonneg (vi i)
  let S : Set (Matrix (n × ι) (n × ι) ℂ) := {B | B.PosSemidef}
  have hconc : ConcaveOn ℝ S (cfc (-f)) := by
    refine ⟨fun B₁ hB₁ B₂ hB₂ a b ha hb _ ↦ (hB₁.smul ha).add (hB₂.smul hb), ?_⟩
    intro B₁ hB₁ B₂ hB₂ a b ha hb hab
    have hneg : ∀ B : Matrix (n × ι) (n × ι) ℂ, cfc (-f) B = -cfc f B :=
      fun B ↦ cfc_neg f B
    rw [hneg (a • B₁ + b • B₂), hneg B₁, hneg B₂]
    have hstep := hf B₁ B₂ hB₁ hB₂ a b ha hb hab
    rw [smul_neg, smul_neg, ← neg_add]
    exact neg_le_neg hstep
  have hS_unit : ∀ B ∈ S, ∀ U ∈ unitary (Matrix (n × ι) (n × ι) ℂ),
      U * B * star U ∈ S := by
    intro B hB U _
    have h := hB.conjTranspose_mul_mul_same (star U)
    simpa only [S, Set.mem_ofPred_eq, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  have hjensen := Matrix.conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul
    hconc hS_unit hXblk_psd hXblk_herm hV
  have hneg_blk : cfc (-f) Xblk = -cfc f Xblk := cfc_neg f Xblk
  have hneg_sum : cfc (-f) (Vᴴ * Xblk * V) = -cfc f (Vᴴ * Xblk * V) :=
    cfc_neg f (Vᴴ * Xblk * V)
  rw [hneg_blk, hneg_sum, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff] at hjensen
  change cfc f (Vᴴ * Matrix.blockDiagonal X * V) ≤
    Vᴴ * cfc f (Matrix.blockDiagonal X) * V at hjensen
  rw [hV_conj X, cfc_blockDiagonal f X (fun i ↦ (hX i).isHermitian),
    hV_conj (fun i ↦ cfc f (X i))] at hjensen
  exact hjensen

/-- Operator Jensen inequality for positive operator-valued weights: for an operator convex
function $f$, nonnegative reals $x_i \ge 0$, and positive semidefinite matrices $\Lambda_i \ge 0$
with $\sum_i \Lambda_i = I$, one has $f(\sum_i x_i \Lambda_i) \le \sum_i f(x_i) \Lambda_i$. -/
theorem lem_opconvex.{u, v}
    {ι : Type u} {n : Type v} [Fintype ι] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : IsOperatorConvex.{max u v} f)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {Λ : ι → Matrix n n ℂ} (hΛ : ∀ i, (Λ i).PosSemidef) (hΛ_sum : ∑ i, Λ i = 1) :
    cfc f (∑ i, x i • Λ i) ≤ ∑ i, f (x i) • Λ i := by
  let X : ι → Matrix n n ℂ := fun i ↦ algebraMap ℝ (Matrix n n ℂ) (x i)
  let A : ι → Matrix n n ℂ := fun i ↦ CFC.sqrt (Λ i)
  have hX : ∀ i, (X i).PosSemidef := fun i ↦ by
    simpa only [X, Algebra.algebraMap_eq_smul_one] using Matrix.PosSemidef.one.smul (hx i)
  have hA_herm : ∀ i, (A i).IsHermitian := fun i ↦
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Λ i))).isHermitian
  have hA_sq : ∀ i, (A i)ᴴ * A i = Λ i := fun i ↦ by
    rw [(hA_herm i).eq]
    exact CFC.sqrt_mul_sqrt_self (Λ i) (hΛ i).nonneg
  have hA_sum : ∑ i, (A i)ᴴ * A i = 1 := by
    simp_rw [hA_sq]
    exact hΛ_sum
  have hAXA : ∀ i, (A i)ᴴ * X i * A i = x i • Λ i := fun i ↦ by
    simp only [X, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hA_sq i]
  have hAfXA : ∀ i, (A i)ᴴ * cfc f (X i) * A i = f (x i) • Λ i := fun i ↦ by
    have hcfc : cfc f (X i) = algebraMap ℝ (Matrix n n ℂ) (f (x i)) :=
      cfc_algebraMap (x i) f
    rw [hcfc]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hA_sq i]
  have h := hansen_pedersen_operator_jensen hf hX hA_sum
  simp_rw [hAXA, hAfXA] at h
  exact h

/-- Every real affine function $x \mapsto a x + b$ is operator convex. -/
theorem isOperatorConvex_affine (a b : ℝ) : IsOperatorConvex (fun x ↦ a * x + b) := by
  intro n _ _ A B hA hB c d hc hd hcd
  have haff : ∀ {M : Matrix n n ℂ}, M.IsHermitian →
      cfc (fun x ↦ a * x + b) M = a • M + b • 1 := by
    intro M hM
    have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
      fun g ↦ M.finite_real_spectrum.continuousOn g
    rw [cfc_add M (fun x ↦ a * x) (fun _ ↦ b) (hcont _) (hcont _),
      cfc_const_mul_id a M hM.isSelfAdjoint, cfc_const b M hM.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hC : (c • A + d • B).PosSemidef := (hA.smul hc).add (hB.smul hd)
  rw [haff hC.isHermitian, haff hA.isHermitian, haff hB.isHermitian]
  refine le_of_eq ?_
  calc
    a • (c • A + d • B) + b • (1 : Matrix n n ℂ)
      = a • (c • A + d • B) + (c + d) • (b • (1 : Matrix n n ℂ)) := by rw [hcd, one_smul]
    _ = c • (a • A + b • 1) + d • (a • B + b • 1) := by
      simp only [smul_add, smul_smul, mul_comm a c, mul_comm a d]
      rw [add_mul, add_smul]
      abel

/-- The quadratic function $x \mapsto x^2$ is operator convex. -/
theorem isOperatorConvex_sq : IsOperatorConvex (fun x ↦ x ^ 2) := by
  intro n _ _ A B hA hB a b ha hb hab
  have hC : (a • A + b • B).PosSemidef := (hA.smul ha).add (hB.smul hb)
  rw [cfc_pow_id (a • A + b • B) 2 hC.isHermitian.isSelfAdjoint,
    cfc_pow_id A 2 hA.isHermitian.isSelfAdjoint,
    cfc_pow_id B 2 hB.isHermitian.isSelfAdjoint]
  refine Matrix.le_iff.mpr ?_
  have hdiff_herm : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  have hsq_psd : ((a * b) • ((A - B)ᴴ * (A - B))).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self (A - B)).smul (mul_nonneg ha hb)
  have halg : a • A ^ 2 + b • B ^ 2 - (a • A + b • B) ^ 2 =
      (a * b) • ((A - B)ᴴ * (A - B)) := by
    rw [hdiff_herm.eq]
    have h1 : (a * b) • ((A - B) * (A - B)) + (a • A + b • B) ^ 2 =
        (a * (a + b)) • (A * A) + (b * (a + b)) • (B * B) := by
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, add_mul, mul_add, smul_smul, mul_comm b a]
      rw [add_smul, add_smul]
      abel
    rw [hab, mul_one, mul_one] at h1
    simpa only [sq] using sub_eq_of_eq_add h1.symm
  rwa [halg]

/-- The sum of two operator convex functions is operator convex. -/
theorem IsOperatorConvex.add.{u} {f g : ℝ → ℝ}
    (hf : IsOperatorConvex.{u} f) (hg : IsOperatorConvex.{u} g) :
    IsOperatorConvex.{u} (fun x ↦ f x + g x) := by
  intro n _ _ A B hA hB a b ha hb hab
  have hC : (a • A + b • B).PosSemidef := (hA.smul ha).add (hB.smul hb)
  have hsum : ∀ (M : Matrix n n ℂ), M.IsHermitian →
      cfc (fun x ↦ f x + g x) M = cfc f M + cfc g M := fun M hM ↦
    cfc_add M f g (Matrix.finite_real_spectrum.continuousOn f)
      (Matrix.finite_real_spectrum.continuousOn g)
  rw [hsum _ hC.isHermitian, hsum A hA.isHermitian, hsum B hB.isHermitian]
  calc
    cfc f (a • A + b • B) + cfc g (a • A + b • B)
      ≤ (a • cfc f A + b • cfc f B) + (a • cfc g A + b • cfc g B) :=
        add_le_add (hf A B hA hB a b ha hb hab) (hg A B hA hB a b ha hb hab)
    _ = a • (cfc f A + cfc g A) + b • (cfc f B + cfc g B) := by
      simp only [smul_add]
      abel

/-- The chi-squared generator $x \mapsto x^2 - 1$ is operator convex. -/
theorem isOperatorConvex_sq_sub_one : IsOperatorConvex (fun x ↦ x ^ 2 - 1) := by
  intro n _ _ A B hA hB a b ha hb hab
  have h := IsOperatorConvex.add isOperatorConvex_sq (isOperatorConvex_affine 0 (-1))
    A B hA hB a b ha hb hab
  have heq : (fun x : ℝ ↦ x ^ 2 + (0 * x + (-1))) = (fun x ↦ x ^ 2 - 1) :=
    funext fun x ↦ by ring
  simpa only [heq] using h

/-- The shifted quadratic function $x \mapsto (x - 1)^2$ is operator convex. -/
theorem isOperatorConvex_sub_one_sq : IsOperatorConvex (fun x ↦ (x - 1) ^ 2) := by
  intro n _ _ A B hA hB a b ha hb hab
  have h := IsOperatorConvex.add isOperatorConvex_sq (isOperatorConvex_affine (-2) 1)
    A B hA hB a b ha hb hab
  have heq : (fun x : ℝ ↦ x ^ 2 + ((-2) * x + 1)) = (fun x ↦ (x - 1) ^ 2) :=
    funext fun x ↦ by ring
  simpa only [heq] using h

end OperatorConvexity

/-! ### Trace Commutativity for Polynomials and Similarity Functional Calculus -/

section SimilarityCFC

private lemma pow_succ_mul_comm_aux {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (k : ℕ) :
    (A * B) ^ (k + 1) = A * (B * A) ^ k * B := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      (A * B) ^ (k + 2) = (A * B) ^ (k + 1) * (A * B) := pow_succ _ (k + 1)
      _ = (A * (B * A) ^ k * B) * (A * B) := by rw [ih]
      _ = A * ((B * A) ^ k * (B * A)) * B := by simp only [Matrix.mul_assoc]
      _ = A * (B * A) ^ (k + 1) * B := by rw [← pow_succ]

/-- For any matrices $A, B, g, h$ such that $A$ commutes with both $g$ and $h$, and any
complex polynomial $P$, $\mathrm{tr}(g P(A B) h) = \mathrm{tr}(g P(B A) h)$. -/
theorem trace_aeval_mul_comm_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    (A B g h : Matrix n n ℂ) (P : ℂ[X]) (hg : Commute A g) (hh : Commute A h) :
    (g * Polynomial.aeval (A * B) P * h).trace =
      (g * Polynomial.aeval (B * A) P * h).trace := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hp₁, hp₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
      Matrix.trace_smul]
    congr 1
    cases k with
    | zero =>
      simp
    | succ k =>
      rw [pow_succ_mul_comm_aux A B k]
      have h1 : g * (A * (B * A) ^ k * B) * h =
          A * (g * (B * A) ^ k * B * h) := by
        calc
          g * (A * (B * A) ^ k * B) * h = (g * A) * (B * A) ^ k * B * h := by
            simp only [Matrix.mul_assoc]
          _ = (A * g) * (B * A) ^ k * B * h := by rw [hg.eq]
          _ = A * (g * (B * A) ^ k * B * h) := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm A _]
      congr 1
      calc
        g * (B * A) ^ k * B * h * A = g * (B * A) ^ k * B * (h * A) := by
          simp only [Matrix.mul_assoc]
        _ = g * (B * A) ^ k * B * (A * h) := by rw [hh.eq]
        _ = g * ((B * A) ^ k * (B * A)) * h := by simp only [Matrix.mul_assoc]
        _ = g * (B * A) ^ (k + 1) * h := by rw [← pow_succ]

/-- Left similarity-conjugated continuous functional calculus
$A^{1/2} f(A^{1/2} B A^{1/2}) A^{-1/2}$. -/
noncomputable def simCFCLeft {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt A * cfc f (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹

/-- Definitional unfolding of `simCFCLeft`. -/
theorem simCFCLeft_def {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A B : Matrix n n ℂ) :
    simCFCLeft f A B = CFC.sqrt A * cfc f (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
  rfl

/-- Right similarity-conjugated continuous functional calculus
$A^{-1/2} f(A^{1/2} B A^{1/2}) A^{1/2}$. -/
noncomputable def simCFCRight {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt A)⁻¹ * cfc f (CFC.sqrt A * B * CFC.sqrt A) * CFC.sqrt A

/-- Definitional unfolding of `simCFCRight`. -/
theorem simCFCRight_def {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A B : Matrix n n ℂ) :
    simCFCRight f A B = (CFC.sqrt A)⁻¹ * cfc f (CFC.sqrt A * B * CFC.sqrt A) * CFC.sqrt A := by
  rfl

private lemma isUnit_det_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det :=
  (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A)).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private lemma cfc_sqrt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt A) (isUnit_det_cfc_sqrt hA)

private lemma cfc_sqrt_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt A) (isUnit_det_cfc_sqrt hA)

private noncomputable def conjSimAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    (S T : Matrix n n ℂ) (hST : S * T = 1) (hTS : T * S = 1) :
    Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ where
  toFun X := S * X * T
  map_one' := by rw [Matrix.mul_one, hST]
  map_mul' X Y := by
    calc
      S * (X * Y) * T = S * X * (T * S) * Y * T := by
        rw [hTS]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = (S * X * T) * (S * Y * T) := by simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hST]

/-- For positive definite $A$, Hermitian $B$, and any real polynomial $P$, the left similarity
functional calculus `simCFCLeft P.eval A B` equals the polynomial evaluation $P(A B)$. -/
theorem simCFCLeft_polynomial {n : Type*} [Fintype n] [DecidableEq n]
    (P : ℝ[X]) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    simCFCLeft (fun x ↦ P.eval x) A B =
      Polynomial.aeval (A * B) (P.map (algebraMap ℝ ℂ)) := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let M : Matrix n n ℂ := S * B * S
  have hSS_inv : S * S⁻¹ = 1 := cfc_sqrt_mul_inv hA
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A hB
  let φ := conjSimAlgHom S S⁻¹ hSS_inv (cfc_sqrt_inv_mul hA)
  have hSMS : φ M = A * B := by
    change S * (S * B * S) * S⁻¹ = A * B
    calc
      S * (S * B * S) * S⁻¹ = (S * S) * B * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * B := by rw [hSS, hSS_inv, Matrix.mul_one]
  rw [simCFCLeft_def]
  change φ (cfc (fun x ↦ P.eval x) M) = Polynomial.aeval (A * B) (P.map (algebraMap ℝ ℂ))
  rw [cfc_polynomial P M hM.isSelfAdjoint, ← Polynomial.aeval_map_algebraMap (A := ℂ),
    ← Polynomial.aeval_algHom_apply φ M (P.map (algebraMap ℝ ℂ)), hSMS]

/-- For positive definite $A$, Hermitian $B$, and any real polynomial $P$, the right similarity
functional calculus `simCFCRight P.eval A B` equals the polynomial evaluation $P(B A)$. -/
theorem simCFCRight_polynomial {n : Type*} [Fintype n] [DecidableEq n]
    (P : ℝ[X]) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    simCFCRight (fun x ↦ P.eval x) A B =
      Polynomial.aeval (B * A) (P.map (algebraMap ℝ ℂ)) := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let M : Matrix n n ℂ := S * B * S
  have hS_invS : S⁻¹ * S = 1 := cfc_sqrt_inv_mul hA
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A hB
  let ψ := conjSimAlgHom S⁻¹ S hS_invS (cfc_sqrt_mul_inv hA)
  have hSMS : ψ M = B * A := by
    change S⁻¹ * (S * B * S) * S = B * A
    calc
      S⁻¹ * (S * B * S) * S = (S⁻¹ * S) * B * (S * S) := by simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hS_invS, hSS, Matrix.one_mul]
  rw [simCFCRight_def]
  change ψ (cfc (fun x ↦ P.eval x) M) = Polynomial.aeval (B * A) (P.map (algebraMap ℝ ℂ))
  rw [cfc_polynomial P M hM.isSelfAdjoint, ← Polynomial.aeval_map_algebraMap (A := ℂ),
    ← Polynomial.aeval_algHom_apply ψ M (P.map (algebraMap ℝ ℂ)), hSMS]

/-- For positive definite $A$, positive semidefinite $B$, and arbitrary real functions
$f, g, h$, $\mathrm{tr}(g(A) \, \mathrm{simCFCLeft}(f, A, B) \, h(A)) =
\mathrm{tr}(g(A) \, \mathrm{simCFCRight}(f, A, B) \, h(A))$. -/
theorem trace_cfc_mul_simCFCLeft_mul_cfc {n : Type*} [Fintype n] [DecidableEq n]
    (f g h : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (cfc g A * simCFCLeft f A B * cfc h A).trace =
      (cfc g A * simCFCRight f A B * cfc h A).trace := by
  classical
  let M : Matrix n n ℂ := CFC.sqrt A * B * CFC.sqrt A
  let s : Finset ℝ := M.finite_real_spectrum.toFinset
  let P : ℝ[X] := Lagrange.interpolate s id f
  have hP : ∀ t ∈ s, P.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f M = cfc (fun x ↦ P.eval x) M :=
    cfc_congr fun t ht ↦ (hP t (by simp [s, ht])).symm
  have hL : simCFCLeft f A B = Polynomial.aeval (A * B) (P.map (algebraMap ℝ ℂ)) := by
    rw [simCFCLeft_def, hcfc, ← simCFCLeft_def, simCFCLeft_polynomial P hA hB.isHermitian]
  have hR : simCFCRight f A B = Polynomial.aeval (B * A) (P.map (algebraMap ℝ ℂ)) := by
    rw [simCFCRight_def, hcfc, ← simCFCRight_def, simCFCRight_polynomial P hA hB.isHermitian]
  rw [hL, hR]
  exact trace_aeval_mul_comm_of_commute A B (cfc g A) (cfc h A) (P.map (algebraMap ℝ ℂ))
    ((Commute.refl A).cfc_real g).symm ((Commute.refl A).cfc_real h).symm

/-- Matrix identity for left similarity functional calculus with a linear factor:
$\mathrm{simCFCLeft}(x \mapsto x \varphi(x), A, B) = A B \, \mathrm{simCFCLeft}(\varphi, A, B)$
for positive definite $A$ and Hermitian $B$. -/
theorem simCFCLeft_mul_id {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    simCFCLeft (fun x ↦ x * φ x) A B = A * B * simCFCLeft φ A B := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let M : Matrix n n ℂ := S * B * S
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A hB
  rw [simCFCLeft_def, simCFCLeft_def]
  change S * cfc (fun x ↦ x * φ x) M * S⁻¹ = A * B * (S * cfc φ M * S⁻¹)
  rw [← hM.mul_cfc φ]
  calc
    S * (M * cfc φ M) * S⁻¹ = (S * S) * B * (S * cfc φ M * S⁻¹) := by
      simp only [M, Matrix.mul_assoc]
    _ = A * B * (S * cfc φ M * S⁻¹) := by rw [hSS]

/-- For positive definite $A$, positive semidefinite $B$, and any $\varphi : \mathbb{R} \to
\mathbb{R}$, $\mathrm{tr}(A^{-1} \, \mathrm{simCFCLeft}(x \mapsto x \varphi(x), A, B)) =
\mathrm{tr}(B \, \mathrm{simCFCLeft}(\varphi, A, B))$. -/
theorem trace_inv_mul_simCFCLeft_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A⁻¹ * simCFCLeft (fun x ↦ x * φ x) A B).trace = (B * simCFCLeft φ A B).trace := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdetA
  rw [simCFCLeft_mul_id φ hA hB.isHermitian]
  congr 1
  calc
    A⁻¹ * (A * B * simCFCLeft φ A B) = (A⁻¹ * A) * (B * simCFCLeft φ A B) := by
      simp only [Matrix.mul_assoc]
    _ = B * simCFCLeft φ A B := by rw [hAA_inv, Matrix.one_mul]

/-- For positive definite $A$, positive semidefinite $B$, and any $\varphi : \mathbb{R} \to
\mathbb{R}$, $\mathrm{tr}(B \, \mathrm{simCFCLeft}(\varphi, A, B)) =
\mathrm{tr}(B \, \mathrm{simCFCRight}(\varphi, A, B))$. -/
theorem trace_mul_simCFCLeft_eq_trace_mul_simCFCRight {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (B * simCFCLeft φ A B).trace = (B * simCFCRight φ A B).trace := by
  let S : Matrix n n ℂ := CFC.sqrt A
  let M : Matrix n n ℂ := S * B * S
  have hSS_inv : S * S⁻¹ = 1 := cfc_sqrt_mul_inv hA
  have hS_invS : S⁻¹ * S = 1 := cfc_sqrt_inv_mul hA
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hS_inv_sq : S⁻¹ * S⁻¹ = A⁻¹ := by
    have hmul : A * (S⁻¹ * S⁻¹) = 1 := by
      calc
        A * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by rw [hSS]
        _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSS_inv, Matrix.mul_one, hSS_inv]
    calc
      S⁻¹ * S⁻¹ = (A⁻¹ * A) * (S⁻¹ * S⁻¹) := by rw [Matrix.nonsing_inv_mul A hdetA, Matrix.one_mul]
      _ = A⁻¹ * (A * (S⁻¹ * S⁻¹)) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hmul, Matrix.mul_one]
  have hM : M.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian
  have hM_comm : cfc φ M * M = M * cfc φ M := by
    rw [hM.cfc_mul φ, hM.mul_cfc φ]
    refine cfc_congr fun x _ ↦ mul_comm _ _
  have hL : (B * simCFCLeft φ A B).trace = (A⁻¹ * (M * cfc φ M)).trace := by
    rw [simCFCLeft_def]
    calc
      (B * (S * cfc φ M * S⁻¹)).trace
        = ((S⁻¹ * S) * B * S * cfc φ M * S⁻¹).trace := by
          rw [hS_invS]
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (S⁻¹ * (M * cfc φ M) * S⁻¹).trace := by
          simp only [M, Matrix.mul_assoc]
      _ = (S⁻¹ * S⁻¹ * (M * cfc φ M)).trace := by
          rw [Matrix.trace_mul_cycle]
      _ = (A⁻¹ * (M * cfc φ M)).trace := by rw [hS_inv_sq]
  have hR : (B * simCFCRight φ A B).trace = (A⁻¹ * (M * cfc φ M)).trace := by
    rw [simCFCRight_def]
    have hSBS_inv : S * B * S⁻¹ = M * A⁻¹ := by
      calc
        S * B * S⁻¹ = S * B * (S * S⁻¹) * S⁻¹ := by rw [hSS_inv, Matrix.mul_one]
        _ = (S * B * S) * (S⁻¹ * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M * A⁻¹ := by rw [hS_inv_sq]
    calc
      (B * (S⁻¹ * cfc φ M * S)).trace
        = ((B * S⁻¹ * cfc φ M) * S).trace := by simp only [Matrix.mul_assoc]
      _ = (S * (B * S⁻¹ * cfc φ M)).trace := Matrix.trace_mul_comm _ S
      _ = ((S * B * S⁻¹) * cfc φ M).trace := by simp only [Matrix.mul_assoc]
      _ = (M * (A⁻¹ * cfc φ M)).trace := by rw [hSBS_inv, Matrix.mul_assoc]
      _ = ((A⁻¹ * cfc φ M) * M).trace := Matrix.trace_mul_comm M _
      _ = (A⁻¹ * (cfc φ M * M)).trace := by rw [Matrix.mul_assoc]
      _ = (A⁻¹ * (M * cfc φ M)).trace := by rw [hM_comm]
  rw [hL, hR]

private lemma sqrt_mul_aeval_sqrt_mul_sqrt_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hB : B.PosSemidef) (k : ℕ) :
    CFC.sqrt B * (CFC.sqrt B * A * CFC.sqrt B) ^ k * CFC.sqrt B = B * (A * B) ^ k := by
  let T : Matrix n n ℂ := CFC.sqrt B
  have hTT : T * T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  induction k with
  | zero =>
    simpa [T] using hTT
  | succ k ih =>
    calc
      T * (T * A * T) ^ (k + 1) * T
        = T * ((T * A * T) ^ k * (T * A * T)) * T := by rw [pow_succ]
      _ = (T * (T * A * T) ^ k * T) * A * (T * T) := by simp only [Matrix.mul_assoc]
      _ = (B * (A * B) ^ k) * A * B := by rw [ih, hTT]
      _ = B * ((A * B) ^ k * (A * B)) := by simp only [Matrix.mul_assoc]
      _ = B * (A * B) ^ (k + 1) := by rw [← pow_succ]

/-- Matrix identity relating left similarity functional calculus to the symmetric sandwich
functional calculus:
$B \, \mathrm{simCFCLeft}(\varphi, A, B) = B^{1/2} \varphi(B^{1/2} A B^{1/2}) B^{1/2}$
for positive definite $A$ and positive semidefinite $B$. -/
theorem mul_simCFCLeft_eq_sqrt_mul_cfc_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    B * simCFCLeft φ A B =
      CFC.sqrt B * cfc φ (CFC.sqrt B * A * CFC.sqrt B) * CFC.sqrt B := by
  classical
  let M : Matrix n n ℂ := CFC.sqrt A * B * CFC.sqrt A
  let N : Matrix n n ℂ := CFC.sqrt B * A * CFC.sqrt B
  have hN : N.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt B hA.isHermitian
  let s : Finset ℝ := M.finite_real_spectrum.toFinset ∪ N.finite_real_spectrum.toFinset
  let P : ℝ[X] := Lagrange.interpolate s id φ
  have hP : ∀ t ∈ s, P.eval t = φ t := fun t ht ↦
    Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) ht
  have hcfcM : cfc φ M = cfc (fun x ↦ P.eval x) M :=
    cfc_congr fun t ht ↦ (hP t (Finset.mem_union_left _ (by simp [ht]))).symm
  have hcfcN : cfc φ N = cfc (fun x ↦ P.eval x) N :=
    cfc_congr fun t ht ↦ (hP t (Finset.mem_union_right _ (by simp [ht]))).symm
  have hpoly : ∀ Q : ℂ[X],
      CFC.sqrt B * Polynomial.aeval N Q * CFC.sqrt B = B * Polynomial.aeval (A * B) Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp₁, hp₂]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
      rw [sqrt_mul_aeval_sqrt_mul_sqrt_pow hB k]
  calc
    B * simCFCLeft φ A B = B * simCFCLeft (fun x ↦ P.eval x) A B := by
      rw [simCFCLeft_def, hcfcM, ← simCFCLeft_def]
    _ = B * Polynomial.aeval (A * B) (P.map (algebraMap ℝ ℂ)) := by
      rw [simCFCLeft_polynomial P hA hB.isHermitian]
    _ = CFC.sqrt B * Polynomial.aeval N (P.map (algebraMap ℝ ℂ)) * CFC.sqrt B :=
      (hpoly (P.map (algebraMap ℝ ℂ))).symm
    _ = CFC.sqrt B * cfc (fun x ↦ P.eval x) N * CFC.sqrt B := by
      rw [cfc_polynomial P N hN.isSelfAdjoint, Polynomial.aeval_map_algebraMap]
    _ = CFC.sqrt B * cfc φ N * CFC.sqrt B := by rw [hcfcN]

/-- For positive definite $A$, positive semidefinite $B$, and any $\varphi : \mathbb{R} \to
\mathbb{R}$, $\mathrm{tr}(B \, \mathrm{simCFCLeft}(\varphi, A, B)) =
\mathrm{tr}(B^{1/2} \varphi(B^{1/2} A B^{1/2}) B^{1/2})$. -/
theorem trace_mul_simCFCLeft_eq_trace_sqrt_mul_cfc_mul_sqrt
    {n : Type*} [Fintype n] [DecidableEq n]
    (φ : ℝ → ℝ) {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (B * simCFCLeft φ A B).trace =
      (CFC.sqrt B * cfc φ (CFC.sqrt B * A * CFC.sqrt B) * CFC.sqrt B).trace :=
  congrArg Matrix.trace (mul_simCFCLeft_eq_sqrt_mul_cfc_mul_sqrt φ hA hB)

end SimilarityCFC

end Papers.arxiv_2501_14340
