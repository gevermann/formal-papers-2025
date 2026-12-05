module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Dual
public import Papers.arxiv_2503_02655.WishartGeometry

import Mathlib.Analysis.Matrix.Order

/-!
# The Connes–Araki–Haagerup Cone and Quantum Geometry of Wishart Cones

Formalizes Theorem 2 and Sections 1.1–3.2 of Combe, *Quantum Geometry insights in Deep Learning*
(`arXiv:2503.02655v1`), under standard Lean axioms:

* **Standard form of finite-dimensional matrix von Neumann algebras**: Equipping $M_n(\mathbb{R})$
  (and $M_n(\mathbb{C})$) with the Hilbert–Schmidt trace inner product
  $\langle A, B \rangle = \mathrm{tr}(A^* B)$ and modular conjugation $J(A) = A^*$, the
  Connes–Araki–Haagerup (CAH) natural positive cone is
  $\mathcal{P}_{\mathrm{CAH}}(M_n) = \{ a J(a I_n) \mid a \in M_n \} = \{ a a^* \mid a \in M_n \}$.
* **Self-duality**: $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$ coincides with the cone of
  positive semidefinite matrices and is self-dual on symmetric matrices under the Hilbert–Schmidt
  trace pairing `PointedCone.dual (traceBilin n)`.
* **Modular & unitary invariance**: Unitary/orthogonal conjugation $X \mapsto U X U^*$ and positive
  modular scaling $X \mapsto \rho^{1/2} X \rho^{1/2}$ preserve $\mathcal{P}_{\mathrm{CAH}}(M_n)$.
* **Theorem 2 (Wishart–CAH coincidence)**: For $m \ge n$, the Wishart cone
  $\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ coincides identically with
  the Connes–Araki–Haagerup cone $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$ (and equals the
  real part of the complex CAH cone $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{C}))$).

## Main declarations

* `Papers.arxiv_2503_02655.modularConjReal`: Modular conjugation $J(A) = A^T$ on
  $M_n(\mathbb{R})$.
* `Papers.arxiv_2503_02655.cahConeSetReal`: CAH natural cone
  $\{ a \cdot J(a \cdot 1) \mid a \in M_n(\mathbb{R}) \}$.
* `Papers.arxiv_2503_02655.cahPointedConeReal`: Bundled
  `PointedCone ℝ (Matrix (Fin n) (Fin n) ℝ)`.
* `Papers.arxiv_2503_02655.mem_cahConeSetReal_iff_posSemidef`:
  $S \in \mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R})) \iff S.\mathrm{PosSemidef}$.
* `Papers.arxiv_2503_02655.cahCone_self_dual_symm`: Self-duality of the CAH cone under the
  Hilbert–Schmidt trace pairing on symmetric matrices.
* `Papers.arxiv_2503_02655.cahConeSetReal_modular_invariant`: Invariance under modular scaling
  $X \mapsto \rho^{1/2} X \rho^{1/2}$ for $\rho \succ 0$.
* `Papers.arxiv_2503_02655.wishartCone_eq_cahConeSetReal`: **Theorem 2**,
  $\mathcal{W}_{n,m} = \mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$ for $n \le m$.
* `Papers.arxiv_2503_02655.mem_wishartCone_iff_ofReal_mem_cahConeSetComplex`: Coincidence of
  $\mathcal{W}_{n,m}$ with the real slice of $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{C}))$ for
  $n \le m$.

## Source correspondence

* `main.tex`, Section 1.1 (`Theorem 2`, lines 66–88), Section 1.2
  (`Implications`, lines 94–101), and Section 3.2 (`Theorem 2`, lines 421–436).
-/

public section

open Filter Finset Matrix Set
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2503_02655

/-! ### 1. Standard Form and Connes–Araki–Haagerup Cone of $M_n(\mathbb{R})$ -/

section RealCAHCone

/-- Modular conjugation $J(A) = A^T$ in the tracial standard form of $M_n(\mathbb{R})$. -/
@[expose] def modularConjReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ

@[simp]
lemma modularConjReal_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    modularConjReal A = Aᵀ := rfl

lemma modularConjReal_involutive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    modularConjReal (modularConjReal A) = A :=
  Matrix.transpose_transpose A

/-- The Connes–Araki–Haagerup (CAH) natural positive cone
$\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R})) =
  \{ a \cdot J(a \cdot I_n) \mid a \in M_n(\mathbb{R}) \}$
of the finite-dimensional real matrix von Neumann algebra $M_n(\mathbb{R})$. -/
@[expose] def cahConeSetReal (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { S | ∃ a : Matrix (Fin n) (Fin n) ℝ, S = a * modularConjReal (a * 1) }

lemma mem_cahConeSetReal_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ cahConeSetReal n ↔ ∃ a : Matrix (Fin n) (Fin n) ℝ, S = a * aᵀ := by
  simp [cahConeSetReal, modularConjReal]

/-- The Connes–Araki–Haagerup cone $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$ coincides
identically with the positive semidefinite cone of $M_n(\mathbb{R})$. -/
theorem mem_cahConeSetReal_iff_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ cahConeSetReal n ↔ S.PosSemidef := by
  rw [mem_cahConeSetReal_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hS ↦ ?_⟩
  · subst ha
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose a
  · exact ⟨CFC.sqrt S, hS.sqrt_mul_transpose_sqrt.symm⟩

/-- The CAH cone as a bundled `PointedCone ℝ (Matrix (Fin n) (Fin n) ℝ)`. -/
def cahPointedConeReal (n : ℕ) : PointedCone ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := cahConeSetReal n
  zero_mem' := mem_cahConeSetReal_iff_posSemidef.mpr Matrix.PosSemidef.zero
  add_mem' hA hB :=
    mem_cahConeSetReal_iff_posSemidef.mpr
      ((mem_cahConeSetReal_iff_posSemidef.mp hA).add (mem_cahConeSetReal_iff_posSemidef.mp hB))
  smul_mem' {c} _ hA :=
    mem_cahConeSetReal_iff_posSemidef.mpr
      ((mem_cahConeSetReal_iff_posSemidef.mp hA).smul c.2)

/-- Hilbert–Schmidt trace bilinear pairing $(A, B) \mapsto \mathrm{tr}(A^T B)$ on
$M_n(\mathbb{R})$. -/
@[expose] def traceBilin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦ (Aᵀ * B).trace
      map_add' := fun B₁ B₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c B ↦ by simp [Matrix.trace_smul] }
  map_add' A₁ A₂ := by
    ext B; simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by
    ext B; simp [Matrix.transpose_smul, Matrix.trace_smul]

@[simp]
lemma traceBilin_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    traceBilin n A B = (Aᵀ * B).trace := rfl

/-- **Self-duality of the Connes–Araki–Haagerup cone**: a symmetric matrix
$B \in \mathrm{Sym}_n(\mathbb{R})$ lies in the dual cone
$\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))^*$ with respect to the Hilbert–Schmidt trace inner
product if and only if $B \in \mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$. -/
theorem cahCone_self_dual_symm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB_symm : B.IsSymm) :
    B ∈ PointedCone.dual (traceBilin n) (cahConeSetReal n) ↔ B ∈ cahConeSetReal n := by
  rw [PointedCone.mem_dual, mem_cahConeSetReal_iff_posSemidef]
  refine ⟨fun hdual ↦ ?_, fun hB A hA ↦ ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by simpa using hB_symm, fun v ↦ ?_⟩
    let Av : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
    have hAv_mem : Av ∈ cahConeSetReal n := by
      rw [mem_cahConeSetReal_iff_posSemidef]
      simpa [Av, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v
    have htr : traceBilin n Av B = v ⬝ᵥ (B *ᵥ v) := by
      have hAv_symm : Avᵀ = Av := Matrix.transpose_vecMulVec v v
      rw [traceBilin_apply, hAv_symm]
      simp only [Av, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hBij : B j i = B i j := by
        simpa [Matrix.transpose_apply] using (congrFun (congrFun hB_symm.eq j) i).symm
      rw [hBij]
      ring
    simp only [star_trivial]
    rw [← htr]
    exact hdual hAv_mem
  · obtain ⟨X, rfl⟩ := mem_cahConeSetReal_iff.mp hA
    obtain ⟨Y, rfl⟩ := mem_cahConeSetReal_iff.mp (mem_cahConeSetReal_iff_posSemidef.mpr hB)
    rw [traceBilin_apply]
    have hcyc : ((X * Xᵀ)ᵀ * (Y * Yᵀ)).trace = ((Yᵀ * X)ᵀ * (Yᵀ * X)).trace := by
      calc ((X * Xᵀ)ᵀ * (Y * Yᵀ)).trace
          = (X * (Xᵀ * Y * Yᵀ)).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = (Xᵀ * Y * Yᵀ * X).trace := Matrix.trace_mul_comm X (Xᵀ * Y * Yᵀ)
        _ = ((Yᵀ * X)ᵀ * (Yᵀ * X)).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    rw [hcyc]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (Yᵀ * X)).trace_nonneg

/-- **Orthogonal / unitary invariance**: conjugation $X \mapsto U X U^T$ preserves the CAH cone. -/
theorem cahConeSetReal_orth_invariant {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ cahConeSetReal n) :
    U * X * Uᵀ ∈ cahConeSetReal n := by
  rw [mem_cahConeSetReal_iff_posSemidef] at hX ⊢
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same U

/-- **Modular flow invariance**: for any symmetric matrix $\rho \in M_n(\mathbb{R})$ (in particular
any positive definite density matrix $\rho \in \Omega_n$), the scaling
$X \mapsto \rho^{1/2} X \rho^{1/2}$ preserves the CAH cone. -/
theorem cahConeSetReal_modular_invariant {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ cahConeSetReal n) :
    CFC.sqrt ρ * X * CFC.sqrt ρ ∈ cahConeSetReal n := by
  have hsqrt_symm : (CFC.sqrt ρ)ᵀ = CFC.sqrt ρ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg ρ).isHermitian
  have hconj : CFC.sqrt ρ * X * CFC.sqrt ρ = CFC.sqrt ρ * X * (CFC.sqrt ρ)ᵀ := by
    rw [hsqrt_symm]
  rw [hconj]
  exact cahConeSetReal_orth_invariant (CFC.sqrt ρ) hX

end RealCAHCone

/-! ### 2. Complex CAH Cone and Theorem 2 (Wishart–CAH Coincidence) -/

section ComplexCAHAndTheorem2

/-- The Connes–Araki–Haagerup natural positive cone
$\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{C})) = \{ a a^H \mid a \in M_n(\mathbb{C}) \}$ of the
complex matrix von Neumann algebra $M_n(\mathbb{C})$. -/
@[expose] def cahConeSetComplex (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  { S | ∃ a : Matrix (Fin n) (Fin n) ℂ, S = a * aᴴ }

/-- The complex CAH cone coincides with the positive semidefinite cone of $M_n(\mathbb{C})$. -/
theorem mem_cahConeSetComplex_iff_posSemidef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} :
    S ∈ cahConeSetComplex n ↔ S.PosSemidef := by
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ Matrix.posSemidef_self_mul_conjTranspose a, fun hS ↦ ?_⟩
  refine ⟨CFC.sqrt S, ?_⟩
  have hherm : (CFC.sqrt S)ᴴ = CFC.sqrt S := by
    simpa using (CFC.sqrt_nonneg S).isHermitian.eq
  rw [hherm, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- **Theorem 2 (Coincidence of the Wishart cone with the CAH cone)**:
In the full-rank Wishart regime $n \le m$, the space
$\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ of covariance matrices
coincides identically with the Connes–Araki–Haagerup cone
$\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{R}))$ of the finite-dimensional von Neumann algebra
$M_n(\mathbb{R})$. -/
theorem wishartCone_eq_cahConeSetReal {n m : ℕ} (hnm : n ≤ m) :
    wishartCone n m = cahConeSetReal n := by
  rw [wishartCone_eq_posSemidef_of_le hnm]
  ext S
  exact mem_cahConeSetReal_iff_posSemidef.symm

/-- **Complex-embedding form of Theorem 2**: for $n \le m$, a real matrix
$S \in M_n(\mathbb{R})$ belongs to the Wishart cone $\mathcal{W}_{n,m}$ if and only if its
complexification $S_{\mathbb{C}} \in M_n(\mathbb{C})$ belongs to the complex
Connes–Araki–Haagerup cone $\mathcal{P}_{\mathrm{CAH}}(M_n(\mathbb{C}))$. -/
theorem mem_wishartCone_iff_ofReal_mem_cahConeSetComplex {n m : ℕ} (hnm : n ≤ m)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    S ∈ wishartCone n m ↔ S.map Complex.ofReal ∈ cahConeSetComplex n := by
  rw [wishartCone_eq_posSemidef_of_le hnm, Set.mem_ofPred_eq,
    mem_cahConeSetComplex_iff_posSemidef]
  refine ⟨fun hS ↦ ?_, fun hSC ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_cahConeSetReal_iff_posSemidef.mpr hS
    have haC : S.map Complex.ofReal = (a.map Complex.ofReal) * (a.map Complex.ofReal)ᴴ := by
      ext i j
      simp [ha, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [haC]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
    · ext i j
      have h1 := congrFun (congrFun hSC.isHermitian.eq i) j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_inj] at h1
      exact h1
    · have hnonneg :
          0 ≤ (star (fun i ↦ (v i : ℂ)) ⬝ᵥ (S.map Complex.ofReal *ᵥ fun i ↦ (v i : ℂ))).re :=
        hSC.re_dotProduct_nonneg (fun i ↦ (v i : ℂ))
      simpa [dotProduct, Matrix.mulVec, Complex.star_def] using hnonneg

end ComplexCAHAndTheorem2

end Papers.arxiv_2503_02655
