module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.CompanionField
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Binary Block Expansion of Finite-Field Parity-Check Matrices and CSS Distance

Formalizes Section III.C, Section VII.C (distance upper bound), and Appendix C of Kenta Kasai,
*Quantum Error Correction Exploiting Degeneracy to Approach the Hashing Bound* (`arXiv:2506.15636`):
binary block vector expansions (`expandVecV`, `expandVecW`), companion block parity-check matrices
(`expandCompanionX`, `expandCompanionZ`), row-orthogonality and code/dual equivalences (Theorem 2),
and directional/overall CSS minimum distances (`cssDist`, `cssMinDist`).

## Main declarations

- `expandVecV`, `expandVecW`, `expandVecV_dotProduct_expandVecW`
- `expandCompanionX`, `expandCompanionZ`, `expandCompanionX_mul_transpose_expandCompanionZ`,
  `expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff`,
  `expandCompanionX_mulVec_expandVecV`, `expandCompanionZ_mulVec_expandVecW`
- `mem_checkedBy_expandCompanionX_iff`, `mem_checkedBy_expandCompanionZ_iff`,
  `mem_euclideanDual_checkedBy_expandCompanionX_iff`,
  `mem_euclideanDual_checkedBy_expandCompanionZ_iff`,
  `checkedBy_expandCompanionX_euclideanDual_le_iff`,
  `checkedBy_expandCompanionZ_euclideanDual_le_iff`
- `cssDist`, `cssMinDist`, `cssDist_checkedBy_expandCompanionX`,
  `cssDist_checkedBy_expandCompanionZ`, `cssMinDist_checkedBy_expandCompanion`,
  `cssDist_checkedBy_expandCompanionX_le`, `cssDist_checkedBy_expandCompanionZ_le`

## Source correspondence

- `main.tex` Section III.C & Appendix C (`\label{092546_7Jun25}`,
  `\eqref{224009_19May25}`, `\eqref{def:d_X}`, `\eqref{def:d_Z}`, `main.tex:972–1039, 2857–2870`)
  and Section VII.C (`main.tex:2366–2388`).
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix Polynomial

/-! ### Binary Block Vector Expansions $(\underline{v}, \underline{w})$ -/

section BlockVectors
variable {Fq : Type*} [Field Fq] [Algebra (ZMod 2) Fq] (pb : PowerBasis (ZMod 2) Fq)

/-- Coordinatewise $\underline{v}$-expansion isomorphism
$(N \to F_q) \simeq_{\mathbb{F}_2} (N \times \mathrm{Fin}\,e \to \mathbb{F}_2)$. -/
noncomputable def expandVecV (N : Type*) : (N → Fq) ≃ₗ[ZMod 2] (N × Fin pb.dim → ZMod 2) :=
  { toFun := fun ξ p ↦ coordVecV pb (ξ p.1) p.2
    invFun := fun x j ↦ (coordVecV pb).symm (fun c ↦ x (j, c))
    map_add' := fun _ _ ↦ by ext p; simp
    map_smul' := fun _ _ ↦ by ext p; simp
    left_inv := fun _ ↦ by ext j; simp
    right_inv := fun _ ↦ by ext ⟨j, c⟩; exact congrFun ((coordVecV pb).apply_symm_apply _) c }

lemma expandVecV_def (N : Type*) (ξ : N → Fq) :
    expandVecV pb N ξ = fun p ↦ coordVecV pb (ξ p.1) p.2 := by rfl
@[simp, grind =] lemma expandVecV_apply (N : Type*) (ξ : N → Fq) (p : N × Fin pb.dim) :
    expandVecV pb N ξ p = coordVecV pb (ξ p.1) p.2 := by rfl
@[simp, grind =] lemma expandVecV_symm_apply (N : Type*) (x : N × Fin pb.dim → ZMod 2) (j : N) :
    (expandVecV pb N).symm x j = (coordVecV pb).symm (fun c ↦ x (j, c)) := by rfl

/-- Coordinatewise $\underline{w}$-expansion isomorphism
$(N \to F_q) \simeq_{\mathbb{F}_2} (N \times \mathrm{Fin}\,e \to \mathbb{F}_2)$. -/
noncomputable def expandVecW (N : Type*) : (N → Fq) ≃ₗ[ZMod 2] (N × Fin pb.dim → ZMod 2) :=
  { toFun := fun ζ p ↦ coordVecW pb (ζ p.1) p.2
    invFun := fun z j ↦ (coordVecW pb).symm (fun c ↦ z (j, c))
    map_add' := fun _ _ ↦ by ext p; simp
    map_smul' := fun _ _ ↦ by ext p; simp
    left_inv := fun _ ↦ by ext j; simp
    right_inv := fun _ ↦ by ext ⟨j, c⟩; exact congrFun ((coordVecW pb).apply_symm_apply _) c }

lemma expandVecW_def (N : Type*) (ζ : N → Fq) :
    expandVecW pb N ζ = fun p ↦ coordVecW pb (ζ p.1) p.2 := by rfl
@[simp, grind =] lemma expandVecW_apply (N : Type*) (ζ : N → Fq) (p : N × Fin pb.dim) :
    expandVecW pb N ζ p = coordVecW pb (ζ p.1) p.2 := by rfl
@[simp, grind =] lemma expandVecW_symm_apply (N : Type*) (z : N × Fin pb.dim → ZMod 2) (j : N) :
    (expandVecW pb N).symm z j = (coordVecW pb).symm (fun c ↦ z (j, c)) := by rfl

/-- Blockwise inner-product identity
$\underline{v}(\underline{\xi}) \cdot \underline{w}(\underline{\zeta}) =
\underline{v}(\underline{\xi} \cdot \underline{\zeta})_0$. -/
@[simp, grind =] theorem expandVecV_dotProduct_expandVecW {N : Type*} [Fintype N] (ξ ζ : N → Fq) :
    expandVecV pb N ξ ⬝ᵥ expandVecW pb N ζ = coordVecV pb (ξ ⬝ᵥ ζ) ⟨0, pb.dim_pos⟩ := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [expandVecV_apply, expandVecW_apply,
    show ∀ j : N, (∑ c : Fin pb.dim, coordVecV pb (ξ j) c * coordVecW pb (ζ j) c) =
      coordVecV pb (ξ j * ζ j) ⟨0, pb.dim_pos⟩ from fun j ↦
      coordVecV_dotProduct_coordVecW pb (ξ j) (ζ j)]
  rw [← Finset.sum_apply, ← map_sum (coordVecV pb), dotProduct]

@[simp, grind =] theorem expandVecW_dotProduct_expandVecV {N : Type*} [Fintype N] (ζ ξ : N → Fq) :
    expandVecW pb N ζ ⬝ᵥ expandVecV pb N ξ = coordVecV pb (ξ ⬝ᵥ ζ) ⟨0, pb.dim_pos⟩ := by
  rw [dotProduct_comm, expandVecV_dotProduct_expandVecW]
end BlockVectors

/-! ### Binary Block Parity-Check Matrices $(H_X, H_Z)$ and Code/Dual Equivalences -/

section BlockMatrices
variable {Fq M M₁ M₂ N : Type*} [Field Fq] [Algebra (ZMod 2) Fq] (pb : PowerBasis (ZMod 2) Fq)

/-- Binary $X$-type block parity-check matrix $H_X$ obtained from $H_\Gamma$ via `companionRep`. -/
noncomputable def expandCompanionX (H_Γ : Matrix M N Fq) :
    Matrix (M × Fin pb.dim) (N × Fin pb.dim) (ZMod 2) :=
  Matrix.of fun p q ↦ companionRep pb (H_Γ p.1 q.1) p.2 q.2

lemma expandCompanionX_def (H_Γ : Matrix M N Fq) :
    expandCompanionX pb H_Γ = Matrix.of fun p q ↦ companionRep pb (H_Γ p.1 q.1) p.2 q.2 := by rfl
@[simp, grind =] lemma expandCompanionX_apply (H_Γ : Matrix M N Fq)
    (p : M × Fin pb.dim) (q : N × Fin pb.dim) :
    expandCompanionX pb H_Γ p q = companionRep pb (H_Γ p.1 q.1) p.2 q.2 := by rfl

/-- Binary $Z$-type block parity-check matrix $H_Z$ obtained from $H_\Delta$ via
`companionTransposeRep`. -/
noncomputable def expandCompanionZ (H_Δ : Matrix M N Fq) :
    Matrix (M × Fin pb.dim) (N × Fin pb.dim) (ZMod 2) :=
  Matrix.of fun p q ↦ companionTransposeRep pb (H_Δ p.1 q.1) p.2 q.2

lemma expandCompanionZ_def (H_Δ : Matrix M N Fq) :
    expandCompanionZ pb H_Δ =
      Matrix.of fun p q ↦ companionTransposeRep pb (H_Δ p.1 q.1) p.2 q.2 := by rfl
@[simp, grind =] lemma expandCompanionZ_apply (H_Δ : Matrix M N Fq)
    (p : M × Fin pb.dim) (q : N × Fin pb.dim) :
    expandCompanionZ pb H_Δ p q = companionTransposeRep pb (H_Δ p.1 q.1) p.2 q.2 := by rfl

@[simp, grind =] theorem expandCompanionX_eq_zero_iff (H_Γ : Matrix M N Fq) :
    expandCompanionX pb H_Γ = 0 ↔ H_Γ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext p q; simp⟩
  ext i j; rw [Matrix.zero_apply]; apply companionRep_injective pb; rw [map_zero]
  ext r c; exact congrArg (fun K ↦ K (i, r) (j, c)) h

@[simp, grind =] theorem expandCompanionZ_eq_zero_iff (H_Δ : Matrix M N Fq) :
    expandCompanionZ pb H_Δ = 0 ↔ H_Δ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext p q; simp⟩
  ext i j; rw [Matrix.zero_apply]; apply companionTransposeRep_injective pb; rw [map_zero]
  ext r c; exact congrArg (fun K ↦ K (i, r) (j, c)) h

section FintypeCols
variable [Fintype N]

/-- Block-product formula $H_X H_Z^\top = \mathrm{expandCompanionX}(H_\Gamma H_\Delta^\top)$. -/
theorem expandCompanionX_mul_transpose_expandCompanionZ
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    expandCompanionX pb H_Γ * (expandCompanionZ pb H_Δ)ᵀ =
      expandCompanionX pb (H_Γ * H_Δᵀ) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, expandCompanionX_apply, Matrix.mul_apply]
  have hinner : ∀ k : N,
      (∑ s : Fin pb.dim,
        expandCompanionX pb H_Γ (i, r) (k, s) * (expandCompanionZ pb H_Δ)ᵀ (k, s) (j, c)) =
        companionRep pb (H_Γ i k * H_Δ j k) r c := fun k ↦ by
    simp_rw [Matrix.transpose_apply, expandCompanionX_apply, expandCompanionZ_apply,
      companionTransposeRep_apply]
    rw [← Matrix.mul_apply, ← companionRep_mul]
  simp_rw [hinner, Matrix.transpose_apply]; rw [map_sum, Matrix.sum_apply]

/-- Row-orthogonality equivalence $H_X H_Z^\top = 0 \iff H_\Gamma H_\Delta^\top = 0$. -/
@[simp, grind =] theorem expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    expandCompanionX pb H_Γ * (expandCompanionZ pb H_Δ)ᵀ = 0 ↔ H_Γ * H_Δᵀ = 0 := by
  rw [expandCompanionX_mul_transpose_expandCompanionZ, expandCompanionX_eq_zero_iff]

@[simp, grind =] theorem expandCompanionZ_mul_transpose_expandCompanionX_eq_zero_iff
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    expandCompanionZ pb H_Δ * (expandCompanionX pb H_Γ)ᵀ = 0 ↔ H_Δ * H_Γᵀ = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero, expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff,
    ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- Syndrome intertwining $H_X \underline{v}(\underline{\xi}) = \underline{v}(H_\Gamma
\underline{\xi})$. -/
@[simp, grind =] theorem expandCompanionX_mulVec_expandVecV (H_Γ : Matrix M N Fq) (ξ : N → Fq) :
    (expandCompanionX pb H_Γ).mulVec (expandVecV pb N ξ) = expandVecV pb M (H_Γ.mulVec ξ) := by
  ext ⟨i, r⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, expandVecV_apply,
    Matrix.mulVec, dotProduct]
  simp_rw [show ∀ j : N, (∑ c : Fin pb.dim, expandCompanionX pb H_Γ (i, r) (j, c) *
      expandVecV pb N ξ (j, c)) = coordVecV pb (H_Γ i j * ξ j) r from fun j ↦
      congrFun (companionRep_mulVec_coordVecV pb (H_Γ i j) (ξ j)) r]
  rw [← Finset.sum_apply, ← map_sum (coordVecV pb)]

/-- Syndrome intertwining $H_Z \underline{w}(\underline{\zeta}) = \underline{w}(H_\Delta
\underline{\zeta})$. -/
@[simp, grind =] theorem expandCompanionZ_mulVec_expandVecW (H_Δ : Matrix M N Fq) (ζ : N → Fq) :
    (expandCompanionZ pb H_Δ).mulVec (expandVecW pb N ζ) = expandVecW pb M (H_Δ.mulVec ζ) := by
  ext ⟨i, r⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, expandVecW_apply,
    Matrix.mulVec, dotProduct]
  simp_rw [show ∀ j : N, (∑ c : Fin pb.dim, expandCompanionZ pb H_Δ (i, r) (j, c) *
      expandVecW pb N ζ (j, c)) = coordVecW pb (H_Δ i j * ζ j) r from fun j ↦
      congrFun (companionTransposeRep_mulVec_coordVecW pb (H_Δ i j) (ζ j)) r]
  rw [← Finset.sum_apply, ← map_sum (coordVecW pb)]

theorem expandCompanionX_mulVec_expandVecV_eq_iff
    (H_Γ : Matrix M N Fq) (ξ : N → Fq) (σ : M → Fq) :
    (expandCompanionX pb H_Γ).mulVec (expandVecV pb N ξ) = expandVecV pb M σ ↔
      H_Γ.mulVec ξ = σ := by
  rw [expandCompanionX_mulVec_expandVecV, (expandVecV pb M).injective.eq_iff]
theorem expandCompanionZ_mulVec_expandVecW_eq_iff
    (H_Δ : Matrix M N Fq) (ζ : N → Fq) (τ : M → Fq) :
    (expandCompanionZ pb H_Δ).mulVec (expandVecW pb N ζ) = expandVecW pb M τ ↔
      H_Δ.mulVec ζ = τ := by
  rw [expandCompanionZ_mulVec_expandVecW, (expandVecW pb M).injective.eq_iff]

/-- Theorem 2(1): binary code membership equivalence $\underline{v}(\underline{\xi}) \in C_X \iff
\underline{\xi} \in C_\Gamma$. -/
@[grind =] theorem mem_checkedBy_expandCompanionX_iff
    (H_Γ : Matrix M N Fq) (ξ : N → Fq) :
    expandVecV pb N ξ ∈ (expandCompanionX pb H_Γ).checkedBy ↔ ξ ∈ H_Γ.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, expandCompanionX_mulVec_expandVecV,
    map_eq_zero_iff (expandVecV pb M) (expandVecV pb M).injective]

/-- Theorem 2(2): binary code membership equivalence $\underline{w}(\underline{\zeta}) \in C_Z \iff
\underline{\zeta} \in C_\Delta$. -/
@[grind =] theorem mem_checkedBy_expandCompanionZ_iff
    (H_Δ : Matrix M N Fq) (ζ : N → Fq) :
    expandVecW pb N ζ ∈ (expandCompanionZ pb H_Δ).checkedBy ↔ ζ ∈ H_Δ.checkedBy := by
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, expandCompanionZ_mulVec_expandVecW,
    map_eq_zero_iff (expandVecW pb M) (expandVecW pb M).injective]

/-- Dual code membership equivalence $\underline{w}(\underline{\zeta}) \in C_X^\perp \iff
\underline{\zeta} \in C_\Gamma^\perp$. -/
@[grind =] theorem mem_euclideanDual_checkedBy_expandCompanionX_iff
    (H_Γ : Matrix M N Fq) (ζ : N → Fq) :
    expandVecW pb N ζ ∈ (expandCompanionX pb H_Γ).checkedBy.euclideanDual ↔
      ζ ∈ H_Γ.checkedBy.euclideanDual := by
  rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual,
    (expandVecV pb N).surjective.forall]
  simp only [mem_checkedBy_expandCompanionX_iff, expandVecV_dotProduct_expandVecW]
  refine ⟨fun h ξ hξ ↦ (forall_coordVecV_mul_zero_eq_zero_iff pb _).mp fun lam ↦ ?_,
    fun h ξ hξ ↦ by rw [h ξ hξ, map_zero, Pi.zero_apply]⟩
  simpa only [smul_dotProduct, smul_eq_mul] using h (lam • ξ) (Submodule.smul_mem _ lam hξ)

/-- Dual code membership equivalence $\underline{v}(\underline{\xi}) \in C_Z^\perp \iff
\underline{\xi} \in C_\Delta^\perp$. -/
@[grind =] theorem mem_euclideanDual_checkedBy_expandCompanionZ_iff
    (H_Δ : Matrix M N Fq) (ξ : N → Fq) :
    expandVecV pb N ξ ∈ (expandCompanionZ pb H_Δ).checkedBy.euclideanDual ↔
      ξ ∈ H_Δ.checkedBy.euclideanDual := by
  rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual,
    (expandVecW pb N).surjective.forall]
  simp only [mem_checkedBy_expandCompanionZ_iff, expandVecW_dotProduct_expandVecV]
  refine ⟨fun h ζ hζ ↦ (forall_coordVecV_mul_zero_eq_zero_iff pb _).mp fun lam ↦ ?_,
    fun h ζ hζ ↦ by rw [dotProduct_comm, h ζ hζ, map_zero, Pi.zero_apply]⟩
  simpa only [dotProduct_comm ξ (lam • ζ), smul_dotProduct, smul_eq_mul] using
    h (lam • ζ) (Submodule.smul_mem _ lam hζ)

theorem checkedBy_expandCompanionX_eq_map (H_Γ : Matrix M N Fq) :
    (expandCompanionX pb H_Γ).checkedBy =
      (H_Γ.checkedBy.restrictScalars (ZMod 2)).map (expandVecV pb N).toLinearMap := by
  ext x; rw [Submodule.mem_map_equiv]
  change x ∈ (expandCompanionX pb H_Γ).checkedBy ↔ (expandVecV pb N).symm x ∈ H_Γ.checkedBy
  rw [← mem_checkedBy_expandCompanionX_iff pb H_Γ, LinearEquiv.apply_symm_apply]
theorem checkedBy_expandCompanionZ_eq_map (H_Δ : Matrix M N Fq) :
    (expandCompanionZ pb H_Δ).checkedBy =
      (H_Δ.checkedBy.restrictScalars (ZMod 2)).map (expandVecW pb N).toLinearMap := by
  ext z; rw [Submodule.mem_map_equiv]
  change z ∈ (expandCompanionZ pb H_Δ).checkedBy ↔ (expandVecW pb N).symm z ∈ H_Δ.checkedBy
  rw [← mem_checkedBy_expandCompanionZ_iff pb H_Δ, LinearEquiv.apply_symm_apply]

/-- Dual-code containment equivalence $C_X^\perp \le C_Z \iff C_\Gamma^\perp \le C_\Delta$. -/
@[grind =] theorem checkedBy_expandCompanionX_euclideanDual_le_iff
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    (expandCompanionX pb H_Γ).checkedBy.euclideanDual ≤ (expandCompanionZ pb H_Δ).checkedBy ↔
      H_Γ.checkedBy.euclideanDual ≤ H_Δ.checkedBy := by
  rw [IsConcreteLE.le_iff, IsConcreteLE.le_iff, (expandVecW pb N).surjective.forall]
  simp only [mem_euclideanDual_checkedBy_expandCompanionX_iff, mem_checkedBy_expandCompanionZ_iff]

/-- Symmetric dual-code containment $C_Z^\perp \le C_X \iff C_\Delta^\perp \le C_\Gamma$. -/
@[grind =] theorem checkedBy_expandCompanionZ_euclideanDual_le_iff
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    (expandCompanionZ pb H_Δ).checkedBy.euclideanDual ≤ (expandCompanionX pb H_Γ).checkedBy ↔
      H_Δ.checkedBy.euclideanDual ≤ H_Γ.checkedBy := by
  rw [IsConcreteLE.le_iff, IsConcreteLE.le_iff, (expandVecV pb N).surjective.forall]
  simp only [mem_euclideanDual_checkedBy_expandCompanionZ_iff, mem_checkedBy_expandCompanionX_iff]
end FintypeCols
end BlockMatrices

/-! ### Directional and Overall CSS Minimum Distances -/

section GeneralCss
variable {ι : Type*} [Fintype ι]

/-- Directional CSS minimum distance $\inf_{x \in C_{\mathrm{main}} \setminus
C_{\mathrm{dual}}^\perp} w_H(x) \in \mathbb{N}_\infty$ ($\top$ when $C_{\mathrm{main}} \le
C_{\mathrm{dual}}^\perp$). -/
noncomputable def cssDist (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) : ℕ∞ :=
  sInf ((fun x ↦ (hammingNorm x : ℕ∞)) ''
    ((C_main : Set (ι → ZMod 2)) \ (C_dual.euclideanDual : Set (ι → ZMod 2))))

lemma cssDist_def (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) :
    cssDist C_main C_dual = sInf ((fun x ↦ (hammingNorm x : ℕ∞)) ''
      ((C_main : Set (ι → ZMod 2)) \ (C_dual.euclideanDual : Set (ι → ZMod 2)))) := by rfl

/-- Overall CSS minimum distance $d = \min(d_X, d_Z) \in \mathbb{N}_\infty$. -/
noncomputable def cssMinDist (C_X C_Z : TauCeti.LinearCode (ZMod 2) ι) : ℕ∞ :=
  min (cssDist C_X C_Z) (cssDist C_Z C_X)

lemma cssMinDist_def (C_X C_Z : TauCeti.LinearCode (ZMod 2) ι) :
    cssMinDist C_X C_Z = min (cssDist C_X C_Z) (cssDist C_Z C_X) := by rfl

theorem one_le_cssDist (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) :
    1 ≤ cssDist C_main C_dual := by
  rw [cssDist_def, le_sInf_iff]; rintro _ ⟨x, ⟨_, hx_not_dual⟩, rfl⟩; dsimp only
  have hx0 : x ≠ 0 := fun h0 ↦ hx_not_dual (h0 ▸ C_dual.euclideanDual.zero_mem)
  exact mod_cast Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)

/-- The directional CSS distance `cssDist C_main C_dual` is strictly positive in `ℕ∞`. -/
theorem cssDist_pos (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) : 0 < cssDist C_main C_dual :=
  lt_of_lt_of_le zero_lt_one (one_le_cssDist C_main C_dual)
/-- The overall CSS minimum distance `cssMinDist C_X C_Z` is strictly positive in `ℕ∞`. -/
theorem cssMinDist_pos (C_X C_Z : TauCeti.LinearCode (ZMod 2) ι) : 0 < cssMinDist C_X C_Z :=
  lt_min (cssDist_pos C_X C_Z) (cssDist_pos C_Z C_X)

theorem cssDist_le {C_main C_dual : TauCeti.LinearCode (ZMod 2) ι} {x : ι → ZMod 2}
    (hx : x ∈ C_main) (hx_not : x ∉ C_dual.euclideanDual) :
    cssDist C_main C_dual ≤ (hammingNorm x : ℕ∞) := sInf_le ⟨x, ⟨hx, hx_not⟩, rfl⟩

@[simp, grind =] theorem cssDist_eq_top_iff (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) :
    cssDist C_main C_dual = ⊤ ↔ C_main ≤ C_dual.euclideanDual := by
  refine ⟨fun htop x hx ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hx_not
    exact (ENat.natCast_lt_top (hammingNorm x)).not_ge (htop ▸ cssDist_le hx hx_not)
  · rw [cssDist_def, Set.sdiff_eq_empty.mpr hle, Set.image_empty, sInf_empty]

theorem cssDist_ne_top_iff (C_main C_dual : TauCeti.LinearCode (ZMod 2) ι) :
    cssDist C_main C_dual ≠ ⊤ ↔ ¬ C_main ≤ C_dual.euclideanDual :=
  (cssDist_eq_top_iff C_main C_dual).not
end GeneralCss

section ExpandedCss
variable {Fq M₁ M₂ N : Type*} [Field Fq] [Algebra (ZMod 2) Fq] [Fintype N]

private lemma image_sdiff_eq_of_equiv {α β : Type*} (e : α ≃ β) {S₁ S₂ : Set β} {T₁ T₂ : Set α}
    (h₁ : ∀ a, e a ∈ S₁ ↔ a ∈ T₁) (h₂ : ∀ a, e a ∈ S₂ ↔ a ∈ T₂) :
    S₁ \ S₂ = e '' (T₁ \ T₂) := by
  ext b; obtain ⟨a, rfl⟩ := e.surjective b
  simp only [Set.mem_sdiff, h₁, h₂, Set.mem_image, e.injective.eq_iff, exists_eq_right]

/-- Non-binary characterization of the $X$-sector CSS distance $d_X$ via `expandVecV`. -/
theorem cssDist_checkedBy_expandCompanionX (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    cssDist (expandCompanionX pb H_Γ).checkedBy
        (expandCompanionZ pb H_Δ).checkedBy =
      sInf ((fun ξ ↦ (hammingNorm (expandVecV pb N ξ) : ℕ∞)) ''
        ((H_Γ.checkedBy : Set (N → Fq)) \ (H_Δ.checkedBy.euclideanDual : Set (N → Fq)))) := by
  rw [cssDist_def, image_sdiff_eq_of_equiv (expandVecV pb N).toEquiv
    (fun ξ ↦ mem_checkedBy_expandCompanionX_iff pb H_Γ ξ)
    (fun ξ ↦ mem_euclideanDual_checkedBy_expandCompanionZ_iff pb H_Δ ξ), Set.image_image]
  rfl

/-- Non-binary characterization of the $Z$-sector CSS distance $d_Z$ via `expandVecW`. -/
theorem cssDist_checkedBy_expandCompanionZ (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    cssDist (expandCompanionZ pb H_Δ).checkedBy
        (expandCompanionX pb H_Γ).checkedBy =
      sInf ((fun ζ ↦ (hammingNorm (expandVecW pb N ζ) : ℕ∞)) ''
        ((H_Δ.checkedBy : Set (N → Fq)) \ (H_Γ.checkedBy.euclideanDual : Set (N → Fq)))) := by
  rw [cssDist_def, image_sdiff_eq_of_equiv (expandVecW pb N).toEquiv
    (fun ζ ↦ mem_checkedBy_expandCompanionZ_iff pb H_Δ ζ)
    (fun ζ ↦ mem_euclideanDual_checkedBy_expandCompanionX_iff pb H_Γ ζ), Set.image_image]
  rfl

/-- Overall CSS minimum distance $d = \min(d_X, d_Z)$ for companion-expanded parity-check matrices
$(H_X, H_Z)$. -/
theorem cssMinDist_checkedBy_expandCompanion (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ : Matrix M₁ N Fq) (H_Δ : Matrix M₂ N Fq) :
    cssMinDist (expandCompanionX pb H_Γ).checkedBy
        (expandCompanionZ pb H_Δ).checkedBy =
      min
        (sInf ((fun ξ ↦ (hammingNorm (expandVecV pb N ξ) : ℕ∞)) ''
          ((H_Γ.checkedBy : Set (N → Fq)) \ (H_Δ.checkedBy.euclideanDual : Set (N → Fq)))))
        (sInf ((fun ζ ↦ (hammingNorm (expandVecW pb N ζ) : ℕ∞)) ''
          ((H_Δ.checkedBy : Set (N → Fq)) \ (H_Γ.checkedBy.euclideanDual : Set (N → Fq))))) := by
  rw [cssMinDist_def, cssDist_checkedBy_expandCompanionX pb H_Γ H_Δ,
    cssDist_checkedBy_expandCompanionZ pb H_Γ H_Δ]

/-- Non-binary upper bound on $d_X$ (Section VII.C): any codeword
$\underline{\xi} \in C_\Gamma \setminus C_\Delta^\perp$ bounds
$d_X \le w_H(\underline{v}(\underline{\xi}))$. -/
theorem cssDist_checkedBy_expandCompanionX_le (pb : PowerBasis (ZMod 2) Fq)
    {H_Γ : Matrix M₁ N Fq} {H_Δ : Matrix M₂ N Fq} {ξ : N → Fq}
    (hξ : ξ ∈ H_Γ.checkedBy) (hξ_not : ξ ∉ H_Δ.checkedBy.euclideanDual) :
    cssDist (expandCompanionX pb H_Γ).checkedBy
        (expandCompanionZ pb H_Δ).checkedBy ≤
      (hammingNorm (expandVecV pb N ξ) : ℕ∞) :=
  cssDist_le ((mem_checkedBy_expandCompanionX_iff pb H_Γ ξ).mpr hξ)
    (mt (mem_euclideanDual_checkedBy_expandCompanionZ_iff pb H_Δ ξ).mp hξ_not)

/-- Non-binary upper bound on $d_Z$ (Section VII.C): any codeword
$\underline{\zeta} \in C_\Delta \setminus C_\Gamma^\perp$ bounds
$d_Z \le w_H(\underline{w}(\underline{\zeta}))$. -/
theorem cssDist_checkedBy_expandCompanionZ_le (pb : PowerBasis (ZMod 2) Fq)
    {H_Γ : Matrix M₁ N Fq} {H_Δ : Matrix M₂ N Fq} {ζ : N → Fq}
    (hζ : ζ ∈ H_Δ.checkedBy) (hζ_not : ζ ∉ H_Γ.checkedBy.euclideanDual) :
    cssDist (expandCompanionZ pb H_Δ).checkedBy
        (expandCompanionX pb H_Γ).checkedBy ≤
      (hammingNorm (expandVecW pb N ζ) : ℕ∞) :=
  cssDist_le ((mem_checkedBy_expandCompanionZ_iff pb H_Δ ζ).mpr hζ)
    (mt (mem_euclideanDual_checkedBy_expandCompanionX_iff pb H_Γ ζ).mp hζ_not)
end ExpandedCss

end Papers.arxiv_2506_15636
