module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02613.GreenPreconditioner
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi and Green–Jacobi Preconditioners, Void-DOF Invariance, and Kernel Analysis

Formalization of the diagonal Jacobi preconditioner, void-DOF replacement invariance in PCG,
strided impulse-comb
diagonal extraction, the symmetric Green–Jacobi preconditioner
`J¹/² G J¹/²`, and the nullspace/mean-shift equivalence
analysis (Section 5.3) from Ladecký et al., arXiv:2508.02613
(`Ladecky_et_al_arxiv.tex`), using standard Lean axioms.

## Main declarations

- **Jacobi preconditioner & void-DOF invariance**: `jacobiDiagInv`, `jacobiPrecond`,
  `jacobiPrecondSqrt`,
  `isSymm_jacobiPrecond`, `posDef_jacobiPrecond`, `jacobiPrecondSqrt_mul_self`,
  `posSemidef_row_col_eq_zero_of_diag_eq_zero`, `jacobiPrecond_mul_eq`,
  `jacobiPrecondSqrt_mul_K_mul_eq`, `linearElasticRhs_void_eq_zero`, `jacobi_pcgRun_eq`,
  `greenJacobi_pcgRun_active_eq`.
- **Strided impulse-comb diagonal extraction**:
  `impulseComb`, `HasLinearFEMStencil`, `alg2_extract_diag`, `alg2_num_matvecs`.
- **Green–Jacobi preconditioner & kernel/mean-shift analysis** (`\label{eq:prec_lin_systemJG}`,
  Section 5.3 `\label{sec:kernels}`): `greenJacobiPrecond`,
  `cfcSqrt_jacobiPrecond_eq`, `greenJacobiFFTApply`,
  `greenJacobiFFTApply_eq_greenJacobiPrecond_mulVec`, `isSymm_greenJacobiPrecond`,
  `posSemidef_greenJacobiPrecond`, `ker_greenJacobiPrecond`, `disjoint_orthog_ker_greenJacobi`,
  `ker_greenJacobi_mul`, `green_vs_greenJacobi_solution_diff`, `constTransSubspace`,
  `subtractMean`, `green_vs_greenJacobi_fem_strain_residual_and_mean`,
  `exists_nonuniform_greenJacobi_nonzero_mean`.

## Source correspondence

- `Ladecky_et_al_arxiv.tex:555-642`: `jacobiDiagInv`, `jacobiPrecond`, `jacobiPrecondSqrt`,
  `cfcSqrt_jacobiPrecond_eq`, `posDef_jacobiPrecond`, `jacobiPrecond_mul_eq`,
  `jacobiPrecondSqrt_mul_K_mul_eq`, `linearElasticRhs_void_eq_zero`, `jacobi_pcgRun_eq`,
  `greenJacobi_pcgRun_active_eq`, `impulseComb`, `HasLinearFEMStencil`, `alg2_extract_diag`,
  `alg2_num_matvecs`.
- `Ladecky_et_al_arxiv.tex:643-690`: `greenJacobiPrecond`, `greenJacobiFFTApply`,
  `greenJacobiFFTApply_eq_greenJacobiPrecond_mulVec`, `isSymm_greenJacobiPrecond`,
  `posSemidef_greenJacobiPrecond`.
- `Ladecky_et_al_arxiv.tex:1244-1288`:
  `ker_greenJacobiPrecond`, `disjoint_orthog_ker_greenJacobi`, `ker_greenJacobi_mul`,
  `green_vs_greenJacobi_solution_diff`, `constTransSubspace`, `subtractMean`,
  `green_vs_greenJacobi_fem_strain_residual_and_mean`,
  `exists_nonuniform_greenJacobi_nonzero_mean`.
-/

public section

namespace Papers.arxiv_2508_02613

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### 1. Jacobi Preconditioner, Void-DOF Invariance, and Strided Diagonal Extraction -/

section JacobiPreconditioner

section BasicDefs
variable {ι : Type*}

/-- Element-wise inverse of the diagonal of `K`, replacing zero diagonal entries by `r`. -/
noncomputable def jacobiDiagInv (K : Matrix ι ι ℝ) (r : ℝ) : ι → ℝ :=
  fun i ↦ if K i i = 0 then r else (K i i)⁻¹

theorem jacobiDiagInv_def (K : Matrix ι ι ℝ) (r : ℝ) :
    jacobiDiagInv K r = fun i ↦ if K i i = 0 then r else (K i i)⁻¹ := by
  unfold jacobiDiagInv; rfl

@[simp, grind =]
theorem jacobiDiagInv_apply (K : Matrix ι ι ℝ) (r : ℝ) (i : ι) :
    jacobiDiagInv K r i = if K i i = 0 then r else (K i i)⁻¹ := by
  unfold jacobiDiagInv; rfl

/-- Diagonal Jacobi preconditioner `J = diag(K)⁻¹` with replacement value `r` on void DOFs. -/
noncomputable def jacobiPrecond [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (jacobiDiagInv K r)

theorem jacobiPrecond_def [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) :
    jacobiPrecond K r = Matrix.diagonal (jacobiDiagInv K r) := by
  unfold jacobiPrecond; rfl

@[simp, grind =]
theorem jacobiPrecond_apply [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    jacobiPrecond K r i j = if i = j then jacobiDiagInv K r i else 0 := by
  rw [jacobiPrecond_def, Matrix.diagonal_apply]

/-- Square root `J¹/²` of the diagonal Jacobi preconditioner. -/
noncomputable def jacobiPrecondSqrt [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (jacobiDiagInv K r i))

theorem jacobiPrecondSqrt_def [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) :
    jacobiPrecondSqrt K r = Matrix.diagonal (fun i ↦ Real.sqrt (jacobiDiagInv K r i)) := by
  unfold jacobiPrecondSqrt; rfl

@[simp, grind =]
theorem jacobiPrecondSqrt_apply [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) (i j : ι) :
    jacobiPrecondSqrt K r i j = if i = j then Real.sqrt (jacobiDiagInv K r i) else 0 := by
  rw [jacobiPrecondSqrt_def, Matrix.diagonal_apply]

/-- Symmetry of the diagonal Jacobi preconditioner `jacobiPrecond K r`. -/
theorem isSymm_jacobiPrecond [DecidableEq ι] (K : Matrix ι ι ℝ) (r : ℝ) :
    (jacobiPrecond K r).IsSymm :=
  Matrix.isSymm_diagonal _

end BasicDefs

section FiniteProps
variable {ι : Type*} [Finite ι]

private lemma posSemidef_diag_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (i : ι) :
    0 ≤ K i i := by
  let _ := Fintype.ofFinite ι
  classical
  have h := hK.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa only [star_trivial, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    single_dotProduct, Matrix.col_apply, one_mul] using h

private lemma jacobiDiagInv_nonneg {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {r : ℝ} (hr : 0 ≤ r)
    (i : ι) : 0 ≤ jacobiDiagInv K r i := by
  rw [jacobiDiagInv_apply]
  split_ifs with h
  · exact hr
  · exact inv_nonneg.2 (posSemidef_diag_nonneg hK i)

/-- Positive definiteness of `jacobiPrecond K r` for PSD `K` and positive void replacement
`r > 0`. -/
theorem posDef_jacobiPrecond [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {r : ℝ}
    (hr : 0 < r) : (jacobiPrecond K r).PosDef := by
  rw [jacobiPrecond_def, Matrix.posDef_diagonal_iff]
  intro i
  rw [jacobiDiagInv_apply]
  split_ifs with h
  · exact hr
  · exact inv_pos.2 (lt_of_le_of_ne (posSemidef_diag_nonneg hK i) (Ne.symm h))

/-- A zero diagonal entry of a real PSD matrix forces the entire corresponding row and column to
vanish. -/
theorem posSemidef_row_col_eq_zero_of_diag_eq_zero {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {i : ι} (hii : K i i = 0) (j : ι) : K i j = 0 ∧ K j i = 0 := by
  let _ := Fintype.ofFinite ι
  classical
  have hsym : K j i = K i j := (Matrix.isHermitian_iff_isSymm.1 hK.isHermitian).apply j i |>.symm
  have hij : K i j = 0 := by
    by_contra hne
    let t : ℝ := -(K j j + 1) / (2 * K i j)
    let v : ι → ℝ := t • Pi.single i 1 + Pi.single j 1
    have hnn := hK.dotProduct_mulVec_nonneg v
    have hquad : star v ⬝ᵥ (K *ᵥ v) = 2 * K i j * t + K j j := by
      simp only [v, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, single_dotProduct, Matrix.col_apply, one_mul, hii, hsym]
      ring
    rw [hquad] at hnn
    have h2 : 2 * K i j * t = -(K j j + 1) := by
      simp only [t]; field_simp [mul_ne_zero two_ne_zero hne]
    linarith
  exact ⟨hij, hsym.trans hij⟩

end FiniteProps

section FintypeProps
variable {ι : Type*} [Fintype ι]

/-- Squaring `jacobiPrecondSqrt K r` recovers `jacobiPrecond K r` when `K` is PSD and `r ≥ 0`. -/
theorem jacobiPrecondSqrt_mul_self [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) :
    jacobiPrecondSqrt K r * jacobiPrecondSqrt K r = jacobiPrecond K r := by
  rw [jacobiPrecondSqrt_def, jacobiPrecond_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  exact Real.mul_self_sqrt (jacobiDiagInv_nonneg hK hr i)

/-- Identification of the matrix functional-calculus square root `CFC.sqrt (jacobiPrecond K r)`
with the entrywise diagonal square root `jacobiPrecondSqrt K r`. -/
theorem cfcSqrt_jacobiPrecond_eq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) :
    CFC.sqrt (jacobiPrecond K r) = jacobiPrecondSqrt K r := by
  have hS_psd : (jacobiPrecondSqrt K r).PosSemidef := by
    rw [jacobiPrecondSqrt_def, Matrix.posSemidef_diagonal_iff]
    intro i; exact Real.sqrt_nonneg _
  exact CFC.sqrt_unique (jacobiPrecondSqrt_mul_self hK hr)
    (Matrix.nonneg_iff_posSemidef.2 hS_psd)

/-- Independence of `jacobiPrecond K r * K` from the void-DOF replacement parameter `r`. -/
theorem jacobiPrecond_mul_eq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (r₁ r₂ : ℝ) : jacobiPrecond K r₁ * K = jacobiPrecond K r₂ * K := by
  ext i j
  simp only [Matrix.mul_apply, jacobiPrecond_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, jacobiDiagInv_apply]
  split_ifs with h
  · rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK h j).1, mul_zero, mul_zero]
  · rfl

/-- Independence of `jacobiPrecondSqrt K r * K * jacobiPrecondSqrt K r` from `r`. -/
theorem jacobiPrecondSqrt_mul_K_mul_eq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (r₁ r₂ : ℝ) :
    jacobiPrecondSqrt K r₁ * K * jacobiPrecondSqrt K r₁ =
      jacobiPrecondSqrt K r₂ * K * jacobiPrecondSqrt K r₂ := by
  ext i j
  simp only [Matrix.mul_apply, jacobiPrecondSqrt_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, jacobiDiagInv_apply]
  by_cases hi : K i i = 0
  · rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK hi j).1]; simp
  · by_cases hj : K j j = 0
    · rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK hj i).2]; simp
    · simp [hi, hj]

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {ι' : Type*} [Fintype ι']
    {M : Matrix ι' ι' ℝ} (hM : M.PosSemidef) {v : ι' → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  classical
  ext i
  have hsym := (Matrix.isHermitian_iff_isSymm.1 hM.isHermitian)
  by_contra hne
  let u : ι' → ℝ := Pi.single i 1
  let a : ℝ := u ⬝ᵥ (M *ᵥ u)
  have ha : 0 ≤ a := by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u
  let x : ℝ := (M *ᵥ v) i
  have hx : x ≠ 0 := hne
  let t : ℝ := -x / (a + 1)
  have hnn := hM.dotProduct_mulVec_nonneg (v + t • u)
  have huv : u ⬝ᵥ (M *ᵥ v) = x := by simp [u, single_dotProduct, x]
  have hvu : v ⬝ᵥ (M *ᵥ u) = x := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm, huv]
  have hquad : star (v + t • u) ⬝ᵥ (M *ᵥ (v + t • u)) = 2 * x * t + t ^ 2 * a := by
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv, huv, hvu, a]
    ring
  rw [hquad] at hnn
  have hden : 0 < a + 1 := by linarith
  have hcalc : 2 * x * t + t ^ 2 * a = -(x ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp [t]; field_simp [hden.ne']; ring
  have hneg : -(x ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 := by
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden)
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    linarith [mul_pos hx2 (by linarith : 0 < a + 2)]
  linarith

/-- Any void DOF of `linearElasticStiffness BComp w C` automatically has zero entry in the
linear-elastic load vector `linearElasticRhs BComp w C E`. -/
theorem linearElasticRhs_void_eq_zero {d : ℕ} {Q N : Type*} [Fintype Q] [Finite N]
    [DecidableEq Q] (BComp : Fin d → Q → N → ℝ) {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    {C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ}
    (hC : ∀ q, (C q).PosSemidef) (E : TauCeti.upperTriangle d × Q → ℝ) (i : Fin d × N)
    (hi : linearElasticStiffness BComp w C i i = 0) :
    linearElasticRhs BComp w C E i = 0 := by
  let _ := Fintype.ofFinite N
  classical
  let e : Fin d × N → ℝ := Pi.single i 1
  have hKii : e ⬝ᵥ (stiffnessMat BComp w C *ᵥ e) = 0 := by
    simpa [e, single_dotProduct, linearElasticStiffness_def] using hi
  rw [dotProduct_stiffnessMat_mulVec] at hKii
  have hq0 : ∀ q ∈ (Finset.univ : Finset Q),
      w q * ((fun ij ↦ (gradMat BComp *ᵥ e) (ij, q)) ⬝ᵥ
        (C q *ᵥ (fun ij ↦ (gradMat BComp *ᵥ e) (ij, q)))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (hw q)
        (by simpa only [star_trivial] using (hC q).dotProduct_mulVec_nonneg _)).1 hKii
  have hRHS : linearElasticRhs BComp w C E i =
      -(∑ q : Q, w q * ((C q *ᵥ fun ij ↦ (gradMat BComp *ᵥ e) (ij, q)) ⬝ᵥ
        (fun ij ↦ E (ij, q)))) := by
    rw [linearElasticRhs_def, Pi.neg_apply, neg_inj]
    calc ((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E))) i
        = e ⬝ᵥ ((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E))) := by
          simp [e, single_dotProduct]
      _ = (gradMat BComp *ᵥ e) ⬝ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E)) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = ∑ q : Q, w q * ((fun ij ↦ (gradMat BComp *ᵥ e) (ij, q)) ⬝ᵥ
            (C q *ᵥ fun ij ↦ E (ij, q))) := by
          rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          have hwq : (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E)) (ij, q) =
              w q * (tangentBlockMat C *ᵥ E) (ij, q) := by
            rw [quadWeightMat_def, Matrix.mulVec_diagonal]
          have hcb : (tangentBlockMat C *ᵥ E) (ij, q) = (C q *ᵥ fun kl ↦ E (kl, q)) ij := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm, Matrix.mulVec,
              dotProduct, Finset.sum_eq_single q]
            · simp [tangentBlockMat_apply]
            · intro q' _ hq'; simp [tangentBlockMat_apply, Ne.symm hq']
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hwq, hcb]; ring
      _ = ∑ q : Q, w q * ((C q *ᵥ fun ij ↦ (gradMat BComp *ᵥ e) (ij, q)) ⬝ᵥ
            (fun ij ↦ E (ij, q))) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hsym := (Matrix.isHermitian_iff_isSymm.1 (hC q).isHermitian).eq
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  rw [hRHS, neg_eq_zero]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rcases mul_eq_zero.1 (hq0 q (Finset.mem_univ q)) with hwq | hCq
  · rw [hwq, zero_mul]
  · rw [posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero (hC q) hCq, zero_dotProduct, mul_zero]

/-- Complete invariance of all Jacobi-PCG iterates, residuals, and directions under changing the
void-DOF replacement parameter `r`. -/
theorem jacobi_pcgRun_eq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {f : ι → ℝ} (hf : ∀ i, K i i = 0 → f i = 0) (r₁ r₂ : ℝ) (k : ℕ) :
    K.pcgRun (jacobiPrecond K r₁) (-f) 0 k = K.pcgRun (jacobiPrecond K r₂) (-f) 0 k := by
  have hS_eq : ∀ v : ι → ℝ, (∀ i, K i i = 0 → v i = 0) →
      jacobiPrecond K r₁ *ᵥ v = jacobiPrecond K r₂ *ᵥ v := fun v hv ↦ by
    ext i; simp only [jacobiPrecond_def, Matrix.mulVec_diagonal, jacobiDiagInv_apply]
    split_ifs with h
    · rw [hv i h, mul_zero, mul_zero]
    · rfl
  have hK_void : ∀ w : ι → ℝ, ∀ i, K i i = 0 → (K *ᵥ w) i = 0 := fun w i hi ↦
    Finset.sum_eq_zero fun j _ ↦ by
      dsimp only
      rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK hi j).1, zero_mul]
  have hinv : ∀ m : ℕ,
      K.pcgRun (jacobiPrecond K r₁) (-f) 0 m = K.pcgRun (jacobiPrecond K r₂) (-f) 0 m ∧
      (∀ i, K i i = 0 → (K.pcgRun (jacobiPrecond K r₁) (-f) 0 m).r i = 0) := by
    intro m
    induction m with
    | zero =>
      have hf0 : ∀ i, K i i = 0 → (-f) i = 0 := fun i hi ↦ by simp [hf i hi]
      refine ⟨?_, ?_⟩
      · simp [Matrix.pcgRun_zero, Matrix.pcgInit_def, hS_eq (-f) hf0]
      · intro i hi; simp [Matrix.pcgRun_zero, hf0 i hi]
    | succ m ih =>
      rcases ih with ⟨hst, hr_void⟩
      set st1 := K.pcgRun (jacobiPrecond K r₁) (-f) 0 m
      set st2 := K.pcgRun (jacobiPrecond K r₂) (-f) 0 m
      have hSr : jacobiPrecond K r₁ *ᵥ st1.r = jacobiPrecond K r₂ *ᵥ st2.r := by
        rw [hst]; exact hS_eq st2.r (by rw [← hst]; exact hr_void)
      have hα : st1.alpha K (jacobiPrecond K r₁) = st2.alpha K (jacobiPrecond K r₂) := by
        rw [Matrix.PCGState.alpha_def, Matrix.PCGState.alpha_def, hSr, hst]
      have hy' : st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p =
          st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p := by rw [hα, hst]
      have hr' : -f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p) =
          -f + K *ᵥ (st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p) := by rw [hy']
      have hr'_void : ∀ i, K i i = 0 →
          (-f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p)) i = 0 := fun i hi ↦ by
        simp [hf i hi, hK_void _ i hi]
      have hSr' : jacobiPrecond K r₁ *ᵥ
            (-f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p)) =
          jacobiPrecond K r₂ *ᵥ
            (-f + K *ᵥ (st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p)) := by
        rw [hr']; exact hS_eq _ (by rw [← hr']; exact hr'_void)
      have hβ : Matrix.pcgBeta (jacobiPrecond K r₁) st1.r
            (-f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p)) =
          Matrix.pcgBeta (jacobiPrecond K r₂) st2.r
            (-f + K *ᵥ (st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p)) := by
        rw [Matrix.pcgBeta_def, Matrix.pcgBeta_def, hSr, hSr', hr', hst]
      have hp' : -(jacobiPrecond K r₁ *ᵥ
            (-f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p))) +
          Matrix.pcgBeta (jacobiPrecond K r₁) st1.r
            (-f + K *ᵥ (st1.y + st1.alpha K (jacobiPrecond K r₁) • st1.p)) • st1.p =
          -(jacobiPrecond K r₂ *ᵥ
            (-f + K *ᵥ (st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p))) +
          Matrix.pcgBeta (jacobiPrecond K r₂) st2.r
            (-f + K *ᵥ (st2.y + st2.alpha K (jacobiPrecond K r₂) • st2.p)) • st2.p := by
        rw [hSr', hβ, hst]
      refine ⟨?_, hr'_void⟩
      simp only [Matrix.pcgRun_succ, Matrix.pcgStep_def]
      exact Matrix.PCGState.ext hy' hr' hp'
  exact (hinv k).1

private lemma pcgRun_active_eq_of_precond_active_eq {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (M₁ M₂ : Matrix ι ι ℝ) {f : ι → ℝ} (hf : ∀ i, K i i = 0 → f i = 0)
    (hM_act : ∀ v : ι → ℝ, (∀ i, K i i = 0 → v i = 0) →
      ∀ i, K i i ≠ 0 → (M₁ *ᵥ v) i = (M₂ *ᵥ v) i) (k : ℕ) :
    (K.pcgRun M₁ (-f) 0 k).r = (K.pcgRun M₂ (-f) 0 k).r ∧
    (∀ i, K i i ≠ 0 → (K.pcgRun M₁ (-f) 0 k).y i = (K.pcgRun M₂ (-f) 0 k).y i) ∧
    (∀ i, K i i ≠ 0 → (K.pcgRun M₁ (-f) 0 k).p i = (K.pcgRun M₂ (-f) 0 k).p i) := by
  classical
  have hdot_M : ∀ v : ι → ℝ, (∀ i, K i i = 0 → v i = 0) →
      v ⬝ᵥ (M₁ *ᵥ v) = v ⬝ᵥ (M₂ *ᵥ v) := fun v hv ↦
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : K i i = 0
      · rw [hv i hi, zero_mul, zero_mul]
      · rw [hM_act v hv i hi]
  have hK_act : ∀ p₁ p₂ : ι → ℝ, (∀ i, K i i ≠ 0 → p₁ i = p₂ i) → K *ᵥ p₁ = K *ᵥ p₂ :=
    fun p₁ p₂ hp ↦ by
      ext i; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      by_cases hj : K j j = 0
      · rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK hj i).2, zero_mul, zero_mul]
      · rw [hp j hj]
  have hK_void : ∀ w : ι → ℝ, ∀ i, K i i = 0 → (K *ᵥ w) i = 0 := fun w i hi ↦
    Finset.sum_eq_zero fun j _ ↦ by
      dsimp only
      rw [(posSemidef_row_col_eq_zero_of_diag_eq_zero hK hi j).1, zero_mul]
  have hinv : ∀ m : ℕ,
      (K.pcgRun M₁ (-f) 0 m).r = (K.pcgRun M₂ (-f) 0 m).r ∧
      (∀ i, K i i = 0 → (K.pcgRun M₁ (-f) 0 m).r i = 0) ∧
      (∀ i, K i i ≠ 0 → (K.pcgRun M₁ (-f) 0 m).y i = (K.pcgRun M₂ (-f) 0 m).y i) ∧
      (∀ i, K i i ≠ 0 → (K.pcgRun M₁ (-f) 0 m).p i = (K.pcgRun M₂ (-f) 0 m).p i) := by
    intro m
    induction m with
    | zero =>
      have hf0 : ∀ i, K i i = 0 → (-f) i = 0 := fun i hi ↦ by simp [hf i hi]
      refine ⟨rfl, ?_, fun _ _ ↦ rfl, fun i hi ↦ ?_⟩
      · intro i hi; simp [Matrix.pcgRun_zero, hf0 i hi]
      · simp [Matrix.pcgRun_zero, Matrix.pcgInit_def, hM_act (-f) hf0 i hi]
    | succ m ih =>
      rcases ih with ⟨hr_eq, hr_void, hy_act, hp_act⟩
      set st1 := K.pcgRun M₁ (-f) 0 m
      set st2 := K.pcgRun M₂ (-f) 0 m
      have hKp : K *ᵥ st1.p = K *ᵥ st2.p := hK_act st1.p st2.p hp_act
      have hpKp : st1.p ⬝ᵥ (K *ᵥ st1.p) = st2.p ⬝ᵥ (K *ᵥ st2.p) :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : K i i = 0
          · rw [hK_void st1.p i hi, hK_void st2.p i hi, mul_zero, mul_zero]
          · rw [hp_act i hi, hKp]
      have hα : st1.alpha K M₁ = st2.alpha K M₂ := by
        rw [Matrix.PCGState.alpha_def, Matrix.PCGState.alpha_def, ← hr_eq,
          hdot_M st1.r hr_void, hpKp]
      have hy'_act : ∀ i, K i i ≠ 0 →
          (K.pcgRun M₁ (-f) 0 (m + 1)).y i = (K.pcgRun M₂ (-f) 0 (m + 1)).y i :=
        fun i hi ↦ by
          simp only [Matrix.pcgRun_succ, Matrix.pcgStep_def, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [hy_act i hi, hp_act i hi, hα]
      have hKy' : K *ᵥ (K.pcgRun M₁ (-f) 0 (m + 1)).y =
          K *ᵥ (K.pcgRun M₂ (-f) 0 (m + 1)).y := hK_act _ _ hy'_act
      have hr'_eq : (K.pcgRun M₁ (-f) 0 (m + 1)).r = (K.pcgRun M₂ (-f) 0 (m + 1)).r := by
        rw [Matrix.pcgRun_r_eq, Matrix.pcgRun_r_eq, hKy']
      have hr'_void : ∀ i, K i i = 0 → (K.pcgRun M₁ (-f) 0 (m + 1)).r i = 0 := fun i hi ↦ by
        rw [Matrix.pcgRun_r_eq]; simp [hf i hi, hK_void _ i hi]
      have hβ : Matrix.pcgBeta M₁ st1.r (K.pcgRun M₁ (-f) 0 (m + 1)).r =
          Matrix.pcgBeta M₂ st2.r (K.pcgRun M₂ (-f) 0 (m + 1)).r := by
        rw [Matrix.pcgBeta_def, Matrix.pcgBeta_def, ← hr_eq, hdot_M st1.r hr_void, ← hr'_eq,
          hdot_M _ hr'_void]
      have hp'_act : ∀ i, K i i ≠ 0 →
          (K.pcgRun M₁ (-f) 0 (m + 1)).p i = (K.pcgRun M₂ (-f) 0 (m + 1)).p i :=
        fun i hi ↦ by
          simp only [Matrix.pcgRun_p_succ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          rw [hβ, ← hr'_eq, hM_act _ hr'_void i hi, hp_act i hi]
      exact ⟨hr'_eq, hr'_void, hy'_act, hp'_act⟩
  rcases hinv k with ⟨hr, _, hy, hp⟩
  exact ⟨hr, hy, hp⟩

/-- Invariance of all residuals and all active-DOF iterates and search directions of Green–Jacobi
PCG under changing the void-DOF replacement value `r`. -/
theorem greenJacobi_pcgRun_active_eq [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (G : Matrix ι ι ℝ) {f : ι → ℝ} (hf : ∀ i, K i i = 0 → f i = 0) (r₁ r₂ : ℝ) (k : ℕ) :
    let M := fun r ↦ jacobiPrecondSqrt K r * G * jacobiPrecondSqrt K r
    (K.pcgRun (M r₁) (-f) 0 k).r = (K.pcgRun (M r₂) (-f) 0 k).r ∧
    (∀ i, K i i ≠ 0 → (K.pcgRun (M r₁) (-f) 0 k).y i = (K.pcgRun (M r₂) (-f) 0 k).y i) ∧
    (∀ i, K i i ≠ 0 → (K.pcgRun (M r₁) (-f) 0 k).p i = (K.pcgRun (M r₂) (-f) 0 k).p i) := by
  have hJhalf_void : ∀ v : ι → ℝ, (∀ i, K i i = 0 → v i = 0) →
      jacobiPrecondSqrt K r₁ *ᵥ v = jacobiPrecondSqrt K r₂ *ᵥ v := fun v hv ↦ by
    ext i; simp only [jacobiPrecondSqrt_def, Matrix.mulVec_diagonal, jacobiDiagInv_apply]
    split_ifs with h
    · rw [hv i h, mul_zero, mul_zero]
    · rfl
  refine pcgRun_active_eq_of_precond_active_eq hK _ _ hf (fun v hv i hi ↦ ?_) k
  dsimp only
  simp only [← Matrix.mulVec_mulVec]
  rw [hJhalf_void v hv]
  simp only [jacobiPrecondSqrt_def, Matrix.mulVec_diagonal, jacobiDiagInv_apply]
  split_ifs with h
  · exact absurd h hi
  · rfl

end FintypeProps

section StridedExtraction

/-- Strided Dirac impulse comb on an even grid `N γ = 2 * M γ` for component `α` and parity
offset `off`. -/
def impulseComb {d : ℕ} (M : Fin d → ℕ) (α : Fin d) (off : Fin d → ZMod 2) :
    Fin d × TorusGrid (fun γ ↦ 2 * M γ) → ℝ :=
  fun (β, p) ↦ if β = α ∧ ∀ γ, (p γ).val % 2 = (off γ).val then 1 else 0

theorem impulseComb_def {d : ℕ} (M : Fin d → ℕ) (α : Fin d) (off : Fin d → ZMod 2) :
    impulseComb M α off =
      fun (β, p) ↦ if β = α ∧ ∀ γ, (p γ).val % 2 = (off γ).val then 1 else 0 := by
  unfold impulseComb; rfl

@[simp, grind =]
theorem impulseComb_apply {d : ℕ} (M : Fin d → ℕ) (α : Fin d) (off : Fin d → ZMod 2)
    (β : Fin d) (p : TorusGrid (fun γ ↦ 2 * M γ)) :
    impulseComb M α off (β, p) =
      if β = α ∧ ∀ γ, (p γ).val % 2 = (off γ).val then 1 else 0 := by
  unfold impulseComb; rfl

/-- Nearest-neighbor sparsity stencil of piecewise linear finite elements on an even periodic
torus grid. -/
def HasLinearFEMStencil {d : ℕ} (M : Fin d → ℕ)
    (K : Matrix (Fin d × TorusGrid (fun γ ↦ 2 * M γ))
      (Fin d × TorusGrid (fun γ ↦ 2 * M γ)) ℝ) : Prop :=
  ∀ α p q, K (α, p) (α, q) ≠ 0 → ∀ γ, p γ - q γ = 0 ∨ p γ - q γ = 1 ∨ p γ - q γ = -1

theorem hasLinearFEMStencil_def {d : ℕ} (M : Fin d → ℕ)
    (K : Matrix (Fin d × TorusGrid (fun γ ↦ 2 * M γ))
      (Fin d × TorusGrid (fun γ ↦ 2 * M γ)) ℝ) :
    HasLinearFEMStencil M K =
      ∀ α p q, K (α, p) (α, q) ≠ 0 →
        ∀ γ, p γ - q γ = 0 ∨ p γ - q γ = 1 ∨ p γ - q γ = -1 := by
  unfold HasLinearFEMStencil; rfl

@[simp, grind =]
theorem hasLinearFEMStencil_iff {d : ℕ} (M : Fin d → ℕ)
    (K : Matrix (Fin d × TorusGrid (fun γ ↦ 2 * M γ))
      (Fin d × TorusGrid (fun γ ↦ 2 * M γ)) ℝ) :
    HasLinearFEMStencil M K ↔
      ∀ α p q, K (α, p) (α, q) ≠ 0 →
        ∀ γ, p γ - q γ = 0 ∨ p γ - q γ = 1 ∨ p γ - q γ = -1 := by
  unfold HasLinearFEMStencil; exact Iff.rfl

/-- Exact diagonal extraction via a strided impulse comb under nearest-neighbor FEM stencil
sparsity on an even periodic grid. -/
theorem alg2_extract_diag {d : ℕ} {M : Fin d → ℕ} [∀ γ, NeZero (2 * M γ)]
    {K : Matrix (Fin d × TorusGrid (fun γ ↦ 2 * M γ))
      (Fin d × TorusGrid (fun γ ↦ 2 * M γ)) ℝ}
    (hK : HasLinearFEMStencil M K) (α : Fin d) (off : Fin d → ZMod 2)
    {p : TorusGrid (fun γ ↦ 2 * M γ)} (hp : ∀ γ, (p γ).val % 2 = (off γ).val) :
    (K *ᵥ impulseComb M α off) (α, p) = K (α, p) (α, p) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single p]
    · simp [hp]
    · intro q _ hqp
      by_cases hq : ∀ γ, (q γ).val % 2 = (off γ).val
      · have hzero : K (α, p) (α, q) = 0 := by
          by_contra hne
          have hst := hK α p q hne
          apply hqp
          ext γ
          have hpar : ZMod.castHom (dvd_mul_right 2 (M γ)) (ZMod 2) (p γ - q γ) = 0 := by
            rw [map_sub, sub_eq_zero]
            have hz : ∀ x : ZMod (2 * M γ),
                ZMod.castHom (dvd_mul_right 2 (M γ)) (ZMod 2) x = ((x.val % 2 : ℕ) : ZMod 2) :=
              fun x ↦ by
                have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
                conv_lhs =>
                  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.div_add_mod x.val 2,
                    Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
            rw [hz, hz, hp γ, hq γ]
          rcases hst γ with h0 | h1 | hm1
          · exact (sub_eq_zero.1 h0).symm
          · rw [h1, map_one] at hpar; exact absurd hpar one_ne_zero
          · rw [hm1, map_neg, map_one] at hpar
            have h10 : (1 : ZMod 2) = 0 := by simp at hpar
            exact absurd h10 one_ne_zero
        simp [hzero]
      · simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  · intro β _ hβα
    exact Finset.sum_eq_zero fun q _ ↦ by simp [hβα]
  · intro hmem; exact absurd (Finset.mem_univ α) hmem

/-- Number of matrix-vector products `d * 2 ^ d` required to extract the full diagonal via
strided impulse combs. -/
theorem alg2_num_matvecs (d : ℕ) : Fintype.card (Fin d × (Fin d → ZMod 2)) = d * 2 ^ d := by
  simp [ZMod.card]

end StridedExtraction

end JacobiPreconditioner

/-! ### 2. Green–Jacobi Preconditioner and Kernel Analysis -/

section GreenJacobiAndKernels

section CoreOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric Green–Jacobi preconditioner `J¹/² G J¹/²`. -/
noncomputable def greenJacobiPrecond (J G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt J * G * CFC.sqrt J

theorem greenJacobiPrecond_def (J G : Matrix ι ι ℝ) :
    greenJacobiPrecond J G = CFC.sqrt J * G * CFC.sqrt J := by
  unfold greenJacobiPrecond; rfl

/-- Symmetry of `greenJacobiPrecond J G` when `G` is symmetric. -/
theorem isSymm_greenJacobiPrecond (J : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.IsSymm) :
    (greenJacobiPrecond J G).IsSymm := by
  have hS := isSymm_cfcSqrt J
  rw [Matrix.IsSymm, greenJacobiPrecond_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, hS.eq, hG.eq, ← Matrix.mul_assoc]

/-- Positive semidefiniteness of `greenJacobiPrecond J G` when `G` is PSD. -/
theorem posSemidef_greenJacobiPrecond (J : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    (greenJacobiPrecond J G).PosSemidef := by
  rw [greenJacobiPrecond_def]
  have hS : (CFC.sqrt J)ᴴ = CFC.sqrt J := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_cfcSqrt J).eq]
  have h := hG.mul_mul_conjTranspose_same (CFC.sqrt J)
  rwa [hS] at h

/-- Kernel characterization `ker(J¹/² G J¹/²) = J⁻¹/² E₀` when `J` is SPD and `ker G = E₀`. -/
theorem ker_greenJacobiPrecond {J G : Matrix ι ι ℝ} (hJ : J.PosDef)
    {E₀ : Submodule ℝ (ι → ℝ)} (hkerG : ∀ v, G *ᵥ v = 0 ↔ v ∈ E₀) (w : ι → ℝ) :
    greenJacobiPrecond J G *ᵥ w = 0 ↔ CFC.sqrt J *ᵥ w ∈ E₀ := by
  have hS_inj : Function.Injective (CFC.sqrt J).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (isUnit_cfcSqrt_of_posDef hJ)
  rw [greenJacobiPrecond_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hw
    have hG0 : G *ᵥ (CFC.sqrt J *ᵥ w) = 0 := hS_inj (by simpa [Matrix.mulVec_zero] using hw)
    exact (hkerG _).1 hG0
  · intro hw
    rw [(hkerG _).2 hw, Matrix.mulVec_zero]

/-- Disjointness of `E₀^⊥` and `ker(J¹/² G J¹/²)`: no nonzero vector orthogonal to `E₀` lies
in the kernel of the Green–Jacobi preconditioner. -/
theorem disjoint_orthog_ker_greenJacobi {J G : Matrix ι ι ℝ} (hJ : J.PosDef)
    {E₀ : Submodule ℝ (ι → ℝ)} (hkerG : ∀ v, G *ᵥ v = 0 ↔ v ∈ E₀) {w : ι → ℝ}
    (hw_orth : ∀ e ∈ E₀, e ⬝ᵥ w = 0) (hw_ker : greenJacobiPrecond J G *ᵥ w = 0) :
    w = 0 := by
  have hmem : CFC.sqrt J *ᵥ w ∈ E₀ := (ker_greenJacobiPrecond hJ hkerG w).1 hw_ker
  have hdot : w ⬝ᵥ (CFC.sqrt J *ᵥ w) = 0 := by
    rw [dotProduct_comm]; exact hw_orth _ hmem
  by_contra hne
  have hpos := (posDef_cfcSqrt hJ).dotProduct_mulVec_pos hne
  simp only [star_trivial] at hpos
  exact hpos.ne' hdot

/-- Kernel preservation `ker(J¹/² G J¹/² K) = ker K`. -/
theorem ker_greenJacobi_mul {K J G : Matrix ι ι ℝ} (hK : K.IsSymm) (hJ : J.PosDef)
    {E₀ : Submodule ℝ (ι → ℝ)} (hkerK : ∀ v, K *ᵥ v = 0 ↔ v ∈ E₀)
    (hkerG : ∀ v, G *ᵥ v = 0 ↔ v ∈ E₀) (u : ι → ℝ) :
    (greenJacobiPrecond J G * K) *ᵥ u = 0 ↔ u ∈ E₀ := by
  constructor
  · intro hu
    rw [← Matrix.mulVec_mulVec] at hu
    have horth : ∀ e ∈ E₀, e ⬝ᵥ (K *ᵥ u) = 0 := fun e he ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, (hkerK e).2 he,
        zero_dotProduct]
    exact (hkerK u).1 (disjoint_orthog_ker_greenJacobi hJ hkerG horth hu)
  · intro hu
    rw [← Matrix.mulVec_mulVec, (hkerK u).2 hu, Matrix.mulVec_zero]

/-- Exact solution difference between Green and Green–Jacobi preconditioned linear systems lies
in the common nullspace `E₀`, while both satisfy the original system `K *ᵥ x = f`. -/
theorem green_vs_greenJacobi_solution_diff {K J G : Matrix ι ι ℝ} (hK : K.IsSymm) (hJ : J.PosDef)
    {E₀ : Submodule ℝ (ι → ℝ)} (hkerK : ∀ v, K *ᵥ v = 0 ↔ v ∈ E₀)
    (hkerG : ∀ v, G *ᵥ v = 0 ↔ v ∈ E₀) {f xG xGJ : ι → ℝ}
    (hf : ∀ e ∈ E₀, e ⬝ᵥ f = 0) (hxG : G *ᵥ (K *ᵥ xG) = G *ᵥ f)
    (hxGJ : greenJacobiPrecond J G *ᵥ (K *ᵥ xGJ) = greenJacobiPrecond J G *ᵥ f) :
    K *ᵥ xG = f ∧ K *ᵥ xGJ = f ∧ xGJ - xG ∈ E₀ := by
  have horth_res : ∀ x e, e ∈ E₀ → e ⬝ᵥ (K *ᵥ x - f) = 0 := fun x e he ↦ by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq,
      (hkerK e).2 he, zero_dotProduct, hf e he, sub_zero]
  have hKxG : K *ᵥ xG = f := by
    have hGr : G *ᵥ (K *ᵥ xG - f) = 0 := by rw [Matrix.mulVec_sub, hxG, sub_self]
    have hmem : K *ᵥ xG - f ∈ E₀ := (hkerG _).1 hGr
    have hrr : (K *ᵥ xG - f) ⬝ᵥ (K *ᵥ xG - f) = 0 := horth_res xG _ hmem
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hrr)
  have hKxGJ : K *ᵥ xGJ = f := by
    have hMJr : greenJacobiPrecond J G *ᵥ (K *ᵥ xGJ - f) = 0 := by
      rw [Matrix.mulVec_sub, hxGJ, sub_self]
    exact sub_eq_zero.1 (disjoint_orthog_ker_greenJacobi hJ hkerG (horth_res xGJ) hMJr)
  have hdiff : xGJ - xG ∈ E₀ := by
    refine (hkerK _).1 ?_
    rw [Matrix.mulVec_sub, hKxGJ, hKxG, sub_self]
  exact ⟨hKxG, hKxGJ, hdiff⟩

/-- FFT-based Green–Jacobi application `J¹/² F⁻¹ Ĝ F J¹/² f` (`\label{eq:prec_lin_systemJG_2}`,
`Ladecky_et_al_arxiv.tex:685-689`). -/
noncomputable def greenJacobiFFTApply {d : ℕ} {N : Fin d → ℕ} [∀ α, NeZero (N α)]
    (J Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℝ) : Fin d × TorusGrid N → ℂ :=
  (CFC.sqrt J).map Complex.ofReal *ᵥ
    alg1GreenApply Kref (fun p ↦ ((CFC.sqrt J *ᵥ f) p : ℂ))

theorem greenJacobiFFTApply_def {d : ℕ} {N : Fin d → ℕ} [∀ α, NeZero (N α)]
    (J Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    (f : Fin d × TorusGrid N → ℝ) :
    greenJacobiFFTApply J Kref f =
      (CFC.sqrt J).map Complex.ofReal *ᵥ
        alg1GreenApply Kref (fun p ↦ ((CFC.sqrt J *ᵥ f) p : ℂ)) := by
  unfold greenJacobiFFTApply; rfl

/-- Correctness of the matrix-free FFT-based Green–Jacobi preconditioner application:
`J¹/² F⁻¹ Ĝ F J¹/² f = (J¹/² G J¹/²) f` for periodic reference operator `Kref`. -/
theorem greenJacobiFFTApply_eq_greenJacobiPrecond_mulVec {d : ℕ} {N : Fin d → ℕ}
    [∀ α, NeZero (N α)] (J : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ)
    {Kref : Matrix (Fin d × TorusGrid N) (Fin d × TorusGrid N) ℝ}
    (hPer : IsPeriodicBlockMatrix N Kref)
    (hKer : ∀ v, Kref *ᵥ v = 0 ↔ ∃ c : Fin d → ℝ, v = constTranslation c)
    (f : Fin d × TorusGrid N → ℝ) :
    greenJacobiFFTApply J Kref f =
      fun p ↦ ((greenJacobiPrecond J (greenOp Kref) *ᵥ f) p : ℂ) := by
  rw [greenJacobiFFTApply_def, alg1GreenApply_eq_greenOp_mulVec hPer hKer, greenJacobiPrecond_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext p
  simp [Matrix.mulVec, dotProduct]

end CoreOperators

/-- Subspace of constant rigid-body translations on `Fin d × N → ℝ`. -/
def constTransSubspace (d : ℕ) (N : Type*) : Submodule ℝ (Fin d × N → ℝ) where
  carrier := {v | ∃ c : Fin d → ℝ, v = constTranslation c}
  zero_mem' := ⟨0, by ext p; simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by ext ⟨α, I⟩; simp⟩
  smul_mem' := by
    rintro r _ ⟨c, rfl⟩
    exact ⟨r • c, by ext ⟨α, I⟩; simp⟩

theorem constTransSubspace_def (d : ℕ) (N : Type*) :
    (constTransSubspace d N : Set (Fin d × N → ℝ)) =
      {v | ∃ c : Fin d → ℝ, v = constTranslation c} := by
  unfold constTransSubspace; rfl

@[simp, grind =]
theorem mem_constTransSubspace_iff {d : ℕ} {N : Type*} {v : Fin d × N → ℝ} :
    v ∈ constTransSubspace d N ↔ ∃ c : Fin d → ℝ, v = constTranslation c := by
  unfold constTransSubspace; exact Iff.rfl

/-- Component-wise mean subtraction on displacement fields `Fin d × N → ℝ`. -/
noncomputable def subtractMean {d : ℕ} {N : Type*} [Fintype N] (u : Fin d × N → ℝ) :
    Fin d × N → ℝ :=
  u - constTranslation (fun α ↦ (Fintype.card N : ℝ)⁻¹ * ∑ I : N, u (α, I))

theorem subtractMean_def {d : ℕ} {N : Type*} [Fintype N] (u : Fin d × N → ℝ) :
    subtractMean u =
      u - constTranslation (fun α ↦ (Fintype.card N : ℝ)⁻¹ * ∑ I : N, u (α, I)) := by
  unfold subtractMean; rfl

@[simp, grind =]
theorem subtractMean_apply {d : ℕ} {N : Type*} [Fintype N] (u : Fin d × N → ℝ) (α : Fin d)
    (I : N) :
    subtractMean u (α, I) = u (α, I) - (Fintype.card N : ℝ)⁻¹ * ∑ J : N, u (α, J) := by
  rw [subtractMean_def]; simp [constTranslation_apply]

/-- For the FEM stiffness system, Green and Green–Jacobi solutions yield identical discrete
strains `gradMat BComp *ᵥ x` and residuals `f - stiffnessMat BComp w C *ᵥ x`, and subtracting the
spatial mean from `xGJ` recovers `xG` when `xG` has zero mean. -/
theorem green_vs_greenJacobi_fem_strain_residual_and_mean
    {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N] [Nonempty N] [DecidableEq Q] [DecidableEq N]
    (BComp : Fin d → Q → N → ℝ) (hB : ∀ β q, ∑ I : N, BComp β q I = 0)
    (w : Q → ℝ) {C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ}
    (hC : ∀ q, (C q).IsSymm) {J G : Matrix (Fin d × N) (Fin d × N) ℝ} (hJ : J.PosDef)
    (hkerK : ∀ v, stiffnessMat BComp w C *ᵥ v = 0 ↔ v ∈ constTransSubspace d N)
    (hkerG : ∀ v, G *ᵥ v = 0 ↔ v ∈ constTransSubspace d N)
    {f xG xGJ : Fin d × N → ℝ} (hf : ∀ e ∈ constTransSubspace d N, e ⬝ᵥ f = 0)
    (hxG : G *ᵥ (stiffnessMat BComp w C *ᵥ xG) = G *ᵥ f)
    (hxGJ : greenJacobiPrecond J G *ᵥ (stiffnessMat BComp w C *ᵥ xGJ) =
      greenJacobiPrecond J G *ᵥ f) :
    gradMat BComp *ᵥ xGJ = gradMat BComp *ᵥ xG ∧
    f - stiffnessMat BComp w C *ᵥ xGJ = f - stiffnessMat BComp w C *ᵥ xG ∧
    ((∀ e ∈ constTransSubspace d N, e ⬝ᵥ xG = 0) → subtractMean xGJ = xG) := by
  have hdiff := green_vs_greenJacobi_solution_diff (isSymm_stiffnessMat BComp w hC) hJ hkerK
    hkerG hf hxG hxGJ
  rcases hdiff with ⟨hxG_sol, hxGJ_sol, hdiff_mem⟩
  obtain ⟨c, hc⟩ := mem_constTransSubspace_iff.mp hdiff_mem
  have hstrain : gradMat BComp *ᵥ xGJ = gradMat BComp *ᵥ xG := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, hc, gradMat_mulVec_constTranslation_eq_zero hB c]
  have hres : f - stiffnessMat BComp w C *ᵥ xGJ = f - stiffnessMat BComp w C *ᵥ xG := by
    rw [hxGJ_sol, hxG_sol]
  refine ⟨hstrain, hres, fun hxG_orth ↦ ?_⟩
  have hxG_mean : ∀ α : Fin d, ∑ I : N, xG (α, I) = 0 := fun α ↦ by
    have h0 := hxG_orth (constTranslation (Pi.single α (1 : ℝ))) ⟨Pi.single α 1, rfl⟩
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single α] at h0
    · simpa [constTranslation_apply] using h0
    · intro β _ hβα; simp [constTranslation_apply, Pi.single_eq_of_ne hβα]
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  ext ⟨α, I⟩
  have hxGJ_eq : xGJ = xG + constTranslation c := eq_add_of_sub_eq' hc
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [subtractMean_apply, hxGJ_eq]
  simp only [Pi.add_apply, constTranslation_apply, Finset.sum_add_distrib, hxG_mean α, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]
  ring

/-- Concrete `Fin 2` witness showing that a non-uniform diagonal `J` causes the symmetric
Green–Jacobi preconditioner `J¹/² G J¹/²` to map a zero-mean vector `f` to a vector with
nonzero mean, even though `G` itself maps `f` to zero mean. -/
theorem exists_nonuniform_greenJacobi_nonzero_mean :
    ∃ (J G : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ),
      J.PosDef ∧ G.PosSemidef ∧ (∀ v, G *ᵥ v = 0 ↔ v 0 = v 1) ∧
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ f = 0 ∧
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (G *ᵥ f) = 0 ∧
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (greenJacobiPrecond J G *ᵥ f) ≠ 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  let f : Fin 2 → ℝ := ![1, -1]
  have hJ : J.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hS_psd : S.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hSS : S * S = J := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsqrtJ : CFC.sqrt J = S :=
    CFC.sqrt_unique hSS (Matrix.nonneg_iff_posSemidef.2 hS_psd)
  have hG : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    · have hsq : star v ⬝ᵥ (G *ᵥ v) = (v 0 - v 1) ^ 2 := by
        simp only [G, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hsq]; exact sq_nonneg _
  have hkerG : ∀ v, G *ᵥ v = 0 ↔ v 0 = v 1 := fun v ↦ by
    constructor
    · intro hv
      have h0 := congrFun hv 0
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0
      linarith
    · intro hv
      ext i; fin_cases i <;>
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have hf_mean : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ f = 0 := by simp [f, dotProduct, Fin.sum_univ_two]
  have hGf_mean : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (G *ᵥ f) = 0 := by
    simp [G, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hGJf_mean : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (greenJacobiPrecond J G *ᵥ f) ≠ 0 := by
    rw [greenJacobiPrecond_def, hsqrtJ, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    simp only [S, G, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨J, G, f, hJ, hG, hkerG, hf_mean, hGf_mean, hGJf_mean⟩

end GreenJacobiAndKernels

end Papers.arxiv_2508_02613
