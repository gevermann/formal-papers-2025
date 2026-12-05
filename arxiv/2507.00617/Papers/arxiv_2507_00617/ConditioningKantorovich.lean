module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.SpectralAnalysis
public import PaperLib.Analysis.MeanInequalities.MajorizationSchur.KantorovichPolyaGruss

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kantorovich Inequality and Conditioning of Approximate Preconditioning in Face

Formalization of the Kantorovich inequality, its exact sharpness, the alternative Kantorovich-based
conditioning proof for approximate preconditioning in face, and the Section 5 `Fin 2` examples
(`arXiv:2507.00617`, Section 5) under standard Lean axioms:

1. **Theorem 5.7 (`theo:kant`, `main.tex:889-899`)**: `kantorovich_ineq`, `kantorovich_sharpness`,
   and `sSup_kantorovich_eq` for positive-definite real matrices in terms of `Matrix.l2CondNumber`.
2. **Theorem 5.8 (`theo:condsimple`, `main.tex:905-943`)**: `dotProduct_inv_fromBlocks_elim_inl`
   (`(A⁻¹)_{FF} = S⁻¹`), `effectiveCondNumber_le_via_kantorovich`, and the original-coordinate
   specialization `effectiveCondNumberBlocks_le_via_kantorovich`.
3. **Section 5 `Fin 2` witnesses**: `diag_fin2_decoupled_witness` (`A = diag(2, 1)` on the full
   free set with `effectiveCondNumberBlocks = 1 < 9 / 8`) and
   `fin2_tridiag_kantorovich_sharpness_witness` (`A = [[2, -1], [-1, 2]]` with `F = {0}`,
   `A = {1}`, and `x = ![1, 0]` attaining `(κ(A) + 1) ^ 2 / (4 * κ(A)) = 4 / 3`).

## Main declarations

- `Papers.arxiv_2507_00617.kantorovich_ineq`,
  `Papers.arxiv_2507_00617.kantorovich_sharpness`,
  `Papers.arxiv_2507_00617.sSup_kantorovich_eq`.
- `Papers.arxiv_2507_00617.dotProduct_inv_fromBlocks_elim_inl`,
  `Papers.arxiv_2507_00617.effectiveCondNumber_le_via_kantorovich`,
  `Papers.arxiv_2507_00617.effectiveCondNumberBlocks_le_via_kantorovich`.
- `Papers.arxiv_2507_00617.diag_fin2_decoupled_witness`,
  `Papers.arxiv_2507_00617.fin2_tridiag_kantorovich_sharpness_witness`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Section 5):
  - Theorem 5.7 (, `main.tex:889-899`):
    `kantorovich_ineq`, `kantorovich_sharpness`, `sSup_kantorovich_eq`.
  - Theorem 5.8 (, `main.tex:905-943`):
    `dotProduct_inv_fromBlocks_elim_inl`, `effectiveCondNumber_le_via_kantorovich`,
    `effectiveCondNumberBlocks_le_via_kantorovich`.
  - Section 5 examples (`main.tex:851-856`, `main.tex:958-962`):
    `diag_fin2_decoupled_witness`, `fin2_tridiag_kantorovich_sharpness_witness`.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Set
open scoped MatrixOrder

section Helpers

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hx (funext fun i ↦ ?_))
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (x j)).mp h0 i (Finset.mem_univ i))

private lemma isUnit_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    IsUnit (CFC.sqrt Y) :=
  isUnit_of_mul_isUnit_left (y := CFC.sqrt Y)
    (by rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]; exact hY.isUnit)

private lemma cfc_sqrt_mul_inv {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    CFC.sqrt Y * (CFC.sqrt Y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hY))

private lemma inv_cfc_sqrt_mul {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfc_sqrt hY))

private lemma isSymm_inv_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (_hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹.IsSymm := by
  have hsymm : (CFC.sqrt Y).IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.isSymm
  rw [IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

private lemma inv_cfc_sqrt_mul_inv_cfc_sqrt {I : Type*} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ = Y⁻¹ := by
  have h1 : (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 := inv_cfc_sqrt_mul hY
  have hsq : (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * Y = 1 := by
    calc (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * Y
        = (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) := by
            rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
      _ = (CFC.sqrt Y)⁻¹ * ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * CFC.sqrt Y := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [h1, Matrix.mul_one, h1]
  exact (Matrix.inv_eq_left_inv hsq).symm

private lemma mulVec_dotProduct_eq {I : Type*} [Fintype I]
    (M : Matrix I I ℝ) (a b : I → ℝ) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma dotProduct_sq_le_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) := by
  let R : Matrix ι ι ℝ := CFC.sqrt M
  let Rinv : Matrix ι ι ℝ := (CFC.sqrt M)⁻¹
  let u : ι → ℝ := R *ᵥ x
  let v : ι → ℝ := Rinv *ᵥ x
  have hR_symm : R.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.isSymm
  have huu : u ⬝ᵥ u = x ⬝ᵥ (M *ᵥ x) := by
    calc u ⬝ᵥ u
        = x ⬝ᵥ ((Rᵀ * R) *ᵥ x) := by
            rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (M *ᵥ x) := by
            rw [hR_symm.eq, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hvv : v ⬝ᵥ v = x ⬝ᵥ (M⁻¹ *ᵥ x) := by
    calc v ⬝ᵥ v
        = x ⬝ᵥ ((Rinvᵀ * Rinv) *ᵥ x) := by
            rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (M⁻¹ *ᵥ x) := by
            rw [(isSymm_inv_cfc_sqrt hM).eq, inv_cfc_sqrt_mul_inv_cfc_sqrt hM]
  have huv : u ⬝ᵥ v = x ⬝ᵥ x := by
    calc u ⬝ᵥ v
        = x ⬝ᵥ ((Rᵀ * Rinv) *ᵥ x) := by
            rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ x := by
            rw [hR_symm.eq, cfc_sqrt_mul_inv hM, Matrix.one_mulVec]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have hcs' : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using hcs
  rwa [huv, huu, hvv] at hcs'

private lemma eigenvalues_apply_rev {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    hH.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k.rev) =
      hH.eigenvaluesInc k := by
  rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  rfl

private lemma isLeast_eigenvaluesInc_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (hH.eigenvaluesInc ⟨0, Fintype.card_pos⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e idx0.rev, eigenvalues_apply_rev hH idx0⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  let k : Fin (Fintype.card ι) := (e.symm i).rev
  rw [← show e k.rev = i by simp [k], eigenvalues_apply_rev hH k]
  exact hH.eigenvaluesInc_mono (Fin.zero_le k)

private lemma isGreatest_eigenvaluesInc_last {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) :
    IsGreatest (spectrum ℝ A)
      (hH.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idxMax : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e idxMax.rev, eigenvalues_apply_rev hH idxMax⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  let k : Fin (Fintype.card ι) := (e.symm i).rev
  rw [← show e k.rev = i by simp [k], eigenvalues_apply_rev hH k]
  exact hH.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp [idxMax]; omega))

private lemma l2CondNumber_eq_eigenvaluesInc_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.l2CondNumber =
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ :=
  hA.l2CondNumber_eq_div_of_isLeast_isGreatest
    (isLeast_eigenvaluesInc_zero hA.isHermitian)
    (isGreatest_eigenvaluesInc_last hA.isHermitian)

private lemma kantorovich_factor_eq_l2CondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    let lamMin := hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩
    let lamMax := hA.isHermitian.eigenvaluesInc
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin) =
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  intro lamMin lamMax
  have hmin_pos : 0 < lamMin := by
    dsimp only [lamMin]
    rw [← eigenvalues_apply_rev hA.isHermitian ⟨0, Fintype.card_pos⟩]
    exact hA.eigenvalues_pos _
  have hle : lamMin ≤ lamMax :=
    hA.isHermitian.eigenvaluesInc_mono (Fin.zero_le _)
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin_pos hle
  rw [l2CondNumber_eq_eigenvaluesInc_div hA]
  change (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin) =
    (lamMax / lamMin + 1) ^ 2 / (4 * (lamMax / lamMin))
  field_simp [hmin_pos.ne', hmax_pos.ne']

end Helpers

section KantorovichInequality

/-- **Theorem 5.7 (Kantorovich inequality, `arXiv:2507.00617`, `theo:kant`)**: for any symmetric
positive definite matrix `A` on a nonempty finite index type `ι` and any nonzero `x : ι → ℝ`,
$$1 \leq \frac{(x^T A x)(x^T A^{-1} x)}{(x^T x)^2} \leq
\frac{(\kappa(A) + 1)^2}{4 \kappa(A)}.$$ -/
theorem kantorovich_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    1 ≤ ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 ∧
      ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 ≤
        (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hxx_sq_pos : 0 < (x ⬝ᵥ x) ^ 2 := sq_pos_of_pos hxx_pos
  refine ⟨(one_le_div hxx_sq_pos).mpr (dotProduct_sq_le_mul_inv hA x), ?_⟩
  let idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let idxMax : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lamMin := hA.isHermitian.eigenvaluesInc idx0
  let lamMax := hA.isHermitian.eigenvaluesInc idxMax
  have hmin_pos : 0 < lamMin := by
    dsimp only [lamMin]
    rw [← eigenvalues_apply_rev hA.isHermitian idx0]
    exact hA.eigenvalues_pos _
  have hleast := isLeast_eigenvaluesInc_zero hA.isHermitian
  have hgreatest := isGreatest_eigenvaluesInc_last hA.isHermitian
  have hlo : ∀ i : ι, lamMin ≤ hA.isHermitian.eigenvalues i := fun i ↦ by
    apply hleast.2
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  have hhi : ∀ i : ι, hA.isHermitian.eigenvalues i ≤ lamMax := fun i ↦ by
    apply hgreatest.2
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  have hk := PaperLib.Analysis.MajorizationEquicont.kantorovich_hermitianPosDef_dotProduct
    hA hmin_pos hlo hhi x
  simp only [RCLike.re_to_real, star_trivial] at hk
  have hdiv : ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 ≤
      (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin) :=
    (div_le_iff₀ hxx_sq_pos).mpr hk
  exact hdiv.trans_eq (kantorovich_factor_eq_l2CondNumber hA)

private lemma mulVec_inv_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {μ : ℝ} (hμ : μ ≠ 0) {v : ι → ℝ}
    (hv : A *ᵥ v = μ • v) :
    A⁻¹ *ᵥ v = μ⁻¹ • v := by
  have hA_unit : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have h1 : μ • (A⁻¹ *ᵥ v) = v := by
    calc μ • (A⁻¹ *ᵥ v)
        = A⁻¹ *ᵥ (μ • v) := (Matrix.mulVec_smul A⁻¹ μ v).symm
      _ = A⁻¹ *ᵥ (A *ᵥ v) := by rw [hv]
      _ = (A⁻¹ * A) *ᵥ v := Matrix.mulVec_mulVec v A⁻¹ A
      _ = v := by rw [hA_unit, Matrix.one_mulVec]
  calc A⁻¹ *ᵥ v = μ⁻¹ • (μ • (A⁻¹ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • v := by rw [h1]

private lemma dotProduct_eigenvectorBasis_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hH : A.IsHermitian) (j₁ j₂ : ι) :
    (hH.eigenvectorBasis j₁).ofLp ⬝ᵥ (hH.eigenvectorBasis j₂).ofLp =
      if j₁ = j₂ then 1 else 0 := by
  have h_inner : @inner ℝ _ _ (hH.eigenvectorBasis j₁) (hH.eigenvectorBasis j₂) =
      if j₁ = j₂ then 1 else 0 := by
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 j₁,
        one_pow]
    · simp only [h, ↓reduceIte]
      exact hH.eigenvectorBasis.orthonormal.2 h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h_inner
  simpa only [star_trivial] using h_inner

/-- **Theorem 5.7 (Sharpness of Kantorovich inequality, `arXiv:2507.00617`, `theo:kant`)**:
for every symmetric positive definite matrix `A` on a nonempty finite index type `ι`, there exists
`x ≠ 0` attaining `(A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)`. -/
theorem kantorovich_sharpness {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ x : ι → ℝ, x ≠ 0 ∧
      ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 =
        (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idx0 : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let idxMax : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let jMin : ι := e idx0.rev
  let jMax : ι := e idxMax.rev
  let lamMin := hA.isHermitian.eigenvaluesInc idx0
  let lamMax := hA.isHermitian.eigenvaluesInc idxMax
  have hmin_pos : 0 < lamMin := by
    dsimp only [lamMin]
    rw [← eigenvalues_apply_rev hA.isHermitian idx0]
    exact hA.eigenvalues_pos _
  have hle : lamMin ≤ lamMax := hA.isHermitian.eigenvaluesInc_mono (Fin.zero_le _)
  let vMin : ι → ℝ := (hA.isHermitian.eigenvectorBasis jMin).ofLp
  let vMax : ι → ℝ := (hA.isHermitian.eigenvectorBasis jMax).ofLp
  have hvMin_eig : A *ᵥ vMin = lamMin • vMin := by
    have h := hA.isHermitian.mulVec_eigenvectorBasis jMin
    rwa [eigenvalues_apply_rev hA.isHermitian idx0] at h
  have hvMax_eig : A *ᵥ vMax = lamMax • vMax := by
    have h := hA.isHermitian.mulVec_eigenvectorBasis jMax
    rwa [eigenvalues_apply_rev hA.isHermitian idxMax] at h
  rcases eq_or_lt_of_le hle with h_eq | h_lt
  · have hvMin_ne : vMin ≠ 0 := fun h0 ↦
      hA.isHermitian.eigenvectorBasis.orthonormal.ne_zero jMin (by ext i; exact congrFun h0 i)
    have hdot : vMin ⬝ᵥ vMin = 1 := by
      simpa only [↓reduceIte] using dotProduct_eigenvectorBasis_ofLp hA.isHermitian jMin jMin
    have hvMin_inv : A⁻¹ *ᵥ vMin = lamMin⁻¹ • vMin :=
      mulVec_inv_of_eigenvector hA hmin_pos.ne' hvMin_eig
    refine ⟨vMin, hvMin_ne, ?_⟩
    rw [hvMin_eig, hvMin_inv, dotProduct_smul, dotProduct_smul, hdot, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, mul_inv_cancel₀ hmin_pos.ne', one_pow, div_one]
    rw [← kantorovich_factor_eq_l2CondNumber hA]
    change 1 = (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin)
    rw [← h_eq]
    field_simp [hmin_pos.ne']
    ring
  · have hj_ne : jMin ≠ jMax := by
      intro hjeq
      have he1 : hA.isHermitian.eigenvalues jMin = hA.isHermitian.eigenvalues jMax :=
        congrArg hA.isHermitian.eigenvalues hjeq
      rw [eigenvalues_apply_rev hA.isHermitian idx0,
        eigenvalues_apply_rev hA.isHermitian idxMax] at he1
      exact h_lt.ne he1
    have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin_pos hle
    have hvMin_inv : A⁻¹ *ᵥ vMin = lamMin⁻¹ • vMin :=
      mulVec_inv_of_eigenvector hA hmin_pos.ne' hvMin_eig
    have hvMax_inv : A⁻¹ *ᵥ vMax = lamMax⁻¹ • vMax :=
      mulVec_inv_of_eigenvector hA hmax_pos.ne' hvMax_eig
    have h11 : vMin ⬝ᵥ vMin = 1 := by
      simpa only [↓reduceIte] using dotProduct_eigenvectorBasis_ofLp hA.isHermitian jMin jMin
    have h22 : vMax ⬝ᵥ vMax = 1 := by
      simpa only [↓reduceIte] using dotProduct_eigenvectorBasis_ofLp hA.isHermitian jMax jMax
    have h12 : vMin ⬝ᵥ vMax = 0 := by
      simpa only [hj_ne, ↓reduceIte] using
        dotProduct_eigenvectorBasis_ofLp hA.isHermitian jMin jMax
    have h21 : vMax ⬝ᵥ vMin = 0 := by rw [dotProduct_comm, h12]
    let x : ι → ℝ := vMin + vMax
    have hx_dot : x ⬝ᵥ x = 2 := by
      simp only [x, dotProduct_add, add_dotProduct, h11, h12, h21, h22]
      norm_num
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      simp only [h0, dotProduct_zero] at hx_dot
      norm_num at hx_dot
    have hxAx : x ⬝ᵥ (A *ᵥ x) = lamMin + lamMax := by
      simp only [x, Matrix.mulVec_add, hvMin_eig, hvMax_eig, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_eq_mul, h11, h12, h21, h22]
      ring
    have hxAinvx : x ⬝ᵥ (A⁻¹ *ᵥ x) = lamMin⁻¹ + lamMax⁻¹ := by
      simp only [x, Matrix.mulVec_add, hvMin_inv, hvMax_inv, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_eq_mul, h11, h12, h21, h22]
      ring
    refine ⟨x, hx_ne, ?_⟩
    rw [hxAx, hxAinvx, hx_dot, ← kantorovich_factor_eq_l2CondNumber hA]
    change ((lamMin + lamMax) * (lamMin⁻¹ + lamMax⁻¹)) / 2 ^ 2 =
      (lamMax + lamMin) ^ 2 / (4 * lamMax * lamMin)
    field_simp [hmin_pos.ne', hmax_pos.ne']
    ring

/-- **Theorem 5.7 (Supremum form of Kantorovich inequality, `arXiv:2507.00617`, `theo:kant`)**:
$$\sup_{x \neq 0} \frac{(x^T A x)(x^T A^{-1} x)}{(x^T x)^2} =
\frac{(\kappa(A) + 1)^2}{4 \kappa(A)}.$$ -/
theorem sSup_kantorovich_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    sSup {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧
      r = ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2} =
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  let S : Set ℝ := {r : ℝ | ∃ x : ι → ℝ, x ≠ 0 ∧
    r = ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2}
  let M : ℝ := (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := kantorovich_sharpness hA
  have hM_mem : M ∈ S := ⟨x₀, hx₀, hx₀_eq.symm⟩
  have hM_ub : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨x, hx, rfl⟩
    exact (kantorovich_ineq hA hx).2
  exact le_antisymm (csSup_le ⟨M, hM_mem⟩ hM_ub) (le_csSup ⟨M, hM_ub⟩ hM_mem)

end KantorovichInequality

section ConditioningViaKantorovich

/-- Block inverse quadratic form on zero-padded vectors (`arXiv:2507.00617`, `main.tex:931`):
$(v_{\mathcal{F}}; 0)^T A^{-1} (v_{\mathcal{F}}; 0) = v_{\mathcal{F}}^T S^{-1} v_{\mathcal{F}}$
since $(A^{-1})_{\mathcal{F}\mathcal{F}} = S^{-1}$. -/
theorem dotProduct_inv_fromBlocks_elim_inl
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) (vF : F → ℝ) :
    (Sum.elim vF (0 : A → ℝ)) ⬝ᵥ
        ((fromBlocks A_FF A_FA A_AF A_AA)⁻¹ *ᵥ Sum.elim vF (0 : A → ℝ)) =
      vF ⬝ᵥ ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ *ᵥ vF) := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_fromBlocks_mulVec_elim_inl hA vF i]

private lemma dotProduct_elim_zero
    {F A : Type*} [Fintype F] [Fintype A] (u v : F → ℝ) :
    (Sum.elim u (0 : A → ℝ)) ⬝ᵥ (Sum.elim v (0 : A → ℝ)) = u ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_fromBlocks_elim_inl
    {F A : Type*} [Fintype F] [Fintype A]
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (vF : F → ℝ) :
    (Sum.elim vF (0 : A → ℝ)) ⬝ᵥ
        (fromBlocks A_FF A_FA A_AF A_AA *ᵥ Sum.elim vF (0 : A → ℝ)) =
      vF ⬝ᵥ (A_FF *ᵥ vF) := by
  simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

private lemma rayleigh_faceSchurComplement_le_kantorovich
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] [Nonempty F]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) {vF : F → ℝ} (hvF : vF ≠ 0) :
    (vF ⬝ᵥ (A_FF *ᵥ vF)) /
        (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) ≤
      ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1) ^ 2 /
        (4 * (fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber) := by
  let S := faceSchurComplement A_FF A_FA A_AF A_AA
  have hS : S.PosDef := posDef_faceSchurComplement hA
  have hFF : A_FF.PosDef := by simpa using hA.toBlocks₁₁
  have hv_pos : 0 < vF ⬝ᵥ vF := dotProduct_self_pos hvF
  have hv_sq_pos : 0 < (vF ⬝ᵥ vF) ^ 2 := sq_pos_of_pos hv_pos
  have hS_pos : 0 < vF ⬝ᵥ (S *ᵥ vF) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hvF
  have hFF_nn : 0 ≤ vF ⬝ᵥ (A_FF *ᵥ vF) := by
    simpa only [star_trivial] using (hFF.dotProduct_mulVec_pos hvF).le
  have hcs : (vF ⬝ᵥ vF) ^ 2 ≤ (vF ⬝ᵥ (S *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) :=
    dotProduct_sq_le_mul_inv hS vF
  have hinv_le : (vF ⬝ᵥ (S *ᵥ vF))⁻¹ ≤ (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) / (vF ⬝ᵥ vF) ^ 2 := by
    rw [le_div_iff₀ hv_sq_pos, inv_mul_le_iff₀ hS_pos]
    linarith
  have h_step1 : (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF)) ≤
      ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF))) / (vF ⬝ᵥ vF) ^ 2 := by
    calc (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF))
        = (vF ⬝ᵥ (A_FF *ᵥ vF)) * (vF ⬝ᵥ (S *ᵥ vF))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (vF ⬝ᵥ (A_FF *ᵥ vF)) * ((vF ⬝ᵥ (S⁻¹ *ᵥ vF)) / (vF ⬝ᵥ vF) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le hFF_nn
      _ = ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF))) / (vF ⬝ᵥ vF) ^ 2 := by ring
  let y : F ⊕ A → ℝ := Sum.elim vF (0 : A → ℝ)
  have hy : y ≠ 0 := fun h0 ↦ hvF (funext fun i ↦ by simpa [y] using congrFun h0 (Sum.inl i))
  have hk := (kantorovich_ineq hA hy).2
  have h_eq : ((vF ⬝ᵥ (A_FF *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF))) / (vF ⬝ᵥ vF) ^ 2 =
      ((y ⬝ᵥ (fromBlocks A_FF A_FA A_AF A_AA *ᵥ y)) *
        (y ⬝ᵥ ((fromBlocks A_FF A_FA A_AF A_AA)⁻¹ *ᵥ y))) / (y ⬝ᵥ y) ^ 2 := by
    rw [dotProduct_fromBlocks_elim_inl, dotProduct_inv_fromBlocks_elim_inl hA vF,
      dotProduct_elim_zero]
  exact h_step1.trans (h_eq ▸ hk)

/-- **Theorem 5.8 (`arXiv:2507.00617`, `theo:condsimple`, `main.tex:905-943`)**:
alternative proof via the Kantorovich inequality (`kantorovich_ineq`) and Schur-complement
Cauchy–Schwarz that
$$\kappa_{\mathrm{eff}}(M^{-1} A) \leq \frac{(\kappa(A) + 1)^2}{4 \kappa(A)}.$$ -/
theorem effectiveCondNumber_le_via_kantorovich
    {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A] [Nonempty F]
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    effectiveCondNumber hA ≤
      ((fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber + 1) ^ 2 /
        (4 * (fromBlocks A_FF A_FA A_AF A_AA).l2CondNumber) := by
  obtain ⟨vF, hvF, hmax⟩ := exists_rayleigh_faceSchurComplement_eq_max_eig hA
  have hle_eig : effectiveCondNumber hA ≤
      approxPrecondEigenvaluesInc hA
        ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    effectiveCondNumber_le_max_eigenvalue hA
  have hbounds := (rayleigh_faceSchurComplement_bounds_by_eig hA hvF).2
  have h_le_ray : effectiveCondNumber hA ≤
      (vF ⬝ᵥ (A_FF *ᵥ vF)) / (vF ⬝ᵥ (faceSchurComplement A_FF A_FA A_AF A_AA *ᵥ vF)) :=
    hle_eig.trans (hmax ▸ hbounds)
  exact h_le_ray.trans (rayleigh_faceSchurComplement_le_kantorovich hA hvF)

private lemma spectrum_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℝ) :
    spectrum ℝ (A.submatrix e e) = spectrum ℝ A := by
  ext r
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hsub : r • (1 : Matrix α α ℝ) - A.submatrix e e =
      Matrix.reindex e.symm e.symm (r • (1 : Matrix β β ℝ) - A) := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp [Matrix.reindex_apply]
    · simp [Matrix.reindex_apply, hne, e.injective.ne hne]
  rw [hsub, Matrix.det_reindex_self]

private lemma l2CondNumber_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β]
    (e : α ≃ β) {A : Matrix β β ℝ} (hA : A.PosDef) :
    (A.submatrix e e).l2CondNumber = A.l2CondNumber := by
  let lamMin := hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  let lamMax := hA.isHermitian.eigenvaluesInc
    ⟨Fintype.card β - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin : IsLeast (spectrum ℝ A) lamMin := isLeast_eigenvaluesInc_zero hA.isHermitian
  have hmax : IsGreatest (spectrum ℝ A) lamMax := isGreatest_eigenvaluesInc_last hA.isHermitian
  have hmin' : IsLeast (spectrum ℝ (A.submatrix e e)) lamMin := by
    simpa only [spectrum_submatrix_equiv e A] using hmin
  have hmax' : IsGreatest (spectrum ℝ (A.submatrix e e)) lamMax := by
    simpa only [spectrum_submatrix_equiv e A] using hmax
  exact (hA.submatrix e.injective).l2CondNumber_eq_div_of_isLeast_isGreatest hmin' hmax' |>.trans
    (hA.l2CondNumber_eq_div_of_isLeast_isGreatest hmin hmax).symm

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

/-- **Theorem 5.8 in original coordinates (`arXiv:2507.00617`, `theo:condsimple`,
`main.tex:905-943`)**: for any `x ∈ boxSet l u` with nonempty free set and `A.PosDef`,
$$\kappa_{\mathrm{eff}}(M^{-1} A) \leq \frac{(\kappa(A) + 1)^2}{4 \kappa(A)}.$$ -/
theorem effectiveCondNumberBlocks_le_via_kantorovich
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) [Nonempty (FreeIdx l u x)] :
    effectiveCondNumberBlocks hx hA ≤
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  have hne : Nonempty ι := Nonempty.map Subtype.val (inferInstance : Nonempty (FreeIdx l u x))
  have hcond : (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
      (activeFreeBlock l u x A) (activeActiveBlock l u x A)).l2CondNumber = A.l2CondNumber := by
    rw [← reorderedMatrix_eq_fromBlocks hx A]
    exact l2CondNumber_submatrix_equiv (freeActiveEquiv hx) hA
  rw [effectiveCondNumberBlocks_def, ← hcond]
  exact effectiveCondNumber_le_via_kantorovich (posDef_fromBlocks_freeActive hx hA)

end ConditioningViaKantorovich

section Section5Witnesses

attribute [local instance] instFintypeFreeIdx instFintypeActiveIdx

private lemma isLeast_spectrum_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hspec : ∀ μ : ℝ, μ ∈ spectrum ℝ A ↔ μ = a ∨ μ = b) :
    IsLeast (spectrum ℝ A) a := by
  refine ⟨(hspec a).mpr (Or.inl rfl), fun μ hμ ↦ ?_⟩
  rcases (hspec μ).mp hμ with rfl | rfl
  · exact le_rfl
  · exact hab

private lemma isGreatest_spectrum_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hspec : ∀ μ : ℝ, μ ∈ spectrum ℝ A ↔ μ = a ∨ μ = b) :
    IsGreatest (spectrum ℝ A) b := by
  refine ⟨(hspec b).mpr (Or.inr rfl), fun μ hμ ↦ ?_⟩
  rcases (hspec μ).mp hμ with rfl | rfl
  · exact hab
  · exact le_rfl

/-- **Decoupled `Fin 2` witness (`arXiv:2507.00617`, `main.tex:851-856`)**: for
$A = \mathrm{diag}(2, 1)$ on the full free set $\mathcal{F} = \{0, 1\}$, we have
$\kappa(A) = 2$ and $\kappa_{\mathrm{eff}}(M^{-1} A) = 1 < 9/8 = (\kappa(A) + 1)^2 / (4 \kappa(A))$.
-/
theorem diag_fin2_decoupled_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 2]
    let x : Fin 2 → ℝ := ![1, 1]
    ∃ (hA : A.PosDef) (hx : x ∈ boxSet l u) (_ : Nonempty (FreeIdx l u x)),
      (∀ i : Fin 2, i ∈ freeSet l u x) ∧
      A.l2CondNumber = 2 ∧
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) = (9 / 8 : ℝ) ∧
      effectiveCondNumberBlocks hx hA = 1 ∧
      effectiveCondNumberBlocks hx hA <
        (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
  intro A l u x
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hx : x ∈ boxSet l u := mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, x]
  have hfree : ∀ i : Fin 2, i ∈ freeSet l u x := fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [l, u, x]
  have hne : Nonempty (FreeIdx l u x) := ⟨⟨0, hfree 0⟩⟩
  have hspec : ∀ μ : ℝ, μ ∈ spectrum ℝ A ↔ μ = 1 ∨ μ = 2 := by
    intro μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_eq_zero, sub_eq_zero]
    tauto
  have hcond : A.l2CondNumber = 2 := by
    rw [hA.l2CondNumber_eq_div_of_isLeast_isGreatest
      (isLeast_spectrum_fin_two (by norm_num) hspec)
      (isGreatest_spectrum_fin_two (by norm_num) hspec), div_one]
  have hbound : (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) = (9 / 8 : ℝ) := by
    rw [hcond]
    norm_num
  have hAF : activeFreeBlock l u x A = 0 := by
    ext i _
    exact absurd (hfree i.1) (Set.disjoint_left.mp (disjoint_activeSet_freeSet l u x) i.2)
  have heff : effectiveCondNumberBlocks hx hA = 1 := by
    rw [effectiveCondNumberBlocks_def, effectiveCondNumber_def,
      approxPrecondEigenvaluesInc_eq_one_of_activeFree_zero
        (posDef_fromBlocks_freeActive hx hA) hAF,
      approxPrecondEigenvaluesInc_eq_one_of_activeFree_zero
        (posDef_fromBlocks_freeActive hx hA) hAF,
      div_one]
  refine ⟨hA, hx, hne, hfree, hcond, hbound, heff, ?_⟩
  rw [heff, hbound]
  norm_num

/-- **Tridiagonal `Fin 2` Kantorovich sharpness witness (`arXiv:2507.00617`, `main.tex:958-962`)**:
for $A = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ with free set $\mathcal{F} = \{0\}$,
active set $\mathcal{A} = \{1\}$, and $x = (1, 0)^T$:
$\kappa(A) = 3$, $(\kappa(A) + 1)^2 / (4 \kappa(A)) = 4 / 3$, $x$ attains equality in
`kantorovich_ineq`, $v_{\mathcal{F}} = (1)$ attains equality in the Schur-complement
Cauchy–Schwarz inequality, and the maximal eigenvalue of $S^{-1} A_{\mathcal{F}\mathcal{F}}$
attains $(\kappa(A) + 1)^2 / (4 \kappa(A)) = 4 / 3$. -/
theorem fin2_tridiag_kantorovich_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 2]
    let pt : Fin 2 → ℝ := ![1, 0]
    let x : Fin 2 → ℝ := ![1, 0]
    ∃ (hA : A.PosDef) (hpt : pt ∈ boxSet l u) (_ : Nonempty (FreeIdx l u pt)),
      0 ∈ freeSet l u pt ∧
      1 ∈ activeSet l u pt ∧
      x ≠ 0 ∧
      A.l2CondNumber = 3 ∧
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) = (4 / 3 : ℝ) ∧
      ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 =
        (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) ∧
      (let vF : FreeIdx l u pt → ℝ := fun i ↦ x i.1
       let S := faceSchurComplement (freeFreeBlock l u pt A) (freeActiveBlock l u pt A)
         (activeFreeBlock l u pt A) (activeActiveBlock l u pt A)
       (vF ⬝ᵥ vF) ^ 2 = (vF ⬝ᵥ (S *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) ∧
       (vF ⬝ᵥ (freeFreeBlock l u pt A *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF)) =
         (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) ∧
       approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hpt hA) ⟨0, Fintype.card_pos⟩ =
         (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber)) := by
  intro A l u pt x
  have hA : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, A, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hv
        ext i
        fin_cases i <;> simp [h0]
      have hsq : v 0 * (2 * v 0 + -1 * v 1) + v 1 * (-1 * v 0 + 2 * v 1) =
          v 0 ^ 2 + (v 0 - v 1) ^ 2 + v 1 ^ 2 := by ring
      rw [hsq]
      rcases hne with h0 | h1
      · have := mul_self_pos.mpr h0
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]
      · have := mul_self_pos.mpr h1
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  have hpt : pt ∈ boxSet l u := mem_boxSet_iff.mpr fun i ↦ by fin_cases i <;> norm_num [l, u, pt]
  have h0free : (0 : Fin 2) ∈ freeSet l u pt := by constructor <;> norm_num [l, u, pt]
  have h1act : (1 : Fin 2) ∈ activeSet l u pt := Or.inl (by norm_num [l, pt])
  have hne : Nonempty (FreeIdx l u pt) := ⟨⟨0, h0free⟩⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    norm_num [x] at h00
  have hspec : ∀ μ : ℝ, μ ∈ spectrum ℝ A ↔ μ = 1 ∨ μ = 3 := by
    intro μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, mul_zero, zero_sub, mul_one]
    constructor
    · intro hdet
      have hfac : (μ - 1) * (μ - 3) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h3 <;> [left; right] <;> linarith
    · rintro (rfl | rfl) <;> norm_num
  have hcond : A.l2CondNumber = 3 := by
    rw [hA.l2CondNumber_eq_div_of_isLeast_isGreatest
      (isLeast_spectrum_fin_two (by norm_num) hspec)
      (isGreatest_spectrum_fin_two (by norm_num) hspec), div_one]
  have hbound : (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) = (4 / 3 : ℝ) := by
    rw [hcond]
    norm_num
  have hAinv : A⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hkant : ((x ⬝ᵥ (A *ᵥ x)) * (x ⬝ᵥ (A⁻¹ *ᵥ x))) / (x ⬝ᵥ x) ^ 2 =
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
    rw [hbound]
    simp [A, hAinv, x, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  have hidx0 : ∀ i : FreeIdx l u pt, i = ⟨0, h0free⟩ := fun i ↦ Subtype.ext <| by
    have hlt : i.1.1 < 2 := i.1.isLt
    by_cases h0 : i.1.1 = 0
    · exact Fin.ext h0
    · have h1 : i.1 = 1 := Fin.ext (by omega)
      have hi := i.2
      rw [h1] at hi
      norm_num [l, pt] at hi
  have hjdx1 : ∀ j : ActiveIdx l u pt, j = ⟨1, h1act⟩ := fun j ↦ Subtype.ext <| by
    have hlt : j.1.1 < 2 := j.1.isLt
    by_cases h1 : j.1.1 = 1
    · exact Fin.ext h1
    · have h0 : j.1 = 0 := Fin.ext (by omega)
      have hj := j.2
      rw [h0] at hj
      norm_num [l, u, pt] at hj
  have hcardF : Fintype.card (FreeIdx l u pt) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, h0free⟩, hidx0⟩
  refine ⟨hA, hpt, hne, h0free, h1act, hx_ne, hcond, hbound, hkant, ?_⟩
  let vF : FreeIdx l u pt → ℝ := fun i ↦ x i.1
  let S := faceSchurComplement (freeFreeBlock l u pt A) (freeActiveBlock l u pt A)
    (activeFreeBlock l u pt A) (activeActiveBlock l u pt A)
  have hS_val : ∀ i j : FreeIdx l u pt, S i j = (3 / 2 : ℝ) := by
    intro i j
    rw [hidx0 i, hidx0 j]
    simp only [S, faceSchurComplement_def, Matrix.sub_apply, Matrix.mul_apply,
      freeFreeBlock_apply, freeActiveBlock_apply, activeFreeBlock_apply]
    have hAA_inv : (activeActiveBlock l u pt A)⁻¹ ⟨1, h1act⟩ ⟨1, h1act⟩ = (1 / 2 : ℝ) := by
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (activeActiveBlock l u pt A)
        ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_activeActiveBlock hA).isUnit))
        ⟨1, h1act⟩) ⟨1, h1act⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨1, h1act⟩
        (fun k _ hk ↦ absurd (hjdx1 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)] at hmul
      simp only [activeActiveBlock_apply, Matrix.one_apply_eq, A, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hmul
      linarith
    rw [Finset.sum_eq_single ⟨1, h1act⟩
      (fun k _ hk ↦ absurd (hjdx1 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [Finset.sum_eq_single ⟨1, h1act⟩
      (fun k _ hk ↦ absurd (hjdx1 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    simp only [hAA_inv, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hSinv_val : ∀ i j : FreeIdx l u pt, S⁻¹ i j = (2 / 3 : ℝ) := by
    intro i j
    rw [hidx0 i, hidx0 j]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv S
      ((Matrix.isUnit_iff_isUnit_det S).mp (posDef_faceSchurComplement
        (posDef_fromBlocks_freeActive hpt hA)).isUnit)) ⟨0, h0free⟩) ⟨0, h0free⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)] at hmul
    rw [hS_val, Matrix.one_apply_eq] at hmul
    linarith
  have hv_dot : vF ⬝ᵥ vF = 1 := by
    simp only [vF, dotProduct]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    norm_num [x]
  have hvSv : vF ⬝ᵥ (S *ᵥ vF) = (3 / 2 : ℝ) := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [hS_val]
    norm_num [vF, x]
  have hvSinvv : vF ⬝ᵥ (S⁻¹ *ᵥ vF) = (2 / 3 : ℝ) := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [hSinv_val]
    norm_num [vF, x]
  have hvFFv : vF ⬝ᵥ (freeFreeBlock l u pt A *ᵥ vF) = 2 := by
    simp only [dotProduct, mulVec]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    rw [Finset.sum_eq_single ⟨0, h0free⟩
      (fun k _ hk ↦ absurd (hidx0 k) hk) (fun hk ↦ absurd (Finset.mem_univ _) hk)]
    simp [vF, x, A]
  have hcs_eq : (vF ⬝ᵥ vF) ^ 2 = (vF ⬝ᵥ (S *ᵥ vF)) * (vF ⬝ᵥ (S⁻¹ *ᵥ vF)) := by
    rw [hv_dot, hvSv, hvSinvv]
    norm_num
  have hray_eq : (vF ⬝ᵥ (freeFreeBlock l u pt A *ᵥ vF)) / (vF ⬝ᵥ (S *ᵥ vF)) =
      (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) := by
    rw [hvFFv, hvSv, hbound]
    norm_num
  have hvF_ne : vF ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 ⟨0, h0free⟩
    norm_num [vF, x] at h00
  have heig_bounds := rayleigh_faceSchurComplement_bounds_by_eig
    (posDef_fromBlocks_freeActive hpt hA) hvF_ne
  have hidx_eq : (⟨Fintype.card (FreeIdx l u pt) - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card (FreeIdx l u pt))) =
      ⟨0, Fintype.card_pos⟩ := Fin.ext (by simp [hcardF])
  rw [hidx_eq] at heig_bounds
  have heig_eq : approxPrecondEigenvaluesInc (posDef_fromBlocks_freeActive hpt hA)
      ⟨0, Fintype.card_pos⟩ = (A.l2CondNumber + 1) ^ 2 / (4 * A.l2CondNumber) :=
    (le_antisymm heig_bounds.2 heig_bounds.1).symm.trans hray_eq
  exact ⟨hcs_eq, hray_eq, heig_eq⟩

end Section5Witnesses

end Papers.arxiv_2507_00617
