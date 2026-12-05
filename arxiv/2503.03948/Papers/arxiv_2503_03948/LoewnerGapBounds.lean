module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.PerturbationAndFlattening
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Loewner Order Bounds and Spectral Gap Estimates for the Quadratic Operator

This module formalizes Loewner-order eigenvalue characterizations and quadratic-operator bounds
from Supplementary Section SI.F (Eq. L1093–L1098) of Lee, Wong, Vaidya, Loring, and Cerjan,
*Classification of Fragile Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Eq. (L1093–L1098): `quadraticOperator_isHermitian`, `quadraticOperator_posSemidef`,
  `isHermitian_neg_l2_opNorm_smul_one_le`, `isHermitian_le_l2_opNorm_smul_one`,
  `kronecker_one_smul_one_le_iff`, `kronecker_one_le_smul_one_iff`,
  `quadraticOperator_loewner_bounds`, `localCliffordGap_sq_smul_one_le_spectralLocalizerOrigin_sq`,
  `quadraticOperator_posDef_of_loewner_bound`, `quadraticOperator_inv_norm_le_of_loewner_bound`,
  `quadraticOperator_spectrum_subset_Icc`, `l2_opNorm_quadraticOperator_and_components_le`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

public section

/-! ### Loewner bounds on `Q = quadraticOperator X Y H` from `L(0, 0, 0)^2` -/

/-- For Hermitian matrices $X, Y, H$, the quadratic operator $Q(X,Y,H) = X^2 + Y^2 + H^2$
is Hermitian. -/
theorem quadraticOperator_isHermitian {n : Type*} [Fintype n] {X Y H : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    (quadraticOperator X Y H).IsHermitian := by
  rw [quadraticOperator_def]
  change (X * X + Y * Y + H * H)ᴴ = X * X + Y * Y + H * H
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.eq, hY.eq, hH.eq]

private lemma isHermitian_mul_self {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (A * A).IsHermitian := by
  change (A * A)ᴴ = A * A
  rw [Matrix.conjTranspose_mul, hA.eq]

/-- The square $A^2$ of a Hermitian matrix $A$ is positive semidefinite. -/
theorem posSemidef_mul_self_of_isHermitian {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (A * A).PosSemidef := by
  have heq : A * A = Aᴴ * A := by rw [hA.eq]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- For Hermitian matrices $X, Y, H$, the quadratic operator $Q(X,Y,H) = X^2 + Y^2 + H^2$
is positive semidefinite. -/
theorem quadraticOperator_posSemidef {n : Type*} [Fintype n] {X Y H : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    (quadraticOperator X Y H).PosSemidef := by
  rw [quadraticOperator_def]
  exact ((posSemidef_mul_self_of_isHermitian hX).add
    (posSemidef_mul_self_of_isHermitian hY)).add
    (posSemidef_mul_self_of_isHermitian hH)

private lemma real_smul_one_eq_conjStarAlgAut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (r : ℝ) :
    ((r : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U (Matrix.diagonal fun _ : ι ↦ (r : ℂ)) := by
  have hdiag : (Matrix.diagonal fun _ : ι ↦ (r : ℂ)) = (r : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_smul, map_one]

/-- A Hermitian matrix $A$ satisfies $c I \le A$ in Loewner order if and only if every
eigenvalue of $A$ is at least $c$. -/
theorem isHermitian_smul_one_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ A ↔ ∀ i : ι, c ≤ hA.eigenvalues i := by
  rw [Matrix.le_iff]
  have hdiff : A - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((hA.eigenvalues i - c : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hA.spectral_theorem, real_smul_one_eq_conjStarAlgAut hA.eigenvectorUnitary c, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
    isUnit_iff_exists_inv.mpr
      ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ,
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2⟩
  change ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)).PosSemidef ↔ _
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [RCLike.nonneg_iff]
  exact ⟨fun h ↦ sub_nonneg.mp h.1, fun h ↦ ⟨sub_nonneg.mpr h, rfl⟩⟩

/-- A Hermitian matrix $A$ satisfies $A \le C I$ in Loewner order if and only if every
eigenvalue of $A$ is at most $C$. -/
theorem isHermitian_le_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (C : ℝ) :
    A ≤ ((C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ↔ ∀ i : ι, hA.eigenvalues i ≤ C := by
  rw [Matrix.le_iff]
  have hdiff : ((C : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A =
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((C - hA.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hA.spectral_theorem, real_smul_one_eq_conjStarAlgAut hA.eigenvectorUnitary C, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
    isUnit_iff_exists_inv.mpr
      ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ,
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2⟩
  change ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ)).PosSemidef ↔ _
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [RCLike.nonneg_iff]
  exact ⟨fun h ↦ sub_nonneg.mp h.1, fun h ↦ ⟨sub_nonneg.mpr h, rfl⟩⟩

/-- Every Hermitian matrix $D$ satisfies $-\lVert D \rVert I \le D$ in Loewner order. -/
theorem isHermitian_neg_l2_opNorm_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    ((-‖D‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ D := by
  rw [isHermitian_smul_one_le_iff hD (-‖D‖)]
  intro i
  have hle : |hD.eigenvalues i| ≤ ‖D‖ := by
    rw [hD.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hD.eigenvalues i
  exact (abs_le.mp hle).1

/-- Every Hermitian matrix $D$ satisfies $D \le \lVert D \rVert I$ in Loewner order. -/
theorem isHermitian_le_l2_opNorm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℂ} (hD : D.IsHermitian) :
    D ≤ ((‖D‖ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [isHermitian_le_smul_one_iff hD ‖D‖]
  intro i
  have hle : |hD.eigenvalues i| ≤ ‖D‖ := by
    rw [hD.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hD.eigenvalues i
  exact (abs_le.mp hle).2

private lemma kronecker_one_posSemidef_iff {n : Type*} (M : Matrix n n ℂ) :
    (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ↔ M.PosSemidef := by
  classical
  constructor
  · intro h
    have hsub := h.submatrix (fun i : n ↦ (i, (0 : Fin 2)))
    have heq : (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        (fun i : n ↦ (i, (0 : Fin 2))) (fun i : n ↦ (i, (0 : Fin 2))) = M := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rwa [heq] at hsub
  · intro h
    refine ⟨?_, fun x ↦ ?_⟩
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
      have ha := congrFun (congrFun h.isHermitian.eq i₁) j₁
      simp only [Matrix.conjTranspose_apply] at ha
      rw [ha]
      by_cases h2 : i₂ = j₂
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · let S : Finset n := x.support.image Prod.fst
      let y : Fin 2 → (n →₀ ℂ) := fun k ↦
        Finsupp.onFinset S (fun i ↦ x (i, k)) fun i hi ↦
          Finset.mem_image.mpr ⟨(i, k), Finsupp.mem_support_iff.mpr hi, rfl⟩
      have hx_sub : x.support ⊆ S ×ˢ (Finset.univ : Finset (Fin 2)) := by
        intro ⟨i, k⟩ hik
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨(i, k), hik, rfl⟩, Finset.mem_univ k⟩
      have hsum_eq :
          (x.sum fun p xp ↦ x.sum fun q xq ↦
            star xp * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q * xq) =
          ∑ k : Fin 2, (y k).sum fun i xi ↦ (y k).sum fun j xj ↦ star xi * M i j * xj := by
        have hlhs :
            (x.sum fun p xp ↦ x.sum fun q xq ↦
              star xp * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q * xq) =
            ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 2)),
              ∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin 2)),
                star (x p) * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q * x q := by
          change (∑ p ∈ x.support, ∑ q ∈ x.support,
            star (x p) * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q * x q) = _
          rw [Finset.sum_subset hx_sub]
          · refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_subset hx_sub]
            intro q _ hq
            simp [Finsupp.notMem_support_iff.mp hq]
          · intro p _ hp
            simp [Finsupp.notMem_support_iff.mp hp]
        rw [hlhs, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinner : ∀ i ∈ S,
            (∑ q ∈ S ×ˢ (Finset.univ : Finset (Fin 2)),
              star (x (i, k)) * (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (i, k) q * x q) =
            ∑ j ∈ S, star (x (i, k)) * M i j * x (j, k) := by
          intro i _
          rw [Finset.sum_product_right, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp [Matrix.kroneckerMap_apply]
          · intro b _ hbk
            simp [Matrix.kroneckerMap_apply, Ne.symm hbk]
          · intro hk
            exact (hk (Finset.mem_univ k)).elim
        have hrhs :
            (y k).sum (fun i xi ↦ (y k).sum fun j xj ↦ star xi * M i j * xj) =
            ∑ i ∈ S, ∑ j ∈ S, star (x (i, k)) * M i j * x (j, k) := by
          change (∑ i ∈ (y k).support, ∑ j ∈ (y k).support,
            star (y k i) * M i j * y k j) = _
          rw [Finset.sum_subset (Finsupp.support_onFinset_subset : (y k).support ⊆ S)]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_subset (Finsupp.support_onFinset_subset : (y k).support ⊆ S)]
            · refine Finset.sum_congr rfl fun j _ ↦ rfl
            · intro j _ hj
              have hj0 : y k j = 0 := Finsupp.notMem_support_iff.mp hj
              simp [hj0]
          · intro i _ hi
            have hi0 : y k i = 0 := Finsupp.notMem_support_iff.mp hi
            simp [hi0]
        rw [Finset.sum_congr rfl hinner, ← hrhs]
      rw [hsum_eq]
      exact Finset.sum_nonneg fun k _ ↦ h.2 (y k)

private lemma smul_one_eq_smul_one_kronecker_one {n : Type*} [DecidableEq n] (a : ℂ) :
    a • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) =
      (a • (1 : Matrix n n ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂
  · subst h₁ h₂
    simp [Matrix.kroneckerMap_apply]
  · subst h₁
    simp [Matrix.kroneckerMap_apply, h₂]
  · subst h₂
    simp [Matrix.kroneckerMap_apply, h₁]
  · simp [Matrix.kroneckerMap_apply, h₁, h₂]

/-- Right-distributivity of the Kronecker product over matrix subtraction. -/
theorem sub_kronecker_right {l m : Type*} (A B : Matrix l l ℂ) (C : Matrix m m ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- Lower Loewner bounds pass across amplification by $I_2$:
$a I_{2n} \le A \otimes I_2 \iff a I_n \le A$. -/
theorem kronecker_one_smul_one_le_iff {n : Type*} [DecidableEq n]
    (a : ℂ) (A : Matrix n n ℂ) :
    a • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) ≤
        A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
      a • (1 : Matrix n n ℂ) ≤ A := by
  rw [Matrix.le_iff, Matrix.le_iff, smul_one_eq_smul_one_kronecker_one, ← sub_kronecker_right,
    kronecker_one_posSemidef_iff]

/-- Upper Loewner bounds pass across amplification by $I_2$:
$A \otimes I_2 \le a I_{2n} \iff A \le a I_n$. -/
theorem kronecker_one_le_smul_one_iff {n : Type*} [DecidableEq n]
    (a : ℂ) (A : Matrix n n ℂ) :
    A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
        a • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) ↔
      A ≤ a • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, Matrix.le_iff, smul_one_eq_smul_one_kronecker_one, ← sub_kronecker_right,
    kronecker_one_posSemidef_iff]

/-- Monotonicity of real scalar multiples of the identity matrix in Loewner order. -/
theorem real_smul_one_le_real_smul_one {ι : Type*} [DecidableEq ι] {a b : ℝ}
    (hab : a ≤ b) :
    ((a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ ((b : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [Matrix.le_iff, ← sub_smul]
  have hsub : ((b : ℂ) - (a : ℂ)) = ((b - a : ℝ) : ℂ) := by push_cast; rfl
  have hnonneg : (0 : ℂ) ≤ ((b - a : ℝ) : ℂ) := by
    rw [RCLike.nonneg_iff]
    exact ⟨sub_nonneg.mpr hab, rfl⟩
  rw [hsub]
  exact Matrix.PosSemidef.one.smul hnonneg

/-- Rewrites `spectralLocalizerOrigin` as `spectralLocalizer 0 0 0`. -/
theorem spectralLocalizerOrigin_eq_localizer {n : Type*} [DecidableEq n]
    (X Y H : Matrix n n ℂ) :
    spectralLocalizerOrigin X Y H = spectralLocalizer 0 0 0 X Y H := by
  rw [spectralLocalizerOrigin_eq, spectralLocalizer_eq_scaled, spectralLocalizerScaled_def]
  simp

/-- If $A$ is Hermitian, then $A \otimes I_m$ is Hermitian. -/
theorem isHermitian_kronecker_one {n m : Type*} [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A ⊗ₖ (1 : Matrix m m ℂ)).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have ha := congrFun (congrFun hA.eq i₁) j₁
  simp only [Matrix.conjTranspose_apply] at ha
  rw [ha]
  by_cases h2 : i₂ = j₂
  · subst h2; simp
  · simp [h2, Ne.symm h2]

/-- Eq. (L1097) lower bound: a lower Loewner bound $g^2 I \le L_{(0,0,0)}(X, Y, H)^2$ implies
$(g^2 - 2\epsilon) I \le Q(X, Y, H)$. -/
theorem le_quadraticOperator_of_le_spectralLocalizerOrigin_sq {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {g ε : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hg : ((g ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2) :
    ((g ^ 2 - 2 * ε : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H := by
  let L := spectralLocalizerOrigin X Y H
  let Q := quadraticOperator X Y H
  let D := L ^ 2 - Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hL : L.IsHermitian := by
    change (spectralLocalizerOrigin X Y H).IsHermitian
    rw [spectralLocalizerOrigin_eq_localizer]
    exact spectralLocalizer_isHermitian 0 0 0 hX hY hH
  have hL2 : (L ^ 2).IsHermitian := hL.pow 2
  have hQ : Q.IsHermitian := quadraticOperator_isHermitian hX hY hH
  have hD : D.IsHermitian := hL2.sub (isHermitian_kronecker_one hQ)
  have hD_norm : ‖D‖ ≤ 2 * ε :=
    norm_spectralLocalizerOrigin_sq_sub_quadratic_le hXY hHX hHY
  have hD_le : D ≤ ((2 * ε : ℝ) : ℂ) • 1 :=
    (isHermitian_le_l2_opNorm_smul_one hD).trans (real_smul_one_le_real_smul_one hD_norm)
  have hQ_kron : ((g ^ 2 - 2 * ε : ℝ) : ℂ) • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) ≤
      Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hpos1 : (L ^ 2 - ((g ^ 2 : ℝ) : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hg
    have hpos2 : (((2 * ε : ℝ) : ℂ) • 1 - D).PosSemidef := Matrix.le_iff.mp hD_le
    have heq : Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((g ^ 2 - 2 * ε : ℝ) : ℂ) • 1 =
        (L ^ 2 - ((g ^ 2 : ℝ) : ℂ) • 1) + (((2 * ε : ℝ) : ℂ) • 1 - D) := by
      simp only [D, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_smul]
      abel
    rw [heq]
    exact hpos1.add hpos2
  exact (kronecker_one_smul_one_le_iff _ Q).mp hQ_kron

/-- Eq. (L1097) upper bound: an upper Loewner bound $L_{(0,0,0)}(X, Y, H)^2 \le G^2 I$ implies
$Q(X, Y, H) \le (G^2 + 2\epsilon) I$. -/
theorem quadraticOperator_le_of_spectralLocalizerOrigin_sq_le {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {G ε : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hG : (spectralLocalizerOrigin X Y H) ^ 2 ≤ ((G ^ 2 : ℝ) : ℂ) • 1) :
    quadraticOperator X Y H ≤ ((G ^ 2 + 2 * ε : ℝ) : ℂ) • 1 := by
  let L := spectralLocalizerOrigin X Y H
  let Q := quadraticOperator X Y H
  let D := L ^ 2 - Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hL : L.IsHermitian := by
    change (spectralLocalizerOrigin X Y H).IsHermitian
    rw [spectralLocalizerOrigin_eq_localizer]
    exact spectralLocalizer_isHermitian 0 0 0 hX hY hH
  have hL2 : (L ^ 2).IsHermitian := hL.pow 2
  have hQ : Q.IsHermitian := quadraticOperator_isHermitian hX hY hH
  have hD : D.IsHermitian := hL2.sub (isHermitian_kronecker_one hQ)
  have hD_norm : ‖D‖ ≤ 2 * ε :=
    norm_spectralLocalizerOrigin_sq_sub_quadratic_le hXY hHX hHY
  have hle_D : ((-(2 * ε) : ℝ) : ℂ) • 1 ≤ D :=
    (real_smul_one_le_real_smul_one (neg_le_neg hD_norm)).trans
      (isHermitian_neg_l2_opNorm_smul_one_le hD)
  have hQ_kron : Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
      ((G ^ 2 + 2 * ε : ℝ) : ℂ) • (1 : Matrix (n × Fin 2) (n × Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hpos1 : (((G ^ 2 : ℝ) : ℂ) • 1 - L ^ 2).PosSemidef := Matrix.le_iff.mp hG
    have hpos2 : (D - ((-(2 * ε) : ℝ) : ℂ) • 1).PosSemidef := Matrix.le_iff.mp hle_D
    have heq : ((G ^ 2 + 2 * ε : ℝ) : ℂ) • 1 - Q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (((G ^ 2 : ℝ) : ℂ) • 1 - L ^ 2) + (D - ((-(2 * ε) : ℝ) : ℂ) • 1) := by
      simp only [D, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat, add_smul, neg_smul]
      abel
    rw [heq]
    exact hpos1.add hpos2
  exact (kronecker_one_le_smul_one_iff _ Q).mp hQ_kron

/-- Eq. (L1097): two-sided Loewner bounds $g^2 I \le L_{(0,0,0)}(X, Y, H)^2 \le G^2 I$ imply
$(g^2 - 2\epsilon) I \le Q(X, Y, H) \le (G^2 + 2\epsilon) I$. -/
theorem quadraticOperator_loewner_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {g G ε : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε)
    (hg : ((g ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2)
    (hG : (spectralLocalizerOrigin X Y H) ^ 2 ≤ ((G ^ 2 : ℝ) : ℂ) • 1) :
    ((g ^ 2 - 2 * ε : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H ∧
      quadraticOperator X Y H ≤ ((G ^ 2 + 2 * ε : ℝ) : ℂ) • 1 :=
  ⟨le_quadraticOperator_of_le_spectralLocalizerOrigin_sq hX hY hH hXY hHX hHY hg,
    quadraticOperator_le_of_spectralLocalizerOrigin_sq_le hX hY hH hXY hHX hHY hG⟩

/-- The square of the local Clifford gap $\mu_{(0,0,0)}(X, Y, H)^2$ gives a Loewner lower bound
for $L_{(0,0,0)}(X, Y, H)^2$. -/
theorem localCliffordGap_sq_smul_one_le_spectralLocalizerOrigin_sq {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer 0 0 0 X Y H).IsHermitian) :
    ((localCliffordGap 0 0 0 hHerm ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2 := by
  rw [spectralLocalizerOrigin_eq_localizer, Matrix.le_iff]
  let L := spectralLocalizer 0 0 0 X Y H
  let U := hHerm.eigenvectorUnitary
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (n × Fin 2)))
  have hL2 : L ^ 2 = Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
      (Matrix.diagonal fun i ↦ ((hHerm.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    have hL_spec : L = Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
        (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) := hHerm.spectral_theorem
    rw [sq, hL_spec, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    simp [sq, Complex.ofReal_mul]
  have hdiff : L ^ 2 - ((localCliffordGap 0 0 0 hHerm ^ 2 : ℝ) : ℂ) • 1 =
      Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
        (Matrix.diagonal fun i ↦
          ((hHerm.eigenvalues i ^ 2 - localCliffordGap 0 0 0 hHerm ^ 2 : ℝ) : ℂ)) := by
    rw [hL2, real_smul_one_eq_conjStarAlgAut U (localCliffordGap 0 0 0 hHerm ^ 2), ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (U : Matrix (n × Fin 2) (n × Fin 2) ℂ) :=
    isUnit_iff_exists_inv.mpr
      ⟨(U : Matrix (n × Fin 2) (n × Fin 2) ℂ)ᴴ, Matrix.mem_unitaryGroup_iff.mp U.2⟩
  change ((U : Matrix (n × Fin 2) (n × Fin 2) ℂ) * _ *
    star (U : Matrix (n × Fin 2) (n × Fin 2) ℂ)).PosSemidef
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff]
  intro i
  rw [RCLike.nonneg_iff]
  refine ⟨sub_nonneg.mpr ?_, rfl⟩
  have hg_nonneg : 0 ≤ localCliffordGap 0 0 0 hHerm := by
    rw [localCliffordGap_def, Finset.le_inf'_iff]
    intro k _
    exact abs_nonneg _
  have hgap_le : localCliffordGap 0 0 0 hHerm ≤ |hHerm.eigenvalues i| := by
    have heq : hHerm.eigenvalues i = hHerm.eigenvalues₀ (e.symm i) := by
      simpa [e] using hHerm.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [heq, localCliffordGap_def]
    exact Finset.inf'_le _ (Finset.mem_univ (e.symm i))
  have hsq : localCliffordGap 0 0 0 hHerm ^ 2 ≤ |hHerm.eigenvalues i| ^ 2 :=
    pow_le_pow_left₀ hg_nonneg hgap_le 2
  simpa [sq_abs] using hsq

/-- Conversely, a Loewner lower bound $c^2 I \le L_{(0,0,0)}(X, Y, H)^2$ with $0 \le c$ implies
$c \le \mu_{(0,0,0)}(X, Y, H)$. -/
theorem le_localCliffordGap_of_sq_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {X Y H : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hHerm : (spectralLocalizer 0 0 0 X Y H).IsHermitian)
    (hlow : ((c ^ 2 : ℝ) : ℂ) • 1 ≤ (spectralLocalizerOrigin X Y H) ^ 2) :
    c ≤ localCliffordGap 0 0 0 hHerm := by
  rw [spectralLocalizerOrigin_eq_localizer] at hlow
  let L := spectralLocalizer 0 0 0 X Y H
  let U := hHerm.eigenvectorUnitary
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (n × Fin 2)))
  have hL2 : L ^ 2 = Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
      (Matrix.diagonal fun i ↦ ((hHerm.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
    have hL_spec : L = Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
        (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) := hHerm.spectral_theorem
    rw [sq, hL_spec, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    simp [sq, Complex.ofReal_mul]
  have hdiff : L ^ 2 - ((c ^ 2 : ℝ) : ℂ) • 1 =
      Unitary.conjStarAlgAut ℂ (Matrix (n × Fin 2) (n × Fin 2) ℂ) U
        (Matrix.diagonal fun i ↦ ((hHerm.eigenvalues i ^ 2 - c ^ 2 : ℝ) : ℂ)) := by
    rw [hL2, real_smul_one_eq_conjStarAlgAut U (c ^ 2), ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, hdiff, Unitary.conjStarAlgAut_apply] at hlow
  have hU : IsUnit (U : Matrix (n × Fin 2) (n × Fin 2) ℂ) :=
    isUnit_iff_exists_inv.mpr
      ⟨(U : Matrix (n × Fin 2) (n × Fin 2) ℂ)ᴴ, Matrix.mem_unitaryGroup_iff.mp U.2⟩
  change ((U : Matrix (n × Fin 2) (n × Fin 2) ℂ) * _ *
    star (U : Matrix (n × Fin 2) (n × Fin 2) ℂ)).PosSemidef at hlow
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU, Matrix.posSemidef_diagonal_iff] at hlow
  rw [localCliffordGap_def, Finset.le_inf'_iff]
  intro i _
  have hi := hlow (e i)
  rw [RCLike.nonneg_iff] at hi
  have hi' : c ^ 2 ≤ hHerm.eigenvalues (e i) ^ 2 := sub_nonneg.mp hi.1
  rw [hHerm.eigenvalues_apply_equivOfCardEq i] at hi'
  have hsq : c ^ 2 ≤ |hHerm.eigenvalues₀ i| ^ 2 := by simpa [sq_abs] using hi'
  exact (sq_le_sq₀ hc (abs_nonneg _)).mp hsq

/-- A strictly positive Loewner lower bound $c I \le A$ on a Hermitian matrix implies
$A$ is positive definite. -/
theorem isHermitian_posDef_of_smul_one_le {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hlow : ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ A) :
    A.PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [hA.posDef_iff_eigenvalues_pos]
  have heig := (isHermitian_smul_one_le_iff hA c).mp hlow
  exact fun i ↦ lt_of_lt_of_le hc (heig i)

/-- If $c I \le Q(X, Y, H)$ with $c > 0$, then $Q(X, Y, H)$ is positive definite. -/
theorem quadraticOperator_posDef_of_loewner_bound {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H) :
    (quadraticOperator X Y H).PosDef :=
  isHermitian_posDef_of_smul_one_le (quadraticOperator_isHermitian hX hY hH) hc hlow

/-- If $c I \le Q(X, Y, H)$ with $c > 0$, then $Q(X, Y, H)$ is strictly positive and invertible,
and $\lVert Q(X, Y, H)^{-1} \rVert \le c^{-1}$. -/
theorem quadraticOperator_inv_norm_le_of_loewner_bound {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hc : 0 < c) (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H) :
    IsStrictlyPositive (quadraticOperator X Y H) ∧
      IsUnit (quadraticOperator X Y H) ∧
      ‖(quadraticOperator X Y H)⁻¹‖ ≤ c⁻¹ := by
  have hQ : (quadraticOperator X Y H).PosDef :=
    quadraticOperator_posDef_of_loewner_bound hX hY hH hc hlow
  have hStrict : IsStrictlyPositive (quadraticOperator X Y H) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr hQ
  have hUnit : IsUnit (quadraticOperator X Y H) := hQ.isUnit
  have heig : ∀ i, c ≤ hQ.isHermitian.eigenvalues i :=
    (isHermitian_smul_one_le_iff hQ.isHermitian c).mp hlow
  have h0_not_mem : (0 : ℂ) ∉ spectrum ℂ (quadraticOperator X Y H) := by
    rw [hQ.isHermitian.spectrum_eq_image_range]
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    have hi0 : hQ.isHermitian.eigenvalues i = 0 := Complex.ofReal_eq_zero.mp hi
    linarith [heig i]
  have hnorm_inv : ‖(quadraticOperator X Y H)⁻¹‖ ≤ c⁻¹ := by
    have hinv_eq := hQ.isHermitian.l2_opNorm_inv_sub_smul_one h0_not_mem
    simp only [zero_smul, sub_zero] at hinv_eq
    rw [hinv_eq, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hc.le)]
    intro i
    rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg (le_trans hc.le (heig i))]
    exact inv_anti₀ hc (heig i)
  exact ⟨hStrict, hUnit, hnorm_inv⟩

/-- Under two-sided Loewner bounds $c I \le Q(X, Y, H) \le C I$, the real spectrum and
eigenvalues of $Q(X, Y, H)$ lie in $[c, C]$. -/
theorem quadraticOperator_spectrum_subset_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {c C : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hlow : ((c : ℝ) : ℂ) • 1 ≤ quadraticOperator X Y H)
    (hupp : quadraticOperator X Y H ≤ ((C : ℝ) : ℂ) • 1) :
    let hQ := quadraticOperator_isHermitian hX hY hH
    spectrum ℝ (quadraticOperator X Y H) ⊆ Set.Icc c C ∧
      ∀ i : n, hQ.eigenvalues i ∈ Set.Icc c C := by
  intro hQ
  have hge := (isHermitian_smul_one_le_iff hQ c).mp hlow
  have hle := (isHermitian_le_smul_one_iff hQ C).mp hupp
  have heig : ∀ i : n, hQ.eigenvalues i ∈ Set.Icc c C := fun i ↦ ⟨hge i, hle i⟩
  refine ⟨?_, heig⟩
  rw [hQ.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact heig i

/-- If $Q(X, Y, H) \le C I$ with $0 \le C$ and $X, Y, H$ Hermitian, then $\lVert Q(X, Y, H) \rVert
\le C$ and $\lVert X \rVert, \lVert Y \rVert, \lVert H \rVert \le \sqrt{C}$. -/
theorem l2_opNorm_quadraticOperator_and_components_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {C : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (hC : 0 ≤ C) (hupp : quadraticOperator X Y H ≤ ((C : ℝ) : ℂ) • 1) :
    ‖quadraticOperator X Y H‖ ≤ C ∧
      ‖X‖ ≤ Real.sqrt C ∧ ‖Y‖ ≤ Real.sqrt C ∧ ‖H‖ ≤ Real.sqrt C := by
  have hQ_psd := quadraticOperator_posSemidef hX hY hH
  have hle_C : ∀ {P : Matrix n n ℂ}, P.PosSemidef → P ≤ ((C : ℝ) : ℂ) • 1 → ‖P‖ ≤ C := by
    intro P hP hPC
    rw [hP.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]
    intro i
    rw [Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
    exact (isHermitian_le_smul_one_iff hP.isHermitian C).mp hPC i
  have hXX_psd := posSemidef_mul_self_of_isHermitian hX
  have hYY_psd := posSemidef_mul_self_of_isHermitian hY
  have hHH_psd := posSemidef_mul_self_of_isHermitian hH
  have hXX_le : X * X ≤ ((C : ℝ) : ℂ) • 1 := by
    refine le_trans ?_ hupp
    rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - X * X = Y * Y + H * H := by abel
    rw [heq]
    exact hYY_psd.add hHH_psd
  have hYY_le : Y * Y ≤ ((C : ℝ) : ℂ) • 1 := by
    refine le_trans ?_ hupp
    rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - Y * Y = X * X + H * H := by abel
    rw [heq]
    exact hXX_psd.add hHH_psd
  have hHH_le : H * H ≤ ((C : ℝ) : ℂ) • 1 := by
    refine le_trans ?_ hupp
    rw [Matrix.le_iff, quadraticOperator_def]
    have heq : X * X + Y * Y + H * H - H * H = X * X + Y * Y := by abel
    rw [heq]
    exact hXX_psd.add hYY_psd
  have hnorm_sq : ∀ {A : Matrix n n ℂ}, A.IsHermitian → A * A ≤ ((C : ℝ) : ℂ) • 1 →
      ‖A‖ ≤ Real.sqrt C := by
    intro A hA hAC
    have hAA_psd := posSemidef_mul_self_of_isHermitian hA
    have hsq : ‖A‖ ^ 2 ≤ C := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self A, hA.eq]
      exact hle_C hAA_psd hAC
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨hle_C hQ_psd hupp, hnorm_sq hX hXX_le, hnorm_sq hY hYY_le, hnorm_sq hH hHH_le⟩

end

end Papers.arxiv_2503_03948
