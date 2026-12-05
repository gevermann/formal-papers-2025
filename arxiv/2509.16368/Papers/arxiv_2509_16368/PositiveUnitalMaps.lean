module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16368.PauliBasis
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Normal

import PaperLib.Analysis.OperatorSpace.Choi
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz

/-!
# Positive Unital Maps, Positivity Hierarchy, and Choi–Kadison Inequalities

Choi's normal operator inequality, Kadison's inequality for self-adjoint operators, strictness of
the positivity hierarchy $CP = P_d \subset \dots \subset P_2 \subsetneq KS \subsetneq P_1$ on
$M_2(\mathbb{C})$, and the Bloch-ball characterization and norm bounds for positive unital qubit
maps.

## Main declarations

- `Papers.arxiv_2509_16368.choi_normal_inequality`,
  `Papers.arxiv_2509_16368.kadison_inequality`: Choi's inequality for normal matrices and
  Kadison's inequality for self-adjoint matrices under positive unital maps.
- `Papers.arxiv_2509_16368.not_id_mul_star_le_star_mul_self`: counterexample to the swapped-order
  inequality $\Phi(X^* X) \ge \Phi(X)\Phi(X^*)$ on non-normal $2 \times 2$ matrices.
- `Papers.arxiv_2509_16368.isCompletelyPositive_iff_isKPositive_card`,
  `Papers.arxiv_2509_16368.isKPositive_two_implies_isKadisonSchwarz`,
  `Papers.arxiv_2509_16368.transposeQubitMap`,
  `Papers.arxiv_2509_16368.exists_isPositiveMap_not_isKadisonSchwarz`,
  `Papers.arxiv_2509_16368.exists_isKadisonSchwarz_not_isKPositive_two`: positivity hierarchy
  and strict inclusions $P_2 \subsetneq KS \subsetneq P_1$ on $M_2(\mathbb{C})$.
- `Papers.arxiv_2509_16368.real_params_of_adjointPreserving_unital`,
  `Papers.arxiv_2509_16368.exists_realUnitalPauliMap_of_adjointPreserving_unital`: reality of
  Bloch parameters for adjoint-preserving unital qubit maps.
- `Papers.arxiv_2509_16368.isPositiveMap_realUnitalPauliMap_iff`,
  `Papers.arxiv_2509_16368.isPositiveMap_unital_iff`: Bloch-ball characterization of positive
  unital maps on $M_2(\mathbb{C})$.
- `Papers.arxiv_2509_16368.opNorm_le_one_add_norm_of_isPositiveMap`,
  `Papers.arxiv_2509_16368.norm_lambda_le_one_of_isPositiveMap`: operator-norm and shift bounds
  $\|T\| \le 1 + \|\boldsymbol{\lambda}\|$ and $\|\boldsymbol{\lambda}\| \le 1$.
- `Papers.arxiv_2509_16368.opNorm_diagonal_le_norm`,
  `Papers.arxiv_2509_16368.exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm`:
  diagonal Bloch matrix operator-norm bound and certified positive unital map counterexample.

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 2 (lines 224–238, compiled Eqs. 2.1–2.2): `choi_normal_inequality`,
    `kadison_inequality`, `not_id_mul_star_le_star_mul_self`,
    `isCompletelyPositive_iff_isKPositive_card`, `isKPositive_two_implies_isKadisonSchwarz`,
    `transposeQubitMap`, `exists_isPositiveMap_not_isKadisonSchwarz`,
    `exists_isKadisonSchwarz_not_isKPositive_two`.
  - Section 3, Lemma 3.1 (lines 286–288): `real_params_of_adjointPreserving_unital`,
    `exists_realUnitalPauliMap_of_adjointPreserving_unital`.
  - Section 3, Theorem 3.2 (lines 290–301): `isPositiveMap_realUnitalPauliMap_iff`,
    `isPositiveMap_unital_iff`.
  - Section 3, Corollary 3.3 (lines 303–323): `opNorm_le_one_add_norm_of_isPositiveMap`,
    `norm_lambda_le_one_of_isPositiveMap`.
  - Section 3, Example 1, compiled Eqs. (3.8)–(3.9) (lines 325–338): `opNorm_diagonal_le_norm`,
    `exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm`.

## Formalization Notes

- Section 2, compiled Eq. (2.1) (line 229): writes $\Phi(X^* X) \ge \Phi(X)\Phi(X^*)$ alongside
  $\Phi(X^* X) \ge \Phi(X^*)\Phi(X)$; for non-normal $X$, the dual inequality is
  $\Phi(X X^*) \ge \Phi(X)\Phi(X^*)$ (see `IsKadisonSchwarz.map_mul_star_le`), whereas
  $\Phi(X^* X) \ge \Phi(X)\Phi(X^*)$ fails even for $\Phi = \mathrm{id}$
  (`not_id_mul_star_le_star_mul_self`).
- Section 3, Example 1, compiled Eq. (3.9) & line 337 (lines 335–338): writes
  $\sup_{\|\mathbf{w}\| \le 1} \|(a_1 w_1, a_2 w_2, a_3 w_3)\| =
  \sup_{\|\mathbf{w}\| \le 1} \|\langle \mathbf{a}, \mathbf{w} \rangle\| \le \|\mathbf{a}\|$ and
  concludes $\|\mathbf{a}\| \le 1 + \|\boldsymbol{\lambda}\|$; on a positive unital map (such as
  $\boldsymbol{\lambda} = 0, \mathbf{a} = (1, 1, 0)$), the middle relation is strict
  ($\|T\| < \|\mathbf{a}\|$) and the final inequality
  $\|\mathbf{a}\| \le 1 + \|\boldsymbol{\lambda}\|$ fails
  (`exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm`).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2509_16368

/-! ### Choi's normal inequality and Kadison's inequality -/

section ChoiKadison

private lemma choi_normal_left {n : Type*} [Fintype n] [DecidableEq n] {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] B) (h1 : IsUnitalMap Φ) (hpos : IsPositiveMap Φ)
    {X : CStarMatrix n n ℂ} (hN : IsStarNormal (CStarMatrix.ofMatrix.symm X)) :
    star (Φ X) * Φ X ≤ Φ (star X * X) := by
  let Xm : Matrix n n ℂ := CStarMatrix.ofMatrix.symm X
  obtain ⟨U, hU, d, hd⟩ :=
    @Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal n _ _ Xm hN
  let e : Matrix n n ℂ ≃⋆ₐ[ℂ] CStarMatrix n n ℂ := CStarMatrix.ofMatrixStarAlgEquiv
  let Ucs : CStarMatrix n n ℂ := e U
  have hU1 : Ucs * star Ucs = 1 := by
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp hU, map_one]
  have hU2 : star Ucs * Ucs = 1 := by
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp hU, map_one]
  let P : n → CStarMatrix n n ℂ := fun i ↦ Ucs * CStarMatrix.stdBasis i i * star Ucs
  have hP_nonneg (i : n) : 0 ≤ P i := by
    have hsq : star (CStarMatrix.stdBasis i i * star Ucs) *
        (CStarMatrix.stdBasis i i * star Ucs) = P i := by
      simp only [P, star_mul, star_star, CStarMatrix.star_stdBasis, mul_assoc]
      rw [← mul_assoc (CStarMatrix.stdBasis i i) (CStarMatrix.stdBasis i i),
        CStarMatrix.stdBasis_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    exact hsq ▸ star_mul_self_nonneg _
  have hP_star (i : n) : star (P i) = P i := by
    simp only [P, star_mul, star_star, CStarMatrix.star_stdBasis, mul_assoc]
  have hP_mul (i j : n) : P i * P j = if i = j then P i else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [P, ↓reduceIte, mul_assoc]
      rw [← mul_assoc (star Ucs) Ucs, hU2, one_mul,
        ← mul_assoc (CStarMatrix.stdBasis i i) (CStarMatrix.stdBasis i i),
        CStarMatrix.stdBasis_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · simp only [P, hij, ↓reduceIte, mul_assoc]
      rw [← mul_assoc (star Ucs) Ucs, hU2, one_mul,
        ← mul_assoc (CStarMatrix.stdBasis i i) (CStarMatrix.stdBasis j j),
        CStarMatrix.stdBasis_mul, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), zero_mul, mul_zero]
  have hP_sum : (∑ i : n, P i) = 1 := by
    simp_rw [P, ← Finset.sum_mul, ← Finset.mul_sum, ← CStarMatrix.one_eq_sum_stdBasis,
      mul_one, hU1]
  have hXm : Xm = U * Matrix.diagonal d * star U := by
    calc Xm = 1 * Xm * 1 := by rw [one_mul, mul_one]
      _ = (U * star U) * Xm * (U * star U) := by rw [Matrix.mem_unitaryGroup_iff.mp hU]
      _ = U * (star U * Xm * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hd]
  have hdiag : Matrix.diagonal d = ∑ i : n, d i • Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      symm
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hi
        simp [hi]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    · rw [Matrix.diagonal_apply_ne _ hab]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs with h
      · exact False.elim (hab (h.1.symm.trans h.2))
      · rw [mul_zero]
  have hX_eq : X = ∑ i : n, d i • P i := by
    have hX0 : X = e Xm := by
      have h1 : (CStarMatrix.ofMatrix Xm : CStarMatrix n n ℂ) = e Xm :=
        congrFun (CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv (n := n) (A := ℂ)) Xm
      exact (CStarMatrix.ofMatrix.apply_symm_apply X).symm.trans h1
    rw [hX0, hXm, hdiag]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      map_sum, map_smul, map_mul, map_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstd : e (Matrix.single i i 1) = CStarMatrix.stdBasis i i :=
      (congrFun (CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv (n := n) (A := ℂ))
        (Matrix.single i i 1)).symm
    rw [hstd]
  have hXX_eq : star X * X = ∑ i : n, (star (d i) * d i) • P i := by
    have hstarX : star X = ∑ i : n, star (d i) • P i := by
      conv_lhs => rw [hX_eq]
      simp only [star_sum, star_smul, hP_star]
    rw [hstarX, hX_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · simp only [smul_mul_smul_comm, hP_mul i i, ↓reduceIte]
    · intro j _ hj
      simp only [smul_mul_smul_comm, hP_mul i j, hj.symm, ↓reduceIte, smul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  let b : n → B := fun i ↦ Φ (P i)
  have hb_nonneg (i : n) : 0 ≤ b i := hpos _ (hP_nonneg i)
  have hb_star (i : n) : star (b i) = b i := (IsSelfAdjoint.of_nonneg (hb_nonneg i)).star_eq
  have hb_sum : (∑ i : n, b i) = 1 := by
    simp_rw [b, ← map_sum, hP_sum, h1.map_one]
  let y : B := Φ X
  have hy_eq : y = ∑ i : n, d i • b i := by
    dsimp [y]
    conv_lhs => rw [hX_eq]
    simp [map_sum, map_smul, b]
  have hy_star : star y = ∑ i : n, star (d i) • b i := by
    rw [hy_eq]
    simp only [star_sum, star_smul, hb_star]
  have hterm_nonneg (i : n) :
      0 ≤ star (d i • (1 : B) - y) * b i * (d i • (1 : B) - y) :=
    star_left_conjugate_nonneg (hb_nonneg i) _
  have hsum_nonneg :
      0 ≤ ∑ i : n, star (d i • (1 : B) - y) * b i * (d i • (1 : B) - y) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  have hexpand (i : n) :
      star (d i • (1 : B) - y) * b i * (d i • (1 : B) - y) =
        (star (d i) * d i) • b i - star (d i) • (b i * y) -
          d i • (star y * b i) + star y * b i * y := by
    simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul, mul_comm (d i) (star (d i))]
    abel_nf
  have hsum_eq :
      (∑ i : n, star (d i • (1 : B) - y) * b i * (d i • (1 : B) - y)) =
        Φ (star X * X) - star y * y := by
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1_sum : (∑ i : n, (star (d i) * d i) • b i) = Φ (star X * X) := by
      rw [hXX_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ (map_smul Φ (star (d i) * d i) (P i)).symm
    have h2_sum : (∑ i : n, star (d i) • (b i * y)) = star y * y := by
      simp_rw [← smul_mul_assoc, ← Finset.sum_mul, ← hy_star]
    have h3_sum : (∑ i : n, d i • (star y * b i)) = star y * y := by
      simp_rw [← mul_smul_comm, ← Finset.mul_sum, ← hy_eq]
    have h4_sum : (∑ i : n, star y * b i * y) = star y * y := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hb_sum, mul_one]
    rw [h1_sum, h2_sum, h3_sum, h4_sum]
    abel
  rw [hsum_eq, sub_nonneg] at hsum_nonneg
  exact hsum_nonneg

/-- **Choi's Normal Inequality**: for any positive unital linear map $\Phi : M_n(\mathbb{C}) \to B$
and any normal matrix $X \in M_n(\mathbb{C})$, both
$\Phi(X)^* \Phi(X) \le \Phi(X^* X)$ and $\Phi(X) \Phi(X)^* \le \Phi(X X^*)$ hold. -/
theorem choi_normal_inequality {n : Type*} [Fintype n] [DecidableEq n] {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] B) (h1 : IsUnitalMap Φ) (hpos : IsPositiveMap Φ)
    {X : CStarMatrix n n ℂ} (hN : IsStarNormal (CStarMatrix.ofMatrix.symm X)) :
    star (Φ X) * Φ X ≤ Φ (star X * X) ∧ Φ X * star (Φ X) ≤ Φ (X * star X) := by
  refine ⟨choi_normal_left Φ h1 hpos hN, ?_⟩
  have hN_star : IsStarNormal (CStarMatrix.ofMatrix.symm (star X)) := by
    rw [CStarMatrix.ofMatrix_symm_star, ← Matrix.star_eq_conjTranspose]
    exact ⟨by rw [star_star]; exact hN.star_comm_self.symm⟩
  have hleft := choi_normal_left Φ h1 hpos hN_star
  rwa [star_star, hpos.map_star X, star_star] at hleft

/-- **Kadison's Inequality**: for any positive unital linear map $\Phi : M_n(\mathbb{C}) \to B$
and any self-adjoint matrix $X \in M_n(\mathbb{C})$, $\Phi(X)^2 \le \Phi(X^2)$. -/
theorem kadison_inequality {n : Type*} [Fintype n] [DecidableEq n] {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix n n ℂ →ₗ[ℂ] B) (h1 : IsUnitalMap Φ) (hpos : IsPositiveMap Φ)
    {X : CStarMatrix n n ℂ} (hX : IsSelfAdjoint X) :
    Φ X * Φ X ≤ Φ (X * X) := by
  have hN : IsStarNormal (CStarMatrix.ofMatrix.symm X) := by
    have hsa : IsSelfAdjoint (CStarMatrix.ofMatrix.symm X) := by
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, ← CStarMatrix.ofMatrix_symm_star, hX.star_eq]
    exact ⟨by rw [hsa.star_eq]⟩
  have h := (choi_normal_inequality Φ h1 hpos hN).1
  rwa [(hpos.isSelfAdjoint hX).star_eq, hX.star_eq] at h

private lemma not_stdBasis_zero_zero_le_one_one :
    ¬ (CStarMatrix.stdBasis (0 : Fin 2) 0 ≤ CStarMatrix.stdBasis 1 1) := by
  intro hle
  have h00 := CStarMatrix.nonneg_diag_of_nonneg (sub_nonneg.mpr hle) 0
  simp only [CStarMatrix.sub_apply, CStarMatrix.stdBasis_apply, Fin.isValue, one_ne_zero,
    and_self, ↓reduceIte, zero_sub] at h00
  have h00_re : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.le_def.mp h00).1
  norm_num at h00_re

/-- Counterexample showing that $\Phi(X) \Phi(X)^* \le \Phi(X^* X)$ fails for non-normal
$X \in M_2(\mathbb{C})$ even when $\Phi = \mathrm{id}$. -/
theorem not_id_mul_star_le_star_mul_self :
    ∃ X : QubitMat, ¬ ((LinearMap.id : QubitMat →ₗ[ℂ] QubitMat) X *
        star ((LinearMap.id : QubitMat →ₗ[ℂ] QubitMat) X) ≤
        (LinearMap.id : QubitMat →ₗ[ℂ] QubitMat) (star X * X)) := by
  refine ⟨CStarMatrix.stdBasis (0 : Fin 2) 1, fun hle ↦ ?_⟩
  simp only [LinearMap.id_coe, id_eq, CStarMatrix.star_stdBasis, CStarMatrix.stdBasis_mul,
    ↓reduceIte] at hle
  exact not_stdBasis_zero_zero_le_one_one hle

end ChoiKadison

/-! ### Positivity hierarchy on $M_d(\mathbb{C})$ and $M_2(\mathbb{C})$ -/

section Hierarchy

/-- A linear map on $M_d(\mathbb{C})$ is completely positive if and only if it is
$d$-positive. -/
theorem isCompletelyPositive_iff_isKPositive_card {d : ℕ} {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : CStarMatrix (Fin d) (Fin d) ℂ →ₗ[ℂ] B) :
    IsCompletelyPositive Φ ↔ IsKPositive d Φ := by
  rw [isCompletelyPositive_def]
  simp_rw [isKPositive_def]
  rw [CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg,
    ← CStarMatrix.forall_map_cstarMatrix_card_nonneg_iff_choiMatrix_nonneg,
    Fintype.card_fin]

/-- Every unital $2$-positive linear map between unital C⋆-algebras is a Kadison–Schwarz map. -/
theorem isKPositive_two_implies_isKadisonSchwarz {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {Φ : A →ₗ[ℂ] B} (h1 : IsUnitalMap Φ) (h2 : IsKPositive 2 Φ) :
    IsKadisonSchwarz Φ :=
  ⟨h1, fun x ↦ Φ.star_map_mul_map_le_of_cstarMatrix_fin_two h1 h2 x⟩

/-- The transposition map $X \mapsto X^{\mathsf{T}}$ on $M_2(\mathbb{C})$. -/
def transposeQubitMap : QubitMat →ₗ[ℂ] QubitMat :=
  CStarMatrix.transposeLinearMap (Fin 2)

/-- Definitional unfolding of `transposeQubitMap`. -/
theorem transposeQubitMap_def :
    transposeQubitMap = CStarMatrix.transposeLinearMap (Fin 2) := rfl

/-- Evaluation of `transposeQubitMap` as matrix transposition. -/
@[simp, grind =]
theorem transposeQubitMap_apply (X : QubitMat) :
    transposeQubitMap X = X.transpose := rfl

/-- The transposition map on $M_2(\mathbb{C})$ is unital. -/
theorem isUnitalMap_transposeQubitMap : IsUnitalMap transposeQubitMap :=
  CStarMatrix.transposeLinearMap_one

/-- The transposition map on $M_2(\mathbb{C})$ is positive. -/
theorem isPositiveMap_transposeQubitMap : IsPositiveMap transposeQubitMap :=
  fun _ hx ↦ (CStarMatrix.transposeLinearMap_nonneg_iff _).mpr hx

/-- The transposition map on $M_2(\mathbb{C})$ is not completely positive. -/
theorem not_isCompletelyPositive_transposeQubitMap :
    ¬ IsCompletelyPositive transposeQubitMap := by
  intro hcp
  have h2 : IsKPositive 2 transposeQubitMap := hcp.isKPositive 2
  have hmap := h2 (CStarMatrix.universalChoi (Fin 2)) CStarMatrix.universalChoi_nonneg
  change 0 ≤ (CStarMatrix.universalChoi (Fin 2)).map (CStarMatrix.transposeLinearMap (Fin 2))
    at hmap
  rw [← CStarMatrix.choiMatrix_def] at hmap
  exact CStarMatrix.not_choiMatrix_transposeLinearMap_nonneg hmap

/-- The transposition map on $M_2(\mathbb{C})$ is not a Kadison–Schwarz map. -/
theorem not_isKadisonSchwarz_transposeQubitMap : ¬ IsKadisonSchwarz transposeQubitMap := by
  intro hKS
  have hle := hKS.schwarz (CStarMatrix.stdBasis 0 1)
  have h1 : transposeQubitMap (CStarMatrix.stdBasis 0 1) = CStarMatrix.stdBasis 1 0 := by
    ext i j
    simp [CStarMatrix.stdBasis_apply, and_comm, eq_comm]
  have h2 : transposeQubitMap (star (CStarMatrix.stdBasis (0 : Fin 2) 1) *
      CStarMatrix.stdBasis 0 1) = CStarMatrix.stdBasis 1 1 := by
    ext i j
    simp [CStarMatrix.stdBasis_apply, and_comm, eq_comm]
  rw [h1, h2, CStarMatrix.star_stdBasis, CStarMatrix.stdBasis_mul] at hle
  simp only [↓reduceIte] at hle
  exact not_stdBasis_zero_zero_le_one_one hle

/-- Strict inclusion $KS \subsetneq P_1$ on $M_2(\mathbb{C})$: there exists a positive unital map
that is not a Kadison–Schwarz map. -/
theorem exists_isPositiveMap_not_isKadisonSchwarz :
    ∃ Φ : QubitMat →ₗ[ℂ] QubitMat,
      IsUnitalMap Φ ∧ IsPositiveMap Φ ∧ ¬ IsKadisonSchwarz Φ :=
  ⟨transposeQubitMap, isUnitalMap_transposeQubitMap, isPositiveMap_transposeQubitMap,
    not_isKadisonSchwarz_transposeQubitMap⟩

private lemma kadisonSchwarz_diag_four_sevenths :
    IsKadisonSchwarz
      (realUnitalPauliMap 0 (Matrix.diagonal ![(4 / 7 : ℝ), 4 / 7, 0])) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(4 / 7 : ℝ), 4 / 7, 0]
  let Φ : QubitMat →ₗ[ℂ] QubitMat := realUnitalPauliMap 0 T
  refine ⟨isUnitalMap_realUnitalPauliMap 0 T, fun X ↦ ?_⟩
  obtain ⟨⟨w₀, w⟩, rfl⟩ := pauliEquiv.surjective X
  rw [pauliEquiv_apply, ← sub_nonneg]
  set x₀ : ℝ := (w 0).re
  set y₀ : ℝ := (w 0).im
  set x₁ : ℝ := (w 1).re
  set y₁ : ℝ := (w 1).im
  set x₂ : ℝ := (w 2).re
  set y₂ : ℝ := (w 2).im
  let u₀ : ℝ := (33 / 49) * (x₀ ^ 2 + y₀ ^ 2 + x₁ ^ 2 + y₁ ^ 2) + (x₂ ^ 2 + y₂ ^ 2)
  let u : Fin 3 → ℝ :=
    ![ (8 / 7) * (y₁ * x₂ - x₁ * y₂),
       (8 / 7) * (y₂ * x₀ - x₂ * y₀),
       -(32 / 49) * (y₀ * x₁ - x₀ * y₁) ]
  let r : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm u
  have hdiff : Φ (star (pauliCombine w₀ w) * pauliCombine w₀ w) -
      star (Φ (pauliCombine w₀ w)) * Φ (pauliCombine w₀ w) = realPauli u₀ r := by
    rw [star_pauliCombine_mul_pauliCombine]
    simp only [Φ, realUnitalPauliMap_pauliCombine, star_pauliCombine, pauliCombine_mul_pauliCombine,
      realPauli_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dotProduct, cross_apply, Fin.sum_univ_three, T, Matrix.diagonal_apply,
        r, u₀, u, Complex.ext_iff, x₀, y₀, x₁, y₁, x₂, y₂] <;>
      norm_cast <;> constructor <;> ring
  rw [hdiff, realPauli_nonneg_iff]
  have hu₀_nonneg : 0 ≤ u₀ := by
    dsimp [u₀]
    positivity
  have hnorm_sq : ‖r‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [r, Real.norm_eq_abs]
  have hid : u₀ ^ 2 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) =
      (833 / 2401) * (x₀ ^ 2 + y₀ ^ 2 + x₁ ^ 2 + y₁ ^ 2) ^ 2 +
        (256 / 2401) * (x₀ ^ 2 + y₀ ^ 2 - x₁ ^ 2 - y₁ ^ 2) ^ 2 +
        (2 / 49) * (x₂ ^ 2 + y₂ ^ 2) * (x₀ ^ 2 + y₀ ^ 2 + x₁ ^ 2 + y₁ ^ 2) +
        (x₂ ^ 2 + y₂ ^ 2) ^ 2 +
        (64 / 49) * (x₁ * x₂ + y₁ * y₂) ^ 2 +
        (64 / 49) * (x₂ * x₀ + y₂ * y₀) ^ 2 +
        (1024 / 2401) * (x₀ * x₁ + y₀ * y₁) ^ 2 := by
    dsimp [u₀, u]
    ring
  have hdiff_nonneg : 0 ≤ u₀ ^ 2 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
    rw [hid]
    positivity
  have hsq_le : ‖r‖ ^ 2 ≤ u₀ ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hsq_le hu₀_nonneg).2

private lemma not_isKPositive_two_diag_four_sevenths :
    ¬ IsKPositive 2
      (realUnitalPauliMap 0 (Matrix.diagonal ![(4 / 7 : ℝ), 4 / 7, 0])) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(4 / 7 : ℝ), 4 / 7, 0]
  let Φ : QubitMat →ₗ[ℂ] QubitMat := realUnitalPauliMap 0 T
  intro h2
  have hmap : 0 ≤ (CStarMatrix.universalChoi (Fin 2)).map Φ :=
    h2 (CStarMatrix.universalChoi (Fin 2)) CStarMatrix.universalChoi_nonneg
  have hflat : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv
      ((CStarMatrix.universalChoi (Fin 2)).map Φ) :=
    (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff _).mpr hmap
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
  have hq := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hflat) v
  have hstd00 : CStarMatrix.stdBasis (0 : Fin 2) 0 = pauliCombine (1 / 2) ![0, 0, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply]
    norm_num
  have hstd01 : CStarMatrix.stdBasis (0 : Fin 2) 1 =
      pauliCombine 0 ![1 / 2, Complex.I / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply, Complex.ext_iff]
    norm_num
  have hstd10 : CStarMatrix.stdBasis (1 : Fin 2) 0 =
      pauliCombine 0 ![1 / 2, -Complex.I / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply, Complex.ext_iff]
    · norm_num
    · norm_num
  have hstd11 : CStarMatrix.stdBasis (1 : Fin 2) 1 = pauliCombine (1 / 2) ![0, 0, -1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply] <;> norm_num
  have hΦ00 : Φ (CStarMatrix.stdBasis 0 0) = pauliCombine (1 / 2) ![0, 0, 0] := by
    rw [hstd00]
    simp only [Φ, realUnitalPauliMap_pauliCombine]
    congr 1
    · simp
    · ext i; fin_cases i <;> simp [T, Fin.sum_univ_three]
  have hΦ11 : Φ (CStarMatrix.stdBasis 1 1) = pauliCombine (1 / 2) ![0, 0, 0] := by
    rw [hstd11]
    simp only [Φ, realUnitalPauliMap_pauliCombine]
    congr 1
    · simp
    · ext i; fin_cases i <;> simp [T, Fin.sum_univ_three]
  have hΦ01 : Φ (CStarMatrix.stdBasis 0 1) =
      pauliCombine 0 ![(4 / 7 : ℂ) * (1 / 2), (4 / 7 : ℂ) * (Complex.I / 2), 0] := by
    rw [hstd01]
    simp only [Φ, realUnitalPauliMap_pauliCombine]
    congr 1
    · simp
    · ext i; fin_cases i <;> simp [T, Fin.sum_univ_three]
  have hΦ10 : Φ (CStarMatrix.stdBasis 1 0) =
      pauliCombine 0 ![(4 / 7 : ℂ) * (1 / 2), (4 / 7 : ℂ) * (-Complex.I / 2), 0] := by
    rw [hstd10]
    simp only [Φ, realUnitalPauliMap_pauliCombine]
    congr 1
    · simp
    · ext i; fin_cases i <;> simp [T, Fin.sum_univ_three]
  have hval : (∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      star (v p) * (CStarMatrix.blockNonUnitalStarAlgEquiv
        ((CStarMatrix.universalChoi (Fin 2)).map Φ)) p q * v q) = (-1 / 7 : ℂ) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.map_apply, CStarMatrix.universalChoi_apply, v]
    simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, and_self, ↓reduceIte, zero_ne_one,
      and_true, and_false, star_one, one_mul, mul_one, star_zero, zero_mul, mul_zero, add_zero,
      zero_add, star_neg, neg_mul, mul_neg, neg_neg]
    rw [hΦ00, hΦ01, hΦ10, hΦ11]
    simp only [pauliCombine_apply_zero_zero, pauliCombine_apply_zero_one,
      pauliCombine_apply_one_zero, pauliCombine_apply_one_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hval] at hq
  have hre : (0 : ℝ) ≤ (-1 / 7 : ℂ).re := (Complex.le_def.mp hq).1
  norm_num at hre

/-- Strict inclusion $P_2 \subsetneq KS$ on $M_2(\mathbb{C})$: there exists a unital
Kadison–Schwarz map on $M_2(\mathbb{C})$ that is neither $2$-positive nor completely positive. -/
theorem exists_isKadisonSchwarz_not_isKPositive_two :
    ∃ Φ : QubitMat →ₗ[ℂ] QubitMat,
      IsKadisonSchwarz Φ ∧ ¬ IsKPositive 2 Φ ∧ ¬ IsCompletelyPositive Φ := by
  refine ⟨realUnitalPauliMap 0 (Matrix.diagonal ![(4 / 7 : ℝ), 4 / 7, 0]),
    kadisonSchwarz_diag_four_sevenths, not_isKPositive_two_diag_four_sevenths, fun hcp ↦ ?_⟩
  exact not_isKPositive_two_diag_four_sevenths (hcp.isKPositive 2)

end Hierarchy

/-! ### 4 × 4 Bloch matrix representation and characterization of positive unital maps -/

section PositiveUnitalQubit

/-- Block $4 \times 4$ matrix representation $F = \begin{pmatrix} 1 & \boldsymbol{\lambda} \\
\mathbf{0} & T \end{pmatrix}$ of a unital qubit map in the Pauli basis. -/
def pauliBlockMatrix (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) lam) 0 T

/-- Definitional unfolding of `pauliBlockMatrix`. -/
theorem pauliBlockMatrix_def (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    pauliBlockMatrix lam T = Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) lam) 0 T := rfl

/-- A linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ is unital if and only if its Pauli
coordinate representation has the $4 \times 4$ block matrix form `pauliBlockMatrix lam T`. -/
theorem isUnitalMap_iff_exists_pauliBlockMatrix (Φ : QubitMat →ₗ[ℂ] QubitMat) :
    IsUnitalMap Φ ↔ ∃ (lam : Fin 3 → ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ),
      ∀ (w₀ : ℂ) (w : Fin 3 → ℂ),
        let out : Fin 1 ⊕ Fin 3 → ℂ :=
          (pauliBlockMatrix lam T).mulVec (Sum.elim (fun _ ↦ w₀) w)
        pauliCoordC (Φ (pauliCombine w₀ w)) = (out (Sum.inl 0), fun i ↦ out (Sum.inr i)) := by
  constructor
  · intro h1
    refine ⟨pauliLambda Φ, pauliMatrix Φ, fun w₀ w ↦ ?_⟩
    dsimp only
    rw [eq_unitalPauliMap_of_unital h1, unitalPauliMap_pauliCombine, pauliCoordC_pauliCombine]
    ext1
    · simp [pauliBlockMatrix_def, Matrix.mulVec, dotProduct]
    · ext i
      simp [pauliBlockMatrix_def, Matrix.mulVec, dotProduct]
  · rintro ⟨lam, T, hrep⟩
    have h := hrep 1 0
    rw [pauliCombine_one_zero] at h
    have hcoord : pauliCoordC (Φ 1) = (1, 0) := by
      rw [h]
      ext1
      · simp [pauliBlockMatrix_def, Matrix.fromBlocks_mulVec]
      · ext i
        simp [pauliBlockMatrix_def, Matrix.mulVec, dotProduct]
    rw [isUnitalMap_def, eq_pauliCombine_pauliCoordC (Φ 1), hcoord, pauliCombine_one_zero]

/-- Adjoint-preserving unital linear maps on $M_2(\mathbb{C})$ have real Pauli parameters
$\boldsymbol{\lambda}$ and $T$. -/
theorem real_params_of_adjointPreserving_unital {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (h1 : IsUnitalMap Φ) (hadj : ∀ x : QubitMat, Φ (star x) = star (Φ x)) :
    (∀ i : Fin 3, (pauliLambda Φ i).im = 0) ∧
      (∀ i j : Fin 3, (pauliMatrix Φ i j).im = 0) := by
  have hstep : ∀ j : Fin 3,
      (pauliLambda Φ j).im = 0 ∧ ∀ i : Fin 3, (pauliMatrix Φ i j).im = 0 := by
    intro j
    have hvec : Φ (pauliVec j) = pauliCombine (pauliLambda Φ j) (fun i ↦ pauliMatrix Φ i j) := by
      conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
      have hpv : pauliVec j = pauliCombine 0 (Pi.single j 1) := by
        simp [pauliCombine_def]
      rw [hpv, unitalPauliMap_pauliCombine]
      simp [Pi.single_apply]
    have hsa : IsSelfAdjoint (pauliCombine (pauliLambda Φ j) (fun i ↦ pauliMatrix Φ i j)) := by
      rw [← hvec, IsSelfAdjoint, ← hadj (pauliVec j), star_pauliVec]
    exact (isSelfAdjoint_pauliCombine_iff _ _).mp hsa
  exact ⟨fun i ↦ (hstep i).1, fun i j ↦ (hstep j).2 i⟩

/-- Every adjoint-preserving unital linear map on $M_2(\mathbb{C})$ is of the form
`realUnitalPauliMap lam T` for some $\boldsymbol{\lambda} \in \mathbb{R}^3$ and
$T \in M_3(\mathbb{R})$. -/
theorem exists_realUnitalPauliMap_of_adjointPreserving_unital {Φ : QubitMat →ₗ[ℂ] QubitMat}
    (h1 : IsUnitalMap Φ) (hadj : ∀ x : QubitMat, Φ (star x) = star (Φ x)) :
    ∃ (lam : EuclideanSpace ℝ (Fin 3)) (T : Matrix (Fin 3) (Fin 3) ℝ),
      Φ = realUnitalPauliMap lam T := by
  obtain ⟨hlam, hT⟩ := real_params_of_adjointPreserving_unital h1 hadj
  let lam : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (pauliLambda Φ i).re)
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (pauliMatrix Φ i j).re
  refine ⟨lam, T, ?_⟩
  conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
  rw [realUnitalPauliMap_def]
  congr 1
  · ext i
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hlam i))).symm
  · ext i j
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hT i j))).symm

private lemma realUnitalPauliMap_realPauli (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    realUnitalPauliMap lam T (realPauli r₀ r) =
      realPauli (r₀ + inner ℝ lam r) ((Matrix.toEuclideanLin T) r) := by
  rw [realPauli_def, realUnitalPauliMap_pauliCombine, realPauli_def]
  congr 1
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, mul_comm]
  · ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Bloch-ball positivity criterion for real-parameterized unital maps on $M_2(\mathbb{C})$:
`realUnitalPauliMap lam T` is positive if and only if
$\|T \mathbf{w}\| \le 1 + \langle \boldsymbol{\lambda}, \mathbf{w} \rangle$ for all
$\|\mathbf{w}\| \le 1$. -/
theorem isPositiveMap_realUnitalPauliMap_iff (lam : EuclideanSpace ℝ (Fin 3))
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    IsPositiveMap (realUnitalPauliMap lam T) ↔
      ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ 1 →
        ‖Matrix.toEuclideanLin T w‖ ≤ 1 + inner ℝ lam w := by
  constructor
  · intro hpos w hw
    have hx : 0 ≤ realPauli 1 w := (realPauli_nonneg_iff 1 w).mpr hw
    have hmap : 0 ≤ realUnitalPauliMap lam T (realPauli 1 w) := hpos _ hx
    rw [realUnitalPauliMap_realPauli, realPauli_nonneg_iff] at hmap
    exact hmap
  · intro hball x hx
    obtain ⟨r₀, r, rfl⟩ := (isSelfAdjoint_iff_exists_realPauli x).mp (IsSelfAdjoint.of_nonneg hx)
    have hr : ‖r‖ ≤ r₀ := (realPauli_nonneg_iff r₀ r).mp hx
    have hr₀ : 0 ≤ r₀ := le_trans (norm_nonneg r) hr
    rw [realUnitalPauliMap_realPauli, realPauli_nonneg_iff]
    rcases hr₀.eq_or_lt with rfl | hr₀_pos
    · have hr_zero : r = 0 := norm_le_zero_iff.mp hr
      simp [hr_zero]
    · let w : EuclideanSpace ℝ (Fin 3) := r₀⁻¹ • r
      have hw_norm : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀_pos.le)]
        exact (inv_mul_le_one₀ hr₀_pos).mpr hr
      have hw_bound := hball w hw_norm
      have hr_eq : r = r₀ • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hr₀_pos.ne']
      rw [hr_eq, map_smul, norm_smul, Real.norm_of_nonneg hr₀_pos.le, real_inner_smul_right]
      calc r₀ * ‖Matrix.toEuclideanLin T w‖
          ≤ r₀ * (1 + inner ℝ lam w) := mul_le_mul_of_nonneg_left hw_bound hr₀_pos.le
        _ = r₀ + r₀ * inner ℝ lam w := by ring

/-- Complete characterization of positivity for a unital linear map
$\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ in terms of its Bloch vector
$\boldsymbol{\lambda}$ and matrix $T$. -/
theorem isPositiveMap_unital_iff {Φ : QubitMat →ₗ[ℂ] QubitMat} (h1 : IsUnitalMap Φ) :
    IsPositiveMap Φ ↔
      (∀ i : Fin 3, (pauliLambda Φ i).im = 0) ∧
      (∀ i j : Fin 3, (pauliMatrix Φ i j).im = 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ 1 →
        ‖Matrix.toEuclideanLin (Matrix.of fun i j ↦ (pauliMatrix Φ i j).re) w‖ ≤
          1 + ∑ i : Fin 3, (pauliLambda Φ i).re * w i := by
  let lam : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (pauliLambda Φ i).re)
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (pauliMatrix Φ i j).re
  have hinner (w : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ lam w = ∑ i : Fin 3, (pauliLambda Φ i).re * w i := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [lam, Fin.sum_univ_three, mul_comm]
  constructor
  · intro hpos
    obtain ⟨hlam, hT⟩ := real_params_of_adjointPreserving_unital h1 hpos.map_star
    have hΦ : Φ = realUnitalPauliMap lam T := by
      conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
      rw [realUnitalPauliMap_def]
      congr 1
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hlam i))).symm
      · ext i j
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hT i j))).symm
    have hball := (isPositiveMap_realUnitalPauliMap_iff lam T).mp (hΦ ▸ hpos)
    refine ⟨hlam, hT, fun w hw ↦ ?_⟩
    simpa [T, hinner w] using hball w hw
  · rintro ⟨hlam, hT, hball⟩
    have hΦ : Φ = realUnitalPauliMap lam T := by
      conv_lhs => rw [eq_unitalPauliMap_of_unital h1]
      rw [realUnitalPauliMap_def]
      congr 1
      · ext i
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hlam i))).symm
      · ext i j
        exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hT i j))).symm
    rw [hΦ, isPositiveMap_realUnitalPauliMap_iff]
    intro w hw
    simpa [T, hinner w] using hball w hw

/-- Operator-norm bound $\|T\| \le 1 + \|\boldsymbol{\lambda}\|$ for any positive unital map
`realUnitalPauliMap lam T`. -/
theorem opNorm_le_one_add_norm_of_isPositiveMap {lam : EuclideanSpace ℝ (Fin 3)}
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hpos : IsPositiveMap (realUnitalPauliMap lam T)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖ ≤ 1 + ‖lam‖ := by
  have hball := (isPositiveMap_realUnitalPauliMap_iff lam T).mp hpos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let w : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hw_bound : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) T w‖ ≤ 1 + ‖lam‖ := by
      rw [Matrix.toEuclideanCLM_apply]
      calc ‖Matrix.toEuclideanLin T w‖
          ≤ 1 + inner ℝ lam w := hball w hw_norm.le
        _ ≤ 1 + ‖lam‖ * ‖w‖ := by gcongr; exact real_inner_le_norm lam w
        _ = 1 + ‖lam‖ := by rw [hw_norm, mul_one]
    have hx_eq : x = ‖x‖ • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hx_pos.ne']
    conv_lhs => rw [hx_eq, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw_bound hx_pos.le

/-- Shift-norm bound $\|\boldsymbol{\lambda}\| \le 1$ for any positive unital map
`realUnitalPauliMap lam T`. -/
theorem norm_lambda_le_one_of_isPositiveMap {lam : EuclideanSpace ℝ (Fin 3)}
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hpos : IsPositiveMap (realUnitalPauliMap lam T)) :
    ‖lam‖ ≤ 1 := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hball := (isPositiveMap_realUnitalPauliMap_iff lam T).mp hpos
    let w : EuclideanSpace ℝ (Fin 3) := -(‖lam‖⁻¹ • lam)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le),
        inv_mul_cancel₀ hlam_pos.ne']
    have hw_bound := hball w hw_norm.le
    have hnonneg : 0 ≤ 1 + inner ℝ lam w := le_trans (norm_nonneg _) hw_bound
    have hinner : inner ℝ lam w = -‖lam‖ := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    linarith

/-- For a diagonal $3 \times 3$ matrix $\mathrm{diag}(\mathbf{a})$, the Euclidean operator norm
satisfies $\|\mathrm{diag}(\mathbf{a})\| \le \|\mathbf{a}\|$. -/
theorem opNorm_diagonal_le_norm (a : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun w ↦ ?_
  have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a) w‖ ^ 2 =
      ∑ i : Fin 3, a i ^ 2 * w i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]
    change ‖(Matrix.diagonal a.ofLp).mulVec w.ofLp i‖ ^ 2 = _
    rw [Matrix.mulVec_diagonal]
    simp [Real.norm_eq_abs, mul_pow]
  have hrhs : (‖a‖ * ‖w‖) ^ 2 = (∑ i : Fin 3, a i ^ 2) * (∑ j : Fin 3, w j ^ 2) := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hle : (∑ i : Fin 3, a i ^ 2 * w i ^ 2) ≤
      (∑ i : Fin 3, a i ^ 2) * (∑ j : Fin 3, w j ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (a i))
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a) w‖ ^ 2 ≤ (‖a‖ * ‖w‖) ^ 2 := by
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Certified positive unital diagonal map witness ($\boldsymbol{\lambda} = 0$,
$\mathbf{a} = (1, 1, 0)$) satisfying both $\|\mathrm{diag}(\mathbf{a})\| < \|\mathbf{a}\|$ and
$1 + \|\boldsymbol{\lambda}\| < \|\mathbf{a}\|$. -/
theorem exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm :
    ∃ lam a : EuclideanSpace ℝ (Fin 3),
      IsPositiveMap (realUnitalPauliMap lam (Matrix.diagonal a)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)‖ < ‖a‖ ∧
      1 + ‖lam‖ < ‖a‖ := by
  let a : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 1, 0]
  refine ⟨0, a, ?_, ?_, ?_⟩
  · rw [isPositiveMap_realUnitalPauliMap_iff]
    intro w hw
    simp only [inner_zero_left, add_zero]
    have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal a) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      have hd0 : (Matrix.toEuclideanLin (Matrix.diagonal a) w) 0 = w 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, a]
      have hd1 : (Matrix.toEuclideanLin (Matrix.diagonal a) w) 1 = w 1 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, a]
      have hd2 : (Matrix.toEuclideanLin (Matrix.diagonal a) w) 2 = 0 := by
        have ha2 : a 2 = 0 := rfl
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, ha2]
      rw [hd0, hd1, hd2]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (w 2)]
    exact le_trans ((abs_le_of_sq_le_sq' hsq (norm_nonneg w)).2) hw
  · have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a) w‖ ^ 2 =
          w 0 ^ 2 + w 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Matrix.mulVec_diagonal, Real.norm_eq_abs, a]
      have hrhs : (1 * ‖w‖) ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs]
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal a) w‖ ^ 2 ≤ (1 * ‖w‖) ^ 2 := by
        linarith [sq_nonneg (w 2)]
      rw [one_mul] at hsq ⊢
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg w)).2
    have ha_sq : ‖a‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [a]
      norm_num
    have ha_gt : 1 < ‖a‖ := by nlinarith [norm_nonneg a]
    exact lt_of_le_of_lt hop ha_gt
  · rw [norm_zero, add_zero]
    have ha_sq : ‖a‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [a]
      norm_num
    nlinarith [norm_nonneg a]

end PositiveUnitalQubit

end Papers.arxiv_2509_16368
