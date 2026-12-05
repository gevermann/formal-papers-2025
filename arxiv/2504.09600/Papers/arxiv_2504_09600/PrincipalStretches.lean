module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis, "Uniqueness for Some Mixed
   Problems of Nonlinear Elastostatics", arXiv:2504.09600, https://arxiv.org/abs/2504.09600.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.Defs
public import TauCeti.Analysis.Matrix.SingularValues

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Principal Stretches and Isotropic Stored-Energy Representations

This module develops the kinematics of principal stretches (decreasing singular values) on
$\mathrm{Lin}_+$ and the representation theory of isotropic $C^2$ stored-energy functions via
symmetric functions on the positive orthant $\mathbb{R}_+^N$, together with simultaneous proper
orthogonal singular-value diagonalization of deformation gradients and their first
Piola--Kirchhoff stress tensors.

## Main declarations

- `Papers.«arxiv-2504.09600».posOrthant`, `Papers.«arxiv-2504.09600».principalStretches`,
  `Papers.«arxiv-2504.09600».IsIsotropicEnergy`, `Papers.«arxiv-2504.09600».IsSymmetricStretchFn`,
  `Papers.«arxiv-2504.09600».stretchRep`, `Papers.«arxiv-2504.09600».stretchPartial`: the positive
  orthant
  $\mathbb{R}_+^N$, decreasing principal stretches $\lambda(F)$, isotropy on $\mathrm{Lin}_+$,
  symmetric functions on $\mathbb{R}_+^N$, diagonal stretch representation
  $\Phi(\mu) = W(\mathrm{diag}(\mu))$, and coordinate partial derivatives $\partial_i \Phi(\mu)$.
- `Papers.«arxiv-2504.09600».exists_orthPos_svd`,
  `Papers.«arxiv-2504.09600».isIsotropicEnergy_iff_exists_symmetric_stretchFn`,
  `Papers.«arxiv-2504.09600».exists_orthPos_svd_and_piolaStress`: proper-orthogonal singular-value
  decomposition on $\mathrm{Lin}_+$, equivalence between isotropy of $W$ and symmetric
  principal-stretch representation $W(F) = \Phi(\lambda(F))$, and simultaneous $\mathrm{Orth}_+$
  singular-value decomposition of $F$ and $S(F)$.
- `Papers.«arxiv-2504.09600».IsStretchConvexAt`,
`Papers.«arxiv-2504.09600».IsPairwiseNondecreasingAt`,
  `Papers.«arxiv-2504.09600».IsIsolatedConvexAt`: stretch convexity, pairwise nondecreasing
  condition
  $\partial_i \Phi + \partial_j \Phi \ge 0$, and isolated points of convexity on $\mathbb{R}_+^N$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 4 (`\label{s4}`), `\eqref{Phi}`, `\eqref{ss2}`, `\label{isp}`, `\eqref{fs}`:
  `Papers.«arxiv-2504.09600».posOrthant`, `Papers.«arxiv-2504.09600».principalStretches`,
  `Papers.«arxiv-2504.09600».IsIsotropicEnergy`, `Papers.«arxiv-2504.09600».IsSymmetricStretchFn`,
  `Papers.«arxiv-2504.09600».stretchRep`, `Papers.«arxiv-2504.09600».stretchPartial`,
  `Papers.«arxiv-2504.09600».isSymmetricStretchFn_stretchRep`,
  `Papers.«arxiv-2504.09600».eq_stretchRep_principalStretches`,
  `Papers.«arxiv-2504.09600».eqOn_stretchRep_of_isSymmetricStretchFn`,
  `Papers.«arxiv-2504.09600».isIsotropicEnergy_iff_exists_symmetric_stretchFn`,
  `Papers.«arxiv-2504.09600».contDiffOn_stretchRep`,
  `Papers.«arxiv-2504.09600».piolaStress_diagonal_of_isIsotropicEnergy`,
  `Papers.«arxiv-2504.09600».piolaStress_mul_orthPos_of_isIsotropicEnergy`,
  `Papers.«arxiv-2504.09600».exists_orthPos_svd_and_piolaStress`,
  `Papers.«arxiv-2504.09600».IsStretchConvexAt`,
  `Papers.«arxiv-2504.09600».IsPairwiseNondecreasingAt`,
  `Papers.«arxiv-2504.09600».IsIsolatedConvexAt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff Topology

/-! ### Positive Orthant, Principal Stretches, and Isotropic Stretch Representations -/

/-- The positive orthant $\mathbb{R}_+^N = \{\mu \in \mathbb{R}^N \mid \forall i,\, \mu_i > 0\}$. -/
def posOrthant (N : ℕ) : Set (Fin N → ℝ) := {μ | ∀ i, 0 < μ i}

theorem posOrthant_def (N : ℕ) : posOrthant N = {μ | ∀ i, 0 < μ i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {N : ℕ} {μ : Fin N → ℝ} :
    μ ∈ posOrthant N ↔ ∀ i, 0 < μ i := by rfl

/-- The positive orthant $\mathbb{R}_+^N$ is open in $\mathbb{R}^N$. -/
theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  have heq : posOrthant N = ⋂ i : Fin N, {μ : Fin N → ℝ | 0 < μ i} := by
    ext μ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- The positive orthant $\mathbb{R}_+^N$ is convex. -/
theorem convex_posOrthant (N : ℕ) : Convex ℝ (posOrthant N) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [hμ₂ i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hμ₁ i)) (mul_nonneg hb (hμ₂ i).le)

/-- Every diagonal matrix with entries in $\mathbb{R}_+^N$ belongs to $\mathrm{Lin}_+$. -/
theorem diagonal_mem_linPos_of_mem_posOrthant {N : ℕ} {μ : Fin N → ℝ}
    (hμ : μ ∈ posOrthant N) : Matrix.diagonal μ ∈ linPos N := by
  rw [mem_linPos_iff, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ mem_posOrthant_iff.mp hμ i

/-- Permuting coordinates preserves membership in the positive orthant $\mathbb{R}_+^N$. -/
theorem comp_perm_mem_posOrthant {N : ℕ} {μ : Fin N → ℝ}
    (hμ : μ ∈ posOrthant N) (σ : Equiv.Perm (Fin N)) : μ ∘ σ ∈ posOrthant N := by
  rw [mem_posOrthant_iff]
  intro i
  exact mem_posOrthant_iff.mp hμ (σ i)

/-- The decreasing list of principal stretches (singular values)
$\lambda(F) = (\lambda_0(F), \ldots, \lambda_{N-1}(F))$ of an $N \times N$ real matrix $F$. -/
noncomputable def principalStretches {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ :=
  fun i : Fin N ↦ (Matrix.toEuclideanLin F).singularValues i

theorem principalStretches_def {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    principalStretches F = fun i : Fin N ↦ (Matrix.toEuclideanLin F).singularValues i := by rfl

@[simp, grind =]
theorem principalStretches_apply {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    principalStretches F i = (Matrix.toEuclideanLin F).singularValues i := by rfl

/-- The principal stretches $\lambda_0(F) \ge \cdots \ge \lambda_{N-1}(F)$ are antitone in the
index. -/
theorem antitone_principalStretches {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    Antitone (principalStretches F) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin F).singularValues_antitone hij

private lemma principalStretches_nonneg {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ principalStretches F i :=
  (Matrix.toEuclideanLin F).singularValues_nonneg i

private lemma singularValues_toEuclideanLin_eq_iff_principalStretches_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} :
    (Matrix.toEuclideanLin A).singularValues = (Matrix.toEuclideanLin B).singularValues ↔
      principalStretches A = principalStretches B := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  constructor
  · intro h
    ext i
    rw [principalStretches_apply, principalStretches_apply, h]
  · intro h
    ext k
    by_cases hk : k < N
    · exact congrFun h ⟨k, hk⟩
    · have hle : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) ≤ k := by omega
      rw [(Matrix.toEuclideanLin A).singularValues_of_finrank_le hle,
        (Matrix.toEuclideanLin B).singularValues_of_finrank_le hle]

private lemma exists_orthPos_mul_mul_orthPos_iff {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} :
    (∃ Q ∈ orthPos N, ∃ R ∈ orthPos N, B = Q * A * R) ↔
      principalStretches A = principalStretches B ∧ A.det = B.det := by
  rw [← singularValues_toEuclideanLin_eq_iff_principalStretches_eq,
    ← Matrix.exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq]
  constructor
  · rintro ⟨Q, hQ, R, hR, hB⟩
    exact ⟨⟨Q, mem_orthPos_iff_mem_specialUnitaryGroup.mp hQ⟩,
      ⟨R, mem_orthPos_iff_mem_specialUnitaryGroup.mp hR⟩, hB⟩
  · rintro ⟨Q, R, hB⟩
    exact ⟨Q.1, mem_orthPos_iff_mem_specialUnitaryGroup.mpr Q.2,
      R.1, mem_orthPos_iff_mem_specialUnitaryGroup.mpr R.2, hB⟩

/-- Every matrix $F \in \mathrm{Lin}_+$ has strictly positive principal stretches
$\lambda(F) \in \mathbb{R}_+^N$. -/
theorem principalStretches_mem_posOrthant {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) : principalStretches F ∈ posOrthant N := by
  rw [mem_posOrthant_iff]
  intro i
  have hdet : F.det ≠ 0 := (mem_linPos_iff.mp hF).ne'
  have hinj_mul : Function.Injective F.mulVec :=
    Matrix.posDef_rightCauchyGreen_iff_mulVec_injective.mp
      (Matrix.posDef_rightCauchyGreen_iff_det_ne_zero.mpr hdet)
  have hinj : Function.Injective (Matrix.toEuclideanLin F) := by
    intro x y hxy
    exact WithLp.ofLp_injective 2 (hinj_mul (congrArg WithLp.ofLp hxy))
  have hlt : (i : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simp [finrank_euclideanSpace]
  exact ((Matrix.toEuclideanLin F).injective_iff_forall_lt_finrank_singularValues_pos.mp hinj)
    i hlt

/-- For $F \in \mathrm{Lin}_+$, the product of the principal stretches equals $\det F$. -/
theorem prod_principalStretches_eq_det {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) : ∏ i : Fin N, principalStretches F i = F.det := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary F
  have hdet_eq : F.det = (U : Matrix (Fin N) (Fin N) ℝ).det *
      (∏ i : Fin N, principalStretches F i) * (V : Matrix (Fin N) (Fin N) ℝ).det := by
    conv_lhs => rw [hSVD]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    rfl
  have hU_abs : |(U : Matrix (Fin N) (Fin N) ℝ).det| = 1 := by
    simpa [Real.norm_eq_abs] using
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2)
  have hV_abs : |(V : Matrix (Fin N) (Fin N) ℝ).det| = 1 := by
    simpa [Real.norm_eq_abs] using
      CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary V.2)
  have hprod_pos : 0 < ∏ i : Fin N, principalStretches F i :=
    Finset.prod_pos fun i _ ↦ mem_posOrthant_iff.mp (principalStretches_mem_posOrthant hF) i
  have hF_pos : 0 < F.det := mem_linPos_iff.mp hF
  have habs_eq : |F.det| = |∏ i : Fin N, principalStretches F i| := by
    rw [hdet_eq, abs_mul, abs_mul, hU_abs, hV_abs, one_mul, mul_one]
  rwa [abs_of_pos hF_pos, abs_of_pos hprod_pos, eq_comm] at habs_eq

/-- For every $F \in \mathbb{R}^{N \times N}$, the sum of the squared principal stretches equals
the squared Frobenius norm $\|F\|_{\mathrm{F}}^2$. -/
theorem sum_sq_principalStretches_eq_norm_sq {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    ∑ i : Fin N, principalStretches F i ^ 2 = ‖F‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have hF : ‖F‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) (Matrix.toEuclideanLin F) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hsq := (Matrix.toEuclideanLin F).sq_frobenius_apply_eq_sum_sq_singularValues
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
    simp [finrank_euclideanSpace]
  rw [hF, hsq]
  let eqv : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) ≃ Fin N := finCongr hfin
  rw [← eqv.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [eqv, principalStretches_apply]

/-- The principal-stretch map $F \mapsto \lambda(F)$ is continuous on $\mathbb{R}^{N \times N}$. -/
theorem continuous_principalStretches (N : ℕ) :
    Continuous (principalStretches (N := N)) := by
  have hgram_cont : Continuous (fun F : Matrix (Fin N) (Fin N) ℝ ↦
      (⟨Fᵀ * F, by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.isHermitian_conjTranspose_mul_self F⟩ :
        {A : Matrix (Fin N) (Fin N) ℝ // A.IsHermitian})) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).subtype_mk _
  have heig_cont := Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)
  apply continuous_pi
  intro i
  let idx : Fin (Fintype.card (Fin N)) := finCongr (Fintype.card_fin N).symm i
  have h_eq : (fun F : Matrix (Fin N) (Fin N) ℝ ↦ principalStretches F i) =
      fun F ↦ √((show (Fᵀ * F).IsHermitian by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.isHermitian_conjTranspose_mul_self F).eigenvalues₀ idx) := by
    ext F
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) :=
      finrank_euclideanSpace
    rw [principalStretches_apply]
    have hidx : (idx : ℕ) = (i : ℕ) := rfl
    rw [← hidx, LinearMap.singularValues_fin _ hfin idx, Matrix.IsHermitian.eigenvalues₀]
    congr 1
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
      (by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact (Matrix.toLpLin_mul_same 2 Fᴴ F).symm) _ _ hfin) idx
  rw [h_eq]
  exact Real.continuous_sqrt.comp ((continuous_apply idx).comp (heig_cont.comp hgram_cont))

private lemma principalStretches_diagonal_eq_sortDesc_abs {N : ℕ} (d : Fin N → ℝ) :
    principalStretches (Matrix.diagonal d) = (fun k ↦ |d k|) ∘ Tuple.sortDesc (fun k ↦ |d k|) := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  let π := Tuple.sortDesc (fun k : Fin N ↦ |d k|)
  have hsort := Tuple.antitone_sortDesc (fun k : Fin N ↦ |d k|)
  have hπ : Antitone (fun k : Fin N ↦ ‖d (π k)‖) := fun a b hab ↦ by
    simpa only [Real.norm_eq_abs, Function.comp_apply, π] using hsort hab
  ext i
  simpa only [principalStretches_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Real.norm_eq_abs, Function.comp_apply] using
    Matrix.singularValues_toLin_diagonal e d π hπ i

/-- The principal stretches of $\mathrm{diag}(d)$ equal $d$ when $d \ge 0$ is antitone. -/
theorem principalStretches_diagonal_of_nonneg_of_antitone {N : ℕ} {d : Fin N → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) :
    principalStretches (Matrix.diagonal d) = d := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  have hπ : Antitone (fun k : Fin N ↦ ‖d (Equiv.refl (Fin N) k)‖) := fun a b hab ↦ by
    simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd a), abs_of_nonneg (hd b)]
      using hanti hab
  ext i
  simpa only [principalStretches_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd i)] using
    Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin N)) hπ i

private lemma principalStretches_diagonal_eq_sortDesc_of_posOrthant {N : ℕ} {μ : Fin N → ℝ}
    (hμ : μ ∈ posOrthant N) :
    principalStretches (Matrix.diagonal μ) = μ ∘ Tuple.sortDesc μ := by
  have habs : (fun k : Fin N ↦ |μ k|) = μ := by
    ext k; exact abs_of_pos (mem_posOrthant_iff.mp hμ k)
  rw [principalStretches_diagonal_eq_sortDesc_abs, habs]

private lemma principalStretches_diagonal_comp_perm {N : ℕ} (d : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    principalStretches (Matrix.diagonal (d ∘ σ)) = principalStretches (Matrix.diagonal d) := by
  let P : Matrix.unitaryGroup (Fin N) ℝ :=
    ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_unitary σ⟩
  have hconj : Matrix.diagonal (d ∘ σ) =
      (P : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d *
        (star P : Matrix.unitaryGroup (Fin N) ℝ) := by
    ext i j
    simp only [P, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_permMatrix]
    have hperm_apply (τ : Equiv.Perm (Fin N)) (a b : Fin N) :
        τ.permMatrix ℝ a b = if τ a = b then 1 else 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hperm_apply]
    rw [Finset.sum_eq_single (σ i)]
    · rw [Finset.sum_eq_single (σ i)]
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij]
      · intro k _ hk; simp [hk.symm]
      · simp
    · intro k _ hk
      have hne : σ i ≠ k := hk.symm
      simp [hne]
    · simp
  apply singularValues_toEuclideanLin_eq_iff_principalStretches_eq.mp
  rw [hconj, Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- Two-sided multiplication by proper rotations in $\mathrm{Orth}_+$ preserves $\mathrm{Lin}_+$. -/
theorem mul_mem_linPos_of_orthPos {N : ℕ} {F Q R : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N) :
    Q * F * R ∈ linPos N := by
  rw [mem_linPos_iff, Matrix.det_mul, Matrix.det_mul, (mem_orthPos_iff.mp hQ).2,
    (mem_orthPos_iff.mp hR).2, one_mul, mul_one]
  exact mem_linPos_iff.mp hF

/-- Principal stretches are invariant under two-sided multiplication by $\mathrm{Orth}_+$. -/
theorem principalStretches_mul_orthPos {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    {Q R : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N) :
    principalStretches (Q * F * R) = principalStretches F := by
  let UQ : Matrix.unitaryGroup (Fin N) ℝ :=
    ⟨Q, (Matrix.mem_specialUnitaryGroup_iff.mp
      (mem_orthPos_iff_mem_specialUnitaryGroup.mp hQ)).1⟩
  let UR : Matrix.unitaryGroup (Fin N) ℝ :=
    ⟨R, (Matrix.mem_specialUnitaryGroup_iff.mp
      (mem_orthPos_iff_mem_specialUnitaryGroup.mp hR)).1⟩
  apply singularValues_toEuclideanLin_eq_iff_principalStretches_eq.mp
  exact (Matrix.singularValues_toEuclideanLin_mul_unitary (Q * F) UR).trans
    (Matrix.singularValues_toEuclideanLin_unitary_mul F UQ)

/-- Predicate asserting that $W : \mathbb{R}^{N \times N} \to \mathbb{R}$ is isotropic on
$\mathrm{Lin}_+$ (simultaneously frame-indifferent and materially isotropic):
$W(Q F R) = W(F)$ for all $F \in \mathrm{Lin}_+$ and $Q, R \in \mathrm{Orth}_+$. -/
def IsIsotropicEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) : Prop :=
  ∀ F ∈ linPos N, ∀ Q ∈ orthPos N, ∀ R ∈ orthPos N, W (Q * F * R) = W F

theorem isIsotropicEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    IsIsotropicEnergy W =
      (∀ F ∈ linPos N, ∀ Q ∈ orthPos N, ∀ R ∈ orthPos N, W (Q * F * R) = W F) := by rfl

@[simp, grind =]
theorem isIsotropicEnergy_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ} :
    IsIsotropicEnergy W ↔
      ∀ F ∈ linPos N, ∀ Q ∈ orthPos N, ∀ R ∈ orthPos N, W (Q * F * R) = W F := by rfl

/-- Predicate asserting that $\Phi : \mathbb{R}^N \to \mathbb{R}$ is symmetric under coordinate
permutations on $\mathbb{R}_+^N$. -/
def IsSymmetricStretchFn {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ μ ∈ posOrthant N, ∀ σ : Equiv.Perm (Fin N), Φ (μ ∘ σ) = Φ μ

theorem isSymmetricStretchFn_def {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) :
    IsSymmetricStretchFn Φ =
      (∀ μ ∈ posOrthant N, ∀ σ : Equiv.Perm (Fin N), Φ (μ ∘ σ) = Φ μ) := by rfl

@[simp, grind =]
theorem isSymmetricStretchFn_iff {N : ℕ} {Φ : (Fin N → ℝ) → ℝ} :
    IsSymmetricStretchFn Φ ↔
      ∀ μ ∈ posOrthant N, ∀ σ : Equiv.Perm (Fin N), Φ (μ ∘ σ) = Φ μ := by rfl

/-- The diagonal stretch representation $\Phi(\mu) = W(\mathrm{diag}(\mu))$ of a stored-energy
function $W$. -/
def stretchRep {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (μ : Fin N → ℝ) : ℝ :=
  W (Matrix.diagonal μ)

theorem stretchRep_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    stretchRep W = fun μ ↦ W (Matrix.diagonal μ) := by rfl

@[simp, grind =]
theorem stretchRep_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (μ : Fin N → ℝ) :
    stretchRep W μ = W (Matrix.diagonal μ) := by rfl

/-- The $i$-th partial derivative $\partial_i \Phi(\mu) = D\Phi(\mu)[e_i]$ of a function
$\Phi : \mathbb{R}^N \to \mathbb{R}$. -/
noncomputable def stretchPartial {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ : Fin N → ℝ) (i : Fin N) : ℝ :=
  fderiv ℝ Φ μ (Pi.single i 1)

theorem stretchPartial_def {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ : Fin N → ℝ) (i : Fin N) :
    stretchPartial Φ μ i = fderiv ℝ Φ μ (Pi.single i 1) := by rfl

@[simp, grind =]
theorem stretchPartial_apply {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ : Fin N → ℝ) (i : Fin N) :
    stretchPartial Φ μ i = fderiv ℝ Φ μ (Pi.single i 1) := by rfl

/-- If $W$ is isotropic on $\mathrm{Lin}_+$, then its diagonal stretch representation
$\Phi(\mu) = W(\mathrm{diag}(\mu))$ is symmetric under coordinate permutations on
$\mathbb{R}_+^N$. -/
theorem isSymmetricStretchFn_stretchRep {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hiso : IsIsotropicEnergy W) : IsSymmetricStretchFn (stretchRep W) := by
  intro μ hμ σ
  have h_orbit : ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      Matrix.diagonal (μ ∘ σ) = Q * Matrix.diagonal μ * R := by
    rw [exists_orthPos_mul_mul_orthPos_iff]
    refine ⟨(principalStretches_diagonal_comp_perm μ σ).symm, ?_⟩
    rw [Matrix.det_diagonal, Matrix.det_diagonal]
    exact (Equiv.prod_comp σ μ).symm
  obtain ⟨Q, hQ, R, hR, hdiag⟩ := h_orbit
  rw [stretchRep_apply, stretchRep_apply, hdiag]
  exact hiso (Matrix.diagonal μ) (diagonal_mem_linPos_of_mem_posOrthant hμ) Q hQ R hR

/-- Proper-orthogonal singular-value decomposition $F = Q\,\mathrm{diag}(\lambda(F))\,R$
for $F \in \mathrm{Lin}_+$. -/
theorem exists_orthPos_svd {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      F = Q * Matrix.diagonal (principalStretches F) * R := by
  rw [exists_orthPos_mul_mul_orthPos_iff]
  refine ⟨principalStretches_diagonal_of_nonneg_of_antitone (principalStretches_nonneg F)
    (antitone_principalStretches F), ?_⟩
  rw [Matrix.det_diagonal, prod_principalStretches_eq_det hF]

/-- For an isotropic stored-energy function $W$ on $\mathrm{Lin}_+$, $W(F)$ agrees with
$\Phi(\lambda(F))$ for every $F \in \mathrm{Lin}_+$, where $\Phi(\mu) = W(\mathrm{diag}(\mu))$. -/
theorem eq_stretchRep_principalStretches {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hiso : IsIsotropicEnergy W) {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    W F = stretchRep W (principalStretches F) := by
  obtain ⟨Q, hQ, R, hR, hSVD⟩ := exists_orthPos_svd hF
  conv_lhs => rw [hSVD]
  rw [stretchRep_apply]
  exact hiso (Matrix.diagonal (principalStretches F))
    (diagonal_mem_linPos_of_mem_posOrthant (principalStretches_mem_posOrthant hF)) Q hQ R hR

/-- Uniqueness of the symmetric principal-stretch representation: any symmetric function $\Phi$
on $\mathbb{R}_+^N$ satisfying $W(F) = \Phi(\lambda(F))$ on $\mathrm{Lin}_+$ agrees with
`stretchRep W` everywhere on $\mathbb{R}_+^N$. -/
theorem eqOn_stretchRep_of_isSymmetricStretchFn {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Φ : (Fin N → ℝ) → ℝ} (hΦ : IsSymmetricStretchFn Φ)
    (hW : ∀ F ∈ linPos N, W F = Φ (principalStretches F)) :
    EqOn Φ (stretchRep W) (posOrthant N) := by
  intro μ hμ
  rw [stretchRep_apply, hW (Matrix.diagonal μ) (diagonal_mem_linPos_of_mem_posOrthant hμ),
    principalStretches_diagonal_eq_sortDesc_of_posOrthant hμ, hΦ μ hμ (Tuple.sortDesc μ)]

/-- Characterization of isotropic stored-energy functions on $\mathrm{Lin}_+$ by the existence of
a symmetric function $\Phi : \mathbb{R}_+^N \to \mathbb{R}$ such that $W(F) = \Phi(\lambda(F))$
for all $F \in \mathrm{Lin}_+$. -/
theorem isIsotropicEnergy_iff_exists_symmetric_stretchFn {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} :
    IsIsotropicEnergy W ↔
      ∃ Φ : (Fin N → ℝ) → ℝ, IsSymmetricStretchFn Φ ∧
        ∀ F ∈ linPos N, W F = Φ (principalStretches F) := by
  constructor
  · intro hiso
    exact ⟨stretchRep W, isSymmetricStretchFn_stretchRep hiso,
      fun F hF ↦ eq_stretchRep_principalStretches hiso hF⟩
  · rintro ⟨Φ, -, hΦ⟩
    intro F hF Q hQ R hR
    rw [hΦ (Q * F * R) (mul_mem_linPos_of_orthPos hF hQ hR), hΦ F hF,
      principalStretches_mul_orthPos F hQ hR]

private noncomputable def diagonalCLM (N : ℕ) :
    (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.diagonal
      map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
      map_smul' := fun c x ↦ by
        ext row col
        rcases eq_or_ne row col with rfl | h_ne
        · simp
        · simp [h_ne] }

private lemma diagonalCLM_apply {N : ℕ} (μ : Fin N → ℝ) :
    diagonalCLM N μ = Matrix.diagonal μ := rfl

/-- If $W \in C^2(\mathrm{Lin}_+, \mathbb{R})$, then its diagonal stretch representation
`stretchRep W` is $C^2$ on $\mathbb{R}_+^N$. -/
theorem contDiffOn_stretchRep {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) : ContDiffOn ℝ 2 (stretchRep W) (posOrthant N) := by
  have heq : stretchRep W = W ∘ diagonalCLM N := rfl
  rw [heq]
  exact (isStoredEnergy_iff.mp hW).comp (diagonalCLM N).contDiff.contDiffOn
    fun μ hμ ↦ diagonal_mem_linPos_of_mem_posOrthant hμ

private lemma hasFDerivAt_stretchRep {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) {μ : Fin N → ℝ} (hμ : μ ∈ posOrthant N) :
    HasFDerivAt (stretchRep W) ((fderiv ℝ W (Matrix.diagonal μ)).comp (diagonalCLM N)) μ :=
  (hasFDerivAt_of_isStoredEnergy hW (diagonal_mem_linPos_of_mem_posOrthant hμ)).comp μ
    (diagonalCLM N).hasFDerivAt

private lemma fderiv_stretchRep_apply {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) {μ : Fin N → ℝ} (hμ : μ ∈ posOrthant N) (v : Fin N → ℝ) :
    fderiv ℝ (stretchRep W) μ v = fderiv ℝ W (Matrix.diagonal μ) (Matrix.diagonal v) := by
  rw [(hasFDerivAt_stretchRep hW hμ).fderiv]
  rfl

private lemma signFlipConj_eq_orthPos {N : ℕ} (i : Fin N) (F : Matrix (Fin N) (Fin N) ℝ) :
    let U := Matrix.diagonal (Function.update (1 : Fin N → ℝ) i (-1))
    ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N, U * F * U = Q * F * R := by
  intro U
  have hm1 : (-1 : ℝ) ∈ unitary ℝ := by
    rw [Unitary.mem_iff]
    simp
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℝ :=
    (Matrix.mem_unitaryGroup_iff).mpr
      ((Unitary.mem_iff.mp ((Matrix.diagonal_update_one_mem_unitary_iff (i := i)).mpr hm1)).2)
  let UU : Matrix.unitaryGroup (Fin N) ℝ := ⟨U, hU_mem⟩
  rw [exists_orthPos_mul_mul_orthPos_iff]
  refine ⟨?_, ?_⟩
  · apply singularValues_toEuclideanLin_eq_iff_principalStretches_eq.mp
    exact ((Matrix.singularValues_toEuclideanLin_mul_unitary (U * F) UU).trans
      (Matrix.singularValues_toEuclideanLin_unitary_mul F UU)).symm
  · have hU_sq : U.det * U.det = 1 := by
      have hdet : U.det = -1 := by
        simp [U, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      rw [hdet]; ring
    calc F.det = (U.det * U.det) * F.det := by rw [hU_sq, one_mul]
      _ = (U * F * U).det := by rw [Matrix.det_mul, Matrix.det_mul]; ring

/-- For a $C^2$ isotropic stored-energy function $W$, the Piola stress at $\mathrm{diag}(\mu)$
($\mu \in \mathbb{R}_+^N$) is diagonal with entries $\partial_i \Phi(\mu)$, where
$\Phi = \text{`stretchRep W`}$. -/
theorem piolaStress_diagonal_of_isIsotropicEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) {μ : Fin N → ℝ}
    (hμ : μ ∈ posOrthant N) :
    piolaStress W (Matrix.diagonal μ) = Matrix.diagonal (stretchPartial (stretchRep W) μ) := by
  have hdiag_mem : Matrix.diagonal μ ∈ linPos N := diagonal_mem_linPos_of_mem_posOrthant hμ
  ext i j
  rw [piolaStress_apply]
  rcases eq_or_ne i j with rfl | hne
  · rw [Matrix.diagonal_apply_eq, stretchPartial_apply, fderiv_stretchRep_apply hW hμ]
    have hsingle : Matrix.diagonal (Pi.single i (1 : ℝ)) = Matrix.single i i 1 := by
      ext r s
      rcases eq_or_ne r s with rfl | hrs
      · rcases eq_or_ne r i with rfl | hri
        · simp
        · simp [Pi.single_eq_of_ne hri, Matrix.single_apply_of_row_ne hri.symm]
      · rw [Matrix.diagonal_apply_ne _ hrs]
        rcases eq_or_ne i r with rfl | hir
        · simp [hrs]
        · simp [hir]
    rw [hsingle]
  · rw [Matrix.diagonal_apply_ne _ hne]
    let d : Fin N → ℝ := Function.update (1 : Fin N → ℝ) i (-1)
    let U : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal d
    let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ U * M * U
          map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by simp }
    have hL_diag : L (Matrix.diagonal μ) = Matrix.diagonal μ := by
      change U * Matrix.diagonal μ * U = Matrix.diagonal μ
      simp only [U, Matrix.diagonal_mul_diagonal]
      congr 1; ext k
      rcases eq_or_ne k i with rfl | hki <;> simp [d, *]
    have hL_single : L (Matrix.single i j (1 : ℝ)) = -Matrix.single i j 1 := by
      change U * Matrix.single i j 1 * U = -Matrix.single i j 1
      ext r s
      simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.single_apply]
      rcases eq_or_ne i r with rfl | hir
      · rcases eq_or_ne j s with rfl | hjs
        · simp [d, Function.update_of_ne hne.symm]
        · simp [hjs]
      · simp [hir]
    have hW_eq : ∀ᶠ F in 𝓝 (Matrix.diagonal μ), W (L F) = W F := by
      filter_upwards [(isOpen_linPos N).mem_nhds hdiag_mem] with F hF
      obtain ⟨Q, hQ, R, hR, hconj⟩ := signFlipConj_eq_orthPos i F
      change W (U * F * U) = W F
      rw [hconj, hiso F hF Q hQ R hR]
    have hf1 : HasFDerivAt (W ∘ L)
        ((fderiv ℝ W (Matrix.diagonal μ)).comp L) (Matrix.diagonal μ) := by
      have hfd : HasFDerivAt W (fderiv ℝ W (L (Matrix.diagonal μ))) (L (Matrix.diagonal μ)) := by
        rw [hL_diag]
        exact hasFDerivAt_of_isStoredEnergy hW hdiag_mem
      have hcomp := hfd.comp (Matrix.diagonal μ) L.hasFDerivAt
      rwa [hL_diag] at hcomp
    have hf2 : HasFDerivAt (W ∘ L) (fderiv ℝ W (Matrix.diagonal μ)) (Matrix.diagonal μ) :=
      (hasFDerivAt_of_isStoredEnergy hW hdiag_mem).congr_of_eventuallyEq hW_eq
    have h_clm := ContinuousLinearMap.ext_iff.mp (hf1.unique hf2) (Matrix.single i j 1)
    simp only [ContinuousLinearMap.comp_apply, hL_single, map_neg] at h_clm
    linarith

private lemma ext_of_frobInner_eq_right {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (h : ∀ H, Matrix.frobInner A H = Matrix.frobInner B H) : A = B := by
  have h0 : Matrix.frobInner (A - B) (A - B) = 0 := by
    rw [Matrix.frobInner_sub_left, h (A - B), sub_self]
  exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp h0)

/-- Two-sided $\mathrm{Orth}_+$ equivariance of the Piola stress tensor for a $C^2$ isotropic
stored-energy function: $S(Q F R) = Q S(F) R$ for all $F \in \mathrm{Lin}_+$ and
$Q, R \in \mathrm{Orth}_+$. -/
theorem piolaStress_mul_orthPos_of_isIsotropicEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) {F Q R : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N) :
    piolaStress W (Q * F * R) = Q * piolaStress W F * R := by
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Q * M * R
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
  have hQFR : Q * F * R ∈ linPos N := mul_mem_linPos_of_orthPos hF hQ hR
  have hW_eq : ∀ᶠ M in 𝓝 F, W (L M) = W M := by
    filter_upwards [(isOpen_linPos N).mem_nhds hF] with M hM
    exact hiso M hM Q hQ R hR
  have hf1 : HasFDerivAt (W ∘ L) ((fderiv ℝ W (Q * F * R)).comp L) F :=
    (hasFDerivAt_of_isStoredEnergy hW hQFR).comp F L.hasFDerivAt
  have hf2 : HasFDerivAt (W ∘ L) (fderiv ℝ W F) F :=
    (hasFDerivAt_of_isStoredEnergy hW hF).congr_of_eventuallyEq hW_eq
  have h_eq : (fderiv ℝ W (Q * F * R)).comp L = fderiv ℝ W F := hf1.unique hf2
  apply ext_of_frobInner_eq_right
  intro H
  have hH : Q * (Qᵀ * H * Rᵀ) * R = H := by
    calc Q * (Qᵀ * H * Rᵀ) * R
        = (Q * Qᵀ) * H * (Rᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [mul_transpose_of_mem_orthPos hQ, (mem_orthPos_iff.mp hR).1,
          Matrix.one_mul, Matrix.mul_one]
  rw [frobInner_piolaStress_eq_fderiv]
  have h_app := ContinuousLinearMap.ext_iff.mp h_eq (Qᵀ * H * Rᵀ)
  have h_lhs : ((fderiv ℝ W (Q * F * R)).comp L) (Qᵀ * H * Rᵀ) =
      fderiv ℝ W (Q * F * R) H := by
    change fderiv ℝ W (Q * F * R) (Q * (Qᵀ * H * Rᵀ) * R) = _
    rw [hH]
  rw [h_lhs] at h_app
  rw [h_app, ← frobInner_piolaStress_eq_fderiv, Matrix.frobInner_def, Matrix.frobInner_def]
  calc (piolaStress W F * (Qᵀ * H * Rᵀ)ᵀ).trace
      = ((piolaStress W F * R * Hᵀ) * Q).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (Q * (piolaStress W F * R * Hᵀ)).trace := Matrix.trace_mul_comm _ _
    _ = ((Q * piolaStress W F * R) * Hᵀ).trace := by
          simp only [Matrix.mul_assoc]

/-- Simultaneous proper-orthogonal singular-value decomposition of $F \in \mathrm{Lin}_+$ and its
Piola stress $S(F)$ for a $C^2$ isotropic stored-energy function: there exist
$Q, R \in \mathrm{Orth}_+$ such that $F = Q \,\mathrm{diag}(\lambda(F))\, R$ and
$S(F) = Q \,\mathrm{diag}(\partial \Phi(\lambda(F)))\, R$. -/
theorem exists_orthPos_svd_and_piolaStress {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) :
    ∃ Q ∈ orthPos N, ∃ R ∈ orthPos N,
      F = Q * Matrix.diagonal (principalStretches F) * R ∧
      piolaStress W F =
        Q * Matrix.diagonal (stretchPartial (stretchRep W) (principalStretches F)) * R := by
  obtain ⟨Q, hQ, R, hR, hSVD⟩ := exists_orthPos_svd hF
  refine ⟨Q, hQ, R, hR, hSVD, ?_⟩
  have hdiag_mem : Matrix.diagonal (principalStretches F) ∈ linPos N :=
    diagonal_mem_linPos_of_mem_posOrthant (principalStretches_mem_posOrthant hF)
  conv_lhs => rw [hSVD]
  rw [piolaStress_mul_orthPos_of_isIsotropicEnergy hW hiso hdiag_mem hQ hR,
    piolaStress_diagonal_of_isIsotropicEnergy hW hiso (principalStretches_mem_posOrthant hF)]

/-! ### Convexity Points, Signed von Neumann Trace Inequality, and Isolated Convexity -/

/-- $\mu_0 \in \mathbb{R}_+^N$ is a point of convexity of $\Phi$ on $\mathbb{R}_+^N$ if
$\Phi(\mu) - \Phi(\mu_0) \ge D\Phi(\mu_0)[\mu - \mu_0]$ for all $\mu \in \mathbb{R}_+^N$. -/
def IsStretchConvexAt {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) : Prop :=
  μ₀ ∈ posOrthant N ∧ ∀ μ ∈ posOrthant N, Φ μ - Φ μ₀ ≥ fderiv ℝ Φ μ₀ (μ - μ₀)

theorem isStretchConvexAt_def {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) :
    IsStretchConvexAt Φ μ₀ =
      (μ₀ ∈ posOrthant N ∧ ∀ μ ∈ posOrthant N, Φ μ - Φ μ₀ ≥ fderiv ℝ Φ μ₀ (μ - μ₀)) := by rfl

@[simp, grind =]
theorem isStretchConvexAt_iff {N : ℕ} {Φ : (Fin N → ℝ) → ℝ} {μ₀ : Fin N → ℝ} :
    IsStretchConvexAt Φ μ₀ ↔
      μ₀ ∈ posOrthant N ∧ ∀ μ ∈ posOrthant N, Φ μ - Φ μ₀ ≥ fderiv ℝ Φ μ₀ (μ - μ₀) := by rfl

/-- Pairwise nondecreasing condition $\partial_i \Phi(\mu_0) + \partial_j \Phi(\mu_0) \ge 0$ for
all distinct indices $i \ne j$. -/
def IsPairwiseNondecreasingAt {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → stretchPartial Φ μ₀ i + stretchPartial Φ μ₀ j ≥ 0

theorem isPairwiseNondecreasingAt_def {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) :
    IsPairwiseNondecreasingAt Φ μ₀ =
      (∀ i j : Fin N, i ≠ j → stretchPartial Φ μ₀ i + stretchPartial Φ μ₀ j ≥ 0) := by rfl

@[simp, grind =]
theorem isPairwiseNondecreasingAt_iff {N : ℕ} {Φ : (Fin N → ℝ) → ℝ} {μ₀ : Fin N → ℝ} :
    IsPairwiseNondecreasingAt Φ μ₀ ↔
      ∀ i j : Fin N, i ≠ j → stretchPartial Φ μ₀ i + stretchPartial Φ μ₀ j ≥ 0 := by rfl

/-- $\mu_0 \in \mathbb{R}_+^N$ is an isolated point of convexity of $\Phi$ on $\mathbb{R}_+^N$ if
$\mu_0$ is a point of convexity of $\Phi$ on $\mathbb{R}_+^N$ and $\Phi$ is strictly convex on some
neighborhood of $\mu_0$ contained in $\mathbb{R}_+^N$. -/
def IsIsolatedConvexAt {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) : Prop :=
  IsStretchConvexAt Φ μ₀ ∧ ∃ U ∈ 𝓝 μ₀, U ⊆ posOrthant N ∧ StrictConvexOn ℝ U Φ

theorem isIsolatedConvexAt_def {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ₀ : Fin N → ℝ) :
    IsIsolatedConvexAt Φ μ₀ =
      (IsStretchConvexAt Φ μ₀ ∧ ∃ U ∈ 𝓝 μ₀, U ⊆ posOrthant N ∧ StrictConvexOn ℝ U Φ) := by rfl

@[simp, grind =]
theorem isIsolatedConvexAt_iff {N : ℕ} {Φ : (Fin N → ℝ) → ℝ} {μ₀ : Fin N → ℝ} :
    IsIsolatedConvexAt Φ μ₀ ↔
      IsStretchConvexAt Φ μ₀ ∧ ∃ U ∈ 𝓝 μ₀, U ⊆ posOrthant N ∧ StrictConvexOn ℝ U Φ := by rfl

/-- Directional Fréchet derivative of $\Phi$ expanded in coordinate stretch partials. -/
theorem fderiv_eq_sum_stretchPartial {N : ℕ} (Φ : (Fin N → ℝ) → ℝ) (μ v : Fin N → ℝ) :
    fderiv ℝ Φ μ v = ∑ i : Fin N, stretchPartial Φ μ i * v i := by
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, stretchPartial_apply, mul_comm]


end Papers.arxiv_2504_09600
