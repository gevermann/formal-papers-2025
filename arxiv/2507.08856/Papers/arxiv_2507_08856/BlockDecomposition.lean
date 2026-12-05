module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octave Mestoudjian, Pablo Arrighi, "A
   self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von
   Neumann algebras", arXiv:2507.08856, https://arxiv.org/abs/2507.08856. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08856.MaximalProjectors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Block Decomposition of Finite-Dimensional Von Neumann Algebras

Formalization (in Lean with standard axioms) of the equivalence relation on a maximal orthogonal
projector family `P` via cross-corners `P i * A * P j ≠ 0`, the resulting central block projections,
the Hilbert-space orthogonal direct-sum decomposition `H ≃ₗᵢ[ℂ] PiLp 2 blockSubspace`, the
`⋆`-algebra isomorphism `A ≃⋆ₐ[ℂ] ∀ k, blockAlgebra hP k`, and maximality and cross-corner
nonvanishing of the compressed projector family inside each block.

## Main declarations

* `Papers.arxiv_2507_08856.blockDiagOp`,
  `Papers.arxiv_2507_08856.blockDiagStarAlgHom`: block-diagonal operators on `PiLp 2` and the
  associated injective `⋆`-algebra homomorphism.
* `Papers.arxiv_2507_08856.projRel`, `Papers.arxiv_2507_08856.projSetoid`: equivalence relation
  `∃ M ∈ A, P i * M * P j ≠ 0` on projector indices.
* `Papers.arxiv_2507_08856.blockCount`, `Papers.arxiv_2507_08856.blockEquiv`,
  `Papers.arxiv_2507_08856.blockIndices`, `Papers.arxiv_2507_08856.blockProj`: equivalence
  classes and central block projections summing to `1`.
* `Papers.arxiv_2507_08856.blockSubspace`, `Papers.arxiv_2507_08856.blockAlgebra`,
  `Papers.arxiv_2507_08856.hilbertBlockEquiv`,
  `Papers.arxiv_2507_08856.blockAlgebraStarAlgEquiv`: direct-sum decomposition of `H` and
  `⋆`-algebra decomposition of `A` into its corner block algebras.
* `Papers.arxiv_2507_08856.blockSubProj`,
  `Papers.arxiv_2507_08856.blockSubProj_isMaximalOrthogonalProjFamily`,
  `Papers.arxiv_2507_08856.blockSubProj_cross_corner_ne_zero`: compressed maximal orthogonal
  projector family inside each block satisfying nonvanishing cross-corners.

## Source correspondence

* Source file: `AW.tex` (`arXiv:2507.08856`, lines 172–202).
* Equivalence relation `\sim` (`lines 172–186`): `projRel`, `projRel_refl`, `projRel_symm`,
  `projRel_trans`, `projSetoid`.
* Equivalence classes and direct-sum decomposition (`lines 187–202`, Eq. (4)):
  `blockCount`, `blockEquiv`, `blockIndices`, `blockProj`, `sum_blockProj_eq_one`,
  `sum_blockProj_mul_eq`, `blockProj_direct_sum_unique`, `hilbertBlockEquiv`,
  `image_conjStarAlgEquiv_eq`, `blockAlgebraStarAlgEquiv`, `blockSubProj`,
  `blockSubProj_isMaximalOrthogonalProjFamily`, `blockSubProj_cross_corner_ne_zero`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_08856

section BlockDiagOp

variable {ι : Type*} {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- Block-diagonal continuous linear operator on the `L²` direct sum `PiLp 2 E` induced by a
family of bounded operators `T : ∀ i, E i →L[ℂ] E i`. -/
noncomputable def blockDiagOp (T : ∀ i, E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.piMap T ∘L
    (PiLp.continuousLinearEquiv 2 ℂ E).toContinuousLinearMap

/-- Definitional unfolding of `blockDiagOp`. -/
theorem blockDiagOp_def (T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp T =
      (PiLp.continuousLinearEquiv 2 ℂ E).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.piMap T ∘L
        (PiLp.continuousLinearEquiv 2 ℂ E).toContinuousLinearMap :=
  rfl

/-- Coordinatewise action of a block-diagonal operator on `PiLp 2 E`. -/
@[simp, grind =]
theorem blockDiagOp_apply (T : ∀ i, E i →L[ℂ] E i) (x : PiLp 2 E) (i : ι) :
    blockDiagOp T x i = T i (x i) :=
  rfl

/-- The block-diagonal operator of the zero family is `0`. -/
theorem blockDiagOp_zero : blockDiagOp (0 : ∀ i, E i →L[ℂ] E i) = 0 := by
  ext x i
  simp

/-- The block-diagonal operator of the identity family is `1`. -/
theorem blockDiagOp_one : blockDiagOp (1 : ∀ i, E i →L[ℂ] E i) = 1 := by
  ext x i
  simp

/-- `blockDiagOp` preserves addition. -/
theorem blockDiagOp_add [ContinuousAdd (PiLp 2 E)] (S T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (S + T) = blockDiagOp S + blockDiagOp T := by
  ext x i
  simp

/-- `blockDiagOp` preserves scalar multiplication. -/
theorem blockDiagOp_smul [ContinuousConstSMul ℂ (PiLp 2 E)] (c : ℂ) (T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (c • T) = c • blockDiagOp T := by
  ext x i
  simp

/-- `blockDiagOp` preserves multiplication (composition). -/
theorem blockDiagOp_mul (S T : ∀ i, E i →L[ℂ] E i) :
    blockDiagOp (S * T) = blockDiagOp S * blockDiagOp T := by
  ext x i
  simp

/-- `blockDiagOp` is injective on operator families. -/
theorem blockDiagOp_injective : Function.Injective (blockDiagOp (ι := ι) (E := E)) := by
  classical
  intro S T hST
  ext i v
  have hx := congrArg (fun f : PiLp 2 E →L[ℂ] PiLp 2 E ↦ f (PiLp.single 2 i v) i) hST
  simpa [blockDiagOp_apply] using hx

variable [Fintype ι] [∀ i, CompleteSpace (E i)]

/-- The adjoint of a block-diagonal operator is the block-diagonal operator of the component
adjoints. -/
theorem blockDiagOp_adjoint (T : ∀ i, E i →L[ℂ] E i) :
    ContinuousLinearMap.adjoint (blockDiagOp T) =
      blockDiagOp (fun i ↦ ContinuousLinearMap.adjoint (T i)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, blockDiagOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- `blockDiagOp` commutes with the star (adjoint) operation. -/
theorem blockDiagOp_star (T : ∀ i, E i →L[ℂ] E i) :
    star (blockDiagOp T) = blockDiagOp (star T) :=
  blockDiagOp_adjoint T

/-- The unital `⋆`-algebra homomorphism embedding `∀ i, E i →L[ℂ] E i` into `PiLp 2 E →L[ℂ]
PiLp 2 E` as block-diagonal operators. -/
noncomputable def blockDiagStarAlgHom :
    (∀ i, E i →L[ℂ] E i) →⋆ₐ[ℂ] (PiLp 2 E →L[ℂ] PiLp 2 E) where
  toFun := blockDiagOp
  map_one' := blockDiagOp_one
  map_mul' S T := blockDiagOp_mul S T
  map_zero' := blockDiagOp_zero
  map_add' S T := blockDiagOp_add S T
  commutes' c := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := (blockDiagOp_star T).symm

/-- Evaluating `blockDiagStarAlgHom` yields `blockDiagOp`. -/
@[simp, grind =]
theorem blockDiagStarAlgHom_apply (T : ∀ i, E i →L[ℂ] E i) :
    blockDiagStarAlgHom T = blockDiagOp T :=
  rfl

/-- `blockDiagStarAlgHom` is injective. -/
theorem blockDiagStarAlgHom_injective :
    Function.Injective (blockDiagStarAlgHom (ι := ι) (E := E)) :=
  blockDiagOp_injective

end BlockDiagOp

section ProjEquivRel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two projector indices `i` and `j` are related under `A` and `P` if the cross-corner
`P i * A * P j` is nonzero. -/
def projRel (A : VonNeumannAlgebra H) {p : ℕ} (P : Fin p → (H →L[ℂ] H)) (i j : Fin p) : Prop :=
  ∃ M ∈ A, P i * M * P j ≠ 0

/-- Definitional unfolding of `projRel`. -/
theorem projRel_def (A : VonNeumannAlgebra H) {p : ℕ} (P : Fin p → (H →L[ℂ] H))
    (i j : Fin p) :
    projRel A P i j = (∃ M ∈ A, P i * M * P j ≠ 0) :=
  rfl

/-- Equivalence characterization for `projRel`. -/
@[simp, grind =]
theorem projRel_iff {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    {i j : Fin p} :
    projRel A P i j ↔ ∃ M ∈ A, P i * M * P j ≠ 0 :=
  Iff.rfl

/-- `projRel` is reflexive for any orthogonal projector family in `A`. -/
theorem projRel_refl {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    (hP : IsOrthogonalProjFamily A P) (i : Fin p) : projRel A P i i := by
  refine ⟨P i, hP.mem i, ?_⟩
  rw [(hP.isStarProjection i).isIdempotentElem.eq, (hP.isStarProjection i).isIdempotentElem.eq]
  exact hP.ne_zero i

/-- `projRel` is symmetric for any orthogonal projector family in `A`. -/
theorem projRel_symm {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    (hP : IsOrthogonalProjFamily A P) {i j : Fin p} (hij : projRel A P i j) :
    projRel A P j i := by
  obtain ⟨M, hM, hne⟩ := hij
  refine ⟨star M, star_mem hM, fun h0 ↦ hne ?_⟩
  have hstar : star (P i * M * P j) = 0 := by
    simpa [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq,
      (hP.isStarProjection j).isSelfAdjoint.star_eq, mul_assoc] using h0
  simpa using congrArg star hstar

/-- `projRel` is transitive for a maximal orthogonal projector family in a finite-dimensional
Hilbert space. -/
theorem projRel_trans [FiniteDimensional ℂ H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsMaximalOrthogonalProjFamily A P) {i j k : Fin p}
    (hij : projRel A P i j) (hjk : projRel A P j k) : projRel A P i k := by
  obtain ⟨X, hX, hXi⟩ := hij
  obtain ⟨Y, hY, hYk⟩ := hjk
  let M : H →L[ℂ] H := P i * X * P j
  let N : H →L[ℂ] H := P j * Y * P k
  have hPi_star : star (P i) = P i :=
    (hP.isOrthogonalProjFamily.isStarProjection i).isSelfAdjoint.star_eq
  have hPj_star : star (P j) = P j :=
    (hP.isOrthogonalProjFamily.isStarProjection j).isSelfAdjoint.star_eq
  have hPk_star : star (P k) = P k :=
    (hP.isOrthogonalProjFamily.isStarProjection k).isSelfAdjoint.star_eq
  have hPi_idem : P i * P i = P i :=
    (hP.isOrthogonalProjFamily.isStarProjection i).isIdempotentElem.eq
  have hPj_idem : P j * P j = P j :=
    (hP.isOrthogonalProjFamily.isStarProjection j).isIdempotentElem.eq
  have hPk_idem : P k * P k = P k :=
    (hP.isOrthogonalProjFamily.isStarProjection k).isIdempotentElem.eq
  have hMM : star M * M = P j * (star X * P i * X) * P j := by
    simp only [M, star_mul, hPi_star, hPj_star, mul_assoc]
    rw [← mul_assoc (P i) (P i), hPi_idem]
  have hNN : N * star N = P j * (Y * P k * star Y) * P j := by
    simp only [N, star_mul, hPk_star, hPj_star, mul_assoc]
    rw [← mul_assoc (P k) (P k), hPk_idem]
  have hX_mem : star X * P i * X ∈ A :=
    mul_mem (mul_mem (star_mem hX) (hP.isOrthogonalProjFamily.mem i)) hX
  have hY_mem : Y * P k * star Y ∈ A :=
    mul_mem (mul_mem hY (hP.isOrthogonalProjFamily.mem k)) (star_mem hY)
  obtain ⟨c₁, hc₁⟩ := hP.corner_eq_scalars j hX_mem
  obtain ⟨c₂, hc₂⟩ := hP.corner_eq_scalars j hY_mem
  rw [← hMM] at hc₁
  rw [← hNN] at hc₂
  have hc₁_ne : c₁ ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc₁
    exact hXi (star_mul_self_eq_zero.mp hc₁)
  have hc₂_ne : c₂ ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc₂
    exact hYk (mul_star_self_eq_zero.mp hc₂)
  refine ⟨X * P j * Y, mul_mem (mul_mem hX (hP.isOrthogonalProjFamily.mem j)) hY, fun h0 ↦ ?_⟩
  have hMN : M * N = P i * (X * P j * Y) * P k := by
    simp only [M, N, mul_assoc]
    rw [← mul_assoc (P j) (P j), hPj_idem]
  have hprod0 : (star M * M) * (N * star N) = 0 := by
    calc (star M * M) * (N * star N)
        = star M * ((M * N) * star N) := by simp only [mul_assoc]
      _ = 0 := by rw [hMN, h0, zero_mul, mul_zero]
  have hprod_ne : (star M * M) * (N * star N) ≠ 0 := by
    rw [hc₁, hc₂, smul_mul_smul_comm, hPj_idem, smul_ne_zero_iff]
    exact ⟨mul_ne_zero hc₁_ne hc₂_ne, hP.isOrthogonalProjFamily.ne_zero j⟩
  exact hprod_ne hprod0

/-- The equivalence relation `projRel A P` packaged as a `Setoid` on `Fin p`. -/
def projSetoid [FiniteDimensional ℂ H] (A : VonNeumannAlgebra H) {p : ℕ}
    (P : Fin p → (H →L[ℂ] H)) (hP : IsMaximalOrthogonalProjFamily A P) : Setoid (Fin p) where
  r := projRel A P
  iseqv :=
    { refl := fun i ↦ projRel_refl hP.isOrthogonalProjFamily i
      symm := fun h ↦ projRel_symm hP.isOrthogonalProjFamily h
      trans := fun h₁ h₂ ↦ projRel_trans hP h₁ h₂ }

/-- Equivalence characterization for `projSetoid`. -/
@[simp]
theorem projSetoid_iff [FiniteDimensional ℂ H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsMaximalOrthogonalProjFamily A P) {i j : Fin p} :
    (projSetoid A P hP).r i j ↔ projRel A P i j :=
  Iff.rfl

end ProjEquivRel

section BlockIndicesAndProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H] {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}

/-- Number of equivalence classes (blocks) of the maximal orthogonal projector family `P`. -/
noncomputable def blockCount (hP : IsMaximalOrthogonalProjFamily A P) : ℕ :=
  Nat.card (Quotient (projSetoid A P hP))

/-- Enumeration of the equivalence classes of `projSetoid A P hP` by `Fin (blockCount hP)`. -/
noncomputable def blockEquiv (hP : IsMaximalOrthogonalProjFamily A P) :
    Quotient (projSetoid A P hP) ≃ Fin (blockCount hP) :=
  Finite.equivFin (Quotient (projSetoid A P hP))

/-- The finite set of projector indices belonging to equivalence class `k`. -/
noncomputable def blockIndices (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ blockEquiv hP (Quotient.mk (projSetoid A P hP) i) = k

/-- Membership characterization for `blockIndices`. -/
@[simp, grind =]
theorem mem_blockIndices_iff (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i : Fin p} :
    i ∈ blockIndices hP k ↔ blockEquiv hP (Quotient.mk (projSetoid A P hP) i) = k := by
  simp [blockIndices]

/-- Every index `i` belongs to the block indexed by its own equivalence class. -/
theorem mem_blockIndices_self (hP : IsMaximalOrthogonalProjFamily A P) (i : Fin p) :
    i ∈ blockIndices hP (blockEquiv hP (Quotient.mk (projSetoid A P hP) i)) := by
  simp

/-- Distinct blocks have disjoint index sets. -/
theorem blockIndices_disjoint (hP : IsMaximalOrthogonalProjFamily A P)
    {k l : Fin (blockCount hP)} (hkl : k ≠ l) :
    Disjoint (blockIndices hP k) (blockIndices hP l) := by
  rw [Finset.disjoint_left]
  intro i hik hil
  rw [mem_blockIndices_iff] at hik hil
  exact hkl (hik.symm.trans hil)

/-- The block index sets partition `Fin p`. -/
theorem biUnion_blockIndices (hP : IsMaximalOrthogonalProjFamily A P) :
    (Finset.univ : Finset (Fin (blockCount hP))).biUnion (blockIndices hP) = Finset.univ := by
  ext i
  simp

/-- Every equivalence class `blockIndices hP k` is nonempty. -/
theorem blockIndices_nonempty (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : (blockIndices hP k).Nonempty := by
  obtain ⟨i, hi⟩ := Quotient.exists_rep ((blockEquiv hP).symm k)
  refine ⟨i, (mem_blockIndices_iff hP).mpr ?_⟩
  rw [hi, Equiv.apply_symm_apply]

/-- Every equivalence class `blockIndices hP k` has strictly positive cardinality. -/
theorem blockIndices_card_pos (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : 0 < (blockIndices hP k).card :=
  (blockIndices_nonempty hP k).card_pos

/-- Any two indices in the same block are related under `projRel`. -/
theorem projRel_of_mem_blockIndices (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i j : Fin p}
    (hi : i ∈ blockIndices hP k) (hj : j ∈ blockIndices hP k) : projRel A P i j := by
  rw [mem_blockIndices_iff] at hi hj
  exact Quotient.exact ((blockEquiv hP).injective (hi.trans hj.symm))

/-- Indices in distinct blocks are not related under `projRel`. -/
theorem not_projRel_of_mem_blockIndices_ne (hP : IsMaximalOrthogonalProjFamily A P)
    {k l : Fin (blockCount hP)} (hkl : k ≠ l) {i j : Fin p}
    (hi : i ∈ blockIndices hP k) (hj : j ∈ blockIndices hP l) : ¬ projRel A P i j := by
  intro hij
  rw [mem_blockIndices_iff] at hi hj
  have hmk : Quotient.mk (projSetoid A P hP) i = Quotient.mk (projSetoid A P hP) j :=
    Quotient.sound hij
  exact hkl (hi.symm.trans (congrArg (blockEquiv hP) hmk |>.trans hj))

/-- The block projection `P_{I_k} = ∑_{i ∈ I_k} P_i` associated to equivalence class `k`. -/
noncomputable def blockProj (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : H →L[ℂ] H :=
  ∑ i ∈ blockIndices hP k, P i

/-- Definitional unfolding of `blockProj`. -/
theorem blockProj_def (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP)) :
    blockProj hP k = ∑ i ∈ blockIndices hP k, P i :=
  rfl

/-- Every block projection lies in `A`. -/
theorem blockProj_mem (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP)) :
    blockProj hP k ∈ A :=
  sum_mem fun i _ ↦ hP.isOrthogonalProjFamily.mem i

/-- Every block projection is a star projection. -/
theorem blockProj_isStarProjection (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : IsStarProjection (blockProj hP k) :=
  hP.isOrthogonalProjFamily.isStarProjection_sum_finset (blockIndices hP k)

/-- Left multiplication of `P i` by `blockProj hP k` when `i ∈ blockIndices hP k`. -/
theorem blockProj_mul_proj_of_mem (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i : Fin p} (hi : i ∈ blockIndices hP k) :
    blockProj hP k * P i = P i := by
  rw [blockProj_def, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · exact (hP.isOrthogonalProjFamily.isStarProjection i).isIdempotentElem.eq
  · intro j _ hji
    exact hP.isOrthogonalProjFamily.mul_eq_zero hji
  · intro h
    exact absurd hi h

/-- Right multiplication of `P i` by `blockProj hP k` when `i ∈ blockIndices hP k`. -/
theorem proj_mul_blockProj_of_mem (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i : Fin p} (hi : i ∈ blockIndices hP k) :
    P i * blockProj hP k = P i := by
  rw [blockProj_def, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · exact (hP.isOrthogonalProjFamily.isStarProjection i).isIdempotentElem.eq
  · intro j _ hji
    exact hP.isOrthogonalProjFamily.mul_eq_zero hji.symm
  · intro h
    exact absurd hi h

/-- Left multiplication of `P i` by `blockProj hP k` vanishes when `i ∉ blockIndices hP k`. -/
theorem blockProj_mul_proj_of_notMem (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i : Fin p} (hi : i ∉ blockIndices hP k) :
    blockProj hP k * P i = 0 := by
  rw [blockProj_def, Finset.sum_mul]
  exact Finset.sum_eq_zero fun j hj ↦
    hP.isOrthogonalProjFamily.mul_eq_zero (fun h ↦ hi (h ▸ hj))

/-- Right multiplication of `P i` by `blockProj hP k` vanishes when `i ∉ blockIndices hP k`. -/
theorem proj_mul_blockProj_of_notMem (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {i : Fin p} (hi : i ∉ blockIndices hP k) :
    P i * blockProj hP k = 0 := by
  rw [blockProj_def, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j hj ↦
    hP.isOrthogonalProjFamily.mul_eq_zero (fun h ↦ hi (h.symm ▸ hj))

/-- Every block projection is nonzero. -/
theorem blockProj_ne_zero (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP)) :
    blockProj hP k ≠ 0 := by
  obtain ⟨i, hi⟩ := blockIndices_nonempty hP k
  intro h0
  have hpi := proj_mul_blockProj_of_mem hP hi
  rw [h0, mul_zero] at hpi
  exact hP.isOrthogonalProjFamily.ne_zero i hpi.symm

/-- Distinct block projections are mutually orthogonal. -/
theorem blockProj_mul_eq_zero (hP : IsMaximalOrthogonalProjFamily A P)
    {k l : Fin (blockCount hP)} (hkl : k ≠ l) : blockProj hP k * blockProj hP l = 0 := by
  rw [blockProj_def, blockProj_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ hP.isOrthogonalProjFamily.mul_eq_zero fun h ↦ ?_
  exact Finset.disjoint_left.mp (blockIndices_disjoint hP hkl) hi (h ▸ hj)

/-- The block projections sum to the identity operator. -/
theorem sum_blockProj_eq_one (hP : IsMaximalOrthogonalProjFamily A P) :
    ∑ k : Fin (blockCount hP), blockProj hP k = 1 := by
  simp_rw [blockProj_def]
  rw [← Finset.sum_biUnion (fun k _ l _ hkl ↦ blockIndices_disjoint hP hkl),
    biUnion_blockIndices hP, hP.sum_eq_one]

/-- Off-diagonal block corners `blockProj hP k * M * blockProj hP l` vanish for `M ∈ A` and
`k ≠ l`. -/
theorem blockProj_mul_mem_mul_eq_zero (hP : IsMaximalOrthogonalProjFamily A P)
    {k l : Fin (blockCount hP)} (hkl : k ≠ l) {M : H →L[ℂ] H} (hM : M ∈ A) :
    blockProj hP k * M * blockProj hP l = 0 := by
  rw [blockProj_def, blockProj_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  by_contra hne
  exact not_projRel_of_mem_blockIndices_ne hP hkl hi hj ⟨M, hM, hne⟩

/-- Block-diagonal decomposition of any element `M ∈ A`. -/
theorem sum_blockProj_mul_eq (hP : IsMaximalOrthogonalProjFamily A P) {M : H →L[ℂ] H}
    (hM : M ∈ A) : M = ∑ k, blockProj hP k * M * blockProj hP k := by
  calc M = (∑ k, blockProj hP k) * M * (∑ l, blockProj hP l) := by
          rw [sum_blockProj_eq_one hP, one_mul, mul_one]
    _ = (∑ k, blockProj hP k * M) * ∑ l, blockProj hP l := by
          rw [Finset.sum_mul]
    _ = ∑ k, (blockProj hP k * M) * ∑ l, blockProj hP l := by
          rw [Finset.sum_mul]
    _ = ∑ k, ∑ l, blockProj hP k * M * blockProj hP l := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ k, blockProj hP k * M * blockProj hP k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.sum_eq_single k
            (fun l _ hlk ↦ blockProj_mul_mem_mul_eq_zero hP hlk.symm hM)
            (fun h ↦ absurd (Finset.mem_univ k) h)

/-- Every block projection commutes with every element of `A` and absorbs on the right. -/
theorem blockProj_mul_mem_eq (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP))
    {M : H →L[ℂ] H} (hM : M ∈ A) :
    blockProj hP k * M = blockProj hP k * M * blockProj hP k := by
  have hsum : M = ∑ l, blockProj hP l * M * blockProj hP l := sum_blockProj_mul_eq hP hM
  calc blockProj hP k * M
      = blockProj hP k * ∑ l, blockProj hP l * M * blockProj hP l := by rw [← hsum]
    _ = ∑ l, blockProj hP k * (blockProj hP l * M * blockProj hP l) := Finset.mul_sum ..
    _ = blockProj hP k * (blockProj hP k * M * blockProj hP k) := by
          refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ k) h)
          rw [← mul_assoc, ← mul_assoc, blockProj_mul_eq_zero hP hlk.symm, zero_mul, zero_mul]
    _ = blockProj hP k * M * blockProj hP k := by
          rw [← mul_assoc, ← mul_assoc, (blockProj_isStarProjection hP k).isIdempotentElem.eq]

/-- Every block projection commutes with every element of `A` and absorbs on the left. -/
theorem mem_mul_blockProj_eq (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP))
    {M : H →L[ℂ] H} (hM : M ∈ A) :
    M * blockProj hP k = blockProj hP k * M * blockProj hP k := by
  have hsum : M = ∑ l, blockProj hP l * M * blockProj hP l := sum_blockProj_mul_eq hP hM
  calc M * blockProj hP k
      = (∑ l, blockProj hP l * M * blockProj hP l) * blockProj hP k := by rw [← hsum]
    _ = ∑ l, (blockProj hP l * M * blockProj hP l) * blockProj hP k := Finset.sum_mul ..
    _ = (blockProj hP k * M * blockProj hP k) * blockProj hP k := by
          refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ k) h)
          rw [mul_assoc, blockProj_mul_eq_zero hP hlk, mul_zero]
    _ = blockProj hP k * M * blockProj hP k := by
          rw [mul_assoc, (blockProj_isStarProjection hP k).isIdempotentElem.eq]

/-- Directness of the sum `∑ k, blockProj hP k * M k * blockProj hP k` (in particular, the block
decomposition `A = ∑ k, blockProj hP k * A * blockProj hP k` is direct). -/
theorem blockProj_direct_sum_unique (hP : IsMaximalOrthogonalProjFamily A P)
    {M : Fin (blockCount hP) → (H →L[ℂ] H)}
    (hsum : ∑ k, blockProj hP k * M k * blockProj hP k = 0) :
    ∀ k, blockProj hP k * M k * blockProj hP k = 0 := by
  intro k
  have hk := congrArg (fun T ↦ blockProj hP k * T) hsum
  rw [Finset.mul_sum, mul_zero] at hk
  have hsingle : (∑ l, blockProj hP k * (blockProj hP l * M l * blockProj hP l)) =
      blockProj hP k * (blockProj hP k * M k * blockProj hP k) :=
    Finset.sum_eq_single k
      (fun l _ hlk ↦ by
        rw [← mul_assoc, ← mul_assoc, blockProj_mul_eq_zero hP hlk.symm, zero_mul, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ k) h)
  rw [hsingle, ← mul_assoc, ← mul_assoc,
    (blockProj_isStarProjection hP k).isIdempotentElem.eq] at hk
  exact hk

end BlockIndicesAndProjections

section DirectSumDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H] {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}

/-- The range subspace `Im(P_{I_k})` of the `k`-th block projection. -/
noncomputable abbrev blockSubspace (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : Submodule ℂ H :=
  VonNeumannAlgebra.cornerSubspace (blockProj hP k)

/-- The compressed corner von Neumann algebra `P_{I_k} A P_{I_k}` acting on `blockSubspace hP k`. -/
noncomputable def blockAlgebra (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : VonNeumannAlgebra (blockSubspace hP k) :=
  VonNeumannAlgebra.cornerVonNeumannAlgebra A (blockProj_mem hP k)
    (blockProj_isStarProjection hP k)

/-- Definitional unfolding of `blockAlgebra`. -/
theorem blockAlgebra_def (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP)) :
    blockAlgebra hP k =
      VonNeumannAlgebra.cornerVonNeumannAlgebra A (blockProj_mem hP k)
        (blockProj_isStarProjection hP k) :=
  rfl

/-- Membership characterization for `blockAlgebra`. -/
@[simp, grind =]
theorem mem_blockAlgebra_iff (hP : IsMaximalOrthogonalProjFamily A P)
    {k : Fin (blockCount hP)} {S : blockSubspace hP k →L[ℂ] blockSubspace hP k} :
    S ∈ blockAlgebra hP k ↔ VonNeumannAlgebra.liftCornerOp (blockProj hP k) S ∈ A :=
  Iff.rfl

/-- The block subspaces form a pairwise orthogonal family in `H`. -/
theorem orthogonalFamily_blockSubspace (hP : IsMaximalOrthogonalProjFamily A P) :
    OrthogonalFamily ℂ (fun k ↦ blockSubspace hP k)
      (fun k ↦ (blockSubspace hP k).subtypeₗᵢ) := by
  intro k l hkl v w
  change ⟪(v : H), (w : H)⟫_ℂ = 0
  have hv : blockProj hP k (v : H) = v := VonNeumannAlgebra.mem_cornerSubspace_iff.mp v.2
  have hw : blockProj hP l (w : H) = w := VonNeumannAlgebra.mem_cornerSubspace_iff.mp w.2
  rw [← hv, ← hw, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,
    (blockProj_isStarProjection hP k).isSelfAdjoint.star_eq,
    ← mul_apply_eq_comp, blockProj_mul_eq_zero hP hkl,
    zero_apply, inner_zero_right]

/-- The block subspaces give an internal direct sum decomposition of `H`. -/
theorem isInternal_blockSubspace (hP : IsMaximalOrthogonalProjFamily A P) :
    DirectSum.IsInternal (fun k ↦ blockSubspace hP k) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (orthogonalFamily_blockSubspace hP).independent ?_
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ k : Fin (blockCount hP), blockProj hP k x := by
    have h1 := DFunLike.congr_fun (sum_blockProj_eq_one hP) x
    simpa [one_apply_eq_self] using h1.symm
  rw [hx]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k ?_
  rw [VonNeumannAlgebra.mem_cornerSubspace_iff, ← mul_apply_eq_comp,
    (blockProj_isStarProjection hP k).isIdempotentElem.eq]

/-- Linear isometry equivalence `H ≃ₗᵢ[ℂ] PiLp 2 blockSubspace` decomposing `H` into the
orthogonal direct sum of the block subspaces. -/
noncomputable def hilbertBlockEquiv (hP : IsMaximalOrthogonalProjFamily A P) :
    H ≃ₗᵢ[ℂ] PiLp 2 (fun k ↦ blockSubspace hP k) :=
  (isInternal_blockSubspace hP).isometryL2OfOrthogonalFamily (orthogonalFamily_blockSubspace hP)

/-- Explicit formula for the inverse of `hilbertBlockEquiv`. -/
@[simp]
theorem hilbertBlockEquiv_symm_apply (hP : IsMaximalOrthogonalProjFamily A P)
    (w : PiLp 2 (fun k ↦ blockSubspace hP k)) :
    (hilbertBlockEquiv hP).symm w = ∑ k, (w k : H) :=
  DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply _ _ w

/-- Coordinate coercion of `hilbertBlockEquiv hP x` equals `blockProj hP k x`. -/
theorem hilbertBlockEquiv_apply_coe (hP : IsMaximalOrthogonalProjFamily A P) (x : H)
    (k : Fin (blockCount hP)) :
    ((hilbertBlockEquiv hP x k : blockSubspace hP k) : H) = blockProj hP k x := by
  have hx : x = ∑ l, ((hilbertBlockEquiv hP x l : blockSubspace hP l) : H) := by
    calc x = (hilbertBlockEquiv hP).symm (hilbertBlockEquiv hP x) :=
            ((hilbertBlockEquiv hP).symm_apply_apply x).symm
      _ = ∑ l, ((hilbertBlockEquiv hP x l : blockSubspace hP l) : H) :=
            hilbertBlockEquiv_symm_apply hP _
  have hmul := congrArg (blockProj hP k) hx
  rw [map_sum] at hmul
  have hsingle : (∑ l, blockProj hP k ((hilbertBlockEquiv hP x l : blockSubspace hP l) : H)) =
      blockProj hP k ((hilbertBlockEquiv hP x k : blockSubspace hP k) : H) := by
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
    have hl : blockProj hP l ((hilbertBlockEquiv hP x l : blockSubspace hP l) : H) =
        ((hilbertBlockEquiv hP x l : blockSubspace hP l) : H) :=
      VonNeumannAlgebra.mem_cornerSubspace_iff.mp (hilbertBlockEquiv hP x l).2
    rw [← hl, ← mul_apply_eq_comp, blockProj_mul_eq_zero hP hlk.symm, zero_apply]
  have hk : blockProj hP k ((hilbertBlockEquiv hP x k : blockSubspace hP k) : H) =
      ((hilbertBlockEquiv hP x k : blockSubspace hP k) : H) :=
    VonNeumannAlgebra.mem_cornerSubspace_iff.mp (hilbertBlockEquiv hP x k).2
  rw [hmul, hsingle, hk]

/-- Each coordinate of `hilbertBlockEquiv hP x` is the orthogonal projection of `x` onto
`blockSubspace hP k`. -/
theorem hilbertBlockEquiv_apply_eq (hP : IsMaximalOrthogonalProjFamily A P) (x : H)
    (k : Fin (blockCount hP)) :
    hilbertBlockEquiv hP x k = (blockSubspace hP k).orthogonalProjectionOnto x := by
  apply Subtype.ext
  rw [hilbertBlockEquiv_apply_coe]
  change blockProj hP k x = (blockSubspace hP k).starProjection x
  rw [VonNeumannAlgebra.starProjection_cornerSubspace_eq (blockProj_isStarProjection hP k)]

/-- Conjugating any `M ∈ A` by `hilbertBlockEquiv hP` yields the block-diagonal operator of its
block compressions. -/
theorem hilbertBlockEquiv_conjStarAlgEquiv_mem (hP : IsMaximalOrthogonalProjFamily A P)
    {M : H →L[ℂ] H} (hM : M ∈ A) :
    (hilbertBlockEquiv hP).conjStarAlgEquiv M =
      blockDiagOp (fun k ↦ VonNeumannAlgebra.compressOp (blockProj hP k) M) := by
  ext w k
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hilbertBlockEquiv_apply_coe,
    hilbertBlockEquiv_symm_apply, map_sum, map_sum, blockDiagOp_apply,
    VonNeumannAlgebra.compressOp_apply]
  have hsingle : (∑ l, blockProj hP k (M (w l : H))) = blockProj hP k (M (w k : H)) := by
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
    have hwl : blockProj hP l (w l : H) = (w l : H) :=
      VonNeumannAlgebra.mem_cornerSubspace_iff.mp (w l).2
    rw [← hwl, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      blockProj_mul_mem_mul_eq_zero hP hlk.symm hM, zero_apply]
  rw [hsingle]
  change blockProj hP k (M (w k : H)) = (blockSubspace hP k).starProjection (M (w k : H))
  rw [VonNeumannAlgebra.starProjection_cornerSubspace_eq (blockProj_isStarProjection hP k)]

/-- Compressing a sum of lifted corner operators across blocks recovers the `k`-th summand. -/
theorem compressOp_sum_liftCornerOp_eq (hP : IsMaximalOrthogonalProjFamily A P)
    (S : ∀ l, blockSubspace hP l →L[ℂ] blockSubspace hP l) (k : Fin (blockCount hP)) :
    VonNeumannAlgebra.compressOp (blockProj hP k)
      (∑ l, VonNeumannAlgebra.liftCornerOp (blockProj hP l) (S l)) = S k := by
  ext x
  rw [VonNeumannAlgebra.compressOp_apply]
  change ((blockSubspace hP k).starProjection
    ((∑ l, VonNeumannAlgebra.liftCornerOp (blockProj hP l) (S l)) x.1) : H) = (S k x : H)
  rw [VonNeumannAlgebra.starProjection_cornerSubspace_eq (blockProj_isStarProjection hP k)]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hsingle : (∑ l, blockProj hP k (VonNeumannAlgebra.liftCornerOp (blockProj hP l) (S l) x.1)) =
      blockProj hP k (VonNeumannAlgebra.liftCornerOp (blockProj hP k) (S k) x.1) := by
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
    rw [← mul_apply_eq_comp,
      ← (VonNeumannAlgebra.mul_liftCornerOp_eq (blockProj_isStarProjection hP l) (S l)).1,
      ← mul_assoc, blockProj_mul_eq_zero hP hlk.symm, zero_mul, zero_apply]
  rw [hsingle, ← mul_apply_eq_comp,
    (VonNeumannAlgebra.mul_liftCornerOp_eq (blockProj_isStarProjection hP k) (S k)).1,
    VonNeumannAlgebra.liftCornerOp_apply]
  change (S k ((blockSubspace hP k).orthogonalProjectionOnto x.1) : H) = (S k x : H)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The image of `A` under conjugation by `hilbertBlockEquiv hP` coincides with the block-diagonal
operators whose components lie in `blockAlgebra hP k`. -/
theorem image_conjStarAlgEquiv_eq (hP : IsMaximalOrthogonalProjFamily A P) :
    {T | ∃ M ∈ A, T = (hilbertBlockEquiv hP).conjStarAlgEquiv M} =
      {T | ∃ S : ∀ k, blockSubspace hP k →L[ℂ] blockSubspace hP k,
        (∀ k, S k ∈ blockAlgebra hP k) ∧ T = blockDiagOp S} := by
  ext T
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨fun k ↦ VonNeumannAlgebra.compressOp (blockProj hP k) M, fun k ↦ ?_, ?_⟩
    · exact VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra (blockProj_mem hP k)
        (blockProj_isStarProjection hP k) hM
    · exact hilbertBlockEquiv_conjStarAlgEquiv_mem hP hM
  · rintro ⟨S, hS, rfl⟩
    let M : H →L[ℂ] H := ∑ k, VonNeumannAlgebra.liftCornerOp (blockProj hP k) (S k)
    have hM_mem : M ∈ A := sum_mem fun k _ ↦ (mem_blockAlgebra_iff hP).mp (hS k)
    refine ⟨M, hM_mem, ?_⟩
    rw [hilbertBlockEquiv_conjStarAlgEquiv_mem hP hM_mem]
    congr 1
    ext1 k
    exact (compressOp_sum_liftCornerOp_eq hP S k).symm

/-- Unital `⋆`-algebra equivalence `A ≃⋆ₐ[ℂ] ∀ k, blockAlgebra hP k` realizing the direct-sum
decomposition of `A` into its corner block algebras. -/
noncomputable def blockAlgebraStarAlgEquiv (hP : IsMaximalOrthogonalProjFamily A P) :
    A ≃⋆ₐ[ℂ] ∀ k : Fin (blockCount hP), blockAlgebra hP k where
  toFun m k := ⟨VonNeumannAlgebra.compressOp (blockProj hP k) m.1,
    VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra (blockProj_mem hP k)
      (blockProj_isStarProjection hP k) m.2⟩
  invFun s := ⟨∑ k, VonNeumannAlgebra.liftCornerOp (blockProj hP k) (s k).1,
    sum_mem fun k _ ↦ (mem_blockAlgebra_iff hP).mp (s k).2⟩
  left_inv m := Subtype.ext <| by
    simp_rw [VonNeumannAlgebra.liftCornerOp_compressOp (blockProj_isStarProjection hP _)]
    exact (sum_blockProj_mul_eq hP m.2).symm
  right_inv s := funext fun k ↦ Subtype.ext (compressOp_sum_liftCornerOp_eq hP (fun l ↦ (s l).1) k)
  map_mul' m₁ m₂ := funext fun k ↦ Subtype.ext <| by
    have heq : blockDiagOp (fun l ↦ VonNeumannAlgebra.compressOp (blockProj hP l) (m₁.1 * m₂.1)) =
        blockDiagOp (fun l ↦ VonNeumannAlgebra.compressOp (blockProj hP l) m₁.1 *
          VonNeumannAlgebra.compressOp (blockProj hP l) m₂.1) := by
      rw [← hilbertBlockEquiv_conjStarAlgEquiv_mem hP (mul_mem m₁.2 m₂.2),
        map_mul, hilbertBlockEquiv_conjStarAlgEquiv_mem hP m₁.2,
        hilbertBlockEquiv_conjStarAlgEquiv_mem hP m₂.2, ← blockDiagOp_mul]
      rfl
    exact congrFun (blockDiagOp_injective heq) k
  map_add' m₁ m₂ := funext fun k ↦ Subtype.ext <| by
    ext x
    simp [VonNeumannAlgebra.compressOp_apply]
  map_smul' c m := funext fun k ↦ Subtype.ext <| by
    ext x
    simp [VonNeumannAlgebra.compressOp_apply]
  map_star' m := funext fun k ↦ Subtype.ext <| by
    have heq : blockDiagOp (fun l ↦ VonNeumannAlgebra.compressOp (blockProj hP l) (star m.1)) =
        blockDiagOp (fun l ↦ star (VonNeumannAlgebra.compressOp (blockProj hP l) m.1)) := by
      rw [← hilbertBlockEquiv_conjStarAlgEquiv_mem hP (star_mem m.2),
        map_star, hilbertBlockEquiv_conjStarAlgEquiv_mem hP m.2, blockDiagOp_star]
      rfl
    exact congrFun (blockDiagOp_injective heq) k

/-- Forward evaluation of `blockAlgebraStarAlgEquiv`. -/
@[simp, grind =]
theorem blockAlgebraStarAlgEquiv_apply (hP : IsMaximalOrthogonalProjFamily A P) (m : A)
    (k : Fin (blockCount hP)) :
    (blockAlgebraStarAlgEquiv hP m k : blockSubspace hP k →L[ℂ] blockSubspace hP k) =
      VonNeumannAlgebra.compressOp (blockProj hP k) m.1 :=
  rfl

/-- Inverse evaluation of `blockAlgebraStarAlgEquiv`. -/
@[simp, grind =]
theorem blockAlgebraStarAlgEquiv_symm_apply (hP : IsMaximalOrthogonalProjFamily A P)
    (s : ∀ k : Fin (blockCount hP), blockAlgebra hP k) :
    ((blockAlgebraStarAlgEquiv hP).symm s : H →L[ℂ] H) =
      ∑ k, VonNeumannAlgebra.liftCornerOp (blockProj hP k) (s k).1 :=
  rfl

end DirectSumDecomposition

section BlockSubProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H] {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}

/-- Compressed projector family inside the `k`-th block algebra `blockAlgebra hP k`. -/
noncomputable def blockSubProj (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) :
    Fin (blockIndices hP k).card → (blockSubspace hP k →L[ℂ] blockSubspace hP k) :=
  fun r ↦ VonNeumannAlgebra.compressOp (blockProj hP k)
    (P ((blockIndices hP k).equivFin.symm r).1)

/-- Definitional unfolding of `blockSubProj`. -/
theorem blockSubProj_def (hP : IsMaximalOrthogonalProjFamily A P) (k : Fin (blockCount hP))
    (r : Fin (blockIndices hP k).card) :
    blockSubProj hP k r = VonNeumannAlgebra.compressOp (blockProj hP k)
      (P ((blockIndices hP k).equivFin.symm r).1) :=
  rfl

/-- Lifting `blockSubProj hP k r` back to `H` recovers the original projector `P_i`. -/
theorem liftCornerOp_blockSubProj (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) (r : Fin (blockIndices hP k).card) :
    VonNeumannAlgebra.liftCornerOp (blockProj hP k) (blockSubProj hP k r) =
      P ((blockIndices hP k).equivFin.symm r).1 := by
  rw [blockSubProj_def, VonNeumannAlgebra.liftCornerOp_compressOp (blockProj_isStarProjection hP k),
    blockProj_mul_proj_of_mem hP ((blockIndices hP k).equivFin.symm r).2,
    proj_mul_blockProj_of_mem hP ((blockIndices hP k).equivFin.symm r).2]

/-- The compressed family `blockSubProj hP k` is an orthogonal projector family in
`blockAlgebra hP k`. -/
theorem blockSubProj_isOrthogonalProjFamily (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) : IsOrthogonalProjFamily (blockAlgebra hP k) (blockSubProj hP k) := by
  rw [isOrthogonalProjFamily_iff]
  have hlift := liftCornerOp_blockSubProj hP k
  have hinj : Function.Injective (VonNeumannAlgebra.liftCornerOp (blockProj hP k)) :=
    Function.LeftInverse.injective (VonNeumannAlgebra.compressOp_liftCornerOp (blockProj hP k))
  refine ⟨fun r ↦ ⟨?_, ⟨?_, ?_⟩, ?_⟩, fun r s hrs ↦ ?_⟩
  · exact VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra (blockProj_mem hP k)
      (blockProj_isStarProjection hP k) (hP.isOrthogonalProjFamily.mem _)
  · apply hinj
    rw [VonNeumannAlgebra.liftCornerOp_mul, hlift r,
      (hP.isOrthogonalProjFamily.isStarProjection _).isIdempotentElem.eq]
  · apply hinj
    rw [VonNeumannAlgebra.liftCornerOp_star, hlift r,
      (hP.isOrthogonalProjFamily.isStarProjection _).isSelfAdjoint.star_eq]
  · intro h0
    apply hP.isOrthogonalProjFamily.ne_zero ((blockIndices hP k).equivFin.symm r).1
    rw [← hlift r, h0, VonNeumannAlgebra.liftCornerOp_zero]
  · apply hinj
    rw [VonNeumannAlgebra.liftCornerOp_mul, hlift r, hlift s, VonNeumannAlgebra.liftCornerOp_zero]
    refine hP.isOrthogonalProjFamily.mul_eq_zero fun h ↦ hrs ?_
    exact (blockIndices hP k).equivFin.symm.injective (Subtype.ext h)

/-- The compressed family `blockSubProj hP k` is a maximal orthogonal projector family in
`blockAlgebra hP k`. -/
theorem blockSubProj_isMaximalOrthogonalProjFamily (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) :
    IsMaximalOrthogonalProjFamily (blockAlgebra hP k) (blockSubProj hP k) := by
  rw [isMaximalOrthogonalProjFamily_iff]
  refine ⟨blockSubProj_isOrthogonalProjFamily hP k, ?_⟩
  rintro ⟨q, Q, hQ, hlt⟩
  let pk : H →L[ℂ] H := blockProj hP k
  have hpk_proj : IsStarProjection pk := blockProj_isStarProjection hP k
  let ι := {i : Fin p // i ∉ blockIndices hP k} ⊕ Fin q
  let m := Fintype.card ι
  let σ : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let R : Fin m → (H →L[ℂ] H) :=
    Sum.elim (fun i ↦ P i.1) (fun j ↦ VonNeumannAlgebra.liftCornerOp pk (Q j)) ∘ σ
  have hR_fam : IsOrthogonalProjFamily A R := by
    rw [isOrthogonalProjFamily_iff]
    refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
    · cases hσ : σ r with
      | inl i =>
          simp only [R, Function.comp_apply, hσ, Sum.elim_inl]
          exact ⟨hP.isOrthogonalProjFamily.mem i.1,
            hP.isOrthogonalProjFamily.isStarProjection i.1,
            hP.isOrthogonalProjFamily.ne_zero i.1⟩
      | inr j =>
          simp only [R, Function.comp_apply, hσ, Sum.elim_inr]
          refine ⟨(mem_blockAlgebra_iff hP).mp (hQ.mem j), ⟨?_, ?_⟩, ?_⟩
          · change VonNeumannAlgebra.liftCornerOp pk (Q j) *
              VonNeumannAlgebra.liftCornerOp pk (Q j) = VonNeumannAlgebra.liftCornerOp pk (Q j)
            rw [← VonNeumannAlgebra.liftCornerOp_mul,
              (hQ.isStarProjection j).isIdempotentElem.eq]
          · change star (VonNeumannAlgebra.liftCornerOp pk (Q j)) =
              VonNeumannAlgebra.liftCornerOp pk (Q j)
            rw [← VonNeumannAlgebra.liftCornerOp_star,
              (hQ.isStarProjection j).isSelfAdjoint.star_eq]
          · intro h0
            apply hQ.ne_zero j
            rw [← VonNeumannAlgebra.compressOp_liftCornerOp pk (Q j), h0]
            ext x
            simp [VonNeumannAlgebra.compressOp_apply]
    · have hσrs : σ r ≠ σ s := fun h ↦ hrs (σ.injective h)
      simp only [R, Function.comp_apply]
      cases hσr : σ r <;> cases hσs : σ s
      · rename_i i₁ i₂
        simp only [Sum.elim_inl]
        refine hP.isOrthogonalProjFamily.mul_eq_zero fun h ↦ hσrs ?_
        rw [hσr, hσs]
        exact congrArg Sum.inl (Subtype.ext h)
      · rename_i i j
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← (VonNeumannAlgebra.mul_liftCornerOp_eq hpk_proj (Q j)).1, ← mul_assoc,
          proj_mul_blockProj_of_notMem hP i.2, zero_mul]
      · rename_i j i
        simp only [Sum.elim_inr, Sum.elim_inl]
        rw [← (VonNeumannAlgebra.mul_liftCornerOp_eq hpk_proj (Q j)).2, mul_assoc,
          blockProj_mul_proj_of_notMem hP i.2, mul_zero]
      · rename_i j₁ j₂
        simp only [Sum.elim_inr]
        have hj : j₁ ≠ j₂ := fun h ↦ hσrs (by rw [hσr, hσs, h])
        rw [← VonNeumannAlgebra.liftCornerOp_mul, hQ.mul_eq_zero hj,
          VonNeumannAlgebra.liftCornerOp_zero]
  have hle : projAlgebraSpan P ≤ projAlgebraSpan R := by
    rw [projAlgebraSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ blockIndices hP k
    · let r₀ : Fin (blockIndices hP k).card := (blockIndices hP k).equivFin ⟨i, hi⟩
      have hPi : P i = VonNeumannAlgebra.liftCornerOp pk (blockSubProj hP k r₀) := by
        simpa [r₀] using (liftCornerOp_blockSubProj hP k r₀).symm
      have hr₀_mem : blockSubProj hP k r₀ ∈ projAlgebraSpan Q :=
        hlt.le (by rw [projAlgebraSpan_def]; exact Submodule.subset_span ⟨r₀, rfl⟩)
      rw [projAlgebraSpan_def, Submodule.mem_span_range_iff_exists_fun] at hr₀_mem
      obtain ⟨c, hc⟩ := hr₀_mem
      rw [hPi, ← hc]
      have hlin : ∀ s : Finset (Fin q),
          VonNeumannAlgebra.liftCornerOp pk (∑ j ∈ s, c j • Q j) =
            ∑ j ∈ s, c j • VonNeumannAlgebra.liftCornerOp pk (Q j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, VonNeumannAlgebra.liftCornerOp_add,
              VonNeumannAlgebra.liftCornerOp_smul, ih]
      rw [hlin Finset.univ]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨σ.symm (Sum.inr j), by simp [R]⟩
    · exact Submodule.subset_span ⟨σ.symm (Sum.inl ⟨i, hi⟩), by simp [R]⟩
  have hex : ∃ j₀ : Fin q, Q j₀ ∉ projAlgebraSpan (blockSubProj hP k) := by
    by_contra hall
    push Not at hall
    have hge : projAlgebraSpan Q ≤ projAlgebraSpan (blockSubProj hP k) := by
      rw [projAlgebraSpan_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hall j
    exact hlt.not_ge hge
  obtain ⟨j₀, hj₀_not⟩ := hex
  let T₀ : H →L[ℂ] H := VonNeumannAlgebra.liftCornerOp pk (Q j₀)
  have hT₀_in : T₀ ∈ projAlgebraSpan R := by
    rw [projAlgebraSpan_def]
    exact Submodule.subset_span ⟨σ.symm (Sum.inr j₀), by simp [R, T₀]⟩
  have hT₀_not : T₀ ∉ projAlgebraSpan P := by
    intro hmem
    rw [projAlgebraSpan_def, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hcomp : Q j₀ = ∑ i : Fin p, c i • VonNeumannAlgebra.compressOp pk (P i) := by
      have hc' := congrArg (VonNeumannAlgebra.compressOp pk) hc
      rw [VonNeumannAlgebra.compressOp_liftCornerOp] at hc'
      rw [← hc']
      have hlin : ∀ s : Finset (Fin p),
          VonNeumannAlgebra.compressOp pk (∑ i ∈ s, c i • P i) =
            ∑ i ∈ s, c i • VonNeumannAlgebra.compressOp pk (P i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => ext x; simp [VonNeumannAlgebra.compressOp_apply]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            ext x
            simp only [VonNeumannAlgebra.compressOp_apply, add_apply, smul_apply, map_add,
              map_smul, ← ih]
      exact hlin Finset.univ
    apply hj₀_not
    rw [hcomp, projAlgebraSpan_def]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hi : i ∈ blockIndices hP k
    · let r₀ : Fin (blockIndices hP k).card := (blockIndices hP k).equivFin ⟨i, hi⟩
      have heq : VonNeumannAlgebra.compressOp pk (P i) = blockSubProj hP k r₀ := by
        simp [blockSubProj_def, r₀, pk]
      rw [heq]
      exact Submodule.subset_span ⟨r₀, rfl⟩
    · have h0 : VonNeumannAlgebra.compressOp pk (P i) = 0 := by
        apply Function.LeftInverse.injective (VonNeumannAlgebra.compressOp_liftCornerOp pk)
        rw [VonNeumannAlgebra.liftCornerOp_compressOp hpk_proj,
          blockProj_mul_proj_of_notMem hP hi, zero_mul,
          VonNeumannAlgebra.liftCornerOp_zero]
      rw [h0]
      exact Submodule.zero_mem _
  exact hP.not_exists_gt ⟨m, R, hR_fam, lt_of_le_not_ge hle fun hge ↦ hT₀_not (hge hT₀_in)⟩

/-- Every pair of compressed projectors in the same block satisfies the cross-corner
nonvanishing property `blockSubProj hP k i * M * blockSubProj hP k j ≠ 0`. -/
theorem blockSubProj_cross_corner_ne_zero (hP : IsMaximalOrthogonalProjFamily A P)
    (k : Fin (blockCount hP)) (i j : Fin (blockIndices hP k).card) :
    ∃ M ∈ blockAlgebra hP k, blockSubProj hP k i * M * blockSubProj hP k j ≠ 0 := by
  let a := (blockIndices hP k).equivFin.symm i
  let b := (blockIndices hP k).equivFin.symm j
  obtain ⟨X, hX, hne⟩ := projRel_of_mem_blockIndices hP a.2 b.2
  refine ⟨VonNeumannAlgebra.compressOp (blockProj hP k) X,
    VonNeumannAlgebra.compressOp_mem_cornerVonNeumannAlgebra (blockProj_mem hP k)
      (blockProj_isStarProjection hP k) hX, fun h0 ↦ hne ?_⟩
  have hlift := congrArg (VonNeumannAlgebra.liftCornerOp (blockProj hP k)) h0
  rw [VonNeumannAlgebra.liftCornerOp_mul, VonNeumannAlgebra.liftCornerOp_mul,
    liftCornerOp_blockSubProj hP k i, liftCornerOp_blockSubProj hP k j,
    VonNeumannAlgebra.liftCornerOp_compressOp (blockProj_isStarProjection hP k),
    VonNeumannAlgebra.liftCornerOp_zero] at hlift
  calc P a.1 * X * P b.1
      = (P a.1 * blockProj hP k) * X * (blockProj hP k * P b.1) := by
          rw [proj_mul_blockProj_of_mem hP a.2, blockProj_mul_proj_of_mem hP b.2]
    _ = P a.1 * (blockProj hP k * X * blockProj hP k) * P b.1 := by
          simp only [mul_assoc]
    _ = 0 := hlift

end BlockSubProjectors

end Papers.arxiv_2507_08856
