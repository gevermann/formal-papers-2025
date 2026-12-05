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

public import Papers.arxiv_2507_08856.BlockDecomposition
public import Papers.arxiv_2507_08856.FactorDecomposition
public import TauCeti.Analysis.VonNeumannAlgebra.Adjoin

/-!
# Artin–Wedderburn Theorem for Finite-Dimensional Von Neumann Algebras

Formalization (in Lean with standard axioms) of the Artin–Wedderburn structure theorem for
concrete von Neumann algebras acting on finite-dimensional complex Hilbert spaces: every such
algebra `A : VonNeumannAlgebra H` is unitarily equivalent to a finite `L²` orthogonal direct sum
of matrix algebras tensored with identity factors `B(ℂ^{m_k}) ⊗ 1_{ℂ^{q_k}}`, yielding both the
spatial conjugation formulation (`U A U† = ⨁_k B(H_L^k) ⊗ 1_{H_R^k}`) and the abstract
`⋆`-algebra isomorphism `A ≃⋆ₐ[ℂ] ∀ k, B(H_L^k)`.

## Main declarations

* `Papers.arxiv_2507_08856.piLpCongrRight_conjStarAlgEquiv_blockDiagOp`: compatibility of
  conjugation by `LinearIsometryEquiv.piLpCongrRight 2 e` with `blockDiagOp`.
* `Papers.arxiv_2507_08856.rTensor_injective`,
  `Papers.arxiv_2507_08856.rTensorBlockStarAlgHom`,
  `Papers.arxiv_2507_08856.rTensorBlockStarAlgHom_apply`,
  `Papers.arxiv_2507_08856.rTensorBlockStarAlgHom_injective`: injective unital `⋆`-algebra
  homomorphism embedding `∀ k, B(ℂ^{m_k})` into block-diagonal operators on
  `PiLp 2 (fun k ↦ ℂ^{m_k} ⊗ ℂ^{q_k})`.
* `Papers.arxiv_2507_08856.artinWedderburn`,
  `Papers.arxiv_2507_08856.artinWedderburn_adjoint`,
  `Papers.arxiv_2507_08856.artinWedderburn_starAlgEquiv`: main Artin–Wedderburn decomposition
  theorems in `conjStarAlgEquiv`, explicit adjoint `U ∘L S ∘L adjoint U`, and `⋆`-algebra
  equivalence forms.
* `Papers.arxiv_2507_08856.artinWedderburn_subsingleton_witness`,
  `Papers.arxiv_2507_08856.artinWedderburn_top_witness`,
  `Papers.arxiv_2507_08856.artinWedderburn_diagonal_witness`,
  `Papers.arxiv_2507_08856.artinWedderburn_rTensor_witness`: concrete non-vacuity and
  sanity-check witnesses covering the subsingleton case (`n = 0`), simple non-abelian factor
  (`n = 1, m = ![2], q = ![1]`), multi-block abelian algebra (`n = 2, m = ![1, 1], q = ![1, 1]`),
  and nontrivial multiplicity (`n = 1, m = ![2], q = ![2]`).

## Source correspondence

* Source file: `AW.tex` (`arXiv:2507.08856`, lines 142–147,
  assembling `\textsc{First}`–`\textsc{Finally}` from lines 149–277).
* Spatial Artin–Wedderburn theorem (`\begin{theorem*}[Artin-Wedderburn]`, lines 142–147):
  `artinWedderburn`, `artinWedderburn_adjoint`, `artinWedderburn_starAlgEquiv`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace Pointwise

namespace Papers.arxiv_2507_08856

section BlockTensorHomomorphisms

/-- Conjugating a block-diagonal operator on `PiLp 2 E` by `LinearIsometryEquiv.piLpCongrRight 2 e`
produces the block-diagonal operator of the componentwise conjugated operators. -/
theorem piLpCongrRight_conjStarAlgEquiv_blockDiagOp {ι : Type*} [Fintype ι]
    {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    (e : ∀ i, E i ≃ₗᵢ[ℂ] F i) (S : ∀ i, E i →L[ℂ] E i) :
    (LinearIsometryEquiv.piLpCongrRight 2 e).conjStarAlgEquiv (blockDiagOp S) =
      blockDiagOp (fun i ↦ (e i).conjStarAlgEquiv (S i)) := by
  ext x i
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.piLpCongrRight_apply, blockDiagOp_apply]

/-- Tensoring on the right with the identity of a nontrivial inner product space is injective on
continuous linear maps. -/
theorem rTensor_injective {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [Nontrivial G] :
    Function.Injective (fun f : E →L[ℂ] F ↦ f.rTensor G) := by
  intro f₁ f₂ hf
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : G)
  have hy_ne : ⟪y₀, y₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hy₀
  ext x
  refine ext_inner_left ℂ fun w ↦ ?_
  have hval := congrArg (fun L : (E ⊗[ℂ] G) →L[ℂ] (F ⊗[ℂ] G) ↦ ⟪w ⊗ₜ[ℂ] y₀, L (x ⊗ₜ[ℂ] y₀)⟫_ℂ) hf
  simp only [ContinuousLinearMap.rTensor_tmul, TensorProduct.inner_tmul] at hval
  exact mul_right_cancel₀ hy_ne hval

/-- Unital `⋆`-algebra homomorphism embedding `∀ k : Fin n, B(ℂ^{m k})` into bounded operators
on `PiLp 2 (fun k ↦ ℂ^{m k} ⊗ ℂ^{q k})` as block-diagonal operators `X k ⊗ 1`. -/
noncomputable def rTensorBlockStarAlgHom {n : ℕ} (m q : Fin n → ℕ) :
    (∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k))) →⋆ₐ[ℂ]
      (PiLp 2 (fun k : Fin n ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k)))
        →L[ℂ]
      PiLp 2 (fun k : Fin n ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k)))) where
  toFun X := blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))
  map_one' := by
    rw [← blockDiagOp_one]
    congr 1
    ext1 k
    exact ContinuousLinearMap.rTensor_one (EuclideanSpace ℂ (Fin (q k)))
  map_mul' X Y := by
    rw [← blockDiagOp_mul]
    congr 1
    ext1 k
    exact ContinuousLinearMap.rTensor_mul (EuclideanSpace ℂ (Fin (q k))) (X k) (Y k)
  map_zero' := by
    rw [← blockDiagOp_zero]
    congr 1
    ext1 k
    exact ContinuousLinearMap.rTensor_zero (EuclideanSpace ℂ (Fin (q k)))
  map_add' X Y := by
    rw [← blockDiagOp_add]
    congr 1
    ext1 k
    exact ContinuousLinearMap.rTensor_add (EuclideanSpace ℂ (Fin (q k))) (X k) (Y k)
  commutes' c := by
    ext x k
    simp [blockDiagOp_apply, Algebra.algebraMap_eq_smul_one]
  map_star' X := by
    rw [blockDiagOp_star]
    congr 1
    ext1 k
    simp only [Pi.star_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_rTensor]

/-- Pointwise evaluation of `rTensorBlockStarAlgHom`. -/
@[simp, grind =]
theorem rTensorBlockStarAlgHom_apply {n : ℕ} (m q : Fin n → ℕ)
    (X : ∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k))) :
    rTensorBlockStarAlgHom m q X =
      blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k)))) :=
  rfl

/-- `rTensorBlockStarAlgHom m q` is injective whenever every multiplicity `q k` is positive. -/
theorem rTensorBlockStarAlgHom_injective {n : ℕ} {m q : Fin n → ℕ} (hq : ∀ k, 0 < q k) :
    Function.Injective (rTensorBlockStarAlgHom m q) := by
  intro X Y hXY
  have hdiag := congrFun (blockDiagStarAlgHom_injective hXY)
  ext1 k
  have hk_nontriv : Nontrivial (EuclideanSpace ℂ (Fin (q k))) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hq k⟩ (1 : ℂ), 0, fun h0 ↦ ?_⟩⟩
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin (q k)) ↦ v ⟨0, hq k⟩) h0
    simp at hval
  exact rTensor_injective (hdiag k)

end BlockTensorHomomorphisms

section ArtinWedderburnMainTheorem

/-- **Artin–Wedderburn theorem for finite-dimensional concrete von Neumann algebras.**
Any concrete von Neumann algebra `A` on a finite-dimensional complex Hilbert space `H` admits
positive integer dimensions `m k, q k` (`k : Fin n`) and a linear isometry equivalence
`U : H ≃ₗᵢ[ℂ] PiLp 2 (fun k ↦ ℂ^{m k} ⊗ ℂ^{q k})` conjugating `A` onto the algebra of
block-diagonal operators `blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))`. -/
theorem artinWedderburn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A : VonNeumannAlgebra H) :
    ∃ (n : ℕ) (m q : Fin n → ℕ), (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin n ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} =
          {T | ∃ X : ∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  obtain ⟨p, P, hP⟩ := exists_maximal_orthogonalProjFamily A
  let n : ℕ := blockCount hP
  let m : Fin n → ℕ := fun k ↦ (blockIndices hP k).card
  have hm_pos : ∀ k : Fin n, 0 < m k := fun k ↦ blockIndices_card_pos hP k
  have hfactor : ∀ k : Fin n, ∃ (q : ℕ), 0 < q ∧
      ∃ U_k : blockSubspace hP k ≃ₗᵢ[ℂ]
        (EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin q)),
        {T | ∃ S ∈ blockAlgebra hP k, T = U_k.conjStarAlgEquiv S} =
          {T | ∃ X : EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = X.rTensor (EuclideanSpace ℂ (Fin q))} := fun k ↦
    exists_factorTensorEquiv_of_cross_corner_ne_zero
      (blockSubProj_isMaximalOrthogonalProjFamily hP k)
      (blockSubProj_cross_corner_ne_zero hP k) (hm_pos k)
  choose q hq_pos U_k hU_k using hfactor
  let U : H ≃ₗᵢ[ℂ]
      PiLp 2 (fun k : Fin n ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))) :=
    (hilbertBlockEquiv hP).trans (LinearIsometryEquiv.piLpCongrRight 2 U_k)
  refine ⟨n, m, q, fun k ↦ ⟨hm_pos k, hq_pos k⟩, U, ?_⟩
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hS_img : (hilbertBlockEquiv hP).conjStarAlgEquiv S ∈
        {T' | ∃ M ∈ A, T' = (hilbertBlockEquiv hP).conjStarAlgEquiv M} :=
      ⟨S, hS, rfl⟩
    rw [image_conjStarAlgEquiv_eq hP] at hS_img
    rcases hS_img with ⟨B, hB_mem, hB_eq⟩
    have hX_ex : ∀ k : Fin n,
        ∃ Xk : EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
          (U_k k).conjStarAlgEquiv (B k) = Xk.rTensor (EuclideanSpace ℂ (Fin (q k))) := by
      intro k
      have hk : (U_k k).conjStarAlgEquiv (B k) ∈
          {T' | ∃ S' ∈ blockAlgebra hP k, T' = (U_k k).conjStarAlgEquiv S'} :=
        ⟨B k, hB_mem k, rfl⟩
      rw [hU_k k] at hk
      exact hk
    choose X hX using hX_ex
    refine ⟨X, ?_⟩
    rw [LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply, hB_eq,
      piLpCongrRight_conjStarAlgEquiv_blockDiagOp]
    congr 1
    ext1 k
    exact hX k
  · rintro ⟨X, rfl⟩
    have hB_ex : ∀ k : Fin n, ∃ Bk ∈ blockAlgebra hP k,
        (X k).rTensor (EuclideanSpace ℂ (Fin (q k))) = (U_k k).conjStarAlgEquiv Bk := by
      intro k
      have hk : (X k).rTensor (EuclideanSpace ℂ (Fin (q k))) ∈
          {T' | ∃ Xk : EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T' = Xk.rTensor (EuclideanSpace ℂ (Fin (q k)))} :=
        ⟨X k, rfl⟩
      rw [← hU_k k] at hk
      exact hk
    choose B hB_mem hB_eq using hB_ex
    have hdiag : blockDiagOp B ∈
        {T' | ∃ B' : ∀ k, blockSubspace hP k →L[ℂ] blockSubspace hP k,
          (∀ k, B' k ∈ blockAlgebra hP k) ∧ T' = blockDiagOp B'} :=
      ⟨B, hB_mem, rfl⟩
    rw [← image_conjStarAlgEquiv_eq hP] at hdiag
    rcases hdiag with ⟨S, hS, hS_eq⟩
    refine ⟨S, hS, ?_⟩
    rw [LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply, ← hS_eq,
      piLpCongrRight_conjStarAlgEquiv_blockDiagOp]
    congr 1
    ext1 k
    exact hB_eq k

/-- Equivalent spatial formulation of the Artin–Wedderburn theorem written explicitly with
`U ∘L S ∘L ContinuousLinearMap.adjoint (U : H →L[ℂ] _)`, matching `U A U†`. -/
theorem artinWedderburn_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A : VonNeumannAlgebra H) :
    ∃ (n : ℕ) (m q : Fin n → ℕ), (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin n ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ A,
          T = U.toContinuousLinearMap ∘L S ∘L ContinuousLinearMap.adjoint (U : H →L[ℂ] _)} =
          {T | ∃ X : ∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  obtain ⟨n, m, q, hmq, U, hU⟩ := artinWedderburn A
  refine ⟨n, m, q, hmq, U, ?_⟩
  have heq : {T | ∃ S ∈ A,
      T = U.toContinuousLinearMap ∘L S ∘L ContinuousLinearMap.adjoint (U : H →L[ℂ] _)} =
      {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} := by
    ext T
    simp only [Set.mem_ofPred_eq, LinearIsometryEquiv.adjoint_eq_symm,
      LinearIsometryEquiv.conjStarAlgEquiv_apply]
    rfl
  exact heq.trans hU

/-- Abstract `⋆`-algebra isomorphism form of the Artin–Wedderburn theorem: every
finite-dimensional concrete von Neumann algebra `A` is unital `⋆`-algebra isomorphic to a finite
product of full endomorphism algebras `∀ k : Fin n, B(ℂ^{m k})`. -/
theorem artinWedderburn_starAlgEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (A : VonNeumannAlgebra H) :
    ∃ (n : ℕ) (m q : Fin n → ℕ), (∀ k, 0 < m k ∧ 0 < q k) ∧
      Nonempty (A ≃⋆ₐ[ℂ]
        ∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k))) := by
  obtain ⟨n, m, q, hmq, U, hU⟩ := artinWedderburn A
  let Φ := rTensorBlockStarAlgHom m q
  have hmem : ∀ X : ∀ k : Fin n,
      EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
      U.conjStarAlgEquiv.symm (Φ X) ∈ A := by
    intro X
    have hX : Φ X ∈ {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} := by
      rw [hU]
      exact ⟨X, rfl⟩
    rcases hX with ⟨S, hS, hST⟩
    rw [hST, StarAlgEquiv.symm_apply_apply]
    exact hS
  let Ψ₀ : (∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)))
      →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    U.conjStarAlgEquiv.symm.toStarAlgHom.comp Φ
  let Ψ : (∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)))
      →⋆ₐ[ℂ] A :=
    { toFun := fun X ↦ ⟨Ψ₀ X, hmem X⟩
      map_one' := Subtype.ext (map_one Ψ₀)
      map_mul' := fun X Y ↦ Subtype.ext (map_mul Ψ₀ X Y)
      map_zero' := Subtype.ext (map_zero Ψ₀)
      map_add' := fun X Y ↦ Subtype.ext (map_add Ψ₀ X Y)
      commutes' := fun c ↦ Subtype.ext (AlgHomClass.commutes Ψ₀ c)
      map_star' := fun X ↦ Subtype.ext (map_star Ψ₀ X) }
  have hΨ_inj : Function.Injective Ψ := by
    intro X Y hXY
    have hval := congrArg Subtype.val hXY
    exact rTensorBlockStarAlgHom_injective (fun k ↦ (hmq k).2)
      (EquivLike.injective U.conjStarAlgEquiv.symm hval)
  have hΨ_surj : Function.Surjective Ψ := by
    intro a
    have ha : U.conjStarAlgEquiv a.1 ∈
        {T | ∃ X : ∀ k : Fin n, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
          T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
      rw [← hU]
      exact ⟨a.1, a.2, rfl⟩
    rcases ha with ⟨X, hX⟩
    refine ⟨X, Subtype.ext ?_⟩
    change U.conjStarAlgEquiv.symm (Φ X) = a.1
    rw [show Φ X = U.conjStarAlgEquiv a.1 from hX.symm, StarAlgEquiv.symm_apply_apply]
  exact ⟨n, m, q, hmq, ⟨(StarAlgEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm⟩⟩

end ArtinWedderburnMainTheorem

section ConcreteWitnesses

private lemma ket_eq_single {p : ℕ} (i : Fin p) :
    ket p i = EuclideanSpace.single i (1 : ℂ) :=
  rfl

private lemma ket_norm_one {p : ℕ} (i : Fin p) : ‖ket p i‖ = 1 := by
  rw [ket_eq_single]
  exact EuclideanSpace.orthonormal_single.1 i

private lemma inner_ket_self_one {p : ℕ} (i : Fin p) : ⟪ket p i, ket p i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ket_norm_one]
  norm_num

private lemma inner_ket_left_apply {p : ℕ} (i : Fin p) (x : EuclideanSpace ℂ (Fin p)) :
    ⟪ket p i, x⟫_ℂ = x i := by
  rw [ket_eq_single, EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma inner_ket_ket_ite {p : ℕ} (i j : Fin p) :
    ⟪ket p i, ket p j⟫_ℂ = if i = j then 1 else 0 := by
  rw [ket_eq_single, ket_eq_single]
  exact (orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single) i j

private noncomputable def piLpFinOne (E : Fin 1 → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] :
    PiLp 2 E ≃ₗᵢ[ℂ] E 0 where
  toLinearEquiv :=
    { toFun := fun x ↦ x 0
      invFun := fun v ↦ WithLp.toLp 2 (Fin.cases v (fun i ↦ i.elim0))
      left_inv := fun x ↦ PiLp.ext fun k ↦ by cases Fin.eq_zero k; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' x := by
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm

private lemma piLpFinOne_apply {E : Fin 1 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (x : PiLp 2 E) : piLpFinOne E x = x 0 :=
  rfl

/-- Subsingleton edge-case witness: on `EuclideanSpace ℂ (Fin 0)` with `A = ⊤`, the
Artin–Wedderburn decomposition holds with `n = 0` blocks. -/
theorem artinWedderburn_subsingleton_witness :
    let H := EuclideanSpace ℂ (Fin 0)
    let A : VonNeumannAlgebra H := ⊤
    let m : Fin 0 → ℕ := Fin.elim0
    let q : Fin 0 → ℕ := Fin.elim0
    (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin 0 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} =
          {T | ∃ X : ∀ k : Fin 0, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  intro H A m q
  let U : H ≃ₗᵢ[ℂ]
      PiLp 2 (fun k : Fin 0 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ by ext i; exact i.elim0
      right_inv := fun y ↦ by ext k; exact k.elim0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      norm_map' := fun x ↦ by
        have hx : x = 0 := by ext i; exact i.elim0
        subst hx
        simp }
  refine ⟨fun k ↦ k.elim0, U, ?_⟩
  ext T
  have hT0 : T = 0 := by
    ext x k
    exact k.elim0
  subst hT0
  constructor
  · intro _
    exact ⟨fun k ↦ k.elim0, by ext x k; exact k.elim0⟩
  · intro _
    exact ⟨0, VonNeumannAlgebra.mem_top, (map_zero U.conjStarAlgEquiv).symm⟩

/-- Simple non-abelian witness: on `EuclideanSpace ℂ (Fin 2)` with `A = ⊤`, the Artin–Wedderburn
decomposition holds directly with `n = 1`, `m = ![2]`, and `q = ![1]`. -/
theorem artinWedderburn_top_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let A : VonNeumannAlgebra H := ⊤
    let m : Fin 1 → ℕ := ![2]
    let q : Fin 1 → ℕ := ![1]
    (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin 1 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} =
          {T | ∃ X : ∀ k : Fin 1, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  intro H A m q
  let F : Fin 1 → Type _ := fun k ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))
  have hm0 : m 0 = 2 := rfl
  let qz : Fin (q 0) := ⟨0, by decide⟩
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let bm := EuclideanSpace.basisFun (Fin (m 0)) ℂ
  let bq := EuclideanSpace.basisFun (Fin (q 0)) ℂ
  let bF := bm.tensorProduct bq
  let σ₁ : Fin 2 ≃ Fin (m 0) × Fin (q 0) :=
    { toFun := fun i ↦ (finCongr hm0.symm i, qz)
      invFun := fun p ↦ finCongr hm0 p.1
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext rfl
        (Fin.ext (by have hlt : j.1 < 1 := j.2; change 0 = j.1; omega)) }
  let σ₂ : Fin (m 0) ≃ Fin (m 0) × Fin (q 0) :=
    { toFun := fun i ↦ (i, qz)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext rfl
        (Fin.ext (by have hlt : j.1 < 1 := j.2; change 0 = j.1; omega)) }
  let U₁ : H ≃ₗᵢ[ℂ] F 0 := b₂.equiv bF σ₁
  let e₁ : EuclideanSpace ℂ (Fin (m 0)) ≃ₗᵢ[ℂ] F 0 := bm.equiv bF σ₂
  have he₁_ket (i : Fin (m 0)) : e₁ (ket (m 0) i) = ket (m 0) i ⊗ₜ[ℂ] ket (q 0) qz := by
    have hbm : bm i = ket (m 0) i := by
      rw [ket_eq_single]
      exact EuclideanSpace.basisFun_apply (Fin (m 0)) ℂ i
    have hbq : bq qz = ket (q 0) qz := by
      rw [ket_eq_single]
      exact EuclideanSpace.basisFun_apply (Fin (q 0)) ℂ qz
    calc e₁ (ket (m 0) i) = e₁ (bm i) := by rw [hbm]
      _ = bF (σ₂ i) := bm.equiv_apply_basis bF σ₂ i
      _ = bm i ⊗ₜ[ℂ] bq qz := by simp [bF, σ₂]
      _ = ket (m 0) i ⊗ₜ[ℂ] ket (q 0) qz := by rw [hbm, hbq]
  have he₁_apply (x : EuclideanSpace ℂ (Fin (m 0))) : e₁ x = x ⊗ₜ[ℂ] ket (q 0) qz := by
    have hx : x = ∑ i : Fin (m 0), x i • ket (m 0) i := by
      calc x = ∑ i : Fin (m 0), ⟪bm i, x⟫_ℂ • bm i := (bm.sum_repr' x).symm
        _ = ∑ i : Fin (m 0), x i • ket (m 0) i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbm : bm i = ket (m 0) i := by
              rw [ket_eq_single]
              exact EuclideanSpace.basisFun_apply (Fin (m 0)) ℂ i
            rw [hbm, inner_ket_left_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    have hsum : (∑ i : Fin (m 0), e₁ (x i • ket (m 0) i)) =
        ∑ i : Fin (m 0), (x i • ket (m 0) i) ⊗ₜ[ℂ] ket (q 0) qz := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, he₁_ket, TensorProduct.smul_tmul']
    rw [hsum, ← TensorProduct.sum_tmul, ← hx]
  let U : H ≃ₗᵢ[ℂ] PiLp 2 F := U₁.trans (piLpFinOne F).symm
  refine ⟨fun k ↦ by fin_cases k; exact ⟨by decide, by decide⟩, U, ?_⟩
  ext T
  constructor
  · rintro ⟨S, _, rfl⟩
    let T₀ : F 0 →L[ℂ] F 0 := (piLpFinOne F).conjStarAlgEquiv (U.conjStarAlgEquiv S)
    let Y : EuclideanSpace ℂ (Fin (m 0)) →L[ℂ] EuclideanSpace ℂ (Fin (m 0)) :=
      e₁.conjStarAlgEquiv.symm T₀
    have hT₀_eq : T₀ = Y.rTensor (EuclideanSpace ℂ (Fin (q 0))) := by
      refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y ↦ ?_)
      have hy : y = y qz • ket (q 0) qz := by
        have hbq : bq qz = ket (q 0) qz := by
          rw [ket_eq_single]
          exact EuclideanSpace.basisFun_apply (Fin (q 0)) ℂ qz
        calc y = ∑ j : Fin (q 0), ⟪bq j, y⟫_ℂ • bq j := (bq.sum_repr' y).symm
          _ = ⟪bq qz, y⟫_ℂ • bq qz := by
              refine Fintype.sum_eq_single qz fun j hj ↦ ?_
              exfalso
              exact hj (Fin.ext (by have hlt : j.1 < 1 := j.2; change j.1 = 0; omega))
          _ = y qz • ket (q 0) qz := by rw [hbq, inner_ket_left_apply]
      conv_lhs => rw [hy, TensorProduct.tmul_smul, map_smul]
      simp only [ContinuousLinearMap.coe_coe] at *
      have hT₀_ket : T₀ (x ⊗ₜ[ℂ] ket (q 0) qz) = Y x ⊗ₜ[ℂ] ket (q 0) qz := by
        rw [← he₁_apply x, ← he₁_apply (Y x), show Y = e₁.conjStarAlgEquiv.symm T₀ from rfl,
          LinearIsometryEquiv.symm_conjStarAlgEquiv_apply_apply, e₁.apply_symm_apply]
      change y qz • T₀ (x ⊗ₜ[ℂ] ket (q 0) qz) =
        (Y.rTensor (EuclideanSpace ℂ (Fin (q 0)))) (x ⊗ₜ[ℂ] y)
      rw [hT₀_ket, ← TensorProduct.tmul_smul, ← hy, ContinuousLinearMap.rTensor_tmul]
    let X : ∀ k : Fin 1, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)) :=
      Fin.cases Y (fun i ↦ i.elim0)
    refine ⟨X, ContinuousLinearMap.ext fun w ↦ PiLp.ext fun k ↦ ?_⟩
    cases Fin.eq_zero k
    rw [blockDiagOp_apply]
    have hT₀_w : T₀ (w 0) = (U.conjStarAlgEquiv S w) 0 := by
      have hw : (piLpFinOne F).symm (w 0) = w := by
        rw [← piLpFinOne_apply w]
        exact (piLpFinOne F).symm_apply_apply w
      rw [show T₀ = (piLpFinOne F).conjStarAlgEquiv (U.conjStarAlgEquiv S) from rfl,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hw, piLpFinOne_apply]
    change (U.conjStarAlgEquiv S w) 0 =
      ((X 0).rTensor (EuclideanSpace ℂ (Fin (q 0)))) (w 0)
    have hX0 : X 0 = Y := rfl
    rw [hX0, ← hT₀_eq, hT₀_w]
  · rintro ⟨X, rfl⟩
    refine ⟨U.conjStarAlgEquiv.symm
      (blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))),
      VonNeumannAlgebra.mem_top, ?_⟩
    exact (StarAlgEquiv.apply_symm_apply U.conjStarAlgEquiv _).symm

/-- Two-block abelian witness: on `EuclideanSpace ℂ (Fin 2)`, the von Neumann algebra `D`
generated by `P₀ = |ket 2 0⟩⟨ket 2 0|` consists precisely of diagonal operators
`a • P₀ + b • P₁`, and its Artin–Wedderburn decomposition holds with `n = 2`, `m = ![1, 1]`,
and `q = ![1, 1]`. -/
theorem artinWedderburn_diagonal_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let P₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (ket 2 0) (ket 2 0)
    let P₁ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (ket 2 1) (ket 2 1)
    let D : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin {P₀}
    let m : Fin 2 → ℕ := ![1, 1]
    let q : Fin 2 → ℕ := ![1, 1]
    (D : Set (H →L[ℂ] H)) = {T | ∃ a b : ℂ, T = a • P₀ + b • P₁} ∧
      (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin 2 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ D, T = U.conjStarAlgEquiv S} =
          {T | ∃ X : ∀ k : Fin 2, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  intro H P₀ P₁ D m q
  have h01 : ⟪ket 2 0, ket 2 1⟫_ℂ = 0 := by rw [inner_ket_ket_ite]; simp
  have h10 : ⟪ket 2 1, ket 2 0⟫_ℂ = 0 := by rw [inner_ket_ket_ite]; simp
  have hP₀_star : star P₀ = P₀ := by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hP₀P₀ : P₀ * P₀ = P₀ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change P₀ (P₀ x) = P₀ x
    rw [show P₀ = InnerProductSpace.rankOne ℂ (ket 2 0) (ket 2 0) from rfl,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_ket_self_one, mul_one]
  have hP₁P₀ : P₁ * P₀ = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P₀, P₁, InnerProductSpace.rankOne_apply, h10]
  have hP₀P₁ : P₀ * P₁ = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P₀, P₁, InnerProductSpace.rankOne_apply, h01]
  have hP₀_add_P₁ : P₀ + P₁ = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
    rw [add_apply, one_apply_eq_self]
    have hx0 : P₀ x = x 0 • ket 2 0 := by
      dsimp only [P₀]
      rw [InnerProductSpace.rankOne_apply, inner_ket_left_apply]
    have hx1 : P₁ x = x 1 • ket 2 1 := by
      dsimp only [P₁]
      rw [InnerProductSpace.rankOne_apply, inner_ket_left_apply]
    change (P₀ x).ofLp i + (P₁ x).ofLp i = x.ofLp i
    rw [hx0, hx1]
    fin_cases i <;> simp [ket_eq_single]
  have hcent_eq : ({P₀} : Set (H →L[ℂ] H)).centralizer =
      {T | ∃ a b : ℂ, T = a • P₀ + b • P₁} := by
    ext T
    constructor
    · intro hT
      have hcomm : P₀ * T = T * P₀ := Set.mem_centralizer_iff.mp hT P₀ rfl
      refine ⟨⟪ket 2 0, T (ket 2 0)⟫_ℂ, ⟪ket 2 1, T (ket 2 1)⟫_ℂ, ?_⟩
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : x = P₀ x + P₁ x := by
        simpa [add_apply] using (DFunLike.congr_fun hP₀_add_P₁ x).symm
      have hT0 : T (ket 2 0) = ⟪ket 2 0, T (ket 2 0)⟫_ℂ • ket 2 0 := by
        have h := DFunLike.congr_fun hcomm (ket 2 0)
        have hP00 : P₀ (ket 2 0) = ket 2 0 := by
          dsimp only [P₀]
          rw [InnerProductSpace.rankOne_apply, inner_ket_self_one, one_smul]
        simpa [mul_apply_eq_comp, hP00, P₀, InnerProductSpace.rankOne_apply] using h.symm
      have hP₀T1 : P₀ (T (ket 2 1)) = 0 := by
        have h := DFunLike.congr_fun hcomm (ket 2 1)
        have hP01 : P₀ (ket 2 1) = 0 := by
          simp [P₀, InnerProductSpace.rankOne_apply, h01]
        simpa [mul_apply_eq_comp, hP01] using h
      have hT1 : T (ket 2 1) = ⟪ket 2 1, T (ket 2 1)⟫_ℂ • ket 2 1 := by
        have h1 := DFunLike.congr_fun hP₀_add_P₁ (T (ket 2 1))
        simp only [add_apply, one_apply_eq_self, hP₀T1, zero_add] at h1
        simpa [P₁, InnerProductSpace.rankOne_apply] using h1.symm
      calc T x = T (P₀ x + P₁ x) := by rw [← hx]
        _ = ⟪ket 2 0, x⟫_ℂ • T (ket 2 0) + ⟪ket 2 1, x⟫_ℂ • T (ket 2 1) := by
            simp [P₀, P₁, InnerProductSpace.rankOne_apply, map_add, map_smul]
        _ = (⟪ket 2 0, T (ket 2 0)⟫_ℂ • P₀ + ⟪ket 2 1, T (ket 2 1)⟫_ℂ • P₁) x := by
            rw [hT0, hT1]
            simp [P₀, P₁, InnerProductSpace.rankOne_apply, smul_smul, mul_comm]
    · rintro ⟨a, b, rfl⟩
      rw [Set.mem_centralizer_iff]
      rintro _ rfl
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        hP₀P₀, hP₀P₁, hP₁P₀]
  have hD_eq : (D : Set (H →L[ℂ] H)) = {T | ∃ a b : ℂ, T = a • P₀ + b • P₁} := by
    have hstar : star ({P₀} : Set (H →L[ℂ] H)) ⊆ {P₀} := by
      rintro a h
      rw [Set.mem_star, Set.mem_singleton_iff] at h
      rw [← star_star a, h, hP₀_star]
      rfl
    rw [show D = VonNeumannAlgebra.adjoin {P₀} from rfl,
      VonNeumannAlgebra.coe_adjoin_of_star_subset hstar, hcent_eq]
    ext T
    constructor
    · intro hT
      have hP₀_mem : P₀ ∈ {T' | ∃ a b : ℂ, T' = a • P₀ + b • P₁} :=
        ⟨1, 0, by simp⟩
      have hcomm := Set.mem_centralizer_iff.mp hT P₀ hP₀_mem
      have hT_cent : T ∈ ({P₀} : Set (H →L[ℂ] H)).centralizer := by
        rw [Set.mem_centralizer_iff]
        rintro _ rfl
        exact hcomm
      rwa [hcent_eq] at hT_cent
    · rintro ⟨a, b, rfl⟩
      have hP₀_mem : P₀ ∈ D := VonNeumannAlgebra.subset_adjoin {P₀} rfl
      have hP₁_mem : P₁ ∈ D := by
        have hsub : 1 - P₀ = P₁ := sub_eq_iff_eq_add'.mpr hP₀_add_P₁.symm
        rw [← hsub]
        exact sub_mem D.one_mem hP₀_mem
      have hmem : a • P₀ + b • P₁ ∈ D :=
        add_mem (SMulMemClass.smul_mem a hP₀_mem) (SMulMemClass.smul_mem b hP₁_mem)
      rw [← hcent_eq]
      rwa [← SetLike.mem_coe, show D = VonNeumannAlgebra.adjoin {P₀} from rfl,
        VonNeumannAlgebra.coe_adjoin_of_star_subset hstar] at hmem
  have hmq : ∀ k : Fin 2, 0 < m k ∧ 0 < q k :=
    fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩
  let u : ∀ k : Fin 2, EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k)) :=
    fun k ↦ ket (m k) ⟨0, (hmq k).1⟩ ⊗ₜ[ℂ] ket (q k) ⟨0, (hmq k).2⟩
  have hu_norm (k : Fin 2) : ‖u k‖ = 1 := by
    simp only [u, TensorProduct.norm_tmul, ket_norm_one, mul_one]
  have hu_span (k : Fin 2)
      (w : EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))) :
      ⟪u k, w⟫_ℂ • u k = w := by
    have h1 : ∀ z : EuclideanSpace ℂ (Fin 1) ⊗[ℂ] EuclideanSpace ℂ (Fin 1),
        ⟪ket 1 0 ⊗ₜ[ℂ] ket 1 0, z⟫_ℂ • (ket 1 0 ⊗ₜ[ℂ] ket 1 0) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
          have hx : x = x 0 • ket 1 0 := by ext j; fin_cases j; simp [ket_eq_single]
          have hy : y = y 0 • ket 1 0 := by ext j; fin_cases j; simp [ket_eq_single]
          obtain ⟨c, hc⟩ : ∃ c : ℂ, x ⊗ₜ[ℂ] y = c • (ket 1 0 ⊗ₜ[ℂ] ket 1 0) := by
            rw [hx, hy]
            simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
            exact ⟨_, rfl⟩
          rw [hc, inner_smul_right, TensorProduct.inner_tmul, inner_ket_self_one, mul_one, mul_one]
      | add z₁ z₂ hz₁ hz₂ =>
          rw [inner_add_right, add_smul, hz₁, hz₂]
    fin_cases k
    · exact h1 w
    · exact h1 w
  let U : H ≃ₗᵢ[ℂ]
      PiLp 2 (fun k : Fin 2 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x k • u k
      invFun := fun y ↦ WithLp.toLp 2 fun k ↦ ⟪u k, y k⟫_ℂ
      left_inv := fun x ↦ by
        ext k
        simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      right_inv := fun y ↦ by
        ext k
        exact hu_span k (y k)
      map_add' := fun x y ↦ PiLp.ext fun k ↦ by
        change (x.ofLp k + y.ofLp k) • u k = x.ofLp k • u k + y.ofLp k • u k
        rw [add_smul]
      map_smul' := fun c x ↦ PiLp.ext fun k ↦ by
        change (c * x.ofLp k) • u k = c • (x.ofLp k • u k)
        rw [smul_smul]
      norm_map' := fun x ↦ by
        have hsq : ‖WithLp.toLp 2 (fun k ↦ x k • u k)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp [norm_smul, hu_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let diagPair : ℂ → ℂ → ∀ k : Fin 2,
      EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)) :=
    fun a b ↦ Fin.cases (a • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
      (Fin.cases (b • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
        (fun i ↦ i.elim0))
  have hconj_diag (a b : ℂ) :
      U.conjStarAlgEquiv (a • P₀ + b • P₁) =
        blockDiagOp (fun k ↦ (diagPair a b k).rTensor (EuclideanSpace ℂ (Fin (q k)))) := by
    refine ContinuousLinearMap.ext fun y ↦ PiLp.ext fun k ↦ ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, blockDiagOp_apply]
    have hP0y : P₀ (U.symm y) = ⟪u 0, y 0⟫_ℂ • ket 2 0 := by
      rw [show P₀ = InnerProductSpace.rankOne ℂ (ket 2 0) (ket 2 0) from rfl,
        InnerProductSpace.rankOne_apply, inner_ket_left_apply]
      rfl
    have hP1y : P₁ (U.symm y) = ⟪u 1, y 1⟫_ℂ • ket 2 1 := by
      rw [show P₁ = InnerProductSpace.rankOne ℂ (ket 2 1) (ket 2 1) from rfl,
        InnerProductSpace.rankOne_apply, inner_ket_left_apply]
      rfl
    fin_cases k
    · have hcoord0 : ((a • P₀ + b • P₁) (U.symm y)) 0 = a * ⟪u 0, y 0⟫_ℂ := by
        rw [add_apply, smul_apply, smul_apply, hP0y, hP1y]
        change a * (⟪u 0, y 0⟫_ℂ * (ket 2 0) 0) + b * (⟪u 1, y 1⟫_ℂ * (ket 2 1) 0) = _
        simp [ket_eq_single]
      let y₀ : EuclideanSpace ℂ (Fin 1) ⊗[ℂ] EuclideanSpace ℂ (Fin 1) := y 0
      have hy0_eq : ⟪u 0, y 0⟫_ℂ • u 0 = y₀ := hu_span 0 (y 0)
      change ((a • P₀ + b • P₁) (U.symm y)) 0 • u 0 =
        ((a • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))).rTensor
          (EuclideanSpace ℂ (Fin 1))) y₀
      rw [hcoord0, mul_smul, hy0_eq, ContinuousLinearMap.rTensor_smul,
        ContinuousLinearMap.rTensor_one, smul_apply, one_apply_eq_self]
      rfl
    · have hcoord1 : ((a • P₀ + b • P₁) (U.symm y)) 1 = b * ⟪u 1, y 1⟫_ℂ := by
        rw [add_apply, smul_apply, smul_apply, hP0y, hP1y]
        change a * (⟪u 0, y 0⟫_ℂ * (ket 2 0) 1) + b * (⟪u 1, y 1⟫_ℂ * (ket 2 1) 1) = _
        simp [ket_eq_single]
      let y₁ : EuclideanSpace ℂ (Fin 1) ⊗[ℂ] EuclideanSpace ℂ (Fin 1) := y 1
      have hy1_eq : ⟪u 1, y 1⟫_ℂ • u 1 = y₁ := hu_span 1 (y 1)
      change ((a • P₀ + b • P₁) (U.symm y)) 1 • u 1 =
        ((b • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))).rTensor
          (EuclideanSpace ℂ (Fin 1))) y₁
      rw [hcoord1, mul_smul, hy1_eq, ContinuousLinearMap.rTensor_smul,
        ContinuousLinearMap.rTensor_one, smul_apply, one_apply_eq_self]
      rfl
  refine ⟨hD_eq, hmq, U, ?_⟩
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [← SetLike.mem_coe, hD_eq] at hS
    rcases hS with ⟨a, b, rfl⟩
    exact ⟨diagPair a b, hconj_diag a b⟩
  · rintro ⟨X, rfl⟩
    have h1d (Y : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :
        Y = ⟪ket 1 0, Y (ket 1 0)⟫_ℂ • 1 := by
      ext v
      have hv : v = v 0 • ket 1 0 := by ext j; fin_cases j; simp [ket_eq_single]
      have hY0 : Y (ket 1 0) = ⟪ket 1 0, Y (ket 1 0)⟫_ℂ • ket 1 0 := by
        ext j
        fin_cases j
        simp [inner_ket_left_apply, ket_eq_single]
      conv_lhs => rw [hv, map_smul, hY0, smul_smul, mul_comm, ← smul_smul, ← hv]
      simp
    let a : ℂ := ⟪ket 1 0, X 0 (ket 1 0)⟫_ℂ
    let b : ℂ := ⟪ket 1 0, X 1 (ket 1 0)⟫_ℂ
    refine ⟨a • P₀ + b • P₁, ?_, ?_⟩
    · rw [← SetLike.mem_coe, hD_eq]
      exact ⟨a, b, rfl⟩
    · rw [hconj_diag a b]
      congr 1
      ext1 k
      by_cases hk : k = 0
      · subst hk
        rw [show diagPair a b 0 = a • 1 from rfl, h1d (X 0)]
        rfl
      · have hk1 : k = 1 := by omega
        subst hk1
        rw [show diagPair a b 1 = b • 1 from rfl, h1d (X 1)]
        rfl

/-- Nontrivial-multiplicity witness: on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`,
the von Neumann algebra `A` generated by `{X.rTensor (EuclideanSpace ℂ (Fin 2))}` coincides with
that range itself, and its Artin–Wedderburn decomposition holds with `n = 1`, `m = ![2]`, and
`q = ![2]`. -/
theorem artinWedderburn_rTensor_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    let H := E ⊗[ℂ] E
    let A : VonNeumannAlgebra H :=
      VonNeumannAlgebra.adjoin (Set.range fun X : E →L[ℂ] E ↦ X.rTensor E)
    let m : Fin 1 → ℕ := ![2]
    let q : Fin 1 → ℕ := ![2]
    (A : Set (H →L[ℂ] H)) = {T | ∃ X : E →L[ℂ] E, T = X.rTensor E} ∧
      (∀ k, 0 < m k ∧ 0 < q k) ∧
      ∃ U : H ≃ₗᵢ[ℂ]
        PiLp 2 (fun k : Fin 1 ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))),
        {T | ∃ S ∈ A, T = U.conjStarAlgEquiv S} =
          {T | ∃ X : ∀ k : Fin 1, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)),
            T = blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k))))} := by
  intro E H A m q
  let S₀ : Set (H →L[ℂ] H) := Set.range fun X : E →L[ℂ] E ↦ X.rTensor E
  have hstar : star S₀ ⊆ S₀ := by
    rintro _ hT
    rw [Set.mem_star] at hT
    rcases hT with ⟨X, hX⟩
    refine ⟨star X, ?_⟩
    have hs : star (X.rTensor E) = (star X).rTensor E := by
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor]
    dsimp only
    rw [← hs]
    change star ((fun X ↦ X.rTensor E) X) = _
    rw [hX, star_star]
  have hA_eq : (A : Set (H →L[ℂ] H)) = {T | ∃ X : E →L[ℂ] E, T = X.rTensor E} := by
    rw [show A = VonNeumannAlgebra.adjoin S₀ from rfl,
      VonNeumannAlgebra.coe_adjoin_of_star_subset hstar]
    ext T
    constructor
    · intro hT
      have hl_cent (Y : E →L[ℂ] E) : Y.lTensor E ∈ S₀.centralizer := by
        rintro _ ⟨X, rfl⟩
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.lTensor_comp_rTensor, ContinuousLinearMap.rTensor_comp_lTensor]
      let X_lin : E →ₗ[ℂ] E :=
        { toFun := fun x ↦ ∑ i : Fin 2, ⟪ket 2 i ⊗ₜ[ℂ] ket 2 0, T (x ⊗ₜ[ℂ] ket 2 0)⟫_ℂ • ket 2 i
          map_add' := fun x y ↦ by
            simp only [TensorProduct.add_tmul, map_add, inner_add_right, add_smul,
              Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
              inner_smul_right, smul_smul, RingHom.id_apply, Finset.smul_sum] }
      let X : E →L[ℂ] E := X_lin.toContinuousLinearMap
      refine ⟨X, ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y ↦ ?_)⟩
      have hbasis (a : Fin 2) : T (x ⊗ₜ[ℂ] ket 2 a) = X x ⊗ₜ[ℂ] ket 2 a := by
        let Ra : E →L[ℂ] E := InnerProductSpace.rankOne ℂ (ket 2 a) (ket 2 0)
        have hcomm : Ra.lTensor E * T = T * Ra.lTensor E :=
          Set.mem_centralizer_iff.mp hT (Ra.lTensor E) (hl_cent Ra)
        have hRa0 : (Ra.lTensor E) (x ⊗ₜ[ℂ] ket 2 0) = x ⊗ₜ[ℂ] ket 2 a := by
          rw [ContinuousLinearMap.lTensor_tmul,
            show Ra = InnerProductSpace.rankOne ℂ (ket 2 a) (ket 2 0) from rfl,
            InnerProductSpace.rankOne_apply, inner_ket_self_one, one_smul]
        have hlhs : T (x ⊗ₜ[ℂ] ket 2 a) = (Ra.lTensor E) (T (x ⊗ₜ[ℂ] ket 2 0)) := by
          rw [← hRa0]
          exact (DFunLike.congr_fun hcomm (x ⊗ₜ[ℂ] ket 2 0)).symm
        let b := (EuclideanSpace.basisFun (Fin 2) ℂ).tensorProduct
          (EuclideanSpace.basisFun (Fin 2) ℂ)
        have hb (i j : Fin 2) : b (i, j) = ket 2 i ⊗ₜ[ℂ] ket 2 j := by
          simp only [b, OrthonormalBasis.tensorProduct_apply, ket_eq_single,
            EuclideanSpace.basisFun_apply]
        have hrepr : T (x ⊗ₜ[ℂ] ket 2 0) =
            ∑ i : Fin 2, ∑ j : Fin 2,
              ⟪ket 2 i ⊗ₜ[ℂ] ket 2 j, T (x ⊗ₜ[ℂ] ket 2 0)⟫_ℂ •
                (ket 2 i ⊗ₜ[ℂ] ket 2 j) := by
          conv_lhs => rw [← b.sum_repr' (T (x ⊗ₜ[ℂ] ket 2 0))]
          rw [Fintype.sum_prod_type]
          simp_rw [hb]
        have h01 : ⟪ket 2 0, ket 2 1⟫_ℂ = 0 := by rw [inner_ket_ket_ite]; simp
        have hrhs : (Ra.lTensor E) (T (x ⊗ₜ[ℂ] ket 2 0)) = X x ⊗ₜ[ℂ] ket 2 a := by
          conv_lhs => rw [hrepr]
          simp only [map_sum, map_smul, ContinuousLinearMap.lTensor_tmul, Ra,
            InnerProductSpace.rankOne_apply]
          have hj_sum (i : Fin 2) :
              (∑ j : Fin 2, ⟪ket 2 i ⊗ₜ[ℂ] ket 2 j, T (x ⊗ₜ[ℂ] ket 2 0)⟫_ℂ •
                (ket 2 i ⊗ₜ[ℂ] (⟪ket 2 0, ket 2 j⟫_ℂ • ket 2 a))) =
              ⟪ket 2 i ⊗ₜ[ℂ] ket 2 0, T (x ⊗ₜ[ℂ] ket 2 0)⟫_ℂ • (ket 2 i ⊗ₜ[ℂ] ket 2 a) := by
            rw [Fin.sum_univ_two, inner_ket_self_one, h01, one_smul, zero_smul,
              TensorProduct.tmul_zero, smul_zero, add_zero]
          simp_rw [hj_sum, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
          rfl
        exact hlhs.trans hrhs
      have hy : y = ∑ a : Fin 2, y a • ket 2 a := by
        ext j
        fin_cases j <;> simp [ket_eq_single]
      have hT_eq : T (x ⊗ₜ[ℂ] y) = X x ⊗ₜ[ℂ] y := by
        conv_lhs => rw [hy, TensorProduct.tmul_sum, map_sum]
        have hsum : (∑ a : Fin 2, T (x ⊗ₜ[ℂ] (y a • ket 2 a))) =
            ∑ a : Fin 2, y a • (X x ⊗ₜ[ℂ] ket 2 a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [TensorProduct.tmul_smul, map_smul, hbasis a]
        have hsum2 : (∑ a : Fin 2, y a • (X x ⊗ₜ[ℂ] ket 2 a)) = X x ⊗ₜ[ℂ] y := by
          simp_rw [← TensorProduct.tmul_smul]
          rw [← TensorProduct.tmul_sum, ← hy]
        exact hsum.trans hsum2
      change T (x ⊗ₜ[ℂ] y) = (X.rTensor E) (x ⊗ₜ[ℂ] y)
      rw [ContinuousLinearMap.rTensor_tmul]
      exact hT_eq
    · rintro ⟨X, rfl⟩
      exact Set.subset_centralizer_centralizer ⟨X, rfl⟩
  let F : Fin 1 → Type _ := fun k ↦ EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] EuclideanSpace ℂ (Fin (q k))
  have hm0 : m 0 = 2 := rfl
  have hq0 : q 0 = 2 := rfl
  let bE := EuclideanSpace.basisFun (Fin 2) ℂ
  let bm := EuclideanSpace.basisFun (Fin (m 0)) ℂ
  let bq := EuclideanSpace.basisFun (Fin (q 0)) ℂ
  let em : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m 0)) := bE.equiv bm (finCongr hm0.symm)
  let eq_ : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (q 0)) := bE.equiv bq (finCongr hq0.symm)
  let U₁ : H ≃ₗᵢ[ℂ] F 0 := (em.rTensor E).trans (eq_.lTensor (EuclideanSpace ℂ (Fin (m 0))))
  let U : H ≃ₗᵢ[ℂ] PiLp 2 F := U₁.trans (piLpFinOne F).symm
  have hU₁_rTensor (X₀ : E →L[ℂ] E) :
      U₁.conjStarAlgEquiv (X₀.rTensor E) =
        (em.conjStarAlgEquiv X₀).rTensor (EuclideanSpace ℂ (Fin (q 0))) := by
    refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun u v ↦ ?_)
    change (U₁.conjStarAlgEquiv (X₀.rTensor E)) (u ⊗ₜ[ℂ] v) =
      ((em.conjStarAlgEquiv X₀).rTensor (EuclideanSpace ℂ (Fin (q 0)))) (u ⊗ₜ[ℂ] v)
    have hU₁_symm : U₁.symm (u ⊗ₜ[ℂ] v) = em.symm u ⊗ₜ[ℂ] eq_.symm v := by
      rw [show U₁ = (em.rTensor E).trans (eq_.lTensor (EuclideanSpace ℂ (Fin (m 0)))) from rfl,
        LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_lTensor, LinearIsometryEquiv.symm_rTensor,
        LinearIsometryEquiv.lTensor_apply, LinearEquiv.lTensor_tmul,
        LinearIsometryEquiv.rTensor_apply, LinearEquiv.rTensor_tmul]
      rfl
    have hU₁_fwd (a b : E) : U₁ (a ⊗ₜ[ℂ] b) = em a ⊗ₜ[ℂ] eq_ b := by
      rw [show U₁ = (em.rTensor E).trans (eq_.lTensor (EuclideanSpace ℂ (Fin (m 0)))) from rfl,
        LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.rTensor_apply,
        LinearEquiv.rTensor_tmul, LinearIsometryEquiv.lTensor_apply, LinearEquiv.lTensor_tmul]
      rfl
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hU₁_symm,
      ContinuousLinearMap.rTensor_tmul, hU₁_fwd, eq_.apply_symm_apply,
      ← LinearIsometryEquiv.conjStarAlgEquiv_apply_apply em X₀ u, ContinuousLinearMap.rTensor_tmul]
  have hconj_eq (X₀ : E →L[ℂ] E)
      (X : ∀ k : Fin 1, EuclideanSpace ℂ (Fin (m k)) →L[ℂ] EuclideanSpace ℂ (Fin (m k)))
      (hX : X 0 = em.conjStarAlgEquiv X₀) :
      U.conjStarAlgEquiv (X₀.rTensor E) =
        blockDiagOp (fun k ↦ (X k).rTensor (EuclideanSpace ℂ (Fin (q k)))) := by
    refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun k ↦ ?_
    cases Fin.eq_zero k
    rw [blockDiagOp_apply]
    have hU_w : (U.conjStarAlgEquiv (X₀.rTensor E) w) 0 =
        (U₁.conjStarAlgEquiv (X₀.rTensor E)) (w 0) := by
      have hU_apply (z : H) : (U z) 0 = U₁ z := by
        rw [show U = U₁.trans (piLpFinOne F).symm from rfl, LinearIsometryEquiv.trans_apply,
          ← piLpFinOne_apply ((piLpFinOne F).symm (U₁ z))]
        exact (piLpFinOne F).apply_symm_apply (U₁ z)
      have hw : U.symm w = U₁.symm (w 0) := by
        rw [show U = U₁.trans (piLpFinOne F).symm from rfl,
          LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.symm_symm, piLpFinOne_apply]
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hw, hU_apply,
        ← LinearIsometryEquiv.conjStarAlgEquiv_apply_apply U₁]
    rw [hU_w, hU₁_rTensor, ← hX]
  refine ⟨hA_eq, fun k ↦ by fin_cases k; exact ⟨by decide, by decide⟩, U, ?_⟩
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [← SetLike.mem_coe, hA_eq] at hS
    rcases hS with ⟨X₀, rfl⟩
    exact ⟨Fin.cases (em.conjStarAlgEquiv X₀) (fun i ↦ i.elim0), hconj_eq X₀ _ rfl⟩
  · rintro ⟨X, rfl⟩
    let X₀ : E →L[ℂ] E := em.conjStarAlgEquiv.symm (X 0)
    refine ⟨X₀.rTensor E, ?_,
      (hconj_eq X₀ X (StarAlgEquiv.apply_symm_apply em.conjStarAlgEquiv (X 0)).symm).symm⟩
    rw [← SetLike.mem_coe, hA_eq]
    exact ⟨X₀, rfl⟩

end ConcreteWitnesses

end Papers.arxiv_2507_08856
