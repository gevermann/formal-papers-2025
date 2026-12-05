module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjali, Akhil Prakash, Amita, and
Neeraj Kumar Tomar, "Idempotent & Nilpotent Operators and Matrices in Bicomplex Space",
arXiv:2509.00784 (v1, 2025-08-31), The Mathematics Education, Vol. LIX, No. 2, June 2025,
doi:10.5281/zenodo.17051736, https://arxiv.org/abs/2509.00784.
Original paper copyright (c) 2025 Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import Papers.arxiv_2509_00784.Preliminaries

/-!
# Idempotent-Product Operator Spaces and Singularity Criteria

This module formalizes Section 2B ("Preliminaries and Notations") of Anjali, Akhil Prakash, Amita,
and Neeraj Kumar Tomar, *"Idempotent & Nilpotent Operators and Matrices in Bicomplex Space"*
(`arXiv:2509.00784v1`), covering the idempotent-product operator space $L_1^{nm} \times_e L_1^{nm}$,
the complex dimension formulas $mn$, $4mn$, and $2mn$, matrix representations
$[T]_{\mathcal{B}_2}^{\mathcal{B}_1}$, the singularity characterization for $T = e_1 T_1 + e_2 T_2$,
and composition and power laws.

## Main declarations

- `Papers.arxiv_2509_00784.vecIdemEquiv`, `Papers.arxiv_2509_00784.idemProdLinearEquiv`,
  `Papers.arxiv_2509_00784.idemEndSubalgebra`, `Papers.arxiv_2509_00784.idemEndAlgEquiv`:
  idempotent vector decomposition $\mathbb{C}_2^n \simeq \mathbb{C}^n \times \mathbb{C}^n$,
  equivalence $L_1^{nm} \times L_1^{nm} \simeq_{\mathbb{C}} L_1^{nm} \times_e L_1^{nm}$, and
  endomorphism subalgebra $L_1^n \times_e L_1^n \le \mathrm{End}_{\mathbb{C}}(\mathbb{C}_2^n)$.
- `Papers.arxiv_2509_00784.finrank_complexLinearMap`,
  `Papers.arxiv_2509_00784.finrank_bicomplexLinearMap`,
  `Papers.arxiv_2509_00784.finrank_idemProdSubspace`,
  `Papers.arxiv_2509_00784.idemProdSubspace_lt_top`,
  `Papers.arxiv_2509_00784.isEmpty_bicomplexLinearMap_equiv_matrix`:
  complex dimension identities $mn$, $4mn$, and $2mn$, proper subspace inclusion, and non-existence
  of a $\mathbb{C}$-linear isomorphism $L_2^{nm} \simeq \mathbb{C}_2^{m \times n}$.
- `Papers.arxiv_2509_00784.idemProdToMatrixEquiv`,
  `Papers.arxiv_2509_00784.idemEndToMatrixAlgEquiv`:
  basis-induced matrix representation equivalences
  $L_1^{nm} \times_e L_1^{nm} \simeq_{\mathbb{C}} \mathbb{C}_2^{m \times n}$ and
  $L_1^n \times_e L_1^n \simeq_{\mathbb{C}} \mathbb{C}_2^{n \times n}$.
- `Papers.arxiv_2509_00784.isSingularEnd_idemMap_iff`, `Papers.arxiv_2509_00784.idemMap_pow`,
  `Papers.arxiv_2509_00784.idemMap_pow_eq_zero_iff`,
  `Papers.arxiv_2509_00784.idemMap_pow_eq_iff`:
  singularity criterion for $e_1 T_1 + e_2 T_2$ and power/vanishing laws.

## Source correspondence

- `\label{rem1}`, `\label{4mn}`: `finrank_complexLinearMap`, `finrank_bicomplexLinearMap`,
  `isEmpty_bicomplexLinearMap_equiv_matrix`, `idemProdSubspace_lt_top`.
- `\label{defid}`, `\label{idemproduct}`: `vecIdemEquiv`, `idemProdLinearEquiv`,
  `finrank_idemProdSubspace`, `idemEndSubalgebra`, `idemEndAlgEquiv`.
- `\label{matrixrepre}`, `\label{Proposition1}`: `idemMapToMatrix_add`, `idemMapToMatrix_smul`,
  `idemMapToMatrix_mul`, `idemProdToMatrixEquiv`, `idemEndToMatrixAlgEquiv`.
- `\label{th1}`: `isSingularEnd_idemMap_iff`.
- `\label{properties}`, `\label{t^k}`, `\label{Nillpotent}`: `idemMap_eq_zero_iff`,
  `idemMap_eq_iff`, `idemMap_comp`, `idemMap_mul`, `idemMap_pow`, `idemMap_pow_eq_zero_iff`,
  `idemMap_pow_eq_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_00784

open scoped Papers.arxiv_2509_00784

/-! ### 1. Idempotent vector decomposition and algebraic laws for `idemMap` -/

@[simp] theorem vecMinus_idemVec {n : ℕ} (z₁ z₂ : Fin n → ℂ) :
    vecMinus n (fun i ↦ z₁ i • idem₁ + z₂ i • idem₂) = z₁ := funext fun i ↦ by simp

@[simp] theorem vecPlus_idemVec {n : ℕ} (z₁ z₂ : Fin n → ℂ) :
    vecPlus n (fun i ↦ z₁ i • idem₁ + z₂ i • idem₂) = z₂ := funext fun i ↦ by simp

/-- `ℂ`-linear equivalence $\mathbb{C}_2^n \simeq \mathbb{C}^n \times \mathbb{C}^n$ via
idempotent component projections. -/
noncomputable def vecIdemEquiv (n : ℕ) :
    (Fin n → Multicomplex ℝ 2) ≃ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) where
  toFun ξ := (vecMinus n ξ, vecPlus n ξ)
  invFun p i := p.1 i • idem₁ + p.2 i • idem₂
  left_inv ξ := funext fun i ↦ by dsimp only; rw [vecMinus_apply, vecPlus_apply, ← idem_decomp]
  right_inv p := Prod.ext (vecMinus_idemVec p.1 p.2) (vecPlus_idemVec p.1 p.2)
  map_add' ξ η := Prod.ext (map_add (vecMinus n) ξ η) (map_add (vecPlus n) ξ η)
  map_smul' c ξ := Prod.ext (map_smul (vecMinus n) c ξ) (map_smul (vecPlus n) c ξ)

@[simp] theorem vecIdemEquiv_apply (n : ℕ) (ξ : Fin n → Multicomplex ℝ 2) :
    vecIdemEquiv n ξ = (vecMinus n ξ, vecPlus n ξ) := by rfl

@[simp] theorem vecIdemEquiv_symm_apply (n : ℕ) (p : (Fin n → ℂ) × (Fin n → ℂ)) (i : Fin n) :
    (vecIdemEquiv n).symm p i = p.1 i • idem₁ + p.2 i • idem₂ := by rfl

@[simp] theorem vecMinus_idemMap {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (ξ : Fin n → Multicomplex ℝ 2) :
    vecMinus m (idemMap T₁ T₂ ξ) = T₁ (vecMinus n ξ) := funext fun i ↦ by simp [idemMap_apply]

@[simp] theorem vecPlus_idemMap {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (ξ : Fin n → Multicomplex ℝ 2) :
    vecPlus m (idemMap T₁ T₂ ξ) = T₂ (vecPlus n ξ) := funext fun i ↦ by simp [idemMap_apply]

private theorem vecMinus_smul_idem₁ {n : ℕ} (z : Fin n → ℂ) :
    vecMinus n (fun i ↦ z i • idem₁) = z := funext fun i ↦ by simp

private theorem vecPlus_smul_idem₂ {n : ℕ} (z : Fin n → ℂ) :
    vecPlus n (fun i ↦ z i • idem₂) = z := funext fun i ↦ by simp

/-- Injectivity of the idempotent-product operator map $(T_1, T_2) \mapsto e_1 T_1 + e_2 T_2$. -/
theorem idemMap_injective {n m : ℕ} :
    Function.Injective
      (fun p : ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ↦
        idemMap p.1 p.2) := by
  rintro ⟨S₁, S₂⟩ ⟨T₁, T₂⟩ h
  refine Prod.ext (LinearMap.ext fun z ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · have h₁ := congrArg (fun f ↦ vecMinus m (f (fun i ↦ z i • idem₁))) h
    simpa only [vecMinus_idemMap, vecMinus_smul_idem₁] using h₁
  · have h₂ := congrArg (fun f ↦ vecPlus m (f (fun i ↦ z i • idem₂))) h
    simpa only [vecPlus_idemMap, vecPlus_smul_idem₂] using h₂

/-- Equality criterion: $e_1 S_1 + e_2 S_2 = e_1 T_1 + e_2 T_2 \iff S_1 = T_1 \land S_2 = T_2$. -/
@[simp] theorem idemMap_eq_iff {n m : ℕ} {S₁ S₂ T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)} :
    idemMap S₁ S₂ = idemMap T₁ T₂ ↔ S₁ = T₁ ∧ S₂ = T₂ :=
  ⟨fun h ↦ Prod.mk.inj (idemMap_injective h), fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

@[simp] theorem idemMap_zero_zero {n m : ℕ} :
    idemMap (0 : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) 0 = 0 :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by simp [idemMap_apply]

/-- Zero criterion: $e_1 T_1 + e_2 T_2 = 0 \iff T_1 = 0 \land T_2 = 0$. -/
@[simp] theorem idemMap_eq_zero_iff {n m : ℕ} {T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)} :
    idemMap T₁ T₂ = 0 ↔ T₁ = 0 ∧ T₂ = 0 := by rw [← idemMap_zero_zero, idemMap_eq_iff]

/-- Componentwise addition of idempotent-product operators. -/
theorem idemMap_add {n m : ℕ} (S₁ S₂ T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMap S₁ S₂ + idemMap T₁ T₂ = idemMap (S₁ + T₁) (S₂ + T₂) :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, idemMap_apply, add_smul]; abel

/-- Componentwise subtraction of idempotent-product operators. -/
theorem idemMap_sub {n m : ℕ} (S₁ S₂ T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMap S₁ S₂ - idemMap T₁ T₂ = idemMap (S₁ - T₁) (S₂ - T₂) :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.sub_apply, Pi.sub_apply, idemMap_apply, sub_smul]; abel

/-- Componentwise negation of an idempotent-product operator. -/
theorem idemMap_neg {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    -idemMap T₁ T₂ = idemMap (-T₁) (-T₂) :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.neg_apply, Pi.neg_apply, idemMap_apply, neg_smul, neg_add]

/-- Componentwise complex scalar multiplication of an idempotent-product operator. -/
theorem idemMap_smul {n m : ℕ} (c : ℂ) (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    c • idemMap T₁ T₂ = idemMap (c • T₁) (c • T₂) :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.smul_apply, Pi.smul_apply, idemMap_apply, smul_add, smul_eq_mul,
      mul_smul]

/-- Composition law $(e_1 S_1 + e_2 S_2) \circ (e_1 T_1 + e_2 T_2) =
e_1 (S_1 \circ T_1) + e_2 (S_2 \circ T_2)$. -/
theorem idemMap_comp {n m p : ℕ}
    (S₁ S₂ : (Fin m → ℂ) →ₗ[ℂ] (Fin p → ℂ)) (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    (idemMap S₁ S₂).comp (idemMap T₁ T₂) = idemMap (S₁.comp T₁) (S₂.comp T₂) :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.comp_apply, idemMap_apply, vecMinus_idemMap, vecPlus_idemMap]

@[simp] theorem idemMap_one_one {n : ℕ} : idemMap (1 : Module.End ℂ (Fin n → ℂ)) 1 = 1 :=
  LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [idemMap_apply, one_apply_eq_self, vecMinus_apply, vecPlus_apply, ← idem_decomp]

/-- Endomorphism product law $(e_1 S_1 + e_2 S_2)(e_1 T_1 + e_2 T_2) =
e_1 (S_1 T_1) + e_2 (S_2 T_2)$. -/
theorem idemMap_mul {n : ℕ} (S₁ S₂ T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    idemMap S₁ S₂ * idemMap T₁ T₂ = idemMap (S₁ * T₁) (S₂ * T₂) := idemMap_comp S₁ S₂ T₁ T₂

/-! ### 2. Idempotent-product subspace $L_1^{nm} \times_e L_1^{nm}$ and dimension formulas -/

/-- Membership criterion for the idempotent-product subspace $L_1^{nm} \times_e L_1^{nm}$. -/
theorem mem_idemProdSubspace_iff {m n : ℕ}
    {T : (Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)} :
    T ∈ idemProdSubspace m n ↔ ∃ T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ), idemMap T₁ T₂ = T := by
  rw [idemProdSubspace_def, LinearMap.mem_range]; simp only [idemMapLinear_apply]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨T₁, T₂, h⟩ ↦ ⟨(T₁, T₂), h⟩⟩

/-- Every `idemMap T₁ T₂` lies in `idemProdSubspace m n`. -/
theorem idemMap_mem_idemProdSubspace {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMap T₁ T₂ ∈ idemProdSubspace m n := mem_idemProdSubspace_iff.mpr ⟨T₁, T₂, rfl⟩

/-- `ℂ`-linear equivalence $L_1^{nm} \times L_1^{nm} \simeq L_1^{nm} \times_e L_1^{nm}$. -/
noncomputable def idemProdLinearEquiv (m n : ℕ) :
    (((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))) ≃ₗ[ℂ]
      idemProdSubspace m n where
  toFun p := ⟨idemMap p.1 p.2, idemMap_mem_idemProdSubspace p.1 p.2⟩
  invFun T := (Classical.choose (mem_idemProdSubspace_iff.mp T.2),
    Classical.choose (Classical.choose_spec (mem_idemProdSubspace_iff.mp T.2)))
  left_inv p := idemMap_injective (Classical.choose_spec (Classical.choose_spec
    (mem_idemProdSubspace_iff.mp (idemMap_mem_idemProdSubspace p.1 p.2))))
  right_inv T := Subtype.ext
    (Classical.choose_spec (Classical.choose_spec (mem_idemProdSubspace_iff.mp T.2)))
  map_add' p q := Subtype.ext (idemMap_add p.1 p.2 q.1 q.2).symm
  map_smul' c p := Subtype.ext (idemMap_smul c p.1 p.2).symm

@[simp] theorem idemProdLinearEquiv_apply (m n : ℕ)
    (p : ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))) :
    (idemProdLinearEquiv m n p : (Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)) =
      idemMap p.1 p.2 := by rfl

/-- Evaluation of `idemProdLinearEquiv` on `(T₁, T₂)`. -/
theorem idemProdLinearEquiv_idemMap (m n : ℕ) (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemProdLinearEquiv m n (T₁, T₂) = ⟨idemMap T₁ T₂, idemMap_mem_idemProdSubspace T₁ T₂⟩ :=
  Subtype.ext (by simp)

@[simp] theorem idemProdLinearEquiv_symm_idemMap (m n : ℕ)
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    (idemProdLinearEquiv m n).symm ⟨idemMap T₁ T₂, idemMap_mem_idemProdSubspace T₁ T₂⟩ =
      (T₁, T₂) := by rw [← idemProdLinearEquiv_idemMap, LinearEquiv.symm_apply_apply]

/-- Complex dimension of $L_1^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^n, \mathbb{C}^m)$:
`finrank = m * n`. -/
theorem finrank_complexLinearMap (m n : ℕ) :
    Module.finrank ℂ ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = m * n := by
  rw [(LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin m))).finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Complex dimension of $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n, \mathbb{C}_2^m)$:
`finrank = 4 * m * n`. -/
theorem finrank_bicomplexLinearMap (m n : ℕ) :
    Module.finrank ℂ ((Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)) =
      4 * m * n := by
  let bn := Pi.basis fun _ : Fin n ↦ Multicomplex.canonBasis 1
  let bm := Pi.basis fun _ : Fin m ↦ Multicomplex.canonBasis 1
  rw [(LinearMap.toMatrix bn bm).finrank_eq, Module.finrank_matrix, Fintype.card_sigma,
    Fintype.card_sigma, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    Module.finrank_self]
  ring

/-- Complex dimension of $L_1^{nm} \times_e L_1^{nm}$: `finrank = 2 * m * n`. -/
theorem finrank_idemProdSubspace (m n : ℕ) :
    Module.finrank ℂ (idemProdSubspace m n) = 2 * m * n := by
  rw [← (idemProdLinearEquiv m n).finrank_eq, Module.finrank_prod, finrank_complexLinearMap]; ring

/-- For nonzero dimensions $m, n$, $L_1^{nm} \times_e L_1^{nm}$ is a proper $\mathbb{C}$-subspace
of $L_2^{nm}$ ($2mn < 4mn$). -/
theorem idemProdSubspace_lt_top (m n : ℕ) [NeZero m] [NeZero n] : idemProdSubspace m n < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hdim := congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) htop
  rw [finrank_idemProdSubspace, finrank_top, finrank_bicomplexLinearMap] at hdim
  have hpos : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  linarith [show 2 * m * n = 2 * (m * n) by ring, show 4 * m * n = 4 * (m * n) by ring]

/-- For nonzero dimensions $m, n$, no $\mathbb{C}$-linear isomorphism exists between $L_2^{nm}$
(dimension $4mn$) and $\mathbb{C}_2^{m \times n}$ (dimension $2mn$). -/
theorem isEmpty_bicomplexLinearMap_equiv_matrix (m n : ℕ) [NeZero m] [NeZero n] :
    IsEmpty (((Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)) ≃ₗ[ℂ]
      Matrix (Fin m) (Fin n) (Multicomplex ℝ 2)) :=
  ⟨fun e ↦ by
    have hdim := e.finrank_eq
    rw [finrank_bicomplexLinearMap, finrank_bicomplexMatrix] at hdim
    have hpos : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
    linarith [show 2 * m * n = 2 * (m * n) by ring, show 4 * m * n = 4 * (m * n) by ring]⟩

/-! ### 3. Endomorphism subalgebra $L_1^n \times_e L_1^n$ and matrix representations -/

/-- `ℂ`-algebra homomorphism $\mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)^2 \to
\mathrm{End}_{\mathbb{C}}(\mathbb{C}_2^n)$ sending $(T_1, T_2)$ to $e_1 T_1 + e_2 T_2$. -/
noncomputable def idemMapAlgHom (n : ℕ) :
    (Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) →ₐ[ℂ]
      Module.End ℂ (Fin n → Multicomplex ℝ 2) where
  toFun p := idemMap p.1 p.2
  map_one' := idemMap_one_one
  map_mul' p q := (idemMap_mul p.1 p.2 q.1 q.2).symm
  map_zero' := idemMap_zero_zero
  map_add' p q := (idemMap_add p.1 p.2 q.1 q.2).symm
  commutes' c := by
    change idemMap (algebraMap ℂ _ c) (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← idemMap_smul,
      idemMap_one_one]

@[simp] theorem idemMapAlgHom_apply (n : ℕ)
    (p : Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) :
    idemMapAlgHom n p = idemMap p.1 p.2 := by rfl

/-- The idempotent-product operator subalgebra
$L_1^n \times_e L_1^n \le \mathrm{End}_{\mathbb{C}}(\mathbb{C}_2^n)$. -/
noncomputable def idemEndSubalgebra (n : ℕ) :
    Subalgebra ℂ (Module.End ℂ (Fin n → Multicomplex ℝ 2)) := AlgHom.range (idemMapAlgHom n)

/-- Membership criterion for `idemEndSubalgebra n`. -/
theorem mem_idemEndSubalgebra_iff {n : ℕ} {T : Module.End ℂ (Fin n → Multicomplex ℝ 2)} :
    T ∈ idemEndSubalgebra n ↔ ∃ T₁ T₂ : Module.End ℂ (Fin n → ℂ), idemMap T₁ T₂ = T := by
  change T ∈ AlgHom.range (idemMapAlgHom n) ↔ _; rw [AlgHom.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨T₁, T₂, h⟩ ↦ ⟨(T₁, T₂), h⟩⟩

/-- Every `idemMap T₁ T₂` belongs to `idemEndSubalgebra n`. -/
theorem idemMap_mem_idemEndSubalgebra {n : ℕ} (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    idemMap T₁ T₂ ∈ idemEndSubalgebra n := mem_idemEndSubalgebra_iff.mpr ⟨T₁, T₂, rfl⟩

/-- The underlying `ℂ`-submodule of `idemEndSubalgebra n` coincides with `idemProdSubspace n n`. -/
theorem idemEndSubalgebra_toSubmodule (n : ℕ) :
    (idemEndSubalgebra n).toSubmodule = idemProdSubspace n n := by
  ext T; rw [Subalgebra.mem_toSubmodule, mem_idemEndSubalgebra_iff, mem_idemProdSubspace_iff]

/-- `ℂ`-algebra equivalence $\mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)^2 \simeq
L_1^n \times_e L_1^n$. -/
noncomputable def idemEndAlgEquiv (n : ℕ) :
    (Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) ≃ₐ[ℂ] idemEndSubalgebra n :=
  AlgEquiv.ofInjective (idemMapAlgHom n) idemMap_injective

@[simp] theorem idemEndAlgEquiv_apply (n : ℕ)
    (p : Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin n → ℂ)) :
    (idemEndAlgEquiv n p : Module.End ℂ (Fin n → Multicomplex ℝ 2)) = idemMap p.1 p.2 := by rfl

/-- Evaluation of `idemEndAlgEquiv` on `(T₁, T₂)`. -/
theorem idemEndAlgEquiv_idemMap (n : ℕ) (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    idemEndAlgEquiv n (T₁, T₂) = ⟨idemMap T₁ T₂, idemMap_mem_idemEndSubalgebra T₁ T₂⟩ :=
  Subtype.ext (by simp)

@[simp] theorem idemEndAlgEquiv_symm_idemMap (n : ℕ) (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    (idemEndAlgEquiv n).symm ⟨idemMap T₁ T₂, idemMap_mem_idemEndSubalgebra T₁ T₂⟩ = (T₁, T₂) := by
  rw [← idemEndAlgEquiv_idemMap, AlgEquiv.symm_apply_apply]

@[simp] theorem matrixMinus_idemMapToMatrix {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    matrixMinus (idemMapToMatrix b₁ b₂ T₁ T₂) = LinearMap.toMatrix b₁ b₂ T₁ := by
  rw [idemMapToMatrix_def, matrixMinus_idemMatrix]

@[simp] theorem matrixPlus_idemMapToMatrix {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    matrixPlus (idemMapToMatrix b₁ b₂ T₁ T₂) = LinearMap.toMatrix b₁ b₂ T₂ := by
  rw [idemMapToMatrix_def, matrixPlus_idemMatrix]

/-- Additivity of matrix representations of idempotent-product operators. -/
theorem idemMapToMatrix_add {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (S₁ S₂ T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMapToMatrix b₁ b₂ (S₁ + T₁) (S₂ + T₂) =
      idemMapToMatrix b₁ b₂ S₁ S₂ + idemMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemMapToMatrix_def, idemMapToMatrix_def, idemMapToMatrix_def, map_add, map_add,
    idemMatrix_add]

/-- Complex scalar homogeneity of matrix representations of idempotent-product operators. -/
theorem idemMapToMatrix_smul {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (c : ℂ) (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMapToMatrix b₁ b₂ (c • T₁) (c • T₂) = c • idemMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemMapToMatrix_def, idemMapToMatrix_def, map_smul, map_smul, idemMatrix_smul]

/-- Multiplicativity of matrix representations under operator composition. -/
theorem idemMapToMatrix_mul {n m p : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (b₃ : Module.Basis (Fin p) ℂ (Fin p → ℂ))
    (S₁ S₂ : (Fin m → ℂ) →ₗ[ℂ] (Fin p → ℂ)) (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMapToMatrix b₁ b₃ (S₁.comp T₁) (S₂.comp T₂) =
      idemMapToMatrix b₂ b₃ S₁ S₂ * idemMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemMapToMatrix_def, idemMapToMatrix_def, idemMapToMatrix_def,
    LinearMap.toMatrix_comp b₁ b₂ b₃, LinearMap.toMatrix_comp b₁ b₂ b₃, idemMatrix_mul]

/-- `ℂ`-linear equivalence $L_1^{nm} \simeq \mathbb{C}^{m \times n}$ induced by ordered bases. -/
noncomputable def complexLinearMapEquivMatrix {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ)) :
    ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ≃ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ := LinearMap.toMatrix b₁ b₂

@[simp] theorem complexLinearMapEquivMatrix_apply {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    complexLinearMapEquivMatrix b₁ b₂ T = LinearMap.toMatrix b₁ b₂ T := by rfl

/-- `ℂ`-linear isomorphism $L_1^{nm} \times_e L_1^{nm} \simeq \mathbb{C}_2^{m \times n}$
induced by ordered bases `b₁` of $\mathbb{C}^n$ and `b₂` of $\mathbb{C}^m$. -/
noncomputable def idemProdToMatrixEquiv {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ)) :
    idemProdSubspace m n ≃ₗ[ℂ] Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) :=
  (idemProdLinearEquiv m n).symm.trans
    (((complexLinearMapEquivMatrix b₁ b₂).prodCongr (complexLinearMapEquivMatrix b₁ b₂)).trans
      (matrixIdemEquiv m n).symm)

/-- On $e_1 T_1 + e_2 T_2$, `idemProdToMatrixEquiv` evaluates to `idemMapToMatrix`. -/
theorem idemProdToMatrixEquiv_idemMap {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemProdToMatrixEquiv b₁ b₂ ⟨idemMap T₁ T₂, idemMap_mem_idemProdSubspace T₁ T₂⟩ =
      idemMapToMatrix b₁ b₂ T₁ T₂ := by simp [idemProdToMatrixEquiv, idemMapToMatrix_def]

/-- `ℂ`-algebra isomorphism $L_1^n \times_e L_1^n \simeq \mathbb{C}_2^{n \times n}$ induced by
an ordered basis `b₁` of $\mathbb{C}^n$. -/
noncomputable def idemEndToMatrixAlgEquiv {n : ℕ} (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    idemEndSubalgebra n ≃ₐ[ℂ] Matrix (Fin n) (Fin n) (Multicomplex ℝ 2) :=
  (idemEndAlgEquiv n).symm.trans
    (((LinearMap.toMatrixAlgEquiv b₁).prodCongr (LinearMap.toMatrixAlgEquiv b₁)).trans
      (sqMatrixIdemAlgEquiv n).symm)

/-- On $e_1 T_1 + e_2 T_2$, `idemEndToMatrixAlgEquiv` evaluates to `idemMapToMatrix`. -/
theorem idemEndToMatrixAlgEquiv_idemMap {n : ℕ} (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    idemEndToMatrixAlgEquiv b₁ ⟨idemMap T₁ T₂, idemMap_mem_idemEndSubalgebra T₁ T₂⟩ =
      idemMapToMatrix b₁ b₁ T₁ T₂ := by
  simp only [idemEndToMatrixAlgEquiv, AlgEquiv.trans_apply, idemEndAlgEquiv_symm_idemMap,
    AlgEquiv.prodCongr_apply, sqMatrixIdemAlgEquiv_symm_apply, idemMapToMatrix_def]
  rfl

/-- Inverse of `idemEndToMatrixAlgEquiv` on `idemMatrix A₁ A₂`. -/
theorem idemEndToMatrixAlgEquiv_symm_idemMatrix {n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    (idemEndToMatrixAlgEquiv b₁).symm (idemMatrix A₁ A₂) =
      ⟨idemMap ((LinearMap.toMatrixAlgEquiv b₁).symm A₁)
        ((LinearMap.toMatrixAlgEquiv b₁).symm A₂), idemMap_mem_idemEndSubalgebra _ _⟩ := by
  apply (idemEndToMatrixAlgEquiv b₁).injective
  rw [AlgEquiv.apply_symm_apply, idemEndToMatrixAlgEquiv_idemMap, idemMapToMatrix_def]
  change idemMatrix A₁ A₂ =
    idemMatrix ((LinearMap.toMatrixAlgEquiv b₁) ((LinearMap.toMatrixAlgEquiv b₁).symm A₁))
      ((LinearMap.toMatrixAlgEquiv b₁) ((LinearMap.toMatrixAlgEquiv b₁).symm A₂))
  rw [(LinearMap.toMatrixAlgEquiv b₁).apply_symm_apply,
    (LinearMap.toMatrixAlgEquiv b₁).apply_symm_apply]

/-! ### 4. Singularity criterion and power laws for idempotent-product operators -/

/-- On a finite-dimensional space, an endomorphism is singular iff it is not injective. -/
theorem isSingularEnd_iff_not_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) : IsSingularEnd f ↔ ¬ Function.Injective f := by
  rw [isSingularEnd_def]
  exact not_congr ⟨And.left, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩

/-- An endomorphism is singular iff it is not a unit. -/
theorem isSingularEnd_iff_not_isUnit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) : IsSingularEnd f ↔ ¬ IsUnit f := by
  rw [isSingularEnd_def, Module.End.isUnit_iff]

private theorem bijective_idemMap_iff {n : ℕ} (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    Function.Bijective (idemMap T₁ T₂) ↔ Function.Bijective T₁ ∧ Function.Bijective T₂ := by
  have hconj : (vecIdemEquiv n) ∘ (idemMap T₁ T₂) = (Prod.map T₁ T₂) ∘ (vecIdemEquiv n) := by
    ext ξ <;> simp [Function.comp_apply]
  have hbij : Function.Bijective (idemMap T₁ T₂) ↔ Function.Bijective (Prod.map T₁ T₂) := by
    rw [← (vecIdemEquiv n).bijective.of_comp_iff', hconj, (vecIdemEquiv n).bijective.of_comp_iff]
  refine hbij.trans ⟨fun h ↦ ⟨⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩, ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMap h₂⟩
  · exact (Prod.ext_iff.mp (h.1 (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext hxy rfl))).1
  · obtain ⟨p, hp⟩ := h.2 (y, 0); exact ⟨p.1, (Prod.ext_iff.mp hp).1⟩
  · exact (Prod.ext_iff.mp (h.1 (a₁ := (0, x)) (a₂ := (0, y)) (Prod.ext rfl hxy))).2
  · obtain ⟨p, hp⟩ := h.2 (0, y); exact ⟨p.2, (Prod.ext_iff.mp hp).2⟩

/-- Singularity criterion (`\label{th1}`): $T = e_1 T_1 + e_2 T_2 \in L_1^n \times_e L_1^n$ is
singular if and only if either $T_1$ is singular or $T_2$ is singular. -/
theorem isSingularEnd_idemMap_iff {n : ℕ} (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) :
    IsSingularEnd (idemMap T₁ T₂) ↔ IsSingularEnd T₁ ∨ IsSingularEnd T₂ := by
  rw [isSingularEnd_def, isSingularEnd_def, isSingularEnd_def, bijective_idemMap_iff,
    not_and_or]

/-- Power law $(e_1 T_1 + e_2 T_2)^k = e_1 T_1^k + e_2 T_2^k$ for all $k \in \mathbb{N}$. -/
@[simp] theorem idemMap_pow {n : ℕ} (T₁ T₂ : Module.End ℂ (Fin n → ℂ)) (k : ℕ) :
    idemMap T₁ T₂ ^ k = idemMap (T₁ ^ k) (T₂ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, idemMap_mul, ← pow_succ, ← pow_succ]

/-- Vanishing power criterion: $(e_1 T_1 + e_2 T_2)^k = 0 \iff T_1^k = 0 \land T_2^k = 0$. -/
theorem idemMap_pow_eq_zero_iff {n : ℕ} {T₁ T₂ : Module.End ℂ (Fin n → ℂ)} {k : ℕ} :
    idemMap T₁ T₂ ^ k = 0 ↔ T₁ ^ k = 0 ∧ T₂ ^ k = 0 := by rw [idemMap_pow, idemMap_eq_zero_iff]

/-- Equality of powers criterion:
$(e_1 S_1 + e_2 S_2)^k = (e_1 T_1 + e_2 T_2)^k \iff S_1^k = T_1^k \land S_2^k = T_2^k$. -/
theorem idemMap_pow_eq_iff {n : ℕ} {S₁ S₂ T₁ T₂ : Module.End ℂ (Fin n → ℂ)} {k : ℕ} :
    idemMap S₁ S₂ ^ k = idemMap T₁ T₂ ^ k ↔ S₁ ^ k = T₁ ^ k ∧ S₂ ^ k = T₂ ^ k := by
  rw [idemMap_pow, idemMap_pow, idemMap_eq_iff]

/-- Vanishing product criterion:
$(e_1 S_1 + e_2 S_2)(e_1 T_1 + e_2 T_2) = 0 \iff S_1 T_1 = 0 \land S_2 T_2 = 0$. -/
@[simp] theorem idemMap_mul_eq_zero_iff {n : ℕ} {S₁ S₂ T₁ T₂ : Module.End ℂ (Fin n → ℂ)} :
    idemMap S₁ S₂ * idemMap T₁ T₂ = 0 ↔ S₁ * T₁ = 0 ∧ S₂ * T₂ = 0 := by
  rw [idemMap_mul, idemMap_eq_zero_iff]

/-! ### 5. Intended-domain non-vacuity witness on $\mathbb{C}_2^2$ -/

/-- Non-degenerate $2 \times 2$ witness on $\mathbb{C}_2^2$: there exists a nontrivial
($T \ne 0$, $T \ne 1$) idempotent-product operator $T = e_1 T_1 + e_2 T_2 \in L_1^2 \times_e L_1^2$
such that $T_1$ is singular, $T_2$ is nonsingular, $T$ is singular, $T^2 \ne 0$, and
`idemEndToMatrixAlgEquiv` sends $T$ to `idemMapToMatrix`. -/
theorem bicomplex_preliminaries_witness :
    ∃ (T₁ T₂ : Module.End ℂ (Fin 2 → ℂ)),
      let T := idemMap T₁ T₂
      let b := Pi.basisFun ℂ (Fin 2)
      T ≠ 0 ∧ T ≠ 1 ∧ IsSingularEnd T₁ ∧ ¬ IsSingularEnd T₂ ∧ IsSingularEnd T ∧ T ^ 2 ≠ 0 ∧
      idemEndToMatrixAlgEquiv b ⟨T, idemMap_mem_idemEndSubalgebra T₁ T₂⟩ =
        idemMapToMatrix b b T₁ T₂ := by
  let T₁ : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z ↦ ![z 0, 0]
      map_add' := fun z w ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp }
  let T₂ : Module.End ℂ (Fin 2 → ℂ) := 1
  have hsing₁ : IsSingularEnd T₁ := by
    rw [isSingularEnd_iff_not_injective]
    intro hinj
    have heq : T₁ ![0, 1] = T₁ 0 := by ext i; fin_cases i <;> simp [T₁]
    have hv := congrFun (hinj heq) 1
    simp at hv
  refine ⟨T₁, T₂, ?_, ?_, hsing₁, ?_, (isSingularEnd_idemMap_iff T₁ T₂).mpr (Or.inl hsing₁),
    ?_, idemEndToMatrixAlgEquiv_idemMap _ T₁ T₂⟩
  · rw [ne_eq, idemMap_eq_zero_iff, not_and_or]
    refine Or.inr fun h ↦ ?_
    have h0 : T₂ ![1, 0] 0 = 0 := by rw [h]; rfl
    simp [T₂] at h0
  · rw [ne_eq, ← idemMap_one_one, idemMap_eq_iff, not_and_or]
    refine Or.inl fun h ↦ ?_
    have h1 : T₁ ![0, 1] 1 = (1 : Module.End ℂ (Fin 2 → ℂ)) ![0, 1] 1 := by rw [h]
    simp [T₁] at h1
  · rw [isSingularEnd_def, not_not]; exact Function.bijective_id
  · rw [idemMap_pow, ne_eq, idemMap_eq_zero_iff, not_and_or]
    refine Or.inr fun h ↦ ?_
    rw [one_pow] at h
    have h0 : (1 : Module.End ℂ (Fin 2 → ℂ)) ![1, 0] 0 = 0 := by rw [h]; rfl
    simp at h0

end Papers.arxiv_2509_00784
